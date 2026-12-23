/-
Costello's differential graded category of open–closed surfaces, in the cellular model.
-/
import Canon.CategoryTheory.Linear.DGSymmetricMonoidal.Module
import Canon.ChainFactorization.CellularChains
import Canon.Lemmas.ChainFactorization.Cellular.Boundary.Respects
import Canon.Lemmas.ChainFactorization.Cellular.Boundary.Surface
import Canon.Lemmas.ChainFactorization.Cellular.BoundarySquare
import Canon.Lemmas.ChainFactorization.Cellular.ClosedGlueSurface
import Canon.Lemmas.ChainFactorization.Cellular.GlueRelationLeft
import Canon.Lemmas.ChainFactorization.Cellular.GlueRelationRight
import Canon.Lemmas.ChainFactorization.Cellular.GlueAssoc
import Canon.Lemmas.ChainFactorization.Cellular.GlueRelabellingRight
import Canon.Lemmas.ChainFactorization.Cellular.LeibnizRule
import Canon.Lemmas.ChainFactorization.Cellular.RelabellingSurface

/-!
# The category `OC^d_Λ`

The objects are the open–closed boundary types `(C, O, s, t)` with branes in a set `Λ`, the
morphisms from `α` to `β` are the chains of cells of surfaces with incoming boundary `α` and
outgoing boundary `β`.  The differential degenerates discs and annuli, composition glues.

These are Costello's cellular chains, with incoming circles and their gluing as in the black and
white graphs of Wahl and Westerland.  For every `Λ` the category is quasi-isomorphic, as a
differential graded symmetric monoidal category, to the chains on the moduli spaces of Riemann
surfaces with coefficients in `det^d`, the category `FurtherNotions.OpenClosedModuli.OpenClosedChains`,
and each object corresponds to that of the same type
(`FurtherNotions.OpenClosedModuli.quasiIsomorphicOver_openClosedChains`).  More is known in these cases:

* If there is a brane, there are isomorphisms of the homology of the complexes of morphisms between
  any two objects that respect gluing along open boundaries
  (`FurtherNotions.OpenClosedModuli.exists_isComparison`).
* The parts without circles are quasi-isomorphic
  (`FurtherNotions.OpenCategory.quasiIsomorphic_moduliChains`), with the surfaces from open boundaries
  to any others as modules over them (`FurtherNotions.OpenClosedModuli.quasiIsomorphic_outgoing`).
* The derived extension of an open field theory has the same homology over both, at every object
  (`FurtherNotions.OpenClosedModuli.nonempty_extension_homology_iso`).  Its values at circles are also
  computed over the chains on the moduli spaces themselves
  (`ChainFactorization.moduliClosedSector_iso_hochschild`).

## Main definitions

* `ChainFactorization.CellChains`: the complexes `D^d(α, β)` of chains of cells.
* `ChainFactorization.OpenClosed`: the category `OC^d_Λ`, a differential graded category.
-/

universe w u

noncomputable section

namespace ChainFactorization

open CategoryTheory

section Chains

variable {K : Type w} {L : Type u} {d : ℤ} {α β γ δ : OpenClosedBoundary L}

variable (K d α) in
/-- The identity: a thin strip at each open and a thin annulus at each closed boundary. -/
def surfaceId [CommRing K] : SurfaceChains K d α α :=
  chainClass K d (CellList.relabelling α α (Equiv.refl _) (Equiv.refl _))

/-- A linear map applied to a signed sum of cells. -/
theorem map_signedSum_chainClass [CommRing K] {M : Type*} [AddCommGroup M] [Module K M]
    (F : SurfaceChains K d α β →ₗ[K] M) {g : CellList α β → M}
    {ts : List (ℤ × CellList α β)}
    (h : ∀ t ∈ ts, F (chainClass K d t.2) = g t.2) :
    F (signedSum K (chainClass K d) ts) = signedSum K g ts := by
  rw [map_signedSum]
  exact congrArg List.sum (List.map_congr_left fun t ht => congrArg _ (h t ht))

/-- The cell of the identity is a surface. -/
theorem isNodal_relabelling_refl (α : OpenClosedBoundary L) :
    (CellList.relabelling α α (Equiv.refl _) (Equiv.refl _)).IsNodal :=
  CellList.isNodal_relabelling α α _ _ (fun _ => rfl) fun _ => rfl

theorem surfaceId_mem [CommRing K] : surfaceId K d α ∈ chainsOfDegree K d α α 0 := by
  have h := chainClass_mem (K := K) (d := d)
    (CellList.relabelling α α (Equiv.refl _) (Equiv.refl _))
  rwa [CellList.degree_relabelling] at h

variable [Field K] [CharZero K]

open CellList (boundaryChain glueChain)

theorem boundaryChain_chainClass {l : CellList α β} (hl : l.IsNodal) :
    boundaryChain K d α β (chainClass K d l) = l.boundarySum K d := by
  rw [boundaryChain, extendToChains_eq_liftChains (CellList.respects_boundarySum K d),
    liftChains_chainClass _ hl]

theorem glueChain_chainClass {l : CellList α β} (hl : l.IsNodal) {r : CellList β γ}
    (hr : r.IsNodal) :
    glueChain K d α β γ (chainClass K d l) (chainClass K d r) = l.glueSum K d r := by
  rw [glueChain, extendToChains₂_eq_liftChains₂ (fun _ hr => CellList.respects_glueSum_left K d hr)
    fun _ hl => CellList.respects_glueSum_right K d hl, liftChains₂_chainClass _ _ hl hr]

theorem boundaryChain_boundaryChain (x : SurfaceChains K d α β) :
    boundaryChain K d α β (boundaryChain K d α β x) = 0 := by
  have h : boundaryChain K d α β ∘ₗ boundaryChain K d α β = 0 :=
    surfaceChains_ext fun l hl => by
      rw [LinearMap.comp_apply, boundaryChain_chainClass hl, CellList.boundarySum,
        map_signedSum_chainClass _ fun t ht =>
          boundaryChain_chainClass (CellList.isNodal_boundaryTerms d hl ht).1,
        CellList.signedSum_boundarySum_boundaryTerms K d l, LinearMap.zero_apply]
  exact DFunLike.congr_fun h x

theorem boundaryChain_mem {n : ℤ} {x : SurfaceChains K d α β}
    (hx : x ∈ chainsOfDegree K d α β n) :
    boundaryChain K d α β x ∈ chainsOfDegree K d α β (n - 1) :=
  mem_of_mem_chainsOfDegree _ _ (fun l hl e => by
    rw [boundaryChain_chainClass hl]
    exact e ▸ signedSum_mem_chainsOfDegree fun t ht =>
      (CellList.isNodal_boundaryTerms d hl ht).2) hx

theorem glueChain_mem {p q : ℤ} {x : SurfaceChains K d α β} {y : SurfaceChains K d β γ}
    (hx : x ∈ chainsOfDegree K d α β p) (hy : y ∈ chainsOfDegree K d β γ q) :
    glueChain K d α β γ x y ∈ chainsOfDegree K d α γ (p + q) :=
  mem_of_mem_chainsOfDegree ((glueChain K d α β γ).flip y) _ (fun l hl el =>
    mem_of_mem_chainsOfDegree (glueChain K d α β γ (chainClass K d l)) _ (fun r hr er => by
      rw [glueChain_chainClass hl hr]
      exact el ▸ er ▸ signedSum_mem_chainsOfDegree fun t ht =>
        CellList.degree_glueTerms hl hr d ht) hy) hx

theorem surfaceId_comp (x : SurfaceChains K d α β) :
    glueChain K d α α β (surfaceId K d α) x = x := by
  refine DFunLike.congr_fun (g := LinearMap.id) (surfaceChains_ext fun l hl => ?_) x
  rw [surfaceId, glueChain_chainClass (isNodal_relabelling_refl α) hl,
    CellList.glueSum_relabelling_left hl, LinearMap.id_apply]

theorem glueChain_id (x : SurfaceChains K d α β) :
    glueChain K d α β β x (surfaceId K d β) = x := by
  refine DFunLike.congr_fun (f := (glueChain K d α β β).flip (surfaceId K d β))
    (g := LinearMap.id) (surfaceChains_ext fun l hl => ?_) x
  rw [LinearMap.flip_apply, surfaceId,
    glueChain_chainClass hl (isNodal_relabelling_refl β),
    CellList.glueSum_relabelling_right hl, LinearMap.id_apply]

theorem glueChain_assoc (x : SurfaceChains K d α β) (y : SurfaceChains K d β γ)
    (z : SurfaceChains K d γ δ) :
    glueChain K d α γ δ (glueChain K d α β γ x y) z =
      glueChain K d α β δ x (glueChain K d β γ δ y z) := by
  refine DFunLike.congr_fun (g := glueChain K d α β δ x ∘ₗ glueChain K d β γ δ y)
    (surfaceChains_ext fun t ht => ?_) z
  refine DFunLike.congr_fun
    (f := (glueChain K d α γ δ).flip (chainClass K d t) ∘ₗ glueChain K d α β γ x)
    (g := glueChain K d α β δ x ∘ₗ (glueChain K d β γ δ).flip (chainClass K d t))
    (surfaceChains_ext fun r hr => ?_) y
  refine DFunLike.congr_fun
    (f := (glueChain K d α γ δ).flip (chainClass K d t) ∘ₗ
      (glueChain K d α β γ).flip (chainClass K d r))
    (g := (glueChain K d α β δ).flip
      (glueChain K d β γ δ (chainClass K d r) (chainClass K d t)))
    (surfaceChains_ext fun l hl => ?_) x
  simp only [LinearMap.comp_apply, LinearMap.flip_apply]
  rw [glueChain_chainClass hl hr, glueChain_chainClass hr ht]
  refine (map_signedSum_chainClass ((glueChain K d α γ δ).flip (chainClass K d t))
    (g := fun s => s.glueSum K d t) fun s hs =>
      glueChain_chainClass (CellList.isNodal_glueTerms hl hr d hs) ht).trans
    ((CellList.signedSum_glueSum_assoc K d hl hr ht).trans
      (map_signedSum_chainClass (glueChain K d α β δ (chainClass K d l)) fun s hs =>
        glueChain_chainClass hl (CellList.isNodal_glueTerms hr ht d hs)).symm)

theorem boundaryChain_glueChain (x : SurfaceChains K d α β) {q : ℤ}
    {y : SurfaceChains K d β γ} (hy : y ∈ chainsOfDegree K d β γ q) :
    boundaryChain K d α γ (glueChain K d α β γ x y) =
      glueChain K d α β γ x (boundaryChain K d β γ y) +
        ((q.negOnePow : ℤ) : K) • glueChain K d α β γ (boundaryChain K d α β x) y := by
  refine sub_eq_zero.1 ((Submodule.mem_bot K).1 (mem_of_mem_chainsOfDegree
    (boundaryChain K d α γ ∘ₗ glueChain K d α β γ x -
      (glueChain K d α β γ x ∘ₗ boundaryChain K d β γ +
        ((q.negOnePow : ℤ) : K) • glueChain K d α β γ (boundaryChain K d α β x)))
    ⊥ (fun r hr er => (Submodule.mem_bot K).2 (sub_eq_zero.2 ?_)) hy))
  refine DFunLike.congr_fun
    (f := boundaryChain K d α γ ∘ₗ (glueChain K d α β γ).flip (chainClass K d r))
    (g := (glueChain K d α β γ).flip (boundaryChain K d β γ (chainClass K d r)) +
      ((q.negOnePow : ℤ) : K) • ((glueChain K d α β γ).flip (chainClass K d r) ∘ₗ
        boundaryChain K d α β))
    (surfaceChains_ext fun l hl => ?_) x
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.add_apply, LinearMap.smul_apply]
  rw [glueChain_chainClass hl hr, boundaryChain_chainClass hl, boundaryChain_chainClass hr,
    CellList.glueSum, CellList.boundarySum, CellList.boundarySum,
    map_signedSum_chainClass (boundaryChain K d α γ) fun s hs =>
      boundaryChain_chainClass (CellList.isNodal_glueTerms hl hr d hs),
    CellList.signedSum_boundarySum_glueTerms K d hl hr, er]
  refine congrArg₂ _ (map_signedSum_chainClass (glueChain K d α β γ (chainClass K d l))
      fun s hs => glueChain_chainClass hl (CellList.isNodal_boundaryTerms d hr hs).1).symm
    (congrArg _ (map_signedSum_chainClass ((glueChain K d α β γ).flip (chainClass K d r))
      (g := fun s => s.glueSum K d r)
      fun s hs => glueChain_chainClass (CellList.isNodal_boundaryTerms d hl hs).1 hr).symm)

end Chains

/-- Costello's complexes `D^d(α, β)`, one for each pair of objects of `M_Λ`: the cellular chains of
the space `G(α, β)` of surfaces made of discs and annuli, with coefficients in `det^d`
(`ChainFactorization.OpenClosedTests.exists_cellularChains_equiv`).  They have the homology of the
moduli spaces of Riemann surfaces with coefficients in `det^d`: between any two boundaries if there
is a brane (`FurtherNotions.OpenClosedModuli.nonempty_homology_iso_of_nonempty`), from boundaries
without circles for every `Λ` (`Supplements.CellularModel.exists_isHomologyIso`), and the
categories that they form are quasi-isomorphic for every `Λ`
(`FurtherNotions.OpenClosedModuli.quasiIsomorphicOver_openClosedChains`).  A cell is graded by its
dimension plus `d` times the degree of the determinant line, and the boundary is the sum of the
degenerations of a surface.

Between stable cells the relations are changes of orientation alone
(`ChainFactorization.SurfaceCellsSanity.relation_iff_of_isSurface`), and the rules that absorb small
discs put no further relation on these (`FurtherTheory.Costello.bijective_ofStable`).

See more: costello-tcft-calabi-yau p.33
See more: costello-tcft-calabi-yau p.37
See more: costello-tcft-calabi-yau p.36
Convention: α may have incoming circles, each marked once, and d may be negative; there, outside the source's domain, the same rule holds. -/
abbrev CellChains (K : Type w) [Field K] [CharZero K] (d : ℤ) (L : Type u) :
    ComplexFamily.{w, max u w, u} K (OpenClosedBoundary L × OpenClosedBoundary L) where
  obj p := ModuleCat.of K (SurfaceChains K d p.1 p.2)
  deg p := chainsOfDegree K d p.1 p.2
  decomposition p := inferInstanceAs (DirectSum.Decomposition (chainsOfDegree K d p.1 p.2))
  d p := CellList.boundaryChain K d p.1 p.2
  d_mem := boundaryChain_mem
  d_d := boundaryChain_boundaryChain

/-- An object `(C, O, s, t)` of Costello's category `OC^d_Λ` over `K`: numbers of closed and open
boundaries, with the D-branes at the ends of the open ones.  These are also the objects of the
source's category of chains on the moduli spaces of surfaces, and the quasi-isomorphisms that join
the two categories respect them
(`FurtherNotions.OpenClosedModuli.quasiIsomorphicOver_openClosedChains`).  `K` and `d` only tell the
categories with different coefficients apart.

See more: costello-tcft-calabi-yau p.18
Convention: only the objects `(C, O, s, t)` of M_Λ, numbers of closed and open boundaries with branes at the ends of the open ones; `K` and `d` are tags, so that the categories with different coefficients and twists have different types of objects. -/
structure OpenClosed (K : Type w) (d : ℤ) (L : Type u) : Type u where
  /-- The numbers of boundaries and the branes at the ends of the open ones. -/
  boundary : OpenClosedBoundary L

namespace OpenClosed

variable {K : Type w} [Field K] [CharZero K] {d : ℤ} {L : Type u}

open CellList (boundaryChain glueChain)

/-- The category `OC^d_Λ`, in cellular form.  As a differential graded symmetric monoidal category
it is quasi-isomorphic to the source's `C_*(M_Λ, det^d)`, the category of chains on the moduli
spaces of Riemann surfaces with open and closed boundaries
(`FurtherNotions.OpenClosedModuli.quasiIsomorphicOver_openClosedChains`): the functors that join the two
are bijective on objects, take `(C, O, s, t)` to `(C, O, s, t)` and are isomorphisms on the homology
of all complexes of morphisms, so gluing agrees along open boundaries and along circles.

The morphisms from `α` to `β` are the chains of cells of open–closed surfaces from `α` to `β`,
composition is gluing along all boundaries in between and the identity consists of a thin strip at
each open and a thin annulus at each closed boundary.  For surfaces without incoming circles these
are the complexes `D^d(α, β)` of Definition 6.1.2 and Lemma 6.1.6.

See more: costello-tcft-calabi-yau p.18
See more: costello-tcft-calabi-yau p.20
See more: costello-tcft-calabi-yau p.34
Convention: `C_*(M_Λ, det^d)` in its standard cellular form, equivalent to it over the source's fields `K` of characteristic 0: cells `D^d` of §6 (6.1.7), incoming circles marked once, glued as black and white graphs (Egas Santander; Wahl–Westerland). -/
instance category : Category.{max u w} (OpenClosed K d L) where
  Hom X Y := SurfaceChains K d X.boundary Y.boundary
  id X := surfaceId K d X.boundary
  comp f g := glueChain K d _ _ _ f g
  id_comp := surfaceId_comp
  comp_id := glueChain_id
  assoc := glueChain_assoc

instance : Preadditive (OpenClosed K d L) where
  homGroup X Y := (inferInstance : AddCommGroup (SurfaceChains K d X.boundary Y.boundary))
  add_comp X Y Z f f' g :=
    LinearMap.congr_fun ((glueChain K d X.boundary Y.boundary Z.boundary).map_add f f') g
  comp_add X Y Z f g g' :=
    (glueChain K d X.boundary Y.boundary Z.boundary f).map_add g g'

instance : Linear K (OpenClosed K d L) where
  homModule X Y := (inferInstance : Module K (SurfaceChains K d X.boundary Y.boundary))
  smul_comp X Y Z r f g :=
    LinearMap.congr_fun ((glueChain K d X.boundary Y.boundary Z.boundary).map_smul r f) g
  comp_smul X Y Z f r g :=
    (glueChain K d X.boundary Y.boundary Z.boundary f).map_smul r g

/-- `OC^d_Λ` as a differential graded category: a cell is graded by its dimension plus `d` times
the degree of the determinant line, and the differential is the cellular boundary, which lowers
the degree by one.  For every `Λ` it is quasi-isomorphic, as a differential graded symmetric
monoidal category, to the source's category of chains on the moduli spaces of Riemann surfaces with
coefficients in `det^d` (`FurtherNotions.OpenClosedModuli.quasiIsomorphicOver_openClosedChains`): a
finite chain of symmetric monoidal functors joins the two and matches their objects `(C, O, s, t)`,
each functor bijective on objects and an isomorphism on the homology of the complexes of morphisms.
So all gluing agrees on homology, along circles, too.

The monoidal product, disjoint union of surfaces, is `OpenClosed.disjointUnion`.  The theorem on
Hochschild homology is also proved over the chains on the moduli spaces themselves
(`ChainFactorization.moduliClosedSector_iso_hochschild`). It is quasi-isomorphic to the category of
chains on the moduli spaces of Riemann surfaces with open and closed boundaries
(`FurtherNotions.OpenClosedModuli.quasiIsomorphic_openClosedChains`).

See more: costello-tcft-calabi-yau p.20
See more: costello-tcft-calabi-yau p.33
See more: costello-tcft-calabi-yau p.7
Convention: the dg structure; the monoidal one is `OpenClosed.disjointUnion`; the complexes of `OpenClosed.category`: over the source's fields `K` of characteristic 0 the standard cellular form of `C_*(M_Λ, det^d)`. The first surface is written first, so `d (f ≫ g) = f ≫ d g + (-1)^|g| d f ≫ g`. -/
instance chainDGCategory : ChainDGCategory K (OpenClosed K d L) where
  homDeg X Y := (CellChains K d L).deg (X.boundary, Y.boundary)
  decomposition X Y := (CellChains K d L).decomposition (X.boundary, Y.boundary)
  d X Y := (CellChains K d L).d (X.boundary, Y.boundary)
  d_mem := boundaryChain_mem
  d_d := boundaryChain_boundaryChain
  id_mem _ := surfaceId_mem
  comp_mem := glueChain_mem
  d_comp {X Y Z q} f {g} hg := by
    rw [Units.smul_def, ← Int.cast_smul_eq_zsmul K]
    exact boundaryChain_glueChain f hg

end OpenClosed

end ChainFactorization

end
