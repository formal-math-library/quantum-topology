/-
Disjoint union as the symmetric monoidal structure of Costello's category of open–closed surfaces.
-/
import Canon.CategoryTheory.Linear.DGSymmetricMonoidal.Strict
import Canon.ChainFactorization.OpenClosedCategory
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.CutGraft
import Canon.Lemmas.ChainFactorization.Cellular.GlueRelabelling
import Canon.Lemmas.ChainFactorization.Cellular.GlueRelabellingRight
import Canon.Lemmas.ChainFactorization.CellularUnion.GlueUnion
import Canon.Lemmas.ChainFactorization.CellularUnion.Identifications

/-!
# Disjoint union on `OC^d_Λ`

The category `OC^d_Λ` is a differential graded symmetric monoidal category under disjoint union of
boundary types and of surfaces, strictly monoidal with the empty boundary type as unit.
Rebracketing and exchange of unions are given by the surfaces of strips and annuli of the
corresponding identifications of boundaries; those that keep every position are identities.

## Main definitions

* `ChainFactorization.OpenClosed.relabelIso`: the isomorphism of an identification of boundaries.
* `ChainFactorization.OpenClosed.empty`: the empty boundary type.
* `ChainFactorization.OpenClosed.disjointUnion`: the structure of a strict differential graded
  symmetric monoidal category with the empty boundary type as unit.
-/

universe w u

noncomputable section

namespace ChainFactorization

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory
open CellList (boundaryChain glueChain)

section Chains

variable {K : Type w} {d : ℤ} {L : Type u} {α α' α'' β β' β'' γ γ' : OpenClosedBoundary L}

open CellList (unionChains unionChains_chainClass)

/-- The chain of strips and thin annuli of an identification of boundaries. -/
def surfaceRelabel (K : Type w) [CommRing K] (d : ℤ) (e : BoundaryIso α β) :
    SurfaceChains K d α β :=
  chainClass K d (CellList.relabelling α β e.closed e.intervals)

theorem isNodal_relabelling_iso (e : BoundaryIso α β) :
    (CellList.relabelling α β e.closed e.intervals).IsNodal :=
  CellList.isNodal_relabelling _ _ _ _ e.src_eq e.tgt_eq

theorem surfaceRelabel_mem [CommRing K] (e : BoundaryIso α β) :
    surfaceRelabel K d e ∈ chainsOfDegree K d α β 0 := by
  have h := chainClass_mem (K := K) (d := d) (CellList.relabelling α β e.closed e.intervals)
  rwa [CellList.degree_relabelling] at h

theorem surfaceRelabel_refl [CommRing K] :
    surfaceRelabel K d (BoundaryIso.refl α) = surfaceId K d α := rfl

theorem unionChains_surfaceRelabel [CommRing K] (e : BoundaryIso α α')
    (f : BoundaryIso β β') :
    unionChains K d α α' β β' (surfaceRelabel K d e) (surfaceRelabel K d f) =
      surfaceRelabel K d (e.union f) :=
  (unionChains_chainClass _ _).trans (CellList.chainClass_disjointUnion_relabelling e f)

theorem unionChains_mem [CommRing K] {p q : ℤ} {f : SurfaceChains K d α α'}
    {g : SurfaceChains K d β β'} (hf : f ∈ chainsOfDegree K d α α' p)
    (hg : g ∈ chainsOfDegree K d β β' q) :
    unionChains K d α α' β β' f g ∈ chainsOfDegree K d (α.union β) (α'.union β') (p + q) :=
  mem_of_mem_chainsOfDegree ((unionChains K d α α' β β').flip g) _ (fun l _ el =>
    mem_of_mem_chainsOfDegree (unionChains K d α α' β β' (chainClass K d l)) _ (fun r _ er => by
      rw [unionChains_chainClass]
      exact el ▸ er ▸ CellList.degree_disjointUnion l r d ▸ chainClass_mem _) hg) hf

variable [Field K] [CharZero K]

theorem boundaryChain_surfaceRelabel (e : BoundaryIso α β) :
    boundaryChain K d α β (surfaceRelabel K d e) = 0 := by
  rw [surfaceRelabel, boundaryChain_chainClass (isNodal_relabelling_iso e),
    CellList.boundarySum, CellList.boundaryTerms_relabelling, signedSum_nil]

theorem glueChain_surfaceRelabel (e : BoundaryIso α β) (f : BoundaryIso β γ) :
    glueChain K d α β γ (surfaceRelabel K d e) (surfaceRelabel K d f) =
      surfaceRelabel K d (e.trans f) := by
  rw [surfaceRelabel, surfaceRelabel,
    glueChain_chainClass (isNodal_relabelling_iso e) (isNodal_relabelling_iso f),
    CellList.glueSum_relabelling_iso_right f (isNodal_relabelling_iso e),
    CellList.chainClass_reindex_relabelling, surfaceRelabel]

theorem boundaryChain_unionChains {p : ℤ} {f : SurfaceChains K d α α'}
    (g : SurfaceChains K d β β') (hf : f ∈ chainsOfDegree K d α α' p) :
    boundaryChain K d _ _ (unionChains K d α α' β β' f g) =
      unionChains K d α α' β β' (boundaryChain K d α α' f) g +
        ((p.negOnePow : ℤ) : K) •
          unionChains K d α α' β β' f (boundaryChain K d β β' g) := by
  refine sub_eq_zero.1 ((Submodule.mem_bot K).1 (mem_of_mem_chainsOfDegree
    (boundaryChain K d _ _ ∘ₗ (unionChains K d α α' β β').flip g -
      ((unionChains K d α α' β β').flip g ∘ₗ boundaryChain K d α α' +
        ((p.negOnePow : ℤ) : K) •
          (unionChains K d α α' β β').flip (boundaryChain K d β β' g)))
    ⊥ (fun l hl el => (Submodule.mem_bot K).2 (sub_eq_zero.2 ?_)) hf))
  refine DFunLike.congr_fun
    (f := boundaryChain K d _ _ ∘ₗ unionChains K d α α' β β' (chainClass K d l))
    (g := unionChains K d α α' β β' (boundaryChain K d α α' (chainClass K d l)) +
      ((p.negOnePow : ℤ) : K) •
        (unionChains K d α α' β β' (chainClass K d l) ∘ₗ boundaryChain K d β β'))
    (surfaceChains_ext fun r hr => ?_) g
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply]
  rw [unionChains_chainClass, boundaryChain_chainClass (hl.disjointUnion hr),
    CellList.boundarySum_disjointUnion, boundaryChain_chainClass hl,
    boundaryChain_chainClass hr, CellList.boundarySum, CellList.boundarySum, el]
  exact congrArg₂ (· + ((p.negOnePow : ℤ) : K) • ·)
    (map_signedSum_chainClass ((unionChains K d α α' β β').flip (chainClass K d r))
      (g := fun t => chainClass K d (t.disjointUnion r))
      fun t _ => unionChains_chainClass t.2 r).symm
    (map_signedSum_chainClass (unionChains K d α α' β β' (chainClass K d l))
      fun t _ => unionChains_chainClass l t.2).symm

theorem glueChain_unionChains {p q : ℤ} {f : SurfaceChains K d α α'}
    (f' : SurfaceChains K d α' α'') (g : SurfaceChains K d β β')
    {g' : SurfaceChains K d β' β''} (hf : f ∈ chainsOfDegree K d α α' p)
    (hg' : g' ∈ chainsOfDegree K d β' β'' q) :
    glueChain K d _ _ _ (unionChains K d α α' β β' f g) (unionChains K d α' α'' β' β'' f' g') =
      (((p * q).negOnePow : ℤ) : K) • unionChains K d α α'' β β''
        (glueChain K d α α' α'' f f') (glueChain K d β β' β'' g g') := by
  let C := glueChain K d (α.union β) (α'.union β') (α''.union β'')
  let U := unionChains K d α α' β β'
  let U' := unionChains K d α' α'' β' β''
  let V := unionChains K d α α'' β β''
  let A := glueChain K d α α' α''
  let B := glueChain K d β β' β''
  let c : K := (((p * q).negOnePow : ℤ) : K)
  show C (U f g) (U' f' g') = c • V (A f f') (B g g')
  refine sub_eq_zero.1 ((Submodule.mem_bot K).1 (mem_of_mem_chainsOfDegree
    (C.flip (U' f' g') ∘ₗ U.flip g - c • (V.flip (B g g') ∘ₗ A.flip f'))
    ⊥ (fun l hl el => (Submodule.mem_bot K).2 (sub_eq_zero.2 ?_)) hf))
  refine DFunLike.congr_fun (f := C.flip (U' f' g') ∘ₗ U (chainClass K d l))
    (g := c • (V (A (chainClass K d l) f') ∘ₗ B.flip g'))
    (surfaceChains_ext fun l' hl' => ?_) g
  refine DFunLike.congr_fun (f := C (U (chainClass K d l) (chainClass K d l')) ∘ₗ U'.flip g')
    (g := c • (V.flip (B (chainClass K d l') g') ∘ₗ A (chainClass K d l)))
    (surfaceChains_ext fun r hr => ?_) f'
  refine sub_eq_zero.1 ((Submodule.mem_bot K).1 (mem_of_mem_chainsOfDegree
    (C (U (chainClass K d l) (chainClass K d l')) ∘ₗ U' (chainClass K d r) -
      c • (V (A (chainClass K d l) (chainClass K d r)) ∘ₗ B (chainClass K d l')))
    ⊥ (fun r' hr' er' => (Submodule.mem_bot K).2 (sub_eq_zero.2 ?_)) hg'))
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, C, U, U', V, A, B, c]
  rw [unionChains_chainClass, unionChains_chainClass,
    glueChain_chainClass (hl.disjointUnion hl') (hr.disjointUnion hr'),
    glueChain_chainClass hl hr, glueChain_chainClass hl' hr',
    CellList.glueSum_disjointUnion hl hr hl' hr', el, er']

theorem glueChain_unionChains_assoc (f : SurfaceChains K d α α') (g : SurfaceChains K d β β')
    (h : SurfaceChains K d γ γ') :
    glueChain K d ((α.union β).union γ) _ _
        (unionChains K d _ _ γ γ' (unionChains K d α α' β β' f g) h)
        (surfaceRelabel K d (BoundaryIso.assoc α' β' γ')) =
      glueChain K d _ _ (α'.union (β'.union γ'))
        (surfaceRelabel K d (BoundaryIso.assoc α β γ))
        (unionChains K d α α' _ _ f (unionChains K d β β' γ γ' g h)) := by
  let C := (glueChain K d ((α.union β).union γ) _ _).flip
    (surfaceRelabel K d (BoundaryIso.assoc α' β' γ'))
  let C' := glueChain K d _ _ (α'.union (β'.union γ'))
    (surfaceRelabel K d (BoundaryIso.assoc α β γ))
  let U := unionChains K d α α' β β'
  let U₁ := unionChains K d (α.union β) (α'.union β') γ γ'
  let V := unionChains K d β β' γ γ'
  let V₁ := unionChains K d α α' (β.union γ) (β'.union γ')
  show C (U₁ (U f g) h) = C' (V₁ f (V g h))
  refine DFunLike.congr_fun (f := C ∘ₗ U₁ (U f g)) (g := C' ∘ₗ V₁ f ∘ₗ V g)
    (surfaceChains_ext fun s hs => ?_) h
  refine DFunLike.congr_fun (f := C ∘ₗ U₁.flip (chainClass K d s) ∘ₗ U f)
    (g := C' ∘ₗ V₁ f ∘ₗ V.flip (chainClass K d s)) (surfaceChains_ext fun r hr => ?_) g
  refine DFunLike.congr_fun
    (f := C ∘ₗ U₁.flip (chainClass K d s) ∘ₗ U.flip (chainClass K d r))
    (g := C' ∘ₗ V₁.flip (V (chainClass K d r) (chainClass K d s)))
    (surfaceChains_ext fun l hl => ?_) f
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, C, C', U, U₁, V, V₁, surfaceRelabel]
  rw [unionChains_chainClass, unionChains_chainClass, unionChains_chainClass,
    unionChains_chainClass,
    glueChain_chainClass ((hl.disjointUnion hr).disjointUnion hs) (isNodal_relabelling_iso _),
    glueChain_chainClass (isNodal_relabelling_iso _) (hl.disjointUnion (hr.disjointUnion hs)),
    CellList.glueSum_relabelling_iso_right _ ((hl.disjointUnion hr).disjointUnion hs),
    CellList.glueSum_relabelling_iso_left _ (hl.disjointUnion (hr.disjointUnion hs))]
  have key := CellList.chainClass_reindex_congr (BoundaryIso.assoc α β γ).symm (BoundaryIso.refl _)
    ((CellList.chainClass_reindex_assoc (K := K) (d := d) l r s).trans (chains_one_smul _).symm)
  rwa [CellList.reindex_reindex, BoundaryIso.self_trans_symm, BoundaryIso.trans_refl,
    chains_one_smul] at key

theorem glueChain_unionChains_swap {p q : ℤ} {f : SurfaceChains K d α α'}
    {g : SurfaceChains K d β β'} (hf : f ∈ chainsOfDegree K d α α' p)
    (hg : g ∈ chainsOfDegree K d β β' q) :
    glueChain K d (α.union β) _ _ (unionChains K d α α' β β' f g)
        (surfaceRelabel K d (BoundaryIso.swap α' β')) =
      (((p * q).negOnePow : ℤ) : K) • glueChain K d _ _ (β'.union α')
        (surfaceRelabel K d (BoundaryIso.swap α β)) (unionChains K d β β' α α' g f) := by
  let C := (glueChain K d (α.union β) _ _).flip (surfaceRelabel K d (BoundaryIso.swap α' β'))
  let C' := glueChain K d _ _ (β'.union α') (surfaceRelabel K d (BoundaryIso.swap α β))
  let U := unionChains K d α α' β β'
  let V := unionChains K d β β' α α'
  let c : K := (((p * q).negOnePow : ℤ) : K)
  show C (U f g) = c • C' (V g f)
  refine sub_eq_zero.1 ((Submodule.mem_bot K).1 (mem_of_mem_chainsOfDegree
    (C ∘ₗ U.flip g - c • (C' ∘ₗ V g))
    ⊥ (fun l hl el => (Submodule.mem_bot K).2 (sub_eq_zero.2 ?_)) hf))
  refine sub_eq_zero.1 ((Submodule.mem_bot K).1 (mem_of_mem_chainsOfDegree
    (C ∘ₗ U (chainClass K d l) - c • (C' ∘ₗ V.flip (chainClass K d l)))
    ⊥ (fun r hr er => (Submodule.mem_bot K).2 (sub_eq_zero.2 ?_)) hg))
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.flip_apply, C, C', U, V, c,
    surfaceRelabel]
  rw [unionChains_chainClass, unionChains_chainClass,
    glueChain_chainClass (hl.disjointUnion hr) (isNodal_relabelling_iso _),
    glueChain_chainClass (isNodal_relabelling_iso _) (hr.disjointUnion hl),
    CellList.glueSum_relabelling_iso_right _ (hl.disjointUnion hr),
    CellList.glueSum_relabelling_iso_left _ (hr.disjointUnion hl)]
  have key := CellList.chainClass_reindex_congr (BoundaryIso.swap α β).symm (BoundaryIso.refl _)
    (CellList.chainClass_reindex_swap (K := K) (d := d) l r)
  rwa [CellList.reindex_reindex, BoundaryIso.self_trans_symm, BoundaryIso.trans_refl, el, er]
    at key

end Chains

namespace OpenClosed

variable {K : Type w} {d : ℤ} {L : Type u}

/-- The object with no boundary. -/
def empty (K : Type w) (d : ℤ) (L : Type u) : OpenClosed K d L :=
  ⟨⟨0, 0, Fin.elim0, Fin.elim0⟩⟩

/-- An identification that keeps every position identifies equal boundary types. -/
theorem boundary_eq {α β : OpenClosedBoundary L} (e : BoundaryIso α β)
    (hc : ∀ c, (e.closed c).val = c.val) (ho : ∀ o, (e.intervals o).val = o.val) : α = β := by
  obtain ⟨C, O, s, t⟩ := α
  obtain ⟨C', O', s', t'⟩ := β
  obtain rfl : C = C' := Fin.equiv_iff_eq.1 ⟨e.closed⟩
  obtain rfl : O = O' := Fin.equiv_iff_eq.1 ⟨e.intervals⟩
  have h : ∀ o, e.intervals o = o := fun o => Fin.ext (ho o)
  exact congrArg₂ (OpenClosedBoundary.mk C O) (funext fun o => by simpa [h] using (e.src_eq o).symm)
    (funext fun o => by simpa [h] using (e.tgt_eq o).symm)

/-- The empty boundary type on the left changes no boundary. -/
def unitLeftIso (X : OpenClosed K d L) :
    BoundaryIso ((empty K d L).boundary.union X.boundary) X.boundary where
  closed := finCongr (Nat.zero_add _)
  intervals := finCongr (Nat.zero_add _)
  src_eq o := by
    induction o using Fin.addCases with
    | left i => exact i.elim0
    | right i => simp [OpenClosedBoundary.union, empty]; rfl
  tgt_eq o := by
    induction o using Fin.addCases with
    | left i => exact i.elim0
    | right i => simp [OpenClosedBoundary.union, empty]; rfl

/-- The exchange with the empty boundary type keeps every position. -/
theorem swap_empty_val (X : OpenClosed K d L) :
    (∀ c, ((BoundaryIso.swap X.boundary (empty K d L).boundary).closed c).val = c.val) ∧
      ∀ o, ((BoundaryIso.swap X.boundary (empty K d L).boundary).intervals o).val = o.val := by
  have he : (empty K d L).boundary.numClosed = 0 ∧ (empty K d L).boundary.numOpen = 0 := ⟨rfl, rfl⟩
  refine ⟨fun c => ?_, fun o => ?_⟩
  · have : c.val < X.boundary.numClosed + 0 := c.isLt
    rw [BoundaryIso.swap_closed_val]
    split_ifs <;> omega
  · have : o.val < X.boundary.numOpen + 0 := o.isLt
    rw [BoundaryIso.swap_intervals_val]
    split_ifs <;> omega

variable [Field K] [CharZero K]

/-- The isomorphism given by an identification of boundaries: its strips and thin annuli. -/
def relabelIso {X Y : OpenClosed K d L} (e : BoundaryIso X.boundary Y.boundary) : X ≅ Y where
  hom := surfaceRelabel K d e
  inv := surfaceRelabel K d e.symm
  hom_inv_id := by
    refine (glueChain_surfaceRelabel e e.symm).trans ?_
    rw [BoundaryIso.self_trans_symm, surfaceRelabel_refl]
    rfl
  inv_hom_id := by
    refine (glueChain_surfaceRelabel e.symm e).trans ?_
    rw [BoundaryIso.symm_trans_self, surfaceRelabel_refl]
    rfl

/-- The fields of disjoint union that concern unions, rebracketing and exchange. -/
@[implicit_reducible]
def unionStructure : DGSymmetricMonoidalCategory K (OpenClosed K d L) where
  tensorObj X Y := ⟨X.boundary.union Y.boundary⟩
  tensorHom {X X' Y Y'} :=
    CellList.unionChains K d X.boundary X'.boundary Y.boundary Y'.boundary
  tensorHom_mem := unionChains_mem
  d_tensorHom g hf := by
    rw [Units.smul_def, ← Int.cast_smul_eq_zsmul K]
    exact boundaryChain_unionChains g hf
  tensorHom_id X Y := by
    show CellList.unionChains K d _ _ _ _ (surfaceId K d _) (surfaceId K d _) = surfaceId K d _
    have h := unionChains_surfaceRelabel (K := K) (d := d) (BoundaryIso.refl X.boundary)
      (BoundaryIso.refl Y.boundary)
    rwa [BoundaryIso.union_refl_refl, surfaceRelabel_refl, surfaceRelabel_refl,
      surfaceRelabel_refl] at h
  tensorHom_comp {X X' X'' Y Y' Y'' p q f} f' g {g'} hf hg' := by
    rw [Units.smul_def, ← Int.cast_smul_eq_zsmul K]
    exact glueChain_unionChains (α := X.boundary) (α' := X'.boundary) (α'' := X''.boundary)
      (β := Y.boundary) (β' := Y'.boundary) (β'' := Y''.boundary) (p := p) (q := q)
      (f := f) (g' := g') f' g hf hg'
  associator X Y Z := relabelIso (BoundaryIso.assoc X.boundary Y.boundary Z.boundary)
  associator_mem _ _ _ := ⟨surfaceRelabel_mem _, boundaryChain_surfaceRelabel _⟩
  associator_naturality := glueChain_unionChains_assoc
  braiding X Y := relabelIso (BoundaryIso.swap X.boundary Y.boundary)
  braiding_mem _ _ := ⟨surfaceRelabel_mem _, boundaryChain_surfaceRelabel _⟩
  braiding_naturality hf hg := by
    rw [Units.smul_def, ← Int.cast_smul_eq_zsmul K]
    exact glueChain_unionChains_swap hf hg
  pentagon W X Y Z := by
    show glueChain K d _ _ _ (CellList.unionChains K d _ _ _ _ (surfaceRelabel K d _)
        (surfaceId K d _)) (glueChain K d _ _ _ (surfaceRelabel K d _)
        (CellList.unionChains K d _ _ _ _ (surfaceId K d _)
          (surfaceRelabel K d _))) =
      glueChain K d _ _ _ (surfaceRelabel K d _) (surfaceRelabel K d _)
    simp only [← surfaceRelabel_refl]
    rw [unionChains_surfaceRelabel, unionChains_surfaceRelabel, glueChain_surfaceRelabel,
      glueChain_surfaceRelabel, glueChain_surfaceRelabel]
    exact congrArg _ ((BoundaryIso.trans_assoc _ _ _).symm.trans BoundaryIso.assoc_pentagon)
  hexagon X Y Z := by
    show glueChain K d _ _ _ (surfaceRelabel K d _) (glueChain K d _ _ _ (surfaceRelabel K d _)
        (surfaceRelabel K d _)) = glueChain K d _ _ _ (CellList.unionChains K d _ _ _ _
        (surfaceRelabel K d _) (surfaceId K d _))
        (glueChain K d _ _ _ (surfaceRelabel K d _) (CellList.unionChains K d _ _ _ _
          (surfaceId K d _) (surfaceRelabel K d _)))
    simp only [← surfaceRelabel_refl]
    rw [unionChains_surfaceRelabel, unionChains_surfaceRelabel, glueChain_surfaceRelabel,
      glueChain_surfaceRelabel, glueChain_surfaceRelabel, glueChain_surfaceRelabel]
    exact congrArg _ (((BoundaryIso.trans_assoc _ _ _).symm.trans BoundaryIso.swap_hexagon).trans
      (BoundaryIso.trans_assoc _ _ _))
  symmetry X Y := by
    refine (glueChain_surfaceRelabel _ _).trans ?_
    rw [BoundaryIso.swap_trans_swap, surfaceRelabel_refl]
    rfl

/-- Strips and thin annuli that keep every position are the identity. -/
theorem relabelIso_eq_eqToHom {X Y : OpenClosed K d L} (e : BoundaryIso X.boundary Y.boundary)
    (hc : ∀ c, (e.closed c).val = c.val) (ho : ∀ o, (e.intervals o).val = o.val) :
    ∃ h : X = Y, (relabelIso e).hom = eqToHom h := by
  obtain ⟨α⟩ := X
  obtain ⟨β⟩ := Y
  obtain rfl : α = β := boundary_eq e hc ho
  refine ⟨rfl, ?_⟩
  obtain rfl : e = BoundaryIso.refl α := BoundaryIso.ext_apply hc ho
  exact surfaceRelabel_refl

/-- A union with the empty surface on the left is the surface itself, up to the numbering. -/
theorem unionChains_empty {X Y : OpenClosed K d L} (f : X ⟶ Y) :
    glueChain K d _ _ _
        (CellList.unionChains K d _ _ _ _ (surfaceId K d (empty K d L).boundary) f)
        (surfaceRelabel K d (unitLeftIso Y)) =
      glueChain K d _ _ _ (surfaceRelabel K d (unitLeftIso X)) f := by
  refine DFunLike.congr_fun
    (f := (glueChain K d _ _ _).flip (surfaceRelabel K d (unitLeftIso Y)) ∘ₗ
      CellList.unionChains K d _ _ _ _ (surfaceId K d (empty K d L).boundary))
    (g := glueChain K d _ _ _ (surfaceRelabel K d (unitLeftIso X)))
    (surfaceChains_ext fun l hl => ?_) f
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, surfaceId, surfaceRelabel]
  rw [CellList.unionChains_chainClass,
    glueChain_chainClass
      ((isNodal_relabelling_refl (empty K d L).boundary).disjointUnion hl)
      (isNodal_relabelling_iso _),
    glueChain_chainClass (isNodal_relabelling_iso _) hl,
    CellList.glueSum_relabelling_iso_right _
      ((isNodal_relabelling_refl (empty K d L).boundary).disjointUnion hl),
    CellList.glueSum_relabelling_iso_left _ hl]
  rw [← chainClass_map_mapSlots_of_injOn (g := fun a => 2 * a + 1)
    (hl.reindex (unitLeftIso X).symm (BoundaryIso.refl Y.boundary)) fun a _ b _ h => by
      simpa using h]
  refine congrArg _ ?_
  have e : CellList.relabelling (empty K d L).boundary (empty K d L).boundary (Equiv.refl _)
      (Equiv.refl _) = [] := rfl
  simp only [e, CellList.disjointUnion_eq, CellList.reindex, List.map_nil, List.nil_append,
    List.map_map]
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp_apply, CellList.rightItem]
  erw [CellItem.transport_transport, CellItem.mapSlots_transport]
  refine CellItem.transport_congr (fun a => rfl) (fun a => ?_) (fun a => ?_) (fun a => ?_)
    (fun a => ?_) x <;>
  exact Fin.ext (by
    dsimp [unitLeftIso, empty, BoundaryIso.refl, BoundaryIso.symm, OpenClosedBoundary.union,
      finCongr, Fin.natAdd, Fin.cast, DFunLike.coe, EquivLike.coe, Equiv.refl]
    try omega)

section Strict

attribute [local instance] unionStructure

/-- Rebracketing a union is the identity of one object. -/
theorem associator_eq_eqToHom (X Y Z : OpenClosed K d L) :
    ∃ h : tensorObj (R := K) (tensorObj (R := K) X Y) Z =
        tensorObj (R := K) X (tensorObj (R := K) Y Z),
      (associator (R := K) X Y Z).hom = eqToHom h :=
  relabelIso_eq_eqToHom (BoundaryIso.assoc X.boundary Y.boundary Z.boundary)
    (fun _ => rfl) fun _ => rfl

/-- A union with the empty boundary type on the left is the object itself. -/
theorem unitLeft_eq_eqToHom (X : OpenClosed K d L) :
    ∃ h : tensorObj (R := K) (empty K d L) X = X,
      (relabelIso (X := tensorObj (R := K) (empty K d L) X) (Y := X) (unitLeftIso X)).hom =
        eqToHom h :=
  relabelIso_eq_eqToHom _ (fun _ => rfl) fun _ => rfl

/-- The exchange with the empty boundary type is an identity. -/
theorem braiding_empty_eq_eqToHom (X : OpenClosed K d L) :
    ∃ h : tensorObj (R := K) X (empty K d L) = tensorObj (R := K) (empty K d L) X,
      (braiding (R := K) X (empty K d L)).hom = eqToHom h :=
  relabelIso_eq_eqToHom (BoundaryIso.swap X.boundary (empty K d L).boundary)
    (swap_empty_val X).1 (swap_empty_val X).2

/-- The union of the empty surface with a surface is that surface. -/
theorem tensorHom_empty_left {X Y : OpenClosed K d L} (f : X ⟶ Y) :
    tensorHom (R := K) (𝟙 (empty K d L)) f ≫ eqToHom (unitLeft_eq_eqToHom Y).fst =
      eqToHom (unitLeft_eq_eqToHom X).fst ≫ f := by
  rw [← (unitLeft_eq_eqToHom Y).snd, ← (unitLeft_eq_eqToHom X).snd]
  exact unionChains_empty f

/-- The union of a surface with the empty surface is that surface. -/
theorem tensorHom_empty_right {X Y : OpenClosed K d L} (f : X ⟶ Y) :
    tensorHom (R := K) f (𝟙 (empty K d L)) ≫
        eqToHom ((braiding_empty_eq_eqToHom Y).fst.trans (unitLeft_eq_eqToHom Y).fst) =
      eqToHom ((braiding_empty_eq_eqToHom X).fst.trans (unitLeft_eq_eqToHom X).fst) ≫ f := by
  induction f using DirectSum.Decomposition.inductionOn
      (ChainDGCategory.homDeg (R := K) X Y) with
  | zero => simp
  | @homogeneous p f =>
    have h := braiding_naturality (R := K) f.2
      (ChainDGCategory.id_mem (R := K) (empty K d L))
    rw [mul_zero, Int.negOnePow_zero, one_smul, (braiding_empty_eq_eqToHom X).snd,
      (braiding_empty_eq_eqToHom Y).snd] at h
    rw [← eqToHom_trans (braiding_empty_eq_eqToHom Y).fst (unitLeft_eq_eqToHom Y).fst,
      ← Category.assoc, h, Category.assoc, tensorHom_empty_left, ← Category.assoc, eqToHom_trans]
  | add f g hf hg => simp only [map_add, LinearMap.add_apply, Preadditive.add_comp,
      Preadditive.comp_add, hf, hg]

end Strict

/-- The category `OC^d_Λ` is differential graded symmetric monoidal under disjoint union of
boundary types and of surfaces, strictly monoidal with the empty boundary type as unit;
rebracketing and exchange are strips and thin annuli.

See more: costello-tcft-calabi-yau p.18
See more: costello-tcft-calabi-yau p.20
Convention: in the cellular model a union lists the boundaries and cells of its first factor first, so it carries no sign; composing unions then gives the Koszul sign. As in the source, it is strict: the associator is the identity of equal bracketings and the empty type a two-sided unit. -/
instance disjointUnion : StrictUnitalDGSymmetricMonoidalCategory K (OpenClosed K d L) where
  toDGSymmetricMonoidalCategory := unionStructure
  tensor_assoc X Y Z := (associator_eq_eqToHom X Y Z).fst
  associator_eq X Y Z := (associator_eq_eqToHom X Y Z).snd
  unit := empty K d L
  unit_tensor X := (unitLeft_eq_eqToHom X).fst
  tensor_unit X := (braiding_empty_eq_eqToHom X).fst.trans (unitLeft_eq_eqToHom X).fst
  unit_tensorHom f := tensorHom_empty_left f
  tensorHom_unit f := tensorHom_empty_right f
  braiding_unit X := (braiding_empty_eq_eqToHom X).snd

end OpenClosed

end ChainFactorization

end
