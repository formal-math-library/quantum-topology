/-
The total bigraded gl_N homology of a drawn diagram, and the maps of chain maps on it.
-/
import Canon.LinkPoly.FoamEvaluation.Homology

/-!
# Khovanov–Rozansky homology of a drawn diagram, with maps

The homology at `x₁ = … = x_N = 0` with coefficients in a ring `k` of the foam complex of a drawn
diagram, all bidegrees together, and the map that a chain map of the complexes over symmetric
polynomials induces on it.

## Main definitions

* `FoamCat.KhR N k D`: the bigraded homology, all bidegrees together; one bidegree is
  `Supplements.BidegreeKhR`.
* `FoamCat.GradedChainMap N D D' d`: chain maps over symmetric polynomials that raise `q` by `d`.
* `FoamCat.GradedChainMap.homologyMap`: the induced map on homology.
* `FoamCat.GradedChainMap.IsHomotopyInverse`: being inverse up to homotopy keeping the degrees.
-/

open GlFoam CategoryTheory TensorProduct
open scoped DirectSum

/-- The homology of a drawn diagram at `x₁ = … = x_N = 0` with coefficients in `k` in the bidegree
`(i, j)`, in the degrees that Reidemeister moves keep. -/
abbrev Supplements.BidegreeKhR (N : ℕ) (k : Type) [CommRing k] (D : DrawnDiagram) (i j : ℤ) :
    Type :=
  (D.specialHomology N ℤ k i j : Type)

open Supplements

namespace FoamCat

set_option maxSynthPendingDepth 3

variable (N : ℕ) (k : Type) [CommRing k]

/-- `N - 1` times the writhe of the diagram. -/
noncomputable def KhR.shift (D : DrawnDiagram) : ℤ :=
  ((N : ℤ) - 1) * ∑ c, D.crossingSign c

/-- The `gl_N` Khovanov–Rozansky homology of a drawn link diagram with coefficients in `k`, all
bidegrees `(i, j)`, homological and quantum, together.  It is the foam construction in its two
steps: the cube of crossing complexes of webs and foams (`GlFoam.DrawnDiagram.Chain`,
`GlFoam.DrawnDiagram.differential`), evaluated by the functor of foams out of the empty web at
`x₁ = … = x_N = 0`, whose value on a web is its state space there, and the homology of the
resulting complex of abelian groups after extending the coefficients from `ℤ` to `k`.

The quantum degree is that of the crossing complexes with `q` at the thick positive and `q⁻¹` at the
thick negative web, the degree of the blackboard framed link: `specialHomology` has the degree that
Reidemeister moves keep, which is larger by `(N - 1) w`, with `w` the writhe.  This is for links of
colour `1`, as in the sources; diagrams with other colours have the same shift, as a default.

See more: mww-invariants-4-manifolds p.10
See more: mww-invariants-4-manifolds p.12
See more: mww-invariants-4-manifolds p.11
See more: khovanov-rozansky-matrix-factorizations-i p.82
Convention: q is MWW's, that of their crossing complexes; `specialHomology` has Khovanov–Rozansky's (Fig. 46), which is larger by (N-1)w, so its index is moved by this, for other colours than MWW's colour 1 too. MWW have k = ℤ; a ring k is extended to at chain level. Value on a diagram; maps separate. -/
def KhR (D : DrawnDiagram) : Type :=
  ⨁ p : ℤ × ℤ, BidegreeKhR N k D p.1 (p.2 + KhR.shift N D)

namespace KhR

noncomputable instance (D : DrawnDiagram) : AddCommGroup (KhR N k D) :=
  DirectSum.instAddCommGroup
    (β := fun p : ℤ × ℤ => BidegreeKhR N k D p.1 (p.2 + shift N D))

noncomputable instance (D : DrawnDiagram) : AddCommMonoid (KhR N k D) :=
  AddCommGroup.toAddCommMonoid

noncomputable instance (D : DrawnDiagram) : Module k (KhR N k D) :=
  DirectSum.instModule
    (M := fun p : ℤ × ℤ => BidegreeKhR N k D p.1 (p.2 + shift N D))

/-- The classes of `specialHomology` of bidegree `(i, j)`, as classes of `KhR`. -/
noncomputable def of (D : DrawnDiagram) (i j : ℤ) :
    BidegreeKhR N k D i j →ₗ[k] KhR N k D :=
  sub_add_cancel j (shift N D) ▸ DirectSum.lof k (ℤ × ℤ)
    (fun p => BidegreeKhR N k D p.1 (p.2 + shift N D)) (i, j - shift N D)

/-- The classes of one bidegree in the degrees of `specialHomology`, which Reidemeister moves
keep. -/
noncomputable def part (D : DrawnDiagram) (p : ℤ × ℤ) : Submodule k (KhR N k D) :=
  LinearMap.range (of N k D p.1 p.2)

/-- The component of a class of `KhR` that comes from `specialHomology` of bidegree `(i, j)`. -/
noncomputable def proj (D : DrawnDiagram) (i j : ℤ) :
    KhR N k D →ₗ[k] BidegreeKhR N k D i j :=
  sub_add_cancel j (shift N D) ▸ DirectSum.component k (ℤ × ℤ)
    (fun p => BidegreeKhR N k D p.1 (p.2 + shift N D)) (i, j - shift N D)

variable {N k} {D : DrawnDiagram} {M : Type} [AddCommMonoid M] [Module k M]

/-- The map on `KhR` that is given on every `specialHomology`. -/
noncomputable def lift (f : ∀ i j, BidegreeKhR N k D i j →ₗ[k] M) :
    KhR N k D →ₗ[k] M :=
  DirectSum.toModule k (ℤ × ℤ) M fun p => f p.1 (p.2 + shift N D)

theorem of_add_shift (i j : ℤ) : of N k D i (j + shift N D) = DirectSum.lof k (ℤ × ℤ)
    (fun p => BidegreeKhR N k D p.1 (p.2 + shift N D)) (i, j) := by
  have h : ∀ (j' : ℤ) (e : j' + shift N D = j + shift N D), j' = j →
      e ▸ DirectSum.lof k (ℤ × ℤ)
        (fun p => BidegreeKhR N k D p.1 (p.2 + shift N D)) (i, j') =
      DirectSum.lof k (ℤ × ℤ)
        (fun p => BidegreeKhR N k D p.1 (p.2 + shift N D)) (i, j) := by
    rintro _ _ rfl
    rfl
  exact h _ _ (add_sub_cancel_right j _)

theorem proj_add_shift (i j : ℤ) : proj N k D i (j + shift N D) = DirectSum.component k (ℤ × ℤ)
    (fun p => BidegreeKhR N k D p.1 (p.2 + shift N D)) (i, j) := by
  have h : ∀ (j' : ℤ) (e : j' + shift N D = j + shift N D), j' = j →
      e ▸ DirectSum.component k (ℤ × ℤ)
        (fun p => BidegreeKhR N k D p.1 (p.2 + shift N D)) (i, j') =
      DirectSum.component k (ℤ × ℤ)
        (fun p => BidegreeKhR N k D p.1 (p.2 + shift N D)) (i, j) := by
    rintro _ _ rfl
    rfl
  exact h _ _ (add_sub_cancel_right j _)

@[simp]
theorem lift_of (f : ∀ i j, BidegreeKhR N k D i j →ₗ[k] M) (i j : ℤ)
    (x : BidegreeKhR N k D i j) : lift f (of N k D i j x) = f i j x := by
  obtain ⟨j, rfl⟩ : ∃ j' : ℤ, j' + shift N D = j := ⟨_, sub_add_cancel j _⟩
  rw [of_add_shift]
  exact DirectSum.toModule_lof k
    (M := fun p : ℤ × ℤ => BidegreeKhR N k D p.1 (p.2 + shift N D)) (i, j) x

@[simp]
theorem proj_of_self (i j : ℤ) (x : BidegreeKhR N k D i j) :
    proj N k D i j (of N k D i j x) = x := by
  obtain ⟨j, rfl⟩ : ∃ j' : ℤ, j' + shift N D = j := ⟨_, sub_add_cancel j _⟩
  rw [of_add_shift, proj_add_shift]
  exact DirectSum.component.lof_self k
    (M := fun p : ℤ × ℤ => BidegreeKhR N k D p.1 (p.2 + shift N D)) (i, j) x

theorem proj_of_ne {i j i' j' : ℤ} (h : (i', j') ≠ (i, j))
    (x : BidegreeKhR N k D i' j') : proj N k D i j (of N k D i' j' x) = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j₀ : ℤ, j₀ + shift N D = j := ⟨_, sub_add_cancel j _⟩
  obtain ⟨j', rfl⟩ : ∃ j₀ : ℤ, j₀ + shift N D = j' := ⟨_, sub_add_cancel j' _⟩
  rw [of_add_shift, proj_add_shift]
  exact (DirectSum.component.of k
    (M := fun p : ℤ × ℤ => BidegreeKhR N k D p.1 (p.2 + shift N D))
      (i, j) (i', j') x).trans (dif_neg fun e => h (by rw [(Prod.mk.inj e).1, (Prod.mk.inj e).2]))

theorem induction_on {C : KhR N k D → Prop} (x : KhR N k D) (zero : C 0)
    (of : ∀ i j y, C (of N k D i j y)) (add : ∀ x y, C x → C y → C (x + y)) : C x := by
  refine DirectSum.induction_on x zero (fun p y => ?_) add
  have h := of p.1 (p.2 + shift N D) y
  rwa [of_add_shift] at h

theorem ext_proj {x y : KhR N k D} (h : ∀ i j, proj N k D i j x = proj N k D i j y) : x = y :=
  DirectSum.ext_component k fun p => by
    have h := h p.1 (p.2 + shift N D)
    rwa [proj_add_shift] at h

theorem of_injective (i j : ℤ) : Function.Injective (of N k D i j) :=
  Function.LeftInverse.injective (proj_of_self i j)

theorem hom_ext {f g : KhR N k D →ₗ[k] M}
    (h : ∀ i j x, f (of N k D i j x) = g (of N k D i j x)) : f = g := by
  refine LinearMap.ext fun x => ?_
  induction x using induction_on with
  | zero => rw [map_zero, map_zero]
  | of i j y => exact h i j y
  | add x y hx hy => rw [map_add, map_add, hx, hy]

end KhR

/-- A chain map between the foam complexes over `ℤ[x₁, …, x_N]^{S_N}` of two drawn diagrams that
takes the degree `j` to the degree `j + d`. -/
structure GradedChainMap (D D' : DrawnDiagram) (d : ℤ) where
  /-- The map in each homological degree. -/
  toFun : ∀ i, D.Chain N ℤ i →ₗ[SymPoly N ℤ] D'.Chain N ℤ i
  /-- It commutes with the differentials. -/
  comm : ∀ i i', (D'.differential N ℤ i i').comp (toFun i) =
    (toFun i').comp (D.differential N ℤ i i')
  /-- It moves the quantum degree by `d`. -/
  shifts : ∀ i j, ∀ x ∈ D.chainPart N ℤ i j, toFun i x ∈ D'.chainPart N ℤ i (j + d)

namespace GradedChainMap

variable {N} {D D' : DrawnDiagram} {d : ℤ} (f : GradedChainMap N D D' d)

/-- The map of the chains at `x₁ = … = x_N = 0` with coefficients in `k`. -/
noncomputable def specialMap (i : ℤ) :
    D.SpecialChain N ℤ k i →ₗ[k] D'.SpecialChain N ℤ k i :=
  LinearMap.baseChange k ((Submodule.mapQ _ _ (f.toFun i) <| Submodule.map_le_iff_le_comap.1 <| by
    rw [Submodule.map_smul'']
    exact Submodule.smul_mono le_rfl le_top).restrictScalars ℤ)

theorem specialMap_tmul_mk (i : ℤ) (a : k) (x : D.Chain N ℤ i) :
    f.specialMap k i (a ⊗ₜ[ℤ] Submodule.Quotient.mk x) =
      a ⊗ₜ[ℤ] Submodule.Quotient.mk (f.toFun i x) :=
  rfl

theorem specialMap_comm (i i' : ℤ) (x : D.SpecialChain N ℤ k i) :
    D'.specialDifferential N ℤ k i i' (f.specialMap k i x) =
      f.specialMap k i' (D.specialDifferential N ℤ k i i' x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | tmul a y =>
    induction y using Submodule.Quotient.induction_on with
    | _ y =>
      show a ⊗ₜ[ℤ] Submodule.Quotient.mk ((D'.differential N ℤ i i').comp (f.toFun i) y) =
        a ⊗ₜ[ℤ] Submodule.Quotient.mk ((f.toFun i').comp (D.differential N ℤ i i') y)
      rw [f.comm]

theorem specialMap_mem (i j : ℤ) {x : D.SpecialChain N ℤ k i}
    (hx : x ∈ D.specialPart N ℤ k i j) : f.specialMap k i x ∈ D'.specialPart N ℤ k i (j + d) := by
  rw [DrawnDiagram.specialPart, Submodule.baseChange_eq_span] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hx
    exact Submodule.tmul_mem_baseChange_of_mem _ ⟨_, f.shifts i j y hy, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => simpa using Submodule.add_mem _ hx hy
  | smul c x _ hx => simpa using Submodule.smul_mem _ c hx

/-- The map induced on the cycles of one bidegree. -/
noncomputable def cycleMap (i j : ℤ) :
    ↥(D.specialPart N ℤ k i j ⊓ LinearMap.ker (D.specialDifferential N ℤ k i (i + 1))) →ₗ[k]
      ↥(D'.specialPart N ℤ k i (j + d) ⊓
        LinearMap.ker (D'.specialDifferential N ℤ k i (i + 1))) :=
  LinearMap.codRestrict _
    ((f.specialMap k i).comp (Submodule.subtype _))
    fun x => ⟨f.specialMap_mem k i j x.2.1, by
      show D'.specialDifferential N ℤ k i (i + 1) (f.specialMap k i x.1) = 0
      rw [f.specialMap_comm k i (i + 1) x.1, LinearMap.mem_ker.1 x.2.2, map_zero]⟩

theorem cycleMap_boundary (i j : ℤ)
    (x : ↥(D.specialPart N ℤ k i j ⊓ LinearMap.ker (D.specialDifferential N ℤ k i (i + 1))))
    (hx : x.1 ∈ (D.specialPart N ℤ k (i - 1) j).map (D.specialDifferential N ℤ k (i - 1) i)) :
    (f.cycleMap k i j x).1 ∈
      (D'.specialPart N ℤ k (i - 1) (j + d)).map (D'.specialDifferential N ℤ k (i - 1) i) := by
  obtain ⟨y, hy, hxy⟩ := Submodule.mem_map.1 hx
  refine Submodule.mem_map.2 ⟨f.specialMap k (i - 1) y, f.specialMap_mem k (i - 1) j hy, ?_⟩
  rw [f.specialMap_comm k (i - 1) i y]
  exact congrArg (f.specialMap k i) hxy

/-- The map induced in one bidegree of homology. -/
noncomputable def bidegreeMap (i j : ℤ) :
    BidegreeKhR N k D i j →ₗ[k] BidegreeKhR N k D' i (j + d) :=
  Submodule.mapQ _ _ (f.cycleMap k i j) fun x hx => f.cycleMap_boundary k i j x hx

/-- Taking homology on morphisms, the last step of the functor `KhR`: a chain map between the
complexes of foam state spaces of two diagrams gives the map of their homologies `KhR`, which
sends the class of a cycle to the class of its image.  It respects identities and composites, and
maps inverse up to homotopy give inverse maps.  In the degrees of `specialHomology` it takes
`(i, j)` to `(i, j + d)`, so it raises the quantum degree of `KhR` by `d` less `N - 1` times the
change of the writhe.

See more: mww-invariants-4-manifolds p.12
See more: mww-invariants-4-manifolds p.11
Convention: the last step of Def. KhR, taking homology, on morphisms: so the chain map is any one over symmetric polynomials; which ones cobordisms have is `IsMovieMap`. The ends are `KhR`, in MWW's q; d counts the degrees of `specialHomology`: in MWW's q it is d less N-1 times the change of writhe. -/
noncomputable def homologyMap : KhR N k D →ₗ[k] KhR N k D' :=
  KhR.lift fun i j => (KhR.of N k D' i (j + d)).comp (f.bidegreeMap k i j)

variable {k} in
theorem homologyMap_of (i j : ℤ) (x : BidegreeKhR N k D i j) :
    f.homologyMap k (KhR.of N k D i j x) = KhR.of N k D' i (j + d) (f.bidegreeMap k i j x) :=
  KhR.lift_of _ i j x

/-- The chain maps `f` and `g` of degree `0` are inverse to each other up to homotopies that keep
the degree. -/
def IsHomotopyInverse (f : GradedChainMap N D D' 0) (g : GradedChainMap N D' D 0) : Prop :=
  (∃ h : ∀ i i', D.Chain N ℤ i →ₗ[SymPoly N ℤ] D.Chain N ℤ i',
    (∀ i i', i' + 1 ≠ i → h i i' = 0) ∧
    (∀ i i' j, ∀ x ∈ D.chainPart N ℤ i j, h i i' x ∈ D.chainPart N ℤ i' j) ∧
    ∀ i, (g.toFun i).comp (f.toFun i) - LinearMap.id =
      (D.differential N ℤ (i - 1) i).comp (h i (i - 1)) +
        (h (i + 1) i).comp (D.differential N ℤ i (i + 1))) ∧
  ∃ h : ∀ i i', D'.Chain N ℤ i →ₗ[SymPoly N ℤ] D'.Chain N ℤ i',
    (∀ i i', i' + 1 ≠ i → h i i' = 0) ∧
    (∀ i i' j, ∀ x ∈ D'.chainPart N ℤ i j, h i i' x ∈ D'.chainPart N ℤ i' j) ∧
    ∀ i, (f.toFun i).comp (g.toFun i) - LinearMap.id =
      (D'.differential N ℤ (i - 1) i).comp (h i (i - 1)) +
        (h (i + 1) i).comp (D'.differential N ℤ i (i + 1))

end GradedChainMap

end FoamCat
