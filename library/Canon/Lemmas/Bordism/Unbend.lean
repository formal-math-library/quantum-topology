/-
Reading a summand of the incoming end of a bordism to the empty manifold as an outgoing end.
-/
import Canon.Bordism.Bend
import Canon.Lemmas.Manifold.Orientation.ProdSum
import Canon.Lemmas.Manifold.Orientation.Inversion

/-!
# Unbending an end of a bordism

A bordism from `N̄ ⊔ M` to an empty manifold is a bordism from `M` to `N`: the same oriented
manifold, with the collar of the summand `N̄` read as an outgoing collar of `N`.  This is the
inverse of `BordismB.bendOut`.

## Main definitions

* `BordismB.unbendOut V`: the bordism `V : N̄ ⊔ M → ∅` as a bordism `M → N`.

## Main results

* `Manifold.isLocalDiffeomorphAt_comp_prodMap_id_inl`,
  `Manifold.isLocalDiffeomorphAt_comp_prodMap_id_inr`: a map out of `P × (M ⊕ M')` which is a
  local diffeomorphism at a point restricts to a local diffeomorphism of `P × M` or `P × M'`.
* `Manifold.Orientation.preservesAt_prod_sum_inl_iff`,
  `Manifold.Orientation.preservesAt_prod_sum_inr_iff`: such a map preserves the product
  orientation at a point exactly when its restriction does.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Manifold

section Smooth

universe u v w

variable {𝕜 E H E₁ H₁ E₂ H₂ : Type u} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M M' : Type v} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H M']
  [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [TopologicalSpace H₁] {J : ModelWithCorners 𝕜 E₁ H₁}
  {P : Type w} [TopologicalSpace P] [ChartedSpace H₁ P]
  [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] [TopologicalSpace H₂] {K : ModelWithCorners 𝕜 E₂ H₂}
  {A : Type w} [TopologicalSpace A] [ChartedSpace H₂ A]
  {n : WithTop ℕ∞} {F : P × (M ⊕ M') → A}

/-- A map out of `P × (M ⊕ M')` which is a local diffeomorphism at `(p, inl x)` restricts to a
local diffeomorphism of `P × M` at `(p, x)`. -/
theorem isLocalDiffeomorphAt_comp_prodMap_id_inl {p : P} {x : M}
    (hF : IsLocalDiffeomorphAt (J.prod I) K n F (p, Sum.inl x)) :
    IsLocalDiffeomorphAt (J.prod I) K n (F ∘ Prod.map id Sum.inl) (p, x) := by
  have h1 : IsLocalDiffeomorphAt (J.prod I) K n (F ∘ (Diffeomorph.prodSumDistrib I J M M' P n).symm)
      (Sum.inl (p, x)) :=
    IsLocalDiffeomorphAt.comp K A
      ((Diffeomorph.prodSumDistrib I J M M' P n).symm.isLocalDiffeomorph (Sum.inl (p, x))) hF
  exact isLocalDiffeomorphAt_comp_inl_iff.2 h1

/-- A map out of `P × (M ⊕ M')` which is a local diffeomorphism at `(p, inr x)` restricts to a
local diffeomorphism of `P × M'` at `(p, x)`. -/
theorem isLocalDiffeomorphAt_comp_prodMap_id_inr {p : P} {x : M'}
    (hF : IsLocalDiffeomorphAt (J.prod I) K n F (p, Sum.inr x)) :
    IsLocalDiffeomorphAt (J.prod I) K n (F ∘ Prod.map id Sum.inr) (p, x) := by
  have h1 : IsLocalDiffeomorphAt (J.prod I) K n (F ∘ (Diffeomorph.prodSumDistrib I J M M' P n).symm)
      (Sum.inr (p, x)) :=
    IsLocalDiffeomorphAt.comp K A
      ((Diffeomorph.prodSumDistrib I J M M' P n).symm.isLocalDiffeomorph (Sum.inr (p, x))) hF
  exact isLocalDiffeomorphAt_comp_inr_iff.2 h1

end Smooth

namespace Orientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I 1 M']
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {J : ModelWithCorners ℝ E₁ H₁}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H₁ P] [IsManifold J 1 P]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H₂ N] [IsManifold I₂ 1 N]

/-- A map out of `P × (M ⊕ M')` preserves the product orientation at `(p, inl x)` exactly when
its restriction to `P × M` preserves it at `(p, x)`. -/
theorem preservesAt_prod_sum_inl_iff (oP : Orientation J P) (o : Orientation I M)
    (o' : Orientation I M') (o₂ : Orientation I₂ N) (F : P × (M ⊕ M') → N) (p : P) (x : M) :
    (oP.prod (o.sum o')).PreservesAt o₂ F (p, Sum.inl x) ↔
      (oP.prod o).PreservesAt o₂ (F ∘ Prod.map id Sum.inl) (p, x) := by
  constructor
  · rintro ⟨A, hA, h'⟩
    exact ⟨A, fun v ↦ by rw [mfderiv_comp_prodMap_id_inl]; exact hA v, h'⟩
  · rintro ⟨A, hA, h'⟩
    exact ⟨A, fun v ↦ by rw [← mfderiv_comp_prodMap_id_inl]; exact hA v, h'⟩

/-- A map out of `P × (M ⊕ M')` preserves the product orientation at `(p, inr x)` exactly when
its restriction to `P × M'` preserves it at `(p, x)`. -/
theorem preservesAt_prod_sum_inr_iff (oP : Orientation J P) (o : Orientation I M)
    (o' : Orientation I M') (o₂ : Orientation I₂ N) (F : P × (M ⊕ M') → N) (p : P) (x : M') :
    (oP.prod (o.sum o')).PreservesAt o₂ F (p, Sum.inr x) ↔
      (oP.prod o').PreservesAt o₂ (F ∘ Prod.map id Sum.inr) (p, x) := by
  constructor
  · rintro ⟨A, hA, h'⟩
    exact ⟨A, fun v ↦ by rw [mfderiv_comp_prodMap_id_inr]; exact hA v, h'⟩
  · rintro ⟨A, hA, h'⟩
    exact ⟨A, fun v ↦ by rw [← mfderiv_comp_prodMap_id_inr]; exact hA v, h'⟩

end Orientation

end Manifold

namespace BordismB

variable {m : ℕ} {M N E : ClosedOrientedManifold m}

/-- The bordism `V` from `N̄ ⊔ M` to an empty manifold with the summand `N̄` of its incoming end
unbent to the outgoing side: the same oriented manifold, as a bordism from `M` to `N`.  The
collar of `N̄`, which preserved orientation for the reversed orientation of `N`, reverses it for
the orientation of `N`, so it is an outgoing collar of `N`. -/
def unbendOut [IsEmpty E.carrier] (V : BordismB (N.reverse.sum M) E) : BordismB M N where
  carrier := V.carrier
  orientation := V.orientation
  inCollar := V.inCollar ∘ Prod.map id Sum.inr
  outCollar := V.inCollar ∘ Prod.map id Sum.inl
  isLocalDiffeomorph_inCollar := fun p =>
    Manifold.isLocalDiffeomorphAt_comp_prodMap_id_inr (M := N.carrier) (M' := M.carrier)
      (F := V.inCollar) (p := p.1) (x := p.2) (V.isLocalDiffeomorph_inCollar (p.1, Sum.inr p.2))
  injective_inCollar := V.injective_inCollar.comp (injective_id.prodMap Sum.inr_injective)
  preserves_inCollar :=
    ((Manifold.Orientation.preserves_prod_sum_iff halfLine (-N.orientation) M.orientation
      V.orientation V.inCollar).1 V.preserves_inCollar).2
  isLocalDiffeomorph_outCollar := fun p =>
    Manifold.isLocalDiffeomorphAt_comp_prodMap_id_inl (M := N.carrier) (M' := M.carrier)
      (F := V.inCollar) (p := p.1) (x := p.2) (V.isLocalDiffeomorph_inCollar (p.1, Sum.inl p.2))
  injective_outCollar := V.injective_inCollar.comp (injective_id.prodMap Sum.inl_injective)
  reverses_outCollar := by
    have h := ((Manifold.Orientation.preserves_prod_sum_iff halfLine (-N.orientation)
      M.orientation V.orientation V.inCollar).1 V.preserves_inCollar).1
    rw [Manifold.Orientation.prod_neg] at h
    exact Manifold.Orientation.neg_preserves_iff.1 h
  disjoint_range := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    have h := congrArg Prod.snd (V.injective_inCollar hq)
    exact Sum.inl_ne_inr h
  boundary_eq := by
    rw [V.boundary_eq, union_comm (V.inCollar ∘ Prod.map id Sum.inr '' _)]
    have h1 : V.outCollar '' {p | p.1.1 0 = 0} = ∅ :=
      Set.image_eq_empty.2 (Set.eq_empty_of_forall_notMem fun p _ => isEmptyElim p.2)
    rw [h1, union_empty]
    ext x
    constructor
    · rintro ⟨⟨t, y | y⟩, hp, rfl⟩
      · exact Or.inl ⟨(t, y), hp, rfl⟩
      · exact Or.inr ⟨(t, y), hp, rfl⟩
    · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · exact ⟨(p.1, Sum.inl p.2), hp, rfl⟩
      · exact ⟨(p.1, Sum.inr p.2), hp, rfl⟩

end BordismB
