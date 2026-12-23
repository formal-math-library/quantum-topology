import Canon.Lemmas.ComplementaryLemmas.ClosedSubmanifold.Space
import Canon.Geometry.Manifold.Bordism.Higher
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Bordism categories of all closed submanifolds

For a manifold `M` in `ℝ^A`, the diffeological space of all smooth submanifolds of `M × ℝ^n` of
dimension `d` that are closed and contained in the interior gives parameters of higher bordism
categories.  The curve with the equation `x₀ = exp (-x₁)` in the plane is one of its points.
-/

open CoordinateSpace Set
open scoped ContDiff

namespace ComplementaryLemmas.ClosedSubmanifold

variable {A B : Type} {d : ℕ}

/-- The graph of a smooth map, described by a parametrization `F` by `d` of the coordinates, is a
closed smooth manifold. -/
theorem isSmoothManifold_range {F : (Fin d → ℝ) → B → ℝ} (hF : ∀ b, ContDiff ℝ ∞ fun v => F v b)
    {j : Fin d → B} (hj : ∀ v i, F v (j i) = v i) :
    IsSmoothManifold (range F) d ∧ IsClosed (range F) := by
  classical
  have hcF : Continuous F := continuous_pi fun b => (hF b).continuous
  have hFj : ∀ v, (fun i => F v (j i)) = v := fun v => funext (hj v)
  have hr : ∀ y : range F, F (fun i => y.1 (j i)) = y := by
    rintro ⟨-, v, rfl⟩
    rw [hFj v]
  refine ⟨fun x hx => ⟨{
    toFun := fun v => ⟨F v, v, rfl⟩
    invFun := fun y i => y.1 (j i)
    source := univ
    target := univ
    map_source' := fun _ _ => trivial
    map_target' := fun _ _ => trivial
    left_inv' := fun v _ => hFj v
    right_inv' := fun y _ => Subtype.ext (hr y)
    open_source := isOpen_univ
    open_target := isOpen_univ
    continuousOn_toFun := (hcF.subtype_mk _).continuousOn
    continuousOn_invFun := (continuous_pi fun i =>
      (continuous_apply (j i)).comp continuous_subtype_val).continuousOn
    smoothOn := fun b => (hF b).contDiffOn
    linearIndependent := fun v _ => ?_ }, trivial⟩, ?_⟩
  · refine LinearIndependent.of_comp (LinearMap.funLeft ℝ ℝ j) ?_
    convert (Pi.basisFun ℝ (Fin d)).linearIndependent using 1
    funext i k
    have : (fun v : Fin d → ℝ => F v (j k)) = fun v => v k := funext fun v => hj v k
    simp only [Function.comp_apply, LinearMap.funLeft_apply, partialDeriv, this, Pi.basisFun_apply]
    exact congrArg (fun L : (Fin d → ℝ) →L[ℝ] ℝ => L (Pi.single i 1))
      (ContinuousLinearMap.proj (R := ℝ) k).fderiv
  · have : range F = {x | F (fun i => x (j i)) = x} :=
      Subset.antisymm (fun x hx => hr ⟨x, hx⟩) fun x hx => ⟨_, hx⟩
    rw [this]
    exact isClosed_eq (by fun_prop) continuous_id

/-- The space `ℝ^A`, for a finite set `A`, is a smooth manifold. -/
theorem isSmoothManifold_univ [Fintype A] :
    IsSmoothManifold (univ : Set (A → ℝ)) (Fintype.card A) := by
  have := (isSmoothManifold_range (F := fun v a => v (Fintype.equivFin A a))
    (fun b => contDiff_apply ℝ ℝ _) (j := (Fintype.equivFin A).symm) fun v i => by simp).1
  rwa [Function.Surjective.range_eq fun x => ⟨fun i => x ((Fintype.equivFin A).symm i), by simp⟩]
    at this

/-- The points of `ℝ^A × ℝ^n` over a subset of `ℝ^A`. -/
def over (n : ℕ) (M : Set (A → ℝ)) : Set (A ⊕ Fin n → ℝ) := {x | (fun a => x (.inl a)) ∈ M}

/-- The parameters of the bordism categories of all `d`-dimensional submanifolds of `M × ℝ^n` that
are closed and contained in the interior, for a manifold `M` in `ℝ^A`. -/
def parameters {M I : Set (A → ℝ)} (hI : I ⊆ M) (hM : M ⊆ closure I) {m : ℕ}
    (h : IsSmoothManifold I m) (n d : ℕ) : Bordism.Parameters.{0} n d A where
  M := M
  manifoldInterior := I
  manifoldInterior_subset := hI
  subset_closure_manifoldInterior := hM
  m := m
  isSmoothManifold := h
  Ψ := Space (over n I) (over n M) d
  support W := W.1
  isSmoothManifold_support W := W.2.1
  support_subset W := W.2.2.1
  isClosed_support W := W.2.2.2

/-- The parameters of the bordism categories of all closed `d`-dimensional submanifolds of
`ℝ^A × ℝ^n`, for a finite set `A`. -/
def euclidean (A : Type) [Fintype A] (n d : ℕ) : Bordism.Parameters.{0} n d A :=
  parameters Subset.rfl subset_closure (isSmoothManifold_univ (A := A)) n d

/-- The curve with the equation `x₀ = exp (-x₁)` in the plane, as a closed submanifold. -/
noncomputable def expCurve : (euclidean Empty 2 1).Ψ :=
  ⟨{x | x (.inr 0) = Real.exp (-x (.inr 1))}, by
    have h := isSmoothManifold_range (B := Empty ⊕ Fin 2)
      (F := fun v : Fin 1 → ℝ => Sum.elim Empty.elim ![Real.exp (-v 0), v 0])
      (j := fun _ => .inr 1) (fun b => ?_) fun v i => ?_
    · have hr : range (fun v : Fin 1 → ℝ => Sum.elim Empty.elim ![Real.exp (-v 0), v 0]) =
          {x : Empty ⊕ Fin 2 → ℝ | x (.inr 0) = Real.exp (-x (.inr 1))} := by
        ext x
        constructor
        · rintro ⟨v, rfl⟩
          rfl
        · intro hx
          refine ⟨fun _ => x (.inr 1), ?_⟩
          funext b
          match b with
          | .inr 0 => exact hx.symm
          | .inr 1 => rfl
      rw [hr] at h
      exact ⟨h.1, fun _ _ => trivial, _, h.2, (inter_univ _).symm⟩
    · match b with
      | .inr 0 => exact (contDiff_apply ℝ ℝ 0).neg.exp
      | .inr 1 => exact contDiff_apply ℝ ℝ 0
    · rw [Subsingleton.elim i 0]
      rfl⟩

end ComplementaryLemmas.ClosedSubmanifold
