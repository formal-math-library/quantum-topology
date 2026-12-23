import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.CuspEnds
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.TorusLift
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting

/-!
# Loops in a space and in an open part of it that it is pushed into

Free homotopies in a space between loops of an open part are moved into this part by a push, and a
loop of an orbit space that lifts to a path from a point to its translate lifts to an equivariant
curve.

## Main results

* `Canon.exists_homotopic_of_push`: homotopies are moved into the open part;
* `Canon.IsUniformizingGroup.exists_periodic_lift`: the equivariant lift;
* `Canon.IsCuspEnds.exists_coordinates_of_mem_end`: a loop in an end has continuous coordinates.
-/

noncomputable section

open Set Topology Function
open scoped unitInterval MatrixGroups

namespace Canon

/-- Loops of an open part that are homotopic in the space are homotopic in the part, when the
space can be pushed into the part keeping it there. -/
theorem exists_homotopic_of_push {W Q N : Type*} [TopologicalSpace W] [TopologicalSpace Q]
    [TopologicalSpace N] {f : C(Q, N)} (hf : IsEmbedding f) (P : C(I × N, N))
    (hP0 : ∀ x, P (0, x) = x) (hPin : ∀ (s : I) x, s ≠ 0 ∨ x ∈ range f → P (s, x) ∈ range f)
    {u v : C(W, Q)} (huv : (f.comp u).Homotopic (f.comp v)) : u.Homotopic v := by
  let back : C(range f, Q) := ⟨hf.toHomeomorph.symm, hf.toHomeomorph.symm.continuous⟩
  have hback : ∀ q, back ⟨f q, mem_range_self q⟩ = q := fun q =>
    hf.toHomeomorph.symm_apply_apply q
  have pushed : ∀ w : C(W, Q), w.Homotopic
      (back.comp ⟨fun x => ⟨P (1, f (w x)), hPin 1 _ (Or.inl one_ne_zero)⟩, by fun_prop⟩) :=
    fun w => ⟨{
      toFun := fun x => back ⟨P (x.1, f (w x.2)), hPin _ _ (Or.inr (mem_range_self _))⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun x => by simp only [hP0, hback]
      map_one_left := fun x => rfl }⟩
  obtain ⟨F⟩ := huv
  refine (pushed u).trans (ContinuousMap.Homotopic.trans ?_ (pushed v).symm)
  exact ⟨{
    toFun := fun x => back ⟨P (1, F x), hPin 1 _ (Or.inl one_ne_zero)⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun x => by simp
    map_one_left := fun x => by simp }⟩

variable {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}

/-- A loop of the orbit space that lifts to a path from a point to its translate lifts to a curve
equivariant under the translating element. -/
theorem IsUniformizingGroup.exists_periodic_lift {X : Type*} [TopologicalSpace X]
    (hΓ : IsUniformizingGroup Γ X) {γ : Γ} (a : C(I, UpperHalfSpace3)) (ha : a 1 = γ • a 0)
    {l : C(Circle, MulAction.orbitRel.Quotient Γ UpperHalfSpace3)}
    (hl : ∀ s : I, l (Circle.exp (2 * Real.pi * s)) =
      Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3) (a s)) :
    ∃ ρ : C(ℝ, UpperHalfSpace3), (∀ s, ρ (s + 1) = γ • ρ s) ∧
      ∀ s : ℝ, l (Circle.exp (2 * Real.pi * s)) =
        Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3) (ρ s) := by
  have := hΓ.properlyDiscontinuous
  have : IsCancelSMul Γ UpperHalfSpace3 :=
    isCancelSMul_iff_eq_one_of_smul_eq.2 hΓ.eq_one_of_smul_eq
  have cov : IsCoveringMap (Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3)) :=
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul.isCoveringMap
  have hsmul : ∀ (δ : Γ) p, Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3) (δ • p) =
      Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3) p := fun δ p =>
    Quotient.sound' (MulAction.orbitRel_apply.2 ⟨δ, rfl⟩)
  let K : C(ℝ, MulAction.orbitRel.Quotient Γ UpperHalfSpace3) :=
    ⟨fun s => l (Circle.exp (2 * Real.pi * s)), by fun_prop⟩
  obtain ⟨ρ, ⟨hρ0, hρ⟩, -⟩ :=
    cov.existsUnique_continuousMap_lifts K (0 : ℝ) (a 0) (by simpa [K] using (hl 0).symm)
  have hρK : ∀ s : ℝ, Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3) (ρ s) = K s :=
    congrFun hρ
  have hρa : (fun s : I => ρ s) = a :=
    cov.eq_of_comp_eq (ρ.continuous.comp continuous_subtype_val) a.continuous
      (funext fun s => (hρK s).trans (hl s)) 0 hρ0
  refine ⟨ρ, congrFun (cov.eq_of_comp_eq (g₂ := fun s => γ • ρ s) (ρ.continuous.comp (by fun_prop))
    ((continuous_const_smul γ).comp ρ.continuous) (funext fun s => ?_) 0 ?_),
    fun s => (hρK s).symm⟩
  · simp only [comp_apply, hsmul, hρK, K, ContinuousMap.coe_mk, mul_add, mul_one]
    rw [Circle.periodic_exp]
  · show ρ (0 + 1) = γ • ρ 0
    rw [zero_add, hρ0, ← ha]
    exact congrFun hρa 1

variable {ι M : Type*} [TopologicalSpace M] {g : ι → SL(2, ℂ)} {h : ι → ℝ} {a b : ι → ℂ}
  {j : M → MulAction.orbitRel.Quotient Γ UpperHalfSpace3} {e : ι → Torus → M} {η : ι → ℝ}
  {E : ι → Torus × ℝ → MulAction.orbitRel.Quotient Γ UpperHalfSpace3}

omit [TopologicalSpace M] in
/-- The coordinates of a loop in an end are continuous. -/
theorem IsCuspEnds.exists_coordinates_of_mem_end (hE : IsCuspEnds g h a b j e η E) {W : Type*}
    [TopologicalSpace W] (u : C(W, MulAction.orbitRel.Quotient Γ UpperHalfSpace3)) {i : ι} {c : ℝ}
    (hc : η i ≤ c) (hu : ∀ w, u w ∈ E i '' {p | c < p.2}) :
    ∃ p : C(W, Torus × ℝ), ∀ w, c < (p w).2 ∧ E i (p w) = u w := by
  choose p hp hpu using hu
  refine ⟨⟨p, ?_⟩, fun w => ⟨hp w, hpu w⟩⟩
  have he : IsOpenEmbedding fun x : {x : Torus × ℝ // η i < x.2} => E i x.1 :=
    hE.isOpenEmbedding.comp (IsOpenEmbedding.sigmaMk (i := i))
  have hq : Continuous fun w => (⟨p w, hc.trans_lt (hp w)⟩ : {x : Torus × ℝ // η i < x.2}) :=
    he.isEmbedding.continuous_iff.2 (u.continuous.congr fun w => (hpu w).symm)
  exact continuous_subtype_val.comp hq

end Canon

end
