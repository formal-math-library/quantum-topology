/-
Root reflections of the Lie algebra.
-/
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.RootReflection
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Sl2Points
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.TorusWeights

/-!
# Root reflections

The adjoint action of the point `exp e · exp (-f) · exp e` of an `sl₂`-triple of a root `α` acts
on the torus as the reflection, so it carries the vectors of a weight `β` to those of
`β - c(β) α`, where `c` is the middle vector, and it carries triples to triples.

## Main results

* `HopfAlgebra.exists_reflection`: the reflection.
* `HopfAlgebra.exists_reflected_triple`: the reflected triple.
-/

noncomputable section

universe u

namespace HopfAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Type u} [AddCommGroup X]
  {φ : H →ₐc[k] AddMonoidAlgebra k X} {α β : X} {e f : PointDerivation k H} {c : X →+ k}

/-- The adjoint action of the reflection point of a triple, as a linear map: it is injective,
preserves brackets, reflects the torus and reflects the weights. -/
theorem exists_reflection (he : ∀ l : X →+ k, ⁅torusLie φ l, e⁆ = l α • e)
    (hf : ∀ l : X →+ k, ⁅torusLie φ l, f⁆ = l (-α) • f) (hcα : c α = 2)
    (hef : ⁅e, f⁆ = torusLie φ c) :
    ∃ A : PointDerivation k H →ₗ[k] PointDerivation k H, Function.Injective A ∧
      (∀ x y, A ⁅x, y⁆ = ⁅A x, A y⁆) ∧
      (∀ l : X →+ k, A (torusLie φ l) = torusLie φ (l - l α • c)) ∧
      ∀ {γ : X} {v : PointDerivation k H} {y : ℤ}, c γ = y →
        (∀ l : X →+ k, ⁅torusLie φ l, v⁆ = l γ • v) →
          ∀ l : X →+ k, ⁅torusLie φ l, A v⁆ = l (γ - y • α) • A v := by
  have hhe : ⁅torusLie φ c, e⁆ = (2 : k) • e := by rw [he, hcα]
  have hhf : ⁅torusLie φ c, f⁆ = -((2 : k) • f) := by rw [hf, map_neg, hcα, neg_smul]
  set w := reflectionPoint e f (exists_iterate_invariantDerivation_eq_zero two_ne_zero hhe)
    (exists_iterate_invariantDerivation_eq_zero (neg_ne_zero.2 two_ne_zero)
      (hhf.trans (neg_smul _ _).symm)) with hw
  have ht : ∀ l : X →+ k, PointDerivation.adjoint w (torusLie φ l) =
      torusLie φ (l - l α • c) := fun l => by
    rw [hw, adjoint_reflectionPoint _ _ hef hhe hhf (a := l α) (he l)
      (by rw [hf, map_neg, neg_smul])]
    rw [← torusLieHom_apply, ← torusLieHom_apply, ← torusLieHom_apply, map_sub, map_smul]
  refine ⟨PointDerivation.adjoint w,
    Function.LeftInverse.injective (g := PointDerivation.adjoint (pointInv w))
      (PointDerivation.adjoint_pointInv_adjoint w),
    PointDerivation.adjoint_bracket w, ht, fun {γ v y} hy hv l => ?_⟩
  have hl : torusLie φ l = PointDerivation.adjoint w (torusLie φ (l - l α • c)) := by
    rw [ht]
    congr 1
    ext x
    simp [hcα]
    ring
  rw [hl, ← PointDerivation.adjoint_bracket, hv, map_smul]
  congr 1
  simp [hy, map_zsmul]
  ring

/-- **The reflection of a root carries an `sl₂`-triple of a root to one of its reflection.** -/
theorem exists_reflected_triple (he : ∀ l : X →+ k, ⁅torusLie φ l, e⁆ = l α • e)
    (hf : ∀ l : X →+ k, ⁅torusLie φ l, f⁆ = l (-α) • f) (hcα : c α = 2)
    (hef : ⁅e, f⁆ = torusLie φ c) {z : ℤ} (hz : c β = z)
    {e' f' : PointDerivation k H} {d : X →+ k} (he0 : e' ≠ 0)
    (he' : ∀ l : X →+ k, ⁅torusLie φ l, e'⁆ = l β • e')
    (hf' : ∀ l : X →+ k, ⁅torusLie φ l, f'⁆ = l (-β) • f') (hef' : ⁅e', f'⁆ = torusLie φ d) :
    ∃ e'' f'' : PointDerivation k H, e'' ≠ 0 ∧
      (∀ l : X →+ k, ⁅torusLie φ l, e''⁆ = l (β - z • α) • e'') ∧
      (∀ l : X →+ k, ⁅torusLie φ l, f''⁆ = l (-(β - z • α)) • f'') ∧
      ⁅e'', f''⁆ = torusLie φ (d - d α • c) := by
  obtain ⟨A, hinj, hlie, ht, hweight⟩ := exists_reflection he hf hcα hef
  refine ⟨A e', A f', (map_ne_zero_iff A hinj).2 he0, hweight hz he', fun l => ?_,
    by rw [← hlie, hef', ht]⟩
  have h := hweight (y := -z) (by rw [map_neg, hz, Int.cast_neg]) hf' l
  rwa [show -β - -z • α = -(β - z • α) by module] at h

end HopfAlgebra
