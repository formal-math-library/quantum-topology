import Canon.Lemmas.ComplementaryLemmas.Automorphic.RightRegular

/-!
# From functions on the real points to smooth automorphic functions of a given level

Let `Γ` be a subgroup of `G(ℝ) × G(𝔸_f)` and `K` an open subgroup of `G(𝔸_f)`. A smooth function `φ`
on `G(ℝ)` which is left invariant under the real components of the elements of `Γ` with finite
component in `K` is the restriction of a smooth automorphic function of level `K`: the function
which is `φ(γ⁻¹ x)` at `(x, y)` if `y ∈ γ K` for an element `γ` of `Γ`, and zero if there is none.

## Main results

* `ComplementaryLemmas.levelLift`: the function.
* `ComplementaryLemmas.levelLift_mem`: it is a smooth automorphic function of level `K`.
-/

open AutomorphicForm
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas

variable {Ginf Gfin : Type*} [Group Ginf] [Group Gfin] (Γ : Subgroup (Ginf × Gfin))
  (K : Subgroup Gfin) (φ : Ginf → ℂ)

open Classical in
/-- The function which is `φ(γ⁻¹ x)` at `(x, y)` if `y ∈ γ K` for an element `γ` of `Γ`, and zero if
there is none. -/
def levelLift (g : Ginf × Gfin) : ℂ :=
  if h : ∃ γ ∈ Γ, γ.2⁻¹ * g.2 ∈ K then φ (h.choose.1⁻¹ * g.1) else 0

variable {Γ K φ} (hφ : ∀ γ ∈ Γ, γ.2 ∈ K → ∀ x, φ (γ.1 * x) = φ x)

include hφ

/-- The values of the function do not depend on the choice of `γ`. -/
theorem levelLift_apply {γ : Ginf × Gfin} (hγ : γ ∈ Γ) {y : Gfin} (hy : γ.2⁻¹ * y ∈ K) (x : Ginf) :
    levelLift Γ K φ (x, y) = φ (γ.1⁻¹ * x) := by
  have h : ∃ γ ∈ Γ, γ.2⁻¹ * y ∈ K := ⟨γ, hγ, hy⟩
  have h2 := h.choose_spec
  rw [levelLift, dif_pos h]
  have h3 := hφ (γ⁻¹ * h.choose) (Γ.mul_mem (Γ.inv_mem hγ) h2.1) (by
    have := K.mul_mem hy (K.inv_mem h2.2)
    simpa [mul_assoc] using this) (h.choose.1⁻¹ * x)
  rw [← h3]
  simp [mul_assoc]

/-- The function restricts to `φ` on the real points. -/
theorem levelLift_one (x : Ginf) : levelLift Γ K φ (x, 1) = φ x := by
  simpa using levelLift_apply hφ Γ.one_mem (y := 1) (by simp) x

/-- On each translate of the real points the function is a translate of `φ` or zero. -/
theorem levelLift_slice (y : Gfin) : (∃ a : Ginf, ∀ x, levelLift Γ K φ (x, y) = φ (a * x)) ∨
    ∀ x, levelLift Γ K φ (x, y) = 0 := by
  by_cases h : ∃ γ ∈ Γ, γ.2⁻¹ * y ∈ K
  · obtain ⟨γ, hγ, hy⟩ := h
    exact Or.inl ⟨γ.1⁻¹, fun x => levelLift_apply hφ hγ hy x⟩
  · exact Or.inr fun x => dif_neg h

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} [TopologicalSpace Ginf] [ChartedSpace H Ginf] [LieGroup 𝓜 ∞ Ginf]
  [TopologicalSpace Gfin] [IsTopologicalGroup Gfin]

/-- The function of a smooth function is a smooth automorphic function of level `K`. -/
theorem levelLift_mem (hK : IsOpen (K : Set Gfin)) (hs : ContMDiff 𝓜 𝓘(ℝ, ℂ) ∞ φ) :
    levelLift Γ K φ ∈ smoothAutomorphicFunctions 𝓜 Γ K := by
  have hk : ∀ k ∈ K, ∀ g, levelLift Γ K φ (g * (1, k)) = levelLift Γ K φ g := fun k hk g => by
    have h : ∀ γ : Ginf × Gfin, γ.2⁻¹ * (g * (1, k)).2 ∈ K ↔ γ.2⁻¹ * g.2 ∈ K := fun γ => by
      rw [Prod.snd_mul, ← mul_assoc]
      exact K.mul_mem_cancel_right hk
    by_cases h' : ∃ γ ∈ Γ, γ.2⁻¹ * g.2 ∈ K
    · obtain ⟨γ, hγ, hy⟩ := h'
      rw [levelLift_apply hφ hγ ((h γ).2 hy), levelLift_apply hφ hγ hy, Prod.fst_mul, mul_one]
    · rw [levelLift, levelLift, dif_neg h', dif_neg (by simpa only [h] using h')]
  refine ⟨fun y => ?_, fun x => ?_, fun γ hγ g => ?_, hk⟩
  · rcases levelLift_slice hφ y with ⟨a, ha⟩ | h
    · have := hs.comp (contMDiff_mul_left (I := 𝓜) (n := ∞) (a := a))
      exact this.congr ha
    · exact contMDiff_const.congr h
  · refine isLocallyConstant_of_mul_right hK fun k hkK y => ?_
    have h : (x, y * k) = (x, y) * ((1 : Ginf), k) := Prod.ext (mul_one x).symm rfl
    exact (congrArg _ h).trans (hk k hkK (x, y))
  · by_cases h : ∃ δ ∈ Γ, δ.2⁻¹ * g.2 ∈ K
    · obtain ⟨δ, hδ, hy⟩ := h
      rw [levelLift_apply hφ hδ hy, levelLift_apply hφ (Γ.mul_mem hγ hδ)
        (by simpa [mul_assoc] using hy)]
      simp [mul_assoc]
    · have h' : ¬ ∃ δ ∈ Γ, δ.2⁻¹ * (γ * g).2 ∈ K := fun ⟨δ, hδ, hy⟩ =>
        h ⟨γ⁻¹ * δ, Γ.mul_mem (Γ.inv_mem hγ) hδ, by simpa [mul_assoc] using hy⟩
      rw [levelLift, levelLift, dif_neg h, dif_neg h']

end ComplementaryLemmas
