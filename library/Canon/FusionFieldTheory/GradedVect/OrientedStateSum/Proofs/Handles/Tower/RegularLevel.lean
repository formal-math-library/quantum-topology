/-
Regular levels as constant families of submanifolds.
-/
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PreimageSubmanifold
import Canon.Other.Proofs.Lemmas.HigherCategory.Manifold.SmoothAlongFibres

/-!
# Regular levels

The part in an open set of points and parameters of a regular level of a smooth function of the
point is a fibrewise submanifold of codimension one.

## Main results

* `FusionFieldTheory.isFibrewiseSubmanifold_level`
-/

open Set Canon.Bordism
open scoped ContDiff

noncomputable section

namespace FusionFieldTheory

/-- The constant family at one number is a fibrewise submanifold of dimension zero. -/
theorem isFibrewiseSubmanifold_eq {P : Type} [TopologicalSpace P] (c : ℝ) :
    IsFibrewiseSubmanifold 0 {q : ℝ × P | q.1 = c} := by
  intro p _
  refine ⟨((Homeomorph.addRight (-c)).prodCongr (Homeomorph.refl P)).toOpenPartialHomeomorph, ⊥,
    mem_univ _, finrank_bot ℝ ℝ, fun _ _ => rfl, ?_, ?_, fun q _ => ?_⟩
  · exact IsSmoothAlongFibres.of_contDiff (g := fun x : ℝ => x + -c) (by fun_prop)
  · exact IsSmoothAlongFibres.of_contDiff (g := fun x : ℝ => x + - -c) (by fun_prop)
  · show q.1 = c ↔ q.1 + -c ∈ (⊥ : Submodule ℝ ℝ)
    rw [Submodule.mem_bot, ← sub_eq_add_neg, sub_eq_zero]

/-- **Regular levels.** The part in an open set of a regular level of a smooth function of the
point is a fibrewise submanifold of codimension one. -/
theorem isFibrewiseSubmanifold_level {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P : Type} [TopologicalSpace P] {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    {c : ℝ} {O : Set (E × P)} (hO : IsOpen O) {d : ℕ} (hd : d + 1 = Module.finrank ℝ E)
    (hreg : ∀ q ∈ O, f q.1 = c → fderiv ℝ f q.1 ≠ 0) :
    IsFibrewiseSubmanifold d {q ∈ O | f q.1 = c} := by
  let V := O ∩ (fun q : E × P => fderiv ℝ f q.1) ⁻¹' {0}ᶜ
  have hV : IsOpen V := hO.inter
    (isOpen_compl_singleton.preimage ((hf.continuous_fderiv (by simp)).comp continuous_fst))
  have h := (isFibrewiseSubmanifold_eq (P := P) c).preimage_transverse (d' := d) continuous_id hV
    (Ψ := fun q : E × P => f q.1) (IsSmoothAlongFibres.of_contDiff hf) (by simp [hd])
    fun q hq _ => by
      have hr : (fderiv ℝ f q.1).range = ⊤ := LinearMap.range_eq_top.2
        (LinearMap.surjective_of_ne_zero fun h0 => hq.2 (ContinuousLinearMap.coe_injective h0))
      rw [show fibreDeriv (fun q : E × P => f q.1) q = fderiv ℝ f q.1 from rfl, hr, top_sup_eq]
  convert h.1 using 1
  ext q
  exact ⟨fun hq => ⟨⟨hq.1, hreg q hq.1 hq.2⟩, hq.2⟩, fun hq => ⟨hq.1.1, hq.2⟩⟩

end FusionFieldTheory
