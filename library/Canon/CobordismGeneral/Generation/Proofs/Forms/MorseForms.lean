import Canon.CobordismGeneral.Generation.Proofs.Classes.Basic
import Canon.Lemmas.CobordismGeneral.Sites.SaddleSplit
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Forms negative on the first coordinates and positive on the others

The second derivatives allowed in a Morse form of index `k` are the bilinear forms negative on
the first `k` coordinates and positive on the others.  They form an open convex set, the symmetric
ones are nondegenerate, and a function with such second derivatives is a saddle function of the
coordinates, so has at most one critical point.

## Main definitions

* `CobordismGeneral.Generation.morseForms k`.

## Main results

* `CobordismGeneral.Generation.convex_morseForms`, `isOpen_morseForms`.
* `CobordismGeneral.Generation.injective_of_mem_morseForms`: nondegeneracy.
* `CobordismGeneral.Generation.isCoordSaddle_of_morseForms`.
-/

open Set Metric Filter
open scoped ContDiff Topology

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.Generation

variable {N k : ℕ}

/-- The bilinear forms negative on the first `k` coordinates and positive on the others. -/
def morseForms (k : ℕ) : Set (Coord N →L[ℝ] Coord N →L[ℝ] ℝ) :=
  {B | (∀ v : Coord N, v ≠ 0 → (∀ i, k ≤ i.1 → v i = 0) → B v v < 0) ∧
    ∀ v : Coord N, v ≠ 0 → (∀ i, i.1 < k → v i = 0) → 0 < B v v}

/-- Forms negative on some directions and positive on others form a convex set. -/
theorem convex_morseForms : Convex ℝ (morseForms k : Set (Coord N →L[ℝ] Coord N →L[ℝ] ℝ)) := by
  intro A hA B hB a b ha hb hab
  constructor <;> intro v hv hz <;> rw [add_apply, add_apply, smul_apply, smul_apply, smul_apply,
    smul_apply, smul_eq_mul, smul_eq_mul]
  · rcases ha.eq_or_lt with rfl | ha
    · simp [show b = 1 by linarith, hB.1 v hv hz]
    · nlinarith [hA.1 v hv hz, hB.1 v hv hz]
  · rcases ha.eq_or_lt with rfl | ha
    · simp [show b = 1 by linarith, hB.2 v hv hz]
    · nlinarith [hA.2 v hv hz, hB.2 v hv hz]

/-- The forms positive on the nonzero vectors vanishing at given coordinates form an open set. -/
theorem isOpen_setOf_pos_of_vanishing (q : Fin N → Prop) :
    IsOpen {B : Coord N →L[ℝ] Coord N →L[ℝ] ℝ |
      ∀ v, v ≠ 0 → (∀ i, q i → v i = 0) → 0 < B v v} := by
  let S : Set (Coord N) := {v | ∀ i, q i → v i = 0}
  have hS : IsClosed S := by
    simp only [S, ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
      isClosed_eq (continuous_apply i) continuous_const
  refine isOpen_iff_mem_nhds.2 fun B hB ↦ ?_
  have hev : ∀ᶠ B' in 𝓝 B, ∀ v ∈ S ∩ sphere 0 1, 0 < B' v v := by
    refine ((isCompact_sphere 0 1).inter_left hS).eventually_forall_of_forall_eventually
      fun v hv ↦ ?_
    exact continuousAt_const.eventually_lt
      ((continuousAt_fst.clm_apply continuousAt_snd).clm_apply continuousAt_snd)
      (hB v (norm_ne_zero_iff.1 (by simp [mem_sphere_zero_iff_norm.1 hv.2])) hv.1)
  filter_upwards [hev] with B' hB' v hne hv
  have hn : (0 : ℝ) < ‖v‖ := norm_pos_iff.2 hne
  have h := hB' (‖v‖⁻¹ • v) ⟨fun i hi ↦ by simp [hv i hi], by simp [norm_smul, hn.ne']⟩
  simp only [map_smul, smul_apply, smul_eq_mul] at h
  have h' := mul_pos (mul_pos hn hn) h
  field_simp at h'
  linarith

/-- The forms negative on some coordinates and positive on the others form an open set. -/
theorem isOpen_morseForms : IsOpen (morseForms k : Set (Coord N →L[ℝ] Coord N →L[ℝ] ℝ)) := by
  have h : (morseForms k : Set (Coord N →L[ℝ] Coord N →L[ℝ] ℝ)) =
      (fun B ↦ -B) ⁻¹' {B | ∀ v, v ≠ 0 → (∀ i : Fin N, k ≤ i.1 → v i = 0) → 0 < B v v} ∩
        {B | ∀ v, v ≠ 0 → (∀ i : Fin N, i.1 < k → v i = 0) → 0 < B v v} := by
    ext B
    simp [morseForms]
  rw [h]
  exact ((isOpen_setOf_pos_of_vanishing _).preimage continuous_neg).inter
    (isOpen_setOf_pos_of_vanishing _)

/-- Changing the sign of the first coordinates makes a symmetric form of the set positive. -/
theorem pos_of_mem_morseForms {B : Coord N →L[ℝ] Coord N →L[ℝ] ℝ} (hB : B ∈ morseForms k)
    (hsym : ∀ v w, B v w = B w v) {v : Coord N} (hv : v ≠ 0) :
    0 < B v fun i ↦ if i.1 < k then -v i else v i := by
  set a : Coord N := fun i ↦ if i.1 < k then v i else 0 with ha
  set b : Coord N := fun i ↦ if i.1 < k then 0 else v i with hb
  have hab : v = a + b := funext fun i ↦ by simp only [Pi.add_apply, a, b]; split <;> simp
  have hrefl : (fun i ↦ if i.1 < k then -v i else v i) = b - a := funext fun i ↦ by
    simp only [Pi.sub_apply, a, b]; split <;> simp
  have haz : ∀ i, k ≤ i.1 → a i = 0 := fun i hi ↦ by simp [a, hi.not_gt]
  have hbz : ∀ i, i.1 < k → b i = 0 := fun i hi ↦ by simp [b, hi]
  rw [hrefl, hab, map_add, add_apply, map_sub, map_sub, hsym b a]
  rcases eq_or_ne a 0 with ha0 | ha0
  · have hb0 : b ≠ 0 := fun h ↦ hv (by rw [hab, ha0, h, add_zero])
    simpa [ha0] using hB.2 b hb0 hbz
  · have h₁ := hB.1 a ha0 haz
    rcases eq_or_ne b 0 with hb0 | hb0
    · simpa [hb0] using h₁
    · linarith [hB.2 b hb0 hbz]

/-- The symmetric forms of the set are nondegenerate. -/
theorem injective_of_mem_morseForms {B : Coord N →L[ℝ] Coord N →L[ℝ] ℝ} (hB : B ∈ morseForms k)
    (hsym : ∀ v w, B v w = B w v) : Function.Injective B :=
  (injective_iff_map_eq_zero B).2 fun v hv ↦ by_contra fun hne ↦
    (pos_of_mem_morseForms hB hsym hne).ne' (by rw [hv, zero_apply])

/-- A function with such second derivatives is a saddle function of the coordinates. -/
theorem isCoordSaddle_of_morseForms {f : Coord N → ℝ} (hf : ContDiff ℝ 2 f)
    (hB : ∀ x, fderiv ℝ (fderiv ℝ f) x ∈ morseForms k) : IsCoordSaddle f k :=
  ⟨hf, fun x ↦ (hB x).1, fun x ↦ (hB x).2⟩

end CobordismGeneral.Generation
