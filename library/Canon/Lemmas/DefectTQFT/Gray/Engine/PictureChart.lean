/-
Charts on pictures as charts in drawings.
-/
import Canon.Lemmas.FurtherNotions.ChartOrientation

/-!
# Charts on marked sets

A marked set is a drawing: its volume of a tuple is the orientation value of the mark at the
barycentre of the frame from the first point, completed by the normal vectors there. When this
value is multiplicative inside strata and does not vanish on frames of full dimension, the charts
on the marked set are the charts in the drawing.

## Main definitions and results

* `DefectTQFT.markLabel`, `DefectTQFT.markVolume`, `DefectTQFT.IsTame`.
* `DefectTQFT.StratifiedComplex.PictureIso.exists_spaceChart`,
  `DefectTQFT.StratifiedComplex.SpaceChart.exists_chart`.
-/

open Set Topology Filter

noncomputable section

universe u

namespace DefectTQFT

variable {L : Fin 4 → Type u}

/-- The labels of a marked set. -/
def markLabel (μ : (Fin 3 → ℝ) → Mark L) (v : Fin 3 → ℝ) : Option (Σ i, L i) := some (μ v).stratum

/-- The orientation value of the frame of a tuple at its barycentre. -/
def markVolume (μ : (Fin 3 → ℝ) → Mark L) (ν : (Fin 3 → ℝ) → List (Fin 3 → ℝ)) :
    ∀ k, (Fin k → Fin 3 → ℝ) → ℝ
  | 0, _ => 0
  | k + 1, q => (μ (∑ a, ((k : ℝ) + 1)⁻¹ • q a)).orientValue
      (List.ofFn (fun a : Fin k => q a.succ - q 0) ++ ν (∑ a, ((k : ℝ) + 1)⁻¹ • q a))

/-- The orientation values of a marked set of complexes of shift `c` are multiplicative inside
strata and do not vanish on independent tuples of full dimension. -/
structure IsTame (S : Set (Fin 3 → ℝ)) (μ : (Fin 3 → ℝ) → Mark L)
    (ν : (Fin 3 → ℝ) → List (Fin 3 → ℝ)) (c : ℕ) : Prop where
  isVolume : IsVolume S (markLabel μ) (markVolume μ ν)
  ne_zero : ∀ (σ : Σ i, L i) (k : ℕ) (q : Fin k → Fin 3 → ℝ), 0 < k → k + c = σ.1 + 1 →
    (∀ w ∈ stdSimplex ℝ (Fin k), (∀ a, 0 < w a) →
      ∑ a, w a • q a ∈ S ∧ (μ (∑ a, w a • q a)).stratum = σ) →
    (∀ b : Fin k → ℝ, ∑ a, b a = 0 → ∑ a, b a • q a = 0 → b = 0) → markVolume μ ν k q ≠ 0

namespace StratifiedComplex

variable {c : ℕ} {P : StratifiedComplex L c} {S : Set (Fin 3 → ℝ)}
  {μ : (Fin 3 → ℝ) → Mark L} {ν : (Fin 3 → ℝ) → List (Fin 3 → ℝ)}

/-- A tuple whose hull is mapped affinely by an injective map into space has independent
images. -/
theorem eq_zero_of_affine_into {ι : Type*} {f : P.Space → ι → ℝ} (hf : Function.Injective f)
    {s : Finset ℕ} {k : ℕ} {hs : s.card = k} {p : Fin k → P.Space} (hp : IsAffineOnHullInto f p)
    (h0 : frameDet s hs (fun a => (p a).1) ≠ 0) (b : Fin k → ℝ) (hb : ∑ a, b a = 0)
    (hbq : ∑ a, b a • f (p a) = 0) : b = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact funext fun a => a.elim0
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  set T : ℝ := ∑ a, |b a| + 1
  have hT : 0 < T := by positivity
  set t : ℝ := (k : ℝ)⁻¹ / T
  have ht : 0 < t := by positivity
  set e : Fin k → ℝ := fun _ => (k : ℝ)⁻¹
  have he : e ∈ stdSimplex ℝ (Fin k) := ⟨fun _ => (inv_pos.2 hk').le, by simp [e, hk'.ne']⟩
  have he' : e + t • b ∈ stdSimplex ℝ (Fin k) := by
    refine ⟨fun i => ?_, by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hb, hk'.ne', e]⟩
    have h1 : |b i| ≤ T := (Finset.single_le_sum (fun j _ => abs_nonneg (b j))
      (Finset.mem_univ i)).trans (le_add_of_nonneg_right zero_le_one)
    have h2 : t * |b i| ≤ (k : ℝ)⁻¹ := by
      calc t * |b i| ≤ t * T := mul_le_mul_of_nonneg_left h1 ht.le
        _ = _ := div_mul_cancel₀ _ hT.ne'
    have h3 := neg_abs_le (b i)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e]
    nlinarith
  obtain ⟨x, hx1, hx2⟩ := hp e he
  obtain ⟨y, hy1, hy2⟩ := hp _ he'
  have hxy : x = y := hf (by
    rw [hx2, hy2]
    simp [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, hbq])
  have hsum : ∑ a, b a • (p a).1 = 0 := by
    have h : t • ∑ a, b a • (p a).1 = 0 := by
      have h' := hx1.symm.trans ((congrArg Subtype.val hxy).trans hy1)
      simpa [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum] using h'.symm
    exact (smul_eq_zero.1 h).resolve_left ht.ne'
  exact funext (Fintype.linearIndependent_iff.1 (linearIndependent_of_frameDet_ne_zero h0) b hsum)

/-- A chart on a tame picture is a chart in its drawing. -/
theorem PictureIso.exists_spaceChart (φ : P.PictureIso S μ ν) (hX : IsTame S μ ν c) :
    ∃ C : SpaceChart P S (markLabel μ) (markVolume μ ν), C.toHomeomorph = φ.toHomeomorph := by
  refine ⟨{ toHomeomorph := φ.toHomeomorph
            isPL := φ.isPL
            isPL_symm := φ.isPL_symm
            labelAt_eq := φ.labelAt_eq
            pos := ?_ }, rfl⟩
  intro s σ k hs p hsT hσ hps hp h0
  rcases k with _ | k
  · exact absurd (Finset.card_eq_zero.1 hs)
      (nonempty_of_mem_faces (mem_faces.2 (by rw [hσ]; rfl))).ne_empty
  obtain ⟨W, q, hW0, hD, hq, hmean⟩ := φ.exists_frame hs hsT p (fun a => (hps a).le) h0
  obtain ⟨x, -, hx, hpos⟩ := hmean (fun _ => ((k : ℝ) + 1)⁻¹)
    ⟨fun _ => by positivity, by simp; field_simp⟩
  have hφq : ∀ i, (φ.toHomeomorph (q i)).1 = ∑ l, (W i).1 l • (φ.toHomeomorph (p l)).1 := fun i => by
    obtain ⟨y, hy, hy'⟩ := hp _ (W i).2
    obtain rfl : y = q i := Subtype.ext (hy.trans (hq i).symm)
    exact hy'
  have hv := hX.isVolume σ (k + 1) (fun l => (φ.toHomeomorph (p l)).1)
    (Matrix.of fun i j => (W i).1 j)
    (fun w hw hw0 => by
      obtain ⟨y, hy, hy'⟩ := hp w hw
      rw [← show (φ.toHomeomorph y).1 = _ from hy']
      refine ⟨(φ.toHomeomorph y).2, ?_⟩
      rw [markLabel, ← φ.labelAt_eq, labelAt,
        support_eq_of_pos (fun a => (hps a).le) h0 hw0 hy, hσ])
    (fun i => (W i).2.2) hW0
  simp only [Matrix.of_apply, ← hφq] at hv
  have hdq : frameDet s hs (fun i => (q i).1) =
      (Matrix.of fun i j => (W i).1 j).det * frameDet s hs (fun i => (p i).1) := by
    simp only [hq]
    exact frameDet_sum_smul s hs _ _
  rw [hx, hdq] at hpos
  refine pos_of_mul_pos_right (a := (Matrix.of fun i j => (W i).1 j).det ^ 2) ?_ (sq_nonneg _)
  calc (0 : ℝ) < _ := hpos
    _ = ((P.orient s : ℤ) : ℝ) * ((Matrix.of fun i j => (W i).1 j).det *
        frameDet s hs fun i => (p i).1) * markVolume μ ν (k + 1) fun i => (φ.toHomeomorph (q i)).1 :=
      rfl
    _ = _ := by rw [hv]; ring

/-- A chart in the drawing of a tame picture is a chart on it. -/
theorem SpaceChart.exists_chart (C : SpaceChart P S (markLabel μ) (markVolume μ ν))
    (hX : IsTame S μ ν c) :
    ∃ φ : P.PictureIso S μ ν, φ.toHomeomorph = C.toHomeomorph := by
  refine ⟨.ofBarycentres C.toHomeomorph C.isPL C.labelAt_eq ?_, rfl⟩
  intro s k hs p hsT hps hp h0 x hx1
  obtain ⟨σ, hσ, hσc⟩ := id hsT
  choose φ hφ hφg using hp
  obtain ⟨r, hD, hr0, hra⟩ :=
    exists_subtuple C.isPL C.continuous_val (Nat.succ_pos k) p φ hφ
  set q : Fin (k + 1) → P.Space := fun i => φ _ (r i).2
  have hqs : ∀ i, P.support (q i).1 = s :=
    fun i => support_eq_of_pos hps h0 (hr0 i) (hφ _ (r i).2)
  have hdq : frameDet s hs (fun i => (q i).1) =
      (Matrix.of fun i j => (r i).1 j).det * frameDet s hs (fun i => (p i).1) := by
    simp only [q, hφ]
    exact frameDet_sum_smul s hs _ _
  have h1 := C.pos s σ (k + 1) hs q hsT hσ hqs hra (hdq ▸ mul_ne_zero hD h0)
  have hgw : ∀ i, (C.toHomeomorph (q i)).1 = ∑ l, (r i).1 l • (C.toHomeomorph (p l)).1 :=
    fun i => hφg _ (r i).2
  have h3 := hX.isVolume σ (k + 1) (fun l => (C.toHomeomorph (p l)).1)
    (Matrix.of fun i j => (r i).1 j)
    (fun w hw hw0 => by
      have hs' := support_eq_of_pos hps h0 hw0 (hφ w hw)
      rw [show ∑ a, w a • (C.toHomeomorph (p a)).1 = (C.toHomeomorph (φ w hw)).1 from
        (hφg w hw).symm]
      refine ⟨(C.toHomeomorph _).2, ?_⟩
      rw [← C.labelAt_eq, labelAt, hs', hσ])
    (fun i => (r i).2.2) hr0
  simp only [Matrix.of_apply, ← hgw] at h3
  have hu : (fun _ : Fin (k + 1) => ((k : ℝ) + 1)⁻¹) ∈ stdSimplex ℝ (Fin (k + 1)) :=
    ⟨fun _ => by positivity, by simp; field_simp⟩
  have hx : (C.toHomeomorph x).1 = ∑ a, ((k : ℝ) + 1)⁻¹ • (C.toHomeomorph (p a)).1 := by
    rw [show x = φ _ hu from Subtype.ext (hx1.trans (hφ _ hu).symm)]
    exact hφg _ hu
  rw [hx]
  rw [h3, hdq] at h1
  refine pos_of_mul_pos_right (a := (Matrix.of fun i j => (r i).1 j).det ^ 2) ?_ (sq_nonneg _)
  calc (0 : ℝ) < _ := h1
    _ = _ := by simp only [markVolume]; ring

end StratifiedComplex

end DefectTQFT

end
