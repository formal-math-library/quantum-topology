/-
The pieces of the discs round the ends of the plane without two points.
-/
import Canon.Lemmas.CassonGordon.Gadget.PantsEnds
import Canon.Lemmas.CassonGordon.Gadget.PantsSheets
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.Basic

/-!
# The pieces of the discs round the ends

To each end belongs the strip over the segment of the real line which does not touch it, and the
plane slit along the two other segments.  The disc round an end `e` is covered by the slit plane of
another end `e'` and the strip of the third end `f`, and the parts of the two in the disc, and of
their intersection in each half plane, are contractible: in the coordinate of `e` the first is a
slit disc and the others are convex.

## Main definitions and results

* `CassonGordon.PantsEnd.strip`, `slit`, `disc`.
* `CassonGordon.PantsEnd.disc_subset`, `slit_inter_strip`.
* `CassonGordon.PantsEnd.contractibleSpace_slit_inter_disc`, `contractibleSpace_strip_inter_disc`,
  `contractibleSpace_half_inter_strip_inter_disc`.
-/

open Set Function Topology Complex
open CassonGordon.PantsCentre (half)

noncomputable section

namespace CassonGordon

namespace PantsEnd

instance : Fintype PantsEnd := ⟨{zero, one, infty}, fun e => by cases e <;> simp⟩

/-- The segment of the real line which does not touch the end, by number. -/
def segment : PantsEnd → Fin 3
  | zero => 2
  | one => 0
  | infty => 1

/-- The strip over that segment. -/
def strip (e : PantsEnd) : Set ℂ := PantsCentre.strip e.segment

/-- The plane slit along the two other segments. -/
def slit (e : PantsEnd) : Set ℂ := half 0 ∪ half 1 ∪ e.strip

/-- The punctured disc round the end. -/
def disc (e : PantsEnd) : Set ℂ := {z | z ≠ 0 ∧ z ≠ 1 ∧ ‖e.coord z‖ < 1 / 4}

theorem mem_slit_iff {e : PantsEnd} {z : ℂ} : z ∈ e.slit ↔ z.im ≠ 0 ∨ z ∈ e.strip := by
  simp only [slit, half, mem_union, Matrix.cons_val_zero, Matrix.cons_val_one, mem_ofPred_eq]
  rw [ne_iff_lt_or_gt, or_comm (a := z.im < 0)]

theorem isOpen_strip (e : PantsEnd) : IsOpen e.strip := PantsCentre.isOpen_strip _

theorem isOpen_slit (e : PantsEnd) : IsOpen e.slit :=
  ((PantsCentre.isOpen_half 0).union (PantsCentre.isOpen_half 1)).union e.isOpen_strip

theorem slit_ne {e : PantsEnd} {z : ℂ} (hz : z ∈ e.slit) : z ≠ 0 ∧ z ≠ 1 := by
  rcases hz with (h | h) | h
  exacts [PantsCentre.half_ne h, PantsCentre.half_ne h, PantsCentre.strip_ne h]

theorem isOpen_disc (e : PantsEnd) : IsOpen e.disc := by
  have h : IsOpen {z : ℂ | z ≠ 0 ∧ z ≠ 1} :=
    (isOpen_ne_fun continuous_id continuous_const).inter
      (isOpen_ne_fun continuous_id continuous_const)
  have hc : ContinuousOn (fun z => ‖e.coord z‖) {z : ℂ | z ≠ 0 ∧ z ≠ 1} := fun z hz =>
    (e.continuousAt_coord hz.1).norm.continuousWithinAt
  convert hc.isOpen_inter_preimage h (isOpen_Iio (a := (1 / 4 : ℝ))) using 1
  ext z
  simp [disc, and_assoc]

theorem disjoint_strip {e e' : PantsEnd} (h : e ≠ e') : Disjoint e.strip e'.strip := by
  refine PantsCentre.disjoint_strip ?_
  cases e <;> cases e' <;> simp [segment] at h ⊢

/-- The slit plane of an end meets the strip of another in the two half planes only. -/
theorem slit_inter_strip {e f : PantsEnd} (h : f ≠ e) :
    e.slit ∩ f.strip = (half 0 ∩ f.strip) ∪ (half 1 ∩ f.strip) := by
  rw [slit, union_inter_distrib_right, union_inter_distrib_right,
    (disjoint_strip h.symm).inter_eq, union_empty]

/-- The three strips cover the real line without `0` and `1`. -/
theorem exists_mem_strip {z : ℂ} (h₀ : z ≠ 0) (h₁ : z ≠ 1) (hz : z.im = 0) :
    ∃ e : PantsEnd, z ∈ e.strip := by
  have h0 : z.re ≠ 0 := fun e => h₀ (Complex.ext e hz)
  have h1 : z.re ≠ 1 := fun e => h₁ (Complex.ext e hz)
  rcases lt_or_gt_of_ne h0 with e | e
  · exact ⟨one, e⟩
  rcases lt_or_gt_of_ne h1 with e' | e'
  · exact ⟨infty, e, e'⟩
  · exact ⟨zero, e'⟩

/-- Near an end the real line misses its strip. -/
theorem not_mem_strip {e : PantsEnd} {z : ℂ} (hz : z ∈ e.disc) (him : z.im = 0) :
    z ∉ e.strip := by
  obtain ⟨v, rfl⟩ : ∃ v, e.point v = z := ⟨_, e.point_coord z⟩
  have h := hz.2.2
  rw [coord_point] at h
  have hre := (abs_le.1 ((Complex.abs_re_le_norm v).trans h.le))
  cases e <;> intro hs <;>
    simp [point, strip, segment, PantsCentre.strip, Complex.inv_re] at hs him
  · linarith [hre.2]
  · linarith [hre.1]
  · have hv : v ≠ 0 := fun hv => hz.1 (by simp [point, hv])
    have him' : v.im = 0 := by simpa [hv, Complex.normSq_eq_zero] using him
    rw [Complex.normSq_apply, him'] at hs
    obtain ⟨h1, h2⟩ := hs
    have h0 : v.re ≠ 0 := fun h0 => hv (Complex.ext h0 him')
    have e1 : v.re / (v.re * v.re + 0 * 0) = v.re⁻¹ := by field_simp; ring
    rw [e1] at h1 h2
    have h3 : 0 < v.re := inv_pos.1 h1
    rw [inv_lt_one_iff₀] at h2
    rcases h2 with h2 | h2 <;> linarith [hre.2]

/-- **The disc round an end is covered by the slit plane of a second and the strip of the
third.** -/
theorem disc_subset {e e' f : PantsEnd} (h : e' ≠ e) (hf : f ≠ e) (hf' : f ≠ e') :
    e.disc ⊆ e'.slit ∪ f.strip := by
  intro z hz
  by_cases him : z.im = 0
  · obtain ⟨i, hi⟩ := exists_mem_strip hz.1 hz.2.1 him
    have hie : i ≠ e := fun hie => not_mem_strip hz him (hie ▸ hi)
    have : i = e' ∨ i = f := by
      cases e <;> cases e' <;> cases f <;> cases i <;> simp at h hf hf' hie ⊢
    rcases this with rfl | rfl
    exacts [Or.inl (mem_slit_iff.2 (Or.inr hi)), Or.inr hi]
  · exact Or.inl (mem_slit_iff.2 (Or.inl him))

/-- A set in the coordinate of the end. -/
def coordSet (e : PantsEnd) (S : Set ℂ) : Set ℂ := {v | v ≠ 0 ∧ ‖v‖ < 1 / 4 ∧ e.point v ∈ S}

/-- In the coordinate the part in the disc is that set. -/
def coordHomeomorph (e : PantsEnd) (S : Set ℂ) : ↥(S ∩ e.disc) ≃ₜ ↥(e.coordSet S) where
  toFun z := ⟨e.coord z.1, coord_ne_zero z.2.2.1 z.2.2.2.1, z.2.2.2.2,
    by rw [point_coord]; exact z.2.1⟩
  invFun v := ⟨e.point v.1, v.2.2.2, (e.point_ne v.2.1 v.2.2.1).1, (e.point_ne v.2.1 v.2.2.1).2,
    by rw [coord_point]; exact v.2.2.1⟩
  left_inv z := Subtype.ext (e.point_coord z.1)
  right_inv v := Subtype.ext (e.coord_point v.1)
  continuous_toFun := Continuous.subtype_mk (continuous_iff_continuousAt.2 fun z =>
    ContinuousAt.comp' (e.continuousAt_coord z.2.2.1) continuousAt_subtype_val) _
  continuous_invFun := Continuous.subtype_mk (continuous_iff_continuousAt.2 fun v =>
    ContinuousAt.comp' (e.contDiffAt_point v.2.1).continuousAt continuousAt_subtype_val) _

/-- The side of the slit. -/
def side : PantsEnd → PantsEnd → ℝ
  | zero, infty => 1
  | one, zero => 1
  | infty, zero => 1
  | _, _ => -1

/-- In the coordinate the slit plane is a slit disc. -/
theorem coordSet_slit {e e' : PantsEnd} (h : e' ≠ e) :
    e.coordSet e'.slit = {v | ‖v‖ < 1 / 4 ∧ (v.im ≠ 0 ∨ 0 < side e e' * v.re)} := by
  -- both sides agree on the real points of the disc
  have key : ∀ r : ℝ, r ≠ 0 → |r| < 1 / 4 →
      (e.point r ∈ e'.strip ↔ 0 < side e e' * r) := fun r hr hr' => by
    obtain ⟨hlo, hhi⟩ := abs_lt.1 hr'
    cases e <;> cases e' <;> simp [point, side, strip, segment, PantsCentre.strip, ← ofReal_inv]
      at h ⊢
    · intro; linarith
    · intro; linarith
    · exact ⟨fun h => (one_lt_inv_iff₀.1 h).1, fun h => one_lt_inv_iff₀.2 ⟨h, by linarith⟩⟩
  have him' : ∀ {v : ℂ}, v ≠ 0 → ((e.point v).im = 0 ↔ v.im = 0) := fun {v} hv => by
    cases e <;> simp [point, Complex.inv_im, hv]
  have hreal : ∀ {v : ℂ}, v.im = 0 → v = (v.re : ℂ) := fun him => Complex.ext rfl (by simp [him])
  ext v
  simp only [coordSet, mem_slit_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨hv, hv', hm⟩
    refine ⟨hv', ?_⟩
    rcases eq_or_ne v.im 0 with him | him
    · right
      have hm' := hm.resolve_left (not_not.2 ((him' hv).2 him))
      rw [hreal him] at hm'
      exact (key _ (fun h0 => hv (by rw [hreal him, h0, ofReal_zero]))
        ((Complex.abs_re_le_norm v).trans_lt hv')).1 hm'
    · exact Or.inl him
  · rintro ⟨hv', hm⟩
    have hv : v ≠ 0 := by rintro rfl; simp at hm
    refine ⟨hv, hv', ?_⟩
    rcases eq_or_ne v.im 0 with him | him
    · refine Or.inr ?_
      rw [hreal him]
      exact (key _ (fun h0 => hv (by rw [hreal him, h0, ofReal_zero]))
        ((Complex.abs_re_le_norm v).trans_lt hv')).2 (hm.resolve_left (not_not.2 him))
    · exact Or.inl fun h0 => him ((him' hv).1 h0)

/-- A slit disc is star shaped. -/
theorem starConvex_slitDisc {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    StarConvex ℝ ((σ / 8 : ℝ) : ℂ) {v : ℂ | ‖v‖ < 1 / 4 ∧ (v.im ≠ 0 ∨ 0 < σ * v.re)} := by
  intro v ⟨hv, hv'⟩ a b ha hb hab
  refine ⟨?_, ?_⟩
  · have h1 : ((σ / 8 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) (1 / 4) := by
      rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs]
      rcases hσ with rfl | rfl <;> norm_num
    simpa using convex_ball (0 : ℂ) (1 / 4) h1 (mem_ball_zero_iff.2 hv) ha hb hab
  · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_im,
      Complex.ofReal_re, mul_zero, zero_mul, add_zero, zero_add, Complex.add_re, Complex.mul_re,
      sub_zero]
    rcases eq_or_ne b 0 with rfl | hb0
    · refine Or.inr ?_
      rw [add_zero] at hab
      rcases hσ with rfl | rfl <;> · rw [hab]; norm_num
    · refine hv'.imp (fun h => mul_ne_zero hb0 h) fun h => ?_
      have : 0 < b * (σ * v.re) := mul_pos (lt_of_le_of_ne hb (Ne.symm hb0)) h
      have : 0 ≤ a * (σ * (σ / 8)) := mul_nonneg ha (by rcases hσ with rfl | rfl <;> norm_num)
      nlinarith

theorem side_eq (e e' : PantsEnd) : side e e' = 1 ∨ side e e' = -1 := by
  cases e <;> cases e' <;> simp [side]

/-- **The part of another slit plane in the disc is contractible.** -/
theorem contractibleSpace_slit_inter_disc {e e' : PantsEnd} (h : e' ≠ e) :
    ContractibleSpace ↥(e'.slit ∩ e.disc) := by
  have hc := starConvex_slitDisc (side_eq e e')
  rw [← coordSet_slit h] at hc
  have : ContractibleSpace ↥(e.coordSet e'.slit) := hc.contractibleSpace (by
    rw [coordSet_slit h]
    refine ⟨((side e e' / 8 : ℝ) : ℂ), ?_, Or.inr ?_⟩
    · rw [norm_real, Real.norm_eq_abs]
      rcases side_eq e e' with hs | hs <;> rw [hs] <;> norm_num
    · rw [ofReal_re]
      rcases side_eq e e' with hs | hs <;> rw [hs] <;> norm_num)
  exact (e.coordHomeomorph _).contractibleSpace

/-- In the coordinate a strip is convex. -/
theorem convex_coordSet_strip {e f : PantsEnd} (h : f ≠ e) : Convex ℝ (e.coordSet f.strip) := by
  have hT : ∃ T : Set ℂ, Convex ℝ T ∧ (0 : ℂ) ∉ T ∧ ∀ v : ℂ, v ≠ 0 → ‖v‖ < 1 / 4 →
      (e.point v ∈ f.strip ↔ v ∈ T) := by
    have hre : ∀ v : ℂ, ‖v‖ < 1 / 4 → -(1 / 4) < v.re ∧ v.re < 1 / 4 := fun v hv =>
      abs_lt.1 ((Complex.abs_re_le_norm v).trans_lt hv)
    cases e <;> cases f <;> simp [point, strip, segment, PantsCentre.strip] at h ⊢
    · exact ⟨{v | v.re < 0}, convex_halfSpace_re_lt 0, by simp, fun v _ _ => Iff.rfl⟩
    · exact ⟨{v | 0 < v.re}, convex_halfSpace_re_gt 0, by simp,
        fun v _ hv => ⟨fun h => h.1, fun h => ⟨h, by linarith [(hre v (by simpa using hv)).2]⟩⟩⟩
    · exact ⟨{v | 0 < v.re}, convex_halfSpace_re_gt 0, by simp, fun v _ _ => Iff.rfl⟩
    · exact ⟨{v | v.re < 0}, convex_halfSpace_re_lt 0, by simp, fun v _ hv =>
        ⟨fun h => h.2, fun h => ⟨by linarith [(hre v (by simpa using hv)).1], h⟩⟩⟩
    · refine ⟨Metric.ball ((1 / 2 : ℝ) : ℂ) (1 / 2), convex_ball _ _, by simp, fun v hv _ => ?_⟩
      have hpos := Complex.normSq_pos.2 hv
      rw [one_lt_div hpos, Metric.mem_ball, Complex.dist_eq,
        ← sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2), Complex.sq_norm]
      simp [Complex.normSq_apply]
      constructor <;> intro h <;> nlinarith
    · refine ⟨{v | v.re < 0}, convex_halfSpace_re_lt 0, by simp, fun v hv _ => ?_⟩
      rw [mem_ofPred_eq, div_lt_iff₀ (Complex.normSq_pos.2 hv), zero_mul]
  obtain ⟨T, hTc, hT0, hT⟩ := hT
  have hE : e.coordSet f.strip = Metric.ball 0 (1 / 4) ∩ T := by
    ext v
    rw [mem_inter_iff, mem_ball_zero_iff]
    exact ⟨fun ⟨hv, hv', hm⟩ => ⟨hv', (hT v hv hv').1 hm⟩, fun ⟨hv', hm⟩ =>
      have hv : v ≠ 0 := fun hv => hT0 (hv ▸ hm)
      ⟨hv, hv', (hT v hv hv').2 hm⟩⟩
  exact hE ▸ (convex_ball (0 : ℂ) (1 / 4)).inter hTc

/-- In the coordinate a half plane is a half plane. -/
theorem point_mem_half_iff (e : PantsEnd) (i : Fin 2) {v : ℂ} (hv : v ≠ 0) :
    e.point v ∈ half i ↔ v ∈ half (if e = infty then 1 - i else i) := by
  have hpos := Complex.normSq_pos.2 hv
  cases e <;> fin_cases i <;> simp [point, half, Complex.inv_im, div_neg_iff,
    hpos, hpos.not_gt]

/-- In the coordinate the part of a strip in a half plane is convex. -/
theorem convex_coordSet_half_inter_strip {e f : PantsEnd} (h : f ≠ e) (i : Fin 2) :
    Convex ℝ (e.coordSet (half i ∩ f.strip)) := by
  convert (convex_coordSet_strip h).inter
    (PantsCentre.convex_half (if e = infty then 1 - i else i)) using 1
  ext v
  simp only [coordSet, mem_inter_iff, mem_ofPred_eq]
  exact ⟨fun ⟨hv, hv', hi, hs⟩ => ⟨⟨hv, hv', hs⟩, (e.point_mem_half_iff i hv).1 hi⟩,
    fun ⟨⟨hv, hv', hs⟩, hi⟩ => ⟨hv, hv', (e.point_mem_half_iff i hv).2 hi, hs⟩⟩

/-- A point of the strip in each half of the disc. -/
theorem coordSet_half_inter_strip_nonempty {e f : PantsEnd} (h : f ≠ e) (i : Fin 2) :
    (e.coordSet (half i ∩ f.strip)).Nonempty := by
  obtain ⟨τ, hτ, hi⟩ : ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ ∀ x : ℝ,
      (⟨x, τ / 16⟩ : ℂ) ∈ half (if e = infty then 1 - i else i) := by
    generalize (if e = infty then 1 - i else i) = k
    exact ⟨![1, -1] k, by fin_cases k <;> simp, fun x => by fin_cases k <;> norm_num [half]⟩
  let v : ℂ := ⟨side e f / 8, τ / 16⟩
  have hv : v ≠ 0 := fun hv => by
    have := congrArg Complex.re hv
    rcases side_eq e f with hs | hs <;> simp [v, hs] at this
  refine ⟨v, hv, ?_, (e.point_mem_half_iff i hv).2 (hi _), ?_⟩
  · refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    rcases side_eq e f with hs | hs <;> rcases hτ with ht | ht <;> simp [v, hs, ht] <;> norm_num
  · rcases hτ with rfl | rfl <;> cases e <;> cases f <;>
      simp [v, side, point, strip, segment, PantsCentre.strip, Complex.normSq_apply] at h ⊢ <;>
      norm_num

/-- **The part of another strip in the disc is contractible.** -/
theorem contractibleSpace_strip_inter_disc {e f : PantsEnd} (h : f ≠ e) :
    ContractibleSpace ↥(f.strip ∩ e.disc) := by
  have : ContractibleSpace ↥(e.coordSet f.strip) := (convex_coordSet_strip h).contractibleSpace
    ((coordSet_half_inter_strip_nonempty h 0).mono fun v hv => ⟨hv.1, hv.2.1, hv.2.2.2⟩)
  exact (e.coordHomeomorph _).contractibleSpace

/-- **So is its part in a half plane.** -/
theorem contractibleSpace_half_inter_strip_inter_disc {e f : PantsEnd} (h : f ≠ e) (i : Fin 2) :
    ContractibleSpace ↥((half i ∩ f.strip) ∩ e.disc) := by
  have : ContractibleSpace ↥(e.coordSet (half i ∩ f.strip)) :=
    (convex_coordSet_half_inter_strip h i).contractibleSpace
      (coordSet_half_inter_strip_nonempty h i)
  exact (e.coordHomeomorph _).contractibleSpace

end PantsEnd

end CassonGordon
