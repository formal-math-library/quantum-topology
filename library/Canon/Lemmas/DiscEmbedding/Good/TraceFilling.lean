import Canon.FundamentalGroup.FreeLoop
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.GroupTheory.Subgroup.Simple

/-!
# Fillings of loops by a planar surface and given discs

Let `U` be a set and `q i` discs whose collars lie in `U`. A filling of a loop of `U` is a map of
the unit square, the loop on the lower edge and the base point on the other edges, which outside
finitely many disjoint holes lies in `U` and is on each hole one of the discs in a smooth chart.
So the part of the square over `U` is a connected planar surface with the collars.

The classes with fillings form a normal subgroup which holds every class representing the rim of
a disc.

## Main definitions

* `DiscEmbedding.IsFilled`: the loop has a filling.

## Main results

* `DiscEmbedding.isFilled_of_mem_normalClosure`: loops in the normal closure of the rims have
  fillings.
-/

open Set Metric Function
open scoped ContDiff unitInterval Topology

noncomputable section

namespace DiscEmbedding

/-- The closed unit square of the plane. -/
def fillSquare : Set ℂ := {z | z.re ∈ Icc (0 : ℝ) 1 ∧ z.im ∈ Icc (0 : ℝ) 1}

/-- The open unit square. -/
def fillInterior : Set ℂ := {z | z.re ∈ Ioo (0 : ℝ) 1 ∧ z.im ∈ Ioo (0 : ℝ) 1}

theorem fillInterior_subset : fillInterior ⊆ fillSquare := fun _ hz =>
  ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩

theorem isCompact_fillSquare : IsCompact fillSquare := by
  refine Metric.isCompact_iff_isClosed_bounded.2 ⟨?_, (isBounded_iff_subset_closedBall 0).2
    ⟨2, fun z hz => ?_⟩⟩
  · exact (isClosed_Icc.preimage Complex.continuous_re).inter
      (isClosed_Icc.preimage Complex.continuous_im)
  · rw [mem_closedBall_zero_iff]
    have := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_nonneg hz.1.1, abs_of_nonneg hz.2.1] at this
    linarith [hz.1.2, hz.2.2]

/-- The change of the square which rescales the two coordinates. -/
def affineRescale (a b c d : ℝ) (z : ℂ) : ℂ := ⟨a + b * z.re, c + d * z.im⟩

@[simp] theorem affineRescale_re (a b c d : ℝ) (z : ℂ) :
    (affineRescale a b c d z).re = a + b * z.re := rfl

@[simp] theorem affineRescale_im (a b c d : ℝ) (z : ℂ) :
    (affineRescale a b c d z).im = c + d * z.im := rfl

theorem affineRescale_eq (a b c d : ℝ) : affineRescale a b c d = fun z : ℂ =>
    ((a + b * z.re : ℝ) : ℂ) + ((c + d * z.im : ℝ) : ℂ) * Complex.I :=
  funext fun z => (Complex.re_add_im (affineRescale a b c d z)).symm

theorem contDiff_affineRescale (a b c d : ℝ) : ContDiff ℝ ∞ (affineRescale a b c d) := by
  rw [affineRescale_eq]
  exact (Complex.ofRealCLM.contDiff.comp
    (contDiff_const.add (contDiff_const.mul Complex.reCLM.contDiff))).add
    ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.add (contDiff_const.mul Complex.imCLM.contDiff))).mul contDiff_const)

theorem affineRescale_affineRescale {a b c d : ℝ} (hb : b ≠ 0) (hd : d ≠ 0) (z : ℂ) :
    affineRescale a b c d (affineRescale (-a / b) b⁻¹ (-c / d) d⁻¹ z) = z ∧
      affineRescale (-a / b) b⁻¹ (-c / d) d⁻¹ (affineRescale a b c d z) = z := by
  constructor <;> apply Complex.ext <;> simp <;> field_simp <;> ring

theorem bijective_fderiv_affineRescale {a b c d : ℝ} (hb : b ≠ 0) (hd : d ≠ 0) (z : ℂ) :
    Bijective (fderiv ℝ (affineRescale a b c d) z) := by
  set A := affineRescale a b c d
  set B := affineRescale (-a / b) b⁻¹ (-c / d) d⁻¹
  have hA : Differentiable ℝ A := (contDiff_affineRescale _ _ _ _).differentiable (by simp)
  have hB : Differentiable ℝ B := (contDiff_affineRescale _ _ _ _).differentiable (by simp)
  have h1 : (fderiv ℝ B (A z)).comp (fderiv ℝ A z) = ContinuousLinearMap.id ℝ ℂ := by
    rw [← fderiv_comp z (hB _) (hA _), show B ∘ A = id from funext fun w =>
      (affineRescale_affineRescale hb hd w).2, fderiv_id]
  have h2 : (fderiv ℝ A z).comp (fderiv ℝ B (A z)) = ContinuousLinearMap.id ℝ ℂ := by
    have h := fderiv_comp (A z) (hA (B (A z))) (hB _)
    rw [show A ∘ B = id from funext fun w => (affineRescale_affineRescale hb hd w).1, fderiv_id,
      show B (A z) = z from (affineRescale_affineRescale hb hd z).2] at h
    exact h.symm
  exact bijective_iff_has_inverse.2 ⟨fderiv ℝ B (A z),
    fun v => congrArg (fun L : ℂ →L[ℝ] ℂ => L v) h1,
    fun v => congrArg (fun L : ℂ →L[ℝ] ℂ => L v) h2⟩

/-- A continuous map defined by cases along a continuous function. -/
theorem continuousOn_ite_le {X : Type*} [TopologicalSpace X] {s : Set ℂ} {f g : ℂ → X}
    {φ : ℂ → ℝ} (hφ : Continuous φ) (c : ℝ) (hf : ContinuousOn f (s ∩ {z | φ z ≤ c}))
    (hg : ContinuousOn g (s ∩ {z | c ≤ φ z})) (heq : ∀ z ∈ s, φ z = c → f z = g z) :
    ContinuousOn (fun z => if φ z ≤ c then f z else g z) s := by
  refine ContinuousOn.if (fun z hz => heq z hz.1 ?_) (hf.mono ?_) (hg.mono ?_)
  · exact frontier_le_subset_eq hφ continuous_const hz.2
  · exact inter_subset_inter_right _ (closure_minimal Subset.rfl (isClosed_le hφ continuous_const))
  · exact inter_subset_inter_right _ (closure_minimal (fun w hw => (not_le.1 hw).le)
      (isClosed_le continuous_const hφ))

/-- A hole of a filling: a region of the square with a chart onto the disc, and the disc there. -/
structure Hole (ι : Type*) where
  /-- The disc filling the hole. -/
  index : ι
  /-- The chart. -/
  chart : ℂ → ℂ
  /-- The region. -/
  region : Set ℂ

namespace Hole

variable {ι : Type*}

/-- The chart is smooth and regular on the compact region, which it carries bijectively to the
disc. -/
structure IsGood (h : Hole ι) : Prop where
  contDiff : ContDiff ℝ ∞ h.chart
  isCompact_region : IsCompact h.region
  bijOn : BijOn h.chart h.region (closedBall 0 1)
  bijective_fderiv : ∀ x ∈ h.region, Bijective (fderiv ℝ h.chart x)

/-- The hole seen through a rescaling. -/
def comap (h : Hole ι) (a b c d : ℝ) : Hole ι :=
  ⟨h.index, h.chart ∘ affineRescale a b c d, affineRescale a b c d ⁻¹' h.region⟩

/-- The part of a hole which need not lie in `U`. -/
def core (h : Hole ι) (δ : ℝ) : Set ℂ := h.region ∩ h.chart ⁻¹' closedBall 0 (1 - δ)

theorem IsGood.comap {h : Hole ι} (hh : h.IsGood) {a b c d : ℝ} (hb : b ≠ 0) (hd : d ≠ 0)
    : (h.comap a b c d).IsGood where
  contDiff := hh.contDiff.comp (contDiff_affineRescale _ _ _ _)
  isCompact_region := by
    refine (hh.isCompact_region.image
      (contDiff_affineRescale (-a / b) b⁻¹ (-c / d) d⁻¹).continuous).of_isClosed_subset
      (hh.isCompact_region.isClosed.preimage (contDiff_affineRescale _ _ _ _).continuous)
      fun z hz => ⟨_, hz, (affineRescale_affineRescale hb hd z).2⟩
  bijOn := hh.bijOn.comp ⟨fun z hz => hz,
    (LeftInverse.injective fun z => (affineRescale_affineRescale hb hd z).2).injOn,
    fun z hz => ⟨affineRescale (-a / b) b⁻¹ (-c / d) d⁻¹ z,
      show affineRescale a b c d _ ∈ h.region by rw [(affineRescale_affineRescale hb hd z).1]; exact hz,
      (affineRescale_affineRescale hb hd z).1⟩⟩
  bijective_fderiv x hx := by
    show Bijective (fderiv ℝ (h.chart ∘ affineRescale a b c d) x)
    rw [fderiv_comp x (hh.contDiff.differentiable (by simp) _)
      ((contDiff_affineRescale _ _ _ _).differentiable (by simp) _)]
    exact (hh.bijective_fderiv _ hx).comp (bijective_fderiv_affineRescale hb hd x)

end Hole

variable {M : Type*} [TopologicalSpace M] {ι : Type*}

/-- A filling `F` with holes `h` of the curve `p` based at `y`. -/
structure IsFilling (U : Set M) (q : ι → ℂ → M) (δ : ℝ) (y : M) (p : ℝ → M) (F : ℂ → M)
    {κ : Type*} (h : κ → Hole ι) : Prop where
  continuousOn : ContinuousOn F fillSquare
  good : ∀ k, (h k).IsGood
  region_subset : ∀ k, (h k).region ⊆ fillInterior
  disjoint : Pairwise fun k l => Disjoint (h k).region (h l).region
  eq_disc : ∀ k, ∀ x ∈ (h k).region, F x = q (h k).index ((h k).chart x)
  mem : ∀ x ∈ fillSquare, (∀ k, x ∉ (h k).core δ) → F x ∈ U
  bottom : ∀ s ∈ Icc (0 : ℝ) 1, F (s : ℂ) = p s
  sides : ∀ x ∈ fillSquare, x.re = 0 ∨ x.re = 1 ∨ x.im = 1 → F x = y

/-- The curve has a filling. -/
def IsFilled (U : Set M) (q : ι → ℂ → M) (δ : ℝ) (y : M) (p : ℝ → M) : Prop :=
  ∃ (F : ℂ → M) (κ : Type) (_ : Finite κ) (h : κ → Hole ι), IsFilling U q δ y p F h

variable {U : Set M} {q : ι → ℂ → M} {δ : ℝ} {y : M}

/-- The constant curve is filled. -/
theorem isFilled_const (hy : y ∈ U) : IsFilled U q δ y fun _ => y :=
  ⟨fun _ => y, Empty, inferInstance, fun k => k.elim,
    continuousOn_const, fun k => k.elim, fun k => k.elim, fun k => k.elim, fun k => k.elim,
    fun _ _ _ => hy, fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- A homotopy in `U` may be put under a filling. -/
theorem IsFilled.of_homotopy {p p' : ℝ → M} (hp : IsFilled U q δ y p) (H : ℝ → ℝ → M)
    (hH : ContinuousOn (uncurry H) (Icc 0 1 ×ˢ Icc 0 1))
    (hU : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, H s t ∈ U)
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, H s 0 = p' s) (h1 : ∀ s ∈ Icc (0 : ℝ) 1, H s 1 = p s)
    (hl : ∀ t ∈ Icc (0 : ℝ) 1, H 0 t = y ∧ H 1 t = y) : IsFilled U q δ y p' := by
  obtain ⟨F, κ, _, h, hF⟩ := hp
  have hmap : MapsTo (affineRescale 0 1 (-1) 2) (fillSquare ∩ {z | 1 / 2 ≤ z.im}) fillSquare :=
    fun z ⟨⟨h1, h2⟩, h3⟩ => ⟨by simpa using h1,
      by simp only [mem_Icc, affineRescale_im]; constructor <;> linarith [h2.2, mem_ofPred_eq ▸ h3]⟩
  refine ⟨fun z => if z.im ≤ 1 / 2 then H z.re (2 * z.im) else F (affineRescale 0 1 (-1) 2 z), κ,
    ‹_›, fun k => (h k).comap 0 1 (-1) 2, ?_,
    fun k => (hF.good k).comap one_ne_zero two_ne_zero, fun k z hz => ?_, fun k l hkl => ?_,
    fun k x hx => ?_, fun x hx hnot => ?_, fun s hs => ?_, fun x hx hx' => ?_⟩
  · refine continuousOn_ite_le Complex.continuous_im _ ?_ ?_ fun z hz he => ?_
    · exact hH.comp (Complex.continuous_re.prodMk (continuous_const.mul Complex.continuous_im)
        ).continuousOn fun z hz => ⟨hz.1.1,
          show 0 ≤ 2 * z.im by linarith [hz.1.2.1],
          show 2 * z.im ≤ 1 by linarith [show z.im ≤ 1 / 2 from hz.2]⟩
    · exact hF.continuousOn.comp (contDiff_affineRescale _ _ _ _).continuous.continuousOn hmap
    · rw [show affineRescale 0 1 (-1) 2 z = ((z.re : ℝ) : ℂ) from
        Complex.ext (by simp) (by simp [he]), hF.bottom _ hz.1, he, ← h1 _ hz.1]
      norm_num
  · obtain ⟨h1', h2', h3'⟩ := hF.region_subset k hz
    simp only [affineRescale_re, affineRescale_im] at h1' h2' h3'
    exact ⟨by simpa using h1', by linarith, by linarith⟩
  · exact (hF.disjoint hkl).preimage _
  · have him : 1 / 2 < x.im := by
      have := (hF.region_subset k hx).2.1
      simp only [affineRescale_im] at this
      linarith
    rw [if_neg (not_le.2 him)]
    exact hF.eq_disc k _ hx
  · split_ifs with h'
    · exact hU _ hx.1 _ ⟨by linarith [hx.2.1], by linarith⟩
    · exact hF.mem _ (hmap ⟨hx, (not_le.1 h').le⟩) hnot
  · have : ((s : ℂ)).im ≤ 1 / 2 := by simp
    rw [if_pos this]
    simpa using h0 s hs
  · rcases hx' with e | e | e
    · split_ifs with h'
      · rw [e]; exact (hl _ ⟨by linarith [hx.2.1], by linarith⟩).1
      · exact hF.sides _ (hmap ⟨hx, (not_le.1 h').le⟩) (.inl (by simp [e]))
    · split_ifs with h'
      · rw [e]; exact (hl _ ⟨by linarith [hx.2.1], by linarith⟩).2
      · exact hF.sides _ (hmap ⟨hx, (not_le.1 h').le⟩) (.inr (.inl (by simp [e])))
    · rw [if_neg (by linarith)]
      exact hF.sides _ (hmap ⟨hx, show 1 / 2 ≤ x.im by linarith⟩) (.inr (.inr (by simp [e]; norm_num)))

/-- Fillings side by side fill the composite. -/
theorem IsFilled.append {p p' : ℝ → M} (hp : IsFilled U q δ y p)
    (hp' : IsFilled U q δ y p') :
    IsFilled U q δ y fun s => if s ≤ 1 / 2 then p (2 * s) else p' (2 * s - 1) := by
  obtain ⟨F, κ, _, h, hF⟩ := hp
  obtain ⟨G, κ', _, h', hG⟩ := hp'
  set A := affineRescale 0 2 0 1
  set B := affineRescale (-1) 2 0 1
  have hA : MapsTo A (fillSquare ∩ {z | z.re ≤ 1 / 2}) fillSquare := fun z ⟨⟨h1, h2⟩, h3⟩ =>
    ⟨by simp only [A, mem_Icc, affineRescale_re]; constructor <;> linarith [h1.1, mem_ofPred_eq ▸ h3],
      by simpa [A] using h2⟩
  have hB : MapsTo B (fillSquare ∩ {z | 1 / 2 ≤ z.re}) fillSquare := fun z ⟨⟨h1, h2⟩, h3⟩ =>
    ⟨by simp only [B, mem_Icc, affineRescale_re]; constructor <;> linarith [h1.2, mem_ofPred_eq ▸ h3],
      by simpa [B] using h2⟩
  have hleft : ∀ k, ∀ x ∈ ((h k).comap 0 2 0 1).region, 0 < x.re ∧ x.re < 1 / 2 := fun k x hx => by
    have := (hF.region_subset k hx).1
    simp only [mem_Ioo, affineRescale_re] at this
    constructor <;> linarith
  have hright : ∀ k, ∀ x ∈ ((h' k).comap (-1) 2 0 1).region, 1 / 2 < x.re ∧ x.re < 1 :=
    fun k x hx => by
      have := (hG.region_subset k hx).1
      simp only [mem_Ioo, affineRescale_re] at this
      constructor <;> linarith
  refine ⟨fun z => if z.re ≤ 1 / 2 then F (A z) else G (B z), κ ⊕ κ', inferInstance,
    Sum.elim (fun k => (h k).comap 0 2 0 1) fun k => (h' k).comap (-1) 2 0 1,
    ?_, ?_, ?_, ?_, ?_, fun x hx hnot => ?_, fun s hs => ?_, fun x hx hx' => ?_⟩
  · refine continuousOn_ite_le Complex.continuous_re _
      (hF.continuousOn.comp (contDiff_affineRescale _ _ _ _).continuous.continuousOn hA)
      (hG.continuousOn.comp (contDiff_affineRescale _ _ _ _).continuous.continuousOn hB)
      fun z hz he => ?_
    rw [hF.sides _ (hA ⟨hz, he.le⟩) (.inr (.inl (by simp [A, he]))),
      hG.sides _ (hB ⟨hz, he.ge⟩) (.inl (by simp [B, he]))]
  · rintro (k | k)
    exacts [(hF.good k).comap two_ne_zero one_ne_zero, (hG.good k).comap two_ne_zero one_ne_zero]
  · rintro (k | k) z hz
    · obtain ⟨⟨h1', h2'⟩, h3'⟩ := hF.region_subset k hz
      simp only [affineRescale_re, affineRescale_im] at h1' h2' h3'
      exact ⟨⟨by linarith, by linarith⟩, by simpa using h3'⟩
    · obtain ⟨⟨h1', h2'⟩, h3'⟩ := hG.region_subset k hz
      simp only [affineRescale_re, affineRescale_im] at h1' h2' h3'
      exact ⟨⟨by linarith, by linarith⟩, by simpa using h3'⟩
  · rintro (k | k) (l | l) hkl
    · exact (hF.disjoint fun e => hkl (congrArg Sum.inl e)).preimage _
    · exact disjoint_left.2 fun x hx hx' => by
        linarith [(hleft k x hx).2, (hright l x hx').1]
    · exact disjoint_left.2 fun x hx hx' => by
        linarith [(hleft l x hx').2, (hright k x hx).1]
    · exact (hG.disjoint fun e => hkl (congrArg Sum.inr e)).preimage _
  · rintro (k | k) x hx
    · show (if x.re ≤ 1 / 2 then F (A x) else G (B x)) = _
      rw [if_pos (hleft k x hx).2.le]
      exact hF.eq_disc k _ hx
    · show (if x.re ≤ 1 / 2 then F (A x) else G (B x)) = _
      rw [if_neg (not_le.2 (hright k x hx).1)]
      exact hG.eq_disc k _ hx
  · split_ifs with h''
    · exact hF.mem _ (hA ⟨hx, h''⟩) fun k => hnot (.inl k)
    · exact hG.mem _ (hB ⟨hx, (not_le.1 h'').le⟩) fun k => hnot (.inr k)
  · simp only [Complex.ofReal_re]
    split_ifs with h''
    · rw [show A s = ((2 * s : ℝ) : ℂ) from Complex.ext (by simp [A]) (by simp [A]),
        hF.bottom _ ⟨by linarith [hs.1], by linarith⟩]
    · rw [show B s = ((2 * s - 1 : ℝ) : ℂ) from
        Complex.ext (by simp [B]; ring) (by simp [B]),
        hG.bottom _ ⟨by linarith, by linarith [hs.2]⟩]
  · split_ifs with h''
    · refine hF.sides _ (hA ⟨hx, h''⟩) ?_
      rcases hx' with e | e | e
      · exact .inl (by simp [A, e])
      · linarith
      · exact .inr (.inr (by simp [A, e]))
    · refine hG.sides _ (hB ⟨hx, (not_le.1 h'').le⟩) ?_
      rcases hx' with e | e | e
      · linarith
      · exact .inr (.inl (by simp [B, e]; norm_num))
      · exact .inr (.inr (by simp [B, e]))

/-- The reflected filling fills the reverse. -/
theorem IsFilled.reverse {p : ℝ → M} (hp : IsFilled U q δ y p) :
    IsFilled U q δ y fun s => p (1 - s) := by
  obtain ⟨F, κ, _, h, hF⟩ := hp
  have hmap : MapsTo (affineRescale 1 (-1) 0 1) fillSquare fillSquare := fun z ⟨h1, h2⟩ =>
    ⟨by simp only [mem_Icc, affineRescale_re]; constructor <;> linarith [h1.1, h1.2], by simpa using h2⟩
  refine ⟨F ∘ affineRescale 1 (-1) 0 1, κ, ‹_›, fun k => (h k).comap 1 (-1) 0 1,
    hF.continuousOn.comp (contDiff_affineRescale _ _ _ _).continuous.continuousOn hmap,
    fun k => (hF.good k).comap (by norm_num) one_ne_zero, fun k z hz => ?_,
    fun k l hkl => (hF.disjoint hkl).preimage _, fun k x hx => hF.eq_disc k _ hx,
    fun x hx hnot => hF.mem _ (hmap hx) hnot, fun s hs => ?_, fun x hx hx' => ?_⟩
  · obtain ⟨⟨h1', h2'⟩, h3'⟩ := hF.region_subset k hz
    simp only [affineRescale_re, affineRescale_im] at h1' h2' h3'
    exact ⟨⟨by linarith, by linarith⟩, by simpa using h3'⟩
  · show F (affineRescale 1 (-1) 0 1 s) = p (1 - s)
    rw [show affineRescale 1 (-1) 0 1 s = ((1 - s : ℝ) : ℂ) from
      Complex.ext (by simp; ring) (by simp), hF.bottom _ ⟨by linarith [hs.2], by linarith [hs.1]⟩]
  · refine hF.sides _ (hmap hx) ?_
    rcases hx' with e | e | e
    · exact .inr (.inl (by simp [e]))
    · exact .inl (by simp [e])
    · exact .inr (.inr (by simp [e]))

/-- A filling carried along a path `g` from `y` to `x`: it fills `g`, the curve, `g` back, run on
the two first quarters and the last half. -/
theorem IsFilled.conj {x : M} {p : ℝ → M} (hp : IsFilled U q δ x p) {g : ℝ → M}
    (hg : Continuous g) (hgU : ∀ t, g t ∈ U) (hg0 : g 0 = y) (hg1 : g 1 = x) :
    IsFilled U q δ y fun s =>
      if s ≤ 1 / 2 then (if s ≤ 1 / 4 then g (4 * s) else p (4 * s - 1)) else g (2 - 2 * s) := by
  obtain ⟨F, κ, _, h, hF⟩ := hp
  set A := affineRescale (-1) 4 0 2
  have hA : MapsTo A (fillSquare ∩ {z | z.re ≤ 1 / 2} ∩ {z | 1 / 4 ≤ z.re} ∩ {z | z.im ≤ 1 / 2})
      fillSquare := fun z ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ => by
    rw [mem_ofPred_eq] at h3 h4 h5
    exact ⟨⟨by simp [A]; linarith, by simp [A]; linarith⟩,
      ⟨by simpa [A] using h2.1, by simp [A]; linarith⟩⟩
  set mid : ℂ → M := fun z => if z.im ≤ 1 / 2 then F (A z) else g (2 - 2 * z.im)
  set lft : ℂ → M := fun z => g (max 0 (4 * z.re - max 0 (2 * z.im - 1)))
  set rgt : ℂ → M := fun z => g (max 0 (2 * (1 - z.re) - max 0 (2 * z.im - 1)))
  have hreg : ∀ k, ∀ z ∈ ((h k).comap (-1) 4 0 2).region,
      (1 / 4 < z.re ∧ z.re < 1 / 2) ∧ z.im < 1 / 2 := fun k z hz => by
    have := hF.region_subset k hz
    obtain ⟨⟨h1, h2⟩, -, h3⟩ := this
    simp only [affineRescale_re, affineRescale_im] at h1 h2 h3
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  have hmid : ∀ z ∈ fillSquare, (z.re = 1 / 4 ∨ z.re = 1 / 2) →
      mid z = g (max 0 (1 - max 0 (2 * z.im - 1))) := fun z hz he => by
    simp only [mid]
    split_ifs with h'
    · rw [hF.sides _ (hA ⟨⟨⟨hz, show z.re ≤ 1 / 2 by rcases he with e | e <;> linarith⟩,
          show 1 / 4 ≤ z.re by rcases he with e | e <;> linarith⟩, h'⟩)
          (he.elim (fun e => .inl (by simp [A, e])) fun e => .inr (.inl (by simp [A, e]; norm_num))),
        max_eq_left (show 2 * z.im - 1 ≤ 0 by linarith), sub_zero, max_eq_right zero_le_one, hg1]
    · rw [max_eq_right (show (0 : ℝ) ≤ 2 * z.im - 1 by linarith [not_le.1 h']),
        max_eq_right (show (0 : ℝ) ≤ 1 - (2 * z.im - 1) by linarith [hz.2.2])]
      ring_nf
  refine ⟨fun z => if z.re ≤ 1 / 2 then (if z.re ≤ 1 / 4 then lft z else mid z) else rgt z, κ,
    ‹_›, fun k => (h k).comap (-1) 4 0 2, ?_,
    fun k => (hF.good k).comap (by norm_num) two_ne_zero, fun k z hz => ?_,
    fun k l hkl => (hF.disjoint hkl).preimage _, fun k z hz => ?_, fun z hz hnot => ?_,
    fun s hs => ?_, fun z hz hz' => ?_⟩
  · refine continuousOn_ite_le Complex.continuous_re _ ?_ (hg.comp (by fun_prop)).continuousOn
      fun z hz he => ?_
    · refine continuousOn_ite_le Complex.continuous_re _ (hg.comp (by fun_prop)).continuousOn ?_
        fun z hz he => ?_
      · exact continuousOn_ite_le Complex.continuous_im _
          (hF.continuousOn.comp (contDiff_affineRescale _ _ _ _).continuous.continuousOn hA)
          (hg.comp (by fun_prop)).continuousOn fun z hz he => by
            rw [hF.sides _ (hA ⟨hz, he.le⟩) (.inr (.inr (by simp [A, he]))), he]
            norm_num [hg1]
      · rw [hmid z hz.1 (.inl he)]
        simp only [lft, he]
        norm_num
    · rw [if_neg (by linarith), hmid z hz (.inr he)]
      simp only [rgt, he]
      norm_num
  · obtain ⟨⟨h1', h2'⟩, h3', h4'⟩ := hF.region_subset k hz
    simp only [affineRescale_re, affineRescale_im] at h1' h2' h3' h4'
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · obtain ⟨⟨h1, h2⟩, h3⟩ := hreg k z hz
    show (if z.re ≤ 1 / 2 then (if z.re ≤ 1 / 4 then lft z else mid z) else rgt z) = _
    rw [if_pos h2.le, if_neg (not_le.2 h1)]
    simp only [mid, if_pos h3.le]
    exact hF.eq_disc k _ hz
  · split_ifs with a b
    · exact hgU _
    · simp only [mid]
      split_ifs with c
      · exact hF.mem _ (hA ⟨⟨⟨hz, a⟩, (not_le.1 b).le⟩, c⟩) hnot
      · exact hgU _
    · exact hgU _
  · simp only [Complex.ofReal_re]
    split_ifs with a b
    · simp only [lft, Complex.ofReal_re, Complex.ofReal_im]
      norm_num
      rw [max_eq_right (by linarith [hs.1])]
    · simp only [mid, Complex.ofReal_im]
      rw [if_pos (by norm_num), show A s = ((4 * s - 1 : ℝ) : ℂ) from
        Complex.ext (by simp [A]; ring) (by simp [A]),
        hF.bottom _ ⟨by linarith, by linarith⟩]
    · simp only [rgt, Complex.ofReal_re, Complex.ofReal_im]
      norm_num
      rw [max_eq_right (by linarith [hs.2])]
      ring_nf
  · rcases hz' with e | e | e
    · rw [if_pos (by linarith), if_pos (by linarith)]
      simp only [lft, e]
      rw [max_eq_left (by linarith [le_max_left (0 : ℝ) (2 * z.im - 1)]), hg0]
    · rw [if_neg (by linarith)]
      simp only [rgt, e]
      rw [max_eq_left (by linarith [le_max_left (0 : ℝ) (2 * z.im - 1)]), hg0]
    · have hm : max (0 : ℝ) (2 * z.im - 1) = 1 := by rw [e]; norm_num
      split_ifs with a b
      · simp only [lft, hm]
        rw [max_eq_left (by linarith), hg0]
      · simp only [mid, e]
        norm_num [hg0]
      · simp only [rgt, hm]
        rw [max_eq_left (by linarith), hg0]

/-- Only the values on the interval count. -/
theorem IsFilled.congr {p p' : ℝ → M} (hp : IsFilled U q δ y p)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, p' s = p s) : IsFilled U q δ y p' := by
  obtain ⟨F, κ, _, h', hF⟩ := hp
  exact ⟨F, κ, ‹_›, h', { hF with bottom := fun s hs => (hF.bottom s hs).trans (h s hs).symm }⟩

/-- On the chord from a point of the circle to `1`, the map of the square whose zero is the centre
of the hole of a rim. -/
def rimChord (z : ℂ) : ℂ :=
  ((1 - z.im : ℝ) : ℂ) * Complex.exp ((2 * Real.pi * z.re : ℝ) * Complex.I) + (z.im : ℂ)

theorem contDiff_rimChord : ContDiff ℝ ∞ rimChord :=
  ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub Complex.imCLM.contDiff)).mul
    (((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul Complex.reCLM.contDiff)).mul
      contDiff_const).cexp)).add (Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff)

theorem rimChord_eq_one {z : ℂ} (h : z.re = 0 ∨ z.re = 1 ∨ z.im = 1) : rimChord z = 1 := by
  rcases h with e | e | e
  · simp [rimChord, e]
  · simp [rimChord, e, Complex.exp_two_pi_mul_I]
  · simp [rimChord, e]

theorem rimChord_ofReal (s : ℝ) :
    rimChord s = Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I) := by simp [rimChord]

/-- The hole of a rim. -/
def rimRegion : Set ℂ := fillSquare ∩ rimChord ⁻¹' closedBall 0 (1 / 2)

theorem rimRegion_subset : rimRegion ⊆ fillInterior := fun z ⟨hz, hn⟩ => by
  rw [mem_preimage, mem_closedBall_zero_iff] at hn
  have hne : ∀ {w : ℂ}, ‖w‖ = 1 → rimChord z ≠ w := fun hw e => by rw [e, hw] at hn; norm_num at hn
  refine ⟨⟨lt_of_le_of_ne hz.1.1 fun e => hne norm_one (rimChord_eq_one (.inl e.symm)),
    lt_of_le_of_ne hz.1.2 fun e => hne norm_one (rimChord_eq_one (.inr (.inl e)))⟩,
    lt_of_le_of_ne hz.2.1 fun e => ?_,
    lt_of_le_of_ne hz.2.2 fun e => hne norm_one (rimChord_eq_one (.inr (.inr e)))⟩
  exact hne (Complex.norm_exp_ofReal_mul_I (2 * Real.pi * z.re)) (by simp [rimChord, ← e])

theorem cos_lt_one_of_mem {z : ℂ} (hz : z ∈ fillInterior) :
    Real.cos (2 * Real.pi * z.re) < 1 := by
  refine lt_of_le_of_ne (Real.cos_le_one _) fun e => ?_
  have h := (Real.cos_eq_one_iff_of_lt_of_lt (by nlinarith [hz.1.1, Real.pi_pos])
    (by nlinarith [hz.1.2, Real.pi_pos])).1 e
  nlinarith [hz.1.1, Real.pi_pos]

theorem injOn_rimChord : InjOn rimChord fillInterior := by
  intro z hz z' hz' h
  set e : ℝ → ℂ := fun s => Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I)
  have he : ∀ w, rimChord w = 1 + ((1 - w.im : ℝ) : ℂ) * (e w.re - 1) := fun w => by
    simp only [rimChord, e]; push_cast; ring
  rw [he, he, add_right_inj] at h
  have hrs : ∀ w : ℂ, (e w.re).re = Real.cos (2 * Real.pi * w.re) ∧
      (e w.re).im = Real.sin (2 * Real.pi * w.re) := fun w =>
    ⟨Complex.exp_ofReal_mul_I_re _, Complex.exp_ofReal_mul_I_im _⟩
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, sub_zero, hrs] at h1 h2
  set a := 1 - z.im
  set b := 1 - z'.im
  set c := Real.cos (2 * Real.pi * z.re)
  set c' := Real.cos (2 * Real.pi * z'.re)
  set v := Real.sin (2 * Real.pi * z.re)
  set v' := Real.sin (2 * Real.pi * z'.re)
  have hc : c < 1 := cos_lt_one_of_mem hz
  have hc' : c' < 1 := cos_lt_one_of_mem hz'
  have ha : 0 < a := by simp only [a]; linarith [hz.2.2]
  have hb : 0 < b := by simp only [b]; linarith [hz'.2.2]
  have hsq : a ^ 2 * (2 - 2 * c) = b ^ 2 * (2 - 2 * c') := by
    have e1 : c ^ 2 + v ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    have e2 : c' ^ 2 + v' ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    nlinarith [congrArg (· ^ 2) h1, congrArg (· ^ 2) h2]
  have hab : a = b := by
    have : a ^ 2 * (2 - 2 * c) = a * b * (2 - 2 * c') := by nlinarith
    nlinarith [mul_pos hb (sub_pos.2 hc'), mul_pos ha (sub_pos.2 hc)]
  rw [hab] at h1 h2
  have hcc : c = c' := by nlinarith [mul_left_cancel₀ hb.ne' h1]
  have hvv : v = v' := mul_left_cancel₀ hb.ne' h2
  have hexp : Circle.exp (2 * Real.pi * z.re) = Circle.exp (2 * Real.pi * z'.re) :=
    Subtype.ext (Complex.ext
      (by rw [Circle.coe_exp, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_re]; exact hcc)
      (by rw [Circle.coe_exp, Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
        Complex.exp_ofReal_mul_I_im]; exact hvv))
  refine Complex.ext ?_ (by simp only [a, b] at hab; linarith)
  rcases FundamentalGroup.eq_or_of_exp_eq (t := ⟨z.re, Ioo_subset_Icc_self hz.1⟩)
    (t' := ⟨z'.re, Ioo_subset_Icc_self hz'.1⟩) hexp with h' | ⟨h', -⟩ | ⟨h', -⟩
  · exact congrArg Subtype.val h'
  · exact absurd (congrArg Subtype.val h') hz.1.1.ne'
  · exact absurd (congrArg Subtype.val h') hz.1.2.ne

theorem surjOn_rimChord : SurjOn rimChord rimRegion (closedBall 0 (1 / 2)) := by
  intro w hw
  rw [mem_closedBall_zero_iff] at hw
  have hn : w.re ^ 2 + w.im ^ 2 ≤ 1 / 4 := by
    have := Complex.normSq_eq_norm_sq w
    rw [Complex.normSq_apply] at this
    nlinarith [norm_nonneg w]
  set n := (w.re - 1) ^ 2 + w.im ^ 2
  have hpos : 0 < n := by simp only [n]; nlinarith
  set k := 2 * (1 - w.re) / n with hk
  have hkn : k * n = 2 * (1 - w.re) := by rw [hk]; field_simp
  have hk1 : 1 ≤ k := by rw [hk, le_div_iff₀ hpos]; simp only [n]; nlinarith
  set e : ℂ := ⟨1 + k * (w.re - 1), k * w.im⟩
  have he : ‖e‖ = 1 := by
    have h : Complex.normSq e = 1 := by
      simp only [e, Complex.normSq_mk]
      nlinarith [congrArg (· * k) hkn]
    rw [Complex.norm_def, h, Real.sqrt_one]
  obtain ⟨s, hs⟩ := FundamentalGroup.exists_unitInterval_exp_eq
    ⟨e, mem_sphere_zero_iff_norm.2 he⟩
  have hs' : Complex.exp ((2 * Real.pi * (s : ℝ) : ℝ) * Complex.I) = e := by
    rw [← Circle.coe_exp]; exact congrArg Subtype.val hs
  have hkinv : 1 / k ≤ 1 := by rw [div_le_one (by linarith)]; exact hk1
  have hval : rimChord ⟨(s : ℝ), 1 - 1 / k⟩ = w := by
    simp only [rimChord, hs']
    apply Complex.ext <;> simp [e] <;> field_simp
    ring
  refine ⟨⟨(s : ℝ), 1 - 1 / k⟩, ⟨⟨s.2, show 0 ≤ 1 - 1 / k by linarith,
    show 1 - 1 / k ≤ 1 by linarith [show (0 : ℝ) ≤ 1 / k by positivity]⟩, ?_⟩, hval⟩
  rw [mem_preimage, mem_closedBall_zero_iff, hval]
  exact hw

theorem injective_fderiv_rimChord {z : ℂ} (hz : z ∈ fillInterior) :
    Injective (fderiv ℝ rimChord z) := by
  set E := Complex.exp ((2 * Real.pi * z.re : ℝ) * Complex.I) with hE
  have hd : HasFDerivAt rimChord
      (((1 - z.im : ℝ) : ℂ) • (E • ((Complex.ofRealCLM.comp ((2 * Real.pi) • Complex.reCLM)).smulRight
        Complex.I)) + E • Complex.ofRealCLM.comp (-Complex.imCLM) +
        Complex.ofRealCLM.comp Complex.imCLM) z := by
    refine HasFDerivAt.add (HasFDerivAt.mul
      (Complex.ofRealCLM.hasFDerivAt.comp z (Complex.imCLM.hasFDerivAt.const_sub 1)) ?_)
      (Complex.ofRealCLM.hasFDerivAt.comp z Complex.imCLM.hasFDerivAt)
    have h := ((Complex.ofRealCLM.hasFDerivAt.comp z
      (Complex.reCLM.hasFDerivAt.const_mul (2 * Real.pi))).smul_const Complex.I).cexp
    simpa [hE, Function.comp_def, smul_eq_mul] using h
  rw [hd.fderiv, injective_iff_map_eq_zero]
  intro v hv
  have hc : Real.cos (2 * Real.pi * z.re) < 1 := cos_lt_one_of_mem hz
  have hEre : E.re = Real.cos (2 * Real.pi * z.re) := Complex.exp_ofReal_mul_I_re _
  have hEim : E.im = Real.sin (2 * Real.pi * z.re) := Complex.exp_ofReal_mul_I_im _
  have h1 := congrArg Complex.re hv
  have h2 := congrArg Complex.im hv
  simp [hEre, hEim] at h1 h2
  have hsq := Real.cos_sq_add_sin_sq (2 * Real.pi * z.re)
  set c := Real.cos (2 * Real.pi * z.re)
  set w := Real.sin (2 * Real.pi * z.re)
  set a := (1 - z.im) * (2 * Real.pi * v.re)
  have ha : a * (1 - c) = 0 := by
    simp only [a]
    nlinarith [congrArg (· * w) h1, congrArg (· * c) h2]
  have ha0 : a = 0 := (mul_eq_zero.1 ha).resolve_right (by linarith)
  have hre : v.re = 0 := by
    have h3 : (0 : ℝ) < (1 - z.im) * (2 * Real.pi) :=
      mul_pos (by linarith [hz.2.2]) (by positivity)
    have : (1 - z.im) * (2 * Real.pi) * v.re = 0 := by simp only [a] at ha0; linarith
    exact (mul_eq_zero.1 this).resolve_left h3.ne'
  have him : v.im = 0 := by
    rw [hre] at h1
    have : v.im * (1 - c) = 0 := by nlinarith
    exact (mul_eq_zero.1 this).resolve_right (by linarith)
  exact Complex.ext hre him

/-- The rim of a disc is filled by the disc. -/
theorem isFilled_rim (i : ι) (hq : ContinuousOn (q i) (closedBall 0 1)) (hδ : 0 < δ)
    (hcollar : ∀ x : ℂ, 1 - δ < ‖x‖ → ‖x‖ ≤ 1 → q i x ∈ U) :
    IsFilled U q δ (q i 1) fun s => q i (Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I)) := by
  set retr : ℂ → ℂ := fun w => (max 1 ‖w‖)⁻¹ • w with hretr
  have hretrc : Continuous retr :=
    ((continuous_const.max continuous_norm).inv₀ fun w =>
      (lt_of_lt_of_le one_pos (le_max_left 1 ‖w‖)).ne').smul continuous_id
  have hnorm : ∀ w, ‖retr w‖ = ‖w‖ / max 1 ‖w‖ := fun w => by
    rw [hretr, norm_smul, norm_inv, Real.norm_of_nonneg (zero_le_one.trans (le_max_left _ _)),
      inv_mul_eq_div]
  have hball : ∀ w, retr w ∈ closedBall (0 : ℂ) 1 := fun w => by
    rw [mem_closedBall_zero_iff, hnorm, div_le_one (lt_of_lt_of_le one_pos (le_max_left _ _))]
    exact le_max_right _ _
  have hout : ∀ w : ℂ, 1 ≤ ‖w‖ → retr w = ‖w‖⁻¹ • w := fun w hw => by
    rw [hretr]; simp only [max_eq_right hw]
  have htwo : ∀ w : ℂ, ‖w‖ = 1 → retr (2 * w) = w := fun w hw => by
    rw [hout _ (by simp [hw])]
    simp [hw, Complex.real_smul]
  have hchart : ContDiff ℝ ∞ fun z => 2 * rimChord z := contDiff_const.mul contDiff_rimChord
  refine ⟨fun z => q i (retr (2 * rimChord z)), Unit, inferInstance,
    fun _ => ⟨i, fun z => 2 * rimChord z, rimRegion⟩,
    hq.comp (hretrc.comp hchart.continuous).continuousOn fun z _ => hball _, fun _ => ?_,
    fun _ => rimRegion_subset, Subsingleton.pairwise, fun _ x hx => ?_, fun x hx hnot => ?_, fun s _ => ?_,
    fun x _ hx => ?_⟩
  · refine ⟨hchart, isCompact_fillSquare.inter_right
      (isClosed_closedBall.preimage contDiff_rimChord.continuous),
      ⟨fun x hx => ?_, ?_, ?_⟩, fun x hx => ?_⟩
    · have := mem_closedBall_zero_iff.1 hx.2
      rw [mem_closedBall_zero_iff, norm_mul]
      norm_num
      linarith
    · exact fun x hx x' hx' h => injOn_rimChord (rimRegion_subset hx) (rimRegion_subset hx')
        (mul_left_cancel₀ two_ne_zero h)
    · intro w hw
      obtain ⟨x, hx, hxw⟩ := surjOn_rimChord (show w / 2 ∈ closedBall (0 : ℂ) (1 / 2) by
        rw [mem_closedBall_zero_iff] at hw ⊢; rw [norm_div]; norm_num; linarith)
      exact ⟨x, hx, show 2 * rimChord x = w by rw [hxw]; ring⟩
    · have hinj := injective_fderiv_rimChord (rimRegion_subset hx)
      have : Injective (fderiv ℝ (fun z => (2 : ℂ) * rimChord z) x) := by
        rw [fderiv_const_mul ((contDiff_rimChord.differentiable (by simp)) x)]
        exact fun a b h => hinj (mul_left_cancel₀ two_ne_zero h)
      exact ⟨this, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl
        (f := (fderiv ℝ (fun z => (2 : ℂ) * rimChord z) x).toLinearMap)).1 this⟩
  · have h : ‖2 * rimChord x‖ ≤ 1 := by
      have := mem_closedBall_zero_iff.1 hx.2
      rw [norm_mul]; norm_num; linarith
    show q i (retr (2 * rimChord x)) = q i (2 * rimChord x)
    rw [hretr]
    simp only [max_eq_left h, inv_one, one_smul]
  · have h := hnot ()
    refine hcollar _ ?_ (mem_closedBall_zero_iff.1 (hball _))
    rw [hnorm]
    by_cases h1 : ‖2 * rimChord x‖ ≤ 1
    · rw [max_eq_left h1, div_one]
      by_contra hle
      refine h ⟨⟨hx, ?_⟩, mem_closedBall_zero_iff.2 (not_lt.1 hle)⟩
      rw [mem_preimage, mem_closedBall_zero_iff]
      rw [norm_mul] at h1
      norm_num at h1
      linarith
    · rw [max_eq_right (not_le.1 h1).le, div_self (by linarith)]
      linarith
  · show q i (retr (2 * rimChord s)) = _
    rw [rimChord_ofReal, htwo _ (Complex.norm_exp_ofReal_mul_I _)]
  · show q i (retr (2 * rimChord x)) = _
    rw [rimChord_eq_one hx, htwo _ norm_one]

/-- A loop of `U` as a curve of `M`. -/
def loopCurveIn {a b : ↥U} (p : Path a b) (s : ℝ) : M := p.extend s

/-- The classes of loops with fillings. -/
def filledClasses (q : ι → ℂ → M) (δ : ℝ) (y : ↥U) : Subgroup (FundamentalGroup (↥U) y) where
  carrier := {g | ∃ p : Path y y, FundamentalGroup.fromPath (.mk p) = g ∧
    IsFilled U q δ y (loopCurveIn p)}
  one_mem' := ⟨Path.refl y, rfl, (isFilled_const y.2).congr fun s _ => by simp [loopCurveIn]⟩
  mul_mem' := by
    rintro _ _ ⟨p, rfl, hp⟩ ⟨p', rfl, hp'⟩
    refine ⟨p'.trans p, rfl, (hp'.append hp).congr fun s _ => ?_⟩
    simp only [loopCurveIn]
    split_ifs with h
    · rw [Path.extend_trans_of_le_half _ _ h]
    · rw [Path.extend_trans_of_half_le _ _ (not_le.1 h).le]
  inv_mem' := by
    rintro _ ⟨p, rfl, hp⟩
    exact ⟨p.symm, rfl, hp.reverse.congr fun s _ => by simp [loopCurveIn, Path.extend_symm_apply]⟩

/-- Having a filling depends only on the class. -/
theorem isFilled_of_homotopic {y : ↥U} {p p' : Path y y} (h : p'.Homotopic p)
    (hp : IsFilled U q δ y (loopCurveIn p)) : IsFilled U q δ y (loopCurveIn p') := by
  obtain ⟨H⟩ := h
  have hpr : ∀ {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1), Set.projIcc 0 1 zero_le_one s = ⟨s, hs⟩ :=
    fun hs => Set.projIcc_of_mem _ hs
  refine hp.of_homotopy (fun s t => (H (Set.projIcc 0 1 zero_le_one t,
    Set.projIcc 0 1 zero_le_one s) : M)) (Continuous.continuousOn (by fun_prop))
    (fun s _ t _ => (H _).2) (fun s hs => ?_) (fun s hs => ?_) fun t _ => ⟨?_, ?_⟩
  · simp [loopCurveIn, Set.projIcc_left, Path.extend_apply _ hs, hpr hs]
  · simp [loopCurveIn, Set.projIcc_right, Path.extend_apply _ hs, hpr hs]
  · simp [Set.projIcc_left]
  · simp [Set.projIcc_right]

theorem mem_filledClasses_iff {y : ↥U} {p : Path y y} :
    FundamentalGroup.fromPath (.mk p) ∈ filledClasses q δ y ↔
      IsFilled U q δ y (loopCurveIn p) :=
  ⟨fun ⟨_, hpp', hp'⟩ => isFilled_of_homotopic (Path.Homotopic.Quotient.exact hpp').symm hp',
    fun h => ⟨p, rfl, h⟩⟩

/-- A filled loop stays filled when carried along a path. -/
theorem IsFilled.transport {a y : ↥U} {p : Path a a} (g : Path y a)
    (hp : IsFilled U q δ a (loopCurveIn p)) :
    IsFilled U q δ y (loopCurveIn ((g.trans p).trans g.symm)) := by
  refine (hp.conj (g := loopCurveIn g) (by unfold loopCurveIn; fun_prop)
    (fun t => (g.extend t).2) (by simp [loopCurveIn]) (by simp [loopCurveIn])).congr fun s hs => ?_
  simp only [loopCurveIn]
  split_ifs with h h'
  · rw [Path.extend_trans_of_le_half _ _ h, Path.extend_trans_of_le_half _ _ (by linarith)]
    ring_nf
  · rw [Path.extend_trans_of_le_half _ _ h, Path.extend_trans_of_half_le _ _ (by linarith)]
    ring_nf
  · rw [Path.extend_trans_of_half_le _ _ (not_le.1 h).le, Path.extend_symm_apply]
    ring_nf

theorem normal_filledClasses (y : ↥U) : (filledClasses q δ y).Normal := ⟨by
  rintro _ ⟨p, rfl, hp⟩ a
  induction a using Quotient.inductionOn with
  | h g =>
    show FundamentalGroup.fromPath (.mk g) * _ * (FundamentalGroup.fromPath (.mk g))⁻¹ ∈ _
    have := mem_filledClasses_iff.2 (hp.transport g.symm)
    convert this using 1
    simp [FundamentalGroup.inv_def, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm, Path.symm_symm, Path.Homotopic.Quotient.trans_assoc]
    rfl⟩

/-- **Loops killed by the rims are filled.** A loop of `U` in the normal closure of the classes
representing the rims of discs with collars in `U` is filled by these discs. -/
theorem isFilled_of_mem_normalClosure (hq : ∀ i, ContinuousOn (q i) (closedBall 0 1)) (hδ : 0 < δ)
    (hcollar : ∀ i, ∀ x : ℂ, 1 - δ < ‖x‖ → ‖x‖ ≤ 1 → q i x ∈ U) {y : ↥U}
    (old : ι → C(Circle, ↥U))
    (hold : ∀ i (s : ℝ), (old i (Circle.exp (2 * Real.pi * s)) : M) =
      q i (Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I)))
    {p : Path y y} (hp : FundamentalGroup.fromPath (.mk p) ∈
      Subgroup.normalClosure {a | ∃ i, FundamentalGroup.RepresentsLoop a (old i)}) :
    IsFilled U q δ y (loopCurveIn p) := by
  have := normal_filledClasses (q := q) (δ := δ) y
  refine mem_filledClasses_iff.1 (Subgroup.normalClosure_le_normal ?_ hp)
  rintro a ⟨i, g, hg⟩
  have hone : ((old i 1 : ↥U) : M) = q i 1 := by simpa using hold i 0
  have hloop : IsFilled U q δ (old i 1) (loopCurveIn (FundamentalGroup.circleLoop (old i))) := by
    rw [hone]
    refine (isFilled_rim i (hq i) hδ (hcollar i)).congr fun s hs => ?_
    simp only [loopCurveIn]
    rw [Path.extend_apply _ hs]
    exact hold i s
  have key := mem_filledClasses_iff.2 (hloop.transport g)
  convert key using 1
  suffices h : a = FundamentalGroup.fromPath
      (.mk ((g.trans (FundamentalGroup.circleLoop (old i))).trans g.symm)) by rw [h]; rfl
  refine (FundamentalGroup.fundamentalGroupMulEquivOfPath g).injective ?_
  rw [hg, FundamentalGroup.fundamentalGroupMulEquivOfPath_apply]
  simp [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

end DiscEmbedding
