/-
Window data of a slide and the potential of its arc.
-/
import Canon.Lemmas.FloerApplications.Signs.Slide.BandJump
import Canon.Lemmas.FloerApplications.Signs.Slide.BandPotential

/-!
# Far data beside the arc of a slide

The arc between the old and the kept circle cuts a region of `a` and the cores into the sides
above and below.  Window data whose compact set misses a neighbourhood of the arc read a function
that is constant off the curves, within each region, through its change between two points over
and under the middle of the arc.

## Main results

* `FarFloer.Signs.exists_slideFarData`: the data and the potential.
-/

open Set Function Filter Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open FloerAnalysis FloerAnalysis.HS
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Signs

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [CompactSpace S] {d : ℕ} {K : Set S} (B : SlideFrame S d K)

/-- The arc consists of the real points between the two circles. -/
theorem mem_segment_iff {z : ℂ} :
    z ∈ segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft ↔
      z.re ∈ Icc B.shape.oldRight B.shape.keptLeft ∧ z.im = 0 := by
  rw [show segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft =
      (fun x : ℝ => (x : ℂ)) '' Icc B.shape.oldRight B.shape.keptLeft by
    rw [← segment_eq_Icc B.shape.oldRight_lt.le,
      show (fun x : ℝ => (x : ℂ)) = ⇑Complex.ofRealCLM from rfl]
    exact (image_segment ℝ Complex.ofRealCLM.toLinearMap.toAffineMap _ _).symm]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨by simpa using hx, by simp⟩
  · rintro ⟨hz, hy⟩
    exact ⟨z.re, hz, Complex.ext rfl (by simp [hy])⟩

/-- The arc lies in the window. -/
theorem segment_subset_window :
    segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft ⊆ B.window := fun z hz => by
  obtain ⟨hre, him⟩ := (mem_segment_iff B).1 hz
  have hδ := B.δ_pos
  rw [show z = ((z.re : ℝ) : ℂ) from Complex.ext rfl (by simp [him])]
  exact B.enlarge_subset (B.shape.ofReal_mem_enlarge B.small
    (Or.inl (Or.inr ⟨by linarith [hre.1], by linarith [hre.2]⟩)))

/-- The cores miss the part of the window between the old and the kept circle. -/
theorem notMem_core_of_between {z : ℂ} (hz : z ∈ B.window)
    (hre : z.re ∈ Ioo B.shape.oldRight B.shape.keptLeft) :
    B.chart z ∉ circleSet B.coreCurve := by
  intro h
  obtain ⟨l, hl⟩ := mem_iUnion.1 h
  rw [B.range_coreCurve] at hl
  have hδ := B.δ_pos
  have hround : ∀ {p q : ℝ}, p < q → range (roundCurve p q) ⊆ B.window →
      (q ≤ B.shape.oldRight ∨ B.shape.keptLeft ≤ p) → B.chart z ∉ B.chart '' roundCircle p q := by
    rintro p q hpq hsub hside ⟨z', hz', he⟩
    rw [range_roundCurve hpq] at hsub
    obtain rfl := B.isDisc.injOn (B.window_subset (hsub hz')) (B.window_subset hz) he
    have e : (z'.re - p) * (z'.re - q) + z'.im ^ 2 = 0 := (roundForm_eq _ _ z').symm.trans hz'
    rcases hside with hs | hs
    · linarith [(mem_Icc_of_form_nonpos hpq.le e.le).2, hre.1]
    · linarith [(mem_Icc_of_form_nonpos hpq.le e.le).1, hre.2]
  by_cases hk : l = B.kept
  · subst hk
    rw [B.shell_kept, range_roundBand_core _ B.shape.kept_lt B.δ_pos] at hl
    exact hround B.shape.kept_lt (B.range_roundCurve_subset_window B.shape.kept_lt
      (Or.inl (Or.inr ⟨by linarith [B.shape.oldRight_lt], by linarith⟩))
      (Or.inr ⟨by linarith, by linarith [B.shape.keptRight_lt]⟩)) (Or.inr le_rfl) hl
  by_cases hs : l = B.slid
  · subst hs
    rw [B.shell_slid, range_roundBand_core _ B.shape.old_lt B.δ_pos] at hl
    exact hround B.shape.old_lt (B.range_roundCurve_subset_window B.shape.old_lt
      (Or.inl (Or.inl ⟨by linarith [B.shape.outLeft_lt], by linarith⟩))
      (Or.inl (Or.inr ⟨by linarith, by linarith [B.shape.oldRight_lt]⟩))) (Or.inl le_rfl) hl
  obtain ⟨θ, hθ⟩ := hl
  exact B.shell_window l hk hs (θ, 0) (by simp) ⟨z, hz, hθ.symm⟩

/-- The open box about the arc, of height `ε`. -/
def arcBox (ε : ℝ) : Set ℂ :=
  {z | z.re ∈ Ioo B.shape.oldRight B.shape.keptLeft ∧ |z.im| < ε}

variable {B}

/-- **Window data of a slide.**  They read every function that is constant off the curves and a
set missing their compact set by one potential and its change across the middle of the arc. -/
theorem exists_slideFarData {a : Fin d → Circle → S} (ha : IsCurveFamily a)
    (hb : IsCurveFamily B.coreCurve) (hab : Crosses a B.coreCurve) {U₀ : Set ℂ} (hU₀ : IsOpen U₀)
    (hseg : segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft ⊆ U₀)
    (haU : Disjoint (B.chart '' U₀) (circleSet a)) {E : Set S} (hE : E.Finite)
    (hEoff : E ⊆ (univ \ (circleSet a ∪ circleSet B.coreCurve)) \
      (B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft))
    (hmeet : ∀ x ∈ univ \ (circleSet a ∪ circleSet B.coreCurve),
      (connectedComponentIn (univ \ (circleSet a ∪ circleSet B.coreCurve)) x ∩ E).Nonempty) :
    ∃ (Q Kw : Set S) (circ : S → Fin d) (lo hi : S → ℝ)
      (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ)
      (q : S → ZMod 4 → S) (U : Set ℂ) (τ : ℝ) (σ : S → ℤ),
      E ⊆ Q ∧ IsWindowData a B.coreCurve Q Kw circ lo hi ch q ∧ IsOpen U ∧
      segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft ⊆ U ∧
      Disjoint (B.chart '' U) (circleSet a) ∧ Disjoint (B.chart '' U) Kw ∧ 0 < τ ∧ τ ≤ B.δ ∧
      (∀ t : ℝ, |t| ≤ τ → B.chart (bandMid B + t * Complex.I) ∉ circleSet a) ∧
      ∀ C, Disjoint C Kw → ∀ f : S → ℤ,
        (∀ u ∈ (univ \ (circleSet a ∪ circleSet B.coreCurve)) \ C,
          ∀ v ∈ connectedComponentIn ((univ \ (circleSet a ∪ circleSet B.coreCurve)) \ C) u,
            f v = f u) →
        ∀ u ∈ Q, ∀ v ∈ Q,
          v ∈ connectedComponentIn (univ \ (circleSet a ∪ circleSet B.coreCurve)) u →
          f v - f u = (σ v - σ u) * (f (B.chart (bandMid B + τ * Complex.I)) -
            f (B.chart (bandMid B + (-τ : ℝ) * Complex.I))) := by
  have : Nonempty (Fin d) := ⟨B.slid⟩
  set R := segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft with hR
  set T := univ \ (circleSet a ∪ circleSet B.coreCurve) with hT
  set U₁ := U₀ ∩ B.window
  have hU₁ : IsOpen U₁ := hU₀.inter B.isOpen_window
  have hRU : R ⊆ U₁ := subset_inter hseg (segment_subset_window B)
  obtain ⟨ε₁, hε₁, hbox₁⟩ := exists_box_subset hU₁ B.shape.oldRight_lt.le hRU
  set ε := min ε₁ B.δ
  have hε : 0 < ε := lt_min hε₁ B.δ_pos
  have hε' : ε ≤ ε₁ := min_le_left _ _
  have hεδ : ε ≤ B.δ := min_le_right _ _
  have hbox : ∀ z : ℂ, z.re ∈ Icc (B.shape.oldRight - ε) (B.shape.keptLeft + ε) →
      |z.im| ≤ ε → z ∈ U₁ := fun z hz hy =>
    hbox₁ z ⟨by linarith [hz.1], by linarith [hz.2]⟩ (by linarith)
  have hbox' : arcBox B ε ⊆ U₁ := fun z hz =>
    hbox z ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩ hz.2.le
  have hdom : U₁ ⊆ B.domain := inter_subset_right.trans B.window_subset
  have hcont : ContinuousOn B.chart U₁ := B.isDisc.contMDiffOn.continuousOn.mono hdom
  set A := B.chart '' R
  have hRc : IsCompact R := by
    rw [hR, segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  have hA : IsClosed A := (hRc.image_of_continuousOn (hcont.mono hRU)).isClosed
  have hAa : Disjoint A (circleSet a) := haU.mono_left (image_mono hseg)
  -- the two sides of the arc
  set O := B.chart '' arcBox B ε
  set Op := B.chart '' (arcBox B ε ∩ {z | 0 < z.im})
  set Om := B.chart '' (arcBox B ε ∩ {z | z.im < 0})
  have hOo : IsOpen O := B.isDisc.isOpen_image
    ((isOpen_Ioo.preimage Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_im.abs continuous_const)) (hbox'.trans hdom)
  have hsplit : O \ A ⊆ Op ∪ Om := by
    rintro _ ⟨⟨z, hz, rfl⟩, hzA⟩
    rcases lt_trichotomy z.im 0 with h | h | h
    · exact Or.inr ⟨z, ⟨hz, h⟩, rfl⟩
    · exact absurd ⟨z, (mem_segment_iff B).2 ⟨Ioo_subset_Icc_self hz.1, h⟩, rfl⟩ hzA
    · exact Or.inl ⟨z, ⟨hz, h⟩, rfl⟩
  have hconv : Convex ℝ (arcBox B ε) := by
    have e : arcBox B ε = Complex.reLm ⁻¹' Ioo B.shape.oldRight B.shape.keptLeft ∩
        Complex.imLm ⁻¹' Ioo (-ε) ε := by
      ext z
      simp [arcBox, abs_lt]
    rw [e]
    exact ((convex_Ioo _ _).linear_preimage _).inter ((convex_Ioo _ _).linear_preimage _)
  have hpre : ∀ {s : Set ℂ}, Convex ℝ s → IsPreconnected (B.chart '' (arcBox B ε ∩ s)) :=
    fun hs => (hconv.inter hs).isPreconnected.image _
      (hcont.mono (inter_subset_left.trans hbox'))
  have hoff : ∀ z ∈ arcBox B ε, z.im ≠ 0 → B.chart z ∈ T \ A := fun z hz him => by
    refine ⟨⟨trivial, fun h => h.elim (fun h => ?_) fun h => ?_⟩, ?_⟩
    · exact disjoint_left.1 haU ⟨z, (hbox' hz).1, rfl⟩ h
    · exact notMem_core_of_between B (hbox' hz).2 hz.1 h
    · rintro ⟨z', hz', he⟩
      obtain rfl := B.isDisc.injOn (hdom (hRU hz')) (hdom (hbox' hz)) he
      exact him ((mem_segment_iff B).1 hz').2
  have hpA : Op ⊆ T \ A := by rintro _ ⟨z, hz, rfl⟩; exact hoff z hz.1 (ne_of_gt hz.2)
  have hmA : Om ⊆ T \ A := by rintro _ ⟨z, hz, rfl⟩; exact hoff z hz.1 (ne_of_lt hz.2)
  have hAO : A ∩ T ⊆ O := by
    rintro _ ⟨⟨z, hz, rfl⟩, hzT⟩
    obtain ⟨hre, him⟩ := (mem_segment_iff B).1 hz
    have hcirc : ∀ {p q : ℝ}, (z.re - p) * (z.re - q) = 0 → z ∈ roundCircle p q := fun h => by
      show roundForm _ _ z = 0
      rw [roundForm_eq, him]
      linarith
    refine ⟨z, ⟨⟨lt_of_le_of_ne hre.1 fun e => ?_, lt_of_le_of_ne hre.2 fun e => ?_⟩,
      by simpa [him] using hε⟩, rfl⟩
    · refine hzT.2 (Or.inr (mem_iUnion.2 ⟨B.slid, ?_⟩))
      rw [B.range_coreCurve, B.shell_slid, range_roundBand_core _ B.shape.old_lt B.δ_pos]
      exact ⟨z, hcirc (by rw [← e]; ring), rfl⟩
    · refine hzT.2 (Or.inr (mem_iUnion.2 ⟨B.kept, ?_⟩))
      rw [B.range_coreCurve, B.shell_kept, range_roundBand_core _ B.shape.kept_lt B.δ_pos]
      exact ⟨z, hcirc (by rw [e]; ring), rfl⟩
  set τ := ε / 2 with hτ
  have hmid : bandMid B ∈ Ioo B.shape.oldRight B.shape.keptLeft := by
    unfold bandMid
    constructor <;> linarith [B.shape.oldRight_lt]
  have hpt : ∀ t : ℝ, |t| < ε → (bandMid B : ℂ) + t * Complex.I ∈ arcBox B ε := fun t ht =>
    ⟨by simpa using hmid, by simpa using ht⟩
  have hp : B.chart (bandMid B + τ * Complex.I) ∈ Op := ⟨_,
    ⟨hpt τ (by rw [abs_of_pos] <;> linarith),
    by simp [hτ, hε]⟩, rfl⟩
  have hm : B.chart (bandMid B + (-τ : ℝ) * Complex.I) ∈ Om := ⟨_,
    ⟨hpt (-τ) (by rw [abs_neg, abs_of_pos] <;> linarith),
    by simp [hτ, hε]⟩, rfl⟩
  obtain ⟨Q, Kw, circ, lo, hi, ch, q, hEQ, -, hKA, hfar, hjoin⟩ :=
    exists_windowData_cut ha hb hab hA hAa
      (E := E ∪ {B.chart (bandMid B + τ * Complex.I), B.chart (bandMid B + (-τ : ℝ) * Complex.I)})
      (hE.union (Set.toFinite _))
      (union_subset hEoff (insert_subset (hpA hp) (singleton_subset_iff.2 (hmA hm))))
      fun x hx => (hmeet x hx).mono (inter_subset_inter_right _ subset_union_left)
  have hclosed : ∀ {c : Fin d → Circle → S}, IsCurveFamily c → IsClosed (circleSet c) :=
    fun hc => isClosed_iUnion_of_finite fun k => (isCompact_range (hc.continuous k)).isClosed
  obtain ⟨σ, hσ⟩ := exists_bandPotential ⟨hclosed ha, hclosed hb⟩ hA hOo hAO hsplit
    (hpre (convex_halfSpace_gt Complex.imLm.isLinear 0))
    (hpre (convex_halfSpace_lt Complex.imLm.isLinear 0)) hpA hmA hp hm
    (fun v hv => ⟨hfar.off hv, fun h => disjoint_left.1 hKA (hfar.subset hv) h⟩)
    (hEQ (Or.inr (Or.inl rfl))) (hEQ (Or.inr (Or.inr rfl))) hjoin
  refine ⟨Q, Kw, circ, lo, hi, ch, q, U₁ ∩ B.chart ⁻¹' Kwᶜ, τ, σ,
    subset_union_left.trans hEQ, hfar,
    hcont.isOpen_inter_preimage hU₁ hfar.isCompact.isClosed.isOpen_compl,
    fun z hz => ⟨hRU hz, fun h => disjoint_left.1 hKA h ⟨z, hz, rfl⟩⟩,
    haU.mono_left (image_mono fun z hz => hz.1.1), disjoint_left.2 ?_, by linarith,
    by linarith, fun t ht => ?_, hσ⟩
  · rintro _ ⟨z, hz, rfl⟩ hK
    exact hz.2 hK
  · exact fun h => disjoint_left.1 haU
      ⟨_, (hbox' (hpt t (ht.trans_lt (by linarith)))).1, rfl⟩ h

end FarFloer.Signs
