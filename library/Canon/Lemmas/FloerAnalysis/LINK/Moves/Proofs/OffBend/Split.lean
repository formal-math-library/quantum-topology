/-
Splitting drawn axes at windows of the crossings with two families of circles.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.OffBend.Arcs
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Windows

/-!
# Splitting axes at windows

Two sides of disjoint axes with common ends are cut at windows of their crossings with a closed
set `C`, the cut out arcs being axes of the other side.  An upper crossing off the lower set `GA`
becomes a short lower axis; one in `GA` is flanked by two short lower axes, so that the middle is
an upper axis of its own.  Afterwards every axis that meets the forbidden set of its side is the
axis of a window.  The insertions enter as a hypothesis, so that one step serves both sides.

This is bookkeeping of the proof that axes are moved off a bend.

## Main definitions

* `FloerAnalysis.Link.Drawing`: two sides of axes and their ends.
* `FloerAnalysis.Link.CanInsert`: arcs of upper axes may be made lower axes.
* `FloerAnalysis.Link.IsPartlySplit`: the state between two steps.

## Main results

* `FloerAnalysis.Link.exists_isPartlySplit_empty`: all crossings can be split.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

/-- Two sides of axes and the set of their ends. -/
structure Drawing (S : Type) where
  /-- The number of axes of each side. -/
  k : ℕ
  /-- The lower axes. -/
  lo : Fin k → ℂ → S
  /-- The upper axes. -/
  up : Fin k → ℂ → S
  /-- The ends. -/
  marks : Set S

/-- The two sides exchanged. -/
def Drawing.swap {S : Type} (d : Drawing S) : Drawing S := ⟨d.k, d.up, d.lo, d.marks⟩

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℝ, ℂ) ∞ S] {R : Drawing S → Prop}

/-- The axes are disjoint discs' axes with exactly the given ends. -/
def IsAxesWith {k : ℕ} (marks : Set S) (ξ : Fin k → ℂ → S) : Prop :=
  ∃ x y : Fin k → S, IsAxes x y ∅ ξ ∧ range x ∪ range y = marks

/-- An arc of the upper axes off the lower ones may be made a lower axis. -/
def CanInsert (R : Drawing S → Prop) : Prop :=
  ∀ d, R d → ∀ (ψ : ℂ → S) (O : Set ℂ), BP.IsDisc ψ O → axisSeg ⊆ O →
    ψ '' axisSeg ⊆ axisSet d.up → Disjoint (ψ '' axisSeg) (axisSet d.lo) →
    ∃ d', R d' ∧ d'.marks = d.marks ∪ {ψ (-1), ψ 1} ∧
      axisSet d'.lo = axisSet d.lo ∪ ψ '' axisSeg ∧
      axisSet d'.up = axisSet d.up \ ψ '' axisSeg ∪ {ψ (-1), ψ 1} ∧
      (∀ i, ∃ i', d'.lo i' '' axisSeg = d.lo i '' axisSeg) ∧
      (∃ i', d'.lo i' '' axisSeg = ψ '' axisSeg) ∧
      ∀ i, Disjoint (d.up i '' axisSeg) (ψ '' axisSeg) →
        ∃ i', d'.up i' '' axisSeg = d.up i '' axisSeg

/-- Windows `Ψ p` of `C` at the points of `T`, with boxes in the disjoint sets `W p`, each of which
meets the sets `GA ⊆ ZA` and `GB ⊆ ZB` in all of `C` or not at all. -/
structure IsWindowSystem (T : Finset S) (Ψ : S → ℂ → S) (W : S → Set S)
    (C GA GB ZA ZB : Set S) : Prop where
  window : ∀ p ∈ T, ∃ O, BP.IsDisc (Ψ p) O ∧ windowBox ⊆ O ∧
    ∀ z ∈ windowBox, Ψ p z ∈ C ↔ z.re = 0
  centre : ∀ p ∈ T, Ψ p 0 = p
  box : ∀ p ∈ T, Ψ p '' windowBox ⊆ W p
  disjoint : (T : Set S).Pairwise fun p q => Disjoint (W p) (W q)
  subsetA : GA ⊆ ZA ∧ ZA ⊆ C
  subsetB : GB ⊆ ZB ∧ ZB ⊆ C
  notBoth : ∀ p ∈ T, p ∈ GA → p ∉ GB
  uniformA : ∀ p ∈ T, (p ∈ ZA → W p ∩ C ⊆ ZA) ∧ (p ∉ ZA → Disjoint (W p) ZA)
  uniformB : ∀ p ∈ T, (p ∈ ZB → W p ∩ C ⊆ ZB) ∧ (p ∉ ZB → Disjoint (W p) ZB)

/-- The crossing `q` of the axes `ξ` with `Z` is, off `G`, the middle of an axis of a window. -/
def IsDone {k : ℕ} (T : Finset S) (W : S → Set S) (ξ : Fin k → ℂ → S) (Z G : Set S) (q : S) :
    Prop :=
  q ∈ T ∧ q ∉ G ∧ ∃ (i : Fin k) (ψ : ℂ → S) (O : Set ℂ), BP.IsDisc ψ O ∧ windowBox ⊆ O ∧
    (∀ z ∈ windowBox, ψ z ∈ Z ↔ z.re = 0) ∧ ψ '' windowBox ⊆ W q ∧ ψ 0 = q ∧
      ψ '' axisSeg = ξ i '' axisSeg

/-- The drawing is split except at the crossings `rem`. -/
structure IsPartlySplit (R : Drawing S → Prop) (T : Finset S) (Ψ : S → ℂ → S) (W : S → Set S)
    (C GA GB ZA ZB : Set S) (rem : Finset S) (d : Drawing S) : Prop where
  reached : R d
  subset : rem ⊆ T
  marks : Disjoint d.marks C
  pending : ∀ p ∈ rem,
    (Ψ p '' axisSeg ⊆ axisSet d.lo ∧ Disjoint (Ψ p '' axisSeg) (axisSet d.up)) ∨
      (Ψ p '' axisSeg ⊆ axisSet d.up ∧ Disjoint (Ψ p '' axisSeg) (axisSet d.lo))
  lower : ∀ q ∈ axisSet d.lo, q ∈ ZA → q ∈ rem ∨ IsDone T W d.lo ZA GA q
  upper : ∀ q ∈ axisSet d.up, q ∈ ZB → q ∈ rem ∨ IsDone T W d.up ZB GB q

variable {T : Finset S} {Ψ : S → ℂ → S} {W : S → Set S} {C GA GB ZA ZB : Set S} {rem : Finset S}
  {d : Drawing S}

omit [T2Space S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- The conditions on windows do not tell the sides apart. -/
theorem IsWindowSystem.swap (h : IsWindowSystem T Ψ W C GA GB ZA ZB) :
    IsWindowSystem T Ψ W C GB GA ZB ZA :=
  ⟨h.window, h.centre, h.box, h.disjoint, h.subsetB, h.subsetA, fun p hp h1 h2 =>
    h.notBoth p hp h2 h1, h.uniformB, h.uniformA⟩

omit [T2Space S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- The state does not tell the sides apart. -/
theorem IsPartlySplit.swap (h : IsPartlySplit R T Ψ W C GA GB ZA ZB rem d) :
    IsPartlySplit (fun c => R c.swap) T Ψ W C GB GA ZB ZA rem d.swap :=
  ⟨h.reached, h.subset, h.marks, fun p hp => (h.pending p hp).symm, h.upper, h.lower⟩

/-- The disc of a third of the axis of a disc about `c`. -/
private def third (ψ : ℂ → S) (c : ℝ) (z : ℂ) : S := ψ ((c : ℂ) + z * ((1 / 3 : ℝ) : ℂ))

omit [T2Space S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- A third of the axis of a window is again the axis of a disc in the window. -/
private theorem third_spec {ψ : ℂ → S} {O : Set ℂ} (h : BP.IsDisc ψ O) (hO : windowBox ⊆ O)
    {c : ℝ} (hc : |c| ≤ 2 / 3) :
    ∃ O', BP.IsDisc (third ψ c) O' ∧ windowBox ⊆ O' ∧
      third ψ c '' windowBox ⊆ ψ '' windowBox ∧ third ψ c '' axisSeg ⊆ ψ '' axisSeg ∧
      (∀ z ∈ windowBox, (c : ℂ) + z * ((1 / 3 : ℝ) : ℂ) ∈ windowBox) := by
  set m : ℂ → ℂ := fun z => (c : ℂ) + z * ((1 / 3 : ℝ) : ℂ) with hm
  have hmd : BP.IsDisc m univ := isDisc_affine (by norm_num)
  have hmc : Continuous m := by fun_prop
  rw [abs_le] at hc
  have hbox : ∀ z ∈ windowBox, m z ∈ windowBox := fun z hz => by
    obtain ⟨h1, h2⟩ := Complex.mem_reProdIm.1 hz
    refine Complex.mem_reProdIm.2 ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [hm] <;>
      linarith [h1.1, h1.2, h2.1, h2.2]
  refine ⟨m ⁻¹' O, ⟨h.isOpen.preimage hmc, h.contMDiffOn.comp
      (hmd.contMDiffOn.mono (subset_univ _)) fun _ hz => hz,
      fun a ha b hb e => hmd.injOn (mem_univ a) (mem_univ b) (h.injOn ha hb e), fun z hz =>
        BP.det_mfderiv_comp_pos (hmd.mdifferentiableAt (mem_univ z)) (h.mdifferentiableAt hz)
          (hmd.det_pos z (mem_univ z)) (h.det_pos _ hz)⟩,
    fun z hz => hO (hbox z hz), fun _ ⟨z, hz, hzp⟩ => ⟨m z, hbox z hz, hzp⟩, ?_, hbox⟩
  rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  exact ⟨((c + u * (1 / 3) : ℝ) : ℂ), ⟨_, ⟨by linarith [hu.1], by linarith [hu.2]⟩, rfl⟩,
    congrArg ψ (by simp)⟩

omit [T2Space S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- The axis of a window meets `C` only at the centre. -/
private theorem eq_centre (hw : IsWindowSystem T Ψ W C GA GB ZA ZB) {p q : S} (hp : p ∈ T)
    (hq : q ∈ Ψ p '' axisSeg) (hqC : q ∈ C) : q = p := by
  obtain ⟨O, -, -, hiff⟩ := hw.window p hp
  obtain ⟨z, hz, rfl⟩ := hq
  obtain ⟨u, hu, rfl⟩ := hz
  have h0 : u = 0 := by simpa using (hiff u (axisSeg_subset_windowBox ⟨u, hu, rfl⟩)).1 hqC
  subst h0
  simpa using hw.centre p hp

omit [T2Space S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- An end of an axis of a window is off `C`. -/
private theorem end_notMem (hw : IsWindowSystem T Ψ W C GA GB ZA ZB) {p : S} (hp : p ∈ T)
    {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) (hu0 : u ≠ 0) : Ψ p u ∉ C := by
  obtain ⟨O, -, -, hiff⟩ := hw.window p hp
  exact fun h => hu0 (by simpa using (hiff u (axisSeg_subset_windowBox ⟨u, hu, rfl⟩)).1 h)

omit [T2Space S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- One insertion of an arc inside a window keeps what is known away from its centre. -/
private theorem step (hins : CanInsert R) (hw : IsWindowSystem T Ψ W C GA GB ZA ZB)
    (h : IsPartlySplit R T Ψ W C GA GB ZA ZB rem d) {p : S} (hp : p ∈ T) {ψ : ℂ → S} {O : Set ℂ}
    (hψ : BP.IsDisc ψ O) (hO : axisSeg ⊆ O) (hψW : ψ '' axisSeg ⊆ Ψ p '' axisSeg)
    (hsub : ψ '' axisSeg ⊆ axisSet d.up) (hoff : Disjoint (ψ '' axisSeg) (axisSet d.lo))
    (hends : ψ (-1) ∉ C ∧ ψ 1 ∉ C) :
    ∃ d', R d' ∧ Disjoint d'.marks C ∧ d'.marks = d.marks ∪ {ψ (-1), ψ 1} ∧
      axisSet d'.lo = axisSet d.lo ∪ ψ '' axisSeg ∧
      axisSet d'.up = axisSet d.up \ ψ '' axisSeg ∪ {ψ (-1), ψ 1} ∧
      (∃ i', d'.lo i' '' axisSeg = ψ '' axisSeg) ∧
      (∀ q ∈ rem, q ≠ p →
        (Ψ q '' axisSeg ⊆ axisSet d'.lo ∧ Disjoint (Ψ q '' axisSeg) (axisSet d'.up)) ∨
          (Ψ q '' axisSeg ⊆ axisSet d'.up ∧ Disjoint (Ψ q '' axisSeg) (axisSet d'.lo))) ∧
      (∀ q, IsDone T W d.lo ZA GA q → IsDone T W d'.lo ZA GA q) ∧
      ∀ q, q ≠ p → IsDone T W d.up ZB GB q → IsDone T W d'.up ZB GB q := by
  obtain ⟨d', hd', hm, hlo, hup, hklo, hnew, hkup⟩ := hins d h.reached ψ O hψ hO hsub hoff
  have hWp : ψ '' axisSeg ⊆ W p :=
    hψW.trans ((image_mono axisSeg_subset_windowBox).trans (hw.box p hp))
  have hJ : ({ψ (-1), ψ 1} : Set S) ⊆ ψ '' axisSeg := by
    rintro _ (rfl | rfl)
    · exact mem_image_of_mem ψ ⟨-1, by norm_num, by simp⟩
    · exact mem_image_of_mem ψ ⟨1, by norm_num, by simp⟩
  refine ⟨d', hd', hm ▸ disjoint_union_left.2 ⟨h.marks, disjoint_left.2 ?_⟩, hm, hlo, hup, hnew,
    fun q hq hqp => ?_, fun q ⟨hq, hqG, i, ψ', O', h1, h2, h3, h4, h5, h6⟩ => ?_,
    fun q hqp ⟨hq, hqG, i, ψ', O', h1, h2, h3, h4, h5, h6⟩ => ?_⟩
  · rintro _ (rfl | rfl)
    exacts [hends.1, hends.2]
  · have hqW : Disjoint (Ψ q '' axisSeg) (ψ '' axisSeg) :=
      ((hw.disjoint (h.subset hq) hp hqp).mono_left
        ((image_mono axisSeg_subset_windowBox).trans (hw.box q (h.subset hq)))).mono_right hWp
    rcases h.pending q hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine .inl ⟨hlo ▸ h1.trans subset_union_left, hup ▸ disjoint_union_right.2
        ⟨h2.mono_right sdiff_subset, hqW.mono_right hJ⟩⟩
    · refine .inr ⟨hup ▸ fun z hz => .inl ⟨h1 hz, disjoint_left.1 hqW hz⟩,
        hlo ▸ disjoint_union_right.2 ⟨h2, hqW⟩⟩
  · obtain ⟨i', hi'⟩ := hklo i
    exact ⟨hq, hqG, i', ψ', O', h1, h2, h3, h4, h5, h6.trans hi'.symm⟩
  · obtain ⟨i', hi'⟩ := hkup i (h6 ▸ ((hw.disjoint hq hp hqp).mono_left
      ((image_mono axisSeg_subset_windowBox).trans h4)).mono_right hWp)
    exact ⟨hq, hqG, i', ψ', O', h1, h2, h3, h4, h5, h6.trans hi'.symm⟩

/-- **A crossing of the upper axes is split.** -/
private theorem exists_step_upper (hins : CanInsert R)
    (haxes : ∀ c, R c → IsAxesWith c.marks c.up) (hw : IsWindowSystem T Ψ W C GA GB ZA ZB)
    (h : IsPartlySplit R T Ψ W C GA GB ZA ZB rem d) [DecidableEq S] {p : S} (hp : p ∈ rem)
    (hsub : Ψ p '' axisSeg ⊆ axisSet d.up) (hoff : Disjoint (Ψ p '' axisSeg) (axisSet d.lo)) :
    ∃ d', IsPartlySplit R T Ψ W C GA GB ZA ZB (rem.erase p) d' := by
  have hpT := h.subset hp
  obtain ⟨O, hΨ, hO, hiff⟩ := hw.window p hpT
  have hpJ : p ∈ Ψ p '' axisSeg := ⟨0, ⟨0, by norm_num, by simp⟩, hw.centre p hpT⟩
  have hplo : p ∉ axisSet d.lo := disjoint_left.1 hoff hpJ
  by_cases hpZ : p ∈ ZB
  swap
  · refine ⟨d, h.reached, (Finset.erase_subset _ _).trans h.subset, h.marks,
      fun q hq => h.pending q (Finset.mem_of_mem_erase hq), fun q hq hqZ => ?_, fun q hq hqZ => ?_⟩
    · exact (h.lower q hq hqZ).imp_left fun hqr => Finset.mem_erase.2 ⟨fun e => hplo (e ▸ hq), hqr⟩
    · exact (h.upper q hq hqZ).imp_left fun hqr => Finset.mem_erase.2 ⟨fun e => hpZ (e ▸ hqZ), hqr⟩
  have hkeep : ∀ {q}, q ≠ p → q ∈ rem → q ∈ rem.erase p := fun hqp hq =>
    Finset.mem_erase.2 ⟨hqp, hq⟩
  by_cases hpG : p ∈ GA
  · -- two lower axes flank the crossing, whose middle is an upper axis
    obtain ⟨O₁, hd₁, hb₁, hB₁, hs₁, -⟩ := third_spec hΨ hO (c := 2 / 3) (by norm_num [abs_le])
    obtain ⟨O₂, hd₂, hb₂, hB₂, hs₂, -⟩ := third_spec hΨ hO (c := -(2 / 3)) (by norm_num [abs_le])
    obtain ⟨O₀, hd₀, hb₀, hB₀, hs₀, hm₀⟩ := third_spec hΨ hO (c := 0) (by norm_num)
    have hout : ∀ c, (c = 2 / 3 ∨ c = -(2 / 3)) →
        third (Ψ p) c (-1) ∉ C ∧ third (Ψ p) c 1 ∉ C := by
      intro c hc
      constructor
      · rw [third, show (c : ℂ) + -1 * ((1 / 3 : ℝ) : ℂ) = ((c - 1 / 3 : ℝ) : ℂ) by simp; ring]
        refine end_notMem hw hpT ?_ ?_ <;> rcases hc with rfl | rfl <;> norm_num
      · rw [third, show (c : ℂ) + 1 * ((1 / 3 : ℝ) : ℂ) = ((c + 1 / 3 : ℝ) : ℂ) by simp]
        refine end_notMem hw hpT ?_ ?_ <;> rcases hc with rfl | rfl <;> norm_num
    have hpos : ∀ (c : ℝ) {q : S}, q ∈ third (Ψ p) c '' axisSeg → ∃ u ∈ Icc (-1 : ℝ) 1,
        q = Ψ p ((c + u * (1 / 3) : ℝ) : ℂ) := by
      rintro c _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨u, hu, by simp [third]⟩
    have hreal : ∀ {u v : ℝ}, |u| ≤ 1 → |v| ≤ 1 → Ψ p u = Ψ p v → u = v := fun hu hv e =>
      Complex.ofReal_injective (hΨ.injOn
        (hO (axisSeg_subset_windowBox ⟨_, abs_le.1 hu, rfl⟩))
        (hO (axisSeg_subset_windowBox ⟨_, abs_le.1 hv, rfl⟩)) e)
    obtain ⟨d₁, hR₁, hm₁, hM₁, hlo₁, hup₁, -, hpend₁, hdl₁, hdu₁⟩ :=
      step hins hw h hpT hd₁ (axisSeg_subset_windowBox.trans hb₁) hs₁ (hs₁.trans hsub)
        (hoff.mono_left hs₁) (hout _ (.inl rfl))
    have h12 : Disjoint (third (Ψ p) (-(2 / 3)) '' axisSeg) (third (Ψ p) (2 / 3) '' axisSeg) := by
      refine disjoint_left.2 fun q hq hq' => ?_
      obtain ⟨u, hu, rfl⟩ := hpos _ hq
      obtain ⟨v, hv, he⟩ := hpos _ hq'
      have := hreal (abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)
        (abs_le.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩) he
      linarith [hu.2, hv.1]
    obtain ⟨d', hR', hM', hlo', hup', hklo', hnew', hkup'⟩ := hins d₁ hR₁ _ O₂ hd₂
      (axisSeg_subset_windowBox.trans hb₂)
      (fun z hz => hup₁ ▸ .inl ⟨hsub (hs₂ hz), disjoint_left.1 h12 hz⟩)
      (hlo₁ ▸ disjoint_union_right.2 ⟨hoff.mono_left hs₂, h12⟩)
    have hWp : third (Ψ p) (-(2 / 3)) '' axisSeg ⊆ W p :=
      hs₂.trans ((image_mono axisSeg_subset_windowBox).trans (hw.box p hpT))
    have hJ : ∀ c : ℝ, ({third (Ψ p) c (-1), third (Ψ p) c 1} : Set S) ⊆
        third (Ψ p) c '' axisSeg := fun c => by
      rintro _ (rfl | rfl)
      · exact mem_image_of_mem _ ⟨-1, by norm_num, by simp⟩
      · exact mem_image_of_mem _ ⟨1, by norm_num, by simp⟩
    have hends : third (Ψ p) 0 (-1) = third (Ψ p) (-(2 / 3)) 1 ∧
        third (Ψ p) 0 1 = third (Ψ p) (2 / 3) (-1) :=
      ⟨congrArg (Ψ p) (by push_cast; ring), congrArg (Ψ p) (by push_cast; ring)⟩
    -- the middle is exactly one upper axis
    obtain ⟨i, hi⟩ : ∃ i, d'.up i '' axisSeg = third (Ψ p) 0 '' axisSeg := by
      obtain ⟨x, y, hax, hxy⟩ := haxes d' hR'
      have hmem : ∀ q ∈ third (Ψ p) 0 '' axisSeg, q ∈ axisSet d'.up := by
        intro q hq
        obtain ⟨u, hu, rfl⟩ := hpos _ hq
        rw [hup', hup₁]
        by_cases hu1 : u = 1
        · exact .inl ⟨.inr (.inl (by subst hu1; simp [third]; norm_num)), fun hm => by
            obtain ⟨v, hv, he⟩ := hpos _ hm
            have := hreal (abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)
              (abs_le.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩) he
            linarith [hv.2]⟩
        by_cases hu0 : u = -1
        · exact .inr (.inr (by subst hu0; simp [third]; norm_num))
        refine .inl ⟨.inl ⟨hsub ⟨_, ⟨_, ⟨by linarith [hu.1], by linarith [hu.2]⟩, rfl⟩, rfl⟩,
          fun hm => ?_⟩, fun hm => ?_⟩ <;>
        · obtain ⟨v, hv, he⟩ := hpos _ hm
          have := hreal (abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)
            (abs_le.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩) he
          have := lt_of_le_of_ne hu.2 hu1
          have := lt_of_le_of_ne hu.1 (Ne.symm hu0)
          linarith [hv.1, hv.2]
      obtain ⟨i, hi⟩ := exists_subset_axis_of_isPreconnected hax
        ((isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn).image (third (Ψ p) 0)
          (hd₀.contMDiffOn.continuousOn.mono (axisSeg_subset_windowBox.trans hb₀)))
        ⟨_, mem_image_of_mem _ (show (0 : ℂ) ∈ axisSeg from ⟨0, by norm_num, by simp⟩)⟩ hmem
      refine ⟨i, (hax.eq_of_ends_mem ((isPreconnected_Icc.image _
        Complex.continuous_ofReal.continuousOn).image (third (Ψ p) 0)
          (hd₀.contMDiffOn.continuousOn.mono (axisSeg_subset_windowBox.trans hb₀))) hi
        (a := third (Ψ p) 0 (-1)) (b := third (Ψ p) 0 1)
        (mem_image_of_mem _ ⟨-1, by norm_num, by simp⟩)
        (mem_image_of_mem _ ⟨1, by norm_num, by simp⟩) (fun e => ?_) ?_ ?_).symm⟩
      · have he : Ψ p ((-1 / 3 : ℝ) : ℂ) = Ψ p ((1 / 3 : ℝ) : ℂ) := by
          simpa [third, neg_div] using e
        have := hreal (by norm_num) (by norm_num) he
        norm_num at this
      · rw [hxy, hM']
        exact .inr (.inr hends.1)
      · rw [hxy, hM', hM₁]
        exact .inl (.inr (.inl hends.2))
    refine ⟨d', hR', (Finset.erase_subset _ _).trans h.subset, ?_, fun q hq => ?_,
      fun q hq hqZ => ?_, fun q hq hqZ => ?_⟩
    · rw [hM']
      exact disjoint_union_left.2 ⟨hm₁, disjoint_left.2 fun z hz => by
        rcases hz with rfl | rfl
        exacts [(hout _ (.inr rfl)).1, (hout _ (.inr rfl)).2]⟩
    · obtain ⟨hqp, hqr⟩ := Finset.mem_erase.1 hq
      have hqW : Disjoint (Ψ q '' axisSeg) (third (Ψ p) (-(2 / 3)) '' axisSeg) :=
        ((hw.disjoint (h.subset hqr) hpT hqp).mono_left
          ((image_mono axisSeg_subset_windowBox).trans (hw.box q (h.subset hqr)))).mono_right hWp
      rcases hpend₁ q hqr hqp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl ⟨hlo' ▸ h1.trans subset_union_left, hup' ▸ disjoint_union_right.2
          ⟨h2.mono_right sdiff_subset, hqW.mono_right (hJ _)⟩⟩
      · exact .inr ⟨hup' ▸ fun z hz => .inl ⟨h1 hz, disjoint_left.1 hqW hz⟩,
          hlo' ▸ disjoint_union_right.2 ⟨h2, hqW⟩⟩
    · rw [hlo', hlo₁] at hq
      have hqC := hw.subsetA.2 hqZ
      rcases hq with (hq | hq) | hq
      · refine (h.lower q hq hqZ).imp (hkeep fun e => hplo (e ▸ hq)) fun hd => ?_
        obtain ⟨h1, h2, j, ψ', O', h3, h4, h5, h6, h7, h8⟩ := hdl₁ q hd
        obtain ⟨j', hj'⟩ := hklo' j
        exact ⟨h1, h2, j', ψ', O', h3, h4, h5, h6, h7, h8.trans hj'.symm⟩
      all_goals
        obtain rfl := eq_centre hw hpT (by first | exact hs₁ hq | exact hs₂ hq) hqC
        obtain ⟨u, hu, he⟩ := hpos _ hq
        have := hreal (show |(0 : ℝ)| ≤ 1 by norm_num)
          (abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)
          ((show Ψ q ((0 : ℝ) : ℂ) = q by simpa using hw.centre q hpT).trans he)
        linarith [hu.1, hu.2]
    · by_cases hqp : q = p
      · subst hqp
        refine .inr ⟨hpT, hw.notBoth q hpT hpG, i, third (Ψ q) 0, O₀, hd₀, hb₀, fun z hz => ?_,
          hB₀.trans (hw.box q hpT), by simp [third, hw.centre q hpT], hi.symm⟩
        have hzC := hiff _ (hm₀ z hz)
        simp only [third]
        constructor
        · intro hz'
          simpa using hzC.1 (hw.subsetB.2 hz')
        · intro hz'
          refine (hw.uniformB q hpT).1 hpZ ⟨hw.box q hpT (mem_image_of_mem _ (hm₀ z hz)),
            hzC.2 (by simp [hz'])⟩
      rw [hup', hup₁] at hq
      have hq' : q ∈ axisSet d.up := by
        rcases hq with ⟨⟨hq, -⟩ | hq, -⟩ | hq
        · exact hq
        · exact hsub (hs₁ (hJ _ hq))
        · exact hsub (hs₂ (hJ _ hq))
      refine (h.upper q hq' hqZ).imp (hkeep hqp) fun hd => ?_
      obtain ⟨h1, h2, j, ψ', O', h3, h4, h5, h6, h7, h8⟩ := hdu₁ q hqp hd
      obtain ⟨j', hj'⟩ := hkup' j (h8 ▸ ((hw.disjoint h1 hpT hqp).mono_left
        ((image_mono axisSeg_subset_windowBox).trans h6)).mono_right hWp)
      exact ⟨h1, h2, j', ψ', O', h3, h4, h5, h6, h7, h8.trans hj'.symm⟩
  · -- a short lower axis at the crossing
    have h1 : Ψ p ((-1 : ℝ) : ℂ) ∉ C := end_notMem hw hpT (by norm_num) (by norm_num)
    have h2 : Ψ p ((1 : ℝ) : ℂ) ∉ C := end_notMem hw hpT (by norm_num) (by norm_num)
    push_cast at h1 h2
    obtain ⟨d', hR', hm', hM', hlo', hup', ⟨i, hi⟩, hpend, hdl, hdu⟩ :=
      step hins hw h hpT hΨ (axisSeg_subset_windowBox.trans hO) Subset.rfl hsub hoff ⟨h1, h2⟩
    refine ⟨d', hR', (Finset.erase_subset _ _).trans h.subset, hm',
      fun q hq => hpend q (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq),
      fun q hq hqZ => ?_, fun q hq hqZ => ?_⟩
    · rw [hlo'] at hq
      rcases hq with hq | hq
      · exact (h.lower q hq hqZ).imp (hkeep fun e => hplo (e ▸ hq)) (hdl q)
      · obtain rfl := eq_centre hw hpT hq (hw.subsetA.2 hqZ)
        exact .inr ⟨hpT, hpG, i, Ψ q, O, hΨ, hO, fun z hz => ⟨fun hz' =>
          (hiff z hz).1 (hw.subsetA.2 hz'), fun hz' => (hw.uniformA q hpT).1 hqZ
            ⟨hw.box q hpT (mem_image_of_mem _ hz), (hiff z hz).2 hz'⟩⟩,
          hw.box q hpT, hw.centre q hpT, hi.symm⟩
    · rw [hup'] at hq
      rcases hq with hq | hq | hq
      · exact (h.upper q hq.1 hqZ).imp (hkeep fun e => hq.2 (e ▸ hpJ))
          (hdu q fun e => hq.2 (e ▸ hpJ))
      · exact absurd (hw.subsetB.2 hqZ) (hq ▸ h1)
      · exact absurd (hw.subsetB.2 hqZ) (hq ▸ h2)

/-- **All crossings are split.**  When arcs may be inserted on both sides, a partly split drawing
leads to one without crossings left. -/
theorem exists_isPartlySplit_empty (hins : CanInsert R) (hins' : CanInsert fun c => R c.swap)
    (haxes : ∀ c, R c → IsAxesWith c.marks c.lo ∧ IsAxesWith c.marks c.up)
    (hw : IsWindowSystem T Ψ W C GA GB ZA ZB) (h : IsPartlySplit R T Ψ W C GA GB ZA ZB rem d) :
    ∃ d', IsPartlySplit R T Ψ W C GA GB ZA ZB ∅ d' := by
  classical
  induction rem using Finset.strongInduction generalizing d with
  | H rem ih =>
    rcases rem.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
    · exact ⟨d, h⟩
    obtain ⟨d', hd'⟩ : ∃ d', IsPartlySplit R T Ψ W C GA GB ZA ZB (rem.erase p) d' := by
      rcases h.pending p hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨d', hd'⟩ := exists_step_upper hins' (fun c hc => (haxes c.swap hc).1) hw.swap
          h.swap hp h1 h2
        exact ⟨d'.swap, hd'.swap⟩
      · exact exists_step_upper hins (fun c hc => (haxes c hc).2) hw h hp h1 h2
    exact ih _ (Finset.erase_ssubset hp) hd'

end FloerAnalysis.Link

end
