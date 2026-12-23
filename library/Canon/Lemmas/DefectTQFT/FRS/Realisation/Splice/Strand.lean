/-
Ribbons cut along a frontier and continued in another network.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Splice.Overlap

/-!
# Spliced ribbons

A ribbon of a network that is outside the region `O` during an interval is continued inside `O`
by the ribbons of a second network that agrees with the first near the frontier.

## Main definitions

* `DefectTQFT.FRS.Network.IsSplicedStrand`.

## Main results

* `DefectTQFT.FRS.Network.exists_splicedStrand`.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.Network

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- The curve follows the ribbon `r` of `N'` outside `O`, during `[a, b]` at the times `σ`, and
before and after this a ribbon of `N` up to where that comes out, from where that goes back in. -/
structure IsSplicedStrand (N N' : Network X) (O : Set X.carrier) (r : Fin N'.graph.ribbons)
    (f : ℝ → X.carrier × ℝ) (ν : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ) (a b : ℝ) (σ : ℝ → ℝ) :
    Prop where
  framed : IsFramedCurve f ν
  nonneg : 0 ≤ a
  lt : a < b
  le_one : b ≤ 1
  outside : ∀ τ ∈ Icc (0 : ℝ) 1, (f τ).1 ∉ O ↔ τ ∈ Icc a b
  strictMono : StrictMonoOn σ (Icc a b)
  continuous : ContinuousOn σ (Icc a b)
  range : N'.outsideTimes O r = Icc (σ a) (σ b)
  same : ∀ τ ∈ Icc a b, SameAt f ν τ (N'.strand r) (N'.framing r) (σ τ)
  start : a = 0 → σ a = 0
  finish : b = 1 → σ b = 1
  entry : 0 < a → ∃ (ρ : Fin N.graph.ribbons) (π : ℝ → ℝ),
    N.colouring.ribbon ρ = N'.colouring.ribbon r ∧ StrictMonoOn π (Icc 0 a) ∧
      ContinuousOn π (Icc 0 a) ∧ π 0 = 0 ∧ π a ∈ N.outsideTimes O ρ ∧
      N.outsideTimes O ρ ⊆ Ici (π a) ∧
      ∀ τ ∈ Icc 0 a, SameAt f ν τ (N.strand ρ) (N.framing ρ) (π τ)
  exit : b < 1 → ∃ (ρ : Fin N.graph.ribbons) (π : ℝ → ℝ),
    N.colouring.ribbon ρ = N'.colouring.ribbon r ∧ StrictMonoOn π (Icc b 1) ∧
      ContinuousOn π (Icc b 1) ∧ π 1 = 1 ∧ π b ∈ N.outsideTimes O ρ ∧
      N.outsideTimes O ρ ⊆ Iic (π b) ∧
      ∀ τ ∈ Icc b 1, SameAt f ν τ (N.strand ρ) (N.framing ρ) (π τ)

variable {h : X.carrier → ℝ} {O U : Set X.carrier} {N N' : Network X}

theorem strictMonoOn_ite {f g : ℝ → ℝ} {a c b : ℝ} (hf : StrictMonoOn f (Icc a c))
    (hg : StrictMonoOn g (Icc c b)) (hac : a ≤ c) (hcb : c ≤ b) (heq : f c = g c) :
    StrictMonoOn (fun τ => if τ ≤ c then f τ else g τ) (Icc a b) := by
  rw [← Icc_union_Icc_eq_Icc hac hcb]
  refine StrictMonoOn.union (c := c) (hf.congr fun τ hτ => (if_pos hτ.2).symm)
    (hg.congr fun τ hτ => ?_) (isGreatest_Icc hac) (isLeast_Icc hcb)
  rcases eq_or_lt_of_le hτ.1 with rfl | h
  · simp [heq]
  · simp [not_le.2 h]

theorem continuousOn_ite {f g : ℝ → ℝ} {a c b : ℝ} (hf : ContinuousOn f (Icc a c))
    (hg : ContinuousOn g (Icc c b)) (hac : a ≤ c) (hcb : c ≤ b) (heq : f c = g c) :
    ContinuousOn (fun τ => if τ ≤ c then f τ else g τ) (Icc a b) := by
  rw [← Icc_union_Icc_eq_Icc hac hcb]
  refine ContinuousOn.union_of_isClosed (hf.congr fun τ hτ => if_pos hτ.2)
    (hg.congr fun τ hτ => ?_) isClosed_Icc isClosed_Icc
  rcases eq_or_lt_of_le hτ.1 with rfl | h
  · simp [heq]
  · simp [not_le.2 h]

/-- The ribbon continued inside `O` before it comes out. -/
theorem exists_enteredStrand (hN : N.IsSpliceable O U) (hN' : N'.IsSpliceable O U) (hO : IsOpen O)
    (hU : IsOpen U) (hOU : frontier O ⊆ U) (hpos : ∀ x ∈ U, 0 < h x)
    (hagree : AgreeOn h N N' U) {r : Fin N'.graph.ribbons} {α β : ℝ} (hαβ : α < β)
    (heq : N'.outsideTimes O r = Icc α β) :
    ∃ (f : ℝ → X.carrier × ℝ) (ν : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ) (a : ℝ) (σ : ℝ → ℝ),
      IsFramedCurve f ν ∧ 0 ≤ a ∧ a < 1 ∧ StrictMonoOn σ (Icc a 1) ∧ ContinuousOn σ (Icc a 1) ∧
      σ a = α ∧ σ 1 = 1 ∧ (a = 0 → α = 0) ∧
      (∀ τ ∈ Icc a 1, SameAt f ν τ (N'.strand r) (N'.framing r) (σ τ)) ∧
      (0 < a → ∃ (ρ : Fin N.graph.ribbons) (π : ℝ → ℝ),
        N.colouring.ribbon ρ = N'.colouring.ribbon r ∧ StrictMonoOn π (Icc 0 a) ∧
          ContinuousOn π (Icc 0 a) ∧ π 0 = 0 ∧ π a ∈ N.outsideTimes O ρ ∧
          N.outsideTimes O ρ ⊆ Ici (π a) ∧
          ∀ τ ∈ Icc 0 a, SameAt f ν τ (N.strand ρ) (N.framing ρ) (π τ)) := by
  have hα0 : 0 ≤ α := (heq.symm ▸ left_mem_Icc.2 hαβ.le : α ∈ N'.outsideTimes O r).1.1
  rcases eq_or_lt_of_le hα0 with hα | hα
  · exact ⟨N'.strand r, N'.framing r, 0, id, N'.isFramedCurve r, le_rfl, one_pos,
      strictMono_id.strictMonoOn _, continuous_id.continuousOn, hα, rfl, fun _ => hα.symm,
      fun τ _ => (N'.isFramedCurve r).sameAt_refl τ, fun h => absurd h (lt_irrefl 0)⟩
  obtain ⟨ρ, u, v, η, ψ, hcol, hT, hu, hη, huv, hψu, -, hψc, hψm, hψs⟩ :=
    exists_entry hN hN' hO hU hOU hpos hagree hαβ heq hα
  have huT : u ∈ N.outsideTimes O ρ := hT ▸ left_mem_Icc.2 (by linarith)
  obtain ⟨f, ν, c, p, q, hf, hc, hp0, hpu, hpη, hq1, hqc, hpq, hpm, hqm, hpC, hqC, hs₁, hs₂⟩ :=
    exists_join (N.isFramedCurve ρ) (N'.isFramedCurve r) (N'.injOn_strand r) hu.le
      (by linarith : u < u + η) (by
        have : v ≤ 1 := (hT.symm ▸ right_mem_Icc.2 (by linarith) : v ∈ N.outsideTimes O ρ).1.2
        linarith) fun s hs => ⟨ψ s, hψs s hs⟩
  obtain ⟨a, ha, hpa⟩ := intermediate_value_Icc hc.1.le hpC
    (show u ∈ Icc (p 0) (p c) from ⟨hp0.symm ▸ hu.le, hpu.le⟩)
  have ha0 : 0 < a := lt_of_le_of_ne ha.1 fun e => hu.ne' (by rw [← hpa, ← e, hp0])
  have hac : a < c := lt_of_le_of_ne ha.2 fun e => hpu.ne (by rw [← hpa, e])
  have hIp : ∀ τ ∈ Icc a c, p τ ∈ Icc u (u + η) := fun τ hτ =>
    ⟨hpa ▸ hpm.monotoneOn ha ⟨ha.1.trans hτ.1, hτ.2⟩ hτ.1,
      (hpm.monotoneOn ⟨ha.1.trans hτ.1, hτ.2⟩ (right_mem_Icc.2 hc.1.le) hτ.2).trans hpη.le⟩
  have hqψ : q c = ψ (p c) := by
    obtain ⟨hI, hsame⟩ := hψs (p c) ⟨hpu.le, hpη.le⟩
    exact N'.injOn_strand r (Ioo_subset_Icc_self hqc) (Ioo_subset_Icc_self hI)
      (hpq.trans hsame.1)
  refine ⟨f, ν, a, fun τ => if τ ≤ c then ψ (p τ) else q τ, hf, ha.1, hac.trans hc.2,
    strictMonoOn_ite (hψm.comp (hpm.mono (Icc_subset_Icc_left ha.1)) hIp) hqm hac.le hc.2.le
      hqψ.symm,
    continuousOn_ite (hψc.comp (hpC.mono (Icc_subset_Icc_left ha.1)) hIp) hqC hac.le hc.2.le
      hqψ.symm,
    by simp [hac.le, hpa, hψu], by simp [not_le.2 hc.2, hq1], fun e => absurd e ha0.ne',
    fun τ hτ => ?_, fun _ => ⟨ρ, p, hcol, hpm.mono (Icc_subset_Icc_right hac.le),
      hpC.mono (Icc_subset_Icc_right hac.le), hp0, by rwa [hpa],
      by rw [hpa, hT]; exact fun s hs => hs.1,
      fun τ hτ => hs₁ τ ⟨hτ.1, hτ.2.trans hac.le⟩⟩⟩
  show SameAt f ν τ (N'.strand r) (N'.framing r) (if τ ≤ c then ψ (p τ) else q τ)
  split_ifs with h
  · exact (hs₁ τ ⟨ha.1.trans hτ.1, h⟩).trans (hψs _ (hIp τ ⟨hτ.1, h⟩)).2
  · exact hs₂ τ ⟨(not_le.1 h).le, hτ.2⟩

/-- **A ribbon continued inside `O` by the other network.** -/
theorem exists_splicedStrand (hN : N.IsSpliceable O U) (hN' : N'.IsSpliceable O U) (hO : IsOpen O)
    (hU : IsOpen U) (hOU : frontier O ⊆ U) (hpos : ∀ x ∈ U, 0 < h x)
    (hagree : AgreeOn h N N' U) {r : Fin N'.graph.ribbons}
    (hne : (N'.outsideTimes O r).Nonempty) :
    ∃ f ν a b σ, IsSplicedStrand N N' O r f ν a b σ := by
  obtain ⟨α, β, -, hαβ, hβ1, heq⟩ := hN'.exists_outsideTimes_eq hO hne
  obtain ⟨f, ν, a, σ, hf, ha0, ha1, hσm, hσc, hσa, hσ1, hstart, hsame, hentry⟩ :=
    exists_enteredStrand hN hN' hO hU hOU hpos hagree hαβ heq
  have hbefore : ∀ τ ∈ Ico 0 a, (f τ).1 ∈ O := fun τ hτ => by
    obtain ⟨ρ, π, -, hπm, -, hπ0, hπa, hπle, hπs⟩ := hentry (hτ.1.trans_lt hτ.2)
    have hτ' : τ ∈ Icc 0 a := ⟨hτ.1, hτ.2.le⟩
    have hI : π τ ∈ Icc (0 : ℝ) 1 := ⟨hπ0 ▸ hπm.monotoneOn (left_mem_Icc.2 ha0) hτ' hτ.1,
      (hπm.monotoneOn hτ' (right_mem_Icc.2 ha0) hτ.2.le).trans hπa.1.2⟩
    by_contra hout
    rw [(hπs τ hτ').1] at hout
    exact (not_le.2 (hπm hτ' (right_mem_Icc.2 ha0) hτ.2)) (hπle ⟨hI, hout⟩)
  have hσI : ∀ τ ∈ Icc a 1, σ τ ∈ Icc α 1 := fun τ hτ =>
    ⟨hσa ▸ hσm.monotoneOn (left_mem_Icc.2 ha1.le) hτ hτ.1,
      hσ1 ▸ hσm.monotoneOn hτ (right_mem_Icc.2 ha1.le) hτ.2⟩
  have hout : ∀ τ ∈ Icc a 1, (f τ).1 ∉ O ↔ σ τ ≤ β := fun τ hτ => by
    rw [(hsame τ hτ).1]
    refine ⟨fun h => ((heq ▸ ⟨⟨?_, (hσI τ hτ).2⟩, h⟩ : σ τ ∈ Icc α β)).2, fun h =>
      (heq.symm ▸ ⟨(hσI τ hτ).1, h⟩ : σ τ ∈ N'.outsideTimes O r).2⟩
    exact (heq.symm ▸ left_mem_Icc.2 hαβ.le : α ∈ N'.outsideTimes O r).1.1.trans (hσI τ hτ).1
  rcases eq_or_lt_of_le hβ1 with hb | hb
  · subst hb
    refine ⟨f, ν, a, 1, σ, hf, ha0, ha1, le_rfl, fun τ hτ => ⟨fun h => ?_, fun h =>
      (hout τ h).2 (hσI τ h).2⟩, hσm, hσc, by rw [heq, hσa, hσ1], hsame,
      fun h => hσa.trans (hstart h), fun _ => hσ1, hentry, fun h => absurd h (lt_irrefl 1)⟩
    by_contra hτa
    exact h (hbefore τ ⟨hτ.1, not_le.1 fun h' => hτa ⟨h', hτ.2⟩⟩)
  obtain ⟨ρ, u, v, η, ψ, hcol, hT, hv, hη, huv, hψv, hψα, hψc, hψm, hψs⟩ :=
    exists_exit hN hN' hO hU hOU hpos hagree hαβ heq hb
  have hu0 : 0 ≤ u := (hT.symm ▸ left_mem_Icc.2 (by linarith) : u ∈ N.outsideTimes O ρ).1.1
  have hψlt : ψ (v - η) < β :=
    hψv ▸ hψm (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith)) (by linarith)
  obtain ⟨y, hy₁, hy₂⟩ := exists_between hψlt
  obtain ⟨τβ, hτβ, hσβ⟩ := intermediate_value_Icc ha1.le hσc
    (show β ∈ Icc (σ a) (σ 1) from ⟨by rw [hσa]; exact hαβ.le, by rw [hσ1]; exact hb.le⟩)
  obtain ⟨τ₀, hτ₀, hσ₀⟩ := intermediate_value_Icc ha1.le hσc
    (show y ∈ Icc (σ a) (σ 1) from ⟨by rw [hσa]; exact hψα.trans hy₁.le, by rw [hσ1]; exact hy₂.le.trans hb.le⟩)
  have hτ₀β : τ₀ < τβ := (hσm.lt_iff_lt hτ₀ hτβ).1 (by rw [hσ₀, hσβ]; exact hy₂)
  have haτ₀ : a < τ₀ := (hσm.lt_iff_lt (left_mem_Icc.2 ha1.le) hτ₀).1
    (by rw [hσ₀, hσa]; exact hψα.trans_lt hy₁)
  -- the time of the exit ribbon on the interval of overlap
  have hpre : ∀ τ ∈ Icc τ₀ τβ, ∃ s ∈ Ioc (v - η) v, ψ s = σ τ := fun τ hτ => by
    have hτ' : τ ∈ Icc a 1 := ⟨haτ₀.le.trans hτ.1, hτ.2.trans hτβ.2⟩
    have h1 : y ≤ σ τ := hσ₀ ▸ hσm.monotoneOn hτ₀ hτ' hτ.1
    have h2 : σ τ ≤ β := hσβ ▸ hσm.monotoneOn hτ' hτβ hτ.2
    obtain ⟨s, hs, he⟩ := intermediate_value_Icc (by linarith : v - η ≤ v) hψc
      (show σ τ ∈ Icc (ψ (v - η)) (ψ v) from ⟨hy₁.le.trans h1, hψv ▸ h2⟩)
    exact ⟨s, ⟨lt_of_le_of_ne hs.1 fun e => (hy₁.trans_le h1).ne (e ▸ he), hs.2⟩, he⟩
  obtain ⟨g, μ, c, p, q, hg, hc, hp0, hpτ₀, hpτβ, hq1, hqc, hpq, hpm, hqm, hpC, hqC, hs₁, hs₂⟩ :=
    exists_join hf (N.isFramedCurve ρ) (N.injOn_strand ρ) (ha0.trans haτ₀.le) hτ₀β hτβ.2
      fun τ hτ => by
        obtain ⟨s, hs, he⟩ := hpre τ hτ
        refine ⟨s, ⟨by linarith [hs.1], hs.2.trans_lt hv⟩, ?_⟩
        exact (he ▸ hsame τ ⟨haτ₀.le.trans hτ.1, hτ.2.trans hτβ.2⟩).trans
          (hψs s ⟨hs.1.le, hs.2⟩).2.symm
  have hpcI : p c ∈ Icc a 1 := ⟨haτ₀.le.trans hpτ₀.le, hpτβ.le.trans hτβ.2⟩
  obtain ⟨a', ha', hpa'⟩ := intermediate_value_Icc hc.1.le hpC
    (show a ∈ Icc (p 0) (p c) from ⟨hp0.symm ▸ ha0, hpcI.1⟩)
  have ha'c : a' < c := lt_of_le_of_ne ha'.2 fun e =>
    (haτ₀.trans hpτ₀).ne (by rw [← hpa', e])
  obtain ⟨sc, hsc, hesc⟩ := hpre (p c) ⟨hpτ₀.le, hpτβ.le⟩
  have hqc' : q c = sc := N.injOn_strand ρ (Ioo_subset_Icc_self hqc)
    ⟨by linarith [hsc.1], hsc.2.trans hv.le⟩
    (by rw [hpq, (hsame (p c) hpcI).1, ← hesc, (hψs sc ⟨hsc.1.le, hsc.2⟩).2.1])
  have hscv : sc < v := lt_of_le_of_ne hsc.2 fun e => by
    have : σ (p c) = σ τβ := by rw [← hesc, e, hψv, hσβ]
    exact hpτβ.ne (hσm.injOn hpcI hτβ this)
  obtain ⟨b', hb', hqb'⟩ := intermediate_value_Icc hc.2.le hqC
    (show v ∈ Icc (q c) (q 1) from ⟨hqc'.symm ▸ hscv.le, hq1.symm ▸ hv.le⟩)
  have hcb' : c < b' := lt_of_le_of_ne hb'.1 fun e => hscv.ne (by rw [← hqc', e, hqb'])
  have hb'1 : b' < 1 := lt_of_le_of_ne hb'.2 fun e => hv.ne (by rw [← hqb', e, hq1])
  have hIq : ∀ τ ∈ Icc c b', q τ ∈ Icc (v - η) v := fun τ hτ =>
    ⟨hsc.1.le.trans (hqc' ▸ hqm.monotoneOn (left_mem_Icc.2 hc.2.le)
      ⟨hτ.1, hτ.2.trans hb'.2⟩ hτ.1),
      hqb' ▸ hqm.monotoneOn ⟨hτ.1, hτ.2.trans hb'.2⟩ hb' hτ.2⟩
  have hIp : ∀ τ ∈ Icc a' c, p τ ∈ Icc a 1 := fun τ hτ =>
    ⟨hpa' ▸ hpm.monotoneOn ha' ⟨ha'.1.trans hτ.1, hτ.2⟩ hτ.1,
      (hpm.monotoneOn ⟨ha'.1.trans hτ.1, hτ.2⟩ (right_mem_Icc.2 hc.1.le) hτ.2).trans hpcI.2⟩
  have hψq : σ (p c) = ψ (q c) := by rw [hqc', hesc]
  have ha'0 : 0 < a' → 0 < a := fun h => by
    rw [← hpa', ← hp0]
    exact hpm (left_mem_Icc.2 hc.1.le) ha' h
  refine ⟨g, μ, a', b', fun τ => if τ ≤ c then σ (p τ) else ψ (q τ), hg, ha'.1,
    ha'c.trans hcb', hb'.2, fun τ hτ => ?_,
    strictMonoOn_ite (hσm.comp (hpm.mono (Icc_subset_Icc_left ha'.1)) hIp)
      (hψm.comp (hqm.mono (Icc_subset_Icc_right hb'.2)) hIq) ha'c.le hcb'.le hψq,
    continuousOn_ite (hσc.comp (hpC.mono (Icc_subset_Icc_left ha'.1)) hIp)
      (hψc.comp (hqC.mono (Icc_subset_Icc_right hb'.2)) hIq) ha'c.le hcb'.le hψq,
    ?_, fun τ hτ => ?_, fun e => ?_, fun e => absurd e hb'1.ne, fun h => ?_,
    fun _ => ⟨ρ, q, hcol, hqm.mono (Icc_subset_Icc_left hcb'.le),
      hqC.mono (Icc_subset_Icc_left hcb'.le), hq1,
      by rw [hqb', hT]; exact right_mem_Icc.2 (by linarith),
      by rw [hqb', hT]; exact fun s hs => hs.2,
      fun τ hτ => hs₂ τ ⟨hcb'.le.trans hτ.1, hτ.2⟩⟩⟩
  · rcases le_or_gt τ c with h | h
    · rw [(hs₁ τ ⟨hτ.1, h⟩).1]
      rcases lt_or_ge τ a' with h' | h'
      · refine iff_of_false (not_not.2 (hbefore _ ⟨hp0 ▸ hpm.monotoneOn
          (left_mem_Icc.2 hc.1.le) ⟨hτ.1, h⟩ hτ.1, hpa' ▸ hpm ⟨hτ.1, h⟩ ha' h'⟩))
          fun hm => absurd hm.1 (not_le.2 h')
      · refine iff_of_true ((hout _ (hIp τ ⟨h', h⟩)).2 ?_) ⟨h', h.trans hcb'.le⟩
        calc σ (p τ) ≤ σ (p c) := hσm.monotoneOn (hIp τ ⟨h', h⟩) hpcI
              (hpm.monotoneOn ⟨hτ.1, h⟩ (right_mem_Icc.2 hc.1.le) h)
          _ ≤ σ τβ := hσm.monotoneOn hpcI hτβ hpτβ.le
          _ = β := hσβ
    · rw [(hs₂ τ ⟨h.le, hτ.2⟩).1]
      have hqI : q τ ∈ Icc (0 : ℝ) 1 := ⟨hqc.1.le.trans (hqm.monotoneOn
        (left_mem_Icc.2 hc.2.le) ⟨h.le, hτ.2⟩ h.le), hq1 ▸ hqm.monotoneOn ⟨h.le, hτ.2⟩
          (right_mem_Icc.2 hc.2.le) hτ.2⟩
      refine ⟨fun hO' => ⟨ha'c.le.trans h.le, le_of_not_gt fun hbτ => ?_⟩, fun hm => ?_⟩
      · exact (not_le.2 (hqb' ▸ hqm hb' ⟨h.le, hτ.2⟩ hbτ))
          (hT ▸ (⟨hqI, hO'⟩ : q τ ∈ N.outsideTimes O ρ) : q τ ∈ Icc u v).2
      · have := hIq τ ⟨h.le, hm.2⟩
        exact (hT.symm ▸ ⟨huv.trans this.1, this.2⟩ : q τ ∈ N.outsideTimes O ρ).2
  · simp [ha'c.le, not_le.2 hcb', hpa', hσa, hqb', hψv, heq]
  · show SameAt g μ τ (N'.strand r) (N'.framing r) (if τ ≤ c then σ (p τ) else ψ (q τ))
    split_ifs with h
    · exact (hs₁ τ ⟨ha'.1.trans hτ.1, h⟩).trans (hsame _ (hIp τ ⟨hτ.1, h⟩))
    · exact (hs₂ τ ⟨(not_le.1 h).le, hτ.2.trans hb'.2⟩).trans
        (hψs _ (hIq τ ⟨(not_le.1 h).le, hτ.2⟩)).2
  · show (if a' ≤ c then σ (p a') else ψ (q a')) = 0
    rw [if_pos ha'c.le, hpa', hσa]
    exact hstart (by rw [← hpa', e, hp0])
  · obtain ⟨ρ', π, hcol', hπm, hπc, hπ0, hπa, hπle, hπs⟩ := hentry (ha'0 h)
    have hmaps : MapsTo p (Icc 0 a') (Icc 0 a) := fun τ hτ =>
      ⟨hp0 ▸ hpm.monotoneOn (left_mem_Icc.2 hc.1.le) ⟨hτ.1, hτ.2.trans ha'c.le⟩ hτ.1,
        hpa' ▸ hpm.monotoneOn ⟨hτ.1, hτ.2.trans ha'c.le⟩ ha' hτ.2⟩
    exact ⟨ρ', π ∘ p, hcol', hπm.comp (hpm.mono (Icc_subset_Icc_right ha'c.le)) hmaps,
      hπc.comp (hpC.mono (Icc_subset_Icc_right ha'c.le)) hmaps, by simp [hp0, hπ0],
      by simpa [hpa'] using hπa, by simpa [hpa'] using hπle,
      fun τ hτ => (hs₁ τ ⟨hτ.1, hτ.2.trans ha'c.le⟩).trans (hπs _ (hmaps hτ))⟩

end DefectTQFT.FRS.Network

end
