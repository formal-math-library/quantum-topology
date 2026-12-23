/-
Injective curves along the rays of a disc.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.Disc

/-!
# Curves along rays

An injective curve which in a disc runs along finitely many straight rays from the centre does not
turn around there: once in a smaller concentric disc it stays in it until one of its ends.

## Main results

* `DefectTQFT.Net.Disc.injOn_dist_of_rays`: the distance from the centre is injective on it.
* `DefectTQFT.Net.Disc.mem_or_mem_of_rays`: it stays in the smaller disc until an end.
-/

open Set Filter Metric Topology
open scoped Manifold

namespace DefectTQFT.Net

noncomputable section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

namespace Disc

variable (U : Disc X)

/-- The points of the chart at distance at most `ρ` from the centre. -/
def within (ρ : ℝ) : Set X :=
  U.chart.source ∩ U.coord ⁻¹' closedBall U.centre ρ

theorem within_eq_shrink {ρ : ℝ} (hρ : 0 < ρ) (hle : ρ ≤ U.radius) :
    U.within ρ = (U.shrink ρ hρ hle).carrier := rfl

theorem within_mono {ρ σ : ℝ} (h : ρ ≤ σ) : U.within ρ ⊆ U.within σ :=
  inter_subset_inter_right _ (preimage_mono (closedBall_subset_closedBall h))

theorem within_subset_carrier {ρ : ℝ} (h : ρ ≤ U.radius) : U.within ρ ⊆ U.carrier :=
  U.within_mono h

theorem within_subset_openPart {ρ : ℝ} (h : ρ < U.radius) : U.within ρ ⊆ U.openPart :=
  inter_subset_inter_right _ (preimage_mono (closedBall_subset_ball h))

/-- On a connected piece of a curve along rays the distance from the centre is injective. -/
theorem injOn_dist_of_rays {γ : ℝ → X} {n : ℕ} {t : Fin n → ℝ} {I : Set ℝ}
    (hI : IsPreconnected I) (hc : ContinuousOn γ I) (hinj : InjOn γ I)
    (hsrc : ∀ u ∈ I, γ u ∈ U.carrier)
    (hray : ∀ u ∈ I, U.coord (γ u) ≠ U.centre ∧
      ∃ j, U.coord (γ u) = polar U.centre (dist (U.coord (γ u)) U.centre) (t j)) :
    InjOn (fun u => dist (U.coord (γ u)) U.centre) I := by
  have hcc : ContinuousOn (fun u => U.coord (γ u)) I :=
    U.continuousOn_coord.comp hc hsrc
  set v : ℝ → Plane := fun u =>
    (dist (U.coord (γ u)) U.centre)⁻¹ • (U.coord (γ u) - U.centre) with hv
  have hvc : ContinuousOn v I :=
    ((continuous_id.dist continuous_const).comp_continuousOn hcc |>.inv₀
      fun u hu => dist_ne_zero.2 (hray u hu).1).smul (hcc.sub continuousOn_const)
  have hvt : MapsTo v I (range fun j => dir (t j)) := by
    intro u hu
    obtain ⟨hne, j, hj⟩ := hray u hu
    refine ⟨j, ?_⟩
    show dir (t j) = (dist (U.coord (γ u)) U.centre)⁻¹ • (U.coord (γ u) - U.centre)
    conv_rhs => enter [2]; rw [hj, polar, add_sub_cancel_left]
    rw [smul_smul, inv_mul_cancel₀ (dist_ne_zero.2 hne), one_smul]
  intro u hu w hw he
  have hconst := hI.constant_of_mapsTo (finite_range _).isDiscrete hvc hvt hu hw
  refine hinj hu hw (U.coord.injOn (by rw [U.coord_source]; exact (hsrc u hu).1)
    (by rw [U.coord_source]; exact (hsrc w hw).1) ?_)
  have he' : dist (U.coord (γ u)) U.centre = dist (U.coord (γ w)) U.centre := he
  have h0 : dist (U.coord (γ w)) U.centre ≠ 0 := dist_ne_zero.2 (hray w hw).1
  simp only [hv, he'] at hconst
  exact sub_left_inj.1 ((smul_right_injective Plane (inv_ne_zero h0)) hconst)

/-- **Curves along rays do not turn around.** -/
theorem mem_or_mem_of_rays [T2Space X] {γ : ℝ → X} {n : ℕ} {t : Fin n → ℝ}
    (hc : ContinuousOn γ (Icc 0 1)) (hinj : InjOn γ (Icc 0 1))
    (hray : ∀ u ∈ Ioo (0 : ℝ) 1, γ u ∈ U.carrier → U.coord (γ u) ≠ U.centre ∧
      ∃ j, U.coord (γ u) = polar U.centre (dist (U.coord (γ u)) U.centre) (t j))
    {ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ < U.radius) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hin : γ s ∈ U.within ρ) :
    (∀ u ∈ Icc 0 s, γ u ∈ U.within ρ) ∨ ∀ u ∈ Icc s 1, γ u ∈ U.within ρ := by
  by_contra hcon
  obtain ⟨hL, hR⟩ := not_or.1 hcon
  push Not at hL hR
  obtain ⟨a₀, ha₀, ha₀T⟩ := hL
  obtain ⟨b₀, hb₀, hb₀T⟩ := hR
  have hclosed : IsClosed (Icc (0 : ℝ) 1 ∩ γ ⁻¹' U.within ρ) :=
    hc.preimage_isClosed_of_isClosed isClosed_Icc (U.shrink ρ hρ hρR.le).isClosed_carrier
  have hins : s ∈ Icc (0 : ℝ) 1 ∩ γ ⁻¹' U.within ρ := ⟨hs, hin⟩
  -- the last exit before and the first one after
  set S₁ := {u ∈ Icc 0 s | γ u ∉ U.within ρ}
  set S₂ := {u ∈ Icc s 1 | γ u ∉ U.within ρ}
  have hS₁ : S₁.Nonempty := ⟨a₀, ha₀, ha₀T⟩
  have hS₂ : S₂.Nonempty := ⟨b₀, hb₀, hb₀T⟩
  have hb₁ : BddAbove S₁ := bddAbove_Icc.mono fun u hu => hu.1
  have hb₂ : BddBelow S₂ := bddBelow_Icc.mono fun u hu => hu.1
  set α := sSup S₁ with hα
  set β := sInf S₂ with hβ
  have hαs : α ≤ s := csSup_le hS₁ fun u hu => hu.1.2
  have hsβ : s ≤ β := le_csInf hS₂ fun u hu => hu.1.1
  have hα0 : 0 ≤ α := ha₀.1.trans (le_csSup hb₁ ⟨ha₀, ha₀T⟩)
  have hβ1 : β ≤ 1 := (csInf_le hb₂ ⟨hb₀, hb₀T⟩).trans hb₀.2
  have hmid : ∀ u ∈ Ioc α s, γ u ∈ U.within ρ := fun u hu => by
    by_contra h
    exact not_lt.2 (le_csSup hb₁ ⟨⟨hα0.trans hu.1.le, hu.2⟩, h⟩) hu.1
  have hmid' : ∀ u ∈ Ico s β, γ u ∈ U.within ρ := fun u hu => by
    by_contra h
    exact not_lt.2 (csInf_le hb₂ ⟨⟨hu.1, hu.2.le.trans hβ1⟩, h⟩) hu.2
  have hT : ∀ u ∈ Icc α β, γ u ∈ U.within ρ := by
    have key : ∀ u, α < u → u < β → γ u ∈ U.within ρ := fun u h1 h2 =>
      (le_total u s).elim (fun h => hmid u ⟨h1, h⟩) fun h => hmid' u ⟨h, h2⟩
    rcases eq_or_lt_of_le (hαs.trans hsβ) with h | h
    · intro u hu
      rw [show u = s by linarith [hu.1, hu.2]]
      exact hin
    · intro u hu
      have hcl : u ∈ closure (Ioo α β) := by rwa [closure_Ioo h.ne]
      refine (closure_minimal (fun v hv => ?_) hclosed hcl).2
      exact ⟨⟨hα0.trans hv.1.le, hv.2.le.trans hβ1⟩, key v hv.1 hv.2⟩
  have hαcl : α ∈ closure S₁ := csSup_mem_closure hS₁ hb₁
  have hβcl : β ∈ closure S₂ := csInf_mem_closure hS₂ hb₂
  -- the exits are at inner times
  have hα_pos : 0 < α := by
    refine hα0.lt_of_ne fun h => ha₀T ?_
    exact hT a₀ ⟨h ▸ ha₀.1, ha₀.2.trans hsβ⟩
  have hβ_lt : β < 1 := by
    refine hβ1.lt_of_ne fun h => hb₀T ?_
    exact hT b₀ ⟨hαs.trans hb₀.1, h.symm ▸ hb₀.2⟩
  have hIcc : Icc α β ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hα0 hβ1
  -- the exits are on the smaller circle
  have hdist : ∀ a ∈ Icc α β, (∃ S : Set ℝ, a ∈ closure S ∧ S ⊆ {u ∈ Icc 0 1 | γ u ∉ U.within ρ}) →
      dist (U.coord (γ a)) U.centre = ρ := by
    rintro a ha ⟨S, hS, hsub⟩
    refine le_antisymm (hT a ha).2 (not_lt.1 fun hlt => ?_)
    have ha' : a ∈ Ioo (0 : ℝ) 1 := ⟨hα_pos.trans_le ha.1, ha.2.trans_lt hβ_lt⟩
    have hev : ∀ᶠ u in 𝓝 a, γ u ∈ U.within ρ := by
      have hγ : ContinuousAt γ a := hc.continuousAt (Icc_mem_nhds ha'.1 ha'.2)
      have hO : IsOpen (U.chart.source ∩ U.coord ⁻¹' ball U.centre ρ) :=
        (U.shrink ρ hρ hρR.le).isOpen_openPart
      exact (hγ.eventually_mem (hO.mem_nhds ⟨(hT a ha).1, hlt⟩)).mono fun u hu =>
        ⟨hu.1, ball_subset_closedBall hu.2⟩
    obtain ⟨u, hu, huS⟩ := mem_closure_iff_nhds.1 hS _ hev
    exact (hsub huS).2 hu
  have hdα : dist (U.coord (γ α)) U.centre = ρ := hdist α ⟨le_rfl, hαs.trans hsβ⟩
    ⟨S₁, hαcl, fun u hu => ⟨⟨hu.1.1, hu.1.2.trans hs.2⟩, hu.2⟩⟩
  have hdβ : dist (U.coord (γ β)) U.centre = ρ := hdist β ⟨hαs.trans hsβ, le_rfl⟩
    ⟨S₂, hβcl, fun u hu => ⟨⟨hs.1.trans hu.1.1, hu.1.2⟩, hu.2⟩⟩
  have hαβ : α = β := by
    refine U.injOn_dist_of_rays isPreconnected_Icc (hc.mono hIcc) (hinj.mono hIcc)
      (fun u hu => U.within_subset_carrier hρR.le (hT u hu))
      (fun u hu => hray u ⟨hα_pos.trans_le hu.1, hu.2.trans_lt hβ_lt⟩
        (U.within_subset_carrier hρR.le (hT u hu)))
      ⟨le_rfl, hαs.trans hsβ⟩ ⟨hαs.trans hsβ, le_rfl⟩ (hdα.trans hdβ.symm)
  have hsα : s = α := le_antisymm (hαβ ▸ hsβ) hαs
  -- near such a time the distance is monotone
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    ((hc.continuousAt (Icc_mem_nhds hα_pos (hαβ ▸ hβ_lt))).eventually_mem
      (U.isOpen_openPart.mem_nhds (U.within_subset_openPart hρR (hT α ⟨le_rfl, hαβ.le⟩)))
      |>.and (Ioo_mem_nhds hα_pos (hαβ ▸ hβ_lt)))
  have hnear : ∀ u ∈ Icc (α - ε / 2) (α + ε / 2), γ u ∈ U.openPart ∧ u ∈ Ioo (0 : ℝ) 1 :=
    fun u hu => hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])
  have hsubI : Icc (α - ε / 2) (α + ε / 2) ⊆ Icc (0 : ℝ) 1 :=
    fun u hu => Ioo_subset_Icc_self (hnear u hu).2
  have hinj' := U.injOn_dist_of_rays isPreconnected_Icc (hc.mono hsubI) (hinj.mono hsubI)
    (fun u hu => U.openPart_subset_carrier (hnear u hu).1)
    (fun u hu => hray u (hnear u hu).2 (U.openPart_subset_carrier (hnear u hu).1))
  have hgc : ContinuousOn (fun u => dist (U.coord (γ u)) U.centre)
      (Icc (α - ε / 2) (α + ε / 2)) :=
    (continuous_id.dist continuous_const).comp_continuousOn (U.continuousOn_coord.comp
      (hc.mono hsubI) fun u hu => U.openPart_subset_carrier (hnear u hu).1)
  have hle : ∀ u ∈ Icc (α - ε / 2) (α + ε / 2),
      dist (U.coord (γ u)) U.centre ≤ ρ → γ u ∈ U.within ρ := fun u hu h =>
    ⟨(hnear u hu).1.1, h⟩
  rcases ContinuousOn.strictMonoOn_of_injOn_Icc' (by linarith) hgc hinj' with hm | hm
  · obtain ⟨u, ⟨hu1, hu2⟩⟩ := mem_closure_iff_nhds.1 hαcl _ (Ioi_mem_nhds (show α - ε / 2 < α by
      linarith))
    have hu : u ∈ Icc (α - ε / 2) (α + ε / 2) :=
      ⟨le_of_lt hu1, by linarith [le_csSup hb₁ hu2]⟩
    exact hu2.2 (hle u hu ((hm.monotoneOn hu ⟨by linarith, by linarith⟩
      (le_csSup hb₁ hu2)).trans hdα.le))
  · obtain ⟨u, ⟨hu1, hu2⟩⟩ := mem_closure_iff_nhds.1 hβcl _ (Iio_mem_nhds (show β < α + ε / 2 by
      linarith))
    have hu : u ∈ Icc (α - ε / 2) (α + ε / 2) :=
      ⟨by linarith [csInf_le hb₂ hu2], le_of_lt hu1⟩
    exact hu2.2 (hle u hu ((hm.antitoneOn ⟨by linarith, by linarith⟩ hu
      (hαβ ▸ csInf_le hb₂ hu2)).trans hdα.le))

end Disc

end

end DefectTQFT.Net
