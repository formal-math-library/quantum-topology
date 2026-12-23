/-
The relative Chern number of a punctured surface from any section.
-/
import Canon.Lemmas.EmbeddedContact.Index.ZeroOrder
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.EulerTurns

/-!
# The relative Chern number from any section

The relative Chern number counts the zeros of a section of the contact planes along a surface that
is given near the punctures.  Every other section counts it as well, if the orders of its zeros and
its turns round the punctures are added.

## Main results

* `EmbeddedContact.HasRelativeChernNumber.eq_sum`
-/

open Filter Manifold3 Set Topology
open scoped ContDiff Manifold
open BorderedFloer.Strips.Adjunction

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {ψ : (x : M) → TangentSpace (𝓡 3) x}

/-- The chart at a point takes punctured neighbourhoods to punctured neighbourhoods. -/
theorem tendsto_chartAt_symm {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] (z : D) :
    Tendsto (chartAt ℂ z).symm (𝓝[≠] (chartAt ℂ z z)) (𝓝[≠] z) := by
  set e := chartAt ℂ z
  have hz := mem_chart_source ℂ z
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h1 := (e.continuousAt_symm (e.map_source hz)).tendsto
    rw [e.left_inv hz] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  · filter_upwards [nhdsWithin_le_nhds (e.open_target.mem_nhds (e.map_source hz)),
      self_mem_nhdsWithin] with ζ hζ hne h
    exact hne (by rw [mem_singleton_iff, ← e.right_inv hζ, h])

section Order

variable {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] {f : D → M}
  {w s₀ s : D → EuclideanSpace ℝ (Fin 3)} {z : D}

/-- The quotient of two sections without zeros near a point has an order there. -/
theorem exists_hasOrder_sectionRatio (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hw : ∀ᶠ z' in 𝓝[≠] z, ContinuousAt (fun z => (⟨f z, w z⟩ : TangentBundle (𝓡 3) M)) z' ∧
      α (f z') (fun _ => w z') = 0 ∧ w z' ≠ 0)
    (hs : ∀ᶠ z' in 𝓝[≠] z, ContinuousAt (fun z => (⟨f z, s z⟩ : TangentBundle (𝓡 3) M)) z' ∧
      α (f z') (fun _ => s z') = 0 ∧ s z' ≠ 0) :
    ∃ m, HasOrder (fun ζ => sectionRatio α J f w s ((chartAt ℂ z).symm ζ)) (chartAt ℂ z z) m := by
  refine exists_hasOrder ?_
  filter_upwards [nhdsWithin_le_nhds ((chartAt ℂ z).open_target.mem_nhds
    ((chartAt ℂ z).map_source (mem_chart_source ℂ z))), (tendsto_chartAt_symm z).eventually hw,
    (tendsto_chartAt_symm z).eventually hs] with ζ hζ h₀ h
  exact ⟨ContinuousAt.comp (g := sectionRatio α J f w s)
    (continuousAt_sectionRatio hα hJ h₀.1 h.1 h₀.2.1 h₀.2.2) ((chartAt ℂ z).continuousAt_symm hζ),
    sectionRatio_ne_zero hα hJ h₀.2.1 h₀.2.2 h.2.1 h.2.2⟩

/-- The order of a quotient of two sections is the difference of their orders. -/
theorem hasOrder_sectionRatio (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hw : ∀ᶠ z' in 𝓝[≠] z, α (f z') (fun _ => w z') = 0 ∧ w z' ≠ 0)
    (hs₀ : ∀ᶠ z' in 𝓝[≠] z, ContinuousAt (fun z => (⟨f z, s₀ z⟩ : TangentBundle (𝓡 3) M)) z' ∧
      α (f z') (fun _ => s₀ z') = 0 ∧ s₀ z' ≠ 0)
    (hs : ∀ᶠ z' in 𝓝[≠] z, ContinuousAt (fun z => (⟨f z, s z⟩ : TangentBundle (𝓡 3) M)) z' ∧
      α (f z') (fun _ => s z') = 0 ∧ s z' ≠ 0) {a b : ℤ}
    (ha : HasOrder (fun ζ => sectionRatio α J f w s ((chartAt ℂ z).symm ζ)) (chartAt ℂ z z) a)
    (hb : HasOrder (fun ζ => sectionRatio α J f w s₀ ((chartAt ℂ z).symm ζ)) (chartAt ℂ z z) b) :
    HasOrder (fun ζ => sectionRatio α J f s₀ s ((chartAt ℂ z).symm ζ)) (chartAt ℂ z z)
      (a - b) := by
  obtain ⟨m, hm⟩ := exists_hasOrder_sectionRatio hα hJ hs₀ hs
  have ht := tendsto_chartAt_symm z
  have h1 := ha.unique ((hb.mul hm).congr (by
    filter_upwards [ht.eventually hw, ht.eventually hs₀, ht.eventually hs] with ζ h h₀ h'
    exact sectionRatio_mul hα hJ h.1 h.2 h₀.2.1 h₀.2.2 h'.2.1))
  rwa [h1, add_sub_cancel_left]

/-- The quotient of a section by itself has order zero. -/
theorem hasOrder_sectionRatio_self (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hs : ∀ᶠ z' in 𝓝[≠] z, α (f z') (fun _ => s z') = 0 ∧ s z' ≠ 0) :
    HasOrder (fun ζ => sectionRatio α J f s s ((chartAt ℂ z).symm ζ)) (chartAt ℂ z z) 0 :=
  (hasOrder_const one_ne_zero _).congr ((tendsto_chartAt_symm z).eventually
    (p := fun z => sectionRatio α J f s s z = 1) (hs.mono fun _ h =>
      sectionRatio_self hα hJ h.1 h.2))

end Order

variable {u : Parametrisation M}

/-- **The relative Chern number from any section.** -/
theorem HasRelativeChernNumber.eq_sum (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J) {c : ℤ} (hc : HasRelativeChernNumber α ψ u c)
    {s : u.Domain → EuclideanSpace ℝ (Fin 3)} {Z : Finset u.Domain} (hZ : ↑Z ⊆ u.interior)
    (hs : ContinuousOn (fun z => (⟨(u.map z).2, s z⟩ : TangentBundle (𝓡 3) M)) (u.interior \ Z))
    (hker : ∀ z ∈ u.interior, α (u.map z).2 (fun _ => s z) = 0)
    (h0 : ∀ z ∈ u.interior \ Z, s z ≠ 0) {n : u.Domain → ℤ}
    (hn : ∀ z ∈ Z, HasSectionOrder α J (fun z => (u.map z).2) s z (n z))
    (hp : ∀ p ∈ u.punctures, HasOrder (fun ζ => frameCoord α J ψ
      (u.map ((chartAt ℂ p).symm ζ)).2 (s ((chartAt ℂ p).symm ζ))) (chartAt ℂ p p) (n p)) :
    c = ∑ z ∈ Z, n z + ∑ p ∈ u.punctures, n p := by
  classical
  obtain ⟨⟨hm, hC, hT, hsm, hends⟩, s₀, K, hK, hKi, hs₀, hker₀, hψ, Z₀, hZ₀, hsign, rfl⟩ := hc
  have : RiemannSurface u.Domain := { toIsManifold := hm, toT2Space := hT }
  set f : u.Domain → M := fun z => (u.map z).2 with hf
  have hI : IsOpen u.interior := u.punctures.finite_toSet.isClosed.isOpen_compl
  have hsc (z) (hz : z ∈ u.interior \ Z) :
      ContinuousAt (fun z => (⟨f z, s z⟩ : TangentBundle (𝓡 3) M)) z :=
    hs.continuousAt ((hI.sdiff Z.finite_toSet.isClosed).mem_nhds hz)
  have hs₀c (z) (hz : z ∈ u.interior) : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3).tangent ∞
      (fun z => (⟨f z, s₀ z⟩ : TangentBundle (𝓡 3) M)) z := hs₀.contMDiffAt (hI.mem_nhds hz)
  have hs₀0 (z) (hz : z ∈ u.interior) : z ∉ Z₀ ↔ s₀ z ≠ 0 := by
    rw [← Finset.mem_coe, hZ₀, mem_ofPred_eq, not_and]
    exact ⟨fun h => h hz, fun h _ => h⟩
  let P := Z ∪ Z₀ ∪ u.punctures
  have hP (z : u.Domain) : ∀ᶠ z' in 𝓝[≠] z, z' ∉ P :=
    nhdsNE_le_cofinite z P.finite_toSet.compl_mem_cofinite
  have hP' (z) (hz : z ∉ P) : z ∈ u.interior \ Z ∧ z ∉ Z₀ := by
    simp only [P, Finset.mem_union, not_or] at hz
    exact ⟨⟨hz.2, hz.1.1⟩, hz.1.2⟩
  have hint (q) (hq : q ∈ u.interior) :
      HasOrder (fun ζ => sectionRatio α J f s₀ s ((chartAt ℂ q).symm ζ)) (chartAt ℂ q q)
        ((if q ∈ Z then n q else 0) - if q ∈ Z₀ then zeroSign α f s₀ q else 0) := by
    have hq' := hI.mem_nhds hq
    obtain ⟨w, hw, hw0, ha⟩ : ∃ w : u.Domain → EuclideanSpace ℝ (Fin 3),
        (∀ᶠ z in 𝓝 q, ContinuousAt (fun z => (⟨f z, w z⟩ : TangentBundle (𝓡 3) M)) z ∧
          α (f z) (fun _ => w z) = 0) ∧ w q ≠ 0 ∧
        HasOrder (fun ζ => sectionRatio α J f w s ((chartAt ℂ q).symm ζ)) (chartAt ℂ q q)
          (if q ∈ Z then n q else 0) := by
      by_cases hqZ : q ∈ Z
      · obtain ⟨φ, hφ, hφk, hφc, ho⟩ := hn q hqZ
        have hfq : ∀ᶠ z in 𝓝 q, ContinuousAt f z := by
          filter_upwards [hq'] with z hz
          exact continuousAt_snd.comp (hsm.continuousOn.continuousAt (hI.mem_nhds hz))
        have hφ' := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1 (hφc.of_le (by simp))
        refine ⟨fun z => φ (f z), ?_, (hφ _ rfl).2, ?_⟩
        · filter_upwards [hfq, hfq.self_of_nhds.eventually (hφ'.and hφk)] with z hz h
          exact ⟨h.1.continuousAt.comp (f := f) hz, h.2⟩
        · rw [if_pos hqZ]
          exact ho.congr (.of_forall fun ζ => (frameCoord_eq ..).symm)
      · refine ⟨s, ?_, h0 q ⟨hq, hqZ⟩, ?_⟩
        · filter_upwards [(hI.sdiff Z.finite_toSet.isClosed).mem_nhds ⟨hq, hqZ⟩] with z hz
          exact ⟨hsc z hz, hker z hz.1⟩
        · rw [if_neg hqZ]
          exact hasOrder_sectionRatio_self hα hJ ((hP q).mono fun z hz =>
            ⟨hker z (hP' z hz).1.1, h0 z (hP' z hz).1⟩)
    have hb : HasOrder (fun ζ => sectionRatio α J f w s₀ ((chartAt ℂ q).symm ζ)) (chartAt ℂ q q)
        (if q ∈ Z₀ then zeroSign α f s₀ q else 0) := by
      have hs' : ∀ᶠ z in 𝓝 q, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3).tangent ∞
          (fun z => (⟨f z, s₀ z⟩ : TangentBundle (𝓡 3) M)) z := by
        filter_upwards [hq'] with z hz using hs₀c z hz
      by_cases hqZ : q ∈ Z₀
      · rw [if_pos hqZ]
        exact hasOrder_zeroSign hα hJ hw hw0 hs' (not_not.1 fun h => (hs₀0 q hq).2 h hqZ)
          (hsign q hqZ)
      · rw [if_neg hqZ]
        refine hasOrder_zero_of_ne (eventually_continuousAt_sectionRatio hα hJ hw hw0
          (hs'.mono fun _ h => h.continuousAt)) ?_
        rw [(chartAt ℂ q).left_inv (mem_chart_source ℂ q)]
        exact sectionRatio_ne_zero hα hJ hw.self_of_nhds.2 hw0 (hker₀ q hq) ((hs₀0 q hq).1 hqZ)
    have hne := (hP q).and (eventually_nhdsWithin_of_eventually_nhds hq')
    refine hasOrder_sectionRatio hα hJ ?_ ?_ ?_ ha hb
    · filter_upwards [nhdsWithin_le_nhds (hw.and (eventually_ne_zero hw.self_of_nhds.1 hw0))]
        with z hz using ⟨hz.1.2, hz.2⟩
    · filter_upwards [hP q] with z hz
      have h1 := hP' z hz
      exact ⟨(hs₀c z h1.1.1).continuousAt, hker₀ z h1.1.1, (hs₀0 z h1.1.1).1 h1.2⟩
    · filter_upwards [hP q] with z hz
      have h1 := hP' z hz
      exact ⟨hsc z h1.1, hker z h1.1.1, h0 z h1.1⟩
  have hF : ContinuousOn (sectionRatio α J f s₀ s) (P : Set u.Domain)ᶜ := fun z hz =>
    have h1 := hP' z hz
    (continuousAt_sectionRatio hα hJ (hs₀c z h1.1.1).continuousAt (hsc z h1.1) (hker₀ z h1.1.1)
      ((hs₀0 z h1.1.1).1 h1.2)).continuousWithinAt
  have hF0 (z) (hz : z ∉ P) : sectionRatio α J f s₀ s z ≠ 0 :=
    have h1 := hP' z hz
    sectionRatio_ne_zero hα hJ (hker₀ z h1.1.1) ((hs₀0 z h1.1.1).1 h1.2) (hker z h1.1.1)
      (h0 z h1.1)
  have h := sum_order_eq_zero hF hF0 (m := fun q => if q ∈ u.punctures then n q else
    (if q ∈ Z then n q else 0) - if q ∈ Z₀ then zeroSign α f s₀ q else 0) fun q hq => by
      by_cases hqp : q ∈ u.punctures
      · rw [if_pos hqp]
        refine (hp q hqp).congr ?_
        have hKq : Kᶜ ∈ 𝓝 q := hK.isClosed.isOpen_compl.mem_nhds fun h => hKi h hqp
        filter_upwards [(tendsto_chartAt_symm q).eventually
          ((hP q).and (nhdsWithin_le_nhds hKq))] with ζ hζ
        rw [frameCoord_eq]
        simp only [sectionRatio]
        rw [hψ _ ⟨(hP' _ hζ.1).1.1, hζ.2⟩]
      · rw [if_neg hqp]
        exact hint q hqp
  have hd : Disjoint (Z ∪ Z₀) u.punctures := Finset.disjoint_left.2 fun z hz hzp => by
    rcases Finset.mem_union.1 hz with h1 | h1
    · exact hZ h1 hzp
    · exact (hZ₀ ▸ Finset.mem_coe.2 h1 : z ∈ {z ∈ u.interior | s₀ z = 0}).1 hzp
  rw [Finset.sum_union hd, Finset.sum_congr rfl fun q hq => if_neg (Finset.disjoint_left.1 hd hq),
    Finset.sum_congr (g := n) rfl fun q hq => if_pos hq, Finset.sum_sub_distrib,
    Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.union_inter_cancel_left,
    Finset.union_inter_cancel_right] at h
  linarith

end EmbeddedContact
