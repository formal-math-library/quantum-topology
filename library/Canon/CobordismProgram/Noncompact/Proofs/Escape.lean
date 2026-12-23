import Canon.CobordismProgram.Noncompact.Proofs.Components
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Escaping upwards inside a gap

In a surface which meets its upper cuts, a point whose two times lie in gaps between intervals
lies, inside the open rectangle of these gaps, in a connected part of its member with last times
arbitrarily near the upper end of the gap: a path up to the upper cut leaves the closed rectangle
through its top or climbs along a side, and near each point of its sides the open part of the
member is connected.

## Main results

* `CobordismProgram.Noncompact.exists_preconnected_over`: open parts of a member near their sides.
* `CobordismProgram.Noncompact.IsUpper.exists_escape`
-/

open Set Filter Canon Canon.Bordism
open scoped Topology

noncomputable section

namespace CobordismProgram.Noncompact

/-- The part of a connected path before it first meets a closed set. -/
theorem exists_exit {α : Type*} [TopologicalSpace α] {X S : Set α} {x y : α} (h : JoinedIn X x y)
    (hS : IsClosed S) (hy : y ∈ S) (hx : x ∉ S) :
    ∃ (w : α) (P : Set α), IsPreconnected P ∧ x ∈ P ∧ w ∈ P ∧ w ∈ S ∧
      P ⊆ X ∩ closure Sᶜ := by
  let γ := h.somePath
  let f : ℝ → α := γ.extend
  have hf : Continuous f := γ.continuous_extend
  have hX : ∀ r, f r ∈ X := fun r ↦ by
    obtain ⟨θ, hθ⟩ : f r ∈ range γ := γ.extend_range ▸ mem_range_self r
    exact hθ ▸ h.somePath_mem θ
  obtain ⟨r, ⟨hr01, hrS⟩, hmin⟩ :=
    (isCompact_Icc.inter_right (hS.preimage hf)).exists_isMinOn (f := id)
      ⟨1, right_mem_Icc.2 zero_le_one, show f 1 ∈ S by simpa [f] using hy⟩ continuousOn_id
  have hlt : ∀ u ∈ Ico 0 r, f u ∉ S := fun u hu huS ↦
    hu.2.not_ge (hmin ⟨⟨hu.1, hu.2.le.trans hr01.2⟩, huS⟩)
  have hr0 : 0 < r := hr01.1.lt_of_ne fun h0 ↦ hx (by
    have hfx : f r ∈ S := hrS
    rwa [← h0, show f 0 = x from γ.extend_zero] at hfx)
  refine ⟨f r, f '' Icc 0 r, isPreconnected_Icc.image f hf.continuousOn,
    ⟨0, left_mem_Icc.2 hr0.le, γ.extend_zero⟩, ⟨r, right_mem_Icc.2 hr0.le, rfl⟩, hrS, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have hsub : f '' Ico 0 r ⊆ Sᶜ := image_subset_iff.2 fun v hv ↦ hlt v hv
  refine ⟨hX u, closure_mono hsub (image_closure_subset_closure_image hf ⟨u, ?_, rfl⟩)⟩
  rw [closure_Ico hr0.ne]
  exact hu

variable {n l : ℕ} {k : Fin n → ℕ} {I : IntervalGrid k l} {M : Set (Point n l)}

/-- Near a point where some times are coordinates to first order, the part of the member over a
convex set of these times is connected and, if the point is in its closure, there. -/
theorem exists_preconnected_over (hM : IsBordismFamily I M) {s : TopologicalSimplex l}
    {w : Ambient n} (hw : w ∈ fibre M s) {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] (τ : (Fin n → ℝ) →L[ℝ] G)
    (hτ : ∀ g, ∃ v ∈ verticalTangent M (w, s), τ v.2 = g) {Ω : Set G} (hΩ : Convex ℝ Ω)
    (hcl : τ w.2 ∈ closure Ω) {V : Set (Ambient n)} (hV : V ∈ 𝓝 w) :
    ∃ W ∈ 𝓝 w, ∃ P, IsPreconnected P ∧ P.Nonempty ∧ P ⊆ fibre M s ∩ V ∩ {u | τ u.2 ∈ Ω} ∧
      fibre M s ∩ W ∩ {u | τ u.2 ∈ Ω} ⊆ P := by
  obtain ⟨N, hN, hfam⟩ := hM.exists_chart
  set e := projLinear n N w
  have hincl : ∀ u ∈ fibre M s, inclPoint N (projLinear n N u, s) = (u, s) := fun u hu ↦
    inclPoint_projLinear (p := (u, s)) (hN _ hu)
  have heS : (e, s) ∈ inclPoint N ⁻¹' M := show inclPoint N (e, s) ∈ M from (hincl w hw).symm ▸ hw
  let τ' : ((Fin N → ℝ) × (Fin n → ℝ)) →L[ℝ] G := τ.comp (ContinuousLinearMap.snd ℝ _ _)
  have hτ' : ∀ g, ∃ v ∈ Submodule.span ℝ
      (tangentConeAt ℝ {v | (v, s) ∈ inclPoint N ⁻¹' M} e), τ' v = g := fun g ↦ by
    obtain ⟨v, hv, hvg⟩ := hτ g
    rw [← hincl w hw, verticalTangent_inclPoint hN] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    exact ⟨u, hu, hvg⟩
  obtain ⟨T, π, O, W₀, σ, -, hπ, hπτ, hO, hW₀, hwW₀, hσ, hval, huniq⟩ :=
    hfam.exists_graph_preserving_map heS τ' hτ'
  obtain ⟨heO, hσe⟩ := huniq _ hwW₀ heS
  let f : T → Ambient n := fun z ↦ inclLinear n N (σ (z, s))
  have hfe : f (π e) = w := by
    show inclLinear n N (σ (π e, s)) = w
    rw [hσe]
    have h := congrArg Prod.fst (hincl w hw)
    rwa [inclPoint_eq] at h
  have hfc : ContinuousOn f {z | (z, s) ∈ O} :=
    (inclLinear n N).continuous.comp_continuousOn
      (hσ.continuousOn.comp (Continuous.prodMk_left s).continuousOn fun _ h ↦ h)
  have hOs : IsOpen {z : T | (z, s) ∈ O} := hO.preimage (Continuous.prodMk_left s)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (hOs.mem_nhds heO)
    ((hfc.continuousAt (hOs.mem_nhds heO)).preimage_mem_nhds (by rwa [hfe])))
  let B : Set T := Metric.ball (π e) ε ∩ {z | τ' (z : (Fin N → ℝ) × (Fin n → ℝ)) ∈ Ω}
  have hBsub : ∀ z ∈ B, f z ∈ fibre M s ∩ V ∩ {u | τ u.2 ∈ Ω} := by
    intro z hz
    obtain ⟨hzO, hzV⟩ := hball hz.1
    obtain ⟨hzS, hzπ⟩ := hval _ hzO
    refine ⟨⟨?_, hzV⟩, ?_⟩
    · have hmem : inclPoint N (σ (z, s), s) ∈ M := hzS
      rwa [inclPoint_eq] at hmem
    · have h' : τ' (σ (z, s)) = τ' (z : (Fin N → ℝ) × (Fin n → ℝ)) := by
        rw [← hπτ (σ (z, s)), hzπ]
      show τ' (σ (z, s)) ∈ Ω
      rw [h']
      exact hz.2
  refine ⟨{u | (projLinear n N u, s) ∈ W₀ ∧ π (projLinear n N u) ∈ Metric.ball (π e) ε}, ?_,
    f '' B, ?_, ?_, image_subset_iff.2 hBsub, ?_⟩
  · refine ((hW₀.preimage ((projLinear n N).continuous.prodMk continuous_const)).inter
      (Metric.isOpen_ball.preimage (π.continuous.comp (projLinear n N).continuous))).mem_nhds
        ⟨hwW₀, Metric.mem_ball_self hε⟩
  · exact ((convex_ball _ _).inter (hΩ.linear_preimage (τ'.comp T.subtypeL).toLinearMap)
      ).isPreconnected.image f (hfc.mono fun z hz ↦ (hball hz.1).1)
  · have hsurj : Function.Surjective (τ'.comp T.subtypeL).toLinearMap := fun g ↦ by
      obtain ⟨v, -, hv⟩ := hτ' g
      exact ⟨π v, (hπτ v).trans hv⟩
    have hopen := LinearMap.isOpenMap_of_finiteDimensional _ hsurj
    obtain ⟨g, ⟨z, hz, rfl⟩, hg⟩ := mem_closure_iff.1 hcl _ (hopen _ Metric.isOpen_ball)
      ⟨π e, Metric.mem_ball_self hε, hπτ e⟩
    exact ⟨f z, z, ⟨hz, hg⟩, rfl⟩
  · rintro u ⟨⟨hu, huW, huB⟩, huΩ⟩
    refine ⟨π (projLinear n N u), ⟨huB, ?_⟩, ?_⟩
    · show τ' (π (projLinear n N u) : (Fin N → ℝ) × (Fin n → ℝ)) ∈ Ω
      rw [hπτ]
      exact huΩ
    · show inclLinear n N (σ (π (projLinear n N u), s)) = u
      rw [(huniq _ huW (show inclPoint N (projLinear n N u, s) ∈ M from
        (hincl u hu).symm ▸ hu)).2]
      have h := congrArg Prod.fst (hincl u hu)
      rwa [inclPoint_eq] at h

variable {m : ℕ}

/-- **Escaping upwards.** In a family meeting its upper cuts a point with both times in gaps lies
in a connected part of its member inside the open gaps with last times arbitrarily near the top. -/
theorem IsUpper.exists_escape {k : Fin 2 → ℕ} {σ : BordismFamily 2 m k l} (h : IsUpper σ)
    {p : Point 2 l} (hp : p ∈ σ.total) {i i' : Fin (k 0 + 1)} {j j' : Fin (k 1 + 1)}
    (h0 : p.1.2 0 ∈ Ioo ((σ.intervals 0).hi i' p.2) ((σ.intervals 0).lo i p.2))
    (h1 : p.1.2 1 ∈ Ioo ((σ.intervals 1).hi j' p.2) ((σ.intervals 1).lo j p.2)) :
    ∃ C, IsPreconnected C ∧ p.1 ∈ C ∧
      C ⊆ fibre σ.total p.2 ∩
        {e | e.2 0 ∈ Ioo ((σ.intervals 0).hi i' p.2) ((σ.intervals 0).lo i p.2) ∧
          e.2 1 ∈ Ioo ((σ.intervals 1).hi j' p.2) ((σ.intervals 1).lo j p.2)} ∧
      ∀ d < (σ.intervals 1).lo j p.2, ∃ e ∈ C, d < e.2 1 := by
  obtain ⟨β, hβ⟩ := mem_iUnion.1 hp
  obtain ⟨x, s⟩ := p
  set bound : Fin 2 → Set ℝ := ![Ioo ((σ.intervals 0).hi i' s) ((σ.intervals 0).lo i s),
    Ioo ((σ.intervals 1).hi j' s) ((σ.intervals 1).lo j s)]
  set gap : Set (Ambient 2) := {e | e.2 0 ∈ bound 0 ∧ e.2 1 ∈ bound 1}
  have hgap : IsOpen gap := IsOpen.inter (s := {e : Ambient 2 | e.2 0 ∈ bound 0})
    (isOpen_Ioo.preimage (by fun_prop)) (isOpen_Ioo.preimage (by fun_prop))
  have hxgap : x ∈ gap := ⟨h0, h1⟩
  set C := connectedComponentIn (fibre (σ.part β) s ∩ gap) x
  have hxC : x ∈ C := mem_connectedComponentIn ⟨hβ, hxgap⟩
  refine ⟨C, isPreconnected_connectedComponentIn, hxC, (connectedComponentIn_subset _ _).trans
    (inter_subset_inter_left _ fun e he ↦ mem_iUnion.2 ⟨β, he⟩), fun d hd ↦ ?_⟩
  rcases lt_or_ge d (x.2 1) with hdx | hxd
  · exact ⟨x, hxC, hdx⟩
  obtain ⟨d', hdd', hd'⟩ := exists_between (α := ℝ) hd
  have hii : i' ≤ i := le_of_not_gt fun hlt ↦ by
    have := (σ.intervals 0).monotone_lo s hlt.le
    linarith [(σ.intervals 0).lo_lt_hi i' s, h0.1, h0.2]
  have hjj : j' ≤ j := le_of_not_gt fun hlt ↦ by
    have := (σ.intervals 1).monotone_lo s hlt.le
    linarith [(σ.intervals 1).lo_lt_hi j' s, h1.1, h1.2]
  let lo : ∀ a, Fin (k a + 1) := Fin.cons i' (Fin.cons j' finZeroElim)
  let hi : ∀ a, Fin (k a + 1) := Fin.cons i (Fin.cons j finZeroElim)
  have hcell : ∀ a, lo a ≤ hi a := fun a ↦ by fin_cases a <;> [exact hii; exact hjj]
  have hxcell : x ∈ cell σ β s lo hi := ⟨hβ, fun a ↦ by
    fin_cases a
    · exact ⟨((σ.intervals 0).lo_lt_hi i' s).trans h0.1,
        h0.2.trans ((σ.intervals 0).lo_lt_hi i s)⟩
    · exact ⟨((σ.intervals 1).lo_lt_hi j' s).trans h1.1,
        h1.2.trans ((σ.intervals 1).lo_lt_hi j s)⟩⟩
  obtain ⟨y, hy, hyL⟩ := h β s lo hi hcell x hxcell
  have hyL' : (σ.intervals 1).lo j s ≤ y.2 1 := hyL
  have hj := joinedIn_above (joinedIn_cell hxcell hy) (a := (σ.intervals 1).hi j' s)
    ((σ.intervals 1).lo_lt_hi j' s) le_rfl h1.1.le ((h1.1.trans h1.2).le.trans hyL')
  have hc : ∀ a : Fin 2, Continuous fun e : Ambient 2 ↦ e.2 a := fun a ↦ by fun_prop
  set L₀ := (σ.intervals 0).lo i s
  set H₀ := (σ.intervals 0).hi i' s
  obtain ⟨w₁, P₁, hP₁, hxP₁, hw₁P, hw₁, hP₁sub⟩ := exists_exit hj
    (S := {e : Ambient 2 | d' ≤ e.2 1} ∪ ({e | e.2 0 ≤ H₀} ∪ {e | L₀ ≤ e.2 0}))
    ((isClosed_le continuous_const (by fun_prop)).union
      ((isClosed_le (by fun_prop) continuous_const).union
        (isClosed_le continuous_const (by fun_prop))))
    (Or.inl (hd'.le.trans hyL')) (by
      rintro (hS | hS | hS)
      · exact absurd hS (not_le.2 (hxd.trans_lt hdd'))
      · exact absurd hS (not_le.2 h0.1)
      · exact absurd hS (not_le.2 h0.2))
  have hclosure : closure ({e : Ambient 2 | d' ≤ e.2 1} ∪ ({e | e.2 0 ≤ H₀} ∪ {e | L₀ ≤ e.2 0}))ᶜ
      ⊆ {e | e.2 0 ∈ Icc H₀ L₀ ∧ e.2 1 ≤ d'} := by
    refine closure_minimal (fun e he ↦ ?_) ?_
    · simp only [mem_compl_iff, mem_union, mem_ofPred_eq, not_or, not_le] at he
      exact ⟨⟨he.2.1.le, he.2.2.le⟩, he.1.le⟩
    · exact IsClosed.inter (s₁ := {e : Ambient 2 | e.2 0 ∈ Icc H₀ L₀})
        (isClosed_Icc.preimage (hc 0)) (isClosed_le (hc 1) continuous_const)
  set D : Set (Ambient 2) := fibre (σ.part β) s ∩
    {e | e.2 0 ∈ Icc H₀ L₀ ∧ e.2 1 ∈ Icc ((σ.intervals 1).hi j' s) d'}
  have hP₁D : P₁ ⊆ D := fun e he ↦ ⟨(hP₁sub he).1.1.1,
    (hclosure (hP₁sub he).2).1, (hP₁sub he).1.2, (hclosure (hP₁sub he).2).2⟩
  obtain ⟨Z, w, hZ, hxZ, hwZ, hwd, hZD⟩ :
      ∃ Z w, IsPreconnected Z ∧ x ∈ Z ∧ w ∈ Z ∧ d' ≤ w.2 1 ∧ Z ⊆ D := by
    rcases le_or_gt d' (w₁.2 1) with hle | hlt
    · exact ⟨P₁, w₁, hP₁, hxP₁, hw₁P, hle, hP₁D⟩
    obtain ⟨r, hr⟩ :
        ∃ r, w₁.2 0 ∈ Icc ((σ.intervals 0).lo r s) ((σ.intervals 0).hi r s) := by
      rcases hw₁ with hw | hw | hw
      · exact absurd hw (not_le.2 hlt)
      · exact ⟨i', ((hP₁sub hw₁P).1.1.2 0).1.le, hw⟩
      · exact ⟨i, hw, ((hP₁sub hw₁P).1.1.2 0).2.le⟩
    have hw₁C := (hP₁sub hw₁P).1.1
    obtain ⟨G, -, hG⟩ := exists_pushAbove (β := β) (lo := lo) (hi := hi) (p := w₁.2 0)
      (q := w₁.2 0) (b := w₁.2 1) (a := d') isClosed_univ (hw₁C.2 0).1 (hw₁C.2 0).2
      (hw₁C.2 1).1 (hd'.trans ((σ.intervals 1).lo_lt_hi _ _)) (fun u hu hu0 _ g ↦ by
        have hu' : u.2 0 = w₁.2 0 := le_antisymm hu0.2 hu0.1
        obtain ⟨v, hv, hvg⟩ := (σ.isBordismFamily β).submersive (u, s) hu.1 0 r
          (show u.2 0 ∈ _ by rw [hu']; exact hr) g
        exact ⟨v, hv, fun _ ↦ hvg 0 le_rfl, hvg 1 (by decide)⟩)
      one_pos fun _ _ hn ↦ absurd trivial hn
    obtain ⟨-, hGd, hGj, -⟩ := hG w₁ ⟨hw₁C, ⟨le_rfl, le_rfl⟩, le_rfl⟩
    obtain ⟨w, P₂, hP₂, hw₁P₂, hwP₂, hwS, hP₂sub⟩ := exists_exit hGj
      (S := {e : Ambient 2 | d' ≤ e.2 1}) (isClosed_le continuous_const (by fun_prop)) hGd
      (not_le.2 hlt)
    refine ⟨P₁ ∪ P₂, w, hP₁.union w₁ hw₁P hw₁P₂ hP₂, Or.inl hxP₁, Or.inr hwP₂, hwS,
      union_subset hP₁D fun e he ↦ ?_⟩
    obtain ⟨⟨hC, ht0, ht1⟩, hcl⟩ := hP₂sub he
    refine ⟨hC.1, ?_, (hP₁D hw₁P).2.2.1.trans ht1, ?_⟩
    · rw [le_antisymm ht0.2 ht0.1]
      exact (hP₁D hw₁P).2.1
    · have hsub : closure {e : Ambient 2 | d' ≤ e.2 1}ᶜ ⊆ {e | e.2 1 ≤ d'} :=
        closure_minimal (fun e (he : ¬ d' ≤ e.2 1) ↦ (not_le.1 he).le)
          (isClosed_le (by fun_prop) continuous_const)
      exact hsub hcl
  have hlocal : ∀ u ∈ D, ∀ V ∈ 𝓝 u, ∃ W ∈ 𝓝 u, ∃ P, IsPreconnected P ∧ P.Nonempty ∧
      P ⊆ fibre (σ.part β) s ∩ gap ∩ V ∧ fibre (σ.part β) s ∩ gap ∩ W ⊆ P := by
    intro u hu V hV
    have hclI : ∀ a, u.2 a ∈ closure (bound a) := fun a ↦ by
      fin_cases a
      · show u.2 0 ∈ closure (Ioo H₀ L₀)
        rw [closure_Ioo (h0.1.trans h0.2).ne]
        exact hu.2.1
      · show u.2 1 ∈ closure (Ioo ((σ.intervals 1).hi j' s) ((σ.intervals 1).lo j s))
        rw [closure_Ioo (h1.1.trans h1.2).ne]
        exact ⟨hu.2.2.1, hu.2.2.2.trans hd'.le⟩
    let edge : Fin 2 → Prop := fun a ↦ u.2 a ∉ bound a
    classical
    let τ : (Fin 2 → ℝ) →L[ℝ] ({a // edge a} → ℝ) :=
      ContinuousLinearMap.pi fun a ↦ ContinuousLinearMap.proj a.1
    have hτ : ∀ g, ∃ v ∈ verticalTangent (σ.part β) (u, s), τ v.2 = g := by
      intro g
      let g' : Fin 2 → ℝ := fun a ↦ if ha : edge a then g ⟨a, ha⟩ else 0
      have hg' : ∀ a : {a // edge a}, g' a.1 = g a := fun a ↦ dif_pos a.2
      by_cases e0 : edge 0
      · obtain ⟨r, hr⟩ : ∃ r, u.2 0 ∈ Icc ((σ.intervals 0).lo r s) ((σ.intervals 0).hi r s) := by
          rcases eq_or_lt_of_le hu.2.1.1 with he | he
          · exact ⟨i', he ▸ ⟨((σ.intervals 0).lo_lt_hi i' s).le, le_rfl⟩⟩
          · rcases eq_or_lt_of_le hu.2.1.2 with he' | he'
            · exact ⟨i, he' ▸ ⟨le_rfl, ((σ.intervals 0).lo_lt_hi i s).le⟩⟩
            · exact absurd ⟨he, he'⟩ e0
        obtain ⟨v, hv, hvg⟩ := (σ.isBordismFamily β).submersive (u, s) hu.1 0 r hr g'
        exact ⟨v, hv, funext fun a ↦ (hvg a.1 (Fin.zero_le _)).trans (hg' a)⟩
      by_cases e1 : edge 1
      · have he : (σ.intervals 1).hi j' s = u.2 1 := (eq_or_lt_of_le hu.2.2.1).resolve_right
          fun he ↦ e1 ⟨he, hu.2.2.2.trans_lt hd'⟩
        obtain ⟨v, hv, hvg⟩ := (σ.isBordismFamily β).submersive (u, s) hu.1 1 j'
          (show u.2 1 ∈ _ from he ▸ ⟨((σ.intervals 1).lo_lt_hi j' s).le, le_rfl⟩) g'
        refine ⟨v, hv, funext fun ⟨a, ha⟩ ↦ ?_⟩
        fin_cases a
        · exact absurd ha e0
        · exact (hvg 1 le_rfl).trans (hg' ⟨1, ha⟩)
      · exact ⟨0, zero_mem _, funext fun ⟨a, ha⟩ ↦ by
          fin_cases a <;> [exact absurd ha e0; exact absurd ha e1]⟩
    let Ω : Set ({a // edge a} → ℝ) := univ.pi fun a ↦ bound a.1
    have hinner : {e : Ambient 2 | ∀ a, ¬ edge a → e.2 a ∈ bound a} ∈ 𝓝 u := by
      refine eventually_all.2 fun a ↦ ?_
      by_cases ha : edge a
      · exact Eventually.of_forall fun _ h' ↦ absurd ha h'
      · have ho : IsOpen {e : Ambient 2 | e.2 a ∈ bound a} := by
          fin_cases a <;> exact isOpen_Ioo.preimage (by fun_prop)
        exact (ho.eventually_mem (not_not.1 ha)).mono fun _ he _ ↦ he
    obtain ⟨W, hW, P, hP, hPne, hPsub, hPsup⟩ := exists_preconnected_over
      (σ.isBordismFamily β) hu.1 τ hτ (Ω := Ω)
      (convex_pi fun a _ ↦ by
        obtain ⟨a, -⟩ := a
        fin_cases a <;> exact convex_Ioo _ _)
      (by rw [closure_pi_set]; exact fun a _ ↦ hclI a.1) (inter_mem hV hinner)
    refine ⟨W, hW, P, hP, hPne, fun e he ↦ ⟨⟨(hPsub he).1.1, ?_⟩, (hPsub he).1.2.1⟩,
      fun e he ↦ hPsup ⟨⟨he.1.1, he.2⟩, fun a _ ↦ ?_⟩⟩
    · have hb : ∀ a, e.2 a ∈ bound a := fun a ↦ by
        by_cases ha : edge a
        · exact (hPsub he).2 ⟨a, ha⟩ trivial
        · exact (hPsub he).1.2.2 a ha
      exact ⟨hb 0, hb 1⟩
    · obtain ⟨a, -⟩ := a
      fin_cases a <;> [exact he.1.2.1; exact he.1.2.2]
  let good : Ambient 2 → Prop := fun u ↦
    ∀ᶠ e in 𝓝 u, e ∈ fibre (σ.part β) s ∩ gap → e ∈ C
  have hinC : ∀ P, IsPreconnected P → P ⊆ fibre (σ.part β) s ∩ gap → ∀ e ∈ P, e ∈ C → P ⊆ C :=
    fun P hP hPsub e he heC ↦ (hP.subset_connectedComponentIn he hPsub).trans
      (connectedComponentIn_eq heC).symm.subset
  have hkey : ∀ a ∈ Z, ∃ W' ∈ 𝓝 a, ∀ b ∈ Z, b ∈ W' → (good b ↔ good a) := by
    intro a ha
    obtain ⟨W, hW, P, hP, -, hPsub, hPsup⟩ := hlocal a (hZD ha) univ univ_mem
    obtain ⟨W', hW'W, hW', haW'⟩ := mem_nhds_iff.1 hW
    have key : ∀ b ∈ Z, b ∈ W' → (good b ↔ P ⊆ C) := fun b hb hbW ↦ by
      constructor
      · intro hgb
        obtain ⟨-, -, Q, -, ⟨e, he⟩, hQsub, -⟩ :=
          hlocal b (hZD hb) _ (inter_mem hgb (hW'.mem_nhds hbW))
        obtain ⟨heMg, heC, heW⟩ := hQsub he
        exact hinC P hP (hPsub.trans inter_subset_left) e (hPsup ⟨heMg, hW'W heW⟩) (heC heMg)
      · exact fun hPC ↦ (hW'.eventually_mem hbW).mono fun e he heMg ↦
          hPC (hPsup ⟨heMg, hW'W he⟩)
    exact ⟨W', hW'.mem_nhds haW', fun b hb hbW ↦ (key b hb hbW).trans (key a ha haW').symm⟩
  have hgx : good x := by
    obtain ⟨W, hW, P, hP, -, hPsub, hPsup⟩ := hlocal x (hZD hxZ) univ univ_mem
    have hPC := hinC P hP (hPsub.trans inter_subset_left) x
      (hPsup ⟨⟨hβ, hxgap⟩, mem_of_mem_nhds hW⟩) hxC
    filter_upwards [hW] with e he heMg using hPC (hPsup ⟨heMg, he⟩)
  have hgw : good w := by
    refine (hZ.induction₂ (fun a b ↦ good a ↔ good b) (fun a ha ↦ ?_)
      (fun _ _ _ _ _ _ ↦ Iff.trans) (fun _ _ _ _ ↦ Iff.symm) hxZ hwZ).1 hgx
    obtain ⟨W', hW', hiff⟩ := hkey a ha
    filter_upwards [nhdsWithin_le_nhds hW', self_mem_nhdsWithin] with b hbW hb
    exact (hiff b hb hbW).symm
  obtain ⟨-, -, Q, -, ⟨e, he⟩, hQsub, -⟩ := hlocal w (hZD hwZ) _
    (inter_mem hgw ((isOpen_lt continuous_const (hc 1)).mem_nhds (hdd'.trans_le hwd)))
  obtain ⟨heMg, heC, hed⟩ := hQsub he
  exact ⟨e, heC heMg, hed⟩

end CobordismProgram.Noncompact
