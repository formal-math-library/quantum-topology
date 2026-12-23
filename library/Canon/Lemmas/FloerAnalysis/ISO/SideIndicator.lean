/-
Multi-periodic domains on an open set in which every cut has an indicator of its side.
-/
import Canon.Lemmas.FloerAnalysis.ISO.MultiLift

/-!
# Domains as combinations of indicators

On a connected open set let every cut of non-zero coefficient have an indicator of one of its
sides, as a circle in a disc has the indicator of its inside and a graph in a band that of the
part below it.  A lifted
domain is there a constant plus an integral combination of these indicators, and a coefficient
vanishes with that of the cut.  So its values are read off the shape of the curves alone.

## Main results

* `FloerAnalysis.Isotopy.exists_eq_sum_indicator`: the form of a domain on such an open set.
-/

open Set Filter Topology

namespace FloerAnalysis.Isotopy

variable {X : Type*} [TopologicalSpace X]

/-- The function `g` is the indicator of one side of `C` in `T`: zero or one and continuous off
`C`, with both values arbitrarily near every point of `C` in `T`. -/
structure IsSideIndicator (T C : Set X) (g : X → ℤ) : Prop where
  continuousOn : ContinuousOn g (T \ C)
  eq_zero_or_one : ∀ x ∈ T \ C, g x = 0 ∨ g x = 1
  mem_closure_one : ∀ p ∈ C ∩ T, p ∈ closure {x ∈ T \ C | g x = 1}
  mem_closure_zero : ∀ p ∈ C ∩ T, p ∈ closure {x ∈ T \ C | g x = 0}

/-- A function that is zero is the indicator of a side of every set missing `T`. -/
theorem isSideIndicator_zero {T C : Set X} (h : Disjoint C T) :
    IsSideIndicator T C fun _ => 0 :=
  ⟨continuousOn_const, fun _ _ => Or.inl rfl, fun _ hp => absurd hp.2 (disjoint_left.1 h hp.1),
    fun _ hp => absurd hp.2 (disjoint_left.1 h hp.1)⟩

/-- **The orientation of a cut by an indicator.**  With one sign the cut function plus the
indicator extends continuously over the part of the cut in `T`. -/
theorem IsSideIndicator.exists_sign {T C : Set X} {g : X → ℤ} {c : X → ℝ}
    (h : IsSideIndicator T C g) (hT : IsOpen T) (hc : IsCutFunction C c)
    (hconn : IsPreconnected (C ∩ T)) :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∀ p ∈ C ∩ T, ∃ (U : Set X) (E : X → ℝ), IsOpen U ∧ p ∈ U ∧
      ContinuousOn E U ∧ ∀ x ∈ U, x ∉ C → c x + σ * g x = E x := by
  set P : ℤ → X → Prop := fun σ p => ∃ (U : Set X) (E : X → ℝ), IsOpen U ∧ p ∈ U ∧
    ContinuousOn E U ∧ ∀ x ∈ U, x ∉ C → c x + σ * g x = E x with hP
  have hlocal : ∀ p ∈ C ∩ T, ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ P σ p := by
    intro p hp
    obtain ⟨U, Up, Um, G, hU, hpU, hUT, -, -, hcp, hcm, hd, hun, -, -, hG, hgp, hgm⟩ :=
      hc.sides p hp.1 T (hT.mem_nhds hp.2)
    have hmUm : ∀ x ∈ Um, G x = c x := fun x hx =>
      hgm x ⟨(hun.subset (Or.inr hx)).1, fun h' => disjoint_left.1 hd h' hx⟩
    have hsub : ∀ V, (V = Up ∨ V = Um) → V ⊆ T \ C := by
      rintro V (rfl | rfl) x hx
      · exact ⟨hUT (hun.subset (Or.inl hx)).1, (hun.subset (Or.inl hx)).2⟩
      · exact ⟨hUT (hun.subset (Or.inr hx)).1, (hun.subset (Or.inr hx)).2⟩
    obtain ⟨y, hyU, hy, hy1⟩ :=
      mem_closure_iff_nhds.1 (h.mem_closure_one p hp) _ (hU.mem_nhds hpU)
    obtain ⟨z, hzU, hz, hz0⟩ :=
      mem_closure_iff_nhds.1 (h.mem_closure_zero p hp) _ (hU.mem_nhds hpU)
    have hconst : ∀ V, IsPreconnected V → V ⊆ T \ C → ∀ u ∈ V, ∀ v ∈ V, g u = g v :=
      fun V hV hVs u hu v hv => hV.constant (h.continuousOn.mono hVs) hu hv
    have hcp' := hconst Up hcp (hsub _ (Or.inl rfl))
    have hcm' := hconst Um hcm (hsub _ (Or.inr rfl))
    have hsep : ∀ V, (V = Up ∨ V = Um) → y ∈ V → z ∈ V → False := by
      intro V hV hyV hzV
      have h2 := hy1.symm.trans ((hconst V (by rcases hV with rfl | rfl <;> assumption) (hsub V hV)
        y hyV z hzV).trans hz0)
      simp at h2
    rcases hun.symm.subset (show y ∈ U \ C from ⟨hyU, hy.2⟩) with hyp | hym
    · rcases hun.symm.subset (show z ∈ U \ C from ⟨hzU, hz.2⟩) with hzp | hzm
      · exact (hsep Up (Or.inl rfl) hyp hzp).elim
      refine ⟨1, Or.inl rfl, U, G, hU, hpU, hG, fun x hx hxC => ?_⟩
      rcases hun.symm.subset (show x ∈ U \ C from ⟨hx, hxC⟩) with hxp | hxm
      · rw [hgp x hxp, hcp' x hxp y hyp, hy1]; push_cast; ring
      · rw [hmUm x hxm, hcm' x hxm z hzm, hz0]; push_cast; ring
    · rcases hun.symm.subset (show z ∈ U \ C from ⟨hzU, hz.2⟩) with hzp | hzm
      swap
      · exact (hsep Um (Or.inr rfl) hym hzm).elim
      refine ⟨-1, Or.inr rfl, U, fun x => G x - 1, hU, hpU, hG.sub continuousOn_const,
        fun x hx hxC => ?_⟩
      rcases hun.symm.subset (show x ∈ U \ C from ⟨hx, hxC⟩) with hxp | hxm
      · show _ = G x - 1
        rw [hgp x hxp, hcp' x hxp z hzp, hz0]; push_cast; ring
      · show _ = G x - 1
        rw [hmUm x hxm, hcm' x hxm y hym, hy1]; push_cast; ring
  have huniq : ∀ p ∈ C ∩ T, ∀ σ σ', P σ p → P σ' p → σ = σ' := by
    rintro p hp σ σ' ⟨U, E, hU, hpU, hE, hE1⟩ ⟨U', E', hU', hpU', hE', hE1'⟩
    have hlim : ∀ e : ℤ, p ∈ closure {x ∈ T \ C | g x = e} →
        ((σ - σ') * e : ℝ) = E p - E' p := by
      intro e he
      set V := {x ∈ T \ C | g x = e}
      have : (𝓝[V] p).NeBot := mem_closure_iff_nhdsWithin_neBot.1 he
      refine tendsto_nhds_unique (f := fun x => E x - E' x) (l := 𝓝[V] p) ?_
        (((hE.continuousAt (hU.mem_nhds hpU)).sub
          (hE'.continuousAt (hU'.mem_nhds hpU'))).tendsto.mono_left nhdsWithin_le_nhds)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hU.mem_nhds hpU),
        nhdsWithin_le_nhds (hU'.mem_nhds hpU')] with x hx hxU hxU'
      rw [← hE1 x hxU hx.1.2, ← hE1' x hxU' hx.1.2, hx.2]
      ring
    have h1 := hlim 1 (h.mem_closure_one p hp)
    have h0 := hlim 0 (h.mem_closure_zero p hp)
    push_cast at h1 h0
    have : (σ : ℝ) = σ' := by linarith
    exact_mod_cast this
  rcases (C ∩ T).eq_empty_or_nonempty with he | ⟨p₀, hp₀⟩
  · exact ⟨1, Or.inl rfl, fun p hp => absurd hp (he.symm ▸ notMem_empty p)⟩
  choose s hs1 hs using hlocal
  classical
  set τ : X → ℤ := fun p => if hp : p ∈ C ∩ T then s p hp else 0 with hτ
  refine ⟨s p₀ hp₀, hs1 p₀ hp₀, fun p hp => ?_⟩
  have hconst : τ p = τ p₀ := hconn.constant (fun q hq => ?_) hp hp₀
  · simp only [hτ, dif_pos hp, dif_pos hp₀] at hconst
    exact hconst ▸ hs p hp
  · refine (continuousWithinAt_const (b := τ q)).congr_of_eventuallyEq ?_ rfl
    obtain ⟨U, E, hU, hqU, hE, hE1⟩ := hs q hq
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hU.mem_nhds hqU)] with y hy hyU
    simp only [hτ, dif_pos hy, dif_pos hq]
    exact huniq y hy _ _ (hs y hy) ⟨U, E, hU, hyU, hE, hE1⟩

variable {κ ι : Type*} [Fintype κ] [Fintype ι] {F : κ → CutFamily X ι}

/-- **Domains on an open set with indicators.**  A lifted domain is on a connected open set with
indicators of the sides of all the cuts of non-zero coefficient a constant plus a combination of
them, with coefficients
that vanish with those of the cuts. -/
theorem exists_eq_sum_indicator {φ : X → ℤ} {N : κ → ι → ℤ} {L : C(X, ℝ)}
    (hL : ∀ x ∉ ⋃ a, (F a).union, L x = φ x + ∑ a, (F a).combo (N a) x) {T : Set X}
    (hT : IsOpen T) (hconn : IsPreconnected T) {g : κ → ι → X → ℤ}
    (hg : ∀ a i, N a i ≠ 0 → IsSideIndicator T ((F a).curve i) (g a i))
    (hcurve : ∀ a i, N a i ≠ 0 → IsPreconnected ((F a).curve i ∩ T)) :
    ∃ (n : κ → ι → ℤ) (e : ℤ), (∀ a i, n a i = 0 ↔ N a i = 0) ∧
      ∀ x ∈ T, x ∉ ⋃ a, (F a).union → φ x = e + ∑ a, ∑ i, n a i * g a i x := by
  classical
  have hsign : ∀ a i, ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ (N a i ≠ 0 → ∀ p ∈ (F a).curve i ∩ T,
      ∃ (U : Set X) (E : X → ℝ), IsOpen U ∧ p ∈ U ∧ ContinuousOn E U ∧
        ∀ x ∈ U, x ∉ (F a).curve i → (F a).cut i x + σ * g a i x = E x) := fun a i => by
    by_cases h : N a i = 0
    · exact ⟨1, Or.inl rfl, fun h' => absurd h h'⟩
    · obtain ⟨σ, h1, h2⟩ := (hg a i h).exists_sign hT ((F a).isCut i) (hcurve a i h)
      exact ⟨σ, h1, fun _ => h2⟩
  choose σ hσ1 hσ using hsign
  set D := (⋃ a, (F a).union)ᶜ with hD
  set n : κ → ι → ℤ := fun a i => σ a i * N a i with hn
  set ψ : X → ℤ := fun x => φ x - ∑ a, ∑ i, n a i * g a i x with hψ
  have hone : ∀ p ∈ T, ∀ a i, ∃ (E : X → ℝ), ContinuousAt E p ∧ ∀ᶠ x in 𝓝 p,
      x ∈ D → (N a i : ℝ) * ((F a).cut i x + σ a i * g a i x) = N a i * E x := by
    intro p hp a i
    by_cases hN : N a i = 0
    · exact ⟨fun _ => 0, continuousAt_const, Eventually.of_forall fun x _ => by simp [hN]⟩
    by_cases hpC : p ∈ (F a).curve i
    · obtain ⟨U, E, hU, hpU, hE, hE1⟩ := hσ a i hN p ⟨hpC, hp⟩
      refine ⟨E, hE.continuousAt (hU.mem_nhds hpU), ?_⟩
      filter_upwards [hU.mem_nhds hpU] with x hx hxD
      rw [hE1 x hx fun h => hxD (mem_iUnion.2 ⟨a, (F a).mem_union.2 ⟨i, h⟩⟩)]
    · have hnb : T \ (F a).curve i ∈ 𝓝 p :=
        (hT.sdiff ((F a).isCut i).isClosed).mem_nhds ⟨hp, hpC⟩
      refine ⟨fun x => (F a).cut i x + σ a i * g a i x,
        (((F a).isCut i).continuousOn.continuousAt
          (((F a).isCut i).isClosed.isOpen_compl.mem_nhds hpC)).add
          (continuousAt_const.mul ?_), Eventually.of_forall fun x _ => rfl⟩
      exact continuous_of_discreteTopology.continuousAt.comp
        ((hg a i hN).continuousOn.continuousAt hnb)
  have hdense : Dense D := dense_compl_iUnion
  have hval : ∀ p ∈ T, ∃ e : ℤ, ∀ᶠ x in 𝓝 p, x ∈ D → ψ x = e := by
    intro p hp
    choose E hE hE1 using hone p hp
    set H : X → ℝ := fun x => L x - ∑ a, ∑ i, (N a i : ℝ) * E a i x
    have hH : ContinuousAt H p :=
      L.continuous.continuousAt.sub (tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun i _ =>
        (hE a i).const_mul _)
    have hev : ∀ᶠ x in 𝓝 p, x ∈ D → (ψ x : ℝ) = H x := by
      filter_upwards [eventually_all.2 fun a => eventually_all.2 fun i => hE1 a i] with x hx hxD
      simp only [H, hψ, hn, hL x hxD, CutFamily.combo]
      rw [← Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => hx a i hxD]
      push_cast
      simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm (σ _ _ : ℝ) (N _ _ : ℝ)]
      ring
    refine ⟨round (H p), ?_⟩
    obtain ⟨O, hO, hOo, hpO⟩ := eventually_nhds_iff.1
      (hev.and (hH.eventually (Metric.ball_mem_nhds (H p) (show (0 : ℝ) < 1 / 4 by norm_num))))
    obtain ⟨y, hyO, hyD⟩ := hdense.inter_open_nonempty O hOo ⟨p, hpO⟩
    have key : ∀ x ∈ O, x ∈ D → |(ψ x : ℝ) - H p| < 1 / 4 := fun x hx hxD => by
      rw [(hO x hx).1 hxD]
      exact (hO x hx).2
    filter_upwards [hOo.mem_nhds hpO] with x hx hxD
    have h1 := abs_lt.1 (key x hx hxD)
    have h2 := abs_lt.1 (key y hyO hyD)
    have h3 := abs_le.1 (abs_sub_round (H p))
    have h4 : |(ψ x : ℝ) - round (H p)| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
    have h5 : |ψ x - round (H p)| < 1 := by exact_mod_cast h4
    exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 h5)
  choose! e he using hval
  rcases T.eq_empty_or_nonempty with hem | ⟨p₀, hp₀⟩
  · exact ⟨N, 0, fun _ _ => Iff.rfl, fun x hx => absurd hx (hem.symm ▸ notMem_empty x)⟩
  refine ⟨n, e p₀, fun a i => ?_, fun x hx hxD => ?_⟩
  · rcases hσ1 a i with h | h <;> simp [hn, h]
  have hloc : ∀ p ∈ T, ∀ᶠ q in 𝓝[T] p, e q = e p := by
    intro p hp
    obtain ⟨O, hO, hOo, hpO⟩ := eventually_nhds_iff.1 (he p hp)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hOo.mem_nhds hpO)] with q hq hqO
    obtain ⟨O', hO', hO'o, hqO'⟩ := eventually_nhds_iff.1 (he q hq)
    obtain ⟨y, ⟨hy, hy'⟩, hyD⟩ :=
      hdense.inter_open_nonempty (O ∩ O') (hOo.inter hO'o) ⟨q, hqO, hqO'⟩
    exact (hO' y hy' hyD).symm.trans (hO y hy hyD)
  have hxe : e x = e p₀ := hconn.constant (fun q hq =>
    (continuousWithinAt_const (b := e q)).congr_of_eventuallyEq (hloc q hq) rfl) hx hp₀
  have h := (he x hx).self_of_nhds hxD
  simp only [hψ, hxe] at h
  linarith

end FloerAnalysis.Isotopy
