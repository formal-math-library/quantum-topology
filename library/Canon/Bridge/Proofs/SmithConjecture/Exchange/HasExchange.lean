/-
Exchange of crossing disc patterns.
-/
import Canon.Bridge.Proofs.SmithConjecture.Engine.Touching
import Canon.Bridge.Proofs.SmithConjecture.Exchange.DiscReduced
import Canon.Bridge.Proofs.SmithConjecture.Exchange.Exchanged
import Canon.Bridge.Proofs.SmithConjecture.Exchange.Innermost
import Canon.Bridge.Proofs.SmithConjecture.Exchange.Saving
import Canon.Bridge.Proofs.SmithConjecture.Exchange.SpliceRegion
import Canon.Bridge.Proofs.SmithConjecture.Exchange.SpliceRim

/-!
# Disc patterns have the exchange property

Two crossing disc patterns of least weight have an innermost candidate. Trading the part of the
first pattern selected by a candidate at the same locus for the part of the second selected by the
innermost one gives an acyclic pattern with essential rim. It is no heavier, and straightening its
arcs saves at least the distance of the arcs times the saving at one crossing.

## Main results

* `SmithConjecture.Exchange.Splice.energy_exchanged`: the energy of the exchanged pattern.
* `SmithConjecture.Exchange.hasExchange_isDisc`: disc patterns have the exchange property.
-/

open Finset

noncomputable section

namespace SmithConjecture.Exchange

open Canon Canon.TetraComplex SmithConjecture.Engine
open Canon.TetraComplex.Pattern hiding IsLeast

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {G : Type*} [Group G] {g : V → V → G}
  {P Q : K.Pattern} {t s : Finset V × ℤ → ℝ} {γ : Finset (ArcPair V)}
  {a b : Finset V × ℤ → ZMod 2} {F : Finset V} {x z : Finset V × ℤ} {q : V → ℝ} {d : ℝ}

/-- A colour and its complement share the points. -/
theorem colourWeight_add_compl (P : K.Pattern) (f : Finset V × ℤ → ZMod 2) :
    colourWeight P f + colourWeight P (fun x => f x + 1) = P.weight := by
  have e : ∀ z : ZMod 2, z + 1 = 1 ↔ ¬ z = 1 := by decide
  simp only [colourWeight, e]
  exact card_filter_add_card_filter_not _

/-- The energy is a sum over the arcs and the points. -/
theorem energy_eq_sum_arcs (P : K.Pattern) (t : Finset V × ℤ → ℝ) :
    energy P t = ∑ q ∈ P.arcs, chordAt t q.1 q.2 (P.partner q.1 q.2) +
      ∑ x ∈ P.pts, barrier (t x) := by
  rw [energy, (Engine.sum_incidences (P := P) fun F x => chordAt t F x (P.partner F x)).trans
    (sum_arc_ends _)]
  refine congrArg (· + _) ?_
  rw [sum_div]
  refine sum_congr rfl fun q hq => ?_
  rw [(isIncidence_of_mem_arcs (x := q.2) hq).partner_partner,
    chordAt_comm t q.1 (P.partner q.1 q.2) q.2, add_self_div_two]

/-- A colour and its complement share the lengths and the barriers. -/
theorem Setting.colourEnergy_add_compl (h : Setting P t Q s) (f : Finset V × ℤ → ZMod 2)
    (J : ArcPair V → ZMod 2) :
    colourEnergy P t Q s f J + colourEnergy P t Q s (fun x => f x + 1) J = energy P t := by
  classical
  have e : ∀ z : ZMod 2, z + 1 = 1 ↔ ¬ z = 1 := by decide
  have e' : ∀ z j : ZMod 2, z + 1 + j = 1 ↔ ¬ z + j = 1 := by decide
  have hs : ∀ (p : Prop) [Decidable p] (r : ℝ),
      (if p then r else 0) + (if ¬ p then r else 0) = r := fun p _ r => by
    by_cases hp : p <;> simp [hp]
  rw [energy_eq_sum_arcs]
  simp only [colourEnergy, colourLength, before_add_const, e, e']
  rw [add_add_add_comm, sum_filter_add_sum_filter_not, ← sum_add_distrib]
  refine congrArg (· + _) (sum_congr rfl fun q hq => ?_)
  rw [← mul_add, add_add_add_comm, hs, ← sum_add_distrib, sum_congr rfl fun c _ => hs _ _]
  have one := sum_gaps (meetParam P t Q s) 1 (fun _ => (0 : ZMod 2)) (onChord P t Q s q.1 q.2)
    (fun c hc c' hc' e => by
      obtain ⟨hc, hF, hy⟩ := mem_onChord.1 hc
      obtain ⟨hc', hF', hy'⟩ := mem_onChord.1 hc'
      exact h.meetParam_inj hc hc' (hF.trans hF'.symm) (hy.trans hy'.symm) e)
    (fun c hc => (h.meet_spec (mem_onChord.1 hc).1).1.2) 1
  simp only [sum_const_zero, add_zero, ZMod.val_one, Nat.cast_one, one_mul, sub_self,
    mul_zero, zero_add] at one
  rw [show firstGap P t Q s q.1 q.2 +
      ∑ c ∈ onChord P t Q s q.1 q.2, (nextGap P t Q s c - meetParam P t Q s c) = 1 by
    refine (congrArg₂ (· + ·) rfl (sum_congr rfl fun c hc => ?_)).trans one
    obtain ⟨-, hF, hy⟩ := mem_onChord.1 hc
    simp only [nextGap, hF, hy], mul_one]

/-- The weight of the exchanged pattern is that of the two selections. -/
theorem Splice.weight_exchanged_eq (h : Splice P t Q s γ a b) :
    h.exchanged.weight = colourWeight P a + colourWeight Q b := by
  rw [h.weight_exchanged, endsOf, card_disjSum, colourWeight, colourWeight]

/-- **The energy of the exchanged pattern**: the straight chords between the ends of the paths and
the barriers of the selected points. -/
theorem Splice.energy_exchanged (h : Splice P t Q s γ a b) :
    energy h.exchanged (exchangedPlace P a Q b t s) =
      (∑ F ∈ K.triangles.attach, ∑ e ∈ endsOf P a Q b with endEdge e ⊆ F.1,
          chordLength F.1 (endPoint P t Q s e) (endPoint P t Q s (h.farEnd F.2 e))) / 2 +
        (∑ x ∈ P.pts with a x = 1, barrier (t x) + ∑ x ∈ Q.pts with b x = 1, barrier (s x)) := by
  classical
  have hinj : Set.InjOn (endCode P a Q b t s) (endsOf P a Q b) :=
    fun _ hu _ hw e => h.setting.endCode_inj hu hw e
  have hloc : ∀ e : End V, endPoint P t Q s e = location (endEdge e) (endPlace t s e) := by
    rintro (e | e) <;> rfl
  let L : Finset V → End V → ℝ := fun F e => chordAt (exchangedPlace P a Q b t s) F
    (endCode P a Q b t s e) (h.exchanged.partner F (endCode P a Q b t s e))
  have hL : ∀ F : {F // F ∈ K.triangles}, ∑ e ∈ endsOf P a Q b with endEdge e ⊆ F.1,
      chordLength F.1 (endPoint P t Q s e) (endPoint P t Q s (h.farEnd F.2 e)) =
      ∑ e ∈ endsOf P a Q b with endEdge e ⊆ F.1, L F.1 e := fun F => sum_congr rfl fun e he => by
    obtain ⟨he, heF⟩ := mem_filter.1 he
    obtain ⟨⟨he', -⟩, -⟩ := h.farEnd_spec F.2 he heF
    simp only [L, h.exchanged_partner F.2 he, chordAt, h.setting.exchangedPlace_endCode he,
      h.setting.exchangedPlace_endCode he', hloc]
    rfl
  rw [energy, sum_congr rfl fun F _ => hL F,
    sum_attach K.triangles fun F => ∑ e ∈ endsOf P a Q b with endEdge e ⊆ F, L F e,
    Engine.sum_incidences (P := h.exchanged) fun F x =>
      chordAt (exchangedPlace P a Q b t s) F x (h.exchanged.partner F x)]
  simp only [Splice.exchanged, sum_image hinj] at *
  refine congrArg₂ (· + ·) (congrArg (· / 2) ?_) ?_
  · simp only [sum_filter, trianglesAt]
    rw [sum_comm]
    rfl
  · rw [sum_congr rfl fun e he => congrArg barrier (h.setting.exchangedPlace_endCode he), endsOf,
      sum_disjSum]
    rfl

/-- **Exchanged patterns are acyclic.** -/
theorem Splice.isAcyclic_exchanged (h : Splice P t Q s γ a b)
    (hrim : (∀ c ∈ γ, ¬ K.IsBoundaryTriangle c.1) →
      (∀ F x, P.IsIncidence F x → K.IsBoundaryTriangle F → a x = 1) ∧
        ∀ F x, Q.IsIncidence F x → K.IsBoundaryTriangle F → b x = 0)
    (hQ : ∃ F x, Q.IsIncidence F x ∧ K.IsBoundaryTriangle F) : h.exchanged.IsAcyclic := by
  classical
  rintro z ⟨⟨hoff, halike⟩, hker⟩
  let code := endCode P a Q b t s
  have hinc : ∀ {F e}, F ∈ K.triangles → e ∈ endsOf P a Q b → endEdge e ⊆ F →
      h.exchanged.IsIncidence F (code e) :=
    fun {F e} hF he heF => h.isIncidence_exchanged.2 ⟨hF, e, he, rfl, heF⟩
  let zE : Finset V → End V → ZMod 2 := fun F e =>
    if F ∈ K.triangles ∧ e ∈ endsOf P a Q b ∧ endEdge e ⊆ F then z F (code e) else 0
  obtain ⟨X, -, hX, hfr⟩ := h.exists_region (z := zE) hrim hQ (fun F e he => if_neg he)
    (fun F hF e he heF => by
      obtain ⟨⟨he', he'F⟩, -⟩ := h.farEnd_spec hF he heF
      simp only [zE, hF, he, heF, he', he'F, and_self, if_true]
      rw [show code (h.farEnd hF e) = h.exchanged.partner F (code e) from
        (h.exchanged_partner hF he).symm]
      exact halike F _ (hinc hF he heF))
    fun e he => (sum_congr rfl fun F hF => if_pos ⟨(mem_filter.1 hF).1, he,
      (mem_filter.1 hF).2⟩).trans (congrFun (LinearMap.mem_ker.1 hker) (code e))
  let Y : Finset V → Finset V × ℤ → ZMod 2 := fun T q =>
    if T ∈ K.tets ∧ q ∈ h.exchanged.ptsIn T then X T (endOfCode P a Q b t s q) else 0
  have hY : Y ∈ h.exchanged.regions := by
    refine ⟨fun T q hn => if_neg (by tauto), fun T F q hT hi hFT => ?_⟩
    obtain ⟨-, e, he, rfl, heF⟩ := h.isIncidence_exchanged.1 hi
    obtain ⟨⟨he', he'F⟩, -⟩ := h.farEnd_spec hi.1 he heF
    rw [show Y T (h.exchanged.partner F (code e)) =
        X T (endOfCode P a Q b t s (h.exchanged.partner F (code e))) from
          if_pos ⟨hT, mem_filter.2 ⟨hi.partner.2.1, hi.partner.2.2.trans hFT⟩⟩,
      show Y T (code e) = X T (endOfCode P a Q b t s (code e)) from
        if_pos ⟨hT, mem_filter.2 ⟨hi.2.1, hi.2.2.trans hFT⟩⟩]
    rw [h.exchanged_partner hi.1 he, h.setting.endOfCode_endCode he',
      h.setting.endOfCode_endCode he]
    exact hX T hT F hi.1 hFT e he heF
  have hz : z = h.exchanged.frontier Y := by
    funext F q
    by_cases hi : h.exchanged.IsIncidence F q
    · obtain ⟨hF, e, he, rfl, heF⟩ := h.isIncidence_exchanged.1 hi
      rw [frontier_apply hi, sum_congr rfl fun T hT => if_pos ⟨(mem_filter.1 hT).1,
        mem_filter.2 ⟨hi.2.1, hi.2.2.trans (mem_filter.1 hT).2⟩⟩,
        h.setting.endOfCode_endCode he, hfr F e hF he heF]
      simp [zE, code, hF, he, heF]
    · rw [hoff F q hi]
      simp [Pattern.frontier, hi]
  exact hz ▸ frontier_mem_boundaries hY

/-- A splice without labels of its ends gives an essential rim. -/
theorem Splice.isEssentialRim_exchanged (h : Splice P t Q s γ a b)
    (hno : ∀ L, ¬ IsEndLabel h g L) : IsEssentialRim h.exchanged g := by
  intro f hf
  refine hno (fun e => f (endCode P a Q b t s e)) fun F hF hb e he heF u v hu hv => ?_
  have key := hf F _ (h.isIncidence_exchanged.2 ⟨hF, e, he, rfl, heF⟩) hb u v hu
    (by rw [h.exchanged_partner hF he]; exact hv)
  rwa [h.exchanged_partner hF he] at key

/-- An inner point of an arc lies inside the arc read from the end that stands for it. -/
theorem exists_onArc_rep (hi : P.IsIncidence F x) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ y r', (F, y) ∈ P.arcs ∧ r' ∈ Set.Ioo (0 : ℝ) 1 ∧ onArc P t F x r = onArc P t F y r' := by
  obtain ⟨hy, e⟩ := arcRep_spec hi
  rcases e with e | e
  · exact ⟨_, r, hy, hr, by rw [← e]⟩
  · refine ⟨_, 1 - r, hy, ⟨sub_pos.2 hr.2, sub_lt_self _ hr.1⟩, ?_⟩
    conv_lhs => rw [e]
    exact onArc_partner (isIncidence_of_mem_arcs hy) r

/-- Crossing patterns have crossings. -/
theorem Setting.crossings_nonempty (h : Setting P t Q s) (hX : Crosses P t Q s F x z q) :
    (crossings P t Q s).Nonempty := by
  obtain ⟨hx, hz, ⟨r, h₀, h₁, e⟩, r', h₀', h₁', e'⟩ := hX
  obtain ⟨y, u, hy, hu, ey⟩ := exists_onArc_rep (t := t) hx (r := r) ⟨h₀, h₁⟩
  obtain ⟨w, u', hw, hu', ew⟩ := exists_onArc_rep (t := s) hz (r := r') ⟨h₀', h₁'⟩
  have hy' := isIncidence_of_mem_arcs hy
  have hw' := isIncidence_of_mem_arcs hw
  refine ⟨(F, y, w), mem_crossings.2 ⟨hy', hw', hy, hw,
    (h.separates_iff hy' hw').2 ⟨u, hu, u', hu', fun v hv => ?_⟩⟩⟩
  rw [← ey, ← ew]
  exact (e v hv).symm.trans (e' v hv)

/-- **One exchange**: an innermost candidate gives a disc pattern that is lighter, or no heavier
and shorter by the saving at a crossing. -/
theorem IsInnermost.exists_isDisc (hI : IsInnermost P t Q s γ b) (h : Setting P t Q s)
    (hg : IsBoundaryCocycle K g) (hP : IsEssentialRim P g)
    (hQ : ∃ F x, Q.IsIncidence F x ∧ K.IsBoundaryTriangle F) (hd : 0 < d) (hd₁ : d ≤ 1)
    (hsP : IsSeparated P t d) (hsQ : IsSeparated Q s d) :
    ∃ R : K.Pattern, IsDisc g R ∧ (R.weight < P.weight ∨ ∃ r F x z q, IsPlacing R r ∧ R.weight ≤ P.weight ∧
      Crosses P t Q s F x z q ∧ energy R r + d * arcSaving P t Q s F x z q ≤ energy P t) := by
  obtain ⟨f, hf, hno⟩ := exists_no_endLabel hI h hg hP
  have hS := hI.splice h hf.isColour
  have hrim : (∀ c ∈ γ, ¬ K.IsBoundaryTriangle c.1) →
      (∀ F x, P.IsIncidence F x → K.IsBoundaryTriangle F → f x + 1 = 1) ∧
        ∀ F x, Q.IsIncidence F x → K.IsBoundaryTriangle F → b x = 0 :=
    fun hb => ⟨fun F x hi hF => by rw [hf.rim hb F x hi hF, zero_add],
      hI.isCandidate.rim fun c hc => by
        obtain ⟨c', hc', rfl⟩ := mem_image.1 hc
        exact hb c' hc'⟩
  obtain ⟨R, hR, hlt | rfl⟩ := exists_isDisc_weight_le (hS.isAcyclic_exchanged hrim hQ)
    (hS.isEssentialRim_exchanged hno)
  all_goals
    have hw := hS.weight_exchanged_eq
    have hf₁ := colourWeight_add_compl P f
    obtain hlt' | ⟨heq, hrest⟩ := Prod.Lex.le_iff.1 (hI.cost_le f hf)
    all_goals simp only [colourCost, ofLex_toLex] at *
  · exact ⟨R, hR, Or.inl (by omega)⟩
  · exact ⟨R, hR, Or.inl (by omega)⟩
  · exact ⟨_, hR, Or.inl (by omega)⟩
  obtain ⟨F, x, z, q, hX, hsave⟩ := hS.exists_saving d hd hd₁ hsP hsQ
  refine ⟨_, hR, Or.inr ⟨_, F, x, z, q, hS.isPlacing_exchanged, by omega, hX, ?_⟩⟩
  have hE : colourEnergy Q s P t b (jumpOf (γ.image flipPair)) ≤
      colourEnergy P t Q s f (jumpOf γ) := by
    rcases Prod.Lex.le_iff.1 hrest with h' | ⟨h', -⟩
    exacts [le_of_lt h', le_of_eq h']
  have hsum := h.colourEnergy_add_compl f (jumpOf γ)
  simp only [colourEnergy] at hE hsum
  rw [hS.energy_exchanged]
  linarith

/-- **Disc patterns have the exchange property.** -/
theorem hasExchange_isDisc (hK : K.IsPseudoManifold) (hg : IsBoundaryCocycle K g) :
    HasExchange (IsDisc g : K.Pattern → Prop) := by
  rintro P t Q s hP hQ hPmin hQmin ht hs hno d hd hd₁ hsP hsQ ⟨F, x, z, q, hX⟩
  have h : Setting P t Q s := ⟨hK, hP.isReduced_of_least hK hg hPmin,
    hQ.isReduced_of_least hK hg hQmin, hP.isConnected, hQ.isConnected, hP.isAcyclic, hQ.isAcyclic,
    ht, hs, hno⟩
  have rimOf : ∀ {P : K.Pattern}, IsDisc g P →
      ∃ F x, P.IsIncidence F x ∧ K.IsBoundaryTriangle F := fun hP => by
    obtain ⟨F, x, hi, hb⟩ := hP.essential.exists_boundary_incidence
    exact ⟨F, x, hi, hi.1, hb⟩
  rcases exists_isInnermost h (h.crossings_nonempty hX) (rimOf hP) (rimOf hQ) with
    ⟨γ, b, hI⟩ | ⟨γ, b, hI⟩
  · obtain ⟨R, hR, hlt | ⟨r, F, x, z, q, hr, hw, hX, he⟩⟩ :=
      hI.exists_isDisc h hg hP.essential (rimOf hQ) hd hd₁ hsP hsQ
    exacts [⟨R, hR, Or.inl hlt⟩,
      ⟨R, hR, Or.inr ⟨r, F, x, z, q, hr, hw, hX, he.trans (le_max_left _ _)⟩⟩]
  · have hwQ : Q.weight = P.weight := le_antisymm (hQmin P hP) (hPmin Q hQ)
    obtain ⟨R, hR, hlt | ⟨r, F, x, z, q, hr, hw, ⟨hz, hx, hq⟩, he⟩⟩ :=
      hI.exists_isDisc h.symm hg hQ.essential (rimOf hP) hd hd₁ hsQ hsP
    · exact ⟨R, hR, Or.inl (hwQ ▸ hlt)⟩
    · refine ⟨R, hR, Or.inr ⟨r, F, z, x, q, hr, hwQ ▸ hw, ⟨hx, hz, hq.mem_snd, hq.mem_fst⟩,
        le_trans (le_of_eq ?_) (he.trans (le_max_right _ _))⟩⟩
      rw [arcSaving, arcSaving, saving_swap]

end SmithConjecture.Exchange
