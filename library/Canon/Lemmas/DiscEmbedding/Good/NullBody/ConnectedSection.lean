/-
Sectioned open sets holding given pieces are made connected by arcs.
-/
import Canon.Lemmas.DiscEmbedding.Good.JoinNullOpen
import Canon.Lemmas.DiscEmbedding.Good.NullBody.Avoid
import Canon.Lemmas.DiscEmbedding.Good.SectionedNbhd
import Mathlib.Topology.Homotopy.Lifting

/-!
# Connected sectioned open sets

Let finitely many preconnected sets, closed in a connected open set `W`, lie in an open subset of
`W` with a section of a quotient covering.  Two of them in different components are joined by a
piece of an arc whose inside misses them all.  The section of one component is translated to agree
with a lift of this piece, and away from its ends the piece is given a neighbourhood missing the
sets, outside of which the old open set is kept.  So some connected open subset of `W` with a
section holds all the sets.

## Main results

* `DiscEmbedding.exists_injOn_arc`: arcs in connected open sets of the interior of a manifold.
* `DiscEmbedding.exists_connected_section`: the connected sectioned open set.
* `DiscEmbedding.exists_connected_section_of_isCompact`: the same, holding also a compact set.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff Pointwise

noncomputable section

namespace DiscEmbedding

section Arc

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [T2Space M] [IsManifold J ∞ M]

/-- **Arcs.** Two points of a connected open set in the interior are the ends of an embedded arc
there. -/
theorem exists_injOn_arc (hdim : 1 < Module.finrank ℝ EM) {W : Set M} (hW : IsOpen W)
    (hWi : W ⊆ J.interior M) (hWc : IsPreconnected W) {x y : M} (hx : x ∈ W) (hy : y ∈ W)
    (hxy : x ≠ y) :
    ∃ γ : ℝ → M, Continuous γ ∧ InjOn γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) W ∧ γ 0 = x ∧ γ 1 = y := by
  obtain ⟨e, -, -, hes, het, -, hesymm, -⟩ :=
    Manifold.exists_openPartialHomeomorph_of_isInteriorPoint (I := J)
      (toEuclidean : EM ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ EM))).symm (hWi hx)
      (hW.mem_nhds hx)
  have : Nontrivial (EuclideanSpace ℝ (Fin (Module.finrank ℝ EM))) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ EM)))
  have hsymm : IsOpenEmbedding e.symm := e.symm.isOpenEmbedding (by simp [het])
  have hmem : ∀ v, e.symm v ∈ W := fun v => hes (e.map_target (het.symm ▸ mem_univ v))
  have hinj : Injective fun t : ℝ => e.symm (t • v) :=
    hsymm.injective.comp (smul_left_injective ℝ hv)
  set f : Bool → M := fun b => e.symm ((if b then (1 : ℝ) else 0) • v)
  set g : Bool → M := fun b => if b then y else x
  have hf : Injective f := fun a b h => by
    have h' : (if a then (1 : ℝ) else 0) = if b then (1 : ℝ) else 0 := hinj h
    revert h'
    cases a <;> cases b <;> simp
  have hg : Injective g := fun a b h => by
    revert h
    cases a <;> cases b <;> simp [g, hxy, hxy.symm]
  obtain ⟨φ, hφ, hφW, -, -⟩ :=
    Manifold.exists_diffeomorph_forall_apply_eq_of_isPreconnected (I := J) hdim hW
      hWc hWi hf hg (fun b => hmem _) fun b => by cases b <;> assumption
  refine ⟨fun t => φ (e.symm (t • v)),
    φ.continuous.comp (hsymm.continuous.comp (continuous_id.smul continuous_const)),
    fun a _ b _ h => hinj (φ.injective h), fun t _ => ?_, ?_, ?_⟩
  · by_contra h
    have h' := hφW _ h
    exact h (by simpa only [φ.injective h'] using hmem (t • v))
  · simpa [f, g] using hφ false
  · simpa [f, g] using hφ true

end Arc

variable {G E M : Type*} [Group G] [TopologicalSpace E] [TopologicalSpace M] [MulAction G E]
  [T2Space M] {p : E → M}

omit [T2Space M] in
/-- Sections of a covering which agree at a point agree near it. -/
private theorem eventually_eq_of_sections (hp : IsQuotientCoveringMap p G) {U V : Set M}
    {s t : M → E} (hU : IsOpen U) (hV : IsOpen V) (hs : ContinuousOn s U) (ht : ContinuousOn t V)
    (hps : ∀ a ∈ U, p (s a) = a) (hpt : ∀ a ∈ V, p (t a) = a) {z : M} (hzU : z ∈ U)
    (hzV : z ∈ V) (he : s z = t z) : ∀ᶠ a in 𝓝 z, a ∈ U ∩ V ∧ s a = t a := by
  obtain ⟨O, hO, hzO, hinj⟩ := hp.isCoveringMap.isLocalHomeomorph.isLocallyInjective (s z)
  filter_upwards [(hU.inter hV).mem_nhds ⟨hzU, hzV⟩,
    (hs.continuousAt (hU.mem_nhds hzU)).preimage_mem_nhds (hO.mem_nhds hzO),
    (ht.continuousAt (hV.mem_nhds hzV)).preimage_mem_nhds (hO.mem_nhds (he ▸ hzO))] with a ha h1 h2
  exact ⟨ha, hinj h1 h2 ((hps a ha.1).trans (hpt a ha.2).symm)⟩

variable [LocallyCompactSpace M] [LocallyPathConnectedSpace M]

omit [T2Space M] [LocallyCompactSpace M] in
/-- The section on one component is translated. -/
private theorem exists_translated_section (hp : IsQuotientCoveringMap p G) {U : Set M}
    (hU : IsOpen U) {s : M → E} (hs : ContinuousOn s U) (hps : ∀ a ∈ U, p (s a) = a) (y : M)
    (g : G) :
    ∃ s' : M → E, ContinuousOn s' U ∧ (∀ a ∈ U, p (s' a) = a) ∧
      (∀ a ∈ connectedComponentIn U y, s' a = g • s a) ∧
      ∀ a ∉ connectedComponentIn U y, s' a = s a := by
  classical
  refine ⟨fun a => if a ∈ connectedComponentIn U y then g • s a else s a, fun a ha => ?_,
    fun a ha => ?_, fun a ha => if_pos ha, fun a ha => if_neg ha⟩
  · have hO := hU.connectedComponentIn (x := a)
    have hca := (hs.continuousAt (hU.mem_nhds ha))
    refine ContinuousAt.continuousWithinAt ?_
    by_cases h : a ∈ connectedComponentIn U y
    · refine ((hp.toContinuousConstSMul.continuous_const_smul g).continuousAt.comp hca).congr ?_
      filter_upwards [hU.connectedComponentIn.mem_nhds h] with b hb using (if_pos hb).symm
    · refine hca.congr ?_
      filter_upwards [hO.mem_nhds (mem_connectedComponentIn ha)] with b hb
      refine (if_neg fun hb' => h ?_).symm
      rw [connectedComponentIn_eq hb', ← connectedComponentIn_eq hb]
      exact mem_connectedComponentIn ha
  · dsimp only
    split_ifs
    exacts [(hp.map_smul g).trans (hps a ha), hps a ha]

/-- **Sectioned open sets made connected.** Finitely many preconnected sets, closed in a connected
open set with arcs, which lie in an open subset with a section lie in a connected such subset. -/
theorem exists_connected_section (hp : IsQuotientCoveringMap p G) {W : Set M} (hW : IsOpen W)
    (harc : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ∃ γ : ℝ → M,
      Continuous γ ∧ InjOn γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) W ∧ γ 0 = x ∧ γ 1 = y)
    {n : ℕ} {U : Set M} {s : M → E} (hU : IsOpen U) (hUW : U ⊆ W) (hs : ContinuousOn s U)
    (hps : ∀ a ∈ U, p (s a) = a) (P : Fin (n + 1) → Set M) (hP : ∀ k, IsPreconnected (P k))
    (hne : ∀ k, (P k).Nonempty) (hPU : ∀ k, P k ⊆ U) (hPW : ∀ k, closure (P k) ∩ W ⊆ P k) :
    ∃ (U' : Set M) (s' : M → E), IsOpen U' ∧ U' ⊆ W ∧ IsPathConnected U' ∧ ContinuousOn s' U' ∧
      (∀ a ∈ U', p (s' a) = a) ∧ ∀ k, P k ⊆ U' := by
  classical
  induction n generalizing U s with
  | zero =>
    obtain ⟨x, hx⟩ := hne 0
    have hsub := connectedComponentIn_subset U x
    refine ⟨connectedComponentIn U x, s, hU.connectedComponentIn, hsub.trans hUW, ?_,
      hs.mono hsub, fun a ha => hps a (hsub ha), fun k => ?_⟩
    · exact hU.connectedComponentIn.isConnected_iff_isPathConnected.1
        (isConnected_connectedComponentIn_iff.2 (hPU 0 hx))
    · exact Fin.fin_one_eq_zero k ▸ (hP 0).subset_connectedComponentIn hx (hPU 0)
  | succ n ih =>
    choose x hx using hne
    -- joining two of the sets reduces their number
    have merge : ∀ (U₁ : Set M) (s₁ : M → E) (j : Fin (n + 2)) (Q : Set M), j ≠ 0 → IsOpen U₁ →
        U₁ ⊆ W → ContinuousOn s₁ U₁ → (∀ a ∈ U₁, p (s₁ a) = a) → IsPreconnected Q →
        closure Q ∩ W ⊆ Q → P 0 ⊆ Q → P j ⊆ Q → Q ⊆ U₁ → (∀ k, P k ⊆ U₁) →
        ∃ (U' : Set M) (s' : M → E), IsOpen U' ∧ U' ⊆ W ∧ IsPathConnected U' ∧
          ContinuousOn s' U' ∧ (∀ a ∈ U', p (s' a) = a) ∧ ∀ k, P k ⊆ U' := by
      intro U₁ s₁ j Q hj hU₁ hU₁W hs₁ hps₁ hQ hQW h0 hjQ hQU hPU₁
      obtain ⟨U', s', hU', hU'W, hc, hs', hps', hsub⟩ := ih hU₁ hU₁W hs₁ hps₁
        (fun k => if j.succAbove k = 0 then Q else P (j.succAbove k))
        (fun k => by split_ifs; exacts [hQ, hP _])
        (fun k => by split_ifs; exacts [⟨_, h0 (hx 0)⟩, ⟨_, hx _⟩])
        (fun k => by split_ifs; exacts [hQU, hPU₁ _]) fun k => by split_ifs; exacts [hQW, hPW _]
      obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq hj.symm
      have hQU' : Q ⊆ U' := by simpa [hz] using hsub z
      refine ⟨U', s', hU', hU'W, hc, hs', hps', fun k => ?_⟩
      rcases eq_or_ne k j with rfl | hk
      · exact hjQ.trans hQU'
      obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hk
      have := hsub i
      rcases eq_or_ne (j.succAbove i) 0 with h | h
      · exact h ▸ h0.trans hQU'
      · simpa [h] using this
    set O := fun k => connectedComponentIn U (x k)
    have hPO : ∀ k, P k ⊆ O k := fun k => (hP k).subset_connectedComponentIn (hx k) (hPU k)
    by_cases hex : ∃ j, j ≠ 0 ∧ x j ∈ O 0
    · -- a path in one component
      obtain ⟨j, hj, hxj⟩ := hex
      obtain ⟨γ, hγ⟩ := ((hU.connectedComponentIn (x := x 0)).isConnected_iff_isPathConnected.1
        (isConnected_connectedComponentIn_iff.2 (hPU 0 (hx 0)))).joinedIn _
          (hPO 0 (hx 0)) _ hxj
      refine merge U s j ((P 0 ∪ range γ) ∪ P j) hj hU hUW hs hps
        (IsPreconnected.union (x j) (Or.inr ⟨1, γ.target⟩) (hx j) (IsPreconnected.union (x 0) (hx 0)
          ⟨0, γ.source⟩ (hP 0) (isPreconnected_range γ.continuous)) (hP j)) ?_
        (subset_union_left.trans subset_union_left) subset_union_right ?_ hPU
      · rw [closure_union, closure_union, (isCompact_range γ.continuous).isClosed.closure_eq]
        rintro z ⟨(hz | hz) | hz, hzW⟩
        exacts [Or.inl (Or.inl (hPW 0 ⟨hz, hzW⟩)), Or.inl (Or.inr hz), Or.inr (hPW j ⟨hz, hzW⟩)]
      · exact union_subset (union_subset (hPU 0) (range_subset_iff.2 fun t =>
          connectedComponentIn_subset U _ (hγ t))) (hPU j)
    · push Not at hex
      have hsep : ∀ k, k ≠ 0 → Disjoint (O 0) (O k) := fun k hk => disjoint_left.2 fun z h0 hk' =>
        hex k hk (by
          rw [show O 0 = connectedComponentIn U z from connectedComponentIn_eq h0,
            ← show O k = connectedComponentIn U z from connectedComponentIn_eq hk']
          exact mem_connectedComponentIn (hPU k (hx k)))
      -- an arc between the first set and the others
      have h10 : (1 : Fin (n + 2)) ≠ 0 := one_ne_zero
      have hx01 : x 0 ≠ x 1 := fun h => hex 1 h10 (h ▸ hPO 0 (hx 0))
      obtain ⟨γ, hγ, hγi, hγW, hγ0, hγ1⟩ :=
        harc _ (hUW (hPU 0 (hx 0))) _ (hUW (hPU 1 (hx 1))) hx01
      set F₀ := closure (P 0)
      set F₁ := ⋃ k ∈ {k : Fin (n + 2) | k ≠ 0}, closure (P k)
      have hF₁ : IsClosed F₁ := (Set.toFinite _).isClosed_biUnion fun k _ => isClosed_closure
      have hmem₁ : ∀ {z}, z ∈ W → z ∈ F₁ → ∃ k, k ≠ 0 ∧ z ∈ P k := fun hzW hz => by
        obtain ⟨k, hk, hzk⟩ := mem_iUnion₂.1 hz
        exact ⟨k, hk, hPW k ⟨hzk, hzW⟩⟩
      have hF01 : ∀ {z}, z ∈ W → z ∈ F₀ → z ∉ F₁ := fun hzW h0 h1 => by
        obtain ⟨k, hk, hzk⟩ := hmem₁ hzW h1
        exact disjoint_left.1 (hsep k hk) (hPO 0 (hPW 0 ⟨h0, hzW⟩)) (hPO k hzk)
      have hS₁ : IsCompact (Icc (0 : ℝ) 1 ∩ γ ⁻¹' F₁) :=
        isCompact_Icc.inter_right (hF₁.preimage hγ)
      obtain ⟨t₁, ⟨⟨ht₁, hγt₁⟩, hmin⟩⟩ := hS₁.exists_isLeast ⟨1, ⟨zero_le_one, le_rfl⟩,
        show γ 1 ∈ F₁ from hγ1.symm ▸
          mem_biUnion (show (1 : Fin (n + 2)) ∈ {k : Fin (n + 2) | k ≠ 0} from h10)
            (subset_closure (hx 1))⟩
      have hS₀ : IsCompact (Icc (0 : ℝ) t₁ ∩ γ ⁻¹' F₀) :=
        isCompact_Icc.inter_right (isClosed_closure.preimage hγ)
      obtain ⟨t₀, ⟨⟨ht₀, hγt₀⟩, hmax⟩⟩ := hS₀.exists_isGreatest
        ⟨0, ⟨le_rfl, ht₁.1⟩, show γ 0 ∈ F₀ from hγ0.symm ▸ subset_closure (hx 0)⟩
      have ht01 : t₀ < t₁ := lt_of_le_of_ne ht₀.2 fun h =>
        hF01 (hγW ⟨ht₀.1, ht₀.2.trans ht₁.2⟩) hγt₀ (h ▸ hγt₁)
      obtain ⟨j, hj, hyj⟩ := hmem₁ (hγW ht₁) hγt₁
      set a : unitInterval → ℝ := fun t => t₀ + (t : ℝ) * (t₁ - t₀)
      have haI : ∀ t : unitInterval, a t ∈ Icc t₀ t₁ := fun t =>
        ⟨by simp only [a]; nlinarith [t.2.1, ht01.le], by simp only [a]; nlinarith [t.2.2, ht01.le]⟩
      have haI' : ∀ t : unitInterval, a t ∈ Icc (0 : ℝ) 1 := fun t =>
        ⟨ht₀.1.trans (haI t).1, (haI t).2.trans ht₁.2⟩
      let g : C(unitInterval, M) := ⟨fun t => γ (a t), hγ.comp (by fun_prop)⟩
      have hginj : Injective g := fun t t' h => by
        have h' := hγi (haI' t) (haI' t') h
        exact Subtype.ext (mul_right_cancel₀ (sub_ne_zero.2 ht01.ne') (add_left_cancel h'))
      have hg0 : g 0 = γ t₀ := by simp [g, a]
      have hg1 : g 1 = γ t₁ := by simp [g, a]
      have hy : γ t₁ ∈ U := hPU j hyj
      have hx' : γ t₀ ∈ P 0 := hPW 0 ⟨hγt₀, hγW ⟨ht₀.1, ht₀.2.trans ht₁.2⟩⟩
      -- its lift, and the translated section
      have hlift : g 0 = p (s (g 0)) := (hps _ (hg0 ▸ hPU 0 hx')).symm
      set L := hp.isCoveringMap.liftPath g (s (g 0)) hlift
      have hL : ∀ t, p (L t) = g t := fun t =>
        congrFun (hp.isCoveringMap.liftPath_lifts g (s (g 0)) hlift) t
      obtain ⟨h, hh⟩ : ∃ h : G, h • s (γ t₁) = L 1 :=
        hp.apply_eq_iff_mem_orbit.1 ((hL 1).trans (hg1.trans (hps _ hy).symm))
      obtain ⟨s₁, hs₁, hps₁, hs₁y, hs₁o⟩ := exists_translated_section hp hU hs hps (γ t₁) h
      have hs₁0 : s₁ (γ t₀) = s (γ t₀) := hs₁o _ fun hm => by
        refine disjoint_left.1 (hsep j hj) (hPO 0 hx') ?_
        rwa [show O j = connectedComponentIn U (γ t₁) from connectedComponentIn_eq (hPO j hyj)]
      have : Nonempty E := ⟨L 0⟩
      obtain ⟨T, t, hT, hLT, hTW, ht, hpt, htL⟩ := exists_section_of_disjoint_translates hp
        (K := range L) (isCompact_range L.continuous)
        (fun z hz => disjoint_smul_of_injOn hp (by
          rintro _ ⟨u, rfl⟩ _ ⟨u', rfl⟩ he
          rw [hginj ((hL u).symm.trans (he.trans (hL u')))]) hz) hW
        (by rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩; exact hL u ▸ hγW (haI' u))
      have hgT : ∀ u, g u ∈ T := fun u => hL u ▸ hLT (mem_image_of_mem p (mem_range_self u))
      have htg : ∀ u, t (g u) = L u := fun u => by
        rw [← hL u]
        exact htL _ (mem_range_self u)
      set A := interior {z | z ∈ U ∩ T ∧ s₁ z = t z}
      have hAmem : ∀ z ∈ U, z ∈ T → s₁ z = t z → z ∈ A := fun z hzU hzT he =>
        mem_interior_iff_mem_nhds.2 (eventually_eq_of_sections hp hU hT hs₁ ht hps₁ hpt hzU hzT he)
      have hA0 : g 0 ∈ A := hAmem _ (hg0 ▸ hPU 0 hx') (hgT 0) (by
        rw [htg, hg0, hs₁0, ← hg0]
        exact (hp.isCoveringMap.liftPath_zero g (s (g 0)) hlift).symm)
      have hA1 : g 1 ∈ A := hAmem _ (hg1 ▸ hy) (hgT 1) (by
        rw [htg, hg1, hs₁y _ (mem_connectedComponentIn hy), hh])
      -- a neighbourhood of the inside of the arc off the sets
      have hgF : ∀ u, g u ∈ F₀ ∪ F₁ → g u ∈ A := fun u hu => by
        rcases hu with hu | hu
        · have hle := hmax ⟨⟨(haI' u).1, (haI u).2⟩, hu⟩
          have : g u = g 0 := by
            rw [hg0]
            exact congrArg γ (le_antisymm hle (haI u).1)
          exact this ▸ hA0
        · have hle := hmin ⟨haI' u, hu⟩
          have : g u = g 1 := by
            rw [hg1]
            exact congrArg γ (le_antisymm (haI u).2 hle)
          exact this ▸ hA1
      obtain ⟨T₁, hT₁, hRT₁, hT₁T, -⟩ := exists_open_between_and_isCompact_closure
        (K := range g \ A) ((isCompact_range g.continuous).diff isOpen_interior)
        (U := T \ (F₀ ∪ F₁)) (hT.sdiff (isClosed_closure.union hF₁))
        (by rintro _ ⟨⟨u, rfl⟩, hu⟩; exact ⟨hgT u, fun h => hu (hgF u h)⟩)
      set U₁ := U \ closure T₁
      have hAsub : A ⊆ {z | z ∈ U ∩ T ∧ s₁ z = t z} := interior_subset
      have hU₁ : IsOpen U₁ := hU.sdiff isClosed_closure
      have hT₂ : IsOpen (A ∪ T₁) := isOpen_interior.union hT₁
      have hT₂T : A ∪ T₁ ⊆ T :=
        union_subset (fun z hz => (hAsub hz).1.2) fun z hz => (hT₁T (subset_closure hz)).1
      set s₂ : M → E := fun z => if z ∈ U₁ then s₁ z else t z
      have heq₁ : EqOn s₂ s₁ U₁ := fun z hz => if_pos hz
      have heq₂ : EqOn s₂ t (A ∪ T₁) := fun z hz => by
        by_cases hzU : z ∈ U₁
        · exact (heq₁ hzU).trans (hAsub (hz.resolve_right fun h => hzU.2 (subset_closure h))).2
        · exact if_neg hzU
      have hPU₁ : ∀ k, P k ⊆ U₁ := fun k z hz => ⟨hPU k hz, fun hz' => (hT₁T hz').2 (by
        rcases eq_or_ne k 0 with rfl | hk
        exacts [Or.inl (subset_closure hz),
          Or.inr (mem_biUnion (show k ∈ {k : Fin (n + 2) | k ≠ 0} from hk) (subset_closure hz))])⟩
      refine merge (U₁ ∪ (A ∪ T₁)) s₂ j ((P 0 ∪ range g) ∪ P j) hj (hU₁.union hT₂)
        (union_subset (sdiff_subset.trans hUW) (hT₂T.trans hTW))
        (((hs₁.mono sdiff_subset).congr heq₁).union_of_isOpen
          ((ht.mono hT₂T).congr heq₂) hU₁ hT₂)
        (fun z hz => hz.elim (fun hz => (congrArg p (heq₁ hz)).trans (hps₁ z hz.1))
          fun hz => (congrArg p (heq₂ hz)).trans (hpt z (hT₂T hz)))
        (IsPreconnected.union (γ t₁) (Or.inr ⟨1, hg1⟩) hyj (IsPreconnected.union (γ t₀) hx' ⟨0, hg0⟩
          (hP 0) (isPreconnected_range g.continuous)) (hP j)) ?_
        (subset_union_left.trans subset_union_left) subset_union_right ?_
        fun k => (hPU₁ k).trans subset_union_left
      · rw [closure_union, closure_union, (isCompact_range g.continuous).isClosed.closure_eq]
        rintro z ⟨(hz | hz) | hz, hzW⟩
        exacts [Or.inl (Or.inl (hPW 0 ⟨hz, hzW⟩)), Or.inl (Or.inr hz), Or.inr (hPW j ⟨hz, hzW⟩)]
      · refine union_subset (union_subset ((hPU₁ 0).trans subset_union_left) fun z hz => Or.inr ?_)
          ((hPU₁ j).trans subset_union_left)
        by_cases h : z ∈ A
        exacts [Or.inl h, Or.inr (hRT₁ ⟨hz, h⟩)]

/-- **Connected sectioned sets round pieces and a compact set.** Finitely many preconnected
sets, closed in an open set with arcs, and a compact set in an open subset with a section lie in a
connected such subset. -/
theorem exists_connected_section_of_isCompact (hp : IsQuotientCoveringMap p G) {W : Set M}
    (hW : IsOpen W) (hWne : W.Nonempty)
    (harc : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ∃ γ : ℝ → M,
      Continuous γ ∧ InjOn γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) W ∧ γ 0 = x ∧ γ 1 = y)
    {U : Set M} {s : M → E} (hU : IsOpen U) (hUW : U ⊆ W) (hs : ContinuousOn s U)
    (hps : ∀ a ∈ U, p (s a) = a) {ι : Type*} [Finite ι] (P : ι → Set M)
    (hP : ∀ i, IsPreconnected (P i)) (hPU : ∀ i, P i ⊆ U) (hPW : ∀ i, closure (P i) ∩ W ⊆ P i)
    {D : Set M} (hD : IsCompact D) (hDU : D ⊆ U) :
    ∃ (U' : Set M) (s' : M → E), IsOpen U' ∧ U' ⊆ W ∧ IsPathConnected U' ∧ ContinuousOn s' U' ∧
      (∀ a ∈ U', p (s' a) = a) ∧ (∀ i, P i ⊆ U') ∧ D ⊆ U' := by
  classical
  obtain ⟨w, hw⟩ := hWne
  -- the compact set is covered by finitely many connected pieces
  have hloc : ∀ x : D, ∃ V, IsOpen V ∧ (x : M) ∈ V ∧ IsPreconnected (closure V) ∧
      closure V ⊆ U := fun x => by
    obtain ⟨O, hO, hxO, hclO, -⟩ := exists_open_between_and_isCompact_closure
      isCompact_singleton hU (singleton_subset_iff.2 (hDU x.2))
    exact ⟨connectedComponentIn O x, hO.connectedComponentIn,
      mem_connectedComponentIn (singleton_subset_iff.1 hxO),
      isPreconnected_connectedComponentIn.closure,
      (closure_mono (connectedComponentIn_subset O x)).trans hclO⟩
  choose V hVo hxV hVc hVU using hloc
  obtain ⟨F, hF⟩ := hD.elim_finite_subcover V hVo fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hxV _⟩
  set Q : ι ⊕ F → Set M := Sum.elim P fun x => closure (V x)
  have hQ : ∀ a, IsPreconnected (Q a) ∧ Q a ⊆ U ∧ closure (Q a) ∩ W ⊆ Q a := by
    rintro (i | x)
    exacts [⟨hP i, hPU i, hPW i⟩, ⟨hVc _, hVU _, fun z hz => closure_closure.subset hz.1⟩]
  suffices ∃ (U' : Set M) (s' : M → E), IsOpen U' ∧ U' ⊆ W ∧ IsPathConnected U' ∧
      ContinuousOn s' U' ∧ (∀ a ∈ U', p (s' a) = a) ∧ ∀ a, Q a ⊆ U' by
    obtain ⟨U', s', hU', hU'W, hc, hs', hps', hsub⟩ := this
    refine ⟨U', s', hU', hU'W, hc, hs', hps', fun i => hsub (Sum.inl i), fun z hz => ?_⟩
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (hF hz)
    exact hsub (Sum.inr ⟨x, hx⟩) (subset_closure hzx)
  have : Fintype {a // (Q a).Nonempty} := Fintype.ofFinite _
  rcases Nat.eq_zero_or_pos (Fintype.card {a // (Q a).Nonempty}) with h0 | h0
  · obtain ⟨e, he⟩ := hp.surjective w
    have : Nonempty E := ⟨e⟩
    obtain ⟨T, t, hT, hwT, hTW, ht, hpt, -⟩ := exists_section_of_disjoint_translates hp
      (K := {e}) isCompact_singleton (fun z hz => disjoint_smul_of_injOn hp (injOn_singleton _ _) hz)
      hW (by simpa [he] using hw)
    have hwT' : w ∈ T := by simpa [he] using hwT
    refine ⟨connectedComponentIn T w, t, hT.connectedComponentIn,
      (connectedComponentIn_subset T w).trans hTW, ?_, ht.mono (connectedComponentIn_subset T w),
      fun a ha => hpt a (connectedComponentIn_subset T w ha), fun a z hz => ?_⟩
    · exact hT.connectedComponentIn.isConnected_iff_isPathConnected.1
        (isConnected_connectedComponentIn_iff.2 hwT')
    · exact absurd (Fintype.card_eq_zero_iff.1 h0) (not_isEmpty_of_nonempty _ (h := ⟨⟨a, z, hz⟩⟩))
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
    set e := (Fintype.equivFinOfCardEq hn).symm
    obtain ⟨U', s', hU', hU'W, hc, hs', hps', hsub⟩ := exists_connected_section hp hW harc hU hUW
      hs hps (fun k => Q (e k)) (fun k => (hQ _).1) (fun k => (e k).2) (fun k => (hQ _).2.1)
      fun k => (hQ _).2.2
    refine ⟨U', s', hU', hU'W, hc, hs', hps', fun a z hz => ?_⟩
    have h := hsub (e.symm ⟨a, z, hz⟩)
    simp only [Equiv.apply_symm_apply] at h
    exact h hz

end DiscEmbedding

end
