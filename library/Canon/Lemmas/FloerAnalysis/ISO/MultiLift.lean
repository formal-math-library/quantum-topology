/-
Lifts of multi-periodic domains of several families of cuts.
-/
import Canon.Lemmas.FloerAnalysis.ISO.PeriodicBridge

/-!
# Lifts of multi-periodic domains

Several families of cuts cross pairwise in crossing charts and no three of them meet.  A function
that is a periodic domain of every family against all the others has one coefficient on every
cut: plus that combination of the cut functions of all the families it extends continuously to
the whole surface.  Its change along any path is then read off crossing numbers, whatever the
number of families.

## Main results

* `FloerAnalysis.Isotopy.exists_multiLift`: the lift.
* `FloerAnalysis.Isotopy.sum_crossing_eq_sub`: the change of the domain along a path that meets
  one family only.
-/

open Set Filter Topology Metric Manifold3

namespace FloerAnalysis.Isotopy

variable {X : Type*} [TopologicalSpace X] {κ ι : Type*} [Fintype κ] [Fintype ι]
  {F : κ → CutFamily X ι}

/-- The cuts of all the families but one. -/
def otherCuts (F : κ → CutFamily X ι) (a : κ) : Set X :=
  ⋃ l ∈ {l | l ≠ a}, (F l).union

omit [Fintype κ] [Fintype ι] in
/-- Membership in the cuts of the other families. -/
theorem mem_otherCuts {a : κ} {x : X} :
    x ∈ otherCuts F a ↔ ∃ l, l ≠ a ∧ x ∈ (F l).union := by
  simp [otherCuts]

/-- The cuts of the other families form a closed set. -/
theorem isClosed_otherCuts (a : κ) : IsClosed (otherCuts F a) :=
  (Set.toFinite _).isClosed_biUnion fun l _ => (F l).isClosed_union

omit [Fintype κ] [Fintype ι] in
/-- One family and the others are all the families. -/
theorem union_otherCuts (a : κ) : (F a).union ∪ otherCuts F a = ⋃ l, (F l).union := by
  ext x
  simp only [mem_union, mem_otherCuts, mem_iUnion]
  refine ⟨?_, fun ⟨l, hl⟩ => ?_⟩
  · rintro (h | ⟨l, -, h⟩)
    exacts [⟨a, h⟩, ⟨l, h⟩]
  · by_cases h : l = a
    · exact Or.inl (h ▸ hl)
    · exact Or.inr ⟨l, h, hl⟩

/-- The complement of all the cuts is dense. -/
theorem dense_compl_iUnion : Dense (⋃ a, (F a).union)ᶜ := by
  classical
  have h : ∀ s : Finset κ, Dense (⋃ a ∈ s, (F a).union)ᶜ := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.set_biUnion_insert, compl_union]
      exact (F a).dense_compl_union.inter_of_isOpen_left ih (F a).isClosed_union.isOpen_compl
  simpa using h Finset.univ

/-- The families cross pairwise in crossing charts, and no three of them meet. -/
def CrossesSeparately (F : κ → CutFamily X ι) : Prop :=
  ∀ a a', a ≠ a' → ∀ p ∈ (F a).union ∩ (F a').union,
    (∃ c, IsCrossingChart univ (F a).union (otherCuts F a) p c) ∧
      ∀ l, l ≠ a → l ≠ a' → p ∉ (F l).union

omit [Fintype κ] in
/-- An open set that meets a cut meets it off the other families. -/
theorem exists_mem_curve_notMem_otherCuts (hX : CrossesSeparately F) {a : κ} {i : ι} {W : Set X}
    (hW : IsOpen W) {p : X} (hp : p ∈ (F a).curve i) (hpW : p ∈ W) :
    ∃ q ∈ W, q ∈ (F a).curve i ∧ q ∉ otherCuts F a := by
  by_cases hB : p ∈ otherCuts F a
  · obtain ⟨l, hla, hl⟩ := mem_otherCuts.1 hB
    obtain ⟨⟨c, hc⟩, -⟩ := hX a l hla.symm p ⟨(F a).mem_union.2 ⟨i, hp⟩, hl⟩
    obtain ⟨r, hr, hr1, hmap⟩ :=
      exists_ball_subset hc (inter_mem (hW.mem_nhds hpW) ((F a).others_compl_mem_nhds hp))
    have hn : ‖((r / 2 : ℝ) : ℂ)‖ = r / 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (half_pos hr).le]
    have hz : ((r / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff, hn]; linarith
    have hax := hc.2.2 _ (ball_subset_ball hr1 hz)
    refine ⟨chartPoint c ((r / 2 : ℝ) : ℂ), (hmap hz).1, ?_, fun h => ?_⟩
    · obtain ⟨k, hk⟩ := (F a).mem_union.1 (hax.1.2 (Complex.ofReal_im _))
      rcases eq_or_ne k i with rfl | hne
      · exact hk
      · exact absurd (mem_iUnion₂.2 ⟨k, hne, hk⟩) (hmap hz).2
    · have h2 := hax.2.1 h
      rw [Complex.ofReal_re] at h2
      linarith
  · exact ⟨p, hpW, hp, hB⟩

/-- A function that splits along every family and the others plus a combination of the cut
functions is continuous near every point. -/
theorem exists_multiLocalLift [Nonempty κ] (hX : CrossesSeparately F) {φ : X → ℤ}
    (hφ : ∀ a, IsSplit (F a).union (otherCuts F a) φ) (p : X) :
    ∃ (W : Set X) (n : κ → ι → ℤ) (E : X → ℝ), IsOpen W ∧ p ∈ W ∧ ContinuousOn E W ∧
      ∀ x ∈ W, x ∉ ⋃ a, (F a).union → (φ x : ℝ) + ∑ a, (F a).combo (n a) x = E x := by
  classical
  -- near `p` there are two families at most
  obtain ⟨a, a', hoff⟩ : ∃ a a', ∀ l, l ≠ a → l ≠ a' → p ∉ (F l).union := by
    by_cases hp : p ∈ ⋃ a, (F a).union
    · obtain ⟨a, ha⟩ := mem_iUnion.1 hp
      by_cases hB : p ∈ otherCuts F a
      · obtain ⟨a', hne, ha'⟩ := mem_otherCuts.1 hB
        exact ⟨a, a', (hX a a' hne.symm p ⟨ha, ha'⟩).2⟩
      · exact ⟨a, a, fun l hl _ h => hB (mem_otherCuts.2 ⟨l, hl, h⟩)⟩
    · obtain ⟨a⟩ := ‹Nonempty κ›
      exact ⟨a, a, fun l _ _ h => hp (mem_iUnion.2 ⟨l, h⟩)⟩
  obtain ⟨U, hU, hpU, f, g, hf, hg, hfg⟩ := hφ a p
  set U' : Set X := U ∩ (⋃ l ∈ {l | l ≠ a ∧ l ≠ a'}, (F l).union)ᶜ with hU'def
  have hU' : IsOpen U' :=
    hU.inter ((Set.toFinite _).isClosed_biUnion fun l _ => (F l).isClosed_union).isOpen_compl
  have hpU' : p ∈ U' :=
    ⟨hpU, fun h => by
      obtain ⟨l, hl, hpl⟩ := mem_iUnion₂.1 h
      exact hoff l hl.1 hl.2 hpl⟩
  have hg' : ContinuousOn g (U' \ (F a').union) := hg.mono fun x hx => ⟨hx.1.1, fun h => by
    obtain ⟨l, hl, hxl⟩ := mem_otherCuts.1 h
    rcases eq_or_ne l a' with rfl | hla'
    · exact hx.2 hxl
    · exact hx.1.2 (mem_iUnion₂.2 ⟨l, ⟨hl, hla'⟩, hxl⟩)⟩
  obtain ⟨W, n, E, hW, hpW, hWU, hE, h⟩ := (F a).exists_localLift hU hf hpU
  obtain ⟨W', m, E', hW', hpW', hWU', hE', h'⟩ := (F a').exists_localLift hU' hg' hpU'
  refine ⟨W ∩ W', Pi.single a n + Pi.single a' m, fun x => E x + E' x, hW.inter hW',
    ⟨hpW, hpW'⟩, (hE.mono inter_subset_left).add (hE'.mono inter_subset_right),
    fun x hx hxn => ?_⟩
  have hxall : ∀ l, x ∉ (F l).union := fun l hl => hxn (mem_iUnion.2 ⟨l, hl⟩)
  have hone : ∀ a (m : ι → ℤ),
      ∑ l, (F l).combo ((Pi.single a m : κ → ι → ℤ) l) x = (F a).combo m x := by
    intro a m
    rw [Finset.sum_eq_single a (fun l _ hl => by simp [Pi.single_eq_of_ne hl])
      fun h => absurd (Finset.mem_univ a) h, Pi.single_eq_same]
  have hadd : ∀ l (u v : ι → ℤ), (F l).combo (u + v) x = (F l).combo u x + (F l).combo v x :=
    fun l u v => by simp [CutFamily.combo, add_mul, Finset.sum_add_distrib]
  show _ = E x + E' x
  rw [← h x hx.1 (hxall a), ← h' x hx.2 (hxall a'), hfg x ⟨hWU hx.1, ?_⟩]
  · simp only [Pi.add_apply, hadd, Finset.sum_add_distrib, hone]
    push_cast
    ring
  · rintro (h | h)
    · exact hxall a h
    · obtain ⟨l, -, hl⟩ := mem_otherCuts.1 h
      exact hxall l hl

/-- Two local lifts of one function have the same coefficient on a cut near each of its points
off the other families. -/
theorem coeff_eq_of_multiLocalLift {n n' : κ → ι → ℤ} {W : Set X} (hW : IsOpen W) {φ : X → ℤ}
    {E E' : X → ℝ} (hE : ContinuousOn E W) (hE' : ContinuousOn E' W)
    (h : ∀ x ∈ W, x ∉ ⋃ a, (F a).union → (φ x : ℝ) + ∑ a, (F a).combo (n a) x = E x)
    (h' : ∀ x ∈ W, x ∉ ⋃ a, (F a).union → (φ x : ℝ) + ∑ a, (F a).combo (n' a) x = E' x)
    {a : κ} {i : ι} {q : X} (hq : q ∈ (F a).curve i) (hqW : q ∈ W)
    (hqo : q ∉ otherCuts F a) : n a i = n' a i := by
  classical
  have hc : ContinuousAt (fun x => E x - E' x -
      ∑ l ∈ Finset.univ.erase a, (F l).combo (n l - n' l) x) q :=
    ((hE.continuousAt (hW.mem_nhds hqW)).sub (hE'.continuousAt (hW.mem_nhds hqW))).sub
      (tendsto_finsetSum _ fun l hl => (F l).continuousAt_combo_of_notMem _ fun hm =>
        hqo (mem_otherCuts.2 ⟨l, (Finset.mem_erase.1 hl).1, hm⟩))
  have := (F a).eq_zero_of_tendsto_combo (n a - n' a) hq (isClosed_otherCuts a) hqo
    ((hc.tendsto.mono_left nhdsWithin_le_nhds).congr' (by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hW.mem_nhds hqW)] with x hx hxW
      rw [union_otherCuts] at hx
      have e := h x hxW hx
      have e' := h' x hxW hx
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at e e'
      simp only [CutFamily.combo_sub, Finset.sum_sub_distrib]
      linarith))
  exact sub_eq_zero.1 this

/-- **Lifts of multi-periodic domains.**  With one coefficient on every cut, a periodic domain of
every family against the others plus the combination of all the cut functions extends
continuously. -/
theorem exists_multiLift [LocallyConnectedSpace X] [Nonempty κ] (hX : CrossesSeparately F)
    {b : Set X} {φ : X → ℤ}
    (hφ : ∀ a, IsPeriodicDomain univ (F a).union (otherCuts F a) b φ) :
    ∃ (N : κ → ι → ℤ) (L : C(X, ℝ)),
      ∀ x ∉ ⋃ a, (F a).union, L x = φ x + ∑ a, (F a).combo (N a) x := by
  choose W n E hW hmem hE h using exists_multiLocalLift hX fun a =>
    isSplit_of_isPeriodicDomain (F a).isClosed_union (isClosed_otherCuts a) (fun p hp => by
      obtain ⟨a', hne, hp'⟩ := mem_otherCuts.1 hp.2
      exact (hX a a' hne.symm p ⟨hp.1, hp'⟩).1) (hφ a)
  have hcoeff : ∀ a i, ∃ M : ℤ, ∀ p ∈ (F a).curve i, n p a i = M := by
    intro a i
    obtain ⟨p₀, hp₀⟩ := ((F a).isConnected i).nonempty
    refine ⟨n p₀ a i, fun p hp => ((F a).isConnected i).isPreconnected.constant
      (f := fun q => n q a i) (fun q hq => ?_) hp hp₀⟩
    refine (continuousWithinAt_const (b := n q a i)).congr_of_eventuallyEq ?_ rfl
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((hW q).mem_nhds (hmem q))]
      with y hy hyW
    obtain ⟨z, ⟨hzy, hzq⟩, hzi, hzo⟩ :=
      exists_mem_curve_notMem_otherCuts hX ((hW y).inter (hW q)) hy ⟨hmem y, hyW⟩
    exact coeff_eq_of_multiLocalLift ((hW y).inter (hW q)) ((hE y).mono inter_subset_left)
      ((hE q).mono inter_subset_right) (fun x hx => h y x hx.1) (fun x hx => h q x hx.2) hzi
      ⟨hzy, hzq⟩ hzo
  choose N hN using hcoeff
  set D := (⋃ a, (F a).union)ᶜ with hD
  set S : X → ℝ := fun x => (φ x : ℝ) + ∑ a, (F a).combo (N a) x with hS
  have hDo : IsOpen D := (isClosed_iUnion_of_finite fun a => (F a).isClosed_union).isOpen_compl
  have hlim : ∀ p, ∃ y, Tendsto S (𝓝[D] p) (𝓝 y) ∧ (p ∈ D → y = S p) := by
    intro p
    have hc : ContinuousAt (fun x => E p x + ∑ a, (F a).combo (N a - n p a) x) p :=
      ((hE p).continuousAt ((hW p).mem_nhds (hmem p))).add
        (tendsto_finsetSum _ fun a _ => (F a).continuousAt_combo _ fun i hi => by
          simp [hN a i p hi])
    have heq : ∀ x ∈ W p, x ∈ D → S x = E p x + ∑ a, (F a).combo (N a - n p a) x := by
      intro x hxW hx
      simp only [hS, CutFamily.combo_sub, Finset.sum_sub_distrib, ← h p x hxW hx]
      ring
    refine ⟨_, (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_,
      fun hpD => (heq p (hmem p) hpD).symm⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((hW p).mem_nhds (hmem p))]
      with x hx hxW using (heq x hxW hx).symm
  have hdense : Dense D := dense_compl_iUnion
  choose y hy hyD using hlim
  refine ⟨N, ⟨extendFrom D S, continuous_extendFrom hdense fun p => ⟨y p, hy p⟩⟩, fun x hx => ?_⟩
  show extendFrom D S x = _
  rw [extendFrom_eq (hdense x) (hy x), hyD x hx]

/-- **The change of a lifted domain along a path.**  Along a path that meets the family `a` only,
the value at the end less that at the start is the weighted sum of the crossing numbers. -/
theorem sum_crossing_eq_sub {N : κ → ι → ℤ} {L : C(X, ℝ)} {φ : X → ℤ}
    (hL : ∀ x ∉ ⋃ a, (F a).union, L x = φ x + ∑ a, (F a).combo (N a) x) {a : κ} {x y : X}
    (hx : x ∉ ⋃ a, (F a).union) (hy : y ∉ ⋃ a, (F a).union) (γ : Path x y)
    (hγ : ∀ t, γ t ∉ otherCuts F a) :
    ∑ i, (N a i : ℝ) * crossing ((F a).isCut i) γ = (φ y : ℝ) - φ x := by
  classical
  have hint : ∀ z, ((L z : ℝ) : AddCircle (1 : ℝ)) =
      ((∑ l, (F l).combo (N l) z : ℝ) : AddCircle (1 : ℝ)) := by
    refine congrFun (Continuous.ext_on (dense_compl_iUnion (F := F))
      ((AddCircle.continuous_mk' 1).comp L.continuous) ?_ fun z hz => ?_)
    · simp only [← QuotientAddGroup.mk'_apply, map_sum]
      exact continuous_finsetSum _ fun l _ => (F l).continuous_coe_combo (N l)
    · show ((L z : ℝ) : AddCircle (1 : ℝ)) = _
      rw [hL z hz, AddCircle.coe_add, (AddCircle.coe_eq_zero_iff 1).2 ⟨φ z, by simp⟩, zero_add]
  set O : X → ℝ := fun z => ∑ l ∈ Finset.univ.erase a, (F l).combo (N l) z with hO
  have hOc : Continuous fun t => O (γ t) := continuous_finsetSum _ fun l hl =>
    continuous_iff_continuousAt.2 fun t => ContinuousAt.comp (g := (F l).combo (N l))
      (f := fun t => γ t) ((F l).continuousAt_combo_of_notMem _ fun hm =>
        hγ t (mem_otherCuts.2 ⟨l, (Finset.mem_erase.1 hl).1, hm⟩)) γ.continuous.continuousAt
  let h : C(unitInterval, ℝ) :=
    ⟨fun t => L (γ t) - O (γ t), (L.continuous.comp γ.continuous).sub hOc⟩
  have hsplit : ∀ z, ∑ l, (F l).combo (N l) z = (F a).combo (N a) z + O z := fun z =>
    (Finset.add_sum_erase _ _ (Finset.mem_univ a)).symm
  rw [sum_mul_crossing (F a) (N a) γ h fun t => by
    show ((L (γ t) - O (γ t) : ℝ) : AddCircle (1 : ℝ)) = _
    rw [AddCircle.coe_sub, hint, hsplit, AddCircle.coe_add, add_sub_cancel_right]]
  simp only [h, ContinuousMap.coe_mk, Path.source, Path.target, hL x hx, hL y hy, hsplit]
  ring

end FloerAnalysis.Isotopy
