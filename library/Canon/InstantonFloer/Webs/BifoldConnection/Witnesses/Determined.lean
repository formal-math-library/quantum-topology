/-
The submanifold determines the marking bundle.
-/
import Canon.InstantonFloer.Webs.BifoldConnection.Witnesses.Source
import Canon.Lemmas.Supplements.OpenMarking

/-!
# The marking bundle is determined

Two bundles over a bifold with lifts to `SU(2)` off one submanifold `w`, of monodromy `-1` around it,
are isomorphic over the marked region, together with the lifts: in dimension three, and in dimension
four if no component of this region is compact.  So each marked connection by `(U, w)` comes from an
isomorphism from a given marking bundle.

## Main results

* `InstantonWeb.BundleMarking.exists_isIsoOver_of_isMarking`: the isomorphism.
* `InstantonWeb.BundleMarking.exists_markedConnection_surjective`: marked connections are the
  connections marked by a bundle.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Module TopologicalSpace GaugeAnalysis GaugeAnalysis.Marking FurtherTheorems.DottedFoams

noncomputable section

namespace InstantonWeb.BundleMarking

section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {S : Set M} {A : BifoldAtlas n I M S} {P Q : BifoldBundle A}
  {O : Opens M} {hO : Disjoint (O : Set M) S}

/-- An isomorphism of the restrictions to an open set off the singular set is one over this set. -/
theorem exists_isIsoOver_of_isBundleIso {τ' : FrameZeroForm (openAtlas A O hO)}
    (h : (openBundle hO P).IsBundleIso (openBundle hO Q) τ') :
    ∃ τ, IsIsoOver P Q O τ ∧ ∀ a : Patch A O, ∀ x ∈ a.dom, τ a.index x = τ' a x := by
  have hex : ∀ i x, ∃ t : End3, ∀ a : Patch A O, a.index = i → x ∈ a.dom → t = τ' a x := by
    intro i x
    by_cases ha : ∃ a : Patch A O, a.index = i ∧ x ∈ a.dom
    · obtain ⟨a, rfl, hxa⟩ := ha
      refine ⟨τ' a x, fun b hb hxb => ?_⟩
      have k := h.2.2 a b x x (isRegularPoint_openAtlas_iff.2 hxa)
        (isRegularPoint_openAtlas_iff.2 hxb) ((a.chart_eq_chart_iff b hxa hxb).2 (by rw [hb]))
      have k' : ∀ V : BifoldBundle A, V.transition a.index b.index x x = 1 := fun V => by
        rw [hb, V.transition_self _ _ (a.mem_dom x hxa).1]
      simpa only [openBundle, k', one_mul, mul_one] using k
    · exact ⟨1, fun a h1 h2 => absurd ⟨a, h1, h2⟩ ha⟩
  choose τ hτ using hex
  refine ⟨τ, ⟨fun i x hx => ?_, fun i x hx hm => ?_, fun i j x y hx hy e hm => ?_⟩,
    fun a x hx => hτ _ _ a rfl hx⟩
  · obtain ⟨a, rfl, hxa, -⟩ := exists_patch hx.1 hx.2 univ_mem
    have ha : a.dom ∈ 𝓝 x := a.isOpen_dom.mem_nhds hxa
    exact (((h.1 a).contDiffAt ha).congr_of_eventuallyEq (by
      filter_upwards [ha] with y hy using hτ _ _ a rfl hy)).contDiffWithinAt
  · obtain ⟨a, rfl, hxa, -⟩ := exists_patch hx hm univ_mem
    exact hτ _ _ a rfl hxa ▸ h.2.1 a x hxa
  · obtain ⟨a, rfl, hxa, -⟩ := exists_patch hx hm univ_mem
    obtain ⟨b, rfl, hyb, -⟩ := exists_patch hy (e ▸ hm) univ_mem
    rw [hτ _ _ a rfl hxa, hτ _ _ b rfl hyb]
    exact h.2.2 a b x y (isRegularPoint_openAtlas_iff.2 hxa) (isRegularPoint_openAtlas_iff.2 hyb)
      ((a.chart_eq_chart_iff b hxa hyb).2 e)

end

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M] {S : Set M}
  {A : BifoldAtlas n I M S} {P Q : BifoldBundle A} {R U w : Set M}

/-- **The submanifold determines the marking bundle.**  A bundle with a marked lift is over the
marked region isomorphic to each other one with a marked lift by the same data, together with the
lifts: in dimension at most three, and in dimension four if no part of this region but the empty one
is compact and open. -/
theorem exists_isIsoOver_of_isMarking (hE : finrank ℝ E < 4 ∨
      finrank ℝ E = 4 ∧ ∀ K ⊆ U \ S, IsCompact K → IsOpen K → K = ∅)
    {L₀ : SpinLift P R} {L : SpinLift Q R} (h₀ : L₀.IsMarking U w) (h : L.IsMarking U w) :
    ∃ σ, IsIsoOver P Q (U \ S) σ ∧ L₀.IsCompatible L R σ := by
  obtain ⟨hU, e, hR⟩ := isOpen_of_isMarking h₀
  let O : Opens M := ⟨U \ S, hU⟩
  have hO : Disjoint (O : Set M) S := disjoint_sdiff_left
  obtain ⟨τ', hτ', hc⟩ := Supplements.exists_isBundleIso_openLift hE h₀ h hO rfl
  obtain ⟨σ, hσ, hστ⟩ := exists_isIsoOver_of_isBundleIso hτ'
  have hc' := isCompatible_of_openLift (isCompatible_congr (τ' := fun a : Patch A O => σ a.index)
    (fun a x hx _ => (hστ a x (isRegularPoint_openAtlas_iff.1 hx)).symm) hc)
  rw [inter_eq_left.2 (show R ⊆ O from e ▸ sdiff_subset)] at hc'
  exact ⟨σ, hσ, hc'⟩

/-- **Marked connections are the connections marked by a bundle**, in dimension at most three, and in
dimension four if no part of the marked region but the empty one is compact and open.  Let the marking
bundle have a lift with monodromy `-1` around `w`.  Then the connections marked by it are marked
connections by `(U, w)`, with the same isomorphisms, and up to isomorphisms over the identity there
are no others. -/
theorem exists_markedConnection_surjective (hE : finrank ℝ E < 4 ∨
      finrank ℝ E = 4 ∧ ∀ K ⊆ U \ S, IsCompact K → IsOpen K → K = ∅)
    {L₀ : SpinLift P (U \ (S ∪ w))} (h₀ : L₀.IsMarking U w) :
    ∃ F : Connection P U → MarkedConnection A U w,
      (∀ c, (F c).bundle = c.bundle ∧ (F c).form = c.form) ∧
        (∀ c' c τ, (F c').IsIso (F c) τ ↔ c'.IsIso c τ) ∧ ∀ c, ∃ s, (F s).IsIso c fun _ _ => 1 := by
  obtain ⟨F, hF, hiso⟩ := exists_markedConnection h₀
  refine ⟨F, fun c => ⟨(hF c).1, (hF c).2.1⟩, hiso, fun c => ?_⟩
  obtain ⟨σ, hσ, hc⟩ := exists_isIsoOver_of_isMarking hE h₀ c.isMarking
  -- the marked connection of this triple has the same bundle and form, and an isomorphic lift
  have key : ∀ d : MarkedConnection A U w, d.bundle = c.bundle → d.form = c.form →
      L₀.IsCompatible d.spin (U \ (S ∪ w)) σ → d.IsIso c fun _ _ => 1 := by
    rintro ⟨_, _, hd, L, hL⟩ rfl rfl h
    refine ⟨BifoldConnection.isBundleIso_refl _, (BifoldConnection.isIso_refl c).2.1, ?_⟩
    refine (isCompatible_iff_of_carried h₀ hσ hσ
      (.of_isBundleIso (BifoldConnection.isBundleIso_refl _)) hc h).2 ⟨fun _ _ => 1,
        fun _ => continuousOn_const, fun i x hx hm => ?_, fun _ _ _ _ _ _ _ _ q _ => by simp⟩
    rw [mul_one, (hσ.isRotation i x hx hm).1]
    exact FlatModel.liftsRotation_one
  exact ⟨⟨c.bundle, c.form, c.isConnection, σ, hσ⟩, key _ (hF _).1 (hF _).2.1 (hF _).2.2⟩

end InstantonWeb.BundleMarking
