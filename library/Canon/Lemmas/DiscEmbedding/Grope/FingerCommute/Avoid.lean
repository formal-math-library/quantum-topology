/-
Paths moved off finitely many points and out of small balls of charts.
-/
import Canon.Lemmas.DiscEmbedding.Grope.RemovePoints
import Canon.Lemmas.FundamentalGroup.VanKampen
import Canon.Lemmas.Manifold.InteriorChart
import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-!
# Paths moved off points and balls

In an open set of interior points of a manifold of dimension at least three a path with ends off a
finite set is homotopic to one which misses it.  A path in a set which is kept by the scaling of a
chart, with ends off the small ball, is homotopic in the set to one which misses the ball and
differs only inside the chart.

## Main results

* `DiscEmbedding.exists_homotopic_compl_finite`.
* `DiscEmbedding.exists_homotopic_off_ball`.
-/

open Set Metric Topology
open scoped Manifold ContDiff
open FundamentalGroup (fromPath)

noncomputable section

namespace DiscEmbedding

/-- A path with ends in a path connected set which carries the fundamental group is homotopic to
one in it. -/
theorem exists_homotopic_of_surjective {Y : Type*} [TopologicalSpace Y] {A : Set Y}
    (hA : IsPathConnected A) (hsurj : ∀ x, Function.Surjective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥A, Y)) x))
    {a b : Y} (ha : a ∈ A) (hb : b ∈ A) (γ : Path a b) :
    ∃ γ' : Path a b, (∀ t, γ' t ∈ A) ∧ γ'.Homotopic γ := by
  have hj := hA.joinedIn a ha b hb
  obtain ⟨l, hl⟩ := hsurj ⟨a, ha⟩ (fromPath (.mk (γ.trans hj.somePath.symm)))
  induction l using Quotient.inductionOn with
  | _ p =>
    refine ⟨(p.map continuous_subtype_val).trans hj.somePath, fun t => ?_, ?_⟩
    · simp only [Path.trans_apply]
      split_ifs
      exacts [(p _).2, hj.somePath_mem _]
    · have h1 : (p.map continuous_subtype_val).Homotopic (γ.trans hj.somePath.symm) :=
        Quotient.exact hl
      refine (h1.hcomp (Path.Homotopic.refl _)).trans ?_
      exact ⟨(Path.Homotopy.transAssoc _ _ _).trans
        (((Path.Homotopy.refl γ).hcomp (Path.Homotopy.reflSymmTrans hj.somePath).symm).trans
          (Path.Homotopy.transRefl γ))⟩

/-- In an open set of interior points of a manifold of dimension at least three paths can miss
finitely many points. -/
theorem exists_homotopic_compl_finite {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold J ∞ M]
    (hE : 2 < Module.finrank ℝ E) {S : Set M} (hS : IsOpen S) (hc : IsPathConnected S)
    (hint : ∀ x ∈ S, J.IsInteriorPoint x) {T : Set M} (hT : T.Finite) {a b : S}
    (ha : (a : M) ∉ T) (hb : (b : M) ∉ T) (γ : Path a b) :
    ∃ γ' : Path a b, (∀ t, (γ' t : M) ∉ T) ∧ γ'.Homotopic γ := by
  have := isPathConnected_iff_pathConnectedSpace.1 hc
  have hL : Module.finrank ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) =
      Module.finrank ℝ E := finrank_euclideanSpace_fin
  let L : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃L[ℝ] E := toEuclidean.symm
  have hchart : ∀ p : S, ∃ e : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → S,
      IsOpenEmbedding e ∧ p ∈ range e := fun p => by
    obtain ⟨e, hxe, he0, heS, het, -, -, -⟩ :=
      Manifold.exists_openPartialHomeomorph_of_isInteriorPoint (I := J) L (hint p p.2)
        (hS.mem_nhds p.2)
    have hm : ∀ z, e.symm z ∈ S := fun z => heS (e.map_target (by rw [het]; exact mem_univ z))
    have hemb : IsOpenEmbedding e.symm :=
      e.symm.isOpenEmbedding (by rw [OpenPartialHomeomorph.symm_source]; exact het)
    refine ⟨fun z => ⟨e.symm z, hm z⟩,
      IsOpenEmbedding.of_comp _ hS.isOpenEmbedding_subtypeVal hemb,
      0, Subtype.ext (?_ : e.symm 0 = p)⟩
    rw [← he0]
    exact e.left_inv hxe
  obtain ⟨hconn, hbij⟩ := isPathConnected_and_bijective_map_compl_finite
    (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (Y := S) (hL.symm ▸ hE)
    (hT.preimage Subtype.val_injective.injOn) fun p _ => hchart p
  exact exists_homotopic_of_surjective hconn (fun x => (hbij x).2) ha hb γ

open scoped Classical in
/-- **Out of a ball.**  In a set kept by the scaling of a chart a path with ends off the ball of
radius `3/4` is homotopic to one which misses the ball and differs only inside the chart. -/
theorem exists_homotopic_off_ball {M : Type*} [TopologicalSpace M] [T2Space M] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V] {g : V → M} (hg : IsOpenEmbedding g)
    {A : Set M} (hA : ∀ z, ∀ k : ℝ, 0 < k → g z ∈ A → g (k • z) ∈ A) (h0 : g 0 ∉ A)
    {a b : A} (ha : (a : M) ∉ g '' ball 0 (3 / 4)) (hb : (b : M) ∉ g '' ball 0 (3 / 4))
    (γ : Path a b) :
    ∃ γ' : Path a b, γ'.Homotopic γ ∧ (∀ t, (γ' t : M) ∉ g '' ball 0 (3 / 4)) ∧
      ∀ t, γ' t = γ t ∨ (γ' t : M) ∈ range g := by
  set Φ := hg.toOpenPartialHomeomorph with hΦ
  set k : ℝ → V → ℝ := fun s z => 1 - s + s * max 1 (3 / 4 / ‖z‖)
  set h : ℝ → M → M := fun s x =>
    if x ∈ range g then g (k s (Φ.symm x) • Φ.symm x) else x with hh
  have hinv : ∀ z, Φ.symm (g z) = z := fun z => hg.toOpenPartialHomeomorph_left_inv
  have hg' : ∀ s z, h s (g z) = g (k s z • z) := fun s z => by simp [hh, hinv]
  have hne : ∀ z, g z ∈ A → z ≠ 0 := fun z hz h => h0 (h ▸ hz)
  have hk : ∀ (s : unitInterval) z, 1 ≤ k s z := fun s z => by
    have h2 := mul_le_mul_of_nonneg_left (le_max_left (1 : ℝ) (3 / 4 / ‖z‖)) s.2.1
    simp only [k]
    linarith
  have hout : ∀ s x, x ∉ range g → h s x = x := fun s x hx => if_neg hx
  have hfix : ∀ s x, x ∉ g '' ball 0 (3 / 4) → h s x = x := fun s x hx => by
    by_cases hr : x ∈ range g
    · obtain ⟨z, rfl⟩ := hr
      have hz : 3 / 4 ≤ ‖z‖ := by
        by_contra hc
        exact hx ⟨z, mem_ball_zero_iff.2 (not_le.1 hc), rfl⟩
      have : k s z = 1 := by
        simp only [k]
        rw [max_eq_left ((div_le_one (lt_of_lt_of_le (by norm_num) hz)).2 hz)]
        ring
      rw [hg', this, one_smul]
    · exact hout s x hr
  have hmem : ∀ (s : unitInterval) x, x ∈ A → h s x ∈ A := fun s x hx => by
    by_cases hr : x ∈ range g
    · obtain ⟨z, rfl⟩ := hr
      rw [hg']
      exact hA z _ (lt_of_lt_of_le one_pos (hk s z)) hx
    · rwa [hout s x hr]
  have hcont : ContinuousOn (fun p : ℝ × M => h p.1 p.2) (univ ×ˢ A) := by
    rintro ⟨s, x⟩ hp
    by_cases hr : x ∈ range g
    · obtain ⟨z, rfl⟩ := hr
      have hz := hne z hp.2
      have hs : ContinuousAt (fun p : ℝ × M => (p.1, Φ.symm p.2)) (s, g z) :=
        continuousAt_fst.prodMk ((Φ.continuousAt_symm (by simp [hΦ])).comp continuousAt_snd)
      have hk' : ContinuousAt (fun p : ℝ × V => k p.1 p.2 • p.2) (s, z) :=
        ((continuousAt_const.sub continuousAt_fst).add (continuousAt_fst.mul
          (continuousAt_const.max (continuousAt_const.div continuousAt_snd.norm
            (norm_ne_zero_iff.2 hz))))).smul continuousAt_snd
      have h1 : ContinuousAt (fun p : ℝ × M => g (k p.1 (Φ.symm p.2) • Φ.symm p.2)) (s, g z) :=
        hg.continuous.continuousAt.comp (ContinuousAt.comp_of_eq hk' hs (by simp [hinv]))
      refine (h1.congr ?_).continuousWithinAt
      filter_upwards [(hg.isOpen_range.preimage continuous_snd).mem_nhds
        (show (s, g z).2 ∈ range g from mem_range_self z)] with p hp'
      exact (if_pos hp').symm
    · have hcl : IsClosed (g '' closedBall (0 : V) (3 / 4)) :=
        ((isCompact_closedBall _ _).image hg.continuous).isClosed
      refine (ContinuousAt.congr continuousAt_snd ?_).continuousWithinAt
      filter_upwards [(hcl.isOpen_compl.preimage continuous_snd).mem_nhds
        (show (s, x).2 ∉ g '' closedBall 0 (3 / 4) from fun h' => hr (image_subset_range _ _ h'))]
        with p hp'
      exact (hfix _ _ fun h' => hp' (image_mono ball_subset_closedBall h')).symm
  let G : C(unitInterval × A, A) := ⟨fun p => ⟨h p.1 p.2, hmem p.1 p.2 p.2.2⟩,
    (hcont.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)) fun p : unitInterval × A =>
        ⟨mem_univ _, p.2.2⟩).subtype_mk _⟩
  refine ⟨{ toFun := fun t => G (1, γ t)
            continuous_toFun := by fun_prop
            source' := Subtype.ext (by simpa [G, γ.source] using hfix 1 _ ha)
            target' := Subtype.ext (by simpa [G, γ.target] using hfix 1 _ hb) },
    ⟨Path.Homotopy.symm
      { toFun := fun p => G (p.1, γ p.2)
        continuous_toFun := by fun_prop
        map_zero_left := fun t => Subtype.ext ?_
        map_one_left := fun t => rfl
        prop' := fun s t ht => Subtype.ext ?_ }⟩, fun t ht => ?_, fun t => ?_⟩
  · show h 0 (γ t : M) = γ t
    by_cases hr : (γ t : M) ∈ range g
    · obtain ⟨z, hz⟩ := hr
      rw [← hz, hg']
      simp [k]
    · exact hout 0 _ hr
  · show h s (γ t : M) = γ t
    rcases ht with ht | ht <;> subst ht <;> simp [hfix, ha, hb]
  · obtain ⟨w, hw, hwe⟩ := ht
    replace hwe : g w = h 1 (γ t : M) := hwe
    by_cases hr : (γ t : M) ∈ range g
    · obtain ⟨z, hz⟩ := hr
      have hz0 := hne z (hz ▸ (γ t).2)
      rw [← hz, hg'] at hwe
      rw [mem_ball_zero_iff, hg.injective hwe] at hw
      simp only [k, sub_self, zero_add, one_mul, norm_smul, Real.norm_eq_abs,
        abs_of_pos (lt_max_of_lt_left (one_pos : (0 : ℝ) < 1))] at hw
      have h2 := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) (3 / 4 / ‖z‖)) (norm_nonneg z)
      rw [div_mul_cancel₀ _ (norm_ne_zero_iff.2 hz0)] at h2
      linarith
    · exact hr ⟨w, hwe.trans (hout 1 _ hr)⟩
  · by_cases hr : (γ t : M) ∈ range g
    · obtain ⟨z, hz⟩ := hr
      refine Or.inr ⟨k 1 z • z, ?_⟩
      show _ = h 1 (γ t : M)
      rw [← hz, hg']
    · refine Or.inl (Subtype.ext ?_)
      exact hout 1 _ hr

end DiscEmbedding
