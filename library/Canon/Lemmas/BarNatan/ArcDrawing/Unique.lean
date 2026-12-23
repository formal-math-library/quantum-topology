/-
Pictures of a planar arc diagram are unique up to homeomorphisms.
-/
import Canon.Lemmas.BarNatan.ArcDrawing.Unique.Windows
import Mathlib.Combinatorics.Hall.Finite

/-!
# Uniqueness of pictures

Two pictures that show one planar arc diagram differ by a homeomorphism of the plane. It is the
identity on the unit circle, and on the holes it is the map of the parameters.

A picture is a network of discs and arcs. Where a region touches two circles, a bridge through the
region joins them, and the record of the diagram says which circles a region touches. By the last
axiom for the regions no family of circles is cut off from the rest, so the networks of the two
pictures correspond.

## Main results

* `RefinedNotions.ArcPicture.Shows.exists_homeomorph`
-/

open Set Metric Jordan BarNatan FurtherNotions Underlying
open scoped Topology

noncomputable section

namespace RefinedNotions

/-- Finitely many infinite sets have distinct representatives. -/
theorem exists_injective_forall_mem {β α : Type*} [Finite β] {S : β → Set α}
    (hS : ∀ b, (S b).Infinite) : ∃ f : β → α, Function.Injective f ∧ ∀ b, f b ∈ S b := by
  classical
  have := Fintype.ofFinite β
  choose t ht hcard using fun b => (hS b).exists_subset_card_eq (Fintype.card β)
  obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 fun s => by
    obtain rfl | ⟨b, hb⟩ := s.eq_empty_or_nonempty
    · simp
    · exact (Finset.card_le_univ s).trans
        ((hcard b).symm.le.trans (Finset.card_le_card (Finset.subset_biUnion_of_mem t hb)))
  exact ⟨f, hf, fun b => ht b (hft b)⟩

/-- A curve runs through infinitely many points. -/
theorem infinite_of_eventually {α : Type*} {S : Set α} {g : ℝ → α} (hg : InjOn g (Ioo 0 1))
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), g ε ∈ S) : S.Infinite := by
  obtain ⟨u, hu, hS⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' one_pos).1 h
  have h1 : 0 < min u 1 := lt_min hu one_pos
  refine ((Ioo_infinite h1).image (hg.mono (Ioo_subset_Ioo_right (min_le_right _ _)))).mono ?_
  rintro _ ⟨ε, hε, rfl⟩
  exact hS ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩

variable {d k : ℕ} {ks : Fin d → ℕ} {p : Fin k → ℂ} {P P' : ArcPicture ks p}
  {D : PlanarArcCode (Fin d) ks k}

/-- **Connectedness**: a family of discs is joined to the rest by a strand or through a region. -/
theorem false_of_isolated {inc : Option (Fin d ⊕ Fin D.toArcDiagram.loops) → Fin D.regions → Prop}
    {r : Fin D.toArcDiagram.loops → Bool → Fin D.regions}
    (h1 : ∀ x : ArcEnd (Fin d) ks k, inc (markRim p _ x).1 (D.region x))
    (h2 : inc none (D.base none)) (h3 : ∀ i, inc (some (Sum.inl i)) (D.base (some i)))
    (h4 : ∀ l c, inc (some (Sum.inr l)) (r l c))
    (h5 : ∀ l, D.sides l = s(r l true, r l false)) {T : Set (Fin d ⊕ Fin D.toArcDiagram.loops)}
    (hT : T.Nonempty)
    (hs : ∀ x : ArcEnd (Fin d) ks k, (markRim p _ x).1 ∈ some '' T ↔
      (markRim p (Fin D.toArcDiagram.loops) (D.toArcDiagram.pair x)).1 ∈ some '' T)
    (hb : ∀ c c' a, inc c a → inc c' a → (c ∈ some '' T ↔ c' ∈ some '' T)) : False := by
  classical
  set f : Fin D.regions → Bool := fun a => decide (∃ c ∈ some '' T, inc c a)
  have hf : ∀ {c a}, inc c a → (f a = true ↔ c ∈ some '' T) := fun {c a} h => by
    simp only [f, decide_eq_true_eq]
    exact ⟨fun ⟨c', hc', h'⟩ => (hb c' c a h' h).1 hc', fun hc => ⟨c, hc, h⟩⟩
  have key := D.isRegions.2.2.2.1 f (fun x => ?_) (fun l => ?_)
  · have h6 : ¬ f (D.base none) = true := by simp [hf h2]
    refine h6 ?_
    obtain ⟨i | l, hi⟩ := hT
    · rw [key _ (D.base (some i)), hf (h3 i)]
      exact mem_image_of_mem _ hi
    · rw [key _ (r l true), hf (h4 l true)]
      exact mem_image_of_mem _ hi
  · rw [Bool.eq_iff_iff, hf (h1 x), hf (h1 _), hs, D.toArcDiagram.pair_pair]
  · rw [h5, Sym2.map_mk, Sym2.mk_isDiag_iff, Bool.eq_iff_iff, hf (h4 l true), hf (h4 l false)]


variable {ι : Type*} {h h' : ι → ℂ ≃ₜ ℂ} {c : Option ι} {X X' : Set ℂ}

/-- The coordinates of the points of a circle that lie in given sets. -/
def rimIn (h h' : ι → ℂ ≃ₜ ℂ) (c : Option ι) (X X' : Set ℂ) : Set (Option ι × ℂ) :=
  {x | x.1 = c ∧ IsRim (sphere 0 1) univ x ∧ rimPoint h x ∈ X ∧ rimPoint h' x ∈ X'}

/-- An arc of a circle has infinitely many points. -/
theorem infinite_rimIn {u : ℂ} (hu : ‖u‖ = 1) {s : ℝ} (hs : |s| = 1)
    (hX : ∀ᶠ ε : ℝ in 𝓝[>] 0, rimPoint h (c, u * Complex.exp ((s * ε : ℝ) * Complex.I)) ∈ X)
    (hX' : ∀ᶠ ε : ℝ in 𝓝[>] 0, rimPoint h' (c, u * Complex.exp ((s * ε : ℝ) * Complex.I)) ∈ X') :
    (rimIn h h' c X X').Infinite := by
  refine infinite_of_eventually (g := fun ε : ℝ => (c, u * Complex.exp ((s * ε : ℝ) * Complex.I)))
    (fun ε hε δ hδ h1 => ?_) (hX.and hX' |>.mono fun ε h1 => ⟨rfl, ?_, h1⟩)
  · have h2 := mul_left_cancel₀ (norm_ne_zero_iff.1 (hu.trans_ne one_ne_zero))
      (congrArg Prod.snd h1)
    have h3 : ∀ ε ∈ Ioo (0 : ℝ) 1, -Real.pi < s * ε ∧ s * ε ≤ Real.pi := fun ε hε => by
      have h4 : |s * ε| < 1 := by
        rw [abs_mul, hs, one_mul, abs_of_pos hε.1]
        exact hε.2
      exact ⟨by linarith [(abs_lt.1 h4).1, Real.pi_gt_three],
        by linarith [(abs_lt.1 h4).2, Real.pi_gt_three]⟩
    have h4 := Complex.exp_inj_of_neg_pi_lt_of_le_pi (by simpa using (h3 ε hε).1)
      (by simpa using (h3 ε hε).2) (by simpa using (h3 δ hδ).1) (by simpa using (h3 δ hδ).2) h2
    have h5 : s * ε = s * δ := by
      simpa using congrArg Complex.im h4
    exact mul_left_cancel₀ (abs_ne_zero.1 (hs.trans_ne one_ne_zero)) h5
  · have h2 : ‖u * Complex.exp ((s * ε : ℝ) * Complex.I)‖ = 1 := by
      rw [norm_mul, hu, Complex.norm_exp_ofReal_mul_I, mul_one]
    cases c
    · exact Or.inl ⟨rfl, mem_sphere_zero_iff_norm.2 h2⟩
    · exact Or.inr ⟨_, mem_univ _, rfl, h2⟩

/-- The circle of a hole lies in one region near a point. -/
theorem ArcPicture.eventually_hole_mem {C : Set ℂ}
    (hC : C ∈ connectedComponentIn P.field '' P.field) {i : Fin d} (h : P.hole i (-2) ∈ C) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, P.hole i (2 * (-1 * Complex.exp (ε * Complex.I))) ∈ C := by
  set γ : ℝ → ℂ := fun ε => P.hole i (2 * (-1 * Complex.exp (ε * Complex.I)))
  have hγ : Continuous γ := (P.contDiff_hole i).continuous.comp (by fun_prop)
  have h0 : γ 0 = P.hole i (-2) := by simp [γ]
  have hn : ∀ ε : ℝ, ‖2 * (-1 * Complex.exp (ε * Complex.I))‖ = 2 := fun ε => by
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, norm_neg, norm_one, mul_one, mul_one,
      Complex.norm_two]
  have hf : ∀ ε, γ ε ∈ P.field ↔ γ ε ∉ P.strands := fun ε => by
    rw [P.mem_field_iff_of_coord (i := i) (by rw [P.coord_hole, hn]; norm_num), P.coord_hole, hn]
    exact and_iff_right le_rfl
  obtain ⟨y, -, rfl⟩ := hC
  obtain ⟨δ, hδ, hδS⟩ := Metric.isOpen_iff.1 (P.isClosed_strands.isOpen_compl.preimage hγ) 0
    ((hf 0).1 (h0 ▸ connectedComponentIn_subset _ _ h))
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  rw [connectedComponentIn_eq h]
  refine (isPreconnected_Icc.image γ hγ.continuousOn).subset_connectedComponentIn
    ⟨0, left_mem_Icc.2 hε.1.le, h0⟩ ?_ ⟨ε, right_mem_Icc.2 hε.1.le, rfl⟩
  rintro _ ⟨t, ht, rfl⟩
  refine (hf t).2 (hδS (mem_ball_zero_iff.2 ?_))
  rw [Real.norm_of_nonneg ht.1]
  exact ht.2.trans_lt hε.2


/-- The strands through the marked points and the closed strands are all. -/
theorem IsWindowed.strands_eq {D : ArcDiagram (Fin d) ks k} {n : ℕ} {C : Fin n → Set ℂ}
    {L : Fin D.loops → Set ℂ} {v : Fin D.loops → ℂ ≃ₜ ℂ} {r : Fin D.loops → Bool → Fin n}
    (h : IsWindowed P D C L v r) :
    P.strands = (⋃ x, connectedComponentIn P.strands (P.point x)) ∪ ⋃ l, L l := by
  refine subset_antisymm (fun z hz => ?_) (union_subset
    (iUnion_subset fun x => connectedComponentIn_subset _ _) (iUnion_subset fun l => ?_))
  · by_cases hx : ∃ x, P.point x ∈ connectedComponentIn P.strands z
    · obtain ⟨x, hx⟩ := hx
      exact Or.inl (mem_iUnion.2 ⟨x, connectedComponentIn_eq hx ▸ mem_connectedComponentIn hz⟩)
    · obtain ⟨l, hl⟩ := h.range_loop.symm.subset ⟨⟨z, hz, rfl⟩, not_exists.1 hx⟩
      exact Or.inr (mem_iUnion.2 ⟨l, hl ▸ mem_connectedComponentIn hz⟩)
  · obtain ⟨⟨z, -, hz⟩, -⟩ := h.range_loop.subset (mem_range_self l)
    exact hz ▸ connectedComponentIn_subset _ _

/-- **Uniqueness of pictures.** Two pictures that show one planar arc diagram differ by a
homeomorphism of the plane that is the identity on the unit circle and carries hole to hole. -/
theorem ArcPicture.Shows.exists_homeomorph (hP : P.Shows D) (hP' : P'.Shows D) :
    ∃ e : ℂ ≃ₜ ℂ, (∀ z, ‖z‖ = 1 → e z = z) ∧ (∀ i w, ‖w‖ ≤ 2 → e (P.hole i w) = P'.hole i w) ∧
      e '' P.strands = P'.strands := by
  obtain ⟨C, L, v, r, hW, hs, h1, h2, h3⟩ := hP.exists_isWindowed
  obtain ⟨C', L', v₀, r', hW₀, hs', h1', h2', h3'⟩ := hP'.exists_isWindowed
  obtain ⟨v', hW', hv⟩ := hW₀.exists_sameTurn (v' := v) (r' := r) fun l => (hs' l).symm.trans (hs l)
  -- the regions at the circles
  set S : Option (Fin d ⊕ Fin D.toArcDiagram.loops) → Fin D.regions →
    Set (Option (Fin d ⊕ Fin D.toArcDiagram.loops) × ℂ) := fun c a =>
      rimIn (P.discs v) (P'.discs v') c (C a) (C' a)
  have hSx : ∀ x : ArcEnd (Fin d) ks k, (S (markRim p _ x).1 (D.region x)).Infinite := by
    rintro (j | ⟨i, j⟩)
    · refine infinite_rimIn (s := 1) (P.norm_mark j) abs_one ((h1 (Sum.inl j)).mono fun ε h4 => ?_)
        ((h1' (Sum.inl j)).mono fun ε h4 => ?_)
      · rw [one_mul]
        exact h4
      · rw [one_mul]
        exact h4
    · have key : ∀ (Q : ArcPicture ks p) (w : Fin D.toArcDiagram.loops → ℂ ≃ₜ ℂ) (ε : ℝ),
          rimPoint (Q.discs w) (some (Sum.inl i),
            markedPoint (ks i) j * Complex.exp ((-1 * ε : ℝ) * Complex.I)) =
          Q.nextTo ε (Sum.inr ⟨i, j⟩) := fun Q w ε => by
        refine (Q.discs_inl w i _).trans ?_
        simp [nextTo, mul_assoc]
      exact infinite_rimIn (norm_markedPoint j) (by simp)
        ((h1 (Sum.inr ⟨i, j⟩)).mono fun ε h4 => (key P v ε).symm ▸ h4)
        ((h1' (Sum.inr ⟨i, j⟩)).mono fun ε h4 => (key P' v' ε).symm ▸ h4)
  have hS0 : (S none (D.base none)).Infinite := by
    refine infinite_rimIn (u := -1) (s := 1) (by simp) abs_one (h2.mono fun ε h4 => ?_)
      (h2'.mono fun ε h4 => ?_)
    · rw [one_mul, neg_one_mul]
      exact h4
    · rw [one_mul, neg_one_mul]
      exact h4
  have hSi : ∀ i, (S (some (Sum.inl i)) (D.base (some i))).Infinite := fun i => by
    have h5 := eventually_hole_mem (hW.range_region.subset (mem_range_self _)) (h3 i)
    have h5' := eventually_hole_mem (hW'.range_region.subset (mem_range_self _)) (h3' i)
    refine infinite_rimIn (u := -1) (s := 1) (by simp) abs_one (h5.mono fun ε h4 => ?_)
      (h5'.mono fun ε h4 => ?_)
    · rw [one_mul]
      exact mem_of_eq_of_mem (P.discs_inl v i _) h4
    · rw [one_mul]
      exact mem_of_eq_of_mem (P'.discs_inl v' i _) h4
  have hSl : ∀ l c, (S (some (Sum.inr l)) (r l c)).Infinite := fun l c => by
    have hn : ∀ ε : ℝ, ‖1 * Complex.exp ((ε : ℝ) * Complex.I)‖ ≤ 2 := fun ε => by
      rw [one_mul, Complex.norm_exp_ofReal_mul_I]
      norm_num
    have hsin : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < Real.sin ε := by
      filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε hε
      exact Real.sin_pos_of_mem_Ioo hε
    cases c
    · refine infinite_rimIn (u := 1) (s := -1) norm_one (by simp) (hsin.mono fun ε h4 => ?_)
        (hsin.mono fun ε h4 => ?_)
      · exact hW.mem_below l _ (hn _)
          (by rw [one_mul, Complex.exp_ofReal_mul_I_im]; simpa using h4)
      · exact hW'.mem_below l _ (hn _)
          (by rw [one_mul, Complex.exp_ofReal_mul_I_im]; simpa using h4)
    · refine infinite_rimIn (u := 1) (s := 1) norm_one abs_one (hsin.mono fun ε h4 => ?_)
        (hsin.mono fun ε h4 => ?_)
      · exact hW.mem_above l _ (hn _)
          (by rw [one_mul, Complex.exp_ofReal_mul_I_im]; simpa using h4)
      · exact hW'.mem_above l _ (hn _)
          (by rw [one_mul, Complex.exp_ofReal_mul_I_im]; simpa using h4)
  -- the bridges
  obtain ⟨f, hf, hfS⟩ := exists_injective_forall_mem (β := Bool × {q : (Option (Fin d ⊕
    Fin D.toArcDiagram.loops) × Option (Fin d ⊕ Fin D.toArcDiagram.loops)) × Fin D.regions //
      (S q.1.1 q.2).Infinite ∧ (S q.1.2 q.2).Infinite})
    (S := fun q => S (if q.1 then q.2.1.1.1 else q.2.1.1.2) q.2.1.2) (by
      rintro ⟨c, q, hq⟩
      cases c
      exacts [hq.2, hq.1])
  -- one end of each strand
  obtain ⟨g, hg⟩ := exists_injective_nat (ArcEnd (Fin d) ks k)
  set R : Set (ArcEnd (Fin d) ks k) := {x | g x < g (D.toArcDiagram.pair x)}
  have hR : ∀ x ∈ R, D.toArcDiagram.pair x ∉ R := fun x hx hx' => by
    rw [mem_ofPred, D.toArcDiagram.pair_pair] at hx'
    exact lt_asymm hx hx'
  have hR' : ∀ x, x ∈ R ∨ D.toArcDiagram.pair x ∈ R := fun x => by
    rw [mem_ofPred, mem_ofPred, D.toArcDiagram.pair_pair]
    exact (hg.ne (D.toArcDiagram.pair_ne x).symm).lt_or_gt
  obtain ⟨A, hAx, hAl, hN⟩ := hW.exists_isNetwork hR (e := fun c t => f (c, t))
    (fun c t => (hfS (c, t)).2.1) hf fun t => ⟨t.1.2, fun c => (hfS (c, t)).2.2.1⟩
  obtain ⟨A', hAx', hAl', hN'⟩ := hW'.exists_isNetwork hR (e := fun c t => f (c, t))
    (fun c t => (hfS (c, t)).2.1) hf fun t => ⟨t.1.2, fun c => (hfS (c, t)).2.2.2⟩
  obtain ⟨E, hE, hEd, hEA⟩ := exists_homeomorph_network (isJordanCurve_sphere one_pos) (by
      rintro _ (⟨_, ⟨x, -, rfl⟩ | ⟨l, rfl⟩, rfl⟩ | ⟨t, rfl⟩)
      · exact ⟨isRim_markRim P _ x, isRim_markRim P _ _⟩
      · exact ⟨Or.inr ⟨_, mem_univ _, rfl, norm_one⟩, Or.inr ⟨_, mem_univ _, rfl, by simp⟩⟩
      · exact ⟨(hfS (true, t)).2.1, (hfS (false, t)).2.1⟩) (by
      rw [disjoint_left]
      rintro _ ⟨_, -, rfl⟩ ⟨t, ht⟩
      exact Sum.inr_ne_inl ht) hN hN' (by
      rintro (i | l) -
      exacts [sameTurn_discs v v' i, hv l]) fun T _ hT => by
    by_contra hcon
    push Not at hcon
    refine false_of_isolated (inc := fun c a => (S c a).Infinite) (r := r) hSx hS0 hSi hSl hs hT
      (fun x => ?_) fun c c' a hc hc' => ?_
    · rcases hR' x with h4 | h4
      · exact hcon (Sum.inl (Sum.inl x)) (Or.inl ⟨_, Or.inl ⟨x, h4, rfl⟩, rfl⟩)
      · have h5 := hcon (Sum.inl (Sum.inl (D.toArcDiagram.pair x)))
          (Or.inl ⟨_, Or.inl ⟨_, h4, rfl⟩, rfl⟩)
        simp only [Sum.elim_inl, Function.comp_apply, D.toArcDiagram.pair_pair] at h5
        exact h5.symm
    · have h5 := hcon (Sum.inr ⟨((c, c'), a), hc, hc'⟩) (Or.inr ⟨_, rfl⟩)
      simp only [Sum.elim_inr] at h5
      rwa [(hfS (true, _)).1, (hfS (false, _)).1] at h5
  have hin : inside (sphere (0 : ℂ) 1) = ball 0 1 := inside_sphere one_pos
  have hEx : ∀ x : ArcEnd (Fin d) ks k, E '' connectedComponentIn P.strands (P.point x) =
      connectedComponentIn P'.strands (P'.point x) := fun x => by
    have key : ∀ x ∈ R, E '' connectedComponentIn P.strands (P.point x) =
        connectedComponentIn P'.strands (P'.point x) := fun x hx => by
      rw [← hAx, ← hAx', hEA _ ⟨_, Or.inl ⟨x, hx, rfl⟩, rfl⟩]
    rcases hR' x with h4 | h4
    · exact key x h4
    · have h5 := key _ h4
      rwa [← connectedComponentIn_eq ((hP.1.mem_iff x _).2 (Or.inr rfl)),
        ← connectedComponentIn_eq ((hP'.1.mem_iff x _).2 (Or.inr rfl))] at h5
  have hEL : ∀ l, E '' L l = L' l := fun l => by
    rw [hAl, hAl', image_union, hEA _ ⟨_, Or.inr ⟨l, rfl⟩, rfl⟩, image_image]
    exact congrArg _ (image_congr fun w hw => hEd (Sum.inr l) (mem_univ _) w hw.1)
  refine ⟨E, fun z hz => hE z ?_, fun i w hw => ?_, ?_⟩
  · rw [hin, mem_ball_zero_iff, hz]
    exact lt_irrefl _
  · have := hEd (Sum.inl i) (mem_univ _) (w / 2) (by rw [norm_div, Complex.norm_two]; linarith)
    rwa [P.discs_inl, P'.discs_inl, mul_div_cancel₀ _ two_ne_zero] at this
  · rw [hW.strands_eq, hW'.strands_eq, image_union, image_iUnion, image_iUnion, iUnion_congr hEx,
      iUnion_congr hEL]

end RefinedNotions
