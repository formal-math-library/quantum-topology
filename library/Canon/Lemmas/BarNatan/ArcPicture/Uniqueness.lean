/-
A picture of a planar arc diagram is determined by its record.
-/
import Canon.Lemmas.BarNatan.ArcPicture.BeadRegions
import Canon.Lemmas.BarNatan.ArcPicture.Regions
import Canon.Lemmas.Jordan.DiscReplace

/-!
# A picture is determined by its record

Two pictures of planar arc diagrams with one record are isotopic.

A bead is put on every closed arc, so that the arcs become strings between circles, and strings are
determined by their ends and their regions.

## Main results

* `BarNatan.ArcPicture.IsNumbering.exists_isotopy`: an isotopy carries the closed arcs and the
  regions of one picture to those with the same numbers of the other.
* `BarNatan.ArcPicture.IsRecord.isotopic`: two pictures with one record are isotopic.
-/

open Set Metric Topology
open scoped Real

noncomputable section

namespace Jordan

variable {κ ε : Type*} {g : Option κ → Circle → ℂ} {A : ε → Set ℂ} {a b : ε → Option κ × Circle}

/-- A homeomorphism of the plane carries strings to strings. -/
theorem IsStrings.image (h : IsStrings g A a b) (T : ℂ ≃ₜ ℂ) :
    IsStrings (fun c t => T (g c t)) (fun e => T '' A e) a b := by
  have hr : ∀ c, range (fun t => T (g c t)) = T '' range (g c) := fun c => range_comp T (g c)
  have hd : ∀ {U V : Set ℂ}, Disjoint U V → Disjoint (T '' U) (T '' V) :=
    (disjoint_image_iff T.injective).2
  refine ⟨fun c => T.continuous.comp (h.continuous c), fun c => T.injective.comp (h.injective c),
    fun i => ?_, fun i j hij => ?_,
    fun e => (h.isArc e).image T.continuous.continuousOn T.injective.injOn, fun e => ?_,
    fun e f hef => hd (h.disjoint hef)⟩
  · rw [hr, hr, cell_image, inside_image]
    exact image_mono (h.cell_subset i)
  · simp only [hr, cell_image]
    exact hd (h.disjoint_cell hij)
  · simp only [hr, cell_image, inside_image, ← image_iUnion, ← image_pair,
      ← image_sdiff T.injective]
    exact image_mono (h.inner e)

theorem stringSurface_image (T : ℂ ≃ₜ ℂ) :
    stringSurface (fun c t => T (g c t)) (fun e => T '' A e) = T '' stringSurface g A := by
  have hr : ∀ c, range (fun t => T (g c t)) = T '' range (g c) := fun c => range_comp T (g c)
  simp only [stringSurface, hr, cell_image, inside_image, ← image_iUnion, ← image_union,
    ← image_sdiff T.injective]

end Jordan

namespace BarNatan.ArcPicture

section Beads

variable {ι : Type} {ks : ι → ℕ} {k : ℕ} {P P' : ArcPicture ι ks k} {Λ : Type*}
  {σ : ArcEnd ι ks k → ArcEnd ι ks k} {L L' : Λ → Set ℂ} {S S' : ArcEnd ι ks k → Set ℂ}
  {e e' : Λ → ℂ ≃ₜ ℂ} {ψ ψ' : Option ι → Circle ≃ₜ Circle} {s : ArcEnd ι ks k → Circle}

/-- The boundaries of the holes and of the beads run anticlockwise. -/
theorem IsBeaded.isAnticlockwise (h : P.IsBeaded σ L S e ψ s) (hψ : ∀ b, Jordan.IsTurn (ψ b))
    (i : ι ⊕ Λ) : Jordan.IsAnticlockwise (P.beadedCircle e ψ (some i)) := by
  rcases i with i | l
  · have hr := P.radius_pos i
    have hma : ‖P.centre i‖ + ‖(P.radius i : ℂ)‖ < 1 := by
      obtain ⟨u, hu⟩ : ∃ u : Circle, P.centre i = (‖P.centre i‖ : ℝ) * u :=
        ⟨Circle.exp (P.centre i).arg, by rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]⟩
      have := P.closedBall_subset i (show P.centre i + P.radius i * u ∈ closedBall _ _ by
        rw [mem_closedBall_iff_norm, add_sub_cancel_left, Jordan.norm_ofReal_mul_circle hr.le])
      rw [mem_ball_zero_iff] at this
      conv_lhs at this => rw [hu, ← add_mul, ← Complex.ofReal_add]
      rwa [Jordan.norm_ofReal_mul_circle (by positivity), ← Real.norm_of_nonneg hr.le,
        ← Complex.norm_real (P.radius i)] at this
    exact (Jordan.isAnticlockwise_circle (Complex.ofReal_ne_zero.2 hr.ne') hma).comp_turn (hψ _)
  · exact (h.isBead l).isAnticlockwise

/-- A homeomorphism that carries the circles and the strings of one picture with beads to those of
another can be changed inside the beads so that it carries the arcs of the pictures onto each
other. -/
theorem IsBeaded.exists_homeomorph [Finite Λ] (h : P.IsBeaded σ L S e ψ s)
    (h' : P'.IsBeaded σ L' S' e' ψ' s) {X : Set (ArcEnd ι ks k)} (hσ : Function.Involutive σ)
    (hX : ∀ x, x ∈ X ∨ σ x ∈ X) {f₀ : ℂ ≃ₜ ℂ}
    (hg : ∀ b t, f₀ (P.beadedCircle e ψ b t) = P'.beadedCircle e' ψ' b t)
    (hA : ∀ a, f₀ '' beadedString L S e X a = beadedString L' S' e' X a) :
    ∃ f : ℂ ≃ₜ ℂ, (∀ z, 1 ≤ ‖z‖ → f z = f₀ z) ∧
      (∀ b t, f (P.beadedCircle e ψ b t) = P'.beadedCircle e' ψ' b t) ∧
      (f '' ·) '' P.arcs = P'.arcs ∧ ∀ l, f '' L l = L' l := by
  obtain ⟨f, hf, hfe⟩ := Jordan.exists_homeomorph_replace f₀ (fun l m hlm =>
    (disjoint_room (h.mem_arcs l).1 (h.mem_arcs m).1 (h.ne_of_ne hlm)).mono (h.image_subset_room l)
      (h.image_subset_room m)) fun l t => hg (some (Sum.inr l)) t
  have hroom : ∀ {z}, (∀ l, z ∉ P.room (L l)) → z ∉ ⋃ l, e l '' ball 0 1 := fun hz hzl => by
    obtain ⟨l, hl⟩ := mem_iUnion.1 hzl
    exact hz l (h.image_subset_room l (image_mono ball_subset_closedBall hl))
  have hS : ∀ x ∈ X, f '' S x = S' x := fun x hx => by
    have : f '' S x = f₀ '' S x := image_congr fun z hz => hf z (hroom fun l hl =>
      disjoint_left.1 (disjoint_room_arc (h.arc_mem x) (h.arc_ne x l).symm) hl hz)
    exact this.trans (hA (Sum.inl ⟨x, hx⟩))
  have hL : ∀ l, f '' L l = L' l := fun l => by
    have h₁ : f '' (L l \ e l '' ball 0 1) = L' l \ e' l '' ball 0 1 := by
      have : f '' (L l \ e l '' ball 0 1) = f₀ '' (L l \ e l '' ball 0 1) :=
        image_congr fun z hz => hf z fun hzl => by
          obtain ⟨m, hm⟩ := mem_iUnion.1 hzl
          rcases eq_or_ne m l with rfl | hml
          · exact hz.2 hm
          · exact disjoint_left.1 (disjoint_room_arc (h.mem_arcs l).1 (h.ne_of_ne hml))
              (h.image_subset_room m (image_mono ball_subset_closedBall hm)) hz.1
      exact this.trans (hA (Sum.inr l))
    have h₂ : f '' (L l ∩ e l '' ball 0 1) = L' l ∩ e' l '' ball 0 1 := by
      ext z
      constructor
      · rintro ⟨_, ⟨hz, w, hw, rfl⟩, rfl⟩
        have hw1 := (mem_ball_zero_iff.1 hw).le
        rw [hfe l w hw1]
        exact ⟨((h'.isBead l).mem_iff w hw1).2 (((h.isBead l).mem_iff w hw1).1 hz),
          mem_image_of_mem _ hw⟩
      · rintro ⟨hz, w, hw, rfl⟩
        have hw1 := (mem_ball_zero_iff.1 hw).le
        exact ⟨e l w, ⟨((h.isBead l).mem_iff w hw1).2 (((h'.isBead l).mem_iff w hw1).1 hz),
          mem_image_of_mem _ hw⟩, hfe l w hw1⟩
    rw [← sdiff_union_inter (L l) (e l '' ball 0 1), image_union, h₁, h₂, sdiff_union_inter]
  refine ⟨f, fun z hz => hf z (hroom fun l hl => ?_), fun b t => ?_, ?_, hL⟩
  · exact hz.not_gt (mem_ball_zero_iff.1 (room_subset_inner _ hl).1)
  · rw [hf _ (h.beadedCircle_notMem b t), hg]
  · refine Subset.antisymm (image_subset_iff.2 fun A hA => ?_) fun A hA => ?_
    · rcases h.exists_eq hσ hX hA with ⟨l, rfl⟩ | ⟨x, hx, rfl⟩
      · exact (congrArg (· ∈ P'.arcs) (hL l)).mpr (h'.mem_arcs l).1
      · exact (congrArg (· ∈ P'.arcs) (hS x hx)).mpr (h'.arc_mem x)
    · rcases h'.exists_eq hσ hX hA with ⟨l, rfl⟩ | ⟨x, hx, rfl⟩
      · exact ⟨L l, (h.mem_arcs l).1, hL l⟩
      · exact ⟨S x, h.arc_mem x, hS x hx⟩

/-- Let points of the circles that lie in one region of a picture with beads correspond to points in
one region of another picture with beads.  Then an isotopy carries the circles and the arcs of the
first picture to those of the second one. -/
theorem IsBeaded.exists_isotopy [Finite ι] [Finite Λ] (h : P.IsBeaded σ L S e ψ s)
    (h' : P'.IsBeaded σ L' S' e' ψ' s) {X : Set (ArcEnd ι ks k)} (hσ : Function.Involutive σ)
    (hX : ∀ x, x ∈ X ∨ σ x ∈ X) (hX' : ∀ x ∈ X, σ x ∉ X) (hψ : ∀ b, Jordan.IsTurn (ψ b))
    (hψ' : ∀ b, Jordan.IsTurn (ψ' b))
    (hreg : ∀ x y : Option (ι ⊕ Λ) × Circle, P.beadedCircle e ψ y.1 y.2 ∈
      connectedComponentIn (P.surface \ ⋃₀ P.arcs) (P.beadedCircle e ψ x.1 x.2) →
        P'.beadedCircle e' ψ' y.1 y.2 ∈
          connectedComponentIn (P'.surface \ ⋃₀ P'.arcs) (P'.beadedCircle e' ψ' x.1 x.2)) :
    ∃ f : ℂ ≃ₜ ℂ, (Homeomorph.refl ℂ).IsotopicB f ∧
      (∀ b t, f (P.beadedCircle e ψ b t) = P'.beadedCircle e' ψ' b t) ∧
      (f '' ·) '' P.arcs = P'.arcs ∧ ∀ l, f '' L l = L' l := by
  have hst := h.isStrings hX'
  have hst' := h'.isStrings hX'
  -- the outer circle
  have hχ := (hψ none).symm.trans (hψ' none)
  obtain ⟨T, hT, hT0, hTn, -, hT1⟩ := hχ.exists_cone (r := 1) one_pos
  have hrim : ∀ t, T 1 (P.beadedCircle e ψ none t) = P'.beadedCircle e' ψ' none t := fun t => by
    have := hT1 1 ⟨zero_le_one, le_rfl⟩ (ψ none t)
    rw [Homeomorph.trans_apply, (ψ none).symm_apply_apply] at this
    simpa [beadedCircle, HoledDisc.circleMap] using this
  have hin : Jordan.inside (range fun t => T 1 (P.beadedCircle e ψ none t)) = ball 0 1 := by
    rw [funext hrim, ← inside_beadedCircle_none (P := P') (e := e') (ψ := ψ')]
  -- the other circles
  obtain ⟨F, hF, hFg, hFA⟩ := (hst.image (T 1)).exists_homeomorph_of_regions hst' (funext hrim)
    (fun i => by
      obtain ⟨H, hH, hHt⟩ := ((h.isAnticlockwise hψ i).comp_cone (hTn 1) hχ
        fun t => hT1 _ ⟨by norm_num, by norm_num⟩ t).exists_homeomorph (h'.isAnticlockwise hψ' i)
      refine ⟨H, fun z hz => hH z ?_, hHt⟩
      rwa [hin, mem_ball_zero_iff, not_lt] at hz)
    fun x y hxy => by
      rw [Jordan.stringSurface_image] at hxy
      have hx := connectedComponentIn_nonempty_iff.1 ⟨_, hxy⟩
      rw [(T 1).injective.mem_set_image] at hx
      rw [← (T 1).image_connectedComponentIn hx, (T 1).injective.mem_set_image,
        h.stringSurface_eq hσ hX] at hxy
      rw [h'.stringSurface_eq hσ hX]
      exact h'.mem_connectedComponentIn (h'.beadedCircle_notMem _ _) (h'.beadedCircle_notMem _ _)
        (hreg x y (connectedComponentIn_mono _ sdiff_subset hxy))
  -- the beads
  obtain ⟨f, hf, hfg, hfA⟩ := h.exists_homeomorph h' hσ hX (f₀ := (T 1).trans F)
    (fun b t => by
      rcases b with - | i
      · exact (hF _ fun hz => Jordan.inside_subset_compl hz ⟨t, rfl⟩).trans (hrim t)
      · exact hFg i t) fun a => (image_comp F (T 1) _).trans (hFA a)
  refine ⟨f, Jordan.isotopicB_of_forall_one_le_norm hT hT0 hTn fun z hz => ?_, hfg, hfA⟩
  refine (hf z hz).trans (hF (T 1 z) ?_)
  rwa [hin, mem_ball_zero_iff, hTn, not_lt]

end Beads

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ} {P P' : ArcPicture ι ks k}
  {c : PlanarArcCode ι ks k} {L L' : Fin c.toArcDiagram.loops → Set ℂ}
  {R R' : Fin c.regions → Set ℂ} {e e' : Fin c.toArcDiagram.loops → ℂ ≃ₜ ℂ}

/-- Corresponding points of the circles of two pictures with beads and with one record lie in
regions with the same number. -/
theorem IsNumbering.exists_region_beadedCircle (h : P.IsNumbering c L R)
    (h' : P'.IsNumbering c L' R') (he : ∀ l, Jordan.IsBead (L l) (P.room (L l)) (e l))
    (he' : ∀ l, Jordan.IsBead (L' l) (P'.room (L' l)) (e' l)) {φ : Option ι → ℝ ≃o ℝ}
    (h0 : ∀ b, φ b 0 = 0) (h1 : ∀ b, φ b (2 * π) = 2 * π)
    (hφ : ∀ b p, φ b (P.angle (endOn b p)) = P'.angle (endOn b p))
    {ψ ψ' : Option ι → Circle ≃ₜ Circle}
    (hψ : ∀ b θ, P.circleMap b (ψ b (Circle.exp θ)) = P.point b θ)
    (hψ' : ∀ b θ, P'.circleMap b (ψ' b (Circle.exp θ)) = P'.point b (φ b θ))
    {b : Option (ι ⊕ Fin c.toArcDiagram.loops)} {t : Circle}
    (ht : P.beadedCircle e ψ b t ∉ ⋃₀ P.arcs) :
    ∃ r, P.beadedCircle e ψ b t ∈ R r ∧ P'.beadedCircle e' ψ' b t ∈ R' r := by
  have key : ∀ (b : Option ι) (t : Circle), P.circleMap b (ψ b t) ∉ ⋃₀ P.arcs →
      ∃ r, P.circleMap b (ψ b t) ∈ R r ∧ P'.circleMap b (ψ' b t) ∈ R' r := fun b t ht => by
    obtain ⟨θ, hθ, hθt⟩ := P.exists_point_eq ⟨ψ b t, rfl⟩
    obtain rfl : Circle.exp θ = t :=
      (ψ b).injective (P.injective_circleMap b ((hψ b θ).trans hθt))
    rw [hψ] at ht ⊢
    rw [hψ']
    refine h.exists_region h' (h0 b) (h1 b) (hφ b) (Ico_subset_Icc_self hθ) fun p hp => ht ?_
    obtain ⟨A, hA, hAp⟩ := P.exists_arc (endOn b p)
    rw [circle_endOn, hp] at hAp
    exact ⟨A, hA, hAp⟩
  rcases b with - | i | l
  · exact key none t ht
  · exact key (some i) t ht
  · exact h.exists_region_bead h' (he l) (he' l) t.norm_coe.le fun h0 => ht
      ⟨L l, (h.closed_arcs.mapsTo (mem_univ l)).1, ((he l).mem_iff t t.norm_coe.le).2 h0⟩

/-- There are beads on the closed arcs. -/
theorem IsNumbering.exists_isBead (h : P.IsNumbering c L R) (l : Fin c.toArcDiagram.loops) :
    ∃ e, Jordan.IsBead (L l) (P.room (L l)) e := by
  obtain ⟨hL, hLc⟩ := h.closed_arcs.mapsTo (mem_univ l)
  obtain ⟨z, hz⟩ := hLc.nonempty
  have hzr := subset_room hL (subset_inner_of_isJordanCurve hL hLc) hz
  exact hLc.exists_isBead (isOpen_room _) ⟨z, hz, hzr⟩ fun z hz => (room_subset_inner _ hz).1

/-- Let increasing maps of the line carry the angles of the marked points of one picture to those of
another picture with this record.  An isotopy carries the circles to each other in this way, and the
closed arcs to those with the same numbers. -/
theorem IsNumbering.exists_isotopy_of_orderIso (h : P.IsNumbering c L R)
    (h' : P'.IsNumbering c L' R') {φ : Option ι → ℝ ≃o ℝ} (h0 : ∀ b, φ b 0 = 0)
    (hφ : ∀ b x, φ b (x + 2 * π) = φ b x + 2 * π)
    (hφm : ∀ b p, φ b (P.angle (endOn b p)) = P'.angle (endOn b p)) :
    ∃ f : ℂ ≃ₜ ℂ, (Homeomorph.refl ℂ).IsotopicB f ∧
      (∀ b θ, f (P.point b θ) = P'.point b (φ b θ)) ∧ (f '' ·) '' P.arcs = P'.arcs ∧
      ∀ l, f '' L l = L' l := by
  -- the arcs, with one end of each
  set σ := c.toArcDiagram.pair
  have hσ : Function.Involutive σ := c.toArcDiagram.pair_pair
  obtain ⟨n, ⟨ε⟩⟩ := Finite.exists_equiv_fin (ArcEnd ι ks k)
  set X : Set (ArcEnd ι ks k) := {x | ε x < ε (σ x)} with hXdef
  have hX : ∀ x, x ∈ X ∨ σ x ∈ X := fun x => by
    simp only [hXdef, mem_ofPred_eq, hσ x]
    exact lt_or_gt_of_ne fun h => c.toArcDiagram.pair_ne x (ε.injective h).symm
  have hX' : ∀ x ∈ X, σ x ∉ X := fun x hx hx' => by
    simp only [hXdef, mem_ofPred_eq, hσ x] at hx hx'
    exact lt_asymm hx hx'
  choose S hS hSx using h.pair
  choose S' hS' hSx' using h'.pair
  -- the beads
  choose e he using h.exists_isBead
  choose e' he' using h'.exists_isBead
  -- the circles
  have h2π : ∀ b, φ b (2 * π) = 2 * π := fun b => by
    have := hφ b 0
    rwa [zero_add, h0, zero_add] at this
  set ψ : Option ι → Circle ≃ₜ Circle := fun b => Homeomorph.mulLeft (P.start b)
  set ψ' : Option ι → Circle ≃ₜ Circle := fun b =>
    (Circle.homeomorphOfOrderIso (φ b) (hφ b)).trans (Homeomorph.mulLeft (P'.start b))
  have hψ : ∀ b θ, P.circleMap b (ψ b (Circle.exp θ)) = P.point b θ := fun b θ => rfl
  have hψ' : ∀ b θ, P'.circleMap b (ψ' b (Circle.exp θ)) = P'.point b (φ b θ) := fun b θ => by
    rw [HoledDisc.point_eq, ← Circle.homeomorphOfOrderIso_exp _ (hφ b)]
    rfl
  have hB : P.IsBeaded σ L S e ψ fun x => Circle.exp (P.angle x) :=
    ⟨h.closed_arcs, he, hS, hSx, fun x => rfl⟩
  have hB' : P'.IsBeaded σ L' S' e' ψ' fun x => Circle.exp (P.angle x) :=
    ⟨h'.closed_arcs, he', hS', hSx', fun x => by
      obtain ⟨p, hp⟩ := exists_endOn (x := x) rfl
      have := hφm (ArcDiagram.circle x) p
      rw [hp] at this
      rw [hψ', mark, this]⟩
  obtain ⟨f, hf, hfg, hfA⟩ := hB.exists_isotopy hB' hσ hX hX'
    (fun b => Jordan.isTurn_mulLeft _) (fun b => Jordan.IsTurn.trans
      ⟨φ b, hφ b, Circle.homeomorphOfOrderIso_exp _ _⟩ (Jordan.isTurn_mulLeft _)) fun x y hxy => by
    have hx := connectedComponentIn_nonempty_iff.1 ⟨_, hxy⟩
    have hy := connectedComponentIn_subset _ _ hxy
    obtain ⟨r, hr, hr'⟩ := h.exists_region_beadedCircle h' he he' h0 h2π hφm hψ hψ' hx.2
    obtain ⟨q, hq, hq'⟩ := h.exists_region_beadedCircle h' he he' h0 h2π hφm hψ hψ' hy.2
    have hyr := subset_of_isPreconnected (h.regions.mapsTo (mem_univ r))
      isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
      ⟨_, mem_connectedComponentIn hx, hr⟩ hxy
    obtain rfl : q = r := h.regions.injOn (mem_univ _) (mem_univ _)
      (eq_of_mem_regions (h.regions.mapsTo (mem_univ _)) (h.regions.mapsTo (mem_univ _)) hq hyr)
    obtain ⟨a, -, ha⟩ := h'.regions.mapsTo (mem_univ q)
    rw [ha] at hr' hq'
    rwa [← connectedComponentIn_eq hr']
  refine ⟨f, hf, fun b θ => ?_, hfA⟩
  have := hfg (b.map Sum.inl) (Circle.exp θ)
  rwa [beadedCircle_map, beadedCircle_map, hψ, hψ'] at this

/-- An isotopy carries the closed arcs of one picture to those with the same numbers of another
picture with this record. -/
theorem IsNumbering.exists_isotopy_closed_arcs (h : P.IsNumbering c L R)
    (h' : P'.IsNumbering c L' R') : ∃ f, P.IsIsotopy P' f ∧ ∀ l, f '' L l = L' l := by
  choose φ hφ h0 hφm using fun b => Jordan.exists_orderIso_angles (P.strictMono_angle_endOn b)
    (P'.strictMono_angle_endOn b) (fun p => P.angle_mem _) fun p => P'.angle_mem _
  obtain ⟨f, hf, hfg, hfA, hfL⟩ := h.exists_isotopy_of_orderIso h' h0 hφ hφm
  have hrange : ∀ {b S S'}, range (P.circleMap b) = S → range (P'.circleMap b) = S' →
      f '' S = S' := fun {b _ _} hS hS' => by
    rw [← hS, ← hS', ← P.range_point, ← P'.range_point, ← range_comp, show f ∘ P.point b =
      P'.point b ∘ φ b from funext (hfg b), (φ b).surjective.range_comp]
  have hcell : ∀ {x y : ℂ} {r s : ℝ}, 0 < r → 0 < s → f '' sphere x r = sphere y s →
      f '' closedBall x r = closedBall y s := fun {x y r s} hr hs h => by
    rw [← ball_union_sphere, ← ball_union_sphere, ← inside_sphere x hr, ← inside_sphere y hs,
      image_union, ← Jordan.inside_image, h]
  exact ⟨f, ⟨hf,
    hcell one_pos one_pos (hrange P.range_circleMap_none P'.range_circleMap_none),
    fun i => hcell (P.radius_pos i) (P'.radius_pos i)
      (hrange (P.range_circleMap_some i) (P'.range_circleMap_some i)),
    fun b => by rw [hfg, h0], hfA⟩, hfL⟩

/-- The regions of a record are known by their closed arcs, marked points and base points. -/
theorem _root_.BarNatan.PlanarArcCode.eq_of_isRenaming {eR : Fin c.regions ≃ Fin c.regions}
    (h : c.IsRenaming c (Equiv.refl _) eR) (r : Fin c.regions) : eR r = r := by
  obtain ⟨-, hreg, hbase, hside⟩ := h
  have := c.isRegions.2.2.2.1 (fun r => decide (eR r = r)) (fun x => by simp [← hreg]) (fun l => by
    have := hside l
    obtain ⟨a, b, hab⟩ : ∃ a b, c.sides l = s(a, b) := ⟨_, _, (Quot.out_eq (c.sides l)).symm⟩
    rw [Equiv.refl_apply, hab, Sym2.map_mk, Sym2.eq_iff] at this
    rw [hab, Sym2.map_mk, Sym2.mk_isDiag_iff, decide_eq_decide]
    rcases this with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact iff_of_true ha.symm hb.symm
    · rw [← ha, ← hb, eq_comm]) r (c.base none)
  simpa [← hbase] using this

/-- **A picture is determined by its record.**  An isotopy carries the closed arcs and the regions
of one picture to those with the same numbers of another picture with this record. -/
theorem IsNumbering.exists_isotopy (h : P.IsNumbering c L R) (h' : P'.IsNumbering c L' R') :
    ∃ f, P.IsIsotopy P' f ∧ (∀ l, f '' L l = L' l) ∧ ∀ r, f '' R r = R' r := by
  obtain ⟨f, hf, hfL⟩ := h.exists_isotopy_closed_arcs h'
  obtain ⟨eL, eR, he, hL, hR⟩ := (hf.isNumbering h).exists_isRenaming h'
  obtain rfl : eL = Equiv.refl _ := Equiv.ext fun l =>
    h'.closed_arcs.injOn (mem_univ _) (mem_univ _) ((hL l).trans (hfL l))
  exact ⟨f, hf, hfL, fun r => by rw [← hR, PlanarArcCode.eq_of_isRenaming he]⟩

/-- Two pictures with one record are isotopic. -/
theorem IsRecord.isotopic (h : P.IsRecord c) (h' : P'.IsRecord c) : P.Isotopic P' := by
  obtain ⟨L, R, h⟩ := h
  obtain ⟨L', R', h'⟩ := h'
  obtain ⟨f, hf, -⟩ := h.exists_isotopy h'
  exact ⟨f, hf⟩

end BarNatan.ArcPicture
