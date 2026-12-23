/-
The circles of a state are the closed curves of the smoothed plane diagram.
-/
import Canon.Lemmas.Checks.Diagram.CrossingBoxes
import Canon.Lemmas.Diagram.AlternatingStateGraph
import Canon.Lemmas.Manifold.ClosedCurveVelocity
import Canon.Lemmas.Manifold.DoublePointCurve
import Canon.Lemmas.StateCircles.ArcCircles

/-!
# The circles of a state in the plane

A state of a link diagram replaces every crossing by two arcs.  What is left is a set of disjoint
closed curves in the plane, the circles of the state.  `Diagram.PD.numCircles` counts them on the
code of the diagram, and `Diagram.PD.Circle` names them by the darts.  Here they are compared with
the plane picture: the crossings lie in disjoint boxes, and in every box the two branches are
replaced by two segments that join neighbouring ends of them.

## Main results

They lie in the namespace `Checks.PlaneStates`.

* `exists_stateCircles`: the circles of a state are disjoint simple closed curves, which make up the
  smoothed diagram; the circle through a dart contains the edge of the diagram along that dart, and
  the state graph joins the circles that contain the two arcs of a crossing.
* `nonempty_homeomorph_numCircles`: the smoothed diagram is homeomorphic to as many circles as the
  code counts.
-/

open Set Diagram

noncomputable section

namespace Checks.PlaneStates

variable {k : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram k} {comp : P.Dart → Fin k}
  {par : P.Dart → ℝ} {φ : P.Crossing → ℝ × ℝ → EuclideanSpace ℝ (Fin 2)}

/-- The end of an axis that a smoothing of the crossing joins to the end `l`.  The `B`-smoothing,
`b = true`, joins the ends of the horizontal axis, the overcrossing, to the next ends
counterclockwise, the `A`-smoothing to the next ends clockwise. -/
def partner (b : Bool) (l : ZMod 4) : ZMod 4 := if decide (l = 0 ∨ l = 2) = b then l + 1 else l - 1

/-- A smoothing joins neighbouring ends. -/
theorem partner_eq (b : Bool) (l : ZMod 4) : partner b l = l + 1 ∨ partner b l = l - 1 := by
  unfold partner
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- A smoothing joins the ends in pairs. -/
theorem partner_partner : ∀ b l, partner b (partner b l) = l := by decide

/-- A smoothing joins opposite ends to opposite ends. -/
theorem partner_add_two : ∀ b l, partner b (l + 2) = partner b l + 2 := by decide

/-- Every end is one of two ends that are joined, or opposite to one of them. -/
theorem eq_or_eq_partner :
    ∀ b l m, (m = l ∨ m = partner b l) ∨ m = l + 2 ∨ m = partner b l + 2 := by
  decide

/-- The segments from two opposite ends are the two arcs that replace a crossing. -/
theorem segment_partner (b : Bool) (l : ZMod 4) :
    (segment ℝ (axisEnd l) (axisEnd (partner b l)) = segment ℝ (1, 0) (0, if b then 1 else -1) ∧
      segment ℝ (axisEnd (l + 2)) (axisEnd (partner b (l + 2))) =
        segment ℝ (-1, 0) (0, if b then -1 else 1)) ∨
    segment ℝ (axisEnd l) (axisEnd (partner b l)) = segment ℝ (-1, 0) (0, if b then -1 else 1) ∧
      segment ℝ (axisEnd (l + 2)) (axisEnd (partner b (l + 2))) =
        segment ℝ (1, 0) (0, if b then 1 else -1) := by
  have h0 : segment ℝ (axisEnd 0) (axisEnd (partner b 0)) =
      segment ℝ (1, 0) (0, if b then 1 else -1) := by cases b <;> rfl
  have h2 : segment ℝ (axisEnd 2) (axisEnd (partner b 2)) =
      segment ℝ (-1, 0) (0, if b then -1 else 1) := by cases b <;> rfl
  have hp : ∀ m, segment ℝ (axisEnd (partner b m)) (axisEnd (partner b (partner b m))) =
      segment ℝ (axisEnd m) (axisEnd (partner b m)) := fun m => by
    rw [partner_partner, segment_symm]
  rcases eq_or_eq_partner b 0 l with (rfl | rfl) | rfl | rfl
  · exact Or.inl ⟨h0, h2⟩
  · rw [hp, ← partner_add_two, hp]
    exact Or.inl ⟨h0, h2⟩
  · exact Or.inr ⟨h2, h0⟩
  · rw [← partner_add_two, hp, ← partner_add_two, hp]
    exact Or.inr ⟨h2, h0⟩

/-- The two arcs that replace a crossing. -/
theorem iUnion_segment_partner (b : Bool) :
    ⋃ l, segment ℝ (axisEnd l) (axisEnd (partner b l)) =
      segment ℝ (1, 0) (0, if b then 1 else -1) ∪ segment ℝ (-1, 0) (0, if b then -1 else 1) := by
  refine subset_antisymm (iUnion_subset fun l => ?_) ?_
  · rcases segment_partner b l with h | h <;> rw [h.1]
    exacts [subset_union_left, subset_union_right]
  · rcases segment_partner b 0 with h | h <;> rw [← h.1, ← h.2] <;> refine union_subset ?_ ?_ <;>
      exact subset_iUnion_of_subset _ subset_rfl

/-- The smoothing of a state joins the ends of the half axes as `partner` says. -/
theorem smooth_snd_add {t : P.Crossing → ZMod 4}
    (ht : ∀ d, P.isOver d = true ↔ d.2 + t d.1 = 0 ∨ d.2 + t d.1 = 2) (s : P.State) (d : P.Dart) :
    (P.smooth s d).2 + t d.1 = partner (s d.1) (d.2 + t d.1) := by
  have h1 : P.isOver d = decide (d.2 + t d.1 = 0 ∨ d.2 + t d.1 = 2) := by
    rw [Bool.eq_iff_iff, ht, decide_eq_true_iff]
  unfold PD.smooth partner
  rw [h1]
  split_ifs
  · exact add_right_comm _ _ _
  · exact sub_add_eq_add_sub _ _ _

/-- **The circles of a state in the plane.**  Let `P` be the code of the plane diagram `D`, and let
the crossings lie in disjoint boxes, in which the diagram consists of the axes, the overcrossing
being horizontal.  Replace the diagram in every box by two segments: for the `B`-smoothing each end
of the overcrossing is joined to the next end counterclockwise, for the `A`-smoothing to the next
end clockwise.  The circles of the state are disjoint simple closed curves that make up this
picture.  The edge of a crossing in the state graph joins the circles that contain the two segments
there, and the circle through the dart `d` contains what lies outside the boxes of the edge of the
diagram that begins with `d`. -/
theorem exists_stateCircles (h : P.IsMarking o D comp par)
    (hφ : IsBoxSystem D (fun c => D (comp (c, 0)) (par (c, 0))) φ) (s : P.State) :
    ∃ γ : P.Circle s → Circle → EuclideanSpace ℝ (Fin 2), (∀ C, Continuous (γ C)) ∧
      (Function.Injective fun p : P.Circle s × Circle => γ p.1 p.2) ∧
      ⋃ C, range (γ C) = ((⋃ i, range (D i)) \ ⋃ c, φ c '' Icc (-1) 1) ∪
        ⋃ c, φ c '' (segment ℝ (1, 0) (0, if s c then 1 else -1) ∪
          segment ℝ (-1, 0) (0, if s c then -1 else 1)) ∧
      (∀ c, ∃ C₁ C₂, (P.stateGraph s).IsLink c C₁ C₂ ∧
        φ c '' segment ℝ (1, 0) (0, if s c then 1 else -1) ⊆ range (γ C₁) ∧
        φ c '' segment ℝ (-1, 0) (0, if s c then -1 else 1) ⊆ range (γ C₂)) ∧
      ∀ d, ∀ θ > 0, (∀ θ' ∈ Ioc 0 θ, D (comp d) (par d + o.sgn d * θ') ∉ D.crossings) →
        D (comp d) (par d + o.sgn d * θ) ∉ ⋃ c, φ c '' Icc (-1) 1 →
          D (comp d) (par d + o.sgn d * θ) ∈ range (γ (P.dartCircle s d)) := by
  obtain ⟨t, A, ht, hA0, hAe, hAA, hAb, hAD, hfree, hedge, hcover⟩ := exists_arcs h hφ
  have hsm := smooth_snd_add ht s
  have hinj : ∀ d d' : P.Dart, φ d.1 (axisEnd (d.2 + t d.1)) = φ d'.1 (axisEnd (d'.2 + t d'.1)) →
      d = d' := by
    intro d d' he
    obtain ⟨h1, h2⟩ := hφ.eq_of_eq (axisEnd_mem _) (axisEnd_mem _) he
    have h3 := axisEnd_injective h2
    rw [h1] at h3
    exact Prod.ext h1 (add_right_cancel h3)
  have hsq : ∀ l m (x : unitInterval), (AffineMap.lineMap (axisEnd l) (axisEnd m) (x : ℝ) : ℝ × ℝ) ∈
      Icc (-1 : ℝ × ℝ) 1 := fun l m x =>
    convex_square.lineMap_mem (axisEnd_mem l) (axisEnd_mem m) x.2
  let B : P.Dart → C(unitInterval, EuclideanSpace ℝ (Fin 2)) := fun d =>
    ⟨fun x => φ d.1 (AffineMap.lineMap (axisEnd (d.2 + t d.1))
      (axisEnd (partner (s d.1) (d.2 + t d.1))) (x : ℝ)), (hφ.contDiff d.1).continuous.comp
        (AffineMap.lineMap_continuous.comp continuous_subtype_val)⟩
  have hsys : StateCircles.IsArcSystem P.edgePerm (P.smoothPerm s)
      (fun d => φ d.1 (axisEnd (d.2 + t d.1))) A B := by
    have hA1 : ∀ d, A d 1 = φ (P.edge d).1 (axisEnd ((P.edge d).2 + t (P.edge d).1)) := fun d => by
      rw [← hA0, ← hAe d, unitInterval.symm_one]
    have hBs : ∀ d x, B (P.smooth s d) (unitInterval.symm x) = B d x := fun d x => by
      change φ (P.smooth s d).1 (AffineMap.lineMap (axisEnd ((P.smooth s d).2 + t (P.smooth s d).1))
        (axisEnd (partner (s (P.smooth s d).1) ((P.smooth s d).2 + t (P.smooth s d).1)))
          (unitInterval.symm x : ℝ)) = φ d.1 (AffineMap.lineMap _ _ (x : ℝ))
      rw [P.smooth_fst, hsm, partner_partner, unitInterval.coe_symm_eq,
        AffineMap.lineMap_apply_one_sub]
    have hB0 : ∀ d, B d 0 = φ d.1 (axisEnd (d.2 + t d.1)) := fun d => by
      change φ d.1 (AffineMap.lineMap _ _ (0 : ℝ)) = _
      rw [AffineMap.lineMap_apply_zero]
    refine ⟨fun d d' => hinj d d', fun d x y he => ?_, fun d x y he => ?_, hA0, hA1, hB0,
      fun d => ?_, fun d => ?_, fun d => ?_, fun d d' x y he => ?_, fun d d' x y he => ?_,
      fun d d' x y he => ⟨?_, ?_⟩⟩
    · exact ((hAA d d x y he).resolve_right fun h => P.edge_ne d h.symm).2.symm
    · refine Subtype.ext (AffineMap.lineMap_injective ℝ (fun h2 => ?_)
        (hφ.eq_of_eq (hsq _ _ x) (hsq _ _ y) he).2)
      have h3 := axisEnd_injective h2
      rcases partner_eq (s d.1) (d.2 + t d.1) with h4 | h4 <;> rw [h4] at h3
      · exact absurd (left_eq_add.1 h3) (by decide)
      · exact absurd (sub_eq_self.1 h3.symm) (by decide)
    · change B d 1 = φ (P.smooth s d).1 (axisEnd ((P.smooth s d).2 + t (P.smooth s d).1))
      rw [← hB0, ← hBs d, unitInterval.symm_one]
    · exact (unitInterval.symm_bijective.surjective.range_comp _).symm.trans
        (congrArg range (funext fun x => hAe d x))
    · exact (unitInterval.symm_bijective.surjective.range_comp _).symm.trans
        (congrArg range (funext fun x => hBs d x))
    · exact (hAA d d' x y he).imp And.left id
    · obtain ⟨h1, h2⟩ := hφ.eq_of_eq (hsq _ _ x) (hsq _ _ y) he
      rw [← h1] at h2
      rcases eq_or_eq_partner (s d.1) (d.2 + t d.1) (d'.2 + t d.1) with (h3 | h3) | h3 | h3
      · exact Or.inl (Prod.ext h1.symm (add_right_cancel h3))
      · refine Or.inr (Prod.ext (h1.symm.trans (P.smooth_fst s d).symm) ?_)
        rw [← hsm] at h3
        exact add_right_cancel h3
      · rw [h3, partner_add_two] at h2
        exact absurd h2 (lineMap_ne_lineMap_add_two (partner_eq _ _) _ _)
      · rw [h3, partner_add_two, partner_partner,
          ← AffineMap.lineMap_apply_one_sub (axisEnd (d.2 + t d.1 + 2))] at h2
        exact absurd h2 (lineMap_ne_lineMap_add_two (partner_eq _ _) _ _)
    · exact hAb d x (mem_iUnion.2 ⟨d'.1, _, hsq _ _ y, he.symm⟩)
    · obtain ⟨u, hu⟩ := hAD d ⟨x, he⟩
      exact (eq_zero_or_eq_one_of_lineMap (partner_eq _ _) (hφ.axes d'.1 _ (hsq _ _ y)
        (mem_iUnion.2 ⟨comp d, u, hu⟩))).imp (fun h => Subtype.ext h) fun h => Subtype.ext h
  obtain ⟨γ, hγ, hγi, hγu, hγm⟩ : ∃ γ : Quotient (StateCircles.circleSetoid P.edge (P.smooth s)) →
      Circle → EuclideanSpace ℝ (Fin 2), (∀ q, Continuous (γ q)) ∧
        (Function.Injective fun p : Quotient (StateCircles.circleSetoid P.edge (P.smooth s)) ×
          Circle => γ p.1 p.2) ∧ ⋃ q, range (γ q) = (⋃ d, range (A d)) ∪ ⋃ d, range (B d) ∧
        ∀ d, range (A d) ∪ range (B d) ⊆ range (γ (Quotient.mk _ d)) :=
    hsys.exists_circles P.edge_edge P.edge_ne (P.smooth_involutive s) (P.smooth_ne s)
  have hB : ∀ d, range (B d) = φ d.1 '' segment ℝ (axisEnd (d.2 + t d.1))
      (axisEnd (partner (s d.1) (d.2 + t d.1))) := fun d => by
    rw [segment_eq_image_lineMap, image_image, image_eq_range]
    rfl
  have hunion : ⋃ d, range (B d) = ⋃ c, φ c '' (segment ℝ (1, 0) (0, if s c then 1 else -1) ∪
      segment ℝ (-1, 0) (0, if s c then -1 else 1)) := by
    simp only [hB, ← iUnion_segment_partner, image_iUnion]
    refine subset_antisymm (iUnion_subset fun d => ?_) (iUnion₂_subset fun c l => ?_)
    · exact subset_iUnion₂_of_subset d.1 (d.2 + t d.1) subset_rfl
    · refine subset_iUnion_of_subset (c, l - t c) ?_
      rw [sub_add_cancel]
  obtain ⟨e⟩ : Nonempty (Fin P.loops ≃ {i // ∀ u, D i u ∉ D.crossings}) :=
    ⟨(Finite.equivFinOfCardEq h.loops_eq.symm).symm⟩
  have hδ : ∀ i, (∀ u, D i u ∉ D.crossings) → Function.Injective (Manifold.circleDescent (D i)) :=
    fun i hi => (Manifold.injective_circleDescent_iff (D.periodic i)).2 fun u v he => by
      by_contra hne
      exact hi u ⟨i, i, u, v, rfl, he.symm, fun h => hne h.2⟩
  have hδr : ∀ i, range (Manifold.circleDescent (D i)) = range (D i) := fun i => by
    rw [← Manifold.isQuotientMap_circleExp.surjective.range_comp,
      Manifold.circleDescent_comp_circleExp (D.periodic i)]
  have hout : ∀ q z, ∀ i, (∀ u, D i u ∉ D.crossings) → γ q z ∉ range (D i) := by
    intro q z i hi hz
    refine disjoint_left.1 (hfree i hi) hz ?_
    have h1 : γ q z ∈ (⋃ d, range (A d)) ∪ ⋃ d, range (B d) := hγu ▸ mem_iUnion.2 ⟨q, z, rfl⟩
    refine h1.imp_right fun h2 => ?_
    obtain ⟨d, x, hx⟩ := mem_iUnion.1 h2
    exact mem_iUnion.2 ⟨d.1, _, hsq _ _ x, hx⟩
  set G := Sum.elim γ fun l => Manifold.circleDescent (D (e l)) with hG
  have hGc : ∀ x, Continuous (G x) := by
    rintro (q | l)
    · exact hγ q
    · refine Manifold.isQuotientMap_circleExp.continuous_iff.2 ?_
      rw [hG, Sum.elim_inr, Manifold.circleDescent_comp_circleExp (D.periodic _)]
      exact (D.contDiff _).continuous
  have hGi : Function.Injective fun p : (_ ⊕ Fin P.loops) × Circle => G p.1 p.2 := by
    rintro ⟨q | l, z⟩ ⟨q' | l', z'⟩ he
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (@hγi (q, z) (q', z') he)
      rfl
    · exact absurd (hδr (e l') ▸ ⟨z', he.symm⟩) (hout q z _ (e l').2)
    · exact absurd (hδr (e l) ▸ ⟨z, he⟩) (hout q' z' _ (e l).2)
    · change D (e l) _ = D (e l') _ at he
      obtain rfl : l = l' := by
        by_contra hne
        refine (e l).2 _ ⟨_, _, _, _, rfl, he.symm, fun h => hne ?_⟩
        exact e.injective (Subtype.ext h.1)
      exact congrArg _ (hδ _ (e l).2 he)
  refine ⟨fun C => G (P.circleEquiv s C), fun C => hGc _,
    hGi.comp ((P.circleEquiv s).injective.prodMap Function.injective_id), ?_, fun c => ?_,
    fun d θ hθ hc hb => ?_⟩
  · rw [(P.circleEquiv s).surjective.iUnion_comp fun x => range (G x), iUnion_sum]
    change (⋃ q, range (γ q)) ∪ ⋃ l, range (Manifold.circleDescent (D (e l))) = _
    simp only [hγu, hunion, hδr]
    refine subset_antisymm (union_subset (union_subset (iUnion_subset fun d => ?_)
      subset_union_right) (iUnion_subset fun l => ?_)) (union_subset ?_ ?_)
    · rintro _ ⟨x, rfl⟩
      by_cases hx : A d x ∈ ⋃ c, φ c '' Icc (-1) 1
      · right
        rw [← hunion]
        rcases hAb d x hx with rfl | rfl
        · exact mem_iUnion.2 ⟨d, 0, (hsys.right_zero d).trans (hsys.left_zero d).symm⟩
        · exact mem_iUnion.2 ⟨P.edge d, 0, (hsys.right_zero _).trans (hsys.left_one d).symm⟩
      · exact Or.inl ⟨mem_iUnion.2 ⟨comp d, hAD d ⟨x, rfl⟩⟩, hx⟩
    · refine fun x hx => Or.inl ⟨mem_iUnion.2 ⟨_, hx⟩, fun hb => ?_⟩
      exact disjoint_left.1 (hfree _ (e l).2) hx (Or.inr hb)
    · rintro x ⟨hx, hb⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      by_cases hf : ∀ u, D i u ∉ D.crossings
      · refine Or.inr (mem_iUnion.2 ⟨e.symm ⟨i, hf⟩, ?_⟩)
        rwa [e.apply_symm_apply]
      · push Not at hf
        exact Or.inl (Or.inl (hcover i hf ⟨hi, hb⟩))
    · exact fun x hx => Or.inl (Or.inr hx)
  · have hd : ∀ d, φ d.1 '' segment ℝ (axisEnd (d.2 + t d.1)) (axisEnd (partner (s d.1)
        (d.2 + t d.1))) ⊆ range (G (P.circleEquiv s (P.dartCircle s d))) := fun d => by
      rw [P.circleEquiv_dartCircle, ← hB]
      exact fun x hx => hγm d (Or.inr hx)
    have h0 := hd (c, 0)
    have h2 := hd (c, 2)
    rw [show (c, (2 : ZMod 4)).2 + t c = 0 + t c + 2 by ring] at h2
    rcases segment_partner (s c) (0 + t c) with h | h <;> rw [h.1] at h0 <;> rw [h.2] at h2
    exacts [⟨_, _, rfl, h0, h2⟩, ⟨_, _, Sym2.eq_swap, h2, h0⟩]
  · change _ ∈ range (G (P.circleEquiv s (P.dartCircle s d)))
    rw [P.circleEquiv_dartCircle]
    exact hγm d (Or.inl (hedge d θ hθ hc hb))

/-- **The number of circles of a state.**  The plane diagram with every crossing smoothed as the
state says is homeomorphic to `P.numCircles s` disjoint circles. -/
theorem nonempty_homeomorph_numCircles (h : P.IsMarking o D comp par)
    (hφ : IsBoxSystem D (fun c => D (comp (c, 0)) (par (c, 0))) φ) (s : P.State) :
    Nonempty (Fin (P.numCircles s) × Circle ≃ₜ ↥(((⋃ i, range (D i)) \ ⋃ c, φ c '' Icc (-1) 1) ∪
      ⋃ c, φ c '' (segment ℝ (1, 0) (0, if s c then 1 else -1) ∪
        segment ℝ (-1, 0) (0, if s c then -1 else 1)))) := by
  obtain ⟨γ, hγ, hγi, hγu, -⟩ := exists_stateCircles h hφ s
  rw [← hγu]
  exact StateCircles.nonempty_homeomorph_iUnion_range hγ hγi (P.natCard_circle_eq_numCircles s)

end Checks.PlaneStates
