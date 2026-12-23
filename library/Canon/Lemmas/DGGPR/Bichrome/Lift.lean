import Canon.DGGPR.StateSpace.BichromeGraph
import Canon.Lemmas.DGGPR.Bichrome.Labels
import Canon.Lemmas.RibbonGraph.LegDirection
import Canon.Lemmas.RibbonGraph.MixedColours

/-!
# Bichrome graphs with labels on the red cycles

The red cycles of a bichrome graph get labels, which are functions on a type `K`. So the graph
becomes one with colours in the families indexed by `K`: blue edges keep constant families, and a
red edge has the function of its cycle as its colour.

## Main definitions

* `DGGPR.IsCycleLabel`: functions on space which are constant on each red cycle.
* `DGGPR.IsBichrome.lift`: the graph with these labels.

## Main results

* `DGGPR.IsBichrome.figure_lift`: its figure, point by point.
* `DGGPR.IsBichrome.isLabelled_of_lift`: the labelled graphs from the lifted one.
* `DGGPR.AreCycles.exists_label`: one label for each red cycle.
* `Supplements.Bichrome.figure_eq_of_lift`: the bichrome graph from the lifted one.
-/

open CategoryTheory LatticeConjectures.Skein MonoidalCategory RibbonGraphB Set

universe v u

noncomputable section

namespace DGGPR

open BichromeColour

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {A B : Boundary (BichromeColour C)} {D : Diagram A B}

/-! ### Red cycles -/

/-- The red edges belong to the red part. -/
theorem strand_mem_redPart {r : Fin D.graph.ribbons} (hr : D.colouring.ribbon r = red C) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : D.strand r s ∈ redPart D.figure :=
  ⟨_, ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, hr, .inl rfl⟩

/-- A red edge is attached to a coupon at a point of the coupon. -/
theorem exists_strand_eq_plaque {c : Fin D.graph.coupons} {top : Bool}
    {b : Fin D.graph.ribbons × Bool} (hb : b ∈ D.graph.legs c top) :
    ∃ q ∈ unitSquare, D.strand b.1 (level b.2) = D.plaque c q := by
  obtain ⟨x, hx, hleg, -⟩ := D.exists_isLegAt hb
  exact ⟨_, Diagram.mem_unitSquare_level hx top, hleg⟩

/-- The coupons with red edges belong to the red part. -/
theorem plaque_mem_redPart {c : Fin D.graph.coupons} {top : Bool} {b : Fin D.graph.ribbons × Bool}
    (hb : b ∈ D.graph.legs c top) (hr : D.colouring.ribbon b.1 = red C) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) : D.plaque c q ∈ redPart D.figure := by
  obtain ⟨q', hq', e⟩ := exists_strand_eq_plaque hb
  exact ⟨_, ⟨b.1, level b.2, Diagram.level_mem _, 1, one_pos, 1, one_pos, 0, rfl⟩, hr,
    .inr ⟨_, ⟨c, rfl⟩, ⟨⟨q', hq'⟩, e.symm⟩, ⟨⟨q, hq⟩, rfl⟩⟩⟩

/-- A coupon in the red part has a red edge. -/
theorem exists_red_leg {c : Fin D.graph.coupons} {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (h : D.plaque c q ∈ redPart D.figure) :
    ∃ top, ∃ b ∈ D.graph.legs c top, D.colouring.ribbon b.1 = red C := by
  obtain ⟨_, ⟨r, s, hs, a, -, b, -, γ, rfl⟩, hr, h⟩ := h
  obtain ⟨q', hq', e⟩ : ∃ q ∈ unitSquare, D.strand r s = D.plaque c q := by
    rcases h with h | ⟨_, ⟨c', rfl⟩, ⟨q', hq'⟩, ⟨q'', hq''⟩⟩
    · exact ⟨q, hq, h⟩
    · obtain ⟨rfl, -⟩ := D.plaque_injective c' c q'' q q''.2 hq hq''
      exact ⟨q', q'.2, hq'.symm⟩
  obtain ⟨e, top, hl, -⟩ := D.strand_plaque r c s q' hs hq' e
  exact ⟨top, _, hl, hr⟩

theorem zero_mem_unitSquare : (0 : ℝ × ℝ) ∈ unitSquare :=
  ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩

/-- The function `l` on space is constant on each red cycle of `D`. -/
def IsCycleLabel {L : Type*} (D : Diagram A B) (l : ℝ × ℝ × ℝ → L) : Prop :=
  ∀ p ∈ redPart D.figure, ∀ q ∈ connectedComponentIn (redPart D.figure) p, l q = l p

namespace IsCycleLabel

variable {L : Type*} {l : ℝ × ℝ × ℝ → L} (hl : IsCycleLabel D l)

include hl

/-- A red edge has one label. -/
theorem strand {r : Fin D.graph.ribbons} (hr : D.colouring.ribbon r = red C) {s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) :
    l (D.strand r s) = l (D.strand r s') :=
  hl _ (strand_mem_redPart hr hs') _ <| (isPreconnected_Icc.image _
    (D.strand_contDiff r).continuous.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ hs') (by rintro _ ⟨s, h, rfl⟩; exact strand_mem_redPart hr h)
      (mem_image_of_mem _ hs)

/-- A coupon with red edges has one label. -/
theorem plaque {c : Fin D.graph.coupons} {top : Bool} {b : Fin D.graph.ribbons × Bool}
    (hb : b ∈ D.graph.legs c top) (hr : D.colouring.ribbon b.1 = red C) {q q' : ℝ × ℝ}
    (hq : q ∈ unitSquare) (hq' : q' ∈ unitSquare) : l (D.plaque c q) = l (D.plaque c q') :=
  hl _ (plaque_mem_redPart hb hr hq') _ <| ((isPreconnected_Icc.prod isPreconnected_Icc).image _
    (D.plaque_contDiff c).continuous.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ hq') (by rintro _ ⟨q, h, rfl⟩; exact plaque_mem_redPart hb hr h)
      (mem_image_of_mem _ hq)

/-- A coupon has the label of its red edges. -/
theorem strand_eq_plaque {c : Fin D.graph.coupons} {top : Bool} {b : Fin D.graph.ribbons × Bool}
    (hb : b ∈ D.graph.legs c top) (hr : D.colouring.ribbon b.1 = red C) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    l (D.strand b.1 s) = l (D.plaque c q) := by
  obtain ⟨q', hq', e⟩ := exists_strand_eq_plaque hb
  exact (hl.strand hr hs (Diagram.level_mem b.2)).trans
    ((congrArg l e).trans (hl.plaque hb hr hq' hq))

end IsCycleLabel

/-! ### The lifted graph -/

variable {K : Type u}

omit [MonoidalCategory C] [RigidCategory C] in
/-- Blue colours do not depend on the labels. -/
theorem relabel_blue (x : K → C) (V : C) :
    (relabel x).obj (blue V) = (Functor.const (Discrete K)).obj V :=
  rfl

omit [MonoidalCategory C] [RigidCategory C] in
/-- Families of morphisms are equal when their members are. -/
theorem discreteArrow_ext {f g : Arrow (Discrete K ⥤ C)}
    (h : ∀ a, Arrow.mk (f.hom.app a) = Arrow.mk (g.hom.app a)) : f = g := by
  obtain ⟨S, T, f⟩ := f
  obtain ⟨S', T', g⟩ := g
  obtain rfl : S = S' := Discrete.functor_ext fun a => congrArg (·.left) (h ⟨a⟩)
  obtain rfl : T = T' := Discrete.functor_ext fun a => congrArg (·.right) (h ⟨a⟩)
  obtain rfl : f = g := NatTrans.ext (funext fun a => Arrow.mk_injective _ _ (h a))
  rfl

variable {A' B' : Boundary (Discrete K ⥤ C)} {l : ℝ × ℝ × ℝ → K → C}

/-- The label of each edge and coupon of a bichrome graph. -/
def IsBichrome.mixData (hD : IsBichrome i D) (hl : IsCycleLabel D l)
    (hA : ∃ x : K → C, A'.pts = mapPt (relabel x) '' A.pts)
    (hB : ∃ x : K → C, B'.pts = mapPt (relabel x) '' B.pts) :
    MixData (relabel : (K → C) → _) D A' B' where
  ribbon r := l (D.strand r 0)
  coupon c := l (D.plaque c 0)
  agree c top b hb := by
    rcases hD.ribbon b.1 with hr | ⟨V, hV⟩
    · rw [hl.strand_eq_plaque hb hr ⟨le_rfl, zero_le_one⟩ zero_mem_unitSquare]
    · rw [hV, relabel_blue, relabel_blue]
  bottom_pts := hA
  top_pts := hB
  free b hb x := by
    obtain ⟨V, hV⟩ := hD.boundary b hb
    rw [hV, relabel_blue, relabel_blue]

/-- **A bichrome graph with labels on the red cycles.** -/
def IsBichrome.lift (hD : IsBichrome i D) (hl : IsCycleLabel D l)
    (hA : ∃ x : K → C, A'.pts = mapPt (relabel x) '' A.pts)
    (hB : ∃ x : K → C, B'.pts = mapPt (relabel x) '' B.pts) : Diagram A' B' :=
  (hD.mixData hl hA hB).diagram fun x => isStrictOnObjects_relabel x

/-- The new colour of an edge does not depend on the point of the edge. -/
theorem IsBichrome.relabel_strand (hD : IsBichrome i D) (hl : IsCycleLabel D l) {r} {s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) :
    (relabel (l (D.strand r s))).obj (D.colouring.ribbon r) =
      (relabel (l (D.strand r s'))).obj (D.colouring.ribbon r) := by
  rcases hD.ribbon r with hr | ⟨V, hV⟩
  · rw [hl.strand hr hs hs']
  · rw [hV, relabel_blue, relabel_blue]

/-- The new colour of a coupon does not depend on the point of the coupon. -/
theorem IsBichrome.relabel_plaque (hD : IsBichrome i D) (hl : IsCycleLabel D l) {c} {q q' : ℝ × ℝ}
    (hq : q ∈ unitSquare) (hq' : q' ∈ unitSquare) :
    (relabel (l (D.plaque c q))).mapArrow.obj (Arrow.mk (D.colouring.coupon c)) =
      (relabel (l (D.plaque c q'))).mapArrow.obj (Arrow.mk (D.colouring.coupon c)) := by
  rcases hD.coupon c with ⟨-, f, hf⟩ | ⟨h, -, -⟩ | ⟨-, h, -⟩
  · exact discreteArrow_ext fun a => (hf _).trans (hf _).symm
  all_goals
    obtain ⟨b, hb, h2⟩ := List.mem_map.1 (h.symm ▸ List.mem_cons_self)
    rw [hl.plaque hb (congrArg Prod.fst h2) hq hq']

/-- **The figure of the lifted graph**: the colours are lifted point by point. -/
theorem IsBichrome.figure_lift (hD : IsBichrome i D) (hl : IsCycleLabel D l)
    (hA : ∃ x : K → C, A'.pts = mapPt (relabel x) '' A.pts)
    (hB : ∃ x : K → C, B'.pts = mapPt (relabel x) '' B.pts) (q : unitSquare) :
    (hD.lift hl hA hB).figure =
      ((fun z => (z.1, z.2.1, z.2.2.1, (relabel (l z.1)).obj z.2.2.2)) '' D.figure.1,
        (fun w => (w.1, (relabel (l (w.1 q))).mapArrow.obj w.2)) '' D.figure.2) := by
  have hr : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (relabel (l (D.strand r 0))).obj (D.colouring.ribbon r) =
      (relabel (l (D.strand r s))).obj (D.colouring.ribbon r) := fun r s hs =>
    hD.relabel_strand hl ⟨le_rfl, zero_le_one⟩ hs
  have hc : ∀ c, (relabel (l (D.plaque c 0))).mapArrow.obj (Arrow.mk (D.colouring.coupon c)) =
      (relabel (l (D.plaque c q))).mapArrow.obj (Arrow.mk (D.colouring.coupon c)) := fun c =>
    hD.relabel_plaque hl zero_mem_unitSquare q.2
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun w => ⟨?_, ?_⟩)
  · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
    exact ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩,
      Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (hr r s hs).symm))⟩
  · rintro ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
    exact ⟨r, s, hs, a, ha, b, hb, c, Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (hr r s hs).symm))⟩
  · rintro ⟨c, rfl⟩
    exact ⟨_, ⟨c, rfl⟩, Prod.ext rfl
      (((hD.mixData hl hA hB).mk_colouring_coupon (fun x => isStrictOnObjects_relabel x) c).trans
        (hc c)).symm⟩
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
    exact ⟨c, Prod.ext rfl
      (((hD.mixData hl hA hB).mk_colouring_coupon (fun x => isStrictOnObjects_relabel x) c).trans
        (hc c))⟩

/-- **The labelled graphs** are the members of the lifted graph. -/
theorem IsBichrome.isLabelled_of_lift (hD : IsBichrome i D) (hl : IsCycleLabel D l)
    (hA : ∃ x : K → C, A'.pts = mapPt (relabel x) '' A.pts)
    (hB : ∃ x : K → C, B'.pts = mapPt (relabel x) '' B.pts) {n : ℕ}
    {Z : Fin n → Set (ℝ × ℝ × ℝ)} (hZ : AreCycles D.figure Z) {X : Fin n → C} {a : K}
    (hX : ∀ j, ∀ p ∈ Z j, l p a = X j) {S : Figure C}
    (h : S = mapSpaceFigure ((evaluation (Discrete K) C).obj ⟨a⟩) (hD.lift hl hA hB).figure) :
    IsLabelled D.figure Z X S := by
  rw [hD.figure_lift hl hA hB ⟨0, zero_mem_unitSquare⟩] at h
  have hmem : ∀ p ∈ redPart D.figure, ∃ j, p ∈ Z j := fun p hp => by
    obtain ⟨j, hj⟩ := hZ.2.superset (mem_image_of_mem _ hp)
    exact ⟨j, hj ▸ mem_connectedComponentIn hp⟩
  have hsub : ∀ j, Z j ⊆ redPart D.figure := fun j => by
    obtain ⟨x, -, e⟩ := hZ.2.subset (mem_range_self j)
    exact e ▸ connectedComponentIn_subset _ _
  constructor <;> rw [h]
  · ext z
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z.2.2.2, l z.1 a, hz, fun j hj => hX j _ hj, rfl⟩
    · obtain ⟨p, τ, ν, W⟩ := z
      rintro ⟨c, Y, hz, hY, rfl⟩
      refine ⟨_, ⟨_, hz, rfl⟩, Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))⟩
      have hz' := hz
      obtain ⟨r, s, hs, _, _, _, _, _, e⟩ := hz
      obtain rfl : c = D.colouring.ribbon r := congrArg (fun z => z.2.2.2) e
      rcases hD.ribbon r with hr | ⟨V, hV⟩
      · obtain ⟨j, hj⟩ := hmem p ⟨_, hz', hr, .inl rfl⟩
        exact congrArg (fun Y => (D.colouring.ribbon r).obj ⟨Y⟩) ((hX j p hj).trans (hY j hj).symm)
      · simp only [hV]
        rfl
  · ext w
    constructor
    · rintro ⟨_, ⟨_, ⟨c, rfl⟩, rfl⟩, rfl⟩
      refine ⟨_, l (D.plaque c 0) a, ⟨c, rfl⟩, fun j q hq => ?_, rfl⟩
      obtain ⟨top, b, hb, hr⟩ := exists_red_leg q.2 (hsub j hq)
      rw [hl.plaque hb hr zero_mem_unitSquare q.2]
      exact hX j _ hq
    · obtain ⟨κ, f'⟩ := w
      rintro ⟨f, Y, ⟨c, hc⟩, hY, rfl⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
      refine ⟨_, ⟨_, ⟨c, rfl⟩, rfl⟩, Prod.ext rfl ?_⟩
      rcases hD.coupon c with ⟨-, f, hf⟩ | ⟨h, -, -⟩ | ⟨-, h, -⟩
      · exact (hf _).trans (hf _).symm
      all_goals
        obtain ⟨b, hb, h2⟩ := List.mem_map.1 (h.symm ▸ List.mem_cons_self)
        obtain ⟨j, hj⟩ := hmem _ (plaque_mem_redPart hb (congrArg Prod.fst h2) zero_mem_unitSquare)
        rw [hY j ⟨0, zero_mem_unitSquare⟩ hj, ← hX j _ hj]
        rfl

/-- **One label for each red cycle.** -/
theorem AreCycles.exists_label {n : ℕ} {Z : Fin n → Set (ℝ × ℝ × ℝ)} (hZ : AreCycles D.figure Z) :
    ∃ l : ℝ × ℝ × ℝ → (Fin n → C) → C, IsCycleLabel D l ∧ ∀ j, ∀ p ∈ Z j, l p = fun X => X j := by
  classical
  have huniq : ∀ j j' p, p ∈ Z j → p ∈ Z j' → j = j' := fun j j' p hj hj' => hZ.1 <| by
    obtain ⟨x, hx, e⟩ := hZ.2.subset (mem_range_self j)
    obtain ⟨x', hx', e'⟩ := hZ.2.subset (mem_range_self j')
    rw [← e] at hj ⊢
    rw [← e'] at hj' ⊢
    exact (connectedComponentIn_eq hj).trans (connectedComponentIn_eq hj').symm
  have hl : ∀ j, ∀ p ∈ Z j, (fun X : Fin n → C => if h : ∃ j, p ∈ Z j then X h.choose else 𝟙_ C) =
      fun X => X j := fun j p hp => funext fun X => by
    have h : ∃ j, p ∈ Z j := ⟨j, hp⟩
    rw [dif_pos h, huniq _ _ p h.choose_spec hp]
  refine ⟨fun p X => if h : ∃ j, p ∈ Z j then X h.choose else 𝟙_ C, fun p hp q hq => ?_, hl⟩
  obtain ⟨j, hj⟩ := hZ.2.superset (mem_image_of_mem _ hp)
  exact (hl j q (hj ▸ hq)).trans (hl j p (hj ▸ mem_connectedComponentIn hp)).symm

end DGGPR

namespace Supplements.Bichrome

open DGGPR DGGPR.BichromeColour

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {A B : Boundary (BichromeColour C)} {D : Diagram A B} {K : Type u}
  {A' B' : Boundary (Discrete K ⥤ C)} {l : ℝ × ℝ × ℝ → K → C}

/-- **The bichrome graph from the lifted one**: for some points of `K`, one for each label, all red
cycles have this label. -/
theorem figure_eq_of_lift (hD : IsBichrome i D) (hl : IsCycleLabel D l)
    (hA : ∃ x : K → C, A'.pts = mapPt (relabel x) '' A.pts)
    (hB : ∃ x : K → C, B'.pts = mapPt (relabel x) '' B.pts) {s : C → K}
    (hs : ∀ p ∈ redPart D.figure, ∀ Y, l p (s Y) = Y) :
    D.figure = mapSpaceFigure (relabel s) (hD.lift hl hA hB).figure := by
  rw [hD.figure_lift hl hA hB ⟨0, zero_mem_unitSquare⟩]
  simp only [mapSpaceFigure, image_image]
  refine Prod.ext ((image_id' _).symm.trans (image_congr fun z hz => ?_))
    ((image_id' _).symm.trans (image_congr fun w hw => ?_))
  · refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
    have hz' := hz
    obtain ⟨r, t, ht, _, _, _, _, _, rfl⟩ := hz
    rcases hD.ribbon r with hr | ⟨V, hV⟩
    · exact Discrete.functor_ext fun Y => congrArg (fun Y => (D.colouring.ribbon r).obj ⟨Y⟩)
        (hs _ (strand_mem_redPart hr ht) Y).symm
    · simp only [hV]
      rfl
  · obtain ⟨c, rfl⟩ := hw
    refine Prod.ext rfl (discreteArrow_ext fun Y => ?_)
    rcases hD.coupon c with ⟨-, f, hf⟩ | ⟨h, -, -⟩ | ⟨-, h, -⟩
    · exact (hf _).trans (hf _).symm
    all_goals
      obtain ⟨b, hb, h2⟩ := List.mem_map.1 (h.symm ▸ List.mem_cons_self)
      exact congrArg (fun Y => Arrow.mk ((D.colouring.coupon c).app ⟨Y⟩))
        (hs _ (plaque_mem_redPart hb (congrArg Prod.fst h2) zero_mem_unitSquare) Y.as).symm

end Supplements.Bichrome

end
