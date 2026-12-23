/-
Diagrams of tagged colours without their invisible parts.
-/
import Canon.Lemmas.FieldTheoryResults.RTDefect.Proofs.Erasure.Figure
import Canon.RibbonGraph.Deformation

/-!
# Erasing the invisible parts of a diagram

A diagram with a pure figure keeps its visible ribbons and its kept coupons.  The legs of a kept
coupon are visible and those of the others invisible, so what is kept is a diagram; its figure is
the erased figure, and deformable diagrams have deformable erasures.

## Main definitions

* `FieldTheoryResults.RTDefect.Tagged.keptGraph`: the graph of the visible ribbons and kept coupons.
* `FieldTheoryResults.RTDefect.Tagged.eraseDiagram`: the erased diagram.

## Main results

* `FieldTheoryResults.RTDefect.Tagged.figure_eraseDiagram`: its figure is the erased figure.
* `FieldTheoryResults.RTDefect.Tagged.isDeformableTo_eraseDiagram`: erasing respects deformations.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open LatticeConjectures.Skein (mapPt)
open scoped ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect.Tagged

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {Γ : RibbonGraphB} (K : Γ.Colouring (Tagged C))

/-- The colours are pure. -/
def IsPureColouring : Prop :=
  (∀ r, IsTag (K.ribbon r)) ∧ ∀ c, IsPureArrow (Arrow.mk (K.coupon c))

/-- The visible ribbons, counted. -/
abbrev KeptRibbon : Type :=
  {r : Fin Γ.ribbons // (K.ribbon r).visible = true}

open Classical in
/-- The ribbon behind a kept ribbon. -/
def ribbonIdx (i : Fin (Fintype.card (KeptRibbon K))) : Fin Γ.ribbons :=
  ((Fintype.equivFin (KeptRibbon K)).symm i).1

open Classical in
/-- The coupon behind a kept coupon. -/
def couponIdx (i : Fin (Fintype.card {c : Fin Γ.coupons // IsKept (Arrow.mk (K.coupon c))})) :
    Fin Γ.coupons :=
  ((Fintype.equivFin {c : Fin Γ.coupons // IsKept (Arrow.mk (K.coupon c))}).symm i).1

omit [RightRigidCategory C] in
/-- The tags of the product of a list of objects with the tags of a leg. -/
theorem any_of_tensorList {α : Type*} (l : List α) (g : α → Tagged C) {t : Tagged C → Bool}
    (ht : ∀ m : List (Tagged C), t (tensorList m) = m.any t)
    (h : t (tensorList (l.map g)) = false) {a : α} (ha : a ∈ l) : t (g a) = false := by
  rw [ht, List.any_map] at h
  simpa using List.any_eq_false.1 h a ha

/-- The colour of a leg has the tags of its ribbon. -/
theorem tags_legColour (b : Fin Γ.ribbons × Bool) (below : Bool) :
    (Γ.legColour K.ribbon below b).visible = (K.ribbon b.1).visible ∧
      (Γ.legColour K.ribbon below b).invisible = (K.ribbon b.1).invisible := by
  simp only [legColour]
  split <;> exact ⟨rfl, rfl⟩

variable {K}

/-- A ribbon is injectively named by its number among the kept ones. -/
theorem ribbonIdx_injective : Function.Injective (ribbonIdx K) :=
  Subtype.val_injective.comp (Equiv.injective _)

/-- A coupon is injectively named by its number among the kept ones. -/
theorem couponIdx_injective : Function.Injective (couponIdx K) :=
  Subtype.val_injective.comp (Equiv.injective _)

/-- A kept ribbon is visible. -/
theorem visible_ribbonIdx (i : Fin (Fintype.card (KeptRibbon K))) :
    (K.ribbon (ribbonIdx K i)).visible = true :=
  ((Fintype.equivFin (KeptRibbon K)).symm i).2

/-- A coupon with a number is kept. -/
theorem isKept_couponIdx (i) : IsKept (Arrow.mk (K.coupon (couponIdx K i))) := by
  classical
  exact ((Fintype.equivFin {c : Fin Γ.coupons // IsKept (Arrow.mk (K.coupon c))}).symm i).2

/-- Every visible ribbon has a number. -/
theorem exists_ribbonIdx_eq {r : Fin Γ.ribbons} (h : (K.ribbon r).visible = true) :
    ∃ i, ribbonIdx K i = r :=
  ⟨Fintype.equivFin (KeptRibbon K) ⟨r, h⟩, by simp [ribbonIdx]⟩

/-- Every kept coupon has a number. -/
theorem exists_couponIdx_eq {c : Fin Γ.coupons} (h : IsKept (Arrow.mk (K.coupon c))) :
    ∃ i, couponIdx K i = c := by
  classical
  exact ⟨Fintype.equivFin {c : Fin Γ.coupons // IsKept (Arrow.mk (K.coupon c))} ⟨c, h⟩,
    by simp [couponIdx]⟩

/-- The legs of a kept coupon are visible. -/
theorem IsPureColouring.visible_leg (hK : IsPureColouring K) {c : Fin Γ.coupons}
    (hc : IsKept (Arrow.mk (K.coupon c))) {top : Bool} {b : Fin Γ.ribbons × Bool}
    (hb : b ∈ Γ.legs c top) : (K.ribbon b.1).visible = true := by
  have h : (K.ribbon b.1).invisible = false := by
    rw [← (tags_legColour K b (!top)).2]
    refine any_of_tensorList (t := Tagged.invisible) _ _ invisible_tensorList ?_ hb
    cases top
    · exact hc.1
    · exact hc.2
  have ht := hK.1 b.1
  rw [IsTag, h] at ht
  simpa using ht.symm

/-- The legs of any other coupon are invisible. -/
theorem IsPureColouring.isKept_of_visible_leg (hK : IsPureColouring K) {c : Fin Γ.coupons}
    {top : Bool} {b : Fin Γ.ribbons × Bool} (hb : b ∈ Γ.legs c top)
    (hv : (K.ribbon b.1).visible = true) : IsKept (Arrow.mk (K.coupon c)) := by
  refine (hK.2 c).resolve_right fun ⟨hl, hr, _⟩ => ?_
  have h : (K.ribbon b.1).visible = false := by
    rw [← (tags_legColour K b (!top)).1]
    refine any_of_tensorList (t := Tagged.visible) _ _ visible_tensorList ?_ hb
    cases top
    · exact hl
    · exact hr
  rw [h] at hv
  exact Bool.noConfusion hv

variable (K) in
/-- The legs of a kept coupon, renamed. -/
def keptLegs (c : Fin Γ.coupons) (top : Bool) :
    List (Fin (Fintype.card (KeptRibbon K)) × Bool) :=
  (Γ.legs c top).filterMap fun b =>
    if h : (K.ribbon b.1).visible = true then some (Fintype.equivFin (KeptRibbon K) ⟨b.1, h⟩, b.2)
    else none

/-- They are the legs of the coupon. -/
theorem map_keptLegs (hK : IsPureColouring K) {c : Fin Γ.coupons}
    (hc : IsKept (Arrow.mk (K.coupon c))) (top : Bool) :
    (keptLegs K c top).map (fun b => (ribbonIdx K b.1, b.2)) = Γ.legs c top := by
  rw [keptLegs, List.map_filterMap]
  refine (List.filterMap_congr (g := some) fun b hb => ?_).trans List.filterMap_some
  rw [dif_pos (hK.visible_leg hc hb)]
  simp [ribbonIdx]

/-- A base is a leg of a kept coupon when the base behind it is. -/
theorem mem_keptLegs (hK : IsPureColouring K) {c : Fin Γ.coupons}
    (hc : IsKept (Arrow.mk (K.coupon c))) {top : Bool}
    {b : Fin (Fintype.card (KeptRibbon K)) × Bool} :
    b ∈ keptLegs K c top ↔ (ribbonIdx K b.1, b.2) ∈ Γ.legs c top := by
  rw [← map_keptLegs hK hc top]
  exact (List.mem_map_of_injective fun x y h =>
    Prod.ext (ribbonIdx_injective (Prod.mk.inj h).1) (Prod.mk.inj h).2).symm

variable (K) in
open Classical in
/-- The graph of the visible ribbons and of the kept coupons. -/
def keptGraph (hK : IsPureColouring K) : RibbonGraphB where
  ribbons := Fintype.card (KeptRibbon K)
  coupons := Fintype.card {c : Fin Γ.coupons // IsKept (Arrow.mk (K.coupon c))}
  dir i := Γ.dir (ribbonIdx K i)
  annular i := Γ.annular (ribbonIdx K i)
  legs c top := keptLegs K (couponIdx K c) top
  legs_nodup c top := List.Nodup.of_map (fun b => (ribbonIdx K b.1, b.2))
    (map_keptLegs hK (isKept_couponIdx c) top ▸ Γ.legs_nodup _ top)
  legs_disjoint c top c' top' h _ hb hb' :=
    Γ.legs_disjoint (couponIdx K c) top (couponIdx K c') top'
      (fun e => h (Prod.ext (couponIdx_injective (congrArg Prod.fst e)) (congrArg Prod.snd e :)))
      ((mem_keptLegs hK (isKept_couponIdx c)).1 hb) ((mem_keptLegs hK (isKept_couponIdx c')).1 hb')
  annular_not_leg i e c top h hb :=
    Γ.annular_not_leg (ribbonIdx K i) e _ top h ((mem_keptLegs hK (isKept_couponIdx c)).1 hb)

/-- A base is free exactly when the base behind it is. -/
theorem isFree_keptGraph (hK : IsPureColouring K)
    (b : Fin (keptGraph K hK).ribbons × Bool) :
    (keptGraph K hK).IsFree b ↔ Γ.IsFree (ribbonIdx K b.1, b.2) := by
  refine and_congr_right' ⟨fun h c top hb => ?_, fun h c top hb =>
    h _ top ((mem_keptLegs hK (isKept_couponIdx (K := K) c)).1 hb)⟩
  have hc := hK.isKept_of_visible_leg hb (visible_ribbonIdx (K := K) b.1)
  obtain ⟨i, rfl⟩ := exists_couponIdx_eq hc
  exact h i top ((mem_keptLegs hK (isKept_couponIdx (K := K) i)).2 hb)

/-- The bases of a kept coupon carry the colours without tags. -/
theorem baseColour_keptGraph (hK : IsPureColouring K) (c : Fin (keptGraph K hK).coupons)
    (top : Bool) :
    (keptGraph K hK).baseColour (fun i => (K.ribbon (ribbonIdx K i)).obj) c top =
      (Γ.baseColour K.ribbon (couponIdx K c) top).obj := by
  have e : (Γ.baseColour K.ribbon (couponIdx K c) top).obj =
      Γ.baseColour (fun r => (K.ribbon r).obj) (couponIdx K c) top :=
    isStrictOnObjects_forget.obj_baseColour Γ K.ribbon (couponIdx K c) top
  rw [e, RibbonGraphB.baseColour, RibbonGraphB.baseColour,
    ← map_keptLegs hK (isKept_couponIdx (K := K) c) top, List.map_map]
  rfl

variable (K) in
/-- The colours without tags of what is kept. -/
def keptColouring (hK : IsPureColouring K) : (keptGraph K hK).Colouring C where
  ribbon i := (K.ribbon (ribbonIdx K i)).obj
  coupon c := eqToHom (baseColour_keptGraph hK c false) ≫ toHom (K.coupon (couponIdx K c)) ≫
    eqToHom (baseColour_keptGraph hK c true).symm

/-- The arrow of a kept coupon is the arrow without tags. -/
theorem arrow_keptColouring (hK : IsPureColouring K) (c : Fin (keptGraph K hK).coupons) :
    Arrow.mk ((keptColouring K hK).coupon c) =
      forget.mapArrow.obj (Arrow.mk (K.coupon (couponIdx K c))) :=
  Assembly.arrow_mk_eqToHom _ _ _

section Diagram

variable {A B : Boundary (Tagged C)}

/-- A diagram with a pure figure has pure colours. -/
theorem isPureColouring_of_isPureSpace (D : Diagram A B) (h : IsPureSpace D.figure) :
    IsPureColouring D.colouring :=
  ⟨fun r => h.1 (D.strand r 0, ((1 : ℝ) * outward (D.graph.dir r)) • deriv (D.strand r) 0,
      (1 : ℝ) • D.framing r 0 + (0 : ℝ) • deriv (D.strand r) 0, D.colouring.ribbon r)
      ⟨r, 0, left_mem_Icc.2 zero_le_one, 1, one_pos, 1, one_pos, 0, rfl⟩,
    fun c => h.2 (unitSquare.domRestrict (D.plaque c), Arrow.mk (D.colouring.coupon c)) ⟨c, rfl⟩⟩

/-- A diagram with pure colours has a pure figure. -/
theorem isPureSpace_of_isPureColouring (D : Diagram A B) (h : IsPureColouring D.colouring) :
    IsPureSpace D.figure :=
  ⟨by rintro _ ⟨r, s, hs, a, ha, b, hb, c, rfl⟩; exact h.1 r,
    by rintro _ ⟨c, rfl⟩; exact h.2 c⟩

variable {A' B' : Boundary C}

/-- A diagram without its invisible parts, between the boundaries of the points that stay. -/
def eraseDiagram (D : Diagram A B) (hK : IsPureColouring D.colouring)
    (hA : A'.pts = mapPt forget '' {a ∈ A.pts | a.2.2.1.visible = true})
    (hB : B'.pts = mapPt forget '' {a ∈ B.pts | a.2.2.1.visible = true}) : Diagram A' B' where
  graph := keptGraph D.colouring hK
  colouring := keptColouring D.colouring hK
  strand i := D.strand (ribbonIdx D.colouring i)
  framing i := D.framing (ribbonIdx D.colouring i)
  plaque c := D.plaque (couponIdx D.colouring c)
  boundary_covered top a ha := by
    have ha' : a ∈ mapPt forget '' {p ∈ (if top then B else A).pts | p.2.2.1.visible = true} := by
      cases top
      · exact hA ▸ ha
      · exact hB ▸ ha
    obtain ⟨p, ⟨hp, hv⟩, rfl⟩ := ha'
    obtain ⟨b, hb, he⟩ := D.boundary_covered top p hp
    obtain ⟨top', q, hq, hcol, -, hend, -⟩ := D.free_end b hb
    have hpq := he.symm.trans hend
    simp only [Prod.mk.injEq] at hpq
    obtain rfl := RibbonGraphB.Diagram.level_inj hpq.2.2
    obtain rfl : p = q := (if top then B else A).position_injective p hp q hq
      (Prod.ext hpq.1 hpq.2.1)
    obtain ⟨i, hi⟩ := exists_ribbonIdx_eq (K := D.colouring) (r := b.1) (by rw [hcol]; exact hv)
    refine ⟨(i, b.2), (isFree_keptGraph hK _).2 ?_, ?_⟩
    · rw [hi]
      exact hb
    · rw [hi]
      exact he
  plaque_upward _ := D.plaque_upward _
  strand_contDiff _ := D.strand_contDiff _
  framing_contDiff _ := D.framing_contDiff _
  plaque_contDiff _ := D.plaque_contDiff _
  framing_independent _ := D.framing_independent _
  plaque_immersion _ := D.plaque_immersion _
  annular_periodic _ h := D.annular_periodic _ h
  strand_injective i j s s' hs hs' h :=
    (D.strand_injective _ _ s s' hs hs' h).imp_left fun e => ribbonIdx_injective e
  plaque_injective c c' q q' hq hq' h :=
    (D.plaque_injective _ _ q q' hq hq' h).imp_left fun e => couponIdx_injective e
  strand_plaque i c s q hs hq h := by
    obtain ⟨e, top, hb, h₁, h₂⟩ := D.strand_plaque _ _ s q hs hq h
    exact ⟨e, top, (mem_keptLegs hK (isKept_couponIdx (K := D.colouring) c)).2 hb, h₁, h₂⟩
  legs_attached c top := by
    obtain ⟨xs, h₁, h₂, h₃⟩ := D.legs_attached (couponIdx D.colouring c) top
    rw [← map_keptLegs hK (isKept_couponIdx (K := D.colouring) c) top, List.forall₂_map_left_iff] at h₃
    exact ⟨xs, h₁, h₂, h₃⟩
  strand_mem_openCube i s hs h :=
    D.strand_mem_openCube _ s hs fun e he => h e ((isFree_keptGraph hK (i, e)).2 he)
  plaque_mem_openCube _ := D.plaque_mem_openCube _
  free_end b hb := by
    obtain ⟨top, a, ha, hcol, hd, hv⟩ := D.free_end _ ((isFree_keptGraph hK b).1 hb)
    have hvis : a.2.2.1.visible = true := hcol ▸ visible_ribbonIdx (K := D.colouring) b.1
    refine ⟨top, mapPt forget a, ?_, congrArg Tagged.obj hcol, hd, hv⟩
    cases top
    · exact hA ▸ mem_image_of_mem _ ⟨ha, hvis⟩
    · exact hB ▸ mem_image_of_mem _ ⟨ha, hvis⟩

variable (hA : A'.pts = mapPt forget '' {a ∈ A.pts | a.2.2.1.visible = true})
  (hB : B'.pts = mapPt forget '' {a ∈ B.pts | a.2.2.1.visible = true})

/-- **The figure of an erased diagram is the erased figure.** -/
theorem figure_eraseDiagram (D : Diagram A B) (hK : IsPureColouring D.colouring) :
    (eraseDiagram D hK hA hB).figure = eraseSpace D.figure := by
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun w => ⟨?_, ?_⟩)
  · rintro ⟨i, s, hs, a, ha, b, hb, c, rfl⟩
    exact ⟨_, ⟨⟨ribbonIdx D.colouring i, s, hs, a, ha, b, hb, c, rfl⟩, visible_ribbonIdx (K := D.colouring) i⟩, rfl⟩
  · rintro ⟨_, ⟨⟨r, s, hs, a, ha, b, hb, c, rfl⟩, hv⟩, rfl⟩
    obtain ⟨i, rfl⟩ := exists_ribbonIdx_eq hv
    exact ⟨i, s, hs, a, ha, b, hb, c, rfl⟩
  · rintro ⟨c, rfl⟩
    exact ⟨_, ⟨⟨couponIdx D.colouring c, rfl⟩, isKept_couponIdx (K := D.colouring) c⟩,
      Prod.ext rfl (arrow_keptColouring hK c).symm⟩
  · rintro ⟨_, ⟨⟨c, rfl⟩, hk⟩, rfl⟩
    obtain ⟨i, rfl⟩ := exists_couponIdx_eq hk
    exact ⟨i, Prod.ext rfl (arrow_keptColouring hK i)⟩

/-- The data of an erased diagram depend on the data of the diagram alone. -/
theorem data_eraseDiagram {D : Diagram A B} {Γ : RibbonGraphB} {K : Γ.Colouring (Tagged C)}
    {γ ν : Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ} {κ : Fin Γ.coupons → ℝ × ℝ → ℝ × ℝ × ℝ}
    (h : D.data = ⟨Γ, K, γ, ν, κ⟩) (hK : IsPureColouring K) (hD : IsPureColouring D.colouring) :
    (eraseDiagram D hD hA hB).data = ⟨keptGraph K hK, keptColouring K hK,
      fun i => γ (ribbonIdx K i), fun i => ν (ribbonIdx K i), fun c => κ (couponIdx K c)⟩ := by
  obtain ⟨Γ', K', s, f, p⟩ := D
  cases h
  rfl

omit [RightRigidCategory C] in
/-- Diagrams with equal data have pure colours together. -/
theorem isPureColouring_congr [RightRigidCategory C] {D : Diagram A B} {Γ : RibbonGraphB}
    {K : Γ.Colouring (Tagged C)} {γ ν : Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ}
    {κ : Fin Γ.coupons → ℝ × ℝ → ℝ × ℝ × ℝ} (h : D.data = ⟨Γ, K, γ, ν, κ⟩) :
    IsPureColouring D.colouring ↔ IsPureColouring K := by
  obtain ⟨Γ', K', s, f, p⟩ := D
  cases h
  rfl

/-- **Erasing respects deformations**, and deformations keep purity. -/
theorem isDeformableTo_eraseDiagram {D D' : Diagram A B} (h : D.IsDeformableTo D') :
    (IsPureColouring D.colouring ↔ IsPureColouring D'.colouring) ∧
      ∀ (hD : IsPureColouring D.colouring) (hD' : IsPureColouring D'.colouring),
        (eraseDiagram D hD hA hB).IsDeformableTo (eraseDiagram D' hD' hA hB) := by
  induction h with
  | rel E E' h =>
    rcases h with h | ⟨γ, ν, κ, hγ, hν, hκ, hS, h0, h1⟩
    · refine ⟨⟨fun hE => isPureColouring_of_isPureSpace E' (h ▸ isPureSpace_of_isPureColouring E hE),
        fun hE => isPureColouring_of_isPureSpace E (h ▸ isPureSpace_of_isPureColouring E' hE)⟩,
        fun hE hE' => Relation.EqvGen.rel _ _ (Or.inl ?_)⟩
      rw [figure_eraseDiagram, figure_eraseDiagram, h]
    · refine ⟨(isPureColouring_congr h1).symm, fun hE hE' => Relation.EqvGen.rel _ _ (Or.inr
        ⟨fun i => γ (ribbonIdx E.colouring i), fun i => ν (ribbonIdx E.colouring i),
          fun c => κ (couponIdx E.colouring c),
          fun i => hγ _, fun i => hν _, fun c => hκ _, fun t ht => ?_, ?_, ?_⟩)⟩
      · obtain ⟨S, hS⟩ := hS t ht
        exact ⟨eraseDiagram S ((isPureColouring_congr hS).2 hE) hA hB,
          data_eraseDiagram hA hB hS hE _⟩
      · exact data_eraseDiagram hA hB h0 hE hE
      · exact data_eraseDiagram hA hB h1 hE hE'
  | refl => exact ⟨Iff.rfl, fun _ _ => Relation.EqvGen.refl _⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm, fun h h' => Relation.EqvGen.symm _ _ (ih.2 h' h)⟩
  | trans _ _ _ _ _ ih₁ ih₂ =>
    exact ⟨ih₁.1.trans ih₂.1, fun h h' =>
      Relation.EqvGen.trans _ _ _ (ih₁.2 h (ih₁.1.1 h)) (ih₂.2 (ih₁.1.1 h) h')⟩

end Diagram

end FieldTheoryResults.RTDefect.Tagged

end
