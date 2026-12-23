/-
Tests for twisted comparisons.
-/
import Canon.Export.LinkHom.TwistedComparison
import Canon.Lemmas.ClarkMorrisonWalker.CurlFlip
import Canon.Lemmas.ClarkMorrisonWalker.UpsideDown
import Canon.Lemmas.Export.LinkHom.CirclesSmoothing
import Canon.Lemmas.Export.LinkHom.ColourCylinder
import Canon.Lemmas.Export.LinkHom.EmptyComparison

/-!
# Tests for twisted comparisons

* The cylinder of a circle coloured `true` has a seam with its fringe on the plain side, in both
  directions, and that of a circle coloured `false` has none.
* Circles without crossings have comparisons twisted by either colour.
* At the oriented state two comparisons twisted by one colour are equal, units included.
-/

namespace Export.TwistedComparisonSanity

open CategoryTheory BarNatan ClarkMorrisonWalker Sum CurlFlip CurlPictures Circles

instance : IsEmpty (EndMark one one) :=
  inferInstanceAs (IsEmpty ((PEmpty ⊕ PEmpty) ⊕ (PEmpty ⊕ PEmpty)))

/-- The cylinder with one seam and the one without have degree zero. -/
theorem degree_cylinders (k : Bool) : (oneFlip k).degree = 0 ∧ annulus.degree = 0 := by
  constructor <;> simp [DisorientedSurface.degree, DisorientedSurface.eulerChar]

/-- The two regions of the cylinder with a seam make one component. -/
theorem compOf_oneFlip (k r r' : Bool) : (oneFlip k).compOf r = (oneFlip k).compOf r' := by
  have h : (oneFlip k).compOf true = (oneFlip k).compOf false := Quot.sound ⟨(), rfl, rfl⟩
  cases r <;> cases r' <;> first | rfl | exact h | exact h.symm

/-- A circle coloured `true` has the cylinder with a seam whose fringe is on the plain side. -/
theorem isColourCylinder_seamed :
    IsColourCylinder (oneFlip true) inl (inr ∘ inl) id fun _ => true :=
  isColourCylinder_of_degree_eq_zero Function.bijective_id (fun _ _ => inl_ne_inr)
    (fun _ _ => inl_ne_inr) (fun _ _ e => inl_ne_inr (inr_injective e)) (fun _ => rfl)
    (degree_cylinders true).1
    ⟨fun _ _ _ => rfl, fun q => ⟨(), q.ind fun r => compOf_oneFlip true _ r⟩⟩
    (fun _ => compOf_oneFlip true _ _)
    ⟨⟨fun _ => ⟨(), rfl⟩, fun _ => (), fun _ => rfl, fun _ => rfl⟩, fun _ => ⟨rfl, rfl⟩⟩

/-- With its fringe on the other side it is not that cylinder. -/
theorem not_isColourCylinder_swapped (c : Unit → Bool) :
    ¬ IsColourCylinder (oneFlip false) inl (inr ∘ inl) id c := by
  rintro ⟨-, -, -, e, he⟩
  exact Bool.noConfusion ((he ()).1 : true = false)

/-- Backwards the fringe is still on the plain side, now that of the target. -/
theorem isColourCylinder_seamed_back :
    IsColourCylinder (oneFlip false) (inr ∘ inl) inl id fun _ => true :=
  isColourCylinder_of_degree_eq_zero Function.bijective_id (fun _ _ => inr_ne_inl)
    (fun _ _ e => inl_ne_inr (inr_injective e)) (fun _ _ => inl_ne_inr) (fun _ => rfl)
    (degree_cylinders false).1
    ⟨fun _ _ _ => rfl, fun q => ⟨(), q.ind fun r => compOf_oneFlip false _ r⟩⟩
    (fun _ => compOf_oneFlip false _ _)
    ⟨⟨fun _ => ⟨(), rfl⟩, fun _ => (), fun _ => rfl, fun _ => rfl⟩, fun _ => ⟨rfl, rfl⟩⟩

/-- Backwards a fringe on the side of the source is wrong. -/
theorem not_isColourCylinder_seamed_back (c : Unit → Bool) :
    ¬ IsColourCylinder (oneFlip true) (inr ∘ inl) inl id c := by
  rintro ⟨-, -, -, e, he⟩
  exact Bool.noConfusion ((he ()).1 : true = false)

/-- A circle coloured `false` has the cylinder without seam. -/
theorem isColourCylinder_plain :
    IsColourCylinder annulus inl (inr ∘ inl) id fun _ => false :=
  isColourCylinder_of_degree_eq_zero Function.bijective_id (fun _ _ => inl_ne_inr)
    (fun _ _ => inl_ne_inr) (fun _ _ e => inl_ne_inr (inr_injective e)) (fun _ => rfl)
    (degree_cylinders true).2
    ⟨fun _ _ _ => rfl, fun q => ⟨(), q.ind fun _ => rfl⟩⟩ (fun _ => rfl)
    ⟨⟨fun z => z.elim, fun C => absurd C.2 Bool.false_ne_true, fun z => z.elim,
      fun C => absurd C.2 Bool.false_ne_true⟩, fun z => z.elim⟩

/-- The cylinder without seam is not that of a circle coloured `true`. -/
theorem not_isColourCylinder_plain :
    ¬ IsColourCylinder annulus inl (inr ∘ inl) id fun _ => true := by
  rintro ⟨-, -, -, e, -⟩
  exact (e.symm ⟨(), rfl⟩).elim

/-- The empty surface is made of cylinders on no circles. -/
theorem isColourCylinder_surface {S T : DisorientedSmoothing} {A B : Type}
    (hS : EmptyComparison.Bare S) (hT : EmptyComparison.Bare T)
    (alt : A → BoundaryPiece S T (EmptyComparison.surface hS hT).Seam)
    (res : B → BoundaryPiece S T (EmptyComparison.surface hS hT).Seam) (ov : B → A)
    (c : B → Bool) (hA : IsEmpty A) (hB : IsEmpty B) :
    IsColourCylinder (EmptyComparison.surface hS hT) alt res ov c :=
  ⟨fun r => r.elim,
    ⟨fun l => isEmptyElim l, Quot.ind fun r => r.elim⟩, fun C => isEmptyElim C,
    @Equiv.equivOfIsEmpty _ _ (inferInstanceAs (IsEmpty PEmpty)) ⟨fun C => hB.false C.1⟩,
    fun z => z.elim⟩

/-- The comparison of the empty diagram is twisted by any colour, there being no circle. -/
theorem isTwistedBy_empty (R : Type) [CommRing R] (ω : Rˣ)
    (k : CodePoint EmptyComparison.diagram.toCode → Bool) :
    (EmptyComparison.comparison R ω).IsTwistedBy k := by
  let t : EmptyComparison.diagram.State :=
    EmptyComparison.diagram.toCode.1.orientedState EmptyComparison.diagram.toCode.2
  have hS := EmptyComparison.bare_source t
  have hT := EmptyComparison.bare_target t
  have := hS.circle
  have := hT.circle
  have := hT.source
  have := hT.sink
  exact ⟨EmptyComparison.surface hS hT, fun C => (hT.circle.false C).elim,
    fun C => (hT.circle.false C).elim, fun p C => (hT.circle.false C).elim, rfl,
    isColourCylinder_surface hS hT _ _ _ _ hS.circle hT.circle, _, rfl,
    isColourCylinder_surface hT hS _ _ _ _ hS.circle hT.circle⟩

/-- The circle of the smoothing on a circle of the state is the one of the same name. -/
theorem loopThrough_pieceRep (n : ℕ) (s : (circles n).State)
    (C : ((circles n).toCode.1.disorientedSmoothing (circles n).toCode.2 s).Circle) :
    loopThrough (circles n) s
      ((circles n).toCode.1.pieceRep (circles n).toCode.2 s (inl C)) =
        (sameCircles n s).circle.symm C := by
  obtain ⟨l, rfl⟩ := (circleOf_bijective n s).2 C
  obtain ⟨i, rfl⟩ := exists_eq_inl n s l
  exact (congrArg (loopThrough (circles n) s) (pieceRep_circleOf n s i)).trans
    ((sameCircles n s).circle.symm_apply_apply _).symm

/-- Circles without crossings have a comparison twisted by the colour `false`: the cylinders. -/
theorem exists_isTwistedBy_circles : ∀ (R : Type) [CommRing R] (ω : Rˣ) (n : ℕ),
    ∃ κ : FormalComparison R ω (circles n), κ.IsTwistedBy fun _ => false := by
  intro R _ ω n
  refine ⟨{ iso := fun s => iso n s, hom_mem := fun s => ?_, inv_mem := fun s => ?_,
            comm := fun s t h => absurd h (not_isCubeEdge n s t) }, ?_⟩
  · exact Submodule.subset_span ⟨DisorientedCobordism.mk (cylinder n s),
      (degree_cylinder n s).1, rfl⟩
  · exact Submodule.subset_span ⟨DisorientedCobordism.mk (cylinderBack n s),
      (degree_cylinder n s).2, rfl⟩
  · let s : (circles n).State := (circles n).toCode.1.orientedState (circles n).toCode.2
    have := isEmpty_mark_ofCircles ((circles n).smoothing s).Loop
    have : IsEmpty ((circles n).toCode.1.disorientedSmoothing (circles n).toCode.2 s).Mark :=
      ⟨fun m => m.elim isEmptyElim isEmptyElim⟩
    have hb := (sameCircles n s).circle.symm.bijective
    refine ⟨cylinder n s, (sameCircles n s).circle.symm, fun _ => false,
      fun p C hp => ⟨(loopThrough_eq_of_liesOn hp (Diagram.PD.liesOn_pieceRep _)).trans
        (loopThrough_pieceRep n s C), rfl⟩, rfl,
      isColourCylinder_of_degree_eq_zero hb (fun _ _ => inl_ne_inr) (fun _ _ => inl_ne_inr)
        (fun _ _ e => inl_ne_inr (inr_injective e)) (fun _ => rfl) (degree_cylinder n s).1
        ⟨fun l l' h => ?_, fun C => ?_⟩ (fun C => rfl) ?_, cylinderBack n s, rfl,
      isColourCylinder_of_degree_eq_zero hb (fun _ _ => inr_ne_inl)
        (fun _ _ e => inl_ne_inr (inr_injective e)) (fun _ _ => inl_ne_inr) (fun _ => rfl)
        (degree_cylinder n s).2 ⟨fun l l' h => ?_, fun C => ?_⟩ (fun C => rfl) ?_⟩
    all_goals first
      | exact ⟨⟨fun z => z.elim PEmpty.elim PEmpty.elim, fun C => absurd C.2 Bool.false_ne_true,
          fun z => z.elim PEmpty.elim PEmpty.elim, fun C => absurd C.2 Bool.false_ne_true⟩,
          fun z => z.elim PEmpty.elim PEmpty.elim⟩
      | exact Sum.inl_injective (congrArg
          (Quot.lift id fun r r' ⟨z, _⟩ => z.elim PEmpty.elim PEmpty.elim) h)
      | induction C using Quot.ind with
        | mk r => rcases r with l | ⟨x, -⟩; exacts [⟨l, rfl⟩, x.elim]

/-- A circle without crossings has a comparison twisted by the colour `true`: the cylinder with one
seam, its fringe on the plain side. -/
theorem exists_isTwistedBy_circle_true : ∀ (R : Type) [CommRing R] (ω : Rˣ),
    ∃ κ : FormalComparison R ω (circles 1), κ.IsTwistedBy fun _ => true := by
  intro R _ ω
  have hloop : ∀ (s : (circles 1).State) (l : ((circles 1).smoothing s).Loop),
      l = inl (0 : Fin 1) := fun s l => by
    obtain ⟨i, rfl⟩ := exists_eq_inl 1 s l
    exact congrArg inl (Subsingleton.elim (α := Fin 1) _ _)
  let σ (s : (circles 1).State) :
      SmoothingIso one (DisorientedSmoothing.ofCircles ((circles 1).smoothing s).Loop) :=
    ⟨⟨fun _ => inl (0 : Fin 1), fun _ => (), fun _ => rfl, fun l => (hloop s l).symm⟩,
      Equiv.refl _, Equiv.refl _, fun x => x.elim⟩
  let τ (s : (circles 1).State) :
      SmoothingIso one ((circles 1).toCode.1.disorientedSmoothing (circles 1).toCode.2 s) :=
    ⟨(σ s).circle.trans (sameCircles 1 s).circle, (sameCircles 1 s).source,
      (sameCircles 1 s).sink, fun x => x.elim⟩
  let Y := fun s => (oneFlip true).carry (σ s) (τ s)
  let Y' := fun s => (oneFlip false).carry (τ s) (σ s)
  have hdeg : ∀ s, (Y s).degree = 0 ∧ (Y' s).degree = 0 := fun s =>
    ⟨(DisorientedSurface.degree_carry _ _ _).trans (degree_cylinders _).1,
      (DisorientedSurface.degree_carry _ _ _).trans (degree_cylinders _).1⟩
  let e : (DisCob.of one : DisCob R ω) ≅ DisCob.of one :=
    ⟨DisCob.ofSurface (oneFlip true), DisCob.ofSurface (oneFlip false), oneFlip_comp true,
      oneFlip_comp false⟩
  have hcomp : ∀ s a b, (Y s).compOf a = (Y s).compOf b := fun s a b => compOf_oneFlip true a b
  have hcomp' : ∀ s a b, (Y' s).compOf a = (Y' s).compOf b := fun s a b =>
    compOf_oneFlip false a b
  have hY : ∀ s, DisCob.ofSurface (Y s) = ((DisCob.smoothingIso (σ s)).symm ≪≫ e ≪≫
        DisCob.smoothingIso (τ s)).hom ∧
      DisCob.ofSurface (Y' s) = ((DisCob.smoothingIso (σ s)).symm ≪≫ e ≪≫
        DisCob.smoothingIso (τ s)).inv := fun s =>
    ⟨DisCob.ofSurface_carry _ _ _, (DisCob.ofSurface_carry _ _ _).trans (Category.assoc _ _ _).symm⟩
  refine ⟨{ iso := fun s => (DisCob.smoothingIso (σ s)).symm ≪≫ e ≪≫ DisCob.smoothingIso (τ s)
            hom_mem := fun s => ?_
            inv_mem := fun s => ?_
            comm := fun s t h => absurd h (not_isCubeEdge 1 s t) }, ?_⟩
  · exact (hY s).1 ▸ Submodule.subset_span ⟨DisorientedCobordism.mk (Y s), (hdeg s).1, rfl⟩
  · exact (hY s).2 ▸ Submodule.subset_span ⟨DisorientedCobordism.mk (Y' s), (hdeg s).2, rfl⟩
  · let s : (circles 1).State := (circles 1).toCode.1.orientedState (circles 1).toCode.2
    have := isEmpty_mark_ofCircles ((circles 1).smoothing s).Loop
    have : IsEmpty ((circles 1).toCode.1.disorientedSmoothing (circles 1).toCode.2 s).Mark :=
      ⟨fun m => m.elim isEmptyElim isEmptyElim⟩
    have hb := (sameCircles 1 s).circle.symm.bijective
    refine ⟨Y s, (sameCircles 1 s).circle.symm, fun _ => true,
      fun p C hp => ⟨(loopThrough_eq_of_liesOn hp (Diagram.PD.liesOn_pieceRep _)).trans
        (loopThrough_pieceRep 1 s C), rfl⟩, (hY s).1.symm,
      isColourCylinder_of_degree_eq_zero hb (fun _ _ => inl_ne_inr) (fun _ _ => inl_ne_inr)
        (fun _ _ e => inl_ne_inr (inr_injective e)) (fun _ => rfl) (hdeg s).1
        ⟨fun l l' _ => (hloop s l).trans (hloop s l').symm, fun C => ?_⟩ (fun C => ?_) ?_,
      Y' s, (hY s).2.symm,
      isColourCylinder_of_degree_eq_zero hb (fun _ _ => inr_ne_inl)
        (fun _ _ e => inl_ne_inr (inr_injective e)) (fun _ _ => inl_ne_inr) (fun _ => rfl)
        (hdeg s).2 ⟨fun l l' _ => (hloop s l).trans (hloop s l').symm, fun C => ?_⟩
        (fun C => ?_) ?_⟩
    · exact ⟨inl (0 : Fin 1), C.ind fun r => hcomp s _ r⟩
    · exact hcomp s _ _
    · exact ⟨⟨fun _ => ⟨(τ s).circle (), rfl⟩, fun _ => (), fun _ => rfl, fun C => Subtype.ext
        ((τ s).circle.apply_symm_apply C.1)⟩, fun _ => ⟨rfl, rfl⟩⟩
    · exact ⟨inl (0 : Fin 1), C.ind fun r => hcomp' s _ r⟩
    · exact hcomp' s _ _
    · exact ⟨⟨fun _ => ⟨(τ s).circle (), rfl⟩, fun _ => (), fun _ => rfl, fun C => Subtype.ext
        ((τ s).circle.apply_symm_apply C.1)⟩, fun _ => ⟨rfl, rfl⟩⟩

/-- The circle of the smoothing over a circle of a state is that through any of its points, so it
is determined. -/
theorem existsUnique_over {X : OrientedTangleDiagram []} (s : X.State)
    (C : (X.toCode.1.disorientedSmoothing X.toCode.2 s).Circle) :
    ∃! l : (X.smoothing s).Loop, ∀ p, X.toCode.1.LiesOnPiece X.toCode.2 s p (inl C) →
      loopThrough X s p = l := by
  have h := X.toCode.1.liesOn_pieceRep (o := X.toCode.2) (s := s) (inl C)
  exact ⟨_, fun p hp => loopThrough_eq_of_liesOn hp h, fun l hl => (hl _ h).symm⟩

/-- The colour of a twisted comparison is a colouring of circles: one on all points of a circle of
the oriented resolution. -/
theorem colour_eq_of_isTwistedBy {R : Type} [CommRing R] {ω : Rˣ}
    {X : OrientedTangleDiagram []} {κ : FormalComparison R ω X} {k : CodePoint X.toCode → Bool}
    (h : κ.IsTwistedBy k) {p q : CodePoint X.toCode}
    {C : (X.toCode.1.disorientedSmoothing X.toCode.2
      (X.toCode.1.orientedState X.toCode.2)).Circle}
    (hp : X.toCode.1.LiesOnPiece X.toCode.2 _ p (inl C))
    (hq : X.toCode.1.LiesOnPiece X.toCode.2 _ q (inl C)) : k p = k q := by
  obtain ⟨_, _, c, hc, -⟩ := h
  exact (hc p C hp).2.trans (hc q C hq).2.symm

/-- **The colour fixes the comparison.** Two comparisons twisted by one colour are the same
isomorphism at the oriented state: no unit is left free. -/
theorem iso_eq_of_isTwistedBy {R : Type} [CommRing R] {ω : Rˣ} {X : OrientedTangleDiagram []}
    {κ κ' : FormalComparison R ω X} {k : CodePoint X.toCode → Bool} (h : κ.IsTwistedBy k)
    (h' : κ'.IsTwistedBy k) :
    κ.iso (X.toCode.1.orientedState X.toCode.2) = κ'.iso (X.toCode.1.orientedState X.toCode.2) := by
  obtain ⟨Y, ov, c, hc, hY, hcyl, -⟩ := h
  obtain ⟨Y', ov', c', hc', hY', hcyl', -⟩ := h'
  obtain rfl : ov = ov' := funext fun C =>
    (hc _ C (Diagram.PD.liesOn_pieceRep _)).1.symm.trans (hc' _ C (Diagram.PD.liesOn_pieceRep _)).1
  obtain rfl : c = c' := funext fun C =>
    (hc _ C (Diagram.PD.liesOn_pieceRep _)).2.symm.trans (hc' _ C (Diagram.PD.liesOn_pieceRep _)).2
  have := isEmpty_mark_ofCircles (X.smoothing (X.toCode.1.orientedState X.toCode.2)).Loop
  have : IsEmpty (X.toCode.1.disorientedSmoothing X.toCode.2
      (X.toCode.1.orientedState X.toCode.2)).Mark := ⟨by rintro (m | m) <;> exact m.2 rfl⟩
  refine Iso.ext (hY.trans (Eq.trans (congrArg DisCob.ofCobordism (Quotient.sound ?_)) hY'.symm))
  exact IsColourCylinder.isHomeomorphic (alt := inl) (res := inr) hcyl hcyl'
    (bijective_over fun p C hp => (hc p C hp).1) (fun _ _ => inl_ne_inr)
    (Sum.rec (fun l => .inl ⟨l, rfl⟩) fun C => .inr ⟨C, rfl⟩)

/-- What a twisted comparison is at the oriented state is the class of a surface without dots of
degree zero with as many seams as circles all of whose points are coloured `true`. -/
theorem exists_surface_of_isTwistedBy {R : Type} [CommRing R] {ω : Rˣ}
    {X : OrientedTangleDiagram []} {κ : FormalComparison R ω X} {k : CodePoint X.toCode → Bool}
    (h : κ.IsTwistedBy k) :
    ∃ Y, (κ.iso (X.toCode.1.orientedState X.toCode.2)).hom = DisCob.ofSurface Y ∧ Y.degree = 0 ∧
      Nat.card Y.Seam = Nat.card {C // ∀ p, X.toCode.1.LiesOnPiece X.toCode.2
        (X.toCode.1.orientedState X.toCode.2) p (inl C) → k p = true} := by
  obtain ⟨Y, ov, c, hc, hY, hcyl, -⟩ := h
  have := isEmpty_mark_ofCircles (X.smoothing (X.toCode.1.orientedState X.toCode.2)).Loop
  have : IsEmpty (X.toCode.1.disorientedSmoothing X.toCode.2
      (X.toCode.1.orientedState X.toCode.2)).Mark := ⟨by rintro (m | m) <;> exact m.2 rfl⟩
  refine ⟨Y, hY, hcyl.degree_eq_zero, ?_⟩
  obtain ⟨-, -, -, e, -⟩ := hcyl
  refine Nat.card_congr (e.trans (Equiv.subtypeEquivRight fun C => ?_))
  exact ⟨fun h p hp => (hc p C hp).2.trans h, fun h =>
    (hc _ C (Diagram.PD.liesOn_pieceRep _)).2.symm.trans (h _ (Diagram.PD.liesOn_pieceRep _))⟩

/-- Backwards a twisted comparison is the class of a surface with as many seams as forwards, every
fringe being on the side of an alternately oriented circle. -/
theorem exists_inverseSurface_of_isTwistedBy {R : Type} [CommRing R] {ω : Rˣ}
    {X : OrientedTangleDiagram []} {κ : FormalComparison R ω X} {k : CodePoint X.toCode → Bool}
    (h : κ.IsTwistedBy k) :
    ∃ Y Y', (κ.iso (X.toCode.1.orientedState X.toCode.2)).hom = DisCob.ofSurface Y ∧
      (κ.iso (X.toCode.1.orientedState X.toCode.2)).inv = DisCob.ofSurface Y' ∧
      Nat.card Y'.Seam = Nat.card Y.Seam ∧
      ∀ z, ∃ l, Y'.regionOf (inr (inr (z, true))) = Y'.regionOf (inr (inl l)) := by
  obtain ⟨Y, ov, c, -, hY, ⟨-, -, -, e, -⟩, Y', hY', -, -, -, e', he'⟩ := h
  exact ⟨Y, Y', hY, hY', Nat.card_congr (e'.trans e.symm), fun z => ⟨_, (he' z).1⟩⟩

end Export.TwistedComparisonSanity
