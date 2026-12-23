/-
Tests for the equivalence of coloured open-closed cobordisms.
-/
import Canon.Geometry.Manifold.Bordism.OpenClosed.Equivalence
import Canon.Lemmas.Bordism.ReflectedUnitSquare
import Canon.Lemmas.Bordism.TurnedWindowAnnulus
import Canon.Models.TransposedColouredSquare

/-!
# Tests for `OpenClosedCobordism.IsEquivalent`

The black boundaries are identified by the identity where they are equal.  The relation is
reflexive, symmetric and transitive.  For two cobordisms on one surface with
the same faces it says that a diffeomorphism of the surface with its faces preserves the
orientations, fixes every point of the black boundary and respects the colours; there it is the
relation `OpenClosedCobordism.Equivalent` for one parametrisation of the black boundary, whose
classes are the morphisms of the category of open-closed cobordisms.  For closed surfaces it is
orientation preserving diffeomorphism.  Equivalent cobordisms use the same colours.

The examples are coloured unit squares `[0, 1]²` and annuli `S¹ × [0, 1]`.

* The square with black boundary the lower and the upper edge, the colour `a` on the left and
  the colour `b` on the right edge: two such squares are equivalent exactly when they have the
  same colours.  The square is not equivalent to the square with the opposite orientation,
  though the reflection in the horizontal midline is a diffeomorphism of `⟨2⟩`-manifolds from
  the one to the other that preserves the orientations and respects the colours: the reflection
  moves the black boundary.
* The annulus has no black boundary, and its two boundary circles have the colours `a` and
  `b`: two such annuli are equivalent exactly when they have the same colours, in the same or
  in the opposite order.  The half turn `(z, u) ↦ (-z, 1 - u)` exchanges the two circles.
-/

namespace OpenClosedCobordism

namespace EquivalenceSanity

open ColouredUnitSquare SquareTwoBordism ChartedSpace
open scoped ContDiff

universe u v

/-! ### Equivalence is an equivalence relation -/

section General

variable {S : Type v}

/-- Property. A cobordism is equivalent to itself. -/
theorem isEquivalent_refl (C : OpenClosedCobordism.{u} S) :
    C.IsEquivalent C (Homeomorph.refl _) :=
  ⟨JanichStructure.Diffeomorph.refl C.faces,
    TangentOrientation.isPreservedBy_diffeomorph_refl _, fun _ => rfl, fun x y hxy => by
      rw [show y = x from Subtype.ext hxy]⟩

/-- Property. Equivalence is symmetric, the inverse identification being taken. -/
theorem isEquivalent_symm {C D : OpenClosedCobordism.{u} S}
    {e : C.faces.face 0 ≃ₜ D.faces.face 0} (h : C.IsEquivalent D e) :
    D.IsEquivalent C e.symm := by
  obtain ⟨f, ho, he, hc⟩ := h
  refine ⟨f.symm, ho.symm_diffeomorph, fun y => ?_, fun y x hxy => ?_⟩
  · have h1 := he (e.symm y)
    rw [Homeomorph.apply_symm_apply] at h1
    exact (f.toDiffeomorph.toEquiv.symm_apply_eq).2 h1.symm
  · exact (hc x y ((f.toDiffeomorph.toEquiv.symm_apply_eq).1 hxy.symm)).symm

/-- Property. Equivalence is transitive, the identifications being composed. -/
theorem isEquivalent_trans {C D F : OpenClosedCobordism.{u} S}
    {e : C.faces.face 0 ≃ₜ D.faces.face 0} {e' : D.faces.face 0 ≃ₜ F.faces.face 0}
    (h : C.IsEquivalent D e) (h' : D.IsEquivalent F e') : C.IsEquivalent F (e.trans e') := by
  obtain ⟨f, ho, he, hc⟩ := h
  obtain ⟨g, ho', he', hc'⟩ := h'
  refine ⟨f.trans g, ho.trans_diffeomorph ho', fun x => ?_, fun x z hxz => ?_⟩
  · exact (congrArg g.toDiffeomorph (he x)).trans (he' (e x))
  · have hy : f.toDiffeomorph x ∈ D.faces.face 1 := by
      rw [← f.image_face 1]
      exact ⟨x, x.2, rfl⟩
    exact (hc' ⟨_, hy⟩ z hxz).trans (hc x ⟨_, hy⟩ rfl)

/-- Link. The notion of the source, for two cobordisms on one surface with the same faces: a
diffeomorphism of the surface with its faces that preserves the orientations, fixes every
point of the black boundary and respects the colours. -/
theorem isEquivalent_iff_of_surface (J : JanichSurface.{u}) [CompactSpace J.carrier]
    (o o' : TangentOrientation (modelWithCornersEuclideanQuadrant 2) J.carrier 2)
    (γ γ' : ConnectedComponents (J.faces.face 1) → S) :
    IsEquivalent { toJanichSurface := J, orientation := o, colouring := γ }
        { toJanichSurface := J, orientation := o', colouring := γ' } (Homeomorph.refl _) ↔
      ∃ f : JanichStructure.Diffeomorph J.faces J.faces,
        o.IsPreservedBy o' f.toDiffeomorph ∧ (∀ x ∈ J.faces.face 0, f.toDiffeomorph x = x) ∧
          ∀ (x : J.carrier) (hx : x ∈ J.faces.face 1)
            (hfx : f.toDiffeomorph x ∈ J.faces.face 1),
            γ' (.mk ⟨f.toDiffeomorph x, hfx⟩) = γ (.mk ⟨x, hx⟩) := by
  constructor
  · rintro ⟨f, ho, he, hc⟩
    exact ⟨f, ho, fun x hx => he ⟨x, hx⟩, fun x hx hfx => hc ⟨x, hx⟩ ⟨_, hfx⟩ rfl⟩
  · rintro ⟨f, ho, he, hc⟩
    refine ⟨f, ho, fun x => he x x.2, fun x y hxy => ?_⟩
    obtain ⟨y, hy⟩ := y
    subst hxy
    exact hc x.1 x.2 hy

/-- Link. The morphisms of the category of open-closed cobordisms are classes of cobordisms
whose black boundary is parametrised by a set `B` of the plane, for the relation
`OpenClosedCobordism.Equivalent`, which asks the diffeomorphism to commute with the two
parametrisations.  For two cobordisms on one surface with the same faces and one
parametrisation of the whole black boundary, that relation is the equivalence. -/
theorem equivalent_iff_isEquivalent (J : JanichSurface.{u}) [CompactSpace J.carrier]
    (o o' : TangentOrientation (modelWithCornersEuclideanQuadrant 2) J.carrier 2)
    (γ γ' : ConnectedComponents (J.faces.face 1) → S) (B : Set (EuclideanSpace ℝ (Fin 2)))
    (Φ : B → J.carrier) (hΦ : Set.range Φ = J.faces.face 0) :
    Equivalent { toJanichSurface := J, orientation := o, colouring := γ }
        { toJanichSurface := J, orientation := o', colouring := γ' } B Φ Φ ↔
      IsEquivalent { toJanichSurface := J, orientation := o, colouring := γ }
        { toJanichSurface := J, orientation := o', colouring := γ' } (Homeomorph.refl _) := by
  constructor
  · rintro ⟨f, ho, hf, hc⟩
    refine ⟨f, ho, fun x => ?_, hc⟩
    obtain ⟨p, hp⟩ : (x : J.carrier) ∈ Set.range Φ := by
      rw [hΦ]
      exact x.2
    change f.toDiffeomorph (x : J.carrier) = (x : J.carrier)
    rw [← hp]
    exact congrFun hf p
  · rintro ⟨f, ho, he, hc⟩
    exact ⟨f, ho, funext fun p => he ⟨Φ p, hΦ ▸ Set.mem_range_self p⟩, hc⟩

/-- Link. For closed surfaces, which have neither black nor coloured boundary, equivalence is
orientation preserving diffeomorphism. -/
theorem isEquivalent_iff_of_faces_eq_empty {C D : OpenClosedCobordism.{u} S}
    (hC : ∀ j, C.faces.face j = ∅) (hD : ∀ j, D.faces.face j = ∅)
    (e : C.faces.face 0 ≃ₜ D.faces.face 0) :
    C.IsEquivalent D e ↔
      ∃ f : Diffeomorph (modelWithCornersEuclideanQuadrant 2)
          (modelWithCornersEuclideanQuadrant 2) C.carrier D.carrier ∞,
        C.orientation.IsPreservedBy D.orientation f := by
  constructor
  · rintro ⟨f, ho, -, -⟩
    exact ⟨f.toDiffeomorph, ho⟩
  · rintro ⟨f, ho⟩
    refine ⟨⟨f, fun j => by rw [hC j, hD j, Set.image_empty]⟩, ho, fun x => ?_,
      fun x => ?_⟩
    · exact ((Set.ext_iff.1 (hC 0) x.1).1 x.2).elim
    · exact ((Set.ext_iff.1 (hC 1) x.1).1 x.2).elim

/-- Property. Equivalent cobordisms use the same colours. -/
theorem range_colouring_eq_of_isEquivalent {C D : OpenClosedCobordism.{u} S}
    {e : C.faces.face 0 ≃ₜ D.faces.face 0} (h : C.IsEquivalent D e) : Set.range C.colouring = Set.range D.colouring := by
  obtain ⟨f, -, -, hc⟩ := h
  ext s
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe q
    have hy : f.toDiffeomorph x ∈ D.faces.face 1 := by
      rw [← f.image_face 1]
      exact ⟨x, x.2, rfl⟩
    exact ⟨.mk ⟨_, hy⟩, hc x ⟨_, hy⟩ rfl⟩
  · rintro ⟨q, rfl⟩
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe q
    obtain ⟨x, hx, hxy⟩ := (Set.ext_iff.1 (f.image_face 1) y.1).2 y.2
    exact ⟨.mk ⟨x, hx⟩, (hc ⟨x, hx⟩ y hxy.symm).symm⟩

end General

/-! ### Coloured unit squares -/

section Square

variable {S : Type}

/-- Example and non-example. The unit squares with the colours `(a, b)` and `(a', b')`, which
have the same black boundary, are equivalent exactly when `a = a'` and `b = b'`: a
diffeomorphism that fixes the corners maps the left edge to the left edge and the right edge
to the right edge. -/
theorem isEquivalent_square_iff (a b a' b' : S) :
    (square a b).IsEquivalent (square a' b') (Homeomorph.refl _) ↔ a = a' ∧ b = b' := by
  constructor
  · rintro ⟨f, -, he, hc⟩
    have h0 : f.toDiffeomorph (pt 0 0) = pt 0 0 := he ⟨pt 0 0, Or.inl rfl⟩
    have h1 : f.toDiffeomorph (pt 1 0) = pt 1 0 := he ⟨pt 1 0, Or.inl rfl⟩
    have hl := hc (leftPt 0) (leftPt 0) h0.symm
    have hr := hc (rightPt 0) (rightPt 0) h1.symm
    exact ⟨((colouring_left a' b' 0).symm.trans (hl.trans (colouring_left a b 0))).symm,
      ((colouring_right a' b' 0).symm.trans (hr.trans (colouring_right a b 0))).symm⟩
  · rintro ⟨rfl, rfl⟩
    exact isEquivalent_refl (square a b)

/-- Non-example. The unit square is not equivalent to the unit square with the same colours
and the opposite orientation: a diffeomorphism of the square that fixes the lower edge does
not reverse the orientation. -/
theorem not_isEquivalent_oppSquare (a b : S) :
    ¬ (square a b).IsEquivalent (oppSquare a b) (Homeomorph.refl _) := by
  rintro ⟨f, ho, he, -⟩
  exact not_isPreservedBy_neg_of_fix f.toDiffeomorph
    (fun s => he ⟨pt s 0, Or.inl rfl⟩) ho

/-- The identity on the black boundary is what separates the two squares of the last test:
the reflection `(s, t) ↦ (s, 1 - t)` in the horizontal midline is a diffeomorphism of
`⟨2⟩`-manifolds from the unit square to the unit square with the opposite orientation that
preserves the orientations and respects the colours.  It exchanges the two black edges: the
corner `(0, 0)` goes to the corner `(0, 1)`. -/
theorem exists_diffeomorph_square_oppSquare (a b : S) :
    ∃ f : JanichStructure.Diffeomorph (square a b).faces (oppSquare a b).faces,
      (square a b).orientation.IsPreservedBy (oppSquare a b).orientation f.toDiffeomorph ∧
        (∀ (x : (square a b).faces.face 1) (y : (oppSquare a b).faces.face 1),
          y.1 = f.toDiffeomorph x.1 →
            (oppSquare a b).colouring (.mk y) = (square a b).colouring (.mk x)) ∧
        f.toDiffeomorph (pt 0 0) = pt 0 1 :=
  ⟨reflectJanich, isPreservedBy_neg_reflectSq, colouring_reflectSq a b,
    Prod.ext (α := unitInterval) (β := unitInterval) rfl unitInterval.symm_zero⟩

end Square

/-! ### Coloured annuli -/

section Annulus

open WindowAnnulus

variable {S : Type}

/-- Example and non-example. The annuli with the colours `(a, b)` and `(c, d)` on their two
boundary circles have no black boundary.  They are equivalent exactly when the colours agree in
the same or in the opposite order: the half turn `(z, u) ↦ (-z, 1 - u)` of the annulus
preserves the orientation and exchanges the two circles.  When `a ≠ b`, the annuli with the
colours `(a, b)` and `(b, a)` are two different cobordisms that are equivalent. -/
theorem isEquivalent_annulus_iff (a b c d : S) :
    (annulus a b).IsEquivalent (annulus c d) (Homeomorph.refl _) ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    have hr := range_colouring_eq_of_isEquivalent h
    have mem : ∀ (p q s : S), s ∈ Set.range (annulus p q).colouring → s = p ∨ s = q := by
      rintro p q s ⟨k, rfl⟩
      show (if WindowAnnulus.continuous_side.connectedComponentsLift k then p else q) = p ∨
        (if WindowAnnulus.continuous_side.connectedComponentsLift k then p else q) = q
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    have inner : ∀ p q : S, p ∈ Set.range (annulus p q).colouring := fun p q =>
      ⟨_, colouring_innerPt p q 0⟩
    have outer : ∀ p q : S, q ∈ Set.range (annulus p q).colouring := fun p q =>
      ⟨_, colouring_outerPt p q 0⟩
    have ha := mem c d a (hr ▸ inner a b)
    have hb := mem c d b (hr ▸ outer a b)
    have hc := mem a b c (hr.symm ▸ inner c d)
    have hd := mem a b d (hr.symm ▸ outer c d)
    rcases ha with rfl | rfl
    · rcases hd with rfl | rfl
      · rcases hb with rfl | rfl
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
    · rcases hc with rfl | rfl
      · rcases hb with rfl | rfl
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact isEquivalent_refl (annulus a b)
    · exact ⟨turnJanich, isPreservedBy_turn, fun x => x.2.elim, colouring_turn a b⟩

end Annulus

end EquivalenceSanity

end OpenClosedCobordism
