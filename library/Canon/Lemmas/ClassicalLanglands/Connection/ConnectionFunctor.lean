import Canon.Lemmas.ClassicalLanglands.Connection.FrameDerivative

/-!
# The presheaf of connections on the pullbacks of a bundle

For an invertible module `M` on `A × B`, a scheme `Y` over `B` has the commuting derivatives along
the lifted invariant frame on the pullback of `M` to `A × Y`. They pull back, so they form a
presheaf on schemes over `B`.

## Main results

* `ClassicalLanglands.connectionFunctor`: the presheaf.
* `ClassicalLanglands.restrictDerivatives_eq`: its restriction is the pullback.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite
  DerivedGeometry

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {A B : Over (Spec (CommRingCat.of k))} [GrpObj A]

/-- A scheme over `B`, as a point of `B` with values in it. -/
def point (Y : Over B.left) : (Over.map B.hom).obj Y ⟶ B :=
  Over.homMk Y.hom

omit [GrpObj A] in
/-- A map over `B` commutes with the points. -/
theorem map_comp_point {Y Z : Over B.left} (g : Y ⟶ Z) :
    (Over.map B.hom).map g ≫ point Z = point Y :=
  Over.OverMorphism.ext (Over.w g)

variable [IsCommMonObj A] (F : InvariantFrame A) {M : (A ⊗ B).left.Modules}
  (hM : Scheme.Modules.IsInvertible M)

include hM in
/-- Derivatives pull back along a map over `B`. -/
theorem exists_isPullbackDerivative_map {Y Z : Over B.left} (g : Y ⟶ Z) (a : (FrameDerivative F
    ((Scheme.Modules.pullback (A ◁ point Z).left).obj M))) :
    ∃ a' : (FrameDerivative F ((Scheme.Modules.pullback
        (A ◁ point Y).left).obj M)), IsPullbackDerivative ((Over.map B.hom).map g)
        (map_comp_point g) a a' :=
  (FrameDerivative.exists_isPullbackDerivative hM _ (map_comp_point g) a).imp fun _ h => h.1

/-- The pullback of derivatives along a map over `B`. -/
def restrictDerivatives {Y Z : Over B.left} (g : Y ⟶ Z) (a : (FrameDerivative F
    ((Scheme.Modules.pullback (A ◁ point Z).left).obj M))) : (FrameDerivative F
    ((Scheme.Modules.pullback (A ◁ point Y).left).obj M)) :=
  (exists_isPullbackDerivative_map F hM g a).choose

/-- It is the pullback. -/
theorem isPullbackDerivative_restrictDerivatives {Y Z : Over B.left} (g : Y ⟶ Z) (a :
    (FrameDerivative F ((Scheme.Modules.pullback (A ◁ point Z).left).obj M))) :
    IsPullbackDerivative ((Over.map B.hom).map g) (map_comp_point g) a
        (restrictDerivatives F hM g a) :=
  (exists_isPullbackDerivative_map F hM g a).choose_spec

/-- A pullback along a map over `B` is the restriction. -/
theorem restrictDerivatives_eq {Y Z : Over B.left} (g : Y ⟶ Z) {a : (FrameDerivative F
    ((Scheme.Modules.pullback (A ◁ point Z).left).obj M))}
    {a' : (FrameDerivative F ((Scheme.Modules.pullback (A ◁ point Y).left).obj M))}
    (h : IsPullbackDerivative ((Over.map B.hom).map g) (map_comp_point g) a a') :
    restrictDerivatives F hM g a = a' :=
  (isPullbackDerivative_restrictDerivatives F hM g a).unique hM h

/-- Restriction is horizontal for the canonical map of the pullbacks. -/
theorem horizontal_restrictDerivatives {Y Z : Over B.left} (g : Y ⟶ Z) (a : (FrameDerivative F
    ((Scheme.Modules.pullback (A ◁ point Z).left).obj M)))
    (i : Fin F.rank) (W : (A ⊗ (Over.map B.hom).obj Z).left.Opens)
    (s : Γ((Scheme.Modules.pullback (A ◁ point Z).left).obj M, W)) :
    Scheme.Modules.pushApp (A ◁ (Over.map B.hom).map g).left
        (Scheme.Modules.transitionHom (whiskerLeft_comp_left (map_comp_point g)) M) W
        (a.op i W s) =
      (restrictDerivatives F hM g a).op i _
        (Scheme.Modules.pushApp (A ◁ (Over.map B.hom).map g).left
          (Scheme.Modules.transitionHom (whiskerLeft_comp_left (map_comp_point g)) M) W s) := by
  obtain ⟨b, hb, hh⟩ := FrameDerivative.exists_isPullbackDerivative hM _ (map_comp_point g) a
  rw [restrictDerivatives_eq F hM g hb]
  exact hh i W s

/-- Restriction along an identity. -/
theorem restrictDerivatives_id (Y : Over B.left) (a : (FrameDerivative F
    ((Scheme.Modules.pullback (A ◁ point Y).left).obj M))) :
    restrictDerivatives F hM (𝟙 Y) a = a := by
  refine restrictDerivatives_eq F hM _ ?_
  have h : ∀ (f : (Over.map B.hom).obj Y ⟶ (Over.map B.hom).obj Y)
      (hf : f ≫ point Y = point Y), f = 𝟙 _ → IsPullbackDerivative f hf a a := by
    rintro f hf rfl
    exact isPullbackDerivative_id a
  exact h _ _ ((Over.map B.hom).map_id Y)

/-- Restriction along a composite. -/
theorem restrictDerivatives_comp {X Y Z : Over B.left} (g : X ⟶ Y) (h : Y ⟶ Z)
    (a : (FrameDerivative F ((Scheme.Modules.pullback (A ◁ point Z).left).obj M))) :
    restrictDerivatives F hM (g ≫ h) a =
      restrictDerivatives F hM g (restrictDerivatives F hM h a) := by
  refine restrictDerivatives_eq F hM _ ?_
  have hcomp : ∀ (f : (Over.map B.hom).obj X ⟶ (Over.map B.hom).obj Z)
      (hf : f ≫ point Z = point X),
      f = (Over.map B.hom).map g ≫ (Over.map B.hom).map h →
        IsPullbackDerivative f hf a (restrictDerivatives F hM g
            (restrictDerivatives F hM h a)) := by
    rintro f hf rfl
    exact (isPullbackDerivative_restrictDerivatives F hM h a).comp
      (isPullbackDerivative_restrictDerivatives F hM g _)
  exact hcomp _ _ ((Over.map B.hom).map_comp g h)

/-- The commuting derivatives along the frame on the pullbacks of `M`, as a presheaf on schemes
over `B`. -/
def connectionFunctor : (Over B.left)ᵒᵖ ⥤ Type u where
  obj Y := (FrameDerivative F ((Scheme.Modules.pullback (A ◁ point Y.unop).left).obj M))
  map g := ↾ fun a => restrictDerivatives F hM g.unop a
  map_id Y := by
    apply ConcreteCategory.hom_ext
    intro a
    exact restrictDerivatives_id F hM Y.unop a
  map_comp g h := by
    apply ConcreteCategory.hom_ext
    intro a
    exact restrictDerivatives_comp F hM h.unop g.unop a

end ClassicalLanglands

end
