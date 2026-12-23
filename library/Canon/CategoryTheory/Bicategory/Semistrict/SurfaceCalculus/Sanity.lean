import Canon.CategoryTheory.Bicategory.Semistrict.SurfaceCalculus
import Canon.CategoryTheory.Bicategory.Semistrict.Spherical
import Canon.Lemmas.Bicategory.GradedFoldSemistrict

/-!
# Tests for the crotch, the saddle, and the birth and death of a circle

In every pivotal 2-category the birth followed by the death of a circle labelled by `A` is the
back 2-spherical trace of the identity of `A`, the value of the sphere labelled by `A`, and the
saddle followed by the crotch is the left planar trace of the identity of the fold.  The two
pairs satisfy the triangle equations of adjunctions.  In the graded lines with folds the four
2-morphisms of the object `1` are `2`, `2`, `3`, `3`, so they differ from their rescalings by
the value `4` of the sphere.
-/

namespace CategoryTheory.Bicategory.SurfaceCalculusSanity

open SemistrictMonoidal

section General

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : SemistrictMonoidal B}
  {P : M.PlanarPivotal} (V : Pivotal P) (A : B)

/-- A chosen unit followed by the counit of the other adjunction, along equalities of the
1-morphisms, is the right planar trace of the identity. -/
theorem unit_counit_eq_rightTrace {X Y : B} (f : X ⟶ Y) (g : Y ⟶ X) (h₁ : P.dual g = f)
    (h₂ : P.dual f = g) :
    ((P.adj g).unit ≫ eqToHom (congrArg (g ≫ ·) h₁)) ≫
        eqToHom (congrArg (· ≫ f) h₂.symm) ≫ (P.adj f).counit =
      P.rightTrace (𝟙 f) := by
  subst h₂
  simp [PlanarPivotal.rightTrace]

/-- A chosen unit followed by the counit of the other adjunction, along equalities of the
1-morphisms, is the left planar trace of the identity. -/
theorem unit_counit_eq_leftTrace {X Y : B} (f : X ⟶ Y) (g : Y ⟶ X) (h₁ : P.dual g = f)
    (h₂ : P.dual f = g) :
    ((P.adj f).unit ≫ eqToHom (congrArg (f ≫ ·) h₂)) ≫
        eqToHom (congrArg (· ≫ g) h₁.symm) ≫ (P.adj g).counit =
      P.leftTrace (𝟙 f) := by
  subst h₂
  simp [PlanarPivotal.leftTrace]

/-- The triangle equation of a chosen adjunction, transported along an equality of the
1-morphisms. -/
theorem leftZigzag_transport {X Y : B} (f : X ⟶ Y) (g : Y ⟶ X) (h : P.dual f = g) :
    leftZigzag ((P.adj f).unit ≫ eqToHom (congrArg (f ≫ ·) h))
        (eqToHom (congrArg (· ≫ f) h.symm) ≫ (P.adj f).counit) =
      (λ_ f).hom ≫ (ρ_ f).inv := by
  subst h
  simp

/-- The birth followed by the death of a circle is the right planar trace of the identity of
the fold `e_A`. -/
theorem circleBirth_circleDeath :
    V.circleBirth A ≫ V.circleDeath A = P.rightTrace (𝟙 (V.ev A)) :=
  unit_counit_eq_rightTrace _ _ (V.dual_foldDual A) (V.dual_ev_eq_foldDual A)

/-- The birth followed by the death of a circle is the back 2-spherical trace of the identity
of `A`: the value of the sphere labelled by `A`. -/
theorem backTrace_id_eq_circleBirth_circleDeath :
    V.backTrace (𝟙 (𝟙 A)) = V.circleBirth A ≫ V.circleDeath A := by
  rw [circleBirth_circleDeath V A]
  unfold Pivotal.backTrace
  rw [CategoryTheory.Functor.map_id, id_whiskerRight]
  have h : (M.tensorRight (V.dualObj A)).obj (𝟙 A) ≫ V.ev A = V.ev A := by
    rw [M.tensorRight_id, Category.id_comp]
  rw [h]

/-- The saddle followed by the crotch is the left planar trace of the identity of the fold. -/
theorem saddle_crotch : V.saddle A ≫ V.crotch A = P.leftTrace (𝟙 (V.ev A)) :=
  unit_counit_eq_leftTrace _ _ (V.dual_foldDual A) (V.dual_ev_eq_foldDual A)

/-- The triangle equation of the saddle and the death of a circle. -/
theorem leftZigzag_saddle_circleDeath :
    leftZigzag (V.saddle A) (V.circleDeath A) =
      (λ_ (V.ev A)).hom ≫ (ρ_ (V.ev A)).inv :=
  leftZigzag_transport _ _ (V.dual_ev_eq_foldDual A)

/-- The triangle equation of the birth of a circle and the crotch. -/
theorem leftZigzag_circleBirth_crotch :
    leftZigzag (V.circleBirth A) (V.crotch A) =
      (λ_ (V.foldDual A)).hom ≫ (ρ_ (V.foldDual A)).inv :=
  leftZigzag_transport _ _ (V.dual_foldDual A)

end General

section Folds

open GradedFold

/-- The saddle of the odd object `1` is the chosen unit `χ(1) = 2` of its fold. -/
theorem saddle_gradedFold_one :
    DRCopairingExample.Cell2.val (semistrictPivotal.saddle (⟨1⟩ : Ob)) = 2 := by
  decide

/-- The crotch of the object `1` is the chosen counit `χ(-1)⁻¹ = 2` of the dual fold. -/
theorem crotch_gradedFold_one :
    DRCopairingExample.Cell2.val (semistrictPivotal.crotch (⟨1⟩ : Ob)) = 2 := by
  decide

/-- The birth of a circle labelled by `1` is the chosen unit `χ(-1) = 3` of the dual fold. -/
theorem circleBirth_gradedFold_one :
    DRCopairingExample.Cell2.val (semistrictPivotal.circleBirth (⟨1⟩ : Ob)) = 3 := by
  decide

/-- The death of a circle labelled by `1` is the chosen counit `χ(1)⁻¹ = 3` of its fold. -/
theorem circleDeath_gradedFold_one :
    DRCopairingExample.Cell2.val (semistrictPivotal.circleDeath (⟨1⟩ : Ob)) = 3 := by
  decide

/-- The birth and the death of a circle labelled by `1` are not inverse to each other. -/
theorem circleBirth_circleDeath_gradedFold_ne_id :
    semistrictPivotal.circleBirth (⟨1⟩ : Ob) ≫ semistrictPivotal.circleDeath (⟨1⟩ : Ob) ≠
      𝟙 _ := by
  decide

/-- The birth and the death of a circle labelled by the even object `2` are inverse to each
other. -/
theorem circleBirth_circleDeath_gradedFold_two :
    semistrictPivotal.circleBirth (⟨2⟩ : Ob) ≫ semistrictPivotal.circleDeath (⟨2⟩ : Ob) =
      𝟙 _ := by
  decide

end Folds

end CategoryTheory.Bicategory.SurfaceCalculusSanity
