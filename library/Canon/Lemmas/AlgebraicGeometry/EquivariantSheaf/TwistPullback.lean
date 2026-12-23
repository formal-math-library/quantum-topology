/-
Derived pullback commutes with twists.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.Pullback
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.Composite
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.Reindex
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PushforwardPoint

/-!
# Derived pullback commutes with twists

Lowering all weights by `m` is an automorphism of the category of opens and weights, and it
fixes the bimodule of an equivariant morphism.  So it carries bar complexes to bar complexes and
the derived pullback commutes with the twist `{m}`.

## Main definitions and results

* `AlgebraicGeometry.GradedRingDiagram.Site.shiftWeight_bijective`
* `AlgebraicGeometry.GradedRingDiagram.Map.bimoduleShift`
* `AlgebraicGeometry.GradedRingDiagram.derivedTwistPullbackIso`
-/

open CategoryTheory CategoryTheory.Linear Limits ComplexShape

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q}

namespace Site

theorem shiftWeight_bijective (m : ℤ) :
    Function.Bijective (Site.shiftWeight (X := X) m).obj := by
  refine ⟨fun A B h => ?_, fun B => ⟨⟨B.pos, B.wt + m⟩, ?_⟩⟩
  · obtain ⟨a, i⟩ := A
    obtain ⟨b, j⟩ := B
    have h' : (Site.mk a (i - m) : X.Site) = Site.mk b (j - m) := h
    simp only [Site.mk.injEq, sub_left_inj] at h'
    rw [h'.1, h'.2]
  · show Site.mk B.pos (B.wt + m - m) = B
    rw [add_sub_cancel_right]

/-- Lowering all weights by `m` does not change the functions of the arrows. -/
theorem homSubmodule_shiftWeight (m : ℤ) (A B : X.Site) :
    homSubmodule (⟨A.pos, A.wt - m⟩ : X.Site) ⟨B.pos, B.wt - m⟩ = homSubmodule A B := by
  ext f
  exact and_congr_left' (iff_of_eq (congrArg (fun d => f ∈ X.piece B.pos d)
    (sub_sub_sub_cancel_right B.wt A.wt m)))

instance shiftWeight_faithful (m : ℤ) : (Site.shiftWeight (X := X) m).Faithful where
  map_injective {_ _} g g' h := Subtype.ext
    (((shiftWeight_map_val m g).symm.trans (congrArg Subtype.val h)).trans
      (shiftWeight_map_val m g'))

instance shiftWeight_full (m : ℤ) : (Site.shiftWeight (X := X) m).Full where
  map_surjective {A B} g := ⟨⟨g.1, homSubmodule_shiftWeight m A B ▸ g.2⟩,
    Subtype.ext (shiftWeight_map_val m _)⟩

end Site

namespace Map

variable (φ : Map X Y) (m : ℤ)

/-- Lowering both weights by `m` does not change the functions of the bimodule. -/
theorem homTo_shiftWeight (A : Y.Site) (B : X.Site) :
    φ.homTo ((Site.shiftWeight m).obj A) ((Site.shiftWeight m).obj B) = φ.homTo A B := by
  ext f
  exact and_congr_left' (iff_of_eq (congrArg (fun d => f ∈ X.piece B.pos d)
    (sub_sub_sub_cancel_right B.wt A.wt m)))

/-- Lowering the weights does not change restriction followed by multiplication. -/
theorem resMul_shiftWeight {B B' : X.Site} (g : B ⟶ B') (f : X.ring B.pos) :
    resMul ((Site.shiftWeight m).map g) f = resMul g f := by
  by_cases h : B.pos ≤ B'.pos
  · exact ((resMul_apply ((Site.shiftWeight m).map g) h f).trans
      (congrArg (X.res h f * ·) (Site.shiftWeight_map_val m g))).trans (resMul_apply g h f).symm
  · rw [resMul, resMul, dif_neg h]
    exact LinearMap.congr_fun (dif_neg h) f

/-- Lowering the weights does not change pullback of morphisms. -/
theorem pullFun_shiftWeight {A' A : Y.Site} (g : A' ⟶ A) (U : P) :
    φ.pullFun ((Site.shiftWeight m).map g) U = φ.pullFun g U := by
  by_cases h : A.pos ≤ φ.base U
  · exact ((φ.pullFun_of_le ((Site.shiftWeight m).map g) h).trans
      (congrArg (fun x => φ.app U (Y.res h x)) (Site.shiftWeight_map_val m g))).trans
        (φ.pullFun_of_le g h).symm
  · rw [pullFun, pullFun, dif_neg h]
    exact dif_neg h

/-- The functions of the bimodule at lowered weights, as the functions of the bimodule. -/
def homToShiftIso (A : Y.Site) (B : X.Site) :
    (φ.bimoduleObj A).obj.obj B ≅
      (φ.bimoduleObj ((Site.shiftWeight m).obj A)).obj.obj ((Site.shiftWeight m).obj B) :=
  (LinearEquiv.ofEq (φ.homTo A B)
    (φ.homTo ((Site.shiftWeight m).obj A) ((Site.shiftWeight m).obj B) :
      Submodule ℂ (X.ring B.pos))
    (φ.homTo_shiftWeight m A B).symm).toModuleIso

theorem coe_homToShiftIso (A : Y.Site) (B : X.Site) (f : φ.homTo A B) :
    (((φ.homToShiftIso m A B).hom f).1 : X.ring B.pos) = f.1 :=
  LinearEquiv.coe_ofEq_apply (φ.homTo_shiftWeight m A B).symm f

/-- A value of `bimoduleShift`. -/
def bimoduleShiftApp (A : Y.Site) :
    φ.bimoduleObj A ≅ (RightModule.restrict (Site.shiftWeight (X := X) m)).obj
      (φ.bimoduleObj ((Site.shiftWeight m).obj A)) :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (fun B => φ.homToShiftIso m A B)
    fun {B B'} g => ModuleCat.hom_ext <| LinearMap.ext fun (f : φ.homTo A B) => Subtype.ext
      ((φ.coe_homToShiftIso m A B' ⟨resMul g f.1, φ.resMul_mem g f.2⟩).trans
        ((resMul_shiftWeight m g f.1).symm.trans
          (congrArg (resMul ((Site.shiftWeight m).map g))
            (φ.coe_homToShiftIso m A B f).symm))))

/-- **The bimodule of a morphism is fixed by lowering all weights.** -/
def bimoduleShift :
    φ.bimodule ≅ (Site.shiftWeight (X := Y) m).op ⋙ φ.bimodule ⋙
      RightModule.restrict (Site.shiftWeight (X := X) m) :=
  NatIso.ofComponents (fun A => φ.bimoduleShiftApp m A.unop) fun {A A'} g =>
    ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun B => ModuleCat.hom_ext <|
      LinearMap.ext fun (f : φ.homTo A.unop B) => Subtype.ext
        ((φ.coe_homToShiftIso m A'.unop B
            ⟨φ.pullFun g.unop B.pos * f.1, φ.pullFun_mul_mem g.unop f.2⟩).trans
          ((congrArg (· * f.1) (φ.pullFun_shiftWeight m g.unop B.pos).symm).trans
            (congrArg (φ.pullFun ((Site.shiftWeight m).map g.unop) B.pos * ·)
              (φ.coe_homToShiftIso m A.unop B f).symm)))

end Map

variable (φ : Map X Y) (m : ℤ)

/-- The bar complex of a morphism commutes with twists. -/
def twistBarIso :
    Y.twist m ⋙ RightModule.bar φ.bimodule ≅
      RightModule.bar φ.bimodule ⋙ (X.twist m).mapHomologicalComplex (up ℤ) :=
  @asIso _ _ _ _ (RightModule.barReindex (Site.shiftWeight (X := Y) m)
      (Site.shiftWeight (X := X) m) (φ.bimoduleShift m).hom)
    (RightModule.isIso_barReindex (k := ℂ) (Site.shiftWeight (X := Y) m)
      (Site.shiftWeight (X := X) m) (φ.bimoduleShift m).hom (Site.shiftWeight_bijective m))

instance (J : Type) : PreservesColimitsOfShape (Discrete J) (X.twist m) :=
  inferInstanceAs (PreservesColimitsOfShape (Discrete J)
    (RightModule.restrict (k := ℂ) (Site.shiftWeight (X := X) m)))

/-- The totalised bar complex of a morphism commutes with twists. -/
def twistTotalisationBarIso :
    (Y.twist m).mapHomologicalComplex (up ℤ) ⋙
        HomologicalComplex₂.totalisation (RightModule.bar φ.bimodule) ≅
      HomologicalComplex₂.totalisation (RightModule.bar φ.bimodule) ⋙
        (X.twist m).mapHomologicalComplex (up ℤ) :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
      (Functor.mapHomologicalComplexCompIso (twistBarIso φ m) (up ℤ)) _ ≪≫
    HomologicalComplex₂.totalisationMapIso (X.twist m) (RightModule.bar φ.bimodule)

/-- **The derived pullback commutes with the twist `{m}`.** -/
def derivedTwistPullbackIso :
    Y.derivedTwist m ⋙ derivedPullback φ ≅ derivedPullback φ ⋙ X.derivedTwist m :=
  let T := HomologicalComplex₂.totalisation (RightModule.bar φ.bimodule)
  Functor.isoWhiskerRight (CochainComplex.descendMapIso (Y.twist m)).symm _ ≪≫
    (CochainComplex.descendComp _ T).symm ≪≫
    CochainComplex.descendNatIso (twistTotalisationBarIso φ m) ≪≫
    CochainComplex.descendComp T _ ≪≫
    Functor.isoWhiskerLeft _ (CochainComplex.descendMapIso (X.twist m))

end AlgebraicGeometry.GradedRingDiagram

end
