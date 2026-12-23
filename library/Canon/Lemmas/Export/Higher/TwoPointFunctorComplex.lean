import Canon.Lemmas.InfinityTwo.HoVertex
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso
import Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty

/-!
# Maps out of two points, and the contractible interval

Restriction functors between homotopy categories of maps out of one and two points, for testing
criteria of categorical equivalence, and the trivial fibration from the nerve of the free
isomorphism to the point.

## Main results

* `Export.restriction_comp`, `Export.not_essSurj_restriction_fold`
* `Export.rlp_monomorphisms_coherentIso_toPoint`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite

namespace Export

/-- Two points. -/
abbrev twoPoints : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj Bool

/-- The inclusion of one of two points. -/
def pointIncl (b : Bool) : 𝟙_ SSet.{0} ⟶ twoPoints where
  app _ := ↾fun _ ↦ b

/-- The map collapsing two points. -/
noncomputable def twoPointsFold : twoPoints ⟶ 𝟙_ SSet.{0} := toUnit _

/-- Restriction along a map, on homotopy categories of maps into `Q`. -/
noncomputable abbrev restriction {A B : SSet.{u}} (k : A ⟶ B) (Q : SSet.{u}) :=
  (SSet.hoFunctor.map ((MonoidalClosed.pre k).app Q)).toFunctor

/-- Restriction is contravariantly functorial. -/
theorem restriction_comp {A B C : SSet.{u}} (k : A ⟶ B) (l : B ⟶ C) (Q : SSet.{u}) :
    restriction (k ≫ l) Q = restriction l Q ⋙ restriction k Q := by
  simp [restriction, MonoidalClosed.pre_map]

/-- Restriction along an identity is the identity. -/
theorem restriction_id (A Q : SSet.{u}) : restriction (𝟙 A) Q = 𝟭 _ := by
  simp [restriction, MonoidalClosed.pre_id]

/-- Collapsing after including a point is the identity. -/
theorem pointIncl_fold (b : Bool) : pointIncl b ≫ twoPointsFold = 𝟙 _ := toUnit_unique _ _

/-- Restriction along an inclusion of a point is a left inverse of restriction along the
collapse. -/
theorem restriction_fold_incl (b : Bool) (Q : SSet.{0}) :
    restriction twoPointsFold Q ⋙ restriction (pointIncl b) Q = 𝟭 _ := by
  rw [← restriction_comp, pointIncl_fold, restriction_id]

/-- The test quasicategory: the nerve of the discrete category with two objects. -/
abbrev discreteTwo : SSet.{0} := nerve (Discrete Bool)

/-- The vertex of the functor complex named by a map. -/
noncomputable def nameVertex {A Q : SSet.{0}} (φ : A ⟶ Q) : ((ihom A).obj Q) _⦋0⦌ :=
  (curry ((ρ_ A).hom ≫ φ)).app (op ⦋0⦌) PUnit.unit

/-- Restriction of a named map is the name of the composite. -/
theorem pre_nameVertex {A B Q : SSet.{0}} (k : A ⟶ B) (φ : B ⟶ Q) :
    ((MonoidalClosed.pre k).app Q).app (op ⦋0⦌) (nameVertex φ) =
      nameVertex (k ≫ φ) := by
  have h : curry ((ρ_ B).hom ≫ φ) ≫ (MonoidalClosed.pre k).app Q =
      curry ((ρ_ A).hom ≫ k ≫ φ) :=
    (curry_pre_app _ _).trans (by rw [MonoidalCategory.rightUnitor_naturality_assoc])
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) PUnit.unit

/-- Evaluation at the point. -/
noncomputable def pointEval {Q : SSet.{0}} : (ihom (𝟙_ SSet.{0})).obj Q ⟶ Q :=
  (λ_ _).inv ≫ (ihom.ev (𝟙_ SSet.{0})).app Q

/-- Evaluation of a named point gives back the point. -/
theorem pointEval_nameVertex {Q : SSet.{0}} (φ : 𝟙_ SSet.{0} ⟶ Q) :
    pointEval.app (op ⦋0⦌) (nameVertex φ) = φ.app (op ⦋0⦌) PUnit.unit := by
  have h : curry ((ρ_ _).hom ≫ φ) ≫ pointEval = φ := by
    rw [pointEval, ← Category.assoc, MonoidalCategory.leftUnitor_inv_naturality, Category.assoc,
      ← uncurry_eq, uncurry_curry, ← Category.assoc, ← MonoidalCategory.unitors_equal,
      Iso.inv_hom_id, Category.id_comp]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) PUnit.unit

/-- A vertex of the test quasicategory. -/
def testVertex (b : Bool) : discreteTwo _⦋0⦌ := nerveEquiv.symm (Discrete.mk b)

/-- A point of the test quasicategory. -/
def testPoint (b : Bool) : 𝟙_ SSet.{0} ⟶ discreteTwo :=
  SSet.const (testVertex b)

/-- The object of the homotopy category of maps from the point named by a point. -/
noncomputable def pointObj (b : Bool) :
    SSet.hoFunctor.obj ((ihom (𝟙_ SSet.{0})).obj discreteTwo) :=
  (SSet.hoFunctor.obj.equiv _).symm (nameVertex (testPoint b))

/-- Different points are not connected in the homotopy category. -/
theorem eq_of_hom_pointObj {b b' : Bool} (m : pointObj b ⟶ pointObj b') : b = b' := by
  have hv : ∀ c, pointEval.app (op ⦋0⦌) (nameVertex (testPoint c)) =
      testVertex c := fun c ↦ by
    rw [pointEval_nameVertex]
    exact (congrArg (fun w : ⦋0⦌ ⟶ ⦋0⦌ ↦ discreteTwo.map w.op (testVertex c))
      (Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 ⦋0⦌))).trans
        (Functor.map_id_apply discreteTwo _ (testVertex c))
  have ho : ∀ c, (SSet.hoNerveTo (Discrete Bool)).obj
      ((SSet.hoFunctor.map pointEval).toFunctor.obj (pointObj c)) = Discrete.mk c := fun c ↦ by
    rw [← SSet.hoNerveTo_obj (Discrete.mk c)]
    exact congrArg (fun w ↦ (SSet.hoNerveTo (Discrete Bool)).obj
      ((SSet.hoFunctor.obj.equiv discreteTwo).symm w)) (hv c)
  exact Discrete.eq_of_hom
    (eqToHom (ho b).symm ≫ (SSet.hoNerveTo _).map ((SSet.hoFunctor.map pointEval).toFunctor.map m) ≫
      eqToHom (ho b'))

/-- The map of two points onto the two points of the test quasicategory. -/
def testPair : twoPoints ⟶ discreteTwo where
  app n := ↾fun b ↦ discreteTwo.map (SimplexCategory.const n.unop ⦋0⦌ 0).op (testVertex b)
  naturality n m θ := ConcreteCategory.hom_ext _ _ fun b ↦ by
    exact (congrArg (fun w : op ⦋0⦌ ⟶ m ↦ discreteTwo.map w (testVertex b))
      (show (SimplexCategory.const m.unop ⦋0⦌ 0).op =
        (SimplexCategory.const n.unop ⦋0⦌ 0).op ≫ θ from Quiver.Hom.unop_inj (Subsingleton.elim _ _))).trans
      (Functor.map_comp_apply _ _ _ _)

/-- Including a point and mapping the pair is mapping the point. -/
theorem pointIncl_testPair (b : Bool) : pointIncl b ≫ testPair = testPoint b := rfl

/-- The object of the homotopy category of maps from two points named by the pair. -/
noncomputable def pairObj : SSet.hoFunctor.obj ((ihom twoPoints).obj discreteTwo) :=
  (SSet.hoFunctor.obj.equiv _).symm (nameVertex testPair)

/-- The restriction of the pair to either point. -/
theorem restriction_pairObj (b : Bool) :
    (restriction (pointIncl b) discreteTwo).obj pairObj = pointObj b := by
  show (SSet.hoFunctor.obj.equiv _).symm (((MonoidalClosed.pre (pointIncl b)).app
    discreteTwo).app (op ⦋0⦌) (nameVertex testPair)) = _
  rw [pre_nameVertex, pointIncl_testPair]
  rfl

/-- No map from the point restricts along the collapse to a map of two points connected to the
pair of different points. -/
theorem not_essSurj_restriction_fold : ¬ (restriction twoPointsFold discreteTwo).EssSurj := fun h ↦ by
  have e := (restriction twoPointsFold discreteTwo).objObjPreimageIso pairObj
  let z := (restriction twoPointsFold discreteTwo).objPreimage pairObj
  have hz : ∀ b, Nonempty (z ⟶ pointObj b) ∧ Nonempty (pointObj b ⟶ z) := fun b ↦ by
    have h1 := congrArg (fun F ↦ F.obj z) (restriction_fold_incl b discreteTwo)
    simp only [Functor.comp_obj, Functor.id_obj] at h1
    let i := eqToIso h1.symm ≪≫ (restriction (pointIncl b) discreteTwo).mapIso e ≪≫
      eqToIso (restriction_pairObj b)
    exact ⟨⟨i.hom⟩, ⟨i.inv⟩⟩
  obtain ⟨f⟩ := (hz false).2
  obtain ⟨g⟩ := (hz true).1
  exact Bool.false_ne_true (eq_of_hom_pointObj (f ≫ g))

/-- Restriction to one of two points is not full. -/
theorem not_full_restriction_incl : ¬ (restriction (pointIncl false) discreteTwo).Full := fun h ↦ by
  let F := restriction twoPointsFold discreteTwo
  have h1 := congrArg (fun G ↦ G.obj (pointObj false)) (restriction_fold_incl false discreteTwo)
  simp only [Functor.comp_obj, Functor.id_obj] at h1
  let m := (restriction (pointIncl false) discreteTwo).preimage
    (eqToHom ((restriction_pairObj false).trans h1.symm) :
      (restriction (pointIncl false) discreteTwo).obj pairObj ⟶
        (restriction (pointIncl false) discreteTwo).obj (F.obj (pointObj false)))
  have h2 := congrArg (fun G ↦ G.obj (pointObj false)) (restriction_fold_incl true discreteTwo)
  simp only [Functor.comp_obj, Functor.id_obj] at h2
  exact Bool.false_ne_true (eq_of_hom_pointObj (eqToHom (restriction_pairObj true).symm ≫
    (restriction (pointIncl true) discreteTwo).map m ≫ eqToHom h2)).symm

/-- Restriction on an object named by a vertex. -/
theorem restriction_obj {A B Q : SSet.{u}} (k : A ⟶ B) (w : ((ihom B).obj Q) _⦋0⦌) :
    (restriction k Q).obj ((SSet.hoFunctor.obj.equiv _).symm w) =
      (SSet.hoFunctor.obj.equiv _).symm (((MonoidalClosed.pre k).app Q).app (op ⦋0⦌) w) :=
  rfl

/-- Restriction along the map from the nerve of the free isomorphism to the point is not onto on
objects: the identity of the interval is not constant. -/
theorem not_surjective_restriction_toPoint :
    ¬ Function.Surjective (restriction (toUnit SSet.coherentIso.{0}) SSet.coherentIso).obj := fun h ↦ by
  obtain ⟨z, hz⟩ := h ((SSet.hoFunctor.obj.equiv _).symm (nameVertex (𝟙 SSet.coherentIso)))
  obtain ⟨w, rfl⟩ := SSet.exists_hoFunctor_obj_eq _ z
  rw [restriction_obj] at hz
  have hw : ((MonoidalClosed.pre (toUnit SSet.coherentIso.{0})).app SSet.coherentIso).app (op ⦋0⦌) w =
      nameVertex (𝟙 SSet.coherentIso) :=
    (SSet.hoFunctor.obj.equiv _).symm.injective hz
  have key : ∀ v : SSet.coherentIso.{0} _⦋0⦌,
      nameVertex (SSet.const v : 𝟙_ SSet.{0} ⟶ _) = w := fun v ↦ by
    let k : 𝟙_ SSet.{0} ⟶ SSet.coherentIso := SSet.const v
    have h1 : (MonoidalClosed.pre (toUnit SSet.coherentIso.{0})).app SSet.coherentIso ≫
        (MonoidalClosed.pre k).app SSet.coherentIso = 𝟙 _ := by
      rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map,
        toUnit_unique (k ≫ toUnit _) (𝟙 _), MonoidalClosed.pre_id]
      rfl
    have h2 := congrArg (((MonoidalClosed.pre k).app SSet.coherentIso).app (op ⦋0⦌)) hw
    have h4 := ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op ⦋0⦌)) w
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, h2, pre_nameVertex, Category.comp_id] at h4
    exact h4.trans (ConcreteCategory.id_apply (X := ((ihom (𝟙_ SSet.{0})).obj SSet.coherentIso).obj (op ⦋0⦌)) w)
  have h3 := congrArg (pointEval.app (op ⦋0⦌)) ((key SSet.coherentIso.x₀).trans (key SSet.coherentIso.x₁).symm)
  rw [pointEval_nameVertex, pointEval_nameVertex] at h3
  exact Bool.false_ne_true (congrArg (fun F : ComposableArrows WalkingIso 0 ↦
    WalkingIso.equivBool (F.obj 0)) h3)

/-- The map from the nerve of the free isomorphism to the point lifts against all
monomorphisms. -/
theorem rlp_monomorphisms_coherentIso_toPoint :
    (MorphismProperty.monomorphisms SSet.{0}).rlp (toUnit SSet.coherentIso) := by
  classical
  intro A B i (hi : Mono i)
  refine ⟨fun {f g} sq ↦ ?_⟩
  let v : B.obj (op ⦋0⦌) → ULift.{0} Bool := fun b ↦
    if h : ∃ a, i.app (op ⦋0⦌) a = b then Codiscrete.equivFun (f.app (op ⦋0⦌) h.choose) 0
    else ⟨false⟩
  let e : B ⟶ SSet.coherentIso :=
    { app := fun n ↦ ↾fun b ↦ Codiscrete.equivFun.symm fun k ↦
        v (B.map (SimplexCategory.const ⦋0⦌ n.unop k).op b)
      naturality := fun n m θ ↦ ConcreteCategory.hom_ext _ _ fun b ↦ by
        refine Codiscrete.equivFun.injective (funext fun k ↦ ?_)
        exact congrArg v ((Functor.map_comp_apply B θ (SimplexCategory.const ⦋0⦌ m.unop k).op b).symm.trans
          (congrArg (fun w ↦ B.map w b) (congrArg Quiver.Hom.op (SimplexCategory.const_comp _ θ.unop k)))) }
  refine ⟨⟨⟨e, NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun a ↦ ?_),
    toUnit_unique _ _⟩⟩⟩
  refine Codiscrete.equivFun.injective (funext fun k ↦ ?_)
  have hn := NatTrans.naturality_apply i (SimplexCategory.const ⦋0⦌ n.unop k).op a
  have hx : ∃ c, i.app (op ⦋0⦌) c =
      B.map (SimplexCategory.const ⦋0⦌ n.unop k).op (i.app n a) := ⟨_, hn⟩
  show v (B.map (SimplexCategory.const ⦋0⦌ n.unop k).op (i.app n a)) = _
  simp only [v, dif_pos hx]
  have hc : hx.choose = A.map (SimplexCategory.const ⦋0⦌ n.unop k).op a :=
    (mono_iff_injective (i.app (op ⦋0⦌))).1 inferInstance (hx.choose_spec.trans hn.symm)
  rw [hc, NatTrans.naturality_apply f]
  rfl

end Export
