/-
Naturality of the isomorphisms of an attachment in the object attached to.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.AttachSites

/-!
# The associativity, unit and loop of an attachment are natural

* `DiskFunctor.AttachSite.assoc_natural`, `unit_natural`, `loop_natural`.
-/

open CategoryTheory

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor.AttachSite

universe v u vC uC

open Elements

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{v, u} hC P} {D : F.DiscOperations}
  (O : AttachSite D) {x y : F.obj O.base} (f : x ⟶ y) (a b : F.obj D.disc)

/-- A map of the object beside two discs. -/
abbrev twiceMap : O.twicePt x a b ⟶ O.twicePt y a b :=
  O.twice.liftMap (O.pair.value.map (show (x, a) ⟶ (y, a) from (f, 𝟙 a))) (𝟙 b)

theorem liftMap_toAct :
    O.pair.liftMap f (𝟙 a) ≫ O.toAct y a = O.toAct x a ≫ lift ((O.act.obj a).map f) :=
  O.pair.liftMap_toAlong O.attach f (𝟙 a)

theorem twiceMap_initPart :
    O.twiceMap f a b ≫ O.initPart y a b = O.initPart x a b ≫ O.pair.liftMap f (𝟙 a) :=
  O.twice.liftMap_proj₁ _ _

theorem twiceMap_proj₂ : O.twiceMap f a b ≫ O.twice.proj₂ _ b = O.twice.proj₂ _ b := by
  refine (O.twice.liftMap_proj₂ _ _).trans ?_
  rw [lift_id]
  exact Category.comp_id _

theorem twiceMap_firstMor :
    O.twiceMap f a b ≫ O.firstMor y a b =
      O.firstMor x a b ≫ O.pair.liftMap ((O.act.obj a).map f) (𝟙 b) := by
  refine (O.pair.isPairing _ b).hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, Pairing.liftMap_proj₁, firstMor_proj₁,
      firstMor_proj₁_assoc, ← Category.assoc,
      O.twiceMap_initPart f a b, Category.assoc, O.liftMap_toAct f a]
  · rw [Category.assoc, Category.assoc, Pairing.liftMap_proj₂, firstMor_proj₂,
      firstMor_proj₂_assoc, O.twiceMap_proj₂ f a b, lift_id]
    exact (Category.comp_id _).symm

theorem twiceMap_discsMor : O.twiceMap f a b ≫ O.discsMor y a b = O.discsMor x a b := by
  refine (D.pair.isPairing a b).hom_ext ?_ ?_
  · rw [Category.assoc, discsMor_proj₁, discsMor_proj₁,
      ← Category.assoc, O.twiceMap_initPart f a b, Category.assoc, Pairing.liftMap_proj₂, lift_id]
    exact congrArg (O.initPart x a b ≫ ·) (Category.comp_id _)
  · rw [Category.assoc, discsMor_proj₂, discsMor_proj₂,
      O.twiceMap_proj₂ f a b]

theorem twiceMap_productMor :
    O.twiceMap f a b ≫ O.productMor y a b =
      O.productMor x a b ≫ O.pair.liftMap f (𝟙 ((D.mul.obj a).obj b)) := by
  refine (O.pair.isPairing _ _).hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, Pairing.liftMap_proj₁, productMor_proj₁,
      productMor_proj₁_assoc, ← Category.assoc,
      O.twiceMap_initPart f a b, Category.assoc, Pairing.liftMap_proj₁]
  · rw [Category.assoc, Category.assoc, Pairing.liftMap_proj₂, productMor_proj₂,
      productMor_proj₂_assoc, ← Category.assoc,
      O.twiceMap_discsMor f a b, lift_id]
    exact (congrArg (_ ≫ ·) (Category.comp_id _)).symm

theorem addNoneMor_natural :
    lift f ≫ O.addNoneMor y = O.addNoneMor x ≫ O.pair.liftMap f (𝟙 D.one) := by
  refine (O.pair.isPairing _ _).hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, Pairing.liftMap_proj₁, addNoneMor_proj₁,
      addNoneMor_proj₁_assoc]
    exact Category.comp_id _
  · rw [Category.assoc, Category.assoc, Pairing.liftMap_proj₂, addNoneMor_proj₂,
      addNoneMor_proj₂_assoc, ← Category.assoc,
      D.point_ext (lift f ≫ D.toPoint O.toNone) (D.toPoint O.toNone), lift_id]
    exact (congrArg (_ ≫ ·) (Category.comp_id _)).symm

/-- Associativity is natural in the object attached to. -/
theorem assoc_natural :
    (O.act.obj b).map ((O.act.obj a).map f) ≫ (O.assoc y a b).hom =
      (O.assoc x a b).hom ≫ (O.act.obj ((D.mul.obj a).obj b)).map f := by
  refine (pathCompare_natural (n := O.firstMor x a b ≫ O.toAct _ b)
    (n' := O.productMor x a b ≫ O.toAct x _) (m := O.firstMor y a b ≫ O.toAct _ b)
    (m' := O.productMor y a b ≫ O.toAct y _) (O.twiceMap f a b) O.assocPath O.assocPath ?_ ?_
    fun _ => (Category.id_comp _).symm).symm
  · rw [← Category.assoc, O.twiceMap_firstMor f a b, Category.assoc, Category.assoc,
      O.liftMap_toAct ((O.act.obj a).map f) b]
  · rw [← Category.assoc, O.twiceMap_productMor f a b, Category.assoc, Category.assoc,
      O.liftMap_toAct f _]

/-- The unit is natural in the object attached to. -/
theorem unit_natural :
    (O.act.obj D.one).map f ≫ (O.unit y).hom = (O.unit x).hom ≫ f := by
  refine (pathCompare_natural (n := O.addNoneMor x ≫ O.toAct x D.one) (n' := 𝟙 _)
    (m := O.addNoneMor y ≫ O.toAct y D.one) (m' := 𝟙 _) (lift f) O.unitPath O.unitPath ?_ ?_
    fun _ => (Category.id_comp _).symm).symm
  · rw [← Category.assoc, O.addNoneMor_natural f, Category.assoc, Category.assoc,
      O.liftMap_toAct f D.one]
  · exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- The loop is natural in the object attached to. -/
theorem loop_natural :
    (O.act.obj a).map f ≫ (O.loop y a).hom = (O.loop x a).hom ≫ (O.act.obj a).map f :=
  (pathCompare_natural (n := O.toAct x a) (n' := O.toAct x a) (m := O.toAct y a)
    (m' := O.toAct y a) (O.pair.liftMap f (𝟙 a)) O.loopPath O.loopPath (O.liftMap_toAct f a).symm
    (O.liftMap_toAct f a).symm fun _ => (Category.id_comp _).symm).symm

end FactorizationHomology.Bridge.DiskFunctor.AttachSite

end
