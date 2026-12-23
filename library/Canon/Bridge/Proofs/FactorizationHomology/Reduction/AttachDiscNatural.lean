/-
Naturality of the associativity of an attachment in the discs.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.AttachSites

/-!
# Associativity of an attachment is natural in the discs

* `DiskFunctor.AttachSite.assoc_natural_disc`: the statement.
-/

open CategoryTheory

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor.AttachSite

universe v u vC uC

open Elements

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{v, u} hC P} {D : F.DiscOperations}
  (O : AttachSite D) (x : F.obj O.base) {a a' b b' : F.obj D.disc} (g : a ⟶ a') (h : b ⟶ b')

/-- Maps of the two discs beside the object. -/
abbrev discsMap : O.twicePt x a b ⟶ O.twicePt x a' b' :=
  O.twice.liftMap (O.pair.value.map (show (x, a) ⟶ (x, a') from (𝟙 x, g))) h

theorem discsMap_initPart :
    O.discsMap x g h ≫ O.initPart x a' b' = O.initPart x a b ≫ O.pair.liftMap (𝟙 x) g :=
  O.twice.liftMap_proj₁ _ _

theorem discsMap_discsMor :
    O.discsMap x g h ≫ O.discsMor x a' b' = O.discsMor x a b ≫ D.pair.liftMap g h := by
  refine (D.pair.isPairing a' b').hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, Pairing.liftMap_proj₁, discsMor_proj₁,
      discsMor_proj₁_assoc, ← Category.assoc, O.discsMap_initPart x g h, Category.assoc,
      Pairing.liftMap_proj₂]
  · rw [Category.assoc, Category.assoc, Pairing.liftMap_proj₂, discsMor_proj₂,
      discsMor_proj₂_assoc]
    exact O.twice.liftMap_proj₂ _ _

theorem discsMap_firstMor :
    O.discsMap x g h ≫ O.firstMor x a' b' ≫ O.toAct _ b' =
      (O.firstMor x a b ≫ O.toAct _ b) ≫
        lift ((O.act.obj b).map ((O.act.map g).app x) ≫ (O.act.map h).app _) := by
  have hp : O.discsMap x g h ≫ O.firstMor x a' b' =
      O.firstMor x a b ≫ O.pair.liftMap ((O.act.map g).app x) h := by
    refine (O.pair.isPairing _ b').hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, Pairing.liftMap_proj₁, firstMor_proj₁,
        firstMor_proj₁_assoc, ← Category.assoc, O.discsMap_initPart x g h, Category.assoc]
      exact congrArg (O.initPart x a b ≫ ·) (O.pair.liftMap_id_toAlong O.attach g)
    · rw [Category.assoc, Category.assoc, Pairing.liftMap_proj₂, firstMor_proj₂,
        firstMor_proj₂_assoc]
      exact O.twice.liftMap_proj₂ _ _
  rw [← Category.assoc, hp, Category.assoc, Category.assoc]
  exact congrArg (O.firstMor x a b ≫ ·) ((O.pair.liftMap_toAlong O.attach _ h).trans
    (congrArg (fun t => O.toAct _ b ≫ lift t) (O.pair.map_value_eq O.attach _ h)))

theorem discsMap_productMor :
    O.discsMap x g h ≫ O.productMor x a' b' ≫ O.toAct x _ =
      (O.productMor x a b ≫ O.toAct x _) ≫
        lift ((O.act.map ((D.mul.map g).app b ≫ (D.mul.obj a').map h)).app x) := by
  have hp : O.discsMap x g h ≫ O.productMor x a' b' =
      O.productMor x a b ≫ O.pair.liftMap (𝟙 x) ((D.mul.map g).app b ≫ (D.mul.obj a').map h) := by
    refine (O.pair.isPairing _ _).hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, Pairing.liftMap_proj₁, productMor_proj₁,
        productMor_proj₁_assoc, ← Category.assoc, O.discsMap_initPart x g h, Category.assoc,
        Pairing.liftMap_proj₁]
    · rw [Category.assoc, Category.assoc, Pairing.liftMap_proj₂, productMor_proj₂,
        productMor_proj₂_assoc, ← Category.assoc, O.discsMap_discsMor x g h, Category.assoc]
      exact congrArg (O.discsMor x a b ≫ ·) ((D.pair.liftMap_toAlong D.mulMap g h).trans
        (congrArg (fun t => D.toMul a b ≫ lift t) (D.pair.map_value_eq D.mulMap g h)))
  rw [← Category.assoc, hp, Category.assoc, Category.assoc]
  exact congrArg (O.productMor x a b ≫ ·) (O.pair.liftMap_id_toAlong O.attach _)

/-- Associativity is natural in the two discs. -/
theorem assoc_natural_disc :
    ((O.act.obj b).map ((O.act.map g).app x) ≫ (O.act.map h).app _) ≫ (O.assoc x a' b').hom =
      (O.assoc x a b).hom ≫ (O.act.map ((D.mul.map g).app b ≫ (D.mul.obj a').map h)).app x :=
  (pathCompare_natural (n := O.firstMor x a b ≫ O.toAct _ b)
    (n' := O.productMor x a b ≫ O.toAct x _) (m := O.firstMor x a' b' ≫ O.toAct _ b')
    (m' := O.productMor x a' b' ≫ O.toAct x _) (O.discsMap x g h) O.assocPath O.assocPath
    (O.discsMap_firstMor x g h).symm (O.discsMap_productMor x g h).symm
    fun _ => (Category.id_comp _).symm).symm

end FactorizationHomology.Bridge.DiskFunctor.AttachSite

end
