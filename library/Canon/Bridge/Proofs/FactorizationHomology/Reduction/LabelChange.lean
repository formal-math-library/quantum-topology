/-
Products of labelled discs along an isomorphism of labels.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.AttachDiscNatural
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Changing labels

The loop of an attached disc and the exchange of two discs are natural in the discs.  So along an
isomorphism of labels a product of labelled discs becomes one for the new labels, with the same
exchange, and attaching twice, the unit and the loop are carried along.

* `AttachSite.loop_natural_disc`, `DiscOperations.braid_natural`: the naturality.
* `DiscOperations.relabelMul`, `relabelMul_braid`: the product for the new labels.
* `AttachSite.relabel_tensor`, `relabel_unit`, `relabel_loop`: equations carried along.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor

universe v u vC uC uA uE

open Elements

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{v, u} hC P} {D : F.DiscOperations}

/-- The exchange of two discs is natural in them. -/
theorem DiscOperations.braid_natural {a a' b b' : F.obj D.disc} (g : a ⟶ a') (h : b ⟶ b') :
    ((D.mul.map g).app b ≫ (D.mul.obj a').map h) ≫ (D.braid a' b').hom =
      (D.braid a b).hom ≫ (D.mul.map h).app a ≫ (D.mul.obj b').map g := by
  have e₁ : D.pair.liftMap g h ≫ D.toMul a' b' =
      D.toMul a b ≫ lift ((D.mul.map g).app b ≫ (D.mul.obj a').map h) :=
    (D.pair.liftMap_toAlong D.mulMap g h).trans
      (congrArg (fun t => D.toMul a b ≫ lift t) (D.pair.map_value_eq D.mulMap g h))
  have e₂ : D.pair.liftMap g h ≫ D.swapMor a' b' = D.swapMor a b ≫ D.pair.liftMap h g := by
    refine (D.pair.isPairing _ _).hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, Pairing.liftMap_proj₁,
        show D.swapMor a' b' ≫ D.pair.proj₁ b' a' = D.pair.proj₂ a' b' from
          D.pair.toPair_proj₁ _ _ _ _ _ _ _, Pairing.liftMap_proj₂, ← Category.assoc,
        show D.swapMor a b ≫ D.pair.proj₁ b a = D.pair.proj₂ a b from
          D.pair.toPair_proj₁ _ _ _ _ _ _ _]
    · rw [Category.assoc, Category.assoc, Pairing.liftMap_proj₂,
        show D.swapMor a' b' ≫ D.pair.proj₂ b' a' = D.pair.proj₁ a' b' from
          D.pair.toPair_proj₂ _ _ _ _ _ _ _, Pairing.liftMap_proj₁, ← Category.assoc,
        show D.swapMor a b ≫ D.pair.proj₂ b a = D.pair.proj₁ a b from
          D.pair.toPair_proj₂ _ _ _ _ _ _ _]
  have e₃ : D.pair.liftMap g h ≫ D.swapMor a' b' ≫ D.toMul b' a' =
      (D.swapMor a b ≫ D.toMul b a) ≫ lift ((D.mul.map h).app a ≫ (D.mul.obj b').map g) := by
    rw [← Category.assoc, e₂, Category.assoc, Category.assoc]
    exact congrArg (D.swapMor a b ≫ ·) ((D.pair.liftMap_toAlong D.mulMap h g).trans
      (congrArg (fun t => D.toMul b a ≫ lift t) (D.pair.map_value_eq D.mulMap h g)))
  exact (pathCompare_natural (n := D.toMul a b) (n' := D.swapMor a b ≫ D.toMul b a)
    (m := D.toMul a' b') (m' := D.swapMor a' b' ≫ D.toMul b' a') (D.pair.liftMap g h) D.braidPath
    D.braidPath e₁.symm e₃.symm fun _ => (Category.id_comp _).symm).symm

namespace AttachSite

variable (O : AttachSite D)

/-- The loop of an attached disc is natural in it. -/
theorem loop_natural_disc (x : F.obj O.base) {a a' : F.obj D.disc} (g : a ⟶ a') :
    (O.act.map g).app x ≫ (O.loop x a').hom = (O.loop x a).hom ≫ (O.act.map g).app x :=
  (pathCompare_natural (n := O.toAct x a) (n' := O.toAct x a) (m := O.toAct x a')
    (m' := O.toAct x a') (O.pair.liftMap (𝟙 x) g) O.loopPath O.loopPath
    (O.pair.liftMap_id_toAlong O.attach g).symm (O.pair.liftMap_id_toAlong O.attach g).symm
    fun _ => (Category.id_comp _).symm).symm

end AttachSite

variable {A : Type uA} [Category.{v} A] [MonoidalCategory A] {ℓ I : A ⥤ F.obj D.disc} (η : ℓ ≅ I)
  (m : ∀ a b : A, (D.mul.obj (ℓ.obj a)).obj (ℓ.obj b) ≅ ℓ.obj (a ⊗ b))

/-- A product of labelled discs, for isomorphic labels. -/
def DiscOperations.relabelMul (a b : A) : (D.mul.obj (I.obj a)).obj (I.obj b) ≅ I.obj (a ⊗ b) :=
  (D.mul.mapIso (η.app a).symm).app (I.obj b) ≪≫ (D.mul.obj (ℓ.obj a)).mapIso (η.app b).symm ≪≫
    m a b ≪≫ η.app (a ⊗ b)

/-- The new product undoes the change of labels. -/
theorem DiscOperations.map_relabelMul (a b : A) :
    ((D.mul.map (η.hom.app a)).app (ℓ.obj b) ≫ (D.mul.obj (I.obj a)).map (η.hom.app b)) ≫
        (D.relabelMul η m a b).hom = (m a b).hom ≫ η.hom.app (a ⊗ b) := by
  simp only [DiscOperations.relabelMul, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom,
    Iso.symm_hom, Category.assoc, NatTrans.naturality_assoc, ← Functor.map_comp_assoc]
  simp only [Iso.app_inv, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
    ← NatTrans.comp_app_assoc, ← Functor.map_comp, NatTrans.id_app]

/-- Exchanged products compare by the braiding for the new labels as well. -/
theorem DiscOperations.relabelMul_braid [BraidedCategory A]
    (hβ : ∀ a b : A, (D.braid (ℓ.obj a) (ℓ.obj b)).hom ≫ (m b a).hom =
      (m a b).hom ≫ ℓ.map (β_ a b).hom) (a b : A) :
    (D.braid (I.obj a) (I.obj b)).hom ≫ (D.relabelMul η m b a).hom =
      (D.relabelMul η m a b).hom ≫ I.map (β_ a b).hom := by
  rw [← cancel_epi ((D.mul.map (η.hom.app a)).app (ℓ.obj b) ≫
      (D.mul.obj (I.obj a)).map (η.hom.app b)),
    ← Category.assoc, D.braid_natural, Category.assoc, D.map_relabelMul η m b a,
    reassoc_of% (hβ a b), ← Category.assoc _ (D.relabelMul η m a b).hom, D.map_relabelMul η m a b,
    Category.assoc]
  exact congrArg ((m a b).hom ≫ ·) (η.hom.naturality _)

namespace AttachSite

variable (O : AttachSite D) {E : Type uE} [Category.{v} E] {Ψ : E ⥤ F.obj O.base}
  {act : A ⥤ E ⥤ E}

/-- Attaching twice and multiplying, with the labels changed. -/
theorem assoc_relabelMul (x : F.obj O.base) (a b : A) :
    ((O.act.obj (ℓ.obj b)).map ((O.act.map (η.hom.app a)).app x) ≫
          (O.act.map (η.hom.app b)).app _) ≫
        (O.assoc x (I.obj a) (I.obj b)).hom ≫ (O.act.map (D.relabelMul η m a b).hom).app x =
      (O.assoc x (ℓ.obj a) (ℓ.obj b)).hom ≫ (O.act.map (m a b).hom).app x ≫
        (O.act.map (η.hom.app (a ⊗ b))).app x := by
  rw [← Category.assoc, O.assoc_natural_disc x, Category.assoc]
  simp only [← NatTrans.comp_app, ← Functor.map_comp]
  rw [D.map_relabelMul η m a b]

variable {X : E} {a b : A}

/-- A product carried with the labels changed. -/
theorem relabel_tensor {p : (act.obj b).obj ((act.obj a).obj X) ⟶ (act.obj (a ⊗ b)).obj X}
    {χa : Ψ.obj ((act.obj a).obj X) ⟶ (O.act.obj (ℓ.obj a)).obj (Ψ.obj X)}
    {χb : Ψ.obj ((act.obj b).obj ((act.obj a).obj X)) ⟶
      (O.act.obj (ℓ.obj b)).obj (Ψ.obj ((act.obj a).obj X))}
    {χc : Ψ.obj ((act.obj (a ⊗ b)).obj X) ⟶ (O.act.obj (ℓ.obj (a ⊗ b))).obj (Ψ.obj X)}
    (h : Ψ.map p ≫ χc = χb ≫ (O.act.obj (ℓ.obj b)).map χa ≫
      (O.assoc (Ψ.obj X) (ℓ.obj a) (ℓ.obj b)).hom ≫
        (O.act.map (m a b).hom).app (Ψ.obj X)) :
    Ψ.map p ≫ χc ≫ (O.act.map (η.hom.app (a ⊗ b))).app (Ψ.obj X) =
      (χb ≫ (O.act.map (η.hom.app b)).app _) ≫
        (O.act.obj (I.obj b)).map (χa ≫ (O.act.map (η.hom.app a)).app (Ψ.obj X)) ≫
          (O.assoc (Ψ.obj X) (I.obj a) (I.obj b)).hom ≫
            (O.act.map (D.relabelMul η m a b).hom).app (Ψ.obj X) := by
  rw [← Category.assoc, h]
  simp only [Category.assoc]
  refine congrArg (χb ≫ ·) ?_
  rw [← O.assoc_relabelMul η m (Ψ.obj X) a b]
  simp only [Category.assoc, Functor.map_comp, ← NatTrans.naturality_assoc]

/-- A unit carried with the labels changed. -/
theorem relabel_unit {p : (act.obj (𝟙_ A)).obj X ⟶ X}
    {χ₁ : Ψ.obj ((act.obj (𝟙_ A)).obj X) ⟶ (O.act.obj (ℓ.obj (𝟙_ A))).obj (Ψ.obj X)}
    {u : D.one ≅ ℓ.obj (𝟙_ A)}
    (h : Ψ.map p = χ₁ ≫ (O.act.map u.inv).app (Ψ.obj X) ≫ (O.unit (Ψ.obj X)).hom) :
    Ψ.map p = (χ₁ ≫ (O.act.map (η.hom.app (𝟙_ A))).app (Ψ.obj X)) ≫
      (O.act.map (u ≪≫ η.app (𝟙_ A)).inv).app (Ψ.obj X) ≫ (O.unit (Ψ.obj X)).hom := by
  rw [h, Category.assoc, ← NatTrans.comp_app_assoc, ← Functor.map_comp]
  simp

omit [MonoidalCategory A] in
/-- A loop carried with the labels changed. -/
theorem relabel_loop {p : (act.obj a).obj X ⟶ (act.obj a).obj X}
    {χa : Ψ.obj ((act.obj a).obj X) ⟶ (O.act.obj (ℓ.obj a)).obj (Ψ.obj X)}
    (h : Ψ.map p ≫ χa = χa ≫ (O.loop (Ψ.obj X) (ℓ.obj a)).hom) :
    Ψ.map p ≫ χa ≫ (O.act.map (η.hom.app a)).app (Ψ.obj X) =
      (χa ≫ (O.act.map (η.hom.app a)).app (Ψ.obj X)) ≫ (O.loop (Ψ.obj X) (I.obj a)).hom := by
  rw [← Category.assoc, h, Category.assoc, Category.assoc, O.loop_natural_disc]

end AttachSite

end FactorizationHomology.Bridge.DiskFunctor

end
