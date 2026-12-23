/-
Discs attached in turn and their product attached, after an identification of the discs.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.LabelChange

/-!
# Splittings through an identification of discs

A splitting of attached discs as a product, proved at a site, passes to the attachments read through
an identification of the category of discs.

* `DiskFunctor.DiscOperations.mulMap₂`: the product of two maps.
* `DiskFunctor.AttachSite.split_reindex`: the splitting read through the identification.
-/

open CategoryTheory

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor

universe vA uA v u vC uC

open Elements

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{v, u} hC P} {D : F.DiscOperations}

namespace DiscOperations

variable {a a' b b' : F.obj D.disc} (f : a ⟶ a') (g : b ⟶ b')

/-- The product of two maps. -/
abbrev mulMap₂ : (D.mul.obj a).obj b ⟶ (D.mul.obj a').obj b' :=
  (D.mul.map f).app b ≫ (D.mul.obj a').map g

end DiscOperations

variable {A : Type uA} [Category.{vA} A] {I : A ⥤ F.obj D.disc} {J : F.obj D.disc ⥤ A}

/-- **A splitting at a site, read through an identification of the discs.** -/
theorem AttachSite.split_reindex (O : AttachSite D) (e : J ⋙ I ≅ 𝟭 _) {P : F.obj O.base}
    {X Y Z : F.obj D.disc} {K T Q : F.obj O.base} {S : K ⟶ T} {cV : T ⟶ (O.act.obj Y).obj Q}
    {cU : Q ⟶ (O.act.obj X).obj P} {cf : K ⟶ (O.act.obj Z).obj P}
    (ζ : Z ⟶ (D.mul.obj X).obj Y)
    (core : S ≫ cV ≫ (O.act.obj Y).map cU =
      cf ≫ (O.act.map ζ).app P ≫ (O.assoc P X Y).inv) :
    S ≫ (cV ≫ (O.act.map (e.inv.app Y)).app Q) ≫
        (O.act.obj (I.obj (J.obj Y))).map (cU ≫ (O.act.map (e.inv.app X)).app P) =
      (cf ≫ (O.act.map (e.inv.app Z)).app P) ≫
        (O.act.map (I.map (J.map (ζ ≫ D.mulMap₂ (e.inv.app X) (e.inv.app Y))))).app P ≫
          (O.assoc P (I.obj (J.obj X)) (I.obj (J.obj Y)) ≪≫
            (O.act.mapIso (e.app ((D.mul.obj _).obj _)).symm).app P).inv := by
  let η := ζ ≫ D.mulMap₂ (e.inv.app X) (e.inv.app Y)
  let m := (D.mul.obj (I.obj (J.obj X))).obj (I.obj (J.obj Y))
  have hη : e.inv.app Z ≫ I.map (J.map η) ≫ e.hom.app m = η := by
    rw [show I.map (J.map η) ≫ e.hom.app m = e.hom.app Z ≫ η from e.hom.naturality η]
    exact Iso.inv_hom_id_app_assoc e Z η
  have hη' : (O.act.map (e.inv.app Z)).app P ≫ (O.act.map (I.map (J.map η))).app P ≫
      (O.act.map (e.hom.app m)).app P = (O.act.map ζ).app P ≫
        (O.act.map (D.mulMap₂ (e.inv.app X) (e.inv.app Y))).app P :=
    ((congrArg (_ ≫ ·) (comp' _ _)).trans (comp' _ _)).trans
      ((congrArg (fun t => (O.act.map t).app P) hη).trans (comp' _ _).symm)
  exact chain (Φ := O.act.obj Y) (Ψ := O.act.obj (I.obj (J.obj Y))) (τ := O.act.map (e.inv.app Y))
    (a := O.assoc P X Y) (a' := O.assoc P (I.obj (J.obj X)) (I.obj (J.obj Y)))
    (em := (O.act.mapIso (e.app m).symm).app P) core
    (O.assoc_natural_disc P (e.inv.app X) (e.inv.app Y)) hη'
where
  comp' {a b c : F.obj D.disc} (f : a ⟶ b) (g : b ⟶ c) :
      (O.act.map f).app P ≫ (O.act.map g).app P = (O.act.map (f ≫ g)).app P := by
    rw [Functor.map_comp, NatTrans.comp_app]
  chain {E : Type u} [Category.{v} E] {Φ Ψ : E ⥤ E} {τ : Φ ⟶ Ψ} {K T Q M M' cZ cm : E}
      {S : K ⟶ T} {cV : T ⟶ Φ.obj Q} {cU : Q ⟶ M} {aX : M ⟶ M'} {cf : K ⟶ cZ} {cζ : E}
      {zeta : cZ ⟶ cζ} {a : Φ.obj M ≅ cζ} {a' : Ψ.obj M' ≅ cm} {mu : cζ ⟶ cm} {cI cJ : E}
      {dz : cZ ⟶ cI} {ij : cI ⟶ cJ} {em : cm ≅ cJ}
      (core : S ≫ cV ≫ Φ.map cU = cf ≫ zeta ≫ a.inv)
      (hassoc : (Φ.map aX ≫ τ.app M') ≫ a'.hom = a.hom ≫ mu)
      (hη : dz ≫ ij ≫ em.inv = zeta ≫ mu) :
      S ≫ (cV ≫ τ.app Q) ≫ Ψ.map (cU ≫ aX) = (cf ≫ dz) ≫ ij ≫ (a' ≪≫ em).inv := by
    simp only [Iso.trans_inv, Category.assoc]
    rw [reassoc_of% hη, ← Iso.inv_hom_id_assoc a (mu ≫ a'.inv), ← reassoc_of% hassoc,
      Iso.hom_inv_id, Category.comp_id, ← reassoc_of% core, ← NatTrans.naturality,
      Functor.map_comp, Category.assoc]

end FactorizationHomology.Bridge.DiskFunctor

end
