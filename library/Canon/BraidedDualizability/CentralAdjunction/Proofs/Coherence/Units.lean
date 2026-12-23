/-
The unit composites of central algebras, from restrictions of monoidal functors on pairs.
-/
import Canon.BraidedDualizability.Base.Proofs.HCompositeLaws
import Canon.BraidedDualizability.CentralAdjunction.Proofs.Coherence.UnitValues

/-!
# Unit composites from restrictions to the algebra

A composite of a regular algebra with an algebra `F`, a monoidal isomorphism of its restriction to
`F` with the identity, and the values of the central isomorphism through that restriction give a
unit composite.

* `BraidedDualizability.isLeftUnitComposite_of_restriction`,
  `BraidedDualizability.isRightUnitComposite_of_restriction`: the two unit relations.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace BraidedDualizability

open PrTensor

universe u v₁ v₂ u₁ u₂

section Restriction

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]
  [MonoidalCategory D]

/-- The tensor constraint of the inclusion of the first factor, as a morphism of pairs. -/
theorem μ_inclLeft (f f' : C) :
    μ (Canon.inclLeft C D) f f' = Prod.mkHom (𝟙 (f ⊗ f')) (λ_ (𝟙_ D)).hom :=
  Prod.ext (Functor.prod'_μ_fst _ _ _ _) (Functor.prod'_μ_snd _ _ _ _)

/-- The unit constraint of the inclusion of the second factor. -/
theorem ε_inclRight : ε (Canon.inclRight C D) = 𝟙 (𝟙_ (C × D)) :=
  Prod.ext (Functor.prod'_ε_fst _ _) (Functor.prod'_ε_snd _ _)

/-- The unit constraint of the inclusion of the first factor. -/
theorem ε_inclLeft : ε (Canon.inclLeft C D) = 𝟙 (𝟙_ (C × D)) :=
  Prod.ext (Functor.prod'_ε_fst _ _) (Functor.prod'_ε_snd _ _)

/-- A monoidal transformation out of the restriction of `P` to the second factor respects the
tensor constraints of `P`. -/
theorem restrictionRight_tensor {P : C × D ⥤ D} [P.Monoidal]
    (ι : Canon.inclRight C D ⋙ P ⟶ 𝟭 D) [NatTrans.IsMonoidal ι] (f f' : D) :
    μ P (𝟙_ C, f) (𝟙_ C, f') ≫ P.map (Prod.mkHom (λ_ (𝟙_ C)).hom (𝟙 (f ⊗ f'))) ≫
      ι.app (f ⊗ f') = ι.app f ⊗ₘ ι.app f' := by
  rw [← Componentwise.inclRight_μ]
  refine ((Category.assoc _ _ _).symm.trans (NatTrans.IsMonoidal.tensor (τ := ι) f f')).trans ?_
  exact Category.comp_id _

/-- A monoidal transformation out of the restriction of `P` to the first factor respects the
tensor constraints of `P`. -/
theorem restrictionLeft_tensor {P : D × C ⥤ D} [P.Monoidal]
    (ι : Canon.inclLeft D C ⋙ P ⟶ 𝟭 D) [NatTrans.IsMonoidal ι] (f f' : D) :
    μ P (f, 𝟙_ C) (f', 𝟙_ C) ≫ P.map (Prod.mkHom (𝟙 (f ⊗ f')) (λ_ (𝟙_ C)).hom) ≫
      ι.app (f ⊗ f') = ι.app f ⊗ₘ ι.app f' := by
  rw [← μ_inclLeft]
  refine ((Category.assoc _ _ _).symm.trans (NatTrans.IsMonoidal.tensor (τ := ι) f f')).trans ?_
  exact Category.comp_id _

/-- A monoidal transformation out of the restriction of `P` to the second factor respects the
unit constraints. -/
theorem restrictionRight_unit {P : C × D ⥤ D} [P.Monoidal]
    (ι : Canon.inclRight C D ⋙ P ⟶ 𝟭 D) [NatTrans.IsMonoidal ι] :
    ε P ≫ ι.app (𝟙_ D) = 𝟙 (𝟙_ D) := by
  refine Eq.trans (congrArg (· ≫ ι.app (𝟙_ D)) ?_) (NatTrans.IsMonoidal.unit (τ := ι))
  rw [Functor.LaxMonoidal.comp_ε, ε_inclRight]
  exact ((congrArg (ε P ≫ ·) (P.map_id _)).trans (Category.comp_id _)).symm

/-- A monoidal transformation out of the restriction of `P` to the first factor respects the
unit constraints. -/
theorem restrictionLeft_unit {P : D × C ⥤ D} [P.Monoidal]
    (ι : Canon.inclLeft D C ⋙ P ⟶ 𝟭 D) [NatTrans.IsMonoidal ι] :
    ε P ≫ ι.app (𝟙_ D) = 𝟙 (𝟙_ D) := by
  refine Eq.trans (congrArg (· ≫ ι.app (𝟙_ D)) ?_) (NatTrans.IsMonoidal.unit (τ := ι))
  rw [Functor.LaxMonoidal.comp_ε, ε_inclLeft]
  exact ((congrArg (ε P ≫ ·) (P.map_id _)).trans (Category.comp_id _)).symm

/-- An equation between morphisms out of an image, precomposed with a morphism that cancels the
one on the right. -/
theorem moved_unit {X : Type u₁} [Category.{v₁} X] {Y : Type u₂} [Category.{v₂} Y] (Q : X ⥤ Y)
    {x y z : X} {v : x ⟶ z} {p : y ⟶ z} {g : y ⟶ x} {f : x ⟶ y} {S : Y}
    {m : Q.obj z ⟶ S} {c : Q.obj x ⟶ S} (e : f ≫ g = 𝟙 x) (e' : f ≫ p = v)
    (hm : Q.map p ≫ m = Q.map g ≫ c) :
    c = Q.map v ≫ m := by
  rw [← e', Q.map_comp_assoc, hm, ← Q.map_comp_assoc, e, Q.map_id, Category.id_comp]

/-- A morphism out of an image that cancels an isomorphism `c` from the left, by an equation for
the morphism it is conjugate to. -/
theorem moved_unit' {X : Type u₁} [Category.{v₁} X] {Y : Type u₂} [Category.{v₂} Y] (Q : X ⥤ Y)
    {x₁ x₂ x₃ x₄ x₅ x₆ : X} {S : Y} {β : Q.obj x₂ ≅ Q.obj x₃} {l' : x₁ ⟶ x₂} {l : x₂ ⟶ x₁}
    {r : x₃ ⟶ x₄} {r' : x₄ ⟶ x₃} {u : x₅ ⟶ x₆} {h : x₆ ⟶ x₄} {v : x₅ ⟶ x₃}
    {c : Q.obj x₅ ≅ S} {j : Q.obj x₁ ≅ S} (hl : l' ≫ l = 𝟙 x₁) (hr : r ≫ r' = 𝟙 x₃)
    (hv : u ≫ h ≫ r' = v)
    (hm : Q.map l' ≫ β.hom ≫ Q.map r = j.hom ≫ c.inv ≫ Q.map u ≫ Q.map h) :
    c.hom = Q.map v ≫ β.inv ≫ Q.map l ≫ j.hom := by
  have key := congrArg (· ≫ Q.map r' ≫ β.inv ≫ Q.map l ≫ j.hom) hm
  simp only [Category.assoc, ← Q.map_comp_assoc] at key
  rw [hr, hv, Q.map_id, Category.id_comp, β.hom_inv_id_assoc, ← Q.map_comp_assoc, hl, Q.map_id,
    Category.id_comp] at key
  rw [← cancel_epi c.inv, ← cancel_epi j.hom, Iso.inv_hom_id, Category.comp_id]
  exact key

end Restriction

attribute [local instance] endofunctorMonoidalCategory PrTensor.sectLMonoidal
  PrTensor.sectRMonoidal

attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction
  CentralAlg.Composite.monoidal

open scoped MonoidalLeftAction MonoidalRightAction

variable {k : Type u} [Field k] {A B : BrTensCat k} {F : CentralAlg A B}

/-- A composite of the regular algebra and `F` is the left unit composite if a monoidal
isomorphism `ι` of its restriction to `F` with the identity carries the balancing at units to the
central isomorphism on the first category and is inverse to it on the second. -/
theorem isLeftUnitComposite_of_restriction (l : CentralAlg.Composite (CentralAlg.regular A) F F)
    (ι : Canon.inclRight (CentralAlg.regular A).carrier F.carrier ⋙
      Functor.uncurry.obj l.balanced.functor ≅
      𝟭 F.carrier) [NatTrans.IsMonoidal ι.hom]
    (hm : ∀ a : A.carrier,
      (Functor.uncurry.obj l.balanced.functor).map
          (Prod.mkHom (λ_ ((CentralAlg.regular A).right.obj a).1).inv (𝟙 (𝟙_ F.carrier))) ≫
        (l.balanced.balancing (𝟙_ A.carrier) a (𝟙_ F.carrier)).hom ≫
          (Functor.uncurry.obj l.balanced.functor).map
              (Prod.mkHom (𝟙 (𝟙_ A.carrier)) (ρ_ (F.left.obj a).1).hom) ≫
            ι.hom.app (F.left.obj a).1 =
      (Functor.uncurry.obj l.balanced.functor).map
          (Prod.mkHom ((λ_ a).hom ≫ (ρ_ a).inv) (ε F.functor).f) ≫
        l.centralIso.hom.app (a, 𝟙_ B.bop.carrier))
    (hr : ∀ b : B.carrier,
      l.centralIso.inv.app (𝟙_ A.carrier, b) ≫
        (Functor.uncurry.obj l.balanced.functor).map
            (Prod.mkHom (η (CentralAlg.regular A).functor).f (𝟙 (F.right.obj b).1)) ≫
          ι.hom.app (F.right.obj b).1 = 𝟙 _) :
    IsLeftUnitComposite l := by
  refine isLeftUnitComposite_of_values l (fun f => ι.app f) (fun {f f'} u => ?_)
    (fun f f' => restrictionRight_tensor ι.hom f f') (restrictionRight_unit ι.hom) (fun a => ?_)
    (fun b => ?_)
  · refine Eq.trans (congrArg (· ≫ _) ?_) (ι.hom.naturality u)
    refine (Category.id_comp _).symm.trans ?_
    exact congrArg (· ≫ _) (NatTrans.congr_app (l.balanced.functor.map_id _) _).symm
  · have e : Prod.mkHom ((ρ_ a).hom ≫ (λ_ a).inv) (η F.functor).f ≫
        Prod.mkHom ((λ_ a).hom ≫ (ρ_ a).inv) (ε F.functor).f = 𝟙 (a ⊗ 𝟙_ A.carrier, _) :=
      Prod.ext (by simp) (congrArg Center.Hom.f (Functor.Monoidal.η_ε F.functor))
    have e' : Prod.mkHom ((ρ_ a).hom ≫ (λ_ a).inv) (η F.functor).f ≫
        Prod.mkHom (λ_ (𝟙_ A.carrier ⊗ a)).inv (𝟙 (𝟙_ F.carrier)) =
        Prod.mkHom ((ρ_ a).hom ≫ (λ_ a).inv ≫ (𝟙_ A.carrier ◁ (λ_ a).inv))
          (η F.functor).f :=
      Prod.ext (show ((ρ_ a).hom ≫ (λ_ a).inv) ≫ (λ_ (𝟙_ A.carrier ⊗ a)).inv = _ by simp)
        (Category.comp_id _)
    exact moved_unit (Functor.uncurry.obj l.balanced.functor) e e' (hm a)
  · exact ((cancel_epi (l.centralIso.inv.app (𝟙_ A.carrier, b))).1
      ((l.centralIso.inv_hom_id_app _).trans (hr b).symm))

/-- A composite of `F` and the regular algebra is the right unit composite if a monoidal
isomorphism `ι` of its restriction to `F` with the identity is inverse to the central isomorphism
on the first category and carries it to the balancing at units on the second. -/
theorem isRightUnitComposite_of_restriction (r : CentralAlg.Composite F (CentralAlg.regular B) F)
    (ι : Canon.inclLeft F.carrier (CentralAlg.regular B).carrier ⋙
      Functor.uncurry.obj r.balanced.functor ≅ 𝟭 F.carrier) [NatTrans.IsMonoidal ι.hom]
    (hl : ∀ a : A.carrier,
      r.centralIso.inv.app (a, 𝟙_ B.bop.carrier) ≫
        (Functor.uncurry.obj r.balanced.functor).map
            (Prod.mkHom (𝟙 (F.left.obj a).1) (η (CentralAlg.regular B).functor).f) ≫
          ι.hom.app (F.left.obj a).1 = 𝟙 _)
    (hm : ∀ b : B.carrier,
      (Functor.uncurry.obj r.balanced.functor).map
          (Prod.mkHom (λ_ (F.right.obj b).1).inv (𝟙 (𝟙_ B.carrier))) ≫
        (r.balanced.balancing (𝟙_ F.carrier) b (𝟙_ B.carrier)).hom ≫
          (Functor.uncurry.obj r.balanced.functor).map
            (Prod.mkHom (𝟙 (𝟙_ F.carrier)) (ρ_ ((CentralAlg.regular B).left.obj b).1).hom) =
      ι.hom.app (F.right.obj b).1 ≫ r.centralIso.inv.app (𝟙_ A.carrier, b) ≫
        (Functor.uncurry.obj r.balanced.functor).map
            (Prod.mkHom (η F.functor).f (𝟙 ((CentralAlg.regular B).right.obj b).1)) ≫
          (Functor.uncurry.obj r.balanced.functor).map
            (Prod.mkHom (𝟙 (𝟙_ F.carrier)) ((λ_ b).hom ≫ (ρ_ b).inv))) :
    IsRightUnitComposite r := by
  refine isRightUnitComposite_of_values r (fun f => ι.app f) (fun {f f'} u => ?_)
    (fun f f' => restrictionLeft_tensor ι.hom f f') (restrictionLeft_unit ι.hom) (fun a => ?_)
    (fun b => ?_)
  · refine Eq.trans (congrArg (· ≫ _) ?_) (ι.hom.naturality u)
    refine (Category.comp_id _).symm.trans ?_
    exact congrArg (_ ≫ ·) ((r.balanced.functor.obj _).map_id _).symm
  · exact (cancel_epi (r.centralIso.inv.app (a, 𝟙_ B.bop.carrier))).1
      ((r.centralIso.inv_hom_id_app _).trans (hl a).symm)
  · exact moved_unit' (Functor.uncurry.obj r.balanced.functor)
      (c := r.centralIso.app (𝟙_ A.carrier, b)) (j := ι.app (F.right.obj b).1)
      (x₂ := (𝟙_ F.carrier ⊗ (F.right.obj b).1, 𝟙_ B.carrier))
      (x₃ := (𝟙_ F.carrier, ((CentralAlg.regular B).left.obj b).1 ⊗ 𝟙_ B.carrier))
      (β := r.balanced.balancing (𝟙_ F.carrier) b (𝟙_ B.carrier))
      (r' := Prod.mkHom (𝟙 (𝟙_ F.carrier)) (ρ_ (b ⊗ 𝟙_ B.carrier)).inv)
      (l := Prod.mkHom (λ_ (F.right.obj b).1).hom (𝟙 (𝟙_ B.carrier)))
      (Prod.ext (Iso.inv_hom_id _) (Category.id_comp _))
      (Prod.ext (Category.id_comp _) (Iso.hom_inv_id _))
      (Prod.ext ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (Category.comp_id _))
        (show 𝟙 _ ≫ ((λ_ b).hom ≫ (ρ_ b).inv) ≫ (ρ_ (b ⊗ 𝟙_ B.carrier)).inv =
          (λ_ b).hom ≫ (ρ_ b).inv ≫ (ρ_ b).inv ▷ 𝟙_ B.carrier by simp)) (hm b)

end BraidedDualizability
