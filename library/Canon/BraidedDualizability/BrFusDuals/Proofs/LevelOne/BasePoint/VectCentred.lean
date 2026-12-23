/-
Bimodule functors between centred bimodule categories over the vector spaces are centred.
-/
import Canon.Lemmas.BraidedDualizability.BilinearBalancing
import Canon.Lemmas.PrTensor.CenteredUnit
import Canon.PrTensor.Centered

/-!
# Centring over the vector spaces

The central functor of an algebra from the vector spaces to the vector spaces is determined by its
value at the units, where every bimodule functor commutes with the centred structures.

* `BraidedDualizability.LevelOne.centering_comm_of_vect`: a bimodule functor between centred
  bimodule categories over such algebras commutes with their centred structures.
-/

universe u

open CategoryTheory MonoidalCategory PrTensor

open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod

open Functor.LaxMonoidal Functor.OplaxMonoidal
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

namespace BraidedDualizability.LevelOne

section Unit

variable {C : Type*} [Category C] [MonoidalCategory C] {D : Type*} [Category D]
  [MonoidalCategory D] {M : Type*} [Category M] [MonoidalLeftAction C M]
  [MonoidalRightAction D M] {N : Type*} [Category N] [MonoidalLeftAction C N]
  [MonoidalRightAction D N] (Φ : M ⥤ N) [Φ.LeftLinear C] [Φ.RightLinear D]

/-- A functor linear on both sides commutes with the composites of the unit isomorphisms of the
two actions. -/
theorem map_unit_composite (m : M) {x : C} {y : D} (f : x ⟶ 𝟙_ C) (g : 𝟙_ D ⟶ y) :
    Φ.map (f ⊵ₗ m ≫ (λₗ m).hom ≫ (ρᵣ m).inv ≫ m ⊴ᵣ g) ≫ δᵣ Φ m y =
      δₗ Φ x m ≫ f ⊵ₗ Φ.obj m ≫ (λₗ (Φ.obj m)).hom ≫ (ρᵣ (Φ.obj m)).inv ≫ Φ.obj m ⊴ᵣ g := by
  simp only [Functor.map_comp, Category.assoc]
  rw [δᵣ_naturality_right, ← δᵣ_unitality_inv_assoc, ← δₗ_naturality_left_assoc,
    δₗ_unitality_hom_assoc]

end Unit

variable {k : Type u} [Field k]

section

variable {A B : BrTensCat k} {C D : CentralAlg A B} {M N : CenteredBimod C D}
  (F : M.toBimodCatB ⟶ N.toBimodCatB)

/-- The functor followed by its right lineator, after a centred structure of the source. -/
noncomputable def centringThenMap (p : A.carrier × B.bop.carrier) (m : M.carrier) :
    F.toBimoduleFunctor.toFunctor.obj ((C.functor.obj p).1 ⊙ₗ m) ⟶
      F.toBimoduleFunctor.toFunctor.obj m ⊙ᵣ (D.functor.obj p).1 :=
  F.toBimoduleFunctor.toFunctor.map (M.centering p m).hom ≫
    δᵣ F.toBimoduleFunctor.toFunctor m (D.functor.obj p).1

/-- The left lineator of the functor followed by a centred structure of the target. -/
noncomputable def mapThenCentring (p : A.carrier × B.bop.carrier) (m : M.carrier) :
    F.toBimoduleFunctor.toFunctor.obj ((C.functor.obj p).1 ⊙ₗ m) ⟶
      F.toBimoduleFunctor.toFunctor.obj m ⊙ᵣ (D.functor.obj p).1 :=
  δₗ F.toBimoduleFunctor.toFunctor (C.functor.obj p).1 m ≫
    (N.centering p (F.toBimoduleFunctor.toFunctor.obj m)).hom

/-- The first composite is natural in the acting pair. -/
theorem centringThenMap_naturality {p p' : A.carrier × B.bop.carrier} (f : p ⟶ p')
    (m : M.carrier) :
    F.toBimoduleFunctor.toFunctor.map ((C.functor.map f).f ⊵ₗ m) ≫ centringThenMap F p' m =
      centringThenMap F p m ≫
        F.toBimoduleFunctor.toFunctor.obj m ⊴ᵣ (D.functor.map f).f := by
  have h := M.centering_naturality f (𝟙 m)
  rw [MonoidalLeftAction.actionHom_id, MonoidalRightAction.id_actionHom] at h
  rw [centringThenMap, centringThenMap, ← Functor.map_comp_assoc, h, Functor.map_comp,
    Category.assoc, Category.assoc, δᵣ_naturality_right]

/-- The second composite is natural in the acting pair. -/
theorem mapThenCentring_naturality {p p' : A.carrier × B.bop.carrier} (f : p ⟶ p')
    (m : M.carrier) :
    F.toBimoduleFunctor.toFunctor.map ((C.functor.map f).f ⊵ₗ m) ≫ mapThenCentring F p' m =
      mapThenCentring F p m ≫
        F.toBimoduleFunctor.toFunctor.obj m ⊴ᵣ (D.functor.map f).f := by
  have h := N.centering_naturality f (𝟙 (F.toBimoduleFunctor.toFunctor.obj m))
  rw [MonoidalLeftAction.actionHom_id, MonoidalRightAction.id_actionHom] at h
  rw [mapThenCentring, mapThenCentring, δₗ_naturality_left_assoc, h, Category.assoc]

/-- The two composites agree at the units. -/
theorem centringThenMap_unit (m : M.carrier) :
    centringThenMap F (𝟙_ (A.carrier × B.bop.carrier)) m =
      mapThenCentring F (𝟙_ (A.carrier × B.bop.carrier)) m := by
  rw [centringThenMap, mapThenCentring, CenteredBimod.centering_unit,
    CenteredBimod.centering_unit]
  exact map_unit_composite F.toBimoduleFunctor.toFunctor m _ _

end

variable {C D : CentralAlg (BrTensCat.vect k) (BrTensCat.vect k)} {M N : CenteredBimod C D}

/-- Over the vector spaces a bimodule functor commutes with the centred structures. -/
theorem centering_comm_of_vect (F : M.toBimodCatB ⟶ N.toBimodCatB)
    (p : (BrTensCat.vect k).carrier × (BrTensCat.vect k).bop.carrier) (m : M.carrier) :
    F.toBimoduleFunctor.toFunctor.map (M.centering p m).hom ≫
        δᵣ F.toBimoduleFunctor.toFunctor m (D.functor.obj p).1 =
      δₗ F.toBimoduleFunctor.toFunctor (C.functor.obj p).1 m ≫
        (N.centering p (F.toBimoduleFunctor.toFunctor.obj m)).hom := by
  obtain ⟨a, b⟩ := p
  have hΦ : IsCocontinuousLinear k F.toBimoduleFunctor.toFunctor :=
    ⟨F.toBimoduleFunctor.isRightExactLinear.1, F.toBimoduleFunctor.isRightExactLinear.2.1,
      F.preservesColimits⟩
  let K : C.carrier ⥤ N.carrier :=
    (MonoidalLeftAction.curriedAction C.carrier M.carrier).flip.obj m ⋙
      F.toBimoduleFunctor.toFunctor
  let L : D.carrier ⥤ N.carrier :=
    (MonoidalRightAction.curriedAction D.carrier N.carrier).flip.obj
      (F.toBimoduleFunctor.toFunctor.obj m)
  let gC := Functor.curry.obj (C.functor ⋙ Center.forget C.carrier)
  let gD := Functor.curry.obj (D.functor ⋙ Center.forget D.carrier)
  have hK : IsCocontinuousLinear k K := (M.toBimodCatB.leftAction_bilinear.2 m).comp k hΦ
  let α₁ (b : (BrTensCat.vect k).bop.carrier) : gC.flip.obj b ⋙ K ⟶ gD.flip.obj b ⋙ L :=
    { app := fun a => centringThenMap F (a, b) m
      naturality := fun {a a'} f => centringThenMap_naturality F (f ×ₘ 𝟙 b) m }
  let β₁ (b : (BrTensCat.vect k).bop.carrier) : gC.flip.obj b ⋙ K ⟶ gD.flip.obj b ⋙ L :=
    { app := fun a => mapThenCentring F (a, b) m
      naturality := fun {a a'} f => mapThenCentring_naturality F (f ×ₘ 𝟙 b) m }
  let α₂ (a : (BrTensCat.vect k).carrier) : gC.obj a ⋙ K ⟶ gD.obj a ⋙ L :=
    { app := fun b => centringThenMap F (a, b) m
      naturality := fun {b b'} f => centringThenMap_naturality F (𝟙 a ×ₘ f) m }
  let β₂ (a : (BrTensCat.vect k).carrier) : gC.obj a ⋙ K ⟶ gD.obj a ⋙ L :=
    { app := fun b => mapThenCentring F (a, b) m
      naturality := fun {b b'} f => mapThenCentring_naturality F (𝟙 a ×ₘ f) m }
  have h₁ : α₁ (𝟙_ _) = β₁ (𝟙_ _) :=
    natTrans_ext_at_tensorUnit ((C.isCocontinuousBilinear.2 _).comp k hK)
      (centringThenMap_unit F m)
  have h₂ : α₂ a = β₂ a :=
    natTrans_ext_at_tensorUnit ((C.isCocontinuousBilinear.1 a).comp k hK)
      (congrArg (fun t => t.app a) h₁)
  exact congrArg (fun t => t.app b) h₂

end BraidedDualizability.LevelOne
