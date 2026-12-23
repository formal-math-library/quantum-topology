/-
Actions on a unit of a multiplication commute.
-/
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EndUnit.Braiding
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.TensorFunctor

/-!
# Actions on a unit of a multiplication commute

Let `u : 1 ⟶ x` be a two-sided unit, up to invertible 2-cells, of a multiplication on `x` in a
symmetric monoidal bicategory.  Every action of an endomorphism of the unit object on `u` is then
seen on either factor of `x ⊗ x`, so two actions commute up to the braiding.  For an adjunction
`u ⊣ e` the multiplication of `u ≫ e` is therefore commutative.

## Main results

* `BordismPresentation.UnitCommutative.exists_lift`: actions on `u ⊗ 1` lift along it.
* `BordismPresentation.UnitCommutative.braiding_comp_eq`: two actions commute.
* `BordismPresentation.UnitCommutative.braiding_comp_mul`: the multiplication of `u ≫ e`.
-/

open CategoryTheory Bicategory CategoryTheory.Prod Canon Canon.BicatSquare
  Canon.SymmetricMonoidalBicategoryData Canon.SymmetricMonoidalBicategory

universe w v u

noncomputable section

namespace BordismPresentation.UnitCommutative

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {x : B}
  {u : (unit : B) ⟶ x} (m : tensorObj x x ⟶ x)

/-- **Actions on `u ⊗ 1` lift along it**, for a unit `u` of a multiplication. -/
theorem exists_lift (s : tensorHom (𝟙 x) u ≫ m ≅ (rightUnitor x).inv)
    (s' : tensorHom u (𝟙 x) ≫ m ≅ (leftUnitor x).hom) (v : (unit : B) ⟶ unit)
    (h : tensorHom u (𝟙 (unit : B)) ≫ tensorHom (𝟙 x) v ⟶ tensorHom u (𝟙 (unit : B))) :
    ∃ b : tensorHom (𝟙 x) v ⟶ 𝟙 _,
      tensorHom u (𝟙 (unit : B)) ◁ b ≫ (ρ_ (tensorHom u (𝟙 (unit : B)))).hom = h := by
  let T := tensorHom u (𝟙 (unit : B))
  let R := (rightUnitor x).inv
  -- the functor `a ↦ (u ⊗ a) ≫ m` is composition with a unitor
  let G := (HomFunctor.tensorLeft x (unit : B) x ⋙ precomp (tensorObj x x) T) ⋙
    postcomp (tensorObj (unit : B) unit) m
  let ι : G ≅ precomp x (leftUnitor (unit : B)).hom :=
    Functor.isoWhiskerRight (HomFunctor.tensorLeftInterchange u (unit : B) x) _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (HomFunctor.postcompComp _ _ _ ≪≫
        HomFunctor.postcompCongr _ s') ≪≫
      HomFunctor.tensorLeftUnit' (unit : B) x
  have := HomFunctor.isEquivalence_precomp (WeakInverse.ofEquivalence (leftUnitor (unit : B))) x
  have hG : G.Full := Functor.Full.of_iso ι.symm
  let k : tensorHom (𝟙 x) v ≫ R ≅ tensorHom (𝟙 x) (v ≫ u) ≫ m :=
    whiskerLeftIso _ s.symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (compTensorLeft x v u) m
  let E₁ : (T ≫ tensorHom (𝟙 x) v) ≫ R ≅ (T ≫ tensorHom (𝟙 x) (v ≫ u)) ≫ m :=
    α_ _ _ _ ≪≫ whiskerLeftIso T k ≪≫ (α_ _ _ _).symm
  let E₀ : T ≫ R ≅ (T ≫ tensorHom (𝟙 x) u) ≫ m := whiskerLeftIso T s.symm ≪≫ (α_ _ _ _).symm
  obtain ⟨a, ha⟩ := G.map_surjective (E₁.inv ≫ h ▷ R ≫ E₀.hom)
  have := HomFunctor.isEquivalence_postcomp (tensorObj x (unit : B))
    (WeakInverse.ofEquivalence (rightUnitor x)).symm
  obtain ⟨b, hb⟩ := (postcomp (tensorObj x (unit : B)) R).map_surjective
    (X := tensorHom (𝟙 x) v) (Y := 𝟙 _)
    (k.hom ≫ tensorHom₂ (𝟙 (𝟙 x)) a ▷ m ≫ s.hom ≫ (λ_ R).inv)
  replace hb : b ▷ R = k.hom ≫ tensorHom₂ (𝟙 (𝟙 x)) a ▷ m ≫ s.hom ≫ (λ_ R).inv := hb
  replace ha : (T ◁ tensorHom₂ (𝟙 (𝟙 x)) a) ▷ m = E₁.inv ≫ h ▷ R ≫ E₀.hom := ha
  refine ⟨b, whiskerRight_injective_of_iso (g := (rightUnitor x).hom)
    (WeakInverse.ofEquivalence (rightUnitor x)).counit ?_⟩
  show (T ◁ b ≫ (ρ_ T).hom) ▷ R = h ▷ R
  calc _ = (α_ _ _ _).hom ≫ T ◁ (b ▷ R ≫ (λ_ R).hom) := by bicategory
    _ = E₁.hom ≫ (T ◁ tensorHom₂ (𝟙 (𝟙 x)) a) ▷ m ≫ E₀.inv := by
        rw [hb]; simp [E₁, E₀]
    _ = _ := by rw [ha]; simp

/-- **Two actions on a unit of a multiplication commute** up to the braiding. -/
theorem braiding_comp_eq (s : tensorHom (𝟙 x) u ≫ m ≅ (rightUnitor x).inv)
    (s' : tensorHom u (𝟙 x) ≫ m ≅ (leftUnitor x).hom) {X Y : (unit : B) ⟶ unit}
    (f : X ≫ u ⟶ u) (g : Y ≫ u ⟶ u) :
    (α_ X Y u).hom ≫ X ◁ g ≫ f =
      (endUnitBraiding X Y).hom ▷ u ≫ (α_ Y X u).hom ≫ Y ◁ f ≫ g := by
  let T := tensorHom u (𝟙 (unit : B))
  let f' := (compTensorRight X u (unit : B)).hom ≫ tensorHom₂ f (𝟙 (𝟙 unit))
  have hf : IsNatural (BicatSquare.comp (rightUnitorNat X) (rightUnitorNat u)) (rightUnitorNat u)
      f f' := by
    have h := (isNatural_rightUnitorNat_comp X u).trans (isNatural_rightUnitorNat f)
    simpa only [Category.id_comp] using h
  obtain ⟨g', hg'⟩ := WeakInverse.exists_whiskerLeft_eq
    (WeakInverse.ofEquivalence (rightUnitor (unit : B)))
    ((BicatSquare.comp (unitSquareSnd Y) (rightUnitorNat u)).inv ≫
      g ▷ (rightUnitor x).hom ≫ (rightUnitorNat u).hom)
  have hg : IsNatural (BicatSquare.comp (unitSquareSnd Y) (rightUnitorNat u)) (rightUnitorNat u)
      g g' := by
    rw [IsNatural, hg', Iso.hom_inv_id_assoc]
  obtain ⟨b, hb⟩ := exists_lift m s s' Y ((interchange u Y).hom ≫ g')
  have hg₂ : g' = (interchange u Y).inv ≫ T ◁ b ≫ (ρ_ T).hom := by
    rw [hb, Iso.inv_hom_id_assoc]
  have hf₂ : f' ▷ tensorHom (𝟙 x) Y ≫ (interchange u Y).hom =
      (BicatSquare.comp (u := tensorHom (𝟙 unit) Y) (v := tensorHom (𝟙 unit) Y)
        (w := tensorHom (𝟙 x) Y) (interchange X Y) (interchange u Y)).hom ≫
        tensorHom (𝟙 unit) Y ◁ f' :=
    (isNatural_interchange_comp X u Y).trans (isNatural_interchange f Y)
  have hf₃ : tensorHom (𝟙 unit) Y ◁ f' ≫ (interchange u Y).inv =
      (BicatSquare.comp (u := tensorHom (𝟙 unit) Y) (v := tensorHom (𝟙 unit) Y)
        (w := tensorHom (𝟙 x) Y) (interchange X Y) (interchange u Y)).inv ≫
        f' ▷ tensorHom (𝟙 x) Y := by
    rw [Iso.comp_inv_eq, Category.assoc, hf₂, Iso.inv_hom_id_assoc]
  have key : (α_ (tensorHom X (𝟙 unit)) (tensorHom (𝟙 unit) Y) T).hom ≫
      tensorHom X (𝟙 unit) ◁ g' ≫ f' =
      (interchange X Y).hom ▷ T ≫ (α_ _ _ _).hom ≫ tensorHom (𝟙 unit) Y ◁ f' ≫ g' := by
    rw [hg₂, reassoc_of% hf₃, ← Category.assoc (f' ▷ _), ← whisker_exchange]
    generalize interchange X Y = i
    generalize interchange u Y = j
    dsimp only [BicatSquare.comp, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
      whiskerRightIso_inv]
    simp [T]
  have r₀ := isNatural_refl (rightUnitorNat X)
  have r₁ := isNatural_refl (rightUnitorNat u)
  have r₂ := isNatural_refl (unitSquareSnd Y)
  have h₁ := (isNatural_comp_assoc (rightUnitorNat X) (unitSquareSnd Y) (rightUnitorNat u)).trans
    ((r₀.comp hg).trans hf)
  have h₂ := ((isNatural_endUnitBraiding X Y).comp r₁).trans
    ((isNatural_comp_assoc (unitSquareSnd Y) (rightUnitorNat X) (rightUnitorNat u)).trans
      ((r₂.comp hf).trans hg))
  simp only [Bicategory.whiskerLeft_id, id_whiskerRight, Category.comp_id, Category.id_comp]
    at h₁ h₂
  rw [key] at h₁
  exact h₁.unique (WeakInverse.ofEquivalence (rightUnitor x)) h₂

/-- **The multiplication of `u ≫ e` is commutative**, for an adjunction `u ⊣ e` whose left adjoint
is a unit of a multiplication. -/
theorem braiding_comp_mul (s : tensorHom (𝟙 x) u ≫ m ≅ (rightUnitor x).inv)
    (s' : tensorHom u (𝟙 x) ≫ m ≅ (leftUnitor x).hom) {e : x ⟶ unit}
    (ν : 𝟙 (unit : B) ⟶ u ≫ e) (μ : e ≫ u ⟶ 𝟙 x)
    (hν : rightZigzag ν μ = (ρ_ e).hom ≫ (λ_ e).inv) :
    (endUnitBraiding (u ≫ e) (u ≫ e)).hom ≫ (α_ u e (u ≫ e)).hom ≫
        u ◁ ((α_ e u e).inv ≫ μ ▷ e ≫ (λ_ e).hom) =
      (α_ u e (u ≫ e)).hom ≫ u ◁ ((α_ e u e).inv ≫ μ ▷ e ≫ (λ_ e).hom) := by
  let S := u ≫ e
  let a : S ≫ u ⟶ u := (α_ u e u).hom ≫ u ◁ μ ≫ (ρ_ u).hom
  let M : S ≫ S ⟶ S := (α_ u e (u ≫ e)).hom ≫ u ◁ ((α_ e u e).inv ≫ μ ▷ e ≫ (λ_ e).hom)
  have retr : ∀ k : S ≫ S ⟶ S, k = (ρ_ (S ≫ S)).inv ≫ (S ≫ S) ◁ ν ≫
      (α_ (S ≫ S) u e).inv ≫ (k ▷ u ≫ a) ▷ e := fun k => by
    symm
    calc _ = 𝟙 _ ⊗≫ ((S ≫ S) ◁ ν ≫ k ▷ (u ≫ e)) ⊗≫ u ◁ μ ▷ e ⊗≫ 𝟙 _ := by
          dsimp [a, S]; bicategory
      _ = k ⊗≫ u ◁ rightZigzag ν μ ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; dsimp [S, rightZigzag]; bicategory
      _ = k := by rw [hν]; dsimp [S]; bicategory
  have hM : M ▷ u ≫ a = (α_ S S u).hom ≫ S ◁ a ≫ a := by
    calc _ = 𝟙 _ ⊗≫ u ◁ (μ ▷ (e ≫ u) ≫ 𝟙 x ◁ μ) ⊗≫ 𝟙 _ := by
          dsimp [a, M, S]; bicategory
      _ = _ := by rw [← whisker_exchange]; dsimp [a, M, S]; bicategory
  have e' : ((endUnitBraiding S S).hom ≫ M) ▷ u ≫ a = M ▷ u ≫ a := by
    rw [comp_whiskerRight, Category.assoc, hM, ← braiding_comp_eq m s s' a a]
  show (endUnitBraiding S S).hom ≫ M = M
  rw [retr ((endUnitBraiding S S).hom ≫ M), e', ← retr M]

end BordismPresentation.UnitCommutative
