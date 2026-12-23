import Canon.Lemmas.BraidedDualizability.Dense.Transformations
import Canon.Lemmas.TensorCat.Dual.BalancedGeneratorsExtension
import Canon.PrTensor.Bimodule

/-!
# Cocontinuous balanced functors from balancings on generators

Let `W` act cocontinuously on `M` from the right and on `N` from the left, and let
`U : X ⥤ W`, `V : Y ⥤ M`, `V' : Y' ⥤ N` be dense for cocontinuous functors, with `U` monoidal
and `V`, `V'` commuting with actions of `X` through `U`. A cocontinuous bilinear functor
`F : M × N → L`, whose values `F (V y, V' y')` on generators are identified with those of a
functor `Φ` with a balancing over `X`, is a `W`-balanced functor whose restriction to the
generators is `Φ`.

* `BraidedDualizability.TensDual.pentagonLeft_eq_pentagonRight`,
  `BraidedDualizability.TensDual.triangleLeft_eq`: the pentagon and the triangle of a balanced
  functor hold everywhere as soon as they hold at the generators.
* `BraidedDualizability.TensDual.exists_balancedFunctor_functor_eq`: the balanced functor,
  with underlying functor `F`.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability.TensDual

variable {k : Type u} [Field k]
  {X : Type (u + 1)} [Category.{u} X]
  {W : Type (u + 1)} [Category.{u} W] [MonoidalCategory W] [Preadditive W] [Linear k W]
  {Y : Type (u + 1)} [Category.{u} Y] {Y' : Type (u + 1)} [Category.{u} Y']
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalRightAction W M]
  {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N] [MonoidalLeftAction W N]
  {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L] [IsLocallyPresentable.{u} L]

section Generators

variable {U : X ⥤ W} {V : Y ⥤ M} {V' : Y' ⥤ N} {F : M ⥤ N ⥤ L}

/-- The two sides of the pentagon agree at all objects as soon as they agree at the objects
in the images of dense functors. -/
theorem pentagonLeft_eq_pentagonRight (b : PreBalancing W F)
    (hM : IsCocontinuousBilinear k (MonoidalRightAction.curriedAction W M))
    (hN : IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction W N))
    (hF : IsCocontinuousBilinear k F) (hU : IsCocontDense k U) (hV : IsCocontDense k V)
    (hV' : IsCocontDense k V')
    (h : ∀ (y : Y) (x x' : X) (y' : Y'),
      b.pentagonLeft (V.obj y) (U.obj x) (U.obj x') (V'.obj y') =
        b.pentagonRight (V.obj y) (U.obj x) (U.obj x') (V'.obj y'))
    (m : M) (w w' : W) (n : N) : b.pentagonLeft m w w' n = b.pentagonRight m w w' n := by
  let R := MonoidalRightAction.curriedAction W M
  let A := MonoidalLeftAction.curriedAction W N
  have h₁ : ∀ (m : M) (x x' : X) (y' : Y'),
      b.pentagonLeft m (U.obj x) (U.obj x') (V'.obj y') =
        b.pentagonRight m (U.obj x) (U.obj x') (V'.obj y') := by
    intro m x x' y'
    let S := R.obj (U.obj x) ⋙ R.obj (U.obj x') ⋙ F.flip.obj (V'.obj y')
    let T := F.flip.obj (U.obj x ⊙ₗ U.obj x' ⊙ₗ V'.obj y')
    let γ : S ⟶ T :=
      { app := fun m => b.pentagonLeft m (U.obj x) (U.obj x') (V'.obj y')
        naturality := fun _ _ φ => b.pentagonLeft_naturality₁ φ _ _ _ }
    let γ' : S ⟶ T :=
      { app := fun m => b.pentagonRight m (U.obj x) (U.obj x') (V'.obj y')
        naturality := fun _ _ φ => b.pentagonRight_naturality₁ φ _ _ _ }
    have e : γ = γ' :=
      hV.natTrans_ext ((hM.1 _).comp k ((hM.1 _).comp k (hF.2 _))) (hF.2 _) fun y => h y x x' y'
    exact congrArg (fun t => t.app m) e
  have h₂ : ∀ (m : M) (w : W) (x' : X) (y' : Y'),
      b.pentagonLeft m w (U.obj x') (V'.obj y') =
        b.pentagonRight m w (U.obj x') (V'.obj y') := by
    intro m w x' y'
    let S := R.flip.obj m ⋙ R.obj (U.obj x') ⋙ F.flip.obj (V'.obj y')
    let T := A.flip.obj (U.obj x' ⊙ₗ V'.obj y') ⋙ F.obj m
    let γ : S ⟶ T :=
      { app := fun w => b.pentagonLeft m w (U.obj x') (V'.obj y')
        naturality := fun _ _ ψ => b.pentagonLeft_naturality₂ m ψ _ _ }
    let γ' : S ⟶ T :=
      { app := fun w => b.pentagonRight m w (U.obj x') (V'.obj y')
        naturality := fun _ _ ψ => b.pentagonRight_naturality₂ m ψ _ _ }
    have e : γ = γ' :=
      hU.natTrans_ext ((hM.2 _).comp k ((hM.1 _).comp k (hF.2 _))) ((hN.2 _).comp k (hF.1 _))
        fun x => h₁ m x x' y'
    exact congrArg (fun t => t.app w) e
  have h₃ : ∀ (m : M) (w w' : W) (y' : Y'),
      b.pentagonLeft m w w' (V'.obj y') = b.pentagonRight m w w' (V'.obj y') := by
    intro m w w' y'
    let S := R.flip.obj (m ⊙ᵣ w) ⋙ F.flip.obj (V'.obj y')
    let T := A.flip.obj (V'.obj y') ⋙ A.obj w ⋙ F.obj m
    let γ : S ⟶ T :=
      { app := fun w' => b.pentagonLeft m w w' (V'.obj y')
        naturality := fun _ _ ψ => b.pentagonLeft_naturality₃ m w ψ _ }
    let γ' : S ⟶ T :=
      { app := fun w' => b.pentagonRight m w w' (V'.obj y')
        naturality := fun _ _ ψ => b.pentagonRight_naturality₃ m w ψ _ }
    have e : γ = γ' :=
      hU.natTrans_ext ((hM.2 _).comp k (hF.2 _)) ((hN.2 _).comp k ((hN.1 _).comp k (hF.1 _)))
        fun x' => h₂ m w x' y'
    exact congrArg (fun t => t.app w') e
  let S := F.obj ((m ⊙ᵣ w) ⊙ᵣ w')
  let T := A.obj w' ⋙ A.obj w ⋙ F.obj m
  let γ : S ⟶ T :=
    { app := fun n => b.pentagonLeft m w w' n
      naturality := fun _ _ g => b.pentagonLeft_naturality₄ m w w' g }
  let γ' : S ⟶ T :=
    { app := fun n => b.pentagonRight m w w' n
      naturality := fun _ _ g => b.pentagonRight_naturality₄ m w w' g }
  have e : γ = γ' :=
    hV'.natTrans_ext (hF.1 _) ((hN.1 _).comp k ((hN.1 _).comp k (hF.1 _))) fun y' => h₃ m w w' y'
  exact congrArg (fun t => t.app n) e

/-- The pentagon of a balanced functor holds at all objects as soon as it holds, in the form
`pentagonLeft = pentagonRight`, at the objects in the images of dense functors. -/
theorem pentagon_of_generators (b : PreBalancing W F)
    (hM : IsCocontinuousBilinear k (MonoidalRightAction.curriedAction W M))
    (hN : IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction W N))
    (hF : IsCocontinuousBilinear k F) (hU : IsCocontDense k U) (hV : IsCocontDense k V)
    (hV' : IsCocontDense k V')
    (h : ∀ (y : Y) (x x' : X) (y' : Y'),
      b.pentagonLeft (V.obj y) (U.obj x) (U.obj x') (V'.obj y') =
        b.pentagonRight (V.obj y) (U.obj x) (U.obj x') (V'.obj y'))
    (m : M) (w w' : W) (n : N) :
    (F.map (αᵣ m w w').hom).app n ≫ (b.iso (m ⊙ᵣ w) w' n).hom ≫ (b.iso m w (w' ⊙ₗ n)).hom =
      (b.iso m (w ⊗ w') n).hom ≫ (F.obj m).map (αₗ w w' n).hom := by
  have h1 := pentagonLeft_eq_pentagonRight b hM hN hF hU hV hV' h m w w' n
  unfold PreBalancing.pentagonLeft PreBalancing.pentagonRight at h1
  rw [h1, ← NatTrans.comp_app_assoc, ← F.map_comp, Iso.hom_inv_id, F.map_id]
  simp

/-- The triangle of a balanced functor holds at all objects as soon as it holds at the
objects in the images of dense functors. -/
theorem triangleLeft_eq (b : PreBalancing W F)
    (hM : IsCocontinuousBilinear k (MonoidalRightAction.curriedAction W M))
    (hF : IsCocontinuousBilinear k F) (hV : IsCocontDense k V) (hV' : IsCocontDense k V')
    (h : ∀ (y : Y) (y' : Y'), b.triangleLeft (V.obj y) (V'.obj y') =
      (F.map (ρᵣ (V.obj y)).hom).app (V'.obj y'))
    (m : M) (n : N) : b.triangleLeft m n = (F.map (ρᵣ m).hom).app n := by
  have h₁ : ∀ (m : M) (y' : Y'),
      b.triangleLeft m (V'.obj y') = (F.map (ρᵣ m).hom).app (V'.obj y') := by
    intro m y'
    let S := (MonoidalRightAction.curriedAction W M).obj (𝟙_ W) ⋙ F.flip.obj (V'.obj y')
    let T := F.flip.obj (V'.obj y')
    let γ : S ⟶ T :=
      { app := fun m => b.triangleLeft m (V'.obj y')
        naturality := fun _ _ φ => b.triangleLeft_naturality₁ φ _ }
    let γ' : S ⟶ T :=
      { app := fun m => (F.map (ρᵣ m).hom).app (V'.obj y')
        naturality := fun _ _ φ => by
          have e := congrArg (fun t => (F.map t).app (V'.obj y'))
            (MonoidalRightAction.actionUnitIso_hom_naturality (C := W) φ)
          simp only [Functor.map_comp, NatTrans.comp_app] at e
          exact e.symm }
    have e : γ = γ' := hV.natTrans_ext ((hM.1 _).comp k (hF.2 _)) (hF.2 _) fun y => h y y'
    exact congrArg (fun t => t.app m) e
  let γ : F.obj (m ⊙ᵣ 𝟙_ W) ⟶ F.obj m :=
    { app := fun n => b.triangleLeft m n
      naturality := fun _ _ g => b.triangleLeft_naturality₂ m g }
  have e : γ = F.map (ρᵣ m).hom := hV'.natTrans_ext (hF.1 _) (hF.1 _) fun y' => h₁ m y'
  exact congrArg (fun t => t.app n) e

end Generators

section Existence

variable [MonoidalCategory X] [MonoidalRightAction X Y] [MonoidalLeftAction X Y']
  {U : X ⥤ W} [U.Monoidal] {V : Y ⥤ M} {V' : Y' ⥤ N}

/-- A cocontinuous bilinear functor `F`, whose values `F (V y, V' y')` at generators are
identified, naturally in `y` and `y'`, with the values of a functor `Φ` with a balancing over
`X`, underlies a `W`-balanced functor whose restriction to the generators is isomorphic to
`Φ`. Here `U`, `V`, `V'` are dense, the actions of `W` are cocontinuous linear in each
variable and `V`, `V'` commute with the actions through `U`. -/
theorem exists_balancedFunctor_functor_eq
    (hM : IsCocontinuousBilinear k (MonoidalRightAction.curriedAction W M))
    (hN : IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction W N))
    (hU : IsCocontDense k U) (hV : IsCocontDense k V) (hV' : IsCocontDense k V')
    (r : RightLinearOver U V) (l : LeftLinearOver U V') (Φ : BalancedData X Y Y' L)
    (F : M ⥤ N ⥤ L) (hF : IsCocontinuousBilinear k F)
    (f : ∀ (y : Y) (y' : Y'), (F.obj (V.obj y)).obj (V'.obj y') ≅ (Φ.functor.obj y).obj y')
    (hf₁ : ∀ {y₁ y₂ : Y} (g : y₁ ⟶ y₂) (y' : Y'),
      (F.map (V.map g)).app (V'.obj y') ≫ (f y₂ y').hom =
        (f y₁ y').hom ≫ (Φ.functor.map g).app y')
    (hf₂ : ∀ (y : Y) {y₁' y₂' : Y'} (g : y₁' ⟶ y₂'),
      (F.obj (V.obj y)).map (V'.map g) ≫ (f y y₂').hom =
        (f y y₁').hom ≫ (Φ.functor.obj y).map g) :
    ∃ B : TensorCat.BalancedFunctor k W M N L,
      B.functor = F ∧ Nonempty ((B.restrictData r l).Iso Φ) := by
  obtain ⟨γ, hγ⟩ := hV.exists_natIso₃ hU hV'
    (F := bifunctorComp₁₂ (MonoidalRightAction.curriedAction W M).flip F)
    (G := bifunctorComp₂₃ F (MonoidalLeftAction.curriedAction W N))
    (isCocontinuousTrilinear_bifunctorComp₁₂ ⟨hM.2, hM.1⟩ hF)
    (isCocontinuousTrilinear_bifunctorComp₂₃ hF hN)
    (fun y x y' => Φ.generatorIso f r l y x y')
    (fun g x y' => Φ.generatorIso_naturality₁ f hf₁ r l g x y')
    (fun y _ _ g y' => Φ.generatorIso_naturality₂ f hf₁ hf₂ r l y g y')
    (fun y x _ _ h => Φ.generatorIso_naturality₃ f hf₂ r l y x h)
  let b : PreBalancing W F :=
    { iso := fun m w n => ((γ.app m).app w).app n
      naturality₁ := fun φ w n => congrArg (fun t => (t.app w).app n) (γ.hom.naturality φ)
      naturality₂ := fun m _ _ ψ n => congrArg (fun t => t.app n) ((γ.hom.app m).naturality ψ)
      naturality₃ := fun m w _ _ h => ((γ.hom.app m).app w).naturality h }
  have hb : ∀ (y : Y) (x : X) (y' : Y'),
      b.iso (V.obj y) (U.obj x) (V'.obj y') = Φ.generatorIso f r l y x y' :=
    fun y x y' => Iso.ext (hγ y x y')
  have hF' : IsRightExactBilinear k F :=
    ⟨fun m => IsCocontinuousLinear.isRightExactLinear k (hF.1 m),
      fun n => IsCocontinuousLinear.isRightExactLinear k (hF.2 n)⟩
  refine ⟨{ functor := F
            isRightExactBilinear := hF'
            balancing := b.iso
            balancing_naturality := fun φ ψ h => b.naturality φ ψ h
            pentagon := pentagon_of_generators b hM hN hF hU hV hV'
              (b.pentagonLeft_eq_pentagonRight_generators Φ f hf₁ hf₂ r l hb)
            triangle := triangleLeft_eq b hM hF hV hV'
              (b.triangleLeft_generators Φ f hf₁ hf₂ r l hb) }, rfl, ⟨?_⟩⟩
  refine { iso := f
           naturality_left := fun g y' => hf₁ g y'
           naturality_right := fun y _ _ g => hf₂ y g
           comm := fun y x y' => ?_ }
  rw [BalancedFunctor.restrictData_balancing_hom]
  change ((F.map (r.iso y x).hom).app (V'.obj y') ≫
    (b.iso (V.obj y) (U.obj x) (V'.obj y')).hom ≫
      (F.obj (V.obj y)).map (l.iso x y').inv) ≫ (f y (x ⊙ₗ y')).hom = _
  rw [hb, BalancedData.generatorIso_hom, BalancedData.transport_hom]
  simp only [Category.assoc]
  rw [← NatTrans.comp_app_assoc, ← F.map_comp, Iso.hom_inv_id, F.map_id, NatTrans.id_app,
    Category.id_comp, ← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
    Category.id_comp, Iso.inv_hom_id, Category.comp_id]
  rfl

end Existence

end BraidedDualizability.TensDual
