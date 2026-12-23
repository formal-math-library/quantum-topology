/-
The braided isomorphism of the representations of the Drinfeld double with the centre of right
half-braidings, over restriction.
-/
import Canon.CategoryTheory.Monad.CentralHopfMonad
import Canon.Hopf.DrinfeldDoubleInclusion
import Canon.Lemmas.Hopf.DoubleCenter.RightCenter

/-!
# `D(H)`-mod as the centre of right half-braidings

The lift of restriction along `H → D(H)` to the centre of right half-braidings by
`γ_X (x ⊗ v) = ∑ eⁱ v ⊗ eᵢ x` is an isomorphism of categories and is braided with identity
coherence maps.

## Main results

* `Hopf.DrinfeldDouble.centreBraiding`: the right half-braidings, with
  `Hopf.DrinfeldDouble.centreBraiding_natural` and `Hopf.DrinfeldDouble.centreBraiding_apply`.
* `Hopf.DrinfeldDouble.exists_centreFunctor_inverse`: the lift is an isomorphism of categories.
* `Hopf.DrinfeldDouble.exists_centreFunctor_braided`: it is braided.
-/

universe u

open TensorProduct

namespace Hopf.DrinfeldDouble

open CategoryTheory MonoidalCategory MonoidalOpposite DoubleCenter

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

variable (k H) in
/-- Restriction of representations of the double to `H`, read in the monoidal opposite. -/
noncomputable abbrev restrictMop : FDRep k (DrinfeldDouble k H) ⥤ (FDRep k H)ᴹᵒᵖ :=
  FDRep.restrict (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H) ⋙ mopFunctor _

/-- The right half-braiding of a representation of the double on its restriction. -/
noncomputable def centreBraiding (V : FDRep k (DrinfeldDouble k H)) :
    HalfBraiding ((restrictMop k H).obj V) :=
  rightHalfBraiding V

/-- Restrictions of morphisms commute with the right half-braidings. -/
theorem centreBraiding_natural {V W : FDRep k (DrinfeldDouble k H)} (f : V ⟶ W)
    (Y : (FDRep k H)ᴹᵒᵖ) :
    (restrictMop k H).map f ▷ Y ≫ ((centreBraiding W).β Y).hom =
      ((centreBraiding V).β Y).hom ≫ Y ◁ (restrictMop k H).map f :=
  restrictMap_rightHalfBraiding f Y

/-- The right half-braiding is `x ⊗ v ↦ ∑ eⁱ v ⊗ eᵢ x`. -/
theorem centreBraiding_apply (n : ℕ) (b : Module.Basis (Fin n) k H)
    (V : FDRep k (DrinfeldDouble k H)) (X : (FDRep k H)ᴹᵒᵖ) (x : X.unmop.V) (v : V.V) :
    FDRep.underlyingMap ((centreBraiding V).β X).hom.unmop (x ⊗ₜ[k] v) =
      ∑ i, V.ρ (dualInclusion k H (b.coord i)) v ⊗ₜ[k] X.unmop.ρ (b i) x :=
  rightHalfBraiding_val b V X x v

variable (k H) in
/-- The lift of restriction to the centre of right half-braidings. -/
noncomputable abbrev centreFunctor :
    FDRep k (DrinfeldDouble k H) ⥤ (Center (FDRep k H)ᴹᵒᵖ)ᴹᵒᵖ :=
  MonoidalOpposite.liftToRightCenter (FDRep.restrict (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H))
    centreBraiding centreBraiding_natural

/-- The lift is an isomorphism of categories. -/
theorem exists_centreFunctor_inverse :
    ∃ G : (Center (FDRep k H)ᴹᵒᵖ)ᴹᵒᵖ ⥤ FDRep k (DrinfeldDouble k H),
      centreFunctor k H ⋙ G = 𝟭 _ ∧ G ⋙ centreFunctor k H = 𝟭 _ :=
  ⟨ofRightCenter k H, toRightCenter_ofRightCenter, ofRightCenter_toRightCenter⟩

/-- The unit coherence isomorphism of the lift, in the centre of the monoidal opposite. -/
noncomputable def centreεIso :
    𝟙_ (Center (FDRep k H)ᴹᵒᵖ) ≅
      ((centreFunctor k H).obj (𝟙_ (FDRep k (DrinfeldDouble k H)))).unmop :=
  let m : 𝟙_ (Center (FDRep k H)ᴹᵒᵖ) ⟶
      ((centreFunctor k H).obj (𝟙_ (FDRep k (DrinfeldDouble k H)))).unmop :=
    { f := (restrictUnitIso k H).hom.mop
      comm := fun Y => rightHalfBraiding_unit Y }
  haveI : IsIso m.f := (restrictUnitIso k H).mop.isIso_hom
  Center.isoMk m

/-- The tensor coherence isomorphisms of the lift, in the centre of the monoidal opposite. -/
noncomputable def centreμIso (U V : FDRep k (DrinfeldDouble k H)) :
    ((centreFunctor k H).obj V).unmop ⊗ ((centreFunctor k H).obj U).unmop ≅
      ((centreFunctor k H).obj (U ⊗ V)).unmop :=
  let m : ((centreFunctor k H).obj V).unmop ⊗ ((centreFunctor k H).obj U).unmop ⟶
      ((centreFunctor k H).obj (U ⊗ V)).unmop :=
    { f := (restrictTensorIso U V).hom.mop
      comm := fun Y => by
        change (restrictTensorIso U V).hom.mop ▷ Y ≫ ((rightHalfBraiding (U ⊗ V)).β Y).hom = _
        rw [rightHalfBraiding_tensorObj]
        rfl }
  haveI : IsIso m.f := (restrictTensorIso U V).mop.isIso_hom
  Center.isoMk m

omit [FiniteDimensional k H] in
/-- Two morphisms of the centre of right half-braidings with the same linear maps are equal. -/
theorem rightCenter_hom_ext {P Q : (Center (FDRep k H)ᴹᵒᵖ)ᴹᵒᵖ} {f g : P ⟶ Q}
    (h : f.unmop.f.unmop.1 = g.unmop.f.unmop.1) : f = g :=
  Quiver.Hom.unmop_inj (Center.ext _ _ (Quiver.Hom.unmop_inj (FDRep.hom_ext h)))

/-- The lift is braided, with identity coherence maps. -/
theorem exists_centreFunctor_braided :
    letI := fdRepBraidedCategory k H
    ∃ _ : (centreFunctor k H).Braided,
      FDRep.underlyingMap (Functor.LaxMonoidal.ε (centreFunctor k H)).unmop.f.unmop =
          LinearMap.id ∧
        ∀ U V, FDRep.underlyingMap (Functor.LaxMonoidal.μ (centreFunctor k H) U V).unmop.f.unmop =
          LinearMap.id := by
  let := fdRepBraidedCategory k H
  let core : (centreFunctor k H).CoreMonoidal :=
    { εIso := centreεIso.mop
      μIso := fun U V => (centreμIso U V).mop
      μIso_hom_natural_left := fun _ _ => rightCenter_hom_ext (TensorProduct.ext' fun _ _ => rfl)
      μIso_hom_natural_right := fun _ _ => rightCenter_hom_ext (TensorProduct.ext' fun _ _ => rfl)
      associativity := fun _ _ _ => rightCenter_hom_ext <| by
        simp only [unmop_comp, unmop_hom_associator, Center.comp_f, Center.associator_inv_f]
        exact TensorProduct.ext_threefold fun _ _ _ => rfl
      left_unitality := fun _ => rightCenter_hom_ext (TensorProduct.ext' fun _ _ => rfl)
      right_unitality := fun _ => rightCenter_hom_ext (TensorProduct.ext' fun _ _ => rfl) }
  exact ⟨{ toMonoidal := core.toMonoidal
           braided := fun U V => rightCenter_hom_ext <| TensorProduct.ext' fun u v =>
             congr($(braidMap_rMatrix U V) (u ⊗ₜ[k] v)) }, rfl, fun U V => rfl⟩

end Hopf.DrinfeldDouble
