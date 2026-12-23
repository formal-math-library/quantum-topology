/-
External products with the unit bimodule category.
-/
import Canon.Lemmas.FusionFieldTheory.Dualizable.FreeExternal
import Canon.Lemmas.TensorCat.Dual.BimoduleEquivalence
import Canon.Lemmas.TensorCat.Dual.ExternalProductLinear
import Canon.Lemmas.TensorCat.Dual.LinearOverComp
import Canon.Lemmas.TensorCat.Dual.UnitSectionMonoidal

/-!
# External products with the unit

Every presentation of vector spaces as their product with themselves is a unit presentation,
since a monoidal linear endofunctor of vector spaces is the identity. An external product of
the unit bimodule category and `M`, over unit presentations, is equivalent to `M`.

* `FieldTheoryResults.Spherical.isLeftUnit_vect`.
* `FieldTheoryResults.Spherical.nonempty_equivalence_of_externalProduct_unit`.
-/

namespace FieldTheoryResults.Spherical

open CategoryTheory MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w

variable {k : Type w} [Field k]

attribute [local instance] sectRUnitMonoidal

/-- Every product of vector spaces with themselves is a left unit presentation. -/
theorem isLeftUnit_vect (T : FinTensorCat.Product (FinTensorCat.vect k) (FinTensorCat.vect k)
    (FinTensorCat.vect k)) : T.IsLeftUnit := by
  let o : (FinTensorCat.vect k).carrier := 𝟙_ (FinTensorCat.vect k).carrier
  let F := Prod.sectR o (FinTensorCat.vect k).carrier ⋙ T.functor
  let _ : F.Monoidal :=
    inferInstanceAs (Prod.sectR (𝟙_ (FinTensorCat.vect k).carrier)
      (FinTensorCat.vect k).carrier ⋙ T.functor).Monoidal
  have hF : IsRightExactLinear k F := T.isDeligneTensorProduct.isRightExactBilinear.1 o
  have h1 : IsRightExactLinear k (𝟭 (FinTensorCat.vect k).carrier) := isRightExactLinear_id
  obtain ⟨θ, hθ⟩ : ∃ θ : F ⟶ 𝟭 (FinTensorCat.vect k).carrier, θ.app (𝟙_ _) = η F :=
    FiniteModules.exists_natTrans_app_unit hF h1 (η F)
  obtain ⟨θ', hθ'⟩ : ∃ θ : 𝟭 (FinTensorCat.vect k).carrier ⟶ F, θ.app (𝟙_ _) = ε F :=
    FiniteModules.exists_natTrans_app_unit h1 hF (ε F)
  let ψ : F ≅ 𝟭 (FinTensorCat.vect k).carrier :=
    { hom := θ
      inv := θ'
      hom_inv_id := by
        ext c : 2
        refine FiniteModules.eq_of_naturality_of_unit hF (fun g => (θ ≫ θ').naturality g)
          (fun g => (𝟙 F : F ⟶ F).naturality g) ?_ c
        exact ((congrArg₂ (fun f g => f ≫ g) hθ hθ').trans (Functor.Monoidal.η_ε F))
      inv_hom_id := by
        ext c : 2
        refine FiniteModules.eq_of_naturality_of_unit h1 (fun g => (θ' ≫ θ).naturality g)
          (fun g => (𝟙 (𝟭 (FinTensorCat.vect k).carrier) : _ ⟶ _).naturality g) ?_ c
        exact ((congrArg₂ (fun f g => f ≫ g) hθ' hθ).trans (Functor.Monoidal.ε_η F)) }
  have hμ : ∀ c c' : (FinTensorCat.vect k).carrier,
      μ F c c' ≫ ψ.hom.app (c ⊗ c') = ψ.hom.app c ⊗ₘ ψ.hom.app c' := by
    intro c c'
    have ha : ∀ {X X' : (FinTensorCat.vect k).carrier} (g : X ⟶ X'),
        F.map g ▷ F.obj c' ≫ μ F X' c' ≫ ψ.hom.app (X' ⊗ c') =
          (μ F X c' ≫ ψ.hom.app (X ⊗ c')) ≫ g ▷ c' := fun g => by
      rw [μ_natural_left_assoc, ψ.hom.naturality (g ▷ c'), Category.assoc, Functor.id_map]
    have hb : ∀ {X X' : (FinTensorCat.vect k).carrier} (g : X ⟶ X'),
        F.map g ▷ F.obj c' ≫ (ψ.hom.app X' ⊗ₘ ψ.hom.app c') =
          (ψ.hom.app X ⊗ₘ ψ.hom.app c') ≫ g ▷ c' := fun {X X'} g => by
      have h : F.map g ≫ ψ.hom.app X' = ψ.hom.app X ≫ g := ψ.hom.naturality g
      rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h,
        Category.id_comp]
      simp
    refine FiniteModules.eq_of_naturality_of_unit (G := F ⋙ tensorRight (F.obj c'))
      (G' := tensorRight c') (hF.comp ((FinTensorCat.vect k).tensor_bilinear.2 (F.obj c')))
      ha hb ?_ c
    change μ F (𝟙_ (FinTensorCat.vect k).carrier) c' ≫ ψ.hom.app (𝟙_ _ ⊗ c') =
      ψ.hom.app (𝟙_ _) ⊗ₘ ψ.hom.app c'
    have h₀ : ψ.hom.app (𝟙_ _) = η F := hθ
    have hn : F.map (λ_ c').hom ≫ ψ.hom.app c' = ψ.hom.app (𝟙_ _ ⊗ c') ≫ (λ_ c').hom :=
      ψ.hom.naturality (λ_ c').hom
    rw [h₀, ← cancel_mono (λ_ c').hom, Category.assoc, ← hn, MonoidalCategory.tensorHom_def, Category.assoc]
    erw [leftUnitor_naturality]
    rw [Functor.LaxMonoidal.left_unitality F c', Category.assoc, Category.assoc,
      ← comp_whiskerRight_assoc, Functor.Monoidal.η_ε, id_whiskerRight, Category.id_comp]
  refine ⟨fun c => ψ.app c, fun f => ψ.hom.naturality f,
    fun c c' => (Category.assoc _ _ _).symm.trans (hμ c c'), ?_⟩
  have h : ε T.functor ≫ ψ.hom.app (𝟙_ _) = ε F ≫ η F := by
    rw [show ψ.hom.app (𝟙_ _) = η F from hθ]
    exact congrArg (· ≫ η F) ((congrArg (ε T.functor ≫ ·) (T.functor.map_id _)).trans
      (Category.comp_id _)).symm
  exact h.trans (Functor.Monoidal.ε_η F)

variable {A B : FinTensorCat.{w, w, w + 1} k}

attribute [local instance] prodLeftAction prodRightAction prodBimoduleCategory

/-- The unit section, into the product with the unit bimodule category. -/
noncomputable def unitPair (M : FinBimodCat k A B) :
    M.carrier ⥤ (FinBimodCat.regular (FinTensorCat.vect k)).carrier × M.carrier :=
  Prod.sectR (𝟙_ (FinTensorCat.vect k).carrier) M.carrier

/-- The unit section commutes with the left actions. -/
noncomputable def unitPairLeftLinearOver (M : FinBimodCat k A B) :
    LeftLinearOver (Prod.sectR (𝟙_ (FinTensorCat.vect k).carrier) A.carrier) (unitPair M) where
  iso a m := (λ_ (𝟙_ (FinTensorCat.vect k).carrier)).symm.prod (Iso.refl (a ⊙ₗ m))
  naturality_left {a a'} f m := by
    refine Prod.ext ?_ ((Category.comp_id _).trans (Category.id_comp _).symm)
    change 𝟙 _ ≫ (λ_ (𝟙_ (FinTensorCat.vect k).carrier)).inv = (λ_ _).inv ≫ 𝟙 _ ▷ _
    simp
  naturality_right a {m m'} g := by
    refine Prod.ext ?_ ((Category.comp_id _).trans (Category.id_comp _).symm)
    change 𝟙 _ ≫ (λ_ (𝟙_ (FinTensorCat.vect k).carrier)).inv = (λ_ _).inv ≫ _ ◁ 𝟙 _
    simp
  associativity a a' m := by
    refine Prod.ext ?_ ?_
    · change (λ_ (𝟙_ (FinTensorCat.vect k).carrier)).inv ≫ (λ_ _).inv ▷ _ ≫ (α_ _ _ _).hom =
        𝟙 _ ≫ (λ_ _).inv ≫ _ ◁ (λ_ _).inv
      monoidal
    · change 𝟙 _ ≫ 𝟙 _ ⊵ₗ m ≫ (αₗ a a' m).hom = (αₗ a a' m).hom ≫ 𝟙 _ ≫ a ⊴ₗ 𝟙 _
      simp
  unitality m := by
    refine Prod.ext ?_ ?_
    · change (λ_ (𝟙_ (FinTensorCat.vect k).carrier)).inv ≫ 𝟙 _ ▷ _ ≫ (λ_ _).hom = 𝟙 _
      simp
    · change 𝟙 _ ≫ 𝟙 _ ⊵ₗ m ≫ (λₗ m).hom = (λₗ m).hom
      simp

/-- The unit section commutes with the right actions. -/
noncomputable def unitPairRightLinearOver (M : FinBimodCat k A B) :
    RightLinearOver (Prod.sectR (𝟙_ (FinTensorCat.vect k).carrier) B.carrier) (unitPair M) where
  iso m b := (λ_ (𝟙_ (FinTensorCat.vect k).carrier)).symm.prod (Iso.refl (m ⊙ᵣ b))
  naturality_left {m m'} g b := by
    refine Prod.ext ?_ ((Category.comp_id _).trans (Category.id_comp _).symm)
    change 𝟙 _ ≫ (λ_ (𝟙_ (FinTensorCat.vect k).carrier)).inv = (λ_ _).inv ≫ 𝟙 _ ▷ _
    simp
  naturality_right m {b b'} f := by
    refine Prod.ext ?_ ((Category.comp_id _).trans (Category.id_comp _).symm)
    change 𝟙 _ ≫ (λ_ (𝟙_ (FinTensorCat.vect k).carrier)).inv = (λ_ _).inv ≫ _ ◁ 𝟙 _
    simp
  associativity m b b' := by
    refine Prod.ext ?_ ?_
    · change (λ_ (𝟙_ (FinTensorCat.vect k).carrier)).inv ≫ _ ◁ (λ_ _).inv ≫ (α_ _ _ _).inv =
        𝟙 _ ≫ (λ_ _).inv ≫ (λ_ _).inv ▷ _
      monoidal
    · change 𝟙 _ ≫ m ⊴ᵣ 𝟙 _ ≫ (αᵣ m b b').hom = (αᵣ m b b').hom ≫ 𝟙 _ ≫ 𝟙 _ ⊵ᵣ b'
      simp
  unitality m := by
    refine Prod.ext ?_ ?_
    · change (λ_ (𝟙_ (FinTensorCat.vect k).carrier)).inv ≫ _ ◁ 𝟙 _ ≫ (ρ_ _).hom = 𝟙 _
      monoidal
    · change 𝟙 _ ≫ m ⊴ᵣ 𝟙 _ ≫ (ρᵣ m).hom = (ρᵣ m).hom
      simp

/-- The two structures of the unit section are compatible. -/
theorem isBilinearOver_unitPair (M : FinBimodCat k A B) :
    IsBilinearOver (unitPairLeftLinearOver M) (unitPairRightLinearOver M) := by
  intro a m b
  refine Prod.ext ?_ ?_
  · change 𝟙 _ ≫ (λ_ (𝟙_ (FinTensorCat.vect k).carrier)).inv ≫ _ ◁ (λ_ _).inv =
      (λ_ _).inv ≫ (λ_ _).inv ▷ _ ≫ (α_ _ _ _).hom
    monoidal
  · change (BimoduleCategory.middleAssocIso a m b).hom ≫ 𝟙 _ ≫ a ⊴ₗ 𝟙 _ =
      𝟙 _ ≫ 𝟙 _ ⊵ᵣ b ≫ (BimoduleCategory.middleAssocIso a m b).hom
    simp

/-- A left unit presentation as a monoidal isomorphism with the identity. -/
private theorem exists_unitIso {C : FinTensorCat.{w, w, w + 1} k}
    {U : FinTensorCat.Product (FinTensorCat.vect k) C C} (hU : U.IsLeftUnit) :
    ∃ e : Prod.sectR (𝟙_ (FinTensorCat.vect k).carrier) C.carrier ⋙ U.functor ≅ 𝟭 C.carrier,
      NatTrans.IsMonoidal e.hom := by
  obtain ⟨ψ, hψ₁, hψ₂, hψ₃⟩ := hU
  exact ⟨NatIso.ofComponents ψ (fun f => hψ₁ f),
    { unit := by
        have h : ε (Prod.sectR (𝟙_ (FinTensorCat.vect k).carrier) C.carrier ⋙ U.functor) =
            ε U.functor :=
          (congrArg (ε U.functor ≫ ·) (U.functor.map_id _)).trans (Category.comp_id _)
        exact (congrArg (· ≫ (ψ (𝟙_ C.carrier)).hom) h).trans hψ₃
      tensor := fun c c' =>
        ((Category.assoc _ _ _).trans (hψ₂ c c')).trans (Category.comp_id _).symm }⟩

/-- **The unit factor of an external product**: over unit presentations the product of the unit
bimodule category and `M` is `M`. -/
theorem nonempty_equivalence_of_externalProduct_unit
    {TA : FinTensorCat.Product (FinTensorCat.vect k) A A} (hA : TA.IsLeftUnit)
    {TB : FinTensorCat.Product (FinTensorCat.vect k) B B} (hB : TB.IsLeftUnit)
    {M Q : FinBimodCat k A B}
    (e : FinBimodCat.ExternalProduct (FinBimodCat.regular (FinTensorCat.vect k)) M TA TB Q) :
    Nonempty (Bicategory.Equivalence M Q) := by
  obtain ⟨φA, hφA⟩ := exists_unitIso hA
  obtain ⟨φB, hφB⟩ := exists_unitIso hB
  let V := unitPair M ⋙ Functor.uncurry.obj e.functor
  let l : LeftLinearOver (𝟭 A.carrier) V :=
    ((unitPairLeftLinearOver M).comp e.leftLinearOver).ofIso φA
  let r : RightLinearOver (𝟭 B.carrier) V :=
    ((unitPairRightLinearOver M).comp e.rightLinearOver).ofIso φB
  have hlr : IsBilinearOver l r := ((isBilinearOver_unitPair M).comp e.isBilinearOver).ofIso φA φB
  let i : e.functor.flip.flip.obj (𝟙_ (FGModuleCat.{w} k)) ≅ V :=
    NatIso.ofComponents (fun m => Iso.refl _) (fun {m m'} g => by
      change (e.functor.obj _).map g ≫ 𝟙 _ =
        𝟙 _ ≫ (e.functor.map (𝟙 _)).app m ≫ (e.functor.obj _).map g
      rw [Category.comp_id, Category.id_comp]
      erw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp])
  let _ : V.LeftLinear A.carrier := leftLinearOfLineator V (fun a m => l.iso a m)
    (fun f m => l.naturality_left f m) (fun a _ _ g => l.naturality_right a g)
    (fun a a' m => by simpa using l.associativity a a' m) (fun m => by simpa using l.unitality m)
  let _ : V.RightLinear B.carrier := rightLinearOfLineator V (fun m b => r.iso m b)
    (fun m _ _ f => r.naturality_right m f) (fun g b => r.naturality_left g b)
    (fun m b b' => by simpa using r.associativity m b b') (fun m => by simpa using r.unitality m)
  let f : M ⟶ Q :=
    { toFunctor := V
      isRightExactLinear := IsRightExactLinear.of_iso i
        (e.isDeligneTensorProduct.isRightExactBilinear.1 _)
      middle := fun a m b => hlr a m b }
  have : (e.functor.flip.flip.obj (𝟙_ (FGModuleCat.{w} k))).IsEquivalence :=
    FusionFieldTheory.Dualizable.isEquivalence_flip_obj_unit e.isDeligneTensorProduct.flip
  obtain ⟨f', ⟨η'⟩, ⟨ε'⟩⟩ := FinBimodCat.exists_inverse_of_isEquivalence f
    (Functor.isEquivalence_of_iso i : V.IsEquivalence)
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η'.symm ε'⟩

end FieldTheoryResults.Spherical
