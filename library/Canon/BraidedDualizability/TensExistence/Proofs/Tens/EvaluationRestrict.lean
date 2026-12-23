/-
The coevaluation bimodule category restricted along the two unit sections.
-/
import Canon.BraidedDualizability.Base.Proofs.Bimodule
import Canon.BraidedDualizability.TensDuality.Proofs.Evaluation
import Canon.BraidedDualizability.TensDuality.Proofs.MopProduct
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.InductionVect
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.Restrict
import Canon.Lemmas.TensorCat.Dual.LinearOverComp
import Canon.PrTensor.Central

/-!
# The coevaluation restricted along the unit sections

Over a product `E` of `Cᴹᵒᵖ` and `C`, the coevaluation of the duality restricted along
`c ↦ 𝟙 ⊠ c`, or along `d ↦ d ⊠ 𝟙`, is the point of `C`, or of its multiplication opposite:
the category itself with vector spaces acting through the unit functor.

* `BraidedDualizability.TensBridge.nonempty_equivalence_restrictRight_of_linearOver`: a
  functor linear over `J` identifies a bimodule category with a restriction along `J`.
* `BraidedDualizability.TensBridge.nonempty_equivalence_coevaluation_restrictRight_second`,
  `nonempty_equivalence_coevaluation_restrictRight_first`: the two unit sections.
-/

universe u

open CategoryTheory MonoidalCategory MonoidalOpposite PrTensor
open scoped MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability.TensBridge

variable {k : Type u} [Field k] {C D E : TensCat k}

/-- A bimodule category from vector spaces is the restriction of another along `J` when an
equivalence of the categories commutes with the right actions through `J`. -/
theorem nonempty_equivalence_restrictRight_of_linearOver {J : D.carrier ⥤ E.carrier} [J.Monoidal]
    (hJ : IsCocontinuousLinear k J) {K : BimodCatB (BrTensCat.vect k).toTensCat E}
        {N : BimodCatB (BrTensCat.vect k).toTensCat D}
    (Φ : N.carrier ⥤ K.carrier) [Φ.IsEquivalence] (hΦ : IsCocontinuousLinear k Φ)
    (r : TensorCat.RightLinearOver J Φ) :
    Nonempty (Bicategory.Equivalence N (restrictRight J hJ K)) := by
  let M := restrictRight J hJ K
  let Ψ : N.carrier ⥤ M.carrier := Φ
  obtain ⟨l⟩ := exists_leftLinearOver_vect (M := N) (Q := K) (F := Φ) hΦ
  have hlr := isBilinearOver_vect (M := N) (Q := K) (F := Φ) hΦ l r
  let F : N ⟶ M :=
    { toBimoduleFunctor :=
        { toFunctor := Ψ
          leftLinear := TensorCat.leftLinearOfLineator Ψ (fun c n => l.iso c n)
            l.naturality_left l.naturality_right
            (fun c c' n => by simpa using l.associativity c c' n)
            (fun n => by simpa using l.unitality n)
          rightLinear := TensorCat.rightLinearOfLineator Ψ (fun n d => r.iso n d)
            (fun n {d d'} f => r.naturality_right n f) (fun g d => r.naturality_left g d)
            (fun n d d' => r.associativity n d d') (fun n => r.unitality n)
          isRightExactLinear := hΦ.isRightExactLinear k
          middle := hlr }
      preservesColimits := hΦ.2.2 }
  have : F.toBimoduleFunctor.toFunctor.IsEquivalence := inferInstanceAs Φ.IsEquivalence
  exact nonempty_equivalence_of_isEquivalence F

/-- The identity of the monoidal opposite as a monoidal functor from the multiplication
opposite. -/
instance toMopMonoidal (C : TensCat k) : (TensDual.toMop C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      μIso_hom_natural_right := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      associativity := fun (x y z : C.carrier) => by
        apply (unmopEquiv C.carrier).fullyFaithfulFunctor.map_injective
        change z ◁ 𝟙 (y ⊗ x) ≫ 𝟙 _ ≫ (α_ z y x).inv =
          (α_ z y x).inv ≫ 𝟙 (z ⊗ y) ▷ x ≫ 𝟙 _
        simp
      left_unitality := fun (x : C.carrier) => by
        apply (unmopEquiv C.carrier).fullyFaithfulFunctor.map_injective
        change (ρ_ x).hom = x ◁ 𝟙 (𝟙_ C.carrier) ≫ 𝟙 _ ≫ (ρ_ x).hom
        simp
      right_unitality := fun (x : C.carrier) => by
        apply (unmopEquiv C.carrier).fullyFaithfulFunctor.map_injective
        change (λ_ x).hom = 𝟙 (𝟙_ C.carrier) ▷ x ≫ 𝟙 _ ≫ (λ_ x).hom
        simp }

attribute [local instance] sectLMonoidal sectRMonoidal TensDual.envelopingRightAction

/-- The coevaluation restricted along `c ↦ 𝟙 ⊠ c` is the point of `C`. -/
theorem nonempty_equivalence_coevaluation_restrictRight_second
    (P : TensCat.Product (TensDual.mop C) C E) {J : C.carrier ⥤ E.carrier} [J.Monoidal]
    (hJ : IsCocontinuousLinear k J)
    (j : Prod.sectR (𝟙_ (TensDual.mop C).carrier) C.carrier ⋙ P.functor ≅ J)
    [NatTrans.IsMonoidal j.hom] {U : (BrTensCat.vect k).toTensCat.carrier ⥤ C.carrier} [U.Monoidal]
    (hU : IsCocontinuousLinear k U) :
    Nonempty (Bicategory.Equivalence
      (restrictLeft U hU (BimodCatB.regular C))
      (restrictRight J hJ (TensDual.coevaluation P))) := by
  let r₁ : TensorCat.RightLinearOver (Prod.sectR (𝟙_ (TensDual.mop C).carrier) C.carrier)
      (𝟭 C.carrier) :=
    { iso := fun m c => whiskerRightIso (λ_ m).symm c
      naturality_left := fun {m m'} g c => by
        change g ▷ c ≫ (λ_ m').inv ▷ c = (λ_ m).inv ▷ c ≫ (𝟙_ C.carrier ◁ g) ▷ c
        monoidal
      naturality_right := fun m {c c'} f => by
        change m ◁ f ≫ (λ_ m).inv ▷ c' =
          (λ_ m).inv ▷ c ≫ (𝟙 (𝟙_ C.carrier) ▷ m ⊗ₘ f)
        simp [MonoidalCategory.tensorHom_def]
      associativity := fun m c c' => by
        change (λ_ m).inv ▷ (c ⊗ c') ≫
            (((ρ_ (𝟙_ C.carrier)).inv ▷ m) ⊗ₘ 𝟙 (c ⊗ c')) ≫
              ((α_ ((𝟙_ C.carrier ⊗ 𝟙_ C.carrier) ⊗ m) c c').inv ≫
                ((α_ (𝟙_ C.carrier) (𝟙_ C.carrier) m).hom ▷ c ≫
                  (α_ (𝟙_ C.carrier) (𝟙_ C.carrier ⊗ m) c).hom) ▷ c') =
          (α_ m c c').inv ≫ (λ_ (m ⊗ c)).inv ▷ c' ≫
            (𝟙_ C.carrier ◁ ((λ_ m).inv ▷ c)) ▷ c'
        monoidal
      unitality := fun m => by
        change (λ_ m).inv ▷ 𝟙_ C.carrier ≫ ((𝟙 (𝟙_ C.carrier) ▷ m) ⊗ₘ 𝟙 (𝟙_ C.carrier)) ≫
          ((ρ_ (𝟙_ C.carrier ⊗ m)).hom ≫ (λ_ m).hom) = (ρ_ m).hom
        monoidal }
  let Φ : (restrictLeft U hU (BimodCatB.regular C)).carrier ⥤
      (TensDual.coevaluation P).carrier := 𝟭 C.carrier ⋙ 𝟭 C.carrier
  have : Φ.IsEquivalence := inferInstanceAs (𝟭 C.carrier ⋙ 𝟭 C.carrier).IsEquivalence
  let := (TensDual.coevaluationData P).rightAction
  have hI : IsCocontinuousLinear k (𝟭 C.carrier) :=
    ⟨inferInstance, inferInstance, inferInstance⟩
  exact nonempty_equivalence_restrictRight_of_linearOver hJ Φ (hI.comp k hI)
    ((r₁.comp (TensDual.coevaluationData P).linearOver).ofIso j)

/-- The coevaluation restricted along `d ↦ d ⊠ 𝟙` is the point of the multiplication opposite
of `C`. -/
theorem nonempty_equivalence_coevaluation_restrictRight_first
    (P : TensCat.Product (TensDual.mop C) C E) {J : C.mulOpposite.carrier ⥤ E.carrier}
    [J.Monoidal] (hJ : IsCocontinuousLinear k J)
    (j : (TensDual.toMop C ⋙ Prod.sectL (TensDual.mop C).carrier (𝟙_ C.carrier)) ⋙ P.functor ≅ J)
    [NatTrans.IsMonoidal j.hom] {U : (BrTensCat.vect k).toTensCat.carrier ⥤ C.mulOpposite.carrier}
        [U.Monoidal]
    (hU : IsCocontinuousLinear k U) :
    Nonempty (Bicategory.Equivalence
      (restrictLeft U hU (BimodCatB.regular C.mulOpposite))
      (restrictRight J hJ (TensDual.coevaluation P))) := by
  let : MonoidalRightAction C.mulOpposite.carrier C.carrier :=
    (BimodCatB.regular C.mulOpposite).rightAction
  let Φ₁ : C.carrier ⥤ C.carrier := 𝟭 C.carrier
  let r₁ : TensorCat.RightLinearOver
      (TensDual.toMop C ⋙ Prod.sectL (TensDual.mop C).carrier (𝟙_ C.carrier)) Φ₁ :=
    { iso := fun (m : C.carrier) (d : C.mulOpposite.carrier) =>
        (ρ_ ((show C.carrier from d) ⊗ m)).symm
      naturality_left := fun {m m' : C.carrier} (g : m ⟶ m') (d : C.carrier) => by
        change d ◁ g ≫ (ρ_ (d ⊗ m')).inv = (ρ_ (d ⊗ m)).inv ≫ (d ◁ g) ▷ 𝟙_ C.carrier
        simp
      naturality_right := fun (m : C.carrier) {d d' : C.carrier} (f : d ⟶ d') => by
        change f ▷ m ≫ (ρ_ (d' ⊗ m)).inv = (ρ_ (d ⊗ m)).inv ≫ (f ▷ m ⊗ₘ 𝟙 (𝟙_ C.carrier))
        simp [MonoidalCategory.tensorHom_def]
      associativity := fun (m d d' : C.carrier) => by
        change (ρ_ ((d' ⊗ d) ⊗ m)).inv ≫
            ((𝟙 (d' ⊗ d) ≫ 𝟙 (d' ⊗ d)) ▷ m ⊗ₘ (𝟙 (𝟙_ C.carrier) ≫ (λ_ (𝟙_ C.carrier)).inv)) ≫
              ((α_ ((d' ⊗ d) ⊗ m) (𝟙_ C.carrier) (𝟙_ C.carrier)).inv ≫
                ((α_ d' d m).hom ▷ 𝟙_ C.carrier ≫
                  (α_ d' (d ⊗ m) (𝟙_ C.carrier)).hom) ▷ 𝟙_ C.carrier) =
          (α_ d' d m).hom ≫ (ρ_ (d' ⊗ (d ⊗ m))).inv ≫
            (d' ◁ (ρ_ (d ⊗ m)).inv) ▷ 𝟙_ C.carrier
        monoidal
      unitality := fun (m : C.carrier) => by
        change (ρ_ (𝟙_ C.carrier ⊗ m)).inv ≫
            ((𝟙 (𝟙_ C.carrier) ≫ 𝟙 (𝟙_ C.carrier)) ▷ m ⊗ₘ
              (𝟙 (𝟙_ C.carrier) ≫ 𝟙 (𝟙_ C.carrier))) ≫
              ((ρ_ (𝟙_ C.carrier ⊗ m)).hom ≫ (λ_ m).hom) = (λ_ m).hom
        monoidal }
  let Φ : (restrictLeft U hU (BimodCatB.regular C.mulOpposite)).carrier ⥤
      (TensDual.coevaluation P).carrier := Φ₁ ⋙ 𝟭 C.carrier
  have : Φ.IsEquivalence := inferInstanceAs (𝟭 C.carrier ⋙ 𝟭 C.carrier).IsEquivalence
  let := (TensDual.coevaluationData P).rightAction
  have hI : IsCocontinuousLinear k (𝟭 C.carrier) :=
    ⟨inferInstance, inferInstance, inferInstance⟩
  exact nonempty_equivalence_restrictRight_of_linearOver hJ Φ (hI.comp k hI)
    ((r₁.comp (TensDual.coevaluationData P).linearOver).ofIso j)

end BraidedDualizability.TensBridge
