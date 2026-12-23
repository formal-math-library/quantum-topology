/-
Connections of products normalised at the units.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.BendTransport
import Canon.Lemmas.FusionFieldTheory.Converse.UnitExternalProduct
import Canon.FusionFieldTheory.Proofs.Dualizable.ReadingReflect
import Canon.Lemmas.TensorCat.Dual.UnitProduct
import Canon.TensorCat.TC.Presentation

/-!
# Connections of products normalised at the units

Let a reading of bimodule categories in a target be given with the objects of the products of
tensor categories, connected to the objects read, with the squares of external products and of
exchanges of factors, and let tensoring with the object of `Vect` be given as a tensor product
with the unit law. Then the connections of the products can be corrected by one family of
automorphisms, commuting with every bimodule category, so that the products with `Vect` become
these tensor products and the squares still commute.

## Main results

* `FusionFieldTheory.Boundary.exists_invertible_pair`: 1-morphisms to named pairs.
* `FusionFieldTheory.Boundary.exists_normalisedConnections`
-/

open CategoryTheory HigherCat TensorCat TensorCat.FinBimodCat CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Boundary

open TensorCat.FinTensorCat (vect)

universe w u

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}

section Pairs

variable {x y z x' y' z' : LabelBicat hC oneLabel}

/-- **1-morphisms to a named pair.** Invertible 1-morphisms of the components are those of an
invertible 1-morphism to the pair. -/
theorem exists_invertible_pair (w' : TensorObj hC x y z) {p : LabelBicat hC twoLabel}
    {a : (labelMap hC fstLabel).obj p ⟶ x} {b : (labelMap hC sndLabel).obj p ⟶ y}
    (ha : IsInvertible a) (hb : IsInvertible b) :
    ∃ Ψ : p ⟶ w'.pair, IsInvertible Ψ ∧
      Nonempty ((labelHom hC fstLabel rfl w'.fst_eq).obj Ψ ≅ a) ∧
      Nonempty ((labelHom hC sndLabel rfl w'.snd_eq).obj Ψ ≅ b) := by
  obtain ⟨a', ⟨ia⟩, ⟨ia'⟩⟩ := ha
  obtain ⟨b', ⟨ib⟩, ⟨ib'⟩⟩ := hb
  let w : TensorObj hC _ _ _ := ownPair p
  have := TensorObj.isEquivalence_pairFun w w'
  have := TensorObj.isEquivalence_pairFun w' w
  have := TensorObj.isEquivalence_pairFun w w
  have := TensorObj.isEquivalence_pairFun w' w'
  let Ψ := (TensorObj.pairFun w w').objPreimage (a, b)
  let Ψ' := (TensorObj.pairFun w' w).objPreimage (a', b')
  let i : _ ≅ (a, b) := (TensorObj.pairFun w w').objObjPreimageIso (a, b)
  let i' : _ ≅ (a', b') := (TensorObj.pairFun w' w).objObjPreimageIso (a', b')
  let i₀ : (labelHom hC fstLabel w.fst_eq w'.fst_eq).obj Ψ ≅ a :=
    (CategoryTheory.Prod.fst _ _).mapIso i
  let i₁ : (labelHom hC sndLabel w.snd_eq w'.snd_eq).obj Ψ ≅ b :=
    (CategoryTheory.Prod.snd _ _).mapIso i
  let i₀' : (labelHom hC fstLabel w'.fst_eq w.fst_eq).obj Ψ' ≅ a' :=
    (CategoryTheory.Prod.fst _ _).mapIso i'
  let i₁' : (labelHom hC sndLabel w'.snd_eq w.snd_eq).obj Ψ' ≅ b' :=
    (CategoryTheory.Prod.snd _ _).mapIso i'
  refine ⟨Ψ, ⟨Ψ', ⟨(TensorObj.pairFun w w).preimageIso ?_⟩,
    ⟨(TensorObj.pairFun w' w').preimageIso ?_⟩⟩, ⟨i₀⟩, ⟨i₁⟩⟩
  · exact Iso.prod (labelHomId hC fstLabel w.fst_eq) (labelHomId hC sndLabel w.snd_eq) ≪≫
      Iso.prod ia ib ≪≫ Iso.prod
        (((labelHomCompNat hC fstLabel w.fst_eq w'.fst_eq w.fst_eq).app (Ψ, Ψ')) ≪≫
          (Bicategory.compFunctor _ _ _).mapIso (Iso.prod
            i₀ i₀')).symm
        (((labelHomCompNat hC sndLabel w.snd_eq w'.snd_eq w.snd_eq).app (Ψ, Ψ')) ≪≫
          (Bicategory.compFunctor _ _ _).mapIso (Iso.prod
            i₁ i₁')).symm
  · exact Iso.prod
        (((labelHomCompNat hC fstLabel w'.fst_eq w.fst_eq w'.fst_eq).app (Ψ', Ψ)) ≪≫
          (Bicategory.compFunctor _ _ _).mapIso (Iso.prod
            i₀' i₀))
        (((labelHomCompNat hC sndLabel w'.snd_eq w.snd_eq w'.snd_eq).app (Ψ', Ψ)) ≪≫
          (Bicategory.compFunctor _ _ _).mapIso (Iso.prod
            i₁' i₁)) ≪≫
      Iso.prod ia' ib' ≪≫
      (Iso.prod (labelHomId hC fstLabel w'.fst_eq) (labelHomId hC sndLabel w'.snd_eq)).symm

/-- A 1-morphism between named pairs over given components, with its fold: the fold is the tensor
product of the components. -/
theorem nonempty_tensor_iso_fold (w : TensorObj hC x y z) (w' : TensorObj hC x' y' z')
    (v : w.pair ⟶ w'.pair) {f : x ⟶ x'} {g : y ⟶ y'}
    (hf : Nonempty ((labelHom hC fstLabel w.fst_eq w'.fst_eq).obj v ≅ f))
    (hg : Nonempty ((labelHom hC sndLabel w.snd_eq w'.snd_eq).obj v ≅ g)) :
    Nonempty ((TensorObj.tensor w w').obj (f, g) ≅
      (labelHom hC gammaFold w.fold_eq w'.fold_eq).obj v) := by
  obtain ⟨i⟩ := hf
  obtain ⟨j⟩ := hg
  exact ⟨(TensorObj.tensor w w').mapIso (Iso.prod i.symm j.symm) ≪≫
    (TensorObj.pairIso w w').app v⟩

end Pairs

section Normalised

variable {k : Type w} [Field k] (R : Dualizable.TCReading k (LabelBicat hC oneLabel))
  {p : ∀ {D D' E : FinTensorCat.{w, w, w + 1} k}, FinTensorCat.Product D D' E →
    LabelBicat hC twoLabel}
  {a : ∀ {D D' E : FinTensorCat.{w, w, w + 1} k} (T : FinTensorCat.Product D D' E),
    (labelMap hC fstLabel).obj (p T) ⟶ R.pt D}
  {b : ∀ {D D' E : FinTensorCat.{w, w, w + 1} k} (T : FinTensorCat.Product D D' E),
    (labelMap hC sndLabel).obj (p T) ⟶ R.pt D'}
  {c : ∀ {D D' E : FinTensorCat.{w, w, w + 1} k} (T : FinTensorCat.Product D D' E),
    (labelMap hC gammaFold).obj (p T) ⟶ R.pt E}

/-- **Connections normalised at the units.** One family of automorphisms commuting with the
bimodule categories corrects the connections of the products to their composite objects so that
the products with `Vect` on either side become the given tensor products with the unit. -/
theorem exists_normalisedConnections
    (ux : ∀ D : FinTensorCat.{w, w, w + 1} k,
      TensorObj hC (R.pt D) (R.pt (vect k)) (R.pt D))
    (hux : ∀ {D E : FinTensorCat.{w, w, w + 1} k} (f : R.pt D ⟶ R.pt E),
      Nonempty ((TensorObj.tensor (ux D) (ux E)).obj (f, 𝟙 _) ≅ f))
    (hinv : ∀ {D D' E : FinTensorCat.{w, w, w + 1} k} (T : FinTensorCat.Product D D' E),
      IsInvertible (a T) ∧ IsInvertible (b T) ∧ IsInvertible (c T))
    (hsq : ∀ {D D₁ D' D₁' E E₁ : FinTensorCat.{w, w, w + 1} k} {M : FinBimodCat k D D₁}
      {N : FinBimodCat k D' D₁'} {T : FinTensorCat.Product D D' E}
      {T₁ : FinTensorCat.Product D₁ D₁' E₁} {Q : FinBimodCat k E E₁},
      ExternalProduct M N T T₁ Q → ∃ u : p T ⟶ p T₁,
        Nonempty ((labelHom hC fstLabel rfl rfl).obj u ≫ a T₁ ≅ a T ≫ R.one M) ∧
        Nonempty ((labelHom hC sndLabel rfl rfl).obj u ≫ b T₁ ≅ b T ≫ R.one N) ∧
        Nonempty ((labelHom hC gammaFold rfl rfl).obj u ≫ c T₁ ≅ c T ≫ R.one Q))
    (hflip : ∀ {D D' E : FinTensorCat.{w, w, w + 1} k} {T : FinTensorCat.Product D D' E}
      {T' : FinTensorCat.Product D' D E}, T.IsFlip T' →
      ∃ e : (labelMap hC TensorObj.swapLabel).obj (p T) ⟶ p T',
        Nonempty ((labelHom hC fstLabel (labelMap_obj_comp hC (h := sndLabel)
          (SegalGamma.hom_ext (by decide +revert)) (p T)).symm rfl).obj e ≫ a T' ≅ b T) ∧
        Nonempty ((labelHom hC sndLabel (labelMap_obj_comp hC (h := fstLabel)
          (SegalGamma.hom_ext (by decide +revert)) (p T)).symm rfl).obj e ≫ b T' ≅ a T) ∧
        Nonempty ((labelHom hC gammaFold (labelMap_obj_comp hC (h := gammaFold)
          (SegalGamma.hom_ext (by decide +revert)) (p T)).symm rfl).obj e ≫ c T' ≅ c T)) :
    ∃ c' : ∀ {D D' E : FinTensorCat.{w, w, w + 1} k} (T : FinTensorCat.Product D D' E),
        (labelMap hC gammaFold).obj (p T) ⟶ R.pt E,
      (∀ {D D' E : FinTensorCat.{w, w, w + 1} k} (T : FinTensorCat.Product D D' E),
        IsInvertible (c' T)) ∧
      (∀ {D D₁ D' D₁' E E₁ : FinTensorCat.{w, w, w + 1} k} {M : FinBimodCat k D D₁}
        {N : FinBimodCat k D' D₁'} {T : FinTensorCat.Product D D' E}
        {T₁ : FinTensorCat.Product D₁ D₁' E₁} {Q : FinBimodCat k E E₁},
        ExternalProduct M N T T₁ Q → ∃ u : p T ⟶ p T₁,
          Nonempty ((labelHom hC fstLabel rfl rfl).obj u ≫ a T₁ ≅ a T ≫ R.one M) ∧
          Nonempty ((labelHom hC sndLabel rfl rfl).obj u ≫ b T₁ ≅ b T ≫ R.one N) ∧
          Nonempty ((labelHom hC gammaFold rfl rfl).obj u ≫ c' T₁ ≅ c' T ≫ R.one Q)) ∧
      (∀ {D : FinTensorCat.{w, w, w + 1} k} {U : FinTensorCat.Product D (vect k) D},
        U.IsRightUnit → ∃ Θ : p U ⟶ (ux D).pair, IsInvertible Θ ∧
          Nonempty ((labelHom hC fstLabel rfl (ux D).fst_eq).obj Θ ≅ a U) ∧
          Nonempty ((labelHom hC sndLabel rfl (ux D).snd_eq).obj Θ ≅ b U) ∧
          Nonempty ((labelHom hC gammaFold rfl (ux D).fold_eq).obj Θ ≅ c' U)) ∧
      ∀ {D : FinTensorCat.{w, w, w + 1} k} {U : FinTensorCat.Product D (vect k) D}
        {U' : FinTensorCat.Product (vect k) D D}, U.IsRightUnit → U.IsFlip U' →
          ∃ Θ : p U' ⟶ (ux D).swap.pair, IsInvertible Θ ∧
            Nonempty ((labelHom hC fstLabel rfl (ux D).swap.fst_eq).obj Θ ≅ a U') ∧
            Nonempty ((labelHom hC sndLabel rfl (ux D).swap.snd_eq).obj Θ ≅ b U') ∧
            Nonempty ((labelHom hC gammaFold rfl (ux D).swap.fold_eq).obj Θ ≅ c' U') := by
  -- the 1-morphism of a right unit product to the given tensor product
  choose Θ hΘ hΘa hΘb using fun (D : FinTensorCat.{w, w, w + 1} k)
    (U : FinTensorCat.Product D (vect k) D) =>
      exists_invertible_pair (ux D) (hinv U).1 (hinv U).2.1
  choose U₀ hU₀ using fun D : FinTensorCat.{w, w, w + 1} k => D.exists_product_isRightUnit
  choose c₀ hc₀ hc₀' using fun D : FinTensorCat.{w, w, w + 1} k => (hinv (U₀ D)).2.2
  -- the correction
  let ζ : ∀ D, R.pt D ⟶ R.pt D := fun D =>
    c₀ D ≫ (labelHom hC gammaFold rfl (ux D).fold_eq).obj (Θ D (U₀ D))
  have hfold : ∀ {q q' : LabelBicat hC twoLabel} {r : LabelBicat hC oneLabel}
      (hq : (labelMap hC gammaFold).obj q' = r) {v : q ⟶ q'}, IsInvertible v →
      IsInvertible ((labelHom hC gammaFold rfl hq).obj v) := by
    rintro q q' r rfl v ⟨v', ⟨i⟩, ⟨j⟩⟩
    let G := labelMap hC gammaFold
    exact ⟨G.map v', ⟨(G.mapId _).symm ≪≫ (G.mapFunctor _ _).mapIso i ≪≫ G.mapComp _ _⟩,
      ⟨(G.mapComp _ _).symm ≪≫ (G.mapFunctor _ _).mapIso j ≪≫ G.mapId _⟩⟩
  have hζ : ∀ D, IsInvertible (ζ D) := fun D =>
    (show IsInvertible (c₀ D) from
      ⟨c (U₀ D), ⟨(hc₀' D).some.symm⟩, ⟨(hc₀ D).some.symm⟩⟩).comp (hfold _ (hΘ D (U₀ D)))
  have hcζ : ∀ D, Nonempty ((labelHom hC gammaFold rfl (ux D).fold_eq).obj (Θ D (U₀ D)) ≅
      c (U₀ D) ≫ ζ D) := fun D =>
    ⟨(λ_ _).symm ≪≫ Bicategory.whiskerRightIso (hc₀ D).some _ ≪≫ α_ _ _ _⟩
  -- the square of an external product with `Vect`, read on the given tensor products
  have hunit : ∀ {D E : FinTensorCat.{w, w, w + 1} k} (M : FinBimodCat k D E)
      (U : FinTensorCat.Product D (vect k) D) (V : FinTensorCat.Product E (vect k) E),
      U.IsRightUnit → V.IsRightUnit → ∀ {φ : R.pt D ⟶ R.pt D} {ψ : R.pt E ⟶ R.pt E},
        Nonempty ((labelHom hC gammaFold rfl (ux D).fold_eq).obj (Θ D U) ≅ c U ≫ φ) →
        Nonempty ((labelHom hC gammaFold rfl (ux E).fold_eq).obj (Θ E V) ≅ c V ≫ ψ) →
        Nonempty (φ ≫ R.one M ≅ R.one M ≫ ψ) := by
    intro D E M U V hU hV φ ψ hφ hψ
    obtain ⟨iφ⟩ := hφ
    obtain ⟨iψ⟩ := hψ
    obtain ⟨Q, ⟨X⟩, hMQ⟩ := exists_externalProduct_regular_vect M hU hV
    obtain ⟨iQ⟩ := R.nonempty_iso_iff.2 hMQ
    obtain ⟨u, ⟨s₀⟩, ⟨s₁⟩, ⟨s₂⟩⟩ := hsq X
    obtain ⟨Θ', ⟨η⟩, ⟨ε⟩⟩ := hΘ D U
    obtain ⟨ia⟩ := hΘa D U
    obtain ⟨ia'⟩ := hΘa E V
    obtain ⟨ib⟩ := hΘb D U
    obtain ⟨ib'⟩ := hΘb E V
    -- the 1-morphism between the tensor products
    let v := Θ' ≫ u ≫ Θ E V
    have key : ∀ {g : twoLabel ⟶ oneLabel} {r r' : LabelBicat hC oneLabel}
        (hr : (labelMap hC g).obj (ux D).pair = r) (hr' : (labelMap hC g).obj (ux E).pair = r')
        (m : r ⟶ r'), Nonempty ((labelHom hC g rfl rfl).obj u ≫
          (labelHom hC g rfl hr').obj (Θ E V) ≅ (labelHom hC g rfl hr).obj (Θ D U) ≫ m) →
        Nonempty ((labelHom hC g hr hr').obj v ≅ m) := by
      rintro g r r' rfl rfl m ⟨h⟩
      let G := labelMap hC g
      exact ⟨G.mapComp _ _ ≪≫ Bicategory.whiskerLeftIso _ (G.mapComp _ _ ≪≫ h) ≪≫
        (α_ _ _ _).symm ≪≫ Bicategory.whiskerRightIso ((G.mapComp _ _).symm ≪≫
          (G.mapFunctor _ _).mapIso ε ≪≫ G.mapId _) m ≪≫ λ_ m⟩
    obtain ⟨j₀⟩ := key (ux D).fst_eq (ux E).fst_eq (R.one M)
      ⟨Bicategory.whiskerLeftIso _ ia' ≪≫ s₀ ≪≫ Bicategory.whiskerRightIso ia.symm _⟩
    obtain ⟨j₁⟩ := key (ux D).snd_eq (ux E).snd_eq (𝟙 _)
      ⟨Bicategory.whiskerLeftIso _ ib' ≪≫ s₁ ≪≫ Bicategory.whiskerLeftIso _ (R.unit _) ≪≫
        Bicategory.whiskerRightIso ib.symm _⟩
    obtain ⟨f⟩ := nonempty_tensor_iso_fold (ux D) (ux E) v ⟨j₀⟩ ⟨j₁⟩
    obtain ⟨t⟩ := hux (D := D) (E := E) (R.one M)
    let r : (labelHom hC gammaFold (ux D).fold_eq (ux E).fold_eq).obj v ≅ R.one M :=
      f.symm ≪≫ t
    -- the folds
    let G : (labelHom hC gammaFold rfl rfl).obj u ≫
        (labelHom hC gammaFold rfl (ux E).fold_eq).obj (Θ E V) ≅
        (labelHom hC gammaFold rfl (ux D).fold_eq).obj (Θ D U) ≫
          (labelHom hC gammaFold (ux D).fold_eq (ux E).fold_eq).obj v :=
      ((labelHomCompNat hC gammaFold rfl rfl (ux E).fold_eq).app (u, Θ E V)).symm ≪≫
        (labelHom hC gammaFold rfl (ux E).fold_eq).mapIso ((λ_ _).symm ≪≫
          Bicategory.whiskerRightIso η _ ≪≫ α_ _ _ _) ≪≫
        (labelHomCompNat hC gammaFold rfl (ux D).fold_eq (ux E).fold_eq).app (Θ D U, v)
    let big : c U ≫ φ ≫ R.one M ≅ c U ≫ R.one M ≫ ψ :=
      (α_ _ _ _).symm ≪≫ Bicategory.whiskerRightIso iφ.symm _ ≪≫
        Bicategory.whiskerLeftIso _ r.symm ≪≫ G.symm ≪≫ Bicategory.whiskerLeftIso _ iψ ≪≫
        (α_ _ _ _).symm ≪≫ Bicategory.whiskerRightIso (s₂ ≪≫
          Bicategory.whiskerLeftIso (c U) iQ.symm) ψ ≪≫ α_ _ _ _
    obtain ⟨cU, -, ⟨l⟩⟩ := (hinv U).2.2
    exact ⟨(λ_ _).symm ≪≫ Bicategory.whiskerRightIso l.symm _ ≪≫ α_ _ _ _ ≪≫
      Bicategory.whiskerLeftIso cU big ≪≫ (α_ _ _ _).symm ≪≫
      Bicategory.whiskerRightIso l _ ≪≫ λ_ _⟩
  have hnat : ∀ {D E : FinTensorCat.{w, w, w + 1} k} (M : FinBimodCat k D E),
      Nonempty (ζ D ≫ R.one M ≅ R.one M ≫ ζ E) := fun {D E} M =>
    hunit M (U₀ D) (U₀ E) (hU₀ D) (hU₀ E) (hcζ D) (hcζ E)
  -- every right unit product
  have hright : ∀ {D : FinTensorCat.{w, w, w + 1} k} {U : FinTensorCat.Product D (vect k) D},
      U.IsRightUnit →
        Nonempty ((labelHom hC gammaFold rfl (ux D).fold_eq).obj (Θ D U) ≅ c U ≫ ζ D) := by
    intro D U hU
    obtain ⟨cU, ⟨η⟩, ⟨ε⟩⟩ := (hinv U).2.2
    let φ := cU ≫ (labelHom hC gammaFold rfl (ux D).fold_eq).obj (Θ D U)
    have hφ : Nonempty ((labelHom hC gammaFold rfl (ux D).fold_eq).obj (Θ D U) ≅ c U ≫ φ) :=
      ⟨(λ_ _).symm ≪≫ Bicategory.whiskerRightIso η _ ≪≫ α_ _ _ _⟩
    obtain ⟨j⟩ := hunit (regular D) (U₀ D) U (hU₀ D) hU (hcζ D) hφ
    obtain ⟨i⟩ := hφ
    exact ⟨i ≪≫ Bicategory.whiskerLeftIso _ ((λ_ _).symm ≪≫
      Bicategory.whiskerRightIso (R.unit D).symm _ ≪≫ j.symm ≪≫
      Bicategory.whiskerLeftIso _ (R.unit D) ≪≫ ρ_ _)⟩
  refine ⟨fun {D D' E} T => c T ≫ ζ E, fun T => (hinv T).2.2.comp (hζ _),
    fun {D D₁ D' D₁' E E₁ M N T T₁ Q} X => ?_,
    fun {D U} hU => ⟨Θ D U, hΘ D U, hΘa D U, hΘb D U, hright hU⟩,
    fun {D U U'} hU hUU' => ?_⟩
  · obtain ⟨u, s₀, s₁, ⟨s₂⟩⟩ := hsq X
    obtain ⟨n⟩ := hnat Q
    exact ⟨u, s₀, s₁, ⟨(α_ _ _ _).symm ≪≫ Bicategory.whiskerRightIso s₂ _ ≪≫ α_ _ _ _ ≪≫
      Bicategory.whiskerLeftIso _ n.symm ≪≫ (α_ _ _ _).symm⟩⟩
  · obtain ⟨Θ', hΘ', hΘ'a, hΘ'b⟩ := exists_invertible_pair (ux D).swap (hinv U').1 (hinv U').2.1
    obtain ⟨e, ⟨e₀⟩, ⟨e₁⟩, ⟨e₂⟩⟩ := hflip hUU'
    obtain ⟨ia⟩ := hΘa D U
    obtain ⟨ib⟩ := hΘb D U
    obtain ⟨ia'⟩ := hΘ'a
    obtain ⟨ib'⟩ := hΘ'b
    refine ⟨Θ', hΘ', ⟨ia'⟩, ⟨ib'⟩, ?_⟩
    -- the exchanged pair
    let w : TensorObj hC _ _ _ := (ownPair (p U)).swap
    let S := (labelHom hC TensorObj.swapLabel (x := p U) (y := (ux D).pair) rfl rfl).obj (Θ D U)
    let j₀ : (labelHom hC fstLabel w.fst_eq (ux D).swap.fst_eq).obj (e ≫ Θ') ≅
        (labelHom hC fstLabel w.fst_eq (ux D).swap.fst_eq).obj S :=
      (labelHomCompNat hC fstLabel w.fst_eq rfl (ux D).swap.fst_eq).app (e, Θ') ≪≫
        Bicategory.whiskerLeftIso _ ia' ≪≫ e₀ ≪≫ ib.symm ≪≫
        ((labelHomComp hC (g := TensorObj.swapLabel) (g' := fstLabel) (h := sndLabel)
          (SegalGamma.hom_ext (by decide +revert)) rfl rfl w.fst_eq (ux D).swap.fst_eq rfl
          (ux D).snd_eq).app (Θ D U)).symm
    let j₁ : (labelHom hC sndLabel w.snd_eq (ux D).swap.snd_eq).obj (e ≫ Θ') ≅
        (labelHom hC sndLabel w.snd_eq (ux D).swap.snd_eq).obj S :=
      (labelHomCompNat hC sndLabel w.snd_eq rfl (ux D).swap.snd_eq).app (e, Θ') ≪≫
        Bicategory.whiskerLeftIso _ ib' ≪≫ e₁ ≪≫ ia.symm ≪≫
        ((labelHomComp hC (g := TensorObj.swapLabel) (g' := sndLabel) (h := fstLabel)
          (SegalGamma.hom_ext (by decide +revert)) rfl rfl w.snd_eq (ux D).swap.snd_eq rfl
          (ux D).fst_eq).app (Θ D U)).symm
    let q : e ≫ Θ' ≅ S := (TensorObj.pairFun w (ux D).swap).preimageIso (Iso.prod j₀ j₁)
    obtain ⟨i⟩ := hright hU
    let d := (labelHom hC gammaFold w.fold_eq rfl).obj e
    let big : d ≫ (labelHom hC gammaFold rfl (ux D).swap.fold_eq).obj Θ' ≅
        d ≫ c U' ≫ ζ D :=
      ((labelHomCompNat hC gammaFold w.fold_eq rfl (ux D).swap.fold_eq).app (e, Θ')).symm ≪≫
        (labelHom hC gammaFold w.fold_eq (ux D).swap.fold_eq).mapIso q ≪≫
        (labelHomComp hC (g := TensorObj.swapLabel) (g' := gammaFold) (h := gammaFold)
          (SegalGamma.hom_ext (by decide +revert)) rfl rfl w.fold_eq (ux D).swap.fold_eq rfl
          (ux D).fold_eq).app (Θ D U) ≪≫
        i ≪≫ Bicategory.whiskerRightIso e₂.symm _ ≪≫ α_ _ _ _
    obtain ⟨cU', ⟨η'⟩, -⟩ := (hinv U').2.2
    have hd : IsInvertible d := ((hinv U).2.2.comp
      (show IsInvertible cU' from by
        obtain ⟨g, ⟨η''⟩, ⟨ε''⟩⟩ := (hinv U').2.2
        exact IsInvertible.of_iso (f := g) ⟨c U', ⟨ε''.symm⟩, ⟨η''.symm⟩⟩
          ((ρ_ g).symm ≪≫ Bicategory.whiskerLeftIso g η' ≪≫ (α_ _ _ _).symm ≪≫
            Bicategory.whiskerRightIso ε'' _ ≪≫ λ_ _))).of_iso
      (Bicategory.whiskerRightIso e₂.symm _ ≪≫ α_ _ _ _ ≪≫
        Bicategory.whiskerLeftIso _ η'.symm ≪≫ ρ_ _)
    obtain ⟨d', -, ⟨l⟩⟩ := hd
    exact ⟨(λ_ _).symm ≪≫ Bicategory.whiskerRightIso l.symm _ ≪≫ α_ _ _ _ ≪≫
      Bicategory.whiskerLeftIso d' big ≪≫ (α_ _ _ _).symm ≪≫
      Bicategory.whiskerRightIso l _ ≪≫ λ_ _⟩

end Normalised

end FusionFieldTheory.Boundary
