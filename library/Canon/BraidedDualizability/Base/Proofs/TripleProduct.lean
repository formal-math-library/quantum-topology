/-
Re-bracketing of triple Deligne–Kelly products of tensor and braided tensor categories.
-/
import Canon.BraidedDualizability.Base.Proofs.Product
import Canon.BraidedDualizability.Base.Proofs.Universal
import Canon.BraidedDualizability.Base.Proofs.UnitProduct
import Canon.BraidedDualizability.TensDuality.Proofs.Dense
import Canon.Lemmas.BraidedDualizability.ProductExtension.Pair
import Canon.Lemmas.PrTensor.DeligneKellyPrecomp
import Canon.Lemmas.PrTensor.ProductUnique
import Canon.Lemmas.TensorCat.Dual.ProductAssociative
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.Family
import Canon.Other.Proofs.Lemmas.Category.Monoidal.Descent

/-!
# Associativity of the product of tensor categories

* `BraidedDualizability.exists_functor_iso_prod_left`, `exists_functor_iso_prod_right`: a
  functor of three variables that is cocontinuous linear in each factors through either
  bracketing of a triple Deligne–Kelly product.
* `BraidedDualizability.exists_equivalence_associator`: the two bracketings are equivalent.
* `BraidedDualizability.exists_associator`: the equivalence is monoidal for tensor categories,
  by the extension of monoidal structures along dense functors, and braided when all the
  products are (`BraidedDualizability.map_braiding_of_extendsAlong`).
* `BraidedDualizability.exists_isAssociatedProduct`, `exists_brIsAssociatedProduct`: a triple
  product bracketed to the right is bracketed to the left by an associated product.
-/

namespace BraidedDualizability

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor TensDual
open Functor.LaxMonoidal

universe u

variable {k : Type u} [Field k]

section Category

variable {M₁ : Type (u + 1)} [Category.{u} M₁] [Preadditive M₁] [Linear k M₁]
variable {M₂ : Type (u + 1)} [Category.{u} M₂] [Preadditive M₂] [Linear k M₂]
variable {M₃ : Type (u + 1)} [Category.{u} M₃] [Preadditive M₃] [Linear k M₃]
variable {P₁₂ : Type (u + 1)} [Category.{u} P₁₂] [Preadditive P₁₂] [Linear k P₁₂]
variable {P₂₃ : Type (u + 1)} [Category.{u} P₂₃] [Preadditive P₂₃] [Linear k P₂₃]
variable {Q' : Type (u + 1)} [Category.{u} Q'] [Preadditive Q'] [Linear k Q']
variable {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]
variable {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]
  [IsLocallyPresentable.{u} L]
variable {T₁₂ : M₁ × M₂ ⥤ P₁₂} {T₂₃ : M₂ × M₃ ⥤ P₂₃} {T' : P₁₂ × M₃ ⥤ Q'} {T : M₁ × P₂₃ ⥤ Q}

/-- A functor of three variables, cocontinuous linear in each, factors through the product
bracketed to the left. -/
theorem exists_functor_iso_prod_left
    (h₁₂ : IsDeligneKellyProduct k (Functor.curry.obj T₁₂))
    (h' : IsDeligneKellyProduct k (Functor.curry.obj T')) (S : (M₁ × M₂) × M₃ ⥤ L)
    (hS : ∀ x, PrTensor.IsCocontinuousLinear k ((Functor.curry.obj S).obj x))
    (hS' : ∀ m₃,
      PrTensor.IsCocontinuousBilinear k (Functor.curry.obj ((Functor.curry.obj S).flip.obj m₃))) :
    ∃ Φ : Q' ⥤ L, PrTensor.IsCocontinuousLinear k Φ ∧
      Nonempty ((T₁₂.prod (𝟭 M₃) ⋙ T') ⋙ Φ ≅ S) := by
  have o₁₂ := isDeligneKellyProduct_iff.1 h₁₂
  obtain ⟨G, hG, ⟨e⟩⟩ := o₁₂.exists_family (Functor.curry.obj S).flip
    fun m₃ => isCocontinuousBilinear_iff.1 (hS' m₃)
  let e' : ∀ x, G.flip.obj (T₁₂.obj x) ≅ (Functor.curry.obj S).obj x := fun x =>
    NatIso.ofComponents (fun m₃ => (e.app m₃).app x)
      fun f => congrArg (fun t => t.app x) (e.hom.naturality f)
  have hG' : ∀ p, Canon.IsCocontinuousLinear k (G.flip.obj p) := o₁₂.isCocontinuousLinear_flip hG
    fun x => isCocontinuousLinear_iff.1
      (PrTensor.IsCocontinuousLinear.of_iso (e' x).symm (hS x))
  have hH : PrTensor.IsCocontinuousBilinear k G.flip :=
    ⟨fun p => isCocontinuousLinear_iff.2 (hG' p), fun m₃ => isCocontinuousLinear_iff.2 (hG m₃)⟩
  obtain ⟨Φ, hΦ, ⟨e₂⟩⟩ := (isDeligneKellyProduct_iff.1 h').exists_functor_pairs
    (Functor.uncurry.obj G.flip) (isCocontinuousBilinear_iff.1
      (hH.of_iso (Functor.currying.unitIso.app G.flip)))
  refine ⟨Φ, isCocontinuousLinear_iff.2 hΦ,
    ⟨Functor.isoWhiskerLeft (T₁₂.prod (𝟭 M₃)) e₂ ≪≫ Functor.fullyFaithfulCurry.preimageIso
      ((NatIso.ofComponents (fun x => NatIso.ofComponents (fun m₃ => Iso.refl _)) :
          Functor.curry.obj (T₁₂.prod (𝟭 M₃) ⋙ Functor.uncurry.obj G.flip) ≅
            (flipFunctor _ _ _).obj (G ⋙ (Functor.whiskeringLeft _ _ _).obj T₁₂)) ≪≫
        (flipFunctor _ _ _).mapIso e)⟩⟩

/-- A functor of three variables, cocontinuous linear in each, factors through the product
bracketed to the right. -/
theorem exists_functor_iso_prod_right
    (h₂₃ : IsDeligneKellyProduct k (Functor.curry.obj T₂₃))
    (h : IsDeligneKellyProduct k (Functor.curry.obj T)) (S : M₁ × M₂ × M₃ ⥤ L)
    (hS : ∀ m₁,
      PrTensor.IsCocontinuousBilinear k (Functor.curry.obj ((Functor.curry.obj S).obj m₁)))
    (hS' : ∀ x, PrTensor.IsCocontinuousLinear k ((Functor.curry.obj S).flip.obj x)) :
    ∃ Ψ : Q ⥤ L, PrTensor.IsCocontinuousLinear k Ψ ∧
      Nonempty (((𝟭 M₁).prod T₂₃ ⋙ T) ⋙ Ψ ≅ S) := by
  have o₂₃ := isDeligneKellyProduct_iff.1 h₂₃
  obtain ⟨G, hG, ⟨e⟩⟩ := o₂₃.exists_family (Functor.curry.obj S)
    fun m₁ => isCocontinuousBilinear_iff.1 (hS m₁)
  have hG' : ∀ p, Canon.IsCocontinuousLinear k (G.flip.obj p) := o₂₃.isCocontinuousLinear_flip hG
    fun x => isCocontinuousLinear_iff.1
      (PrTensor.IsCocontinuousLinear.of_iso (((flipFunctor _ _ _).mapIso e).app x).symm (hS' x))
  have hH : PrTensor.IsCocontinuousBilinear k G :=
    ⟨fun m₁ => isCocontinuousLinear_iff.2 (hG m₁), fun p => isCocontinuousLinear_iff.2 (hG' p)⟩
  obtain ⟨Ψ, hΨ, ⟨e₂⟩⟩ := (isDeligneKellyProduct_iff.1 h).exists_functor_pairs
    (Functor.uncurry.obj G) (isCocontinuousBilinear_iff.1
      (hH.of_iso (Functor.currying.unitIso.app G)))
  refine ⟨Ψ, isCocontinuousLinear_iff.2 hΨ,
    ⟨Functor.isoWhiskerLeft ((𝟭 M₁).prod T₂₃) e₂ ≪≫ Functor.fullyFaithfulCurry.preimageIso
      ((NatIso.ofComponents (fun x => NatIso.ofComponents (fun m₃ => Iso.refl _)) :
          Functor.curry.obj ((𝟭 M₁).prod T₂₃ ⋙ Functor.uncurry.obj G) ≅
            G ⋙ (Functor.whiskeringLeft _ _ _).obj T₂₃) ≪≫ e)⟩⟩

/-- The Deligne–Kelly product is associative. -/
theorem exists_equivalence_associator (h₁₂ : IsDeligneKellyProduct k (Functor.curry.obj T₁₂))
    (h₂₃ : IsDeligneKellyProduct k (Functor.curry.obj T₂₃))
    (h' : IsDeligneKellyProduct k (Functor.curry.obj T'))
    (h : IsDeligneKellyProduct k (Functor.curry.obj T)) :
    ∃ Φ : Q' ⥤ Q, Φ.IsEquivalence ∧ PrTensor.IsCocontinuousLinear k Φ ∧
      Nonempty ((T₁₂.prod (𝟭 M₃) ⋙ T') ⋙ Φ ≅
        prod.associator M₁ M₂ M₃ ⋙ (𝟭 M₁).prod T₂₃ ⋙ T) := by
  have := h.isLocallyPresentable
  have := h'.isLocallyPresentable
  obtain ⟨Φ, hΦ, ⟨ι⟩⟩ := exists_functor_iso_prod_left h₁₂ h'
    (prod.associator M₁ M₂ M₃ ⋙ (𝟭 M₁).prod T₂₃ ⋙ T)
    (fun x => by
      exact PrTensor.IsCocontinuousLinear.of_iso
          (F := (Functor.curry.obj T₂₃).obj x.2 ⋙ (Functor.curry.obj T).obj x.1)
          (NatIso.ofComponents (fun _ => Iso.refl _)
            (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm))
          ((h₂₃.isCocontinuousBilinear.1 x.2).comp k (h.isCocontinuousBilinear.1 x.1)))
    (fun m₃ => ⟨fun m₁ => by
      exact PrTensor.IsCocontinuousLinear.of_iso
          (F := (Functor.curry.obj T₂₃).flip.obj m₃ ⋙ (Functor.curry.obj T).obj m₁)
          (NatIso.ofComponents (fun _ => Iso.refl _)
            (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm))
          ((h₂₃.isCocontinuousBilinear.2 m₃).comp k (h.isCocontinuousBilinear.1 m₁)), fun m₂ => by
      exact PrTensor.IsCocontinuousLinear.of_iso
          (F := (Functor.curry.obj T).flip.obj (T₂₃.obj (m₂, m₃)))
          (NatIso.ofComponents (fun _ => Iso.refl _)
            (fun f => (Category.comp_id _).trans ((congrArg (fun t => T.map (Prod.mkHom f t))
              (T₂₃.map_id (m₂, m₃)).symm).trans (Category.id_comp _).symm)))
          (h.isCocontinuousBilinear.2 _)⟩)
  obtain ⟨Ψ, hΨ, ⟨ι'⟩⟩ := exists_functor_iso_prod_right h₂₃ h
    (prod.inverseAssociator M₁ M₂ M₃ ⋙ T₁₂.prod (𝟭 M₃) ⋙ T')
    (fun m₁ => ⟨fun m₂ => by
      exact PrTensor.IsCocontinuousLinear.of_iso
        (F := (Functor.curry.obj T').obj (T₁₂.obj (m₁, m₂)))
          (NatIso.ofComponents (fun _ => Iso.refl _)
            (fun f => (Category.comp_id _).trans ((congrArg (fun t => T'.map (Prod.mkHom t f))
              (T₁₂.map_id (m₁, m₂)).symm).trans (Category.id_comp _).symm)))
          (h'.isCocontinuousBilinear.1 _), fun m₃ => by
      exact PrTensor.IsCocontinuousLinear.of_iso
          (F := (Functor.curry.obj T₁₂).obj m₁ ⋙ (Functor.curry.obj T').flip.obj m₃)
          (NatIso.ofComponents (fun _ => Iso.refl _)
            (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm))
          ((h₁₂.isCocontinuousBilinear.1 m₁).comp k (h'.isCocontinuousBilinear.2 m₃))⟩)
    (fun x => by
      exact PrTensor.IsCocontinuousLinear.of_iso
          (F := (Functor.curry.obj T₁₂).flip.obj x.1 ⋙ (Functor.curry.obj T').flip.obj x.2)
          (NatIso.ofComponents (fun _ => Iso.refl _)
            (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm))
          ((h₁₂.isCocontinuousBilinear.2 x.1).comp k (h'.isCocontinuousBilinear.2 x.2)))
  let θ₁ : ((T₁₂.prod (𝟭 M₃) ⋙ T') ⋙ Φ) ⋙ Ψ ≅ T₁₂.prod (𝟭 M₃) ⋙ T' :=
    Functor.isoWhiskerRight ι Ψ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (prod.associator M₁ M₂ M₃) ι' ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (prod.associativity M₁ M₂ M₃).unitIso.symm _ ≪≫
      Functor.leftUnitor _
  let θ₂ : (((𝟭 M₁).prod T₂₃ ⋙ T) ⋙ Ψ) ⋙ Φ ≅ (𝟭 M₁).prod T₂₃ ⋙ T :=
    Functor.isoWhiskerRight ι' Φ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (prod.inverseAssociator M₁ M₂ M₃) ι ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (prod.associativity M₁ M₂ M₃).counitIso _ ≪≫
      Functor.leftUnitor _
  have hid : PrTensor.IsCocontinuousLinear k (𝟭 Q') := ⟨inferInstance, inferInstance, inferInstance⟩
  have hid' : PrTensor.IsCocontinuousLinear k (𝟭 Q) := ⟨inferInstance, inferInstance, inferInstance⟩
  obtain ⟨γ₁, -⟩ := (isCocontDense_prod_left h₁₂ h').exists_natIso (hΦ.comp k hΨ) hid
    (fun x => θ₁.app x) (fun f => θ₁.hom.naturality f)
  obtain ⟨γ₂, -⟩ := (isCocontDense_prod_right h₂₃ h).exists_natIso (hΨ.comp k hΦ) hid'
    (fun x => θ₂.app x) (fun f => θ₂.hom.naturality f)
  exact ⟨Φ, (CategoryTheory.Equivalence.mk Φ Ψ γ₁.symm γ₂).isEquivalence_functor, hΦ, ⟨ι⟩⟩

end Category

section Descent

universe v v₁ v₂ w w₁ w₂

variable {X : Type w} [Category.{v} X]
variable {P : Type w₁} [Category.{v₁} P] [MonoidalCategory P] [BraidedCategory P]
variable {E : Type w₂} [Category.{v₂} E] [MonoidalCategory E] [BraidedCategory E]
variable {box : X ⥤ P} {W : ∀ ⦃x y : X⦄, (box.obj x ⟶ box.obj y) → Prop}
  {S : ObjectProperty (P ⥤ E)}

/-- A monoidal functor that carries the braiding to the braiding on generators does so
everywhere. -/
theorem map_braiding_of_extendsAlong (hS : Canon.ExtendsAlong box W S) {G : P ⥤ E} [G.Monoidal]
    (hG : S G)
    (base : ∀ x y, μ G (box.obj x) (box.obj y) ≫ G.map (β_ (box.obj x) (box.obj y)).hom =
      (β_ (G.obj (box.obj x)) (G.obj (box.obj y))).hom ≫ μ G (box.obj y) (box.obj x))
    (p q : P) :
    μ G p q ≫ G.map (β_ p q).hom = (β_ (G.obj p) (G.obj q)).hom ≫ μ G q p := by
  have h₁ : ∀ p y, μ G p (box.obj y) ≫ G.map (β_ p (box.obj y)).hom =
      (β_ (G.obj p) (G.obj (box.obj y))).hom ≫ μ G (box.obj y) p := fun p y =>
    hS.app_eq (hS.comp_tensorRight (G.obj (box.obj y)) hG) (hS.tensorLeft_comp (box.obj y) hG)
      (fun p => μ G p (box.obj y) ≫ G.map (β_ p (box.obj y)).hom)
      (fun p => (β_ (G.obj p) (G.obj (box.obj y))).hom ≫ μ G (box.obj y) p)
      (fun {p p'} u => by
        change G.map u ▷ _ ≫ _ ≫ _ = (_ ≫ _) ≫ G.map (box.obj y ◁ u)
        rw [μ_natural_left_assoc, ← G.map_comp, BraidedCategory.braiding_naturality_left,
          G.map_comp, Category.assoc])
      (fun {p p'} u => by
        change G.map u ▷ _ ≫ _ ≫ _ = (_ ≫ _) ≫ G.map (box.obj y ◁ u)
        rw [BraidedCategory.braiding_naturality_left_assoc, μ_natural_right, Category.assoc])
      (fun x => base x y) p
  exact hS.app_eq (hS.comp_tensorLeft (G.obj p) hG) (hS.tensorRight_comp p hG)
    (fun q => μ G p q ≫ G.map (β_ p q).hom) (fun q => (β_ (G.obj p) (G.obj q)).hom ≫ μ G q p)
    (fun {q q'} u => by
      change G.obj p ◁ G.map u ≫ _ ≫ _ = (_ ≫ _) ≫ G.map (u ▷ p)
      rw [μ_natural_right_assoc, ← G.map_comp, BraidedCategory.braiding_naturality_right,
        G.map_comp, Category.assoc])
    (fun {q q'} u => by
      change G.obj p ◁ G.map u ≫ _ ≫ _ = (_ ≫ _) ≫ G.map (u ▷ p)
      rw [BraidedCategory.braiding_naturality_right_assoc, μ_natural_left, Category.assoc])
    (fun y => h₁ p y) q

end Descent

section Tensor

/-- Along a dense functor, cocontinuous linear functors between tensor categories extend. -/
theorem extendsAlong_of_isCocontDense {P E : TensCat k} {X : Type*} [Category X]
    {box : X ⥤ P.carrier} (hd : IsCocontDense k box) :
    Canon.ExtendsAlong box (fun _ _ _ => False)
      (fun G : P.carrier ⥤ E.carrier => PrTensor.IsCocontinuousLinear k G) := by
  have := E.isPrTensor.locallyPresentable
  obtain ⟨hlE, hrE⟩ := E.isPrTensor.isCocontinuousBilinear_curriedTensor
  obtain ⟨hlP, hrP⟩ := P.isPrTensor.isCocontinuousBilinear_curriedTensor
  exact
    { exists_natIso := fun hG hG' θ _ =>
        hd.exists_natIso hG hG' (fun x => θ.app x) fun f => θ.hom.naturality f
      app_eq := fun hG hG' f g hf hg hfg p => congrArg (fun t => NatTrans.app t p)
        (hd.natTrans_ext hG hG' (γ := { app := f, naturality := fun _ _ u => hf u })
          (γ' := { app := g, naturality := fun _ _ u => hg u }) hfg)
      comp_tensorLeft := fun e _ hG => hG.comp k (hlE e)
      comp_tensorRight := fun e _ hG => hG.comp k (hrE e)
      tensorLeft_comp := fun p _ hG => PrTensor.IsCocontinuousLinear.comp k (hlP p) hG
      tensorRight_comp := fun p _ hG => PrTensor.IsCocontinuousLinear.comp k (hrP p) hG }

attribute [local instance] _root_.TensorCat.prodAssociatorMonoidal

variable {C₁ C₂ C₃ E₁₂ E₂₃ W P : TensCat k}

/-- Two bracketings of a triple product of tensor categories are related by a monoidal
equivalence which is monoidally compatible with the associativity of pairs. -/
theorem exists_associator (T₁₂ : TensCat.Product C₁ C₂ E₁₂) (T₂₃ : TensCat.Product C₂ C₃ E₂₃)
    (T : TensCat.Product C₁ E₂₃ W) (T'' : TensCat.Product E₁₂ C₃ P) :
    ∃ (Φ : P.carrier ⥤ W.carrier) (_ : Φ.Monoidal) (_ : Φ.IsEquivalence)
      (ι : (T₁₂.functor.prod (𝟭 C₃.carrier) ⋙ T''.functor) ⋙ Φ ≅
        prod.associator C₁.carrier C₂.carrier C₃.carrier ⋙
          (𝟭 C₁.carrier).prod T₂₃.functor ⋙ T.functor),
      PrTensor.IsCocontinuousLinear k Φ ∧ NatTrans.IsMonoidal ι.hom := by
  obtain ⟨Φ, hΦe, hΦ, ⟨ι⟩⟩ := exists_equivalence_associator T₁₂.isDeligneKellyProduct
    T₂₃.isDeligneKellyProduct T''.isDeligneKellyProduct T.isDeligneKellyProduct
  let box := T₁₂.functor.prod (𝟭 C₃.carrier) ⋙ T''.functor
  obtain ⟨_, hμ, hε⟩ := (extendsAlong_of_isCocontDense (P := P) (E := W) (box := box)
    (isCocontDense_prod_left T₁₂.isDeligneKellyProduct
      T''.isDeligneKellyProduct)).exists_monoidal hΦ ι
    (fun _ _ _ _ h => h.elim) (fun _ _ _ _ h => h.elim)
  refine ⟨Φ, ‹_›, hΦe, ι, hΦ, ⟨?_, fun x y => ?_⟩⟩
  · exact (Category.assoc _ _ _).trans hε
  · exact (Category.assoc _ _ _).trans (hμ x y)

/-- A monoidal isomorphism of the two composite functors of three variables is an associativity
constraint. -/
theorem isAssociatedProduct_of_iso {D₁ D₂ D₃ F₁₂ F₂₃ V : Type*} [Category D₁] [Category D₂]
    [Category D₃] [Category F₁₂] [Category F₂₃] [Category V] [MonoidalCategory D₁]
    [MonoidalCategory D₂] [MonoidalCategory D₃] [MonoidalCategory F₁₂] [MonoidalCategory F₂₃]
    [MonoidalCategory V] (S₁₂ : D₁ × D₂ ⥤ F₁₂) (S₂₃ : D₂ × D₃ ⥤ F₂₃) (S : D₁ × F₂₃ ⥤ V)
    (S' : F₁₂ × D₃ ⥤ V) [S₁₂.Monoidal] [S₂₃.Monoidal] [S.Monoidal] [S'.Monoidal]
    (ι : S₁₂.prod (𝟭 D₃) ⋙ S' ≅ prod.associator D₁ D₂ D₃ ⋙ (𝟭 D₁).prod S₂₃ ⋙ S)
    [NatTrans.IsMonoidal ι.hom] : IsAssociatedProduct S₁₂ S₂₃ S S' := by
  refine ⟨fun a b c => (ι.app ((a, b), c)).symm, fun f g h => ?_, fun a a' b b' c c' => ?_, ?_⟩
  · exact ι.inv.naturality (Prod.mkHom (Prod.mkHom f g) h)
  · have : NatTrans.IsMonoidal ι.inv := inferInstance
    have h := NatTrans.IsMonoidal.tensor (τ := ι.inv) ((a, b), c) ((a', b'), c')
    rw [TensorCat.μ_prodAssociator_comp, Functor.LaxMonoidal.comp_μ,
      Functor.LaxMonoidal.comp_μ] at h
    exact (Category.assoc _ _ _).symm.trans h
  · have : NatTrans.IsMonoidal ι.inv := inferInstance
    have h := NatTrans.IsMonoidal.unit (τ := ι.inv)
    rw [TensorCat.ε_prodAssociator_comp, Functor.LaxMonoidal.comp_ε,
      Functor.LaxMonoidal.comp_ε] at h
    exact (Category.assoc _ _ _).symm.trans h

end Tensor

section Associated

attribute [local instance] _root_.TensorCat.prodAssociatorMonoidal

/-- A monoidal isomorphism out of a composite of three monoidal functors stays monoidal when
the composite is bracketed to the right. -/
theorem isMonoidal_reassociate {A B C D : Type*} [Category A] [Category B] [Category C]
    [Category D] [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory C]
    [MonoidalCategory D] (F : A ⥤ B) (G : B ⥤ C) (H : C ⥤ D) [F.Monoidal] [G.Monoidal]
    [H.Monoidal] {K : A ⥤ D} [K.Monoidal] (ι : (F ⋙ G) ⋙ H ≅ K)
    [NatTrans.IsMonoidal ι.hom] :
    NatTrans.IsMonoidal ((Functor.associator F G H).symm ≪≫ ι).hom := by
  have : NatTrans.IsMonoidal (Functor.associator F G H).inv := by
    refine ⟨?_, fun x y => ?_⟩ <;>
      simp [Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.comp_μ]
  refine ⟨?_, fun x y => ?_⟩
  · exact (NatTrans.IsMonoidal.unit (τ := (Functor.associator F G H).inv ≫ ι.hom))
  · exact (NatTrans.IsMonoidal.tensor (τ := (Functor.associator F G H).inv ≫ ι.hom) x y)

/-- A triple product bracketed to the right is also bracketed to the left, by an associated
product. -/
theorem exists_isAssociatedProduct {C₁ C₂ C₃ E₁₂ E₂₃ W : TensCat k}
    (T₁₂ : TensCat.Product C₁ C₂ E₁₂) (T₂₃ : TensCat.Product C₂ C₃ E₂₃)
    (T : TensCat.Product C₁ E₂₃ W) :
    ∃ T' : TensCat.Product E₁₂ C₃ W,
      IsAssociatedProduct T₁₂.functor T₂₃.functor T.functor T'.functor := by
  obtain ⟨P, ⟨T''⟩⟩ := exists_tensProduct E₁₂ C₃
  obtain ⟨Φ, _, _, ι, hΦ, hι⟩ := exists_associator T₁₂ T₂₃ T T''
  have := isMonoidal_reassociate (T₁₂.functor.prod (𝟭 C₃.carrier)) T''.functor Φ ι
  exact ⟨{ functor := T''.functor ⋙ Φ
           monoidal := inferInstance
           isDeligneKellyProduct := isDeligneKellyProduct_comp T'' Φ hΦ },
    isAssociatedProduct_of_iso _ _ _ _ ((Functor.associator _ _ _).symm ≪≫ ι)⟩

/-- A triple product of braided tensor categories bracketed to the right is also bracketed to
the left, by an associated product. -/
theorem exists_brIsAssociatedProduct {A₁ A₂ A₃ E₁₂ E₂₃ W : BrTensCat k}
    (T₁₂ : BrTensCat.Product A₁ A₂ E₁₂) (T₂₃ : BrTensCat.Product A₂ A₃ E₂₃)
    (T : BrTensCat.Product A₁ E₂₃ W) :
    ∃ T' : BrTensCat.Product E₁₂ A₃ W,
      IsAssociatedProduct T₁₂.functor T₂₃.functor T.functor T'.functor := by
  obtain ⟨P, ⟨T''⟩⟩ := exists_brProduct E₁₂ A₃
  obtain ⟨Φ, hm, _, ι, hΦ, hι⟩ := exists_associator (brProductTens T₁₂) (brProductTens T₂₃)
    (brProductTens T) (brProductTens T'')
  let G : P.carrier ⥤ W.carrier := Φ
  let _ : G.Monoidal := hm
  let box : (A₁.carrier × A₂.carrier) × A₃.carrier ⥤ P.carrier :=
    T₁₂.functor.prod (𝟭 A₃.carrier) ⋙ T''.functor
  let F : (A₁.carrier × A₂.carrier) × A₃.carrier ⥤ W.carrier :=
    prod.associator A₁.carrier A₂.carrier A₃.carrier ⋙
      (𝟭 A₁.carrier).prod T₂₃.functor ⋙ T.functor
  let ι' : box ⋙ G ≅ F := ι
  have hι' : NatTrans.IsMonoidal ι'.hom := hι
  let c : ∀ x y : (A₁.carrier × A₂.carrier) × A₃.carrier, x ⊗ y ⟶ y ⊗ x := fun x y =>
    Prod.mkHom (Prod.mkHom (β_ x.1.1 y.1.1).hom (β_ x.1.2 y.1.2).hom) (β_ x.2 y.2).hom
  have hbox : ∀ x y,
      μ box x y ≫ box.map (c x y) = (β_ (box.obj x) (box.obj y)).hom ≫ μ box y x := fun x y => by
    rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ]
    change (μ T''.functor (T₁₂.functor.obj x.1, x.2) (T₁₂.functor.obj y.1, y.2) ≫
        T''.functor.map (Prod.mkHom (μ T₁₂.functor x.1 y.1) (𝟙 (x.2 ⊗ y.2)))) ≫
        T''.functor.map (Prod.mkHom
          (T₁₂.functor.map (Prod.mkHom (β_ x.1.1 y.1.1).hom (β_ x.1.2 y.1.2).hom))
          (β_ x.2 y.2).hom) =
      (β_ (T''.functor.obj (T₁₂.functor.obj x.1, x.2))
          (T''.functor.obj (T₁₂.functor.obj y.1, y.2))).hom ≫
        μ T''.functor (T₁₂.functor.obj y.1, y.2) (T₁₂.functor.obj x.1, x.2) ≫
          T''.functor.map (Prod.mkHom (μ T₁₂.functor y.1 x.1) (𝟙 (y.2 ⊗ x.2)))
    rw [← reassoc_of% (T''.isProdBraided (T₁₂.functor.obj x.1) (T₁₂.functor.obj y.1) x.2 y.2),
      Category.assoc, ← Functor.map_comp, ← Functor.map_comp, CategoryTheory.prod_comp,
      CategoryTheory.prod_comp, Category.id_comp, Category.comp_id]
    have hi : μ T₁₂.functor x.1 y.1 ≫
          T₁₂.functor.map (Prod.mkHom (β_ x.1.1 y.1.1).hom (β_ x.1.2 y.1.2).hom) =
        (β_ (T₁₂.functor.obj x.1) (T₁₂.functor.obj y.1)).hom ≫ μ T₁₂.functor y.1 x.1 :=
      T₁₂.isProdBraided x.1.1 y.1.1 x.1.2 y.1.2
    rw [hi]
  have hF : ∀ x y, μ F x y ≫ F.map (c x y) = (β_ (F.obj x) (F.obj y)).hom ≫ μ F y x :=
    fun x y => by
    rw [_root_.TensorCat.μ_prodAssociator_comp, _root_.TensorCat.μ_prodAssociator_comp,
      Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ]
    change (μ T.functor (x.1.1, T₂₃.functor.obj (x.1.2, x.2)) (y.1.1, T₂₃.functor.obj (y.1.2, y.2))
        ≫ T.functor.map (Prod.mkHom (𝟙 (x.1.1 ⊗ y.1.1))
          (μ T₂₃.functor (x.1.2, x.2) (y.1.2, y.2)))) ≫
        T.functor.map (Prod.mkHom (β_ x.1.1 y.1.1).hom
          (T₂₃.functor.map (Prod.mkHom (β_ x.1.2 y.1.2).hom (β_ x.2 y.2).hom))) =
      (β_ (T.functor.obj (x.1.1, T₂₃.functor.obj (x.1.2, x.2)))
          (T.functor.obj (y.1.1, T₂₃.functor.obj (y.1.2, y.2)))).hom ≫
        μ T.functor (y.1.1, T₂₃.functor.obj (y.1.2, y.2)) (x.1.1, T₂₃.functor.obj (x.1.2, x.2)) ≫
          T.functor.map (Prod.mkHom (𝟙 (y.1.1 ⊗ x.1.1))
            (μ T₂₃.functor (y.1.2, y.2) (x.1.2, x.2)))
    rw [← reassoc_of% (T.isProdBraided x.1.1 y.1.1 (T₂₃.functor.obj (x.1.2, x.2))
        (T₂₃.functor.obj (y.1.2, y.2))), Category.assoc, ← Functor.map_comp,
      ← Functor.map_comp, CategoryTheory.prod_comp, CategoryTheory.prod_comp, Category.id_comp,
      Category.comp_id]
    have hi : μ T₂₃.functor (x.1.2, x.2) (y.1.2, y.2) ≫
          T₂₃.functor.map (Prod.mkHom (β_ x.1.2 y.1.2).hom (β_ x.2 y.2).hom) =
        (β_ (T₂₃.functor.obj (x.1.2, x.2)) (T₂₃.functor.obj (y.1.2, y.2))).hom ≫
          μ T₂₃.functor (y.1.2, y.2) (x.1.2, x.2) := T₂₃.isProdBraided x.1.2 y.1.2 x.2 y.2
    rw [hi]
  have hθ : ∀ x y, μ G (box.obj x) (box.obj y) ≫ G.map (μ box x y) ≫ ι'.hom.app (x ⊗ y) =
      (ι'.hom.app x ⊗ₘ ι'.hom.app y) ≫ μ F x y := fun x y =>
    (Category.assoc _ _ _).symm.trans (hι'.tensor x y)
  have base : ∀ x y, μ G (box.obj x) (box.obj y) ≫ G.map (β_ (box.obj x) (box.obj y)).hom =
      (β_ (G.obj (box.obj x)) (G.obj (box.obj y))).hom ≫ μ G (box.obj y) (box.obj x) :=
    fun x y => by
    rw [← cancel_mono (G.map (μ box y x) ≫ ι'.hom.app (y ⊗ x))]
    simp only [Category.assoc]
    rw [← G.map_comp_assoc, ← hbox, G.map_comp_assoc, hθ,
      ← BraidedCategory.braiding_naturality_assoc, ← hF,
      show G.map (box.map (c x y)) ≫ ι'.hom.app (y ⊗ x) = ι'.hom.app (x ⊗ y) ≫ F.map (c x y) from
        ι'.hom.naturality (c x y), reassoc_of% hθ]
  have hS : Canon.ExtendsAlong box (fun _ _ _ => False)
      (fun G : P.carrier ⥤ W.carrier => PrTensor.IsCocontinuousLinear k G) :=
    extendsAlong_of_isCocontDense (E := W.toTensCat)
      (isCocontDense_prod_left (brProductTens T₁₂).isDeligneKellyProduct
        (brProductTens T'').isDeligneKellyProduct)
  have hbr : ∀ p q, μ G p q ≫ G.map (β_ p q).hom = (β_ (G.obj p) (G.obj q)).hom ≫ μ G q p :=
    map_braiding_of_extendsAlong hS hΦ base
  have := isMonoidal_reassociate (T₁₂.functor.prod (𝟭 A₃.carrier)) T''.functor G ι'
  exact ⟨{ functor := T''.functor ⋙ G
           monoidal := inferInstance
           isProdBraided := fun X X' Y Y' => by
             rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ]
             change (μ G _ _ ≫ G.map (μ T''.functor (X, Y) (X', Y'))) ≫
                 G.map (T''.functor.map (Prod.mkHom (β_ X X').hom (β_ Y Y').hom)) =
               (β_ (G.obj _) (G.obj _)).hom ≫ μ G _ _ ≫ G.map (μ T''.functor (X', Y') (X, Y))
             rw [Category.assoc, ← G.map_comp, T''.isProdBraided X X' Y Y', G.map_comp,
               reassoc_of% hbr]
           isDeligneKellyProduct := isDeligneKellyProduct_comp (brProductTens T'') Φ hΦ },
    isAssociatedProduct_of_iso T₁₂.functor T₂₃.functor T.functor (T''.functor ⋙ G)
      ((Functor.associator _ _ _).symm ≪≫ ι')⟩

end Associated

end BraidedDualizability
