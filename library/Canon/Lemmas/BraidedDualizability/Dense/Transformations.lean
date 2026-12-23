/-
Transformations of functors of one, two and three variables on cocontinuously dense generators.
-/
import Canon.Lemmas.BraidedDualizability.Dense.Basic
import Canon.Lemmas.PrTensor.Tensor
import Canon.PrTensor.Cells
import Mathlib.CategoryTheory.Functor.Trifunctor

/-!
# Dense functors for cocontinuous linear functors

* `BraidedDualizability.TensDual.IsCocontDense.natTrans_ext`, `exists_natTrans`,
  `exists_natIso`, and their forms with indices 2 and 3 for functors of two and three variables.
* `BraidedDualizability.TensDual.isCocontDense_id`, `isCocontDense_product`,
  `IsCocontDense.product`, `IsCocontDense.of_iso`: the
  identity, a Deligne–Kelly product, two dense functors followed by such a product (so nested
  products), and functors isomorphic to dense functors are dense.
* `BraidedDualizability.TensDual.IsCocontinuousTrilinear`, with
  `isCocontinuousTrilinear_bifunctorComp₁₂` and `isCocontinuousTrilinear_bifunctorComp₂₃`.
-/

universe u v₁ u₁ v₂ u₂ v₃ u₃

open CategoryTheory CategoryTheory.Limits PrTensor

namespace BraidedDualizability.TensDual

variable (k : Type u) [Field k]

/-- A functor of three variables is cocontinuous trilinear when it is cocontinuous linear in
each variable. -/
def IsCocontinuousTrilinear {P₁ P₂ P₃ L : Type (u + 1)} [Category.{u} P₁] [Preadditive P₁]
    [Linear k P₁] [Category.{u} P₂] [Preadditive P₂] [Linear k P₂] [Category.{u} P₃]
    [Preadditive P₃] [Linear k P₃] [Category.{u} L] [Preadditive L] [Linear k L]
    (F : P₁ ⥤ P₂ ⥤ P₃ ⥤ L) : Prop :=
  (∀ p₁, IsCocontinuousBilinear k (F.obj p₁)) ∧
    ∀ p₂ p₃, IsCocontinuousLinear k ((F.flip.obj p₂).flip.obj p₃)

variable {k}
variable {X₁ : Type u₁} [Category.{v₁} X₁] {X₂ : Type u₂} [Category.{v₂} X₂]
variable {X₃ : Type u₃} [Category.{v₃} X₃]
variable {P₁ : Type (u + 1)} [Category.{u} P₁] [Preadditive P₁] [Linear k P₁]
variable {P₂ : Type (u + 1)} [Category.{u} P₂] [Preadditive P₂] [Linear k P₂]
variable {P₃ : Type (u + 1)} [Category.{u} P₃] [Preadditive P₃] [Linear k P₃]
variable {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]
  [IsLocallyPresentable.{u} L]
variable {U₁ : X₁ ⥤ P₁} {U₂ : X₂ ⥤ P₂} {U₃ : X₃ ⥤ P₃}

/-- The identity functor is dense. -/
theorem isCocontDense_id : IsCocontDense k (𝟭 P₁) := by
  intro L _ _ _ _ F G _ _
  refine ⟨fun γ γ' h => ?_, fun τ => ?_⟩
  · ext p
    exact congrArg (fun t => t.app p) h
  · exact ⟨{ app := τ.app, naturality := fun _ _ f => τ.naturality f }, rfl⟩

namespace IsCocontDense

/-- Natural transformations of cocontinuous linear functors are determined on the objects in
the image of a dense functor. -/
theorem natTrans_ext (hU : IsCocontDense k U₁) {F G : P₁ ⥤ L} (hF : IsCocontinuousLinear k F)
    (hG : IsCocontinuousLinear k G) {γ γ' : F ⟶ G}
    (h : ∀ x, γ.app (U₁.obj x) = γ'.app (U₁.obj x)) : γ = γ' :=
  (hU L F G hF hG).1 (NatTrans.ext (funext h))

/-- A family of morphisms at the objects in the image of a dense functor, natural in these,
is the family of components of a natural transformation. -/
theorem exists_natTrans (hU : IsCocontDense k U₁) {F G : P₁ ⥤ L} (hF : IsCocontinuousLinear k F)
    (hG : IsCocontinuousLinear k G) (θ : ∀ x, F.obj (U₁.obj x) ⟶ G.obj (U₁.obj x))
    (hθ : ∀ {x y : X₁} (f : x ⟶ y), F.map (U₁.map f) ≫ θ y = θ x ≫ G.map (U₁.map f)) :
    ∃ γ : F ⟶ G, ∀ x, γ.app (U₁.obj x) = θ x := by
  obtain ⟨γ, hγ⟩ := (hU L F G hF hG).2 { app := θ, naturality := fun _ _ f => hθ f }
  exact ⟨γ, fun x => congrArg (fun t => t.app x) hγ⟩

/-- A natural family of isomorphisms at the objects in the image of a dense functor is the
family of components of a natural isomorphism. -/
theorem exists_natIso (hU : IsCocontDense k U₁) {F G : P₁ ⥤ L} (hF : IsCocontinuousLinear k F)
    (hG : IsCocontinuousLinear k G) (θ : ∀ x, F.obj (U₁.obj x) ≅ G.obj (U₁.obj x))
    (hθ : ∀ {x y : X₁} (f : x ⟶ y),
      F.map (U₁.map f) ≫ (θ y).hom = (θ x).hom ≫ G.map (U₁.map f)) :
    ∃ γ : F ≅ G, ∀ x, γ.hom.app (U₁.obj x) = (θ x).hom := by
  obtain ⟨γ, hγ⟩ := hU.exists_natTrans hF hG (fun x => (θ x).hom) hθ
  obtain ⟨δ, hδ⟩ := hU.exists_natTrans hG hF (fun x => (θ x).inv)
    (fun f => by rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, hθ])
  exact ⟨⟨γ, δ, hU.natTrans_ext hF hF fun x => by simp [hγ, hδ],
    hU.natTrans_ext hG hG fun x => by simp [hγ, hδ]⟩, hγ⟩

/-- Natural transformations of two variables are determined on the pairs of objects in the
images of two dense functors. -/
theorem natTrans_ext₂ (hU₁ : IsCocontDense k U₁) (hU₂ : IsCocontDense k U₂) {F G : P₁ ⥤ P₂ ⥤ L}
    (hF : IsCocontinuousBilinear k F) (hG : IsCocontinuousBilinear k G) {γ γ' : F ⟶ G}
    (h : ∀ x₁ x₂, (γ.app (U₁.obj x₁)).app (U₂.obj x₂) = (γ'.app (U₁.obj x₁)).app (U₂.obj x₂)) :
    γ = γ' := by
  ext p₁ p₂
  have h1 : ((flipFunctor P₁ P₂ L).map γ).app p₂ = ((flipFunctor P₁ P₂ L).map γ').app p₂ :=
    hU₁.natTrans_ext (hF.2 p₂) (hG.2 p₂) fun x₁ =>
      congrArg (fun t => t.app p₂) (hU₂.natTrans_ext (hF.1 _) (hG.1 _) (h x₁))
  exact congrArg (fun t => t.app p₁) h1

/-- Morphisms at the pairs of objects in the images of two dense functors, natural in each,
are the components of a natural transformation of functors of two variables. -/
theorem exists_natTrans₂ (hU₁ : IsCocontDense k U₁) (hU₂ : IsCocontDense k U₂) {F G : P₁ ⥤ P₂ ⥤ L}
    (hF : IsCocontinuousBilinear k F) (hG : IsCocontinuousBilinear k G)
    (θ : ∀ x₁ x₂, (F.obj (U₁.obj x₁)).obj (U₂.obj x₂) ⟶ (G.obj (U₁.obj x₁)).obj (U₂.obj x₂))
    (hθ₁ : ∀ {x₁ y₁ : X₁} (f : x₁ ⟶ y₁) (x₂ : X₂),
      (F.map (U₁.map f)).app (U₂.obj x₂) ≫ θ y₁ x₂ =
        θ x₁ x₂ ≫ (G.map (U₁.map f)).app (U₂.obj x₂))
    (hθ₂ : ∀ (x₁ : X₁) {x₂ y₂ : X₂} (g : x₂ ⟶ y₂),
      (F.obj (U₁.obj x₁)).map (U₂.map g) ≫ θ x₁ y₂ =
        θ x₁ x₂ ≫ (G.obj (U₁.obj x₁)).map (U₂.map g)) :
    ∃ γ : F ⟶ G, ∀ x₁ x₂, (γ.app (U₁.obj x₁)).app (U₂.obj x₂) = θ x₁ x₂ := by
  choose γ₁ hγ₁ using fun x₁ => hU₂.exists_natTrans (hF.1 _) (hG.1 _) (θ x₁) (hθ₂ x₁)
  have hγ₁nat : ∀ {x₁ y₁ : X₁} (f : x₁ ⟶ y₁),
      F.map (U₁.map f) ≫ γ₁ y₁ = γ₁ x₁ ≫ G.map (U₁.map f) := by
    intro x₁ y₁ f
    refine hU₂.natTrans_ext (hF.1 _) (hG.1 _) fun x₂ => ?_
    rw [NatTrans.comp_app, NatTrans.comp_app, hγ₁, hγ₁]
    exact hθ₁ f x₂
  choose γ₂ hγ₂ using fun p₂ => hU₁.exists_natTrans (hF.2 p₂) (hG.2 p₂)
    (fun x₁ => (γ₁ x₁).app p₂) (fun f => congrArg (fun t => t.app p₂) (hγ₁nat f))
  have hγ₂nat : ∀ {p₂ q₂ : P₂} (g : p₂ ⟶ q₂), F.flip.map g ≫ γ₂ q₂ = γ₂ p₂ ≫ G.flip.map g := by
    intro p₂ q₂ g
    refine hU₁.natTrans_ext (hF.2 _) (hG.2 _) fun x₁ => ?_
    rw [NatTrans.comp_app, NatTrans.comp_app, hγ₂, hγ₂]
    exact (γ₁ x₁).naturality g
  refine ⟨{ app := fun p₁ =>
              { app := fun p₂ => (γ₂ p₂).app p₁
                naturality := fun p₂ q₂ g => congrArg (fun t => t.app p₁) (hγ₂nat g) }
            naturality := fun p₁ q₁ f => by
              ext p₂
              exact (γ₂ p₂).naturality f }, fun x₁ x₂ => ?_⟩
  change (γ₂ (U₂.obj x₂)).app (U₁.obj x₁) = θ x₁ x₂
  rw [hγ₂, hγ₁]

/-- Isomorphisms at the pairs of objects in the images of two dense functors, natural in
each, are the components of a natural isomorphism of functors of two variables. -/
theorem exists_natIso₂ (hU₁ : IsCocontDense k U₁) (hU₂ : IsCocontDense k U₂) {F G : P₁ ⥤ P₂ ⥤ L}
    (hF : IsCocontinuousBilinear k F) (hG : IsCocontinuousBilinear k G)
    (θ : ∀ x₁ x₂, (F.obj (U₁.obj x₁)).obj (U₂.obj x₂) ≅ (G.obj (U₁.obj x₁)).obj (U₂.obj x₂))
    (hθ₁ : ∀ {x₁ y₁ : X₁} (f : x₁ ⟶ y₁) (x₂ : X₂),
      (F.map (U₁.map f)).app (U₂.obj x₂) ≫ (θ y₁ x₂).hom =
        (θ x₁ x₂).hom ≫ (G.map (U₁.map f)).app (U₂.obj x₂))
    (hθ₂ : ∀ (x₁ : X₁) {x₂ y₂ : X₂} (g : x₂ ⟶ y₂),
      (F.obj (U₁.obj x₁)).map (U₂.map g) ≫ (θ x₁ y₂).hom =
        (θ x₁ x₂).hom ≫ (G.obj (U₁.obj x₁)).map (U₂.map g)) :
    ∃ γ : F ≅ G, ∀ x₁ x₂, (γ.hom.app (U₁.obj x₁)).app (U₂.obj x₂) = (θ x₁ x₂).hom := by
  obtain ⟨γ, hγ⟩ := hU₁.exists_natTrans₂ hU₂ hF hG (fun x₁ x₂ => (θ x₁ x₂).hom) hθ₁ hθ₂
  obtain ⟨δ, hδ⟩ := hU₁.exists_natTrans₂ hU₂ hG hF (fun x₁ x₂ => (θ x₁ x₂).inv)
    (fun f x₂ => by rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, hθ₁])
    (fun x₁ _ _ g => by rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, hθ₂])
  exact ⟨⟨γ, δ, hU₁.natTrans_ext₂ hU₂ hF hF fun x₁ x₂ => by simp [hγ, hδ],
    hU₁.natTrans_ext₂ hU₂ hG hG fun x₁ x₂ => by simp [hγ, hδ]⟩, hγ⟩

/-- Natural transformations of three variables are determined on the triples of objects in
the images of three dense functors. -/
theorem natTrans_ext₃ (hU₁ : IsCocontDense k U₁) (hU₂ : IsCocontDense k U₂)
    (hU₃ : IsCocontDense k U₃)
    {F G : P₁ ⥤ P₂ ⥤ P₃ ⥤ L} (hF : IsCocontinuousTrilinear k F)
    (hG : IsCocontinuousTrilinear k G) {γ γ' : F ⟶ G}
    (h : ∀ x₁ x₂ x₃, ((γ.app (U₁.obj x₁)).app (U₂.obj x₂)).app (U₃.obj x₃) =
      ((γ'.app (U₁.obj x₁)).app (U₂.obj x₂)).app (U₃.obj x₃)) : γ = γ' := by
  ext p₁ p₂ p₃
  let τ : (F ⟶ G) → ((F.flip.obj p₂).flip.obj p₃ ⟶ (G.flip.obj p₂).flip.obj p₃) := fun δ =>
    { app := fun q₁ => ((δ.app q₁).app p₂).app p₃
      naturality := fun q₁ r₁ f => congrArg (fun t => (t.app p₂).app p₃) (δ.naturality f) }
  have h1 : τ γ = τ γ' := hU₁.natTrans_ext (hF.2 p₂ p₃) (hG.2 p₂ p₃) fun x₁ =>
    congrArg (fun t => (t.app p₂).app p₃) (hU₂.natTrans_ext₂ hU₃ (hF.1 _) (hG.1 _) (h x₁))
  exact congrArg (fun t => t.app p₁) h1

/-- Morphisms at the triples of objects in the images of three dense functors, natural in
each, are the components of a natural transformation of functors of three variables. -/
theorem exists_natTrans₃ (hU₁ : IsCocontDense k U₁) (hU₂ : IsCocontDense k U₂)
    (hU₃ : IsCocontDense k U₃)
    {F G : P₁ ⥤ P₂ ⥤ P₃ ⥤ L} (hF : IsCocontinuousTrilinear k F)
    (hG : IsCocontinuousTrilinear k G)
    (θ : ∀ x₁ x₂ x₃, ((F.obj (U₁.obj x₁)).obj (U₂.obj x₂)).obj (U₃.obj x₃) ⟶
      ((G.obj (U₁.obj x₁)).obj (U₂.obj x₂)).obj (U₃.obj x₃))
    (hθ₁ : ∀ {x₁ y₁ : X₁} (f : x₁ ⟶ y₁) (x₂ : X₂) (x₃ : X₃),
      ((F.map (U₁.map f)).app (U₂.obj x₂)).app (U₃.obj x₃) ≫ θ y₁ x₂ x₃ =
        θ x₁ x₂ x₃ ≫ ((G.map (U₁.map f)).app (U₂.obj x₂)).app (U₃.obj x₃))
    (hθ₂ : ∀ (x₁ : X₁) {x₂ y₂ : X₂} (g : x₂ ⟶ y₂) (x₃ : X₃),
      ((F.obj (U₁.obj x₁)).map (U₂.map g)).app (U₃.obj x₃) ≫ θ x₁ y₂ x₃ =
        θ x₁ x₂ x₃ ≫ ((G.obj (U₁.obj x₁)).map (U₂.map g)).app (U₃.obj x₃))
    (hθ₃ : ∀ (x₁ : X₁) (x₂ : X₂) {x₃ y₃ : X₃} (h : x₃ ⟶ y₃),
      ((F.obj (U₁.obj x₁)).obj (U₂.obj x₂)).map (U₃.map h) ≫ θ x₁ x₂ y₃ =
        θ x₁ x₂ x₃ ≫ ((G.obj (U₁.obj x₁)).obj (U₂.obj x₂)).map (U₃.map h)) :
    ∃ γ : F ⟶ G, ∀ x₁ x₂ x₃,
      ((γ.app (U₁.obj x₁)).app (U₂.obj x₂)).app (U₃.obj x₃) = θ x₁ x₂ x₃ := by
  choose γ₁ hγ₁ using fun x₁ =>
    hU₂.exists_natTrans₂ hU₃ (hF.1 _) (hG.1 _) (θ x₁) (hθ₂ x₁) (hθ₃ x₁)
  have hγ₁nat : ∀ {x₁ y₁ : X₁} (f : x₁ ⟶ y₁),
      F.map (U₁.map f) ≫ γ₁ y₁ = γ₁ x₁ ≫ G.map (U₁.map f) := by
    intro x₁ y₁ f
    refine hU₂.natTrans_ext₂ hU₃ (hF.1 _) (hG.1 _) fun x₂ x₃ => ?_
    rw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app, hγ₁, hγ₁]
    exact hθ₁ f x₂ x₃
  choose γ₂ hγ₂ using fun p₂ p₃ => hU₁.exists_natTrans (hF.2 p₂ p₃) (hG.2 p₂ p₃)
    (fun x₁ => ((γ₁ x₁).app p₂).app p₃)
    (fun f => congrArg (fun t => (t.app p₂).app p₃) (hγ₁nat f))
  have hnat₂ : ∀ (p₁ : P₁) {p₂ q₂ : P₂} (g : p₂ ⟶ q₂) (p₃ : P₃),
      ((F.obj p₁).map g).app p₃ ≫ (γ₂ q₂ p₃).app p₁ =
        (γ₂ p₂ p₃).app p₁ ≫ ((G.obj p₁).map g).app p₃ := by
    intro p₁ p₂ q₂ g p₃
    let a : (F.flip.obj p₂).flip.obj p₃ ⟶ (F.flip.obj q₂).flip.obj p₃ :=
      ((flipFunctor _ _ _).map (F.flip.map g)).app p₃
    let b : (G.flip.obj p₂).flip.obj p₃ ⟶ (G.flip.obj q₂).flip.obj p₃ :=
      ((flipFunctor _ _ _).map (G.flip.map g)).app p₃
    have e : a ≫ γ₂ q₂ p₃ = γ₂ p₂ p₃ ≫ b :=
      hU₁.natTrans_ext (hF.2 p₂ p₃) (hG.2 q₂ p₃) fun x₁ => by
        rw [NatTrans.comp_app, NatTrans.comp_app, hγ₂, hγ₂]
        exact congrArg (fun t => t.app p₃) ((γ₁ x₁).naturality g)
    exact congrArg (fun t => t.app p₁) e
  have hnat₃ : ∀ (p₁ : P₁) (p₂ : P₂) {p₃ q₃ : P₃} (h : p₃ ⟶ q₃),
      ((F.obj p₁).obj p₂).map h ≫ (γ₂ p₂ q₃).app p₁ =
        (γ₂ p₂ p₃).app p₁ ≫ ((G.obj p₁).obj p₂).map h := by
    intro p₁ p₂ p₃ q₃ h
    have e : (F.flip.obj p₂).flip.map h ≫ γ₂ p₂ q₃ = γ₂ p₂ p₃ ≫ (G.flip.obj p₂).flip.map h :=
      hU₁.natTrans_ext (hF.2 p₂ p₃) (hG.2 p₂ q₃) fun x₁ => by
        rw [NatTrans.comp_app, NatTrans.comp_app, hγ₂, hγ₂]
        exact ((γ₁ x₁).app p₂).naturality h
    exact congrArg (fun t => t.app p₁) e
  refine ⟨{ app := fun p₁ =>
              { app := fun p₂ =>
                  { app := fun p₃ => (γ₂ p₂ p₃).app p₁
                    naturality := fun p₃ q₃ h => hnat₃ p₁ p₂ h }
                naturality := fun p₂ q₂ g => by
                  ext p₃
                  exact hnat₂ p₁ g p₃ }
            naturality := fun p₁ q₁ f => by
              ext p₂ p₃
              exact (γ₂ p₂ p₃).naturality f }, fun x₁ x₂ x₃ => ?_⟩
  change (γ₂ (U₂.obj x₂) (U₃.obj x₃)).app (U₁.obj x₁) = θ x₁ x₂ x₃
  rw [hγ₂, hγ₁]

/-- Isomorphisms at the triples of objects in the images of three dense functors, natural in
each, are the components of a natural isomorphism of functors of three variables. -/
theorem exists_natIso₃ (hU₁ : IsCocontDense k U₁) (hU₂ : IsCocontDense k U₂)
    (hU₃ : IsCocontDense k U₃)
    {F G : P₁ ⥤ P₂ ⥤ P₃ ⥤ L} (hF : IsCocontinuousTrilinear k F)
    (hG : IsCocontinuousTrilinear k G)
    (θ : ∀ x₁ x₂ x₃, ((F.obj (U₁.obj x₁)).obj (U₂.obj x₂)).obj (U₃.obj x₃) ≅
      ((G.obj (U₁.obj x₁)).obj (U₂.obj x₂)).obj (U₃.obj x₃))
    (hθ₁ : ∀ {x₁ y₁ : X₁} (f : x₁ ⟶ y₁) (x₂ : X₂) (x₃ : X₃),
      ((F.map (U₁.map f)).app (U₂.obj x₂)).app (U₃.obj x₃) ≫ (θ y₁ x₂ x₃).hom =
        (θ x₁ x₂ x₃).hom ≫ ((G.map (U₁.map f)).app (U₂.obj x₂)).app (U₃.obj x₃))
    (hθ₂ : ∀ (x₁ : X₁) {x₂ y₂ : X₂} (g : x₂ ⟶ y₂) (x₃ : X₃),
      ((F.obj (U₁.obj x₁)).map (U₂.map g)).app (U₃.obj x₃) ≫ (θ x₁ y₂ x₃).hom =
        (θ x₁ x₂ x₃).hom ≫ ((G.obj (U₁.obj x₁)).map (U₂.map g)).app (U₃.obj x₃))
    (hθ₃ : ∀ (x₁ : X₁) (x₂ : X₂) {x₃ y₃ : X₃} (h : x₃ ⟶ y₃),
      ((F.obj (U₁.obj x₁)).obj (U₂.obj x₂)).map (U₃.map h) ≫ (θ x₁ x₂ y₃).hom =
        (θ x₁ x₂ x₃).hom ≫ ((G.obj (U₁.obj x₁)).obj (U₂.obj x₂)).map (U₃.map h)) :
    ∃ γ : F ≅ G, ∀ x₁ x₂ x₃,
      ((γ.hom.app (U₁.obj x₁)).app (U₂.obj x₂)).app (U₃.obj x₃) = (θ x₁ x₂ x₃).hom := by
  obtain ⟨γ, hγ⟩ := hU₁.exists_natTrans₃ hU₂ hU₃ hF hG (fun x₁ x₂ x₃ => (θ x₁ x₂ x₃).hom)
    hθ₁ hθ₂ hθ₃
  obtain ⟨δ, hδ⟩ := hU₁.exists_natTrans₃ hU₂ hU₃ hG hF (fun x₁ x₂ x₃ => (θ x₁ x₂ x₃).inv)
    (fun f x₂ x₃ => by rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, hθ₁])
    (fun x₁ _ _ g x₃ => by rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, hθ₂])
    (fun x₁ x₂ _ _ h => by rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, hθ₃])
  exact ⟨⟨γ, δ, hU₁.natTrans_ext₃ hU₂ hU₃ hF hF fun x₁ x₂ x₃ => by simp [hγ, hδ],
    hU₁.natTrans_ext₃ hU₂ hU₃ hG hG fun x₁ x₂ x₃ => by simp [hγ, hδ]⟩, hγ⟩

end IsCocontDense

variable {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]

omit [IsLocallyPresentable.{u} L] in
/-- The functor `(p₁, p₂, p₃) ↦ G (F (p₁, p₂), p₃)` is cocontinuous trilinear when `F` and `G`
are cocontinuous bilinear. -/
theorem isCocontinuousTrilinear_bifunctorComp₁₂ {P₁₂ : Type (u + 1)} [Category.{u} P₁₂]
    [Preadditive P₁₂] [Linear k P₁₂] {F : P₁ ⥤ P₂ ⥤ P₁₂} {G : P₁₂ ⥤ P₃ ⥤ L}
    (hF : IsCocontinuousBilinear k F) (hG : IsCocontinuousBilinear k G) :
    IsCocontinuousTrilinear k (bifunctorComp₁₂ F G) := by
  refine ⟨fun p₁ => ⟨fun p₂ => ?_, fun p₃ => ?_⟩, fun p₂ p₃ => ?_⟩
  · exact (hG.1 ((F.obj p₁).obj p₂)).of_iso (NatIso.ofComponents (fun _ => Iso.refl _)
      (fun f => (Category.comp_id _).trans (Category.id_comp _).symm))
  · exact ((hF.1 p₁).comp k (hG.2 p₃)).of_iso (NatIso.ofComponents (fun _ => Iso.refl _)
      (fun f => (Category.comp_id _).trans (Category.id_comp _).symm))
  · exact ((hF.2 p₂).comp k (hG.2 p₃)).of_iso (NatIso.ofComponents (fun _ => Iso.refl _)
      (fun f => (Category.comp_id _).trans (Category.id_comp _).symm))

omit [IsLocallyPresentable.{u} L] in
/-- The functor `(p₁, p₂, p₃) ↦ F (p₁, G (p₂, p₃))` is cocontinuous trilinear when `F` and `G`
are cocontinuous bilinear. -/
theorem isCocontinuousTrilinear_bifunctorComp₂₃ {P₂₃ : Type (u + 1)} [Category.{u} P₂₃]
    [Preadditive P₂₃] [Linear k P₂₃] {F : P₁ ⥤ P₂₃ ⥤ L} {G : P₂ ⥤ P₃ ⥤ P₂₃}
    (hF : IsCocontinuousBilinear k F) (hG : IsCocontinuousBilinear k G) :
    IsCocontinuousTrilinear k (bifunctorComp₂₃ F G) := by
  refine ⟨fun p₁ => ⟨fun p₂ => ?_, fun p₃ => ?_⟩, fun p₂ p₃ => ?_⟩
  · exact ((hG.1 p₂).comp k (hF.1 p₁)).of_iso (NatIso.ofComponents (fun _ => Iso.refl _)
      (fun f => (Category.comp_id _).trans (Category.id_comp _).symm))
  · exact ((hG.2 p₃).comp k (hF.1 p₁)).of_iso (NatIso.ofComponents (fun _ => Iso.refl _)
      (fun f => (Category.comp_id _).trans (Category.id_comp _).symm))
  · exact (hF.2 ((G.obj p₂).obj p₃)).of_iso (NatIso.ofComponents (fun _ => Iso.refl _)
      (fun f => (Category.comp_id _).trans (Category.id_comp _).symm))

omit [IsLocallyPresentable.{u} L] in
/-- A cocontinuous bilinear functor followed by a cocontinuous linear functor is cocontinuous
bilinear. -/
theorem isCocontinuousBilinear_comp {T : P₁ ⥤ P₂ ⥤ Q} (hT : IsCocontinuousBilinear k T)
    {H : Q ⥤ L} (hH : IsCocontinuousLinear k H) :
    IsCocontinuousBilinear k (T ⋙ (Functor.whiskeringRight P₂ Q L).obj H) :=
  ((postcompBilinear k L T hT).obj ⟨H, hH⟩).property

/-- Two dense functors followed by a Deligne–Kelly product give a dense functor on pairs. -/
theorem IsCocontDense.product (hU₁ : IsCocontDense k U₁) (hU₂ : IsCocontDense k U₂)
    {T : P₁ ⥤ P₂ ⥤ Q}
    (hT : IsDeligneKellyProduct k T) : IsCocontDense k (U₁.prod U₂ ⋙ Functor.uncurry.obj T) := by
  intro L _ _ _ _ F G hF hG
  have bF := isCocontinuousBilinear_comp hT.isCocontinuousBilinear hF
  have bG := isCocontinuousBilinear_comp hT.isCocontinuousBilinear hG
  refine ⟨fun γ γ' h => hT.natTrans_ext hF hG fun p₁ p₂ => ?_, fun τ => ?_⟩
  · have h2 := hU₁.natTrans_ext₂ hU₂ bF bG
      (γ := Functor.whiskerLeft T ((Functor.whiskeringRight P₂ Q L).map γ))
      (γ' := Functor.whiskerLeft T ((Functor.whiskeringRight P₂ Q L).map γ'))
      fun x₁ x₂ => congrArg (fun t => t.app (x₁, x₂)) h
    exact congrArg (fun t => (t.app p₁).app p₂) h2
  · obtain ⟨θ, hθ⟩ := hU₁.exists_natTrans₂ hU₂ bF bG (fun x₁ x₂ => τ.app (x₁, x₂))
      (fun {x₁ y₁} f x₂ => by simpa using τ.naturality (Prod.mkHom f (𝟙 x₂)))
      (fun x₁ {x₂ y₂} g => by simpa using τ.naturality (Prod.mkHom (𝟙 x₁) g))
    obtain ⟨γ, hγ⟩ := hT.exists_natTrans_app hF hG (fun p₁ p₂ => (θ.app p₁).app p₂)
      (fun {m m' n n'} f g => by
        have e₁ := congrArg (fun t => t.app n) (θ.naturality f)
        have e₂ := (θ.app m').naturality g
        simp only [NatTrans.comp_app, Functor.comp_map, Functor.whiskeringRight_obj_map,
          Functor.whiskerRight_app] at e₁ e₂
        simp only [Functor.comp_obj, Functor.whiskeringRight_obj_obj, Functor.comp_map] at e₁ e₂ ⊢
        rw [Functor.map_comp, Functor.map_comp, Category.assoc, e₂, reassoc_of% e₁])
    exact ⟨γ, NatTrans.ext (funext fun x => (hγ _ _).trans (hθ x.1 x.2))⟩

/-- The functor on pairs of a Deligne–Kelly product is dense. -/
theorem isCocontDense_product {T : P₁ ⥤ P₂ ⥤ Q} (hT : IsDeligneKellyProduct k T) :
    IsCocontDense k (Functor.uncurry.obj T) :=
  (isCocontDense_id (k := k) (P₁ := P₁)).product isCocontDense_id hT

/-- The functor of a presentation of a product of tensor categories is dense for cocontinuous
functors. -/
theorem isCocontDense_tensProduct {C₁ C₂ E : TensCat k} (P : TensCat.Product C₁ C₂ E) :
    IsCocontDense k P.functor := by
  have h := isCocontDense_product P.isDeligneKellyProduct
  rwa [Functor.uncurry_obj_curry_obj] at h

/-- A functor isomorphic to a dense functor is dense. -/
theorem IsCocontDense.of_iso {U U' : X₁ ⥤ P₁} (e : U ≅ U') (hU : IsCocontDense k U) :
    IsCocontDense k U' := by
  intro L _ _ _ _ F G hF hG
  refine ⟨fun γ γ' h => hU.natTrans_ext hF hG fun x => ?_, fun τ => ?_⟩
  · have h1 := congrArg (fun t => t.app x) h
    simp only [Functor.whiskerLeft_app] at h1
    rw [← cancel_epi (F.map (e.inv.app x)), γ.naturality, γ'.naturality, h1]
  · obtain ⟨γ, hγ⟩ := hU.exists_natTrans hF hG
      (fun x => F.map (e.hom.app x) ≫ τ.app x ≫ G.map (e.inv.app x)) (fun {x y} f => by
        have n := τ.naturality f
        simp only [Functor.comp_map] at n
        rw [← F.map_comp_assoc, e.hom.naturality f, F.map_comp_assoc, reassoc_of% n,
          ← G.map_comp, e.inv.naturality f, G.map_comp]
        simp only [Category.assoc])
    refine ⟨γ, NatTrans.ext (funext fun x => ?_)⟩
    have n := γ.naturality (e.hom.app x)
    rw [hγ, Category.assoc, Category.assoc, ← G.map_comp, Iso.inv_hom_id_app, G.map_id] at n
    simp only [Functor.comp_obj, Category.comp_id] at n
    exact (cancel_epi (F.map (e.hom.app x))).1 n

end BraidedDualizability.TensDual

namespace BraidedDualizability

open TensDual

variable {k : Type u} [Field k]
  {M₁ : Type (u + 1)} [Category.{u} M₁] [Preadditive M₁] [Linear k M₁]
  {M₂ : Type (u + 1)} [Category.{u} M₂] [Preadditive M₂] [Linear k M₂]
  {M₃ : Type (u + 1)} [Category.{u} M₃] [Preadditive M₃] [Linear k M₃]
  {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
  {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]

/-- A product is dense on pairs, also after a dense functor in the first variable. -/
theorem isCocontDense_prod_left {T₁₂ : M₁ × M₂ ⥤ P} {T' : P × M₃ ⥤ Q}
    (h₁₂ : IsDeligneKellyProduct k (Functor.curry.obj T₁₂))
    (h' : IsDeligneKellyProduct k (Functor.curry.obj T')) :
    IsCocontDense k (T₁₂.prod (𝟭 M₃) ⋙ T') := by
  have := (isCocontDense_product h₁₂).product (isCocontDense_id (k := k) (P₁ := M₃)) h'
  rwa [Functor.uncurry_obj_curry_obj, Functor.uncurry_obj_curry_obj] at this

/-- A product is dense on pairs, also after a dense functor in the second variable. -/
theorem isCocontDense_prod_right {T₂₃ : M₂ × M₃ ⥤ P} {T : M₁ × P ⥤ Q}
    (h₂₃ : IsDeligneKellyProduct k (Functor.curry.obj T₂₃))
    (h : IsDeligneKellyProduct k (Functor.curry.obj T)) :
    IsCocontDense k ((𝟭 M₁).prod T₂₃ ⋙ T) := by
  have := (isCocontDense_id (k := k) (P₁ := M₁)).product (isCocontDense_product h₂₃) h
  rwa [Functor.uncurry_obj_curry_obj, Functor.uncurry_obj_curry_obj] at this

end BraidedDualizability
