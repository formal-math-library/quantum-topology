import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.FirstVertex.Localization
import Canon.Bridge.Proofs.InfinityCat.SpanDiagram.Descent
import Canon.Lemmas.CobordismProgram.Models.LocalisationProducts
import Canon.Lemmas.InfinityCat.AdjunctionTranspose
import Canon.Lemmas.InfinityCat.InverseOverBase
import Canon.Lemmas.InfinityCat.RelativeTensor.Invariance
import Canon.Lemmas.InfinityCat.SpacesPointwiseProducts
import Canon.Lemmas.InfinityCat.Stable.Sign.Families

/-!
# Descent along first vertices over a base

Let `p : E ⟶ B` be an isofibration of quasicategories, `π : X ⟶ B` a map and `Ψ` a map from the
nerve of the category of simplices of `X` to `E` that inverts the operators fixing first
vertices, with an invertible transformation `κ` from `π` read along first vertices to the image
of `Ψ`.  Then `Ψ` descends to a map `Φ : X ⟶ E` over `π`, by a transformation over `κ`: the
first vertex map is a localisation, and a transformation of the base lifts along `p`.

## Main results

* `InfinityCat.SpanDescent.exists_descent_over`: the descended map.
* `InfinityCat.SpanDescent.vertexArrow_over`: its arrows at vertices lie over those of `κ`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open CobordismGeneral.FirstVertex CobordismGeneral.Localisation

noncomputable section

namespace InfinityCat.SpanDescent

open MapEdge (cls component)

variable {K L D : SSet.{u}} [Quasicategory D]

/-- An invertible transformation has an inverse class given by a transformation. -/
theorem exists_inverse_transformation {f g : K ⟶ D} (a : K ⊗ Δ[1] ⟶ D) (a₀ : ι₀ ≫ a = f)
    (a₁ : ι₁ ≫ a = g) (ha : IsInvertibleTransformation a) :
    ∃ (b : K ⊗ Δ[1] ⟶ D) (b₀ : ι₀ ≫ b = g) (b₁ : ι₁ ≫ b = f),
      cls a a₀ a₁ ≫ cls b b₀ b₁ = 𝟙 _ ∧ cls b b₀ b₁ ≫ cls a a₀ a₁ = 𝟙 _ ∧
        IsInvertibleTransformation b := by
  have := MapEdge.isIso_cls a a₀ a₁ ha
  obtain ⟨b, b₀, b₁, hb⟩ := MapEdge.exists_cls_eq (inv (cls a a₀ a₁))
  have : IsIso (cls b b₀ b₁) := by rw [hb]; infer_instance
  exact ⟨b, b₀, b₁, by rw [hb, IsIso.hom_inv_id], by rw [hb, IsIso.inv_hom_id],
    (MapEdge.isInvertibleTransformation_iff b b₀ b₁).2 fun k =>
      MapEdge.isIso_component_of_isIso_cls b b₀ b₁ k⟩

/-- Homotopic transformations have one class. -/
theorem cls_eq_of_homotopic {f g : K ⟶ D} {a b : K ⊗ Δ[1] ⟶ D}
    (h : ProductLocalization.Homotopic a b) (a₀ : ι₀ ≫ a = f) (a₁ : ι₁ ≫ a = g)
    (b₀ : ι₀ ≫ b = f) (b₁ : ι₁ ≫ b = g) : cls a a₀ a₁ = cls b b₀ b₁ := by
  subst a₁
  refine Eq.trans ?_ ((MapEdge.cls_comp_cls_iff a (fst K Δ[1] ≫ ι₁ ≫ a) b a₀ rfl
    (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) b₀ b₁).2 h)
  rw [MapEdge.cls_fst, Category.comp_id]

omit [Quasicategory D] in
/-- A transformation whose restriction along the first vertex map is invertible is invertible. -/
theorem isInvertibleTransformation_of_firstVertex {X : SSet.{u}} (α : X ⊗ Δ[1] ⟶ D)
    (h : IsInvertibleTransformation ((firstVertex X ▷ Δ[1]) ≫ α)) :
    IsInvertibleTransformation α := fun x => by
  have hx := h (Pair.vertexElement x)
  refine InfinityCat.isInvertibleEdge_of_edge_eq (f := Edge.mk' _) (congrArg SSet.yonedaEquiv ?_) hx
  rw [← Category.assoc, lift_whiskerRight, const_comp, Pair.firstVertex_vertexElement]

variable {X E B : SSet.{u}} {p : E ⟶ B}

/-- **Descent along first vertices over the base of an isofibration.**  A map on the nerve of
the category of simplices that inverts the operators fixing first vertices descends to a map over
`π`, by a transformation over the given one. -/
theorem exists_descent_over (hp : IsIsofibration p) (π : X ⟶ B)
    (Ψ : nerve X.Elements ⟶ E)
    (hΨ : ∀ e, FixesFirst X e → E.IsInvertibleEdge (Ψ.app _ e))
    (κ : nerve X.Elements ⊗ Δ[1] ⟶ B) (κ₀ : ι₀ ≫ κ = firstVertex X ≫ π)
    (κ₁ : ι₁ ≫ κ = Ψ ≫ p) (hκ : IsInvertibleTransformation κ) :
    ∃ (Φ : X ⟶ E) (η : nerve X.Elements ⊗ Δ[1] ⟶ E) (η₀ : ι₀ ≫ η = firstVertex X ≫ Φ)
      (η₁ : ι₁ ≫ η = Ψ) (hΦ : Φ ≫ p = π),
      IsInvertibleTransformation η ∧
        cls (η ≫ p) (f := firstVertex X ≫ π) (g := Ψ ≫ p)
          (by rw [← Category.assoc, η₀, Category.assoc, hΦ])
          (by rw [← Category.assoc, η₁]) = cls κ κ₀ κ₁ := by
  have : Quasicategory E := hp.1
  have : Quasicategory B := hp.2.1
  have hi := isLocalizationAt_firstVertex X
  obtain ⟨Φ₀, hΦ₀⟩ := exists_extension hi inferInstance Ψ hΨ
  obtain ⟨θ, θ₀, θ₁, hθ⟩ := areNaturallyEquivalent_iff_natEquiv.2 hΦ₀
  -- the comparison over the base, and its extension to `X`
  have θp₀ : ι₀ ≫ θ ≫ p = firstVertex X ≫ Φ₀ ≫ p := by
    rw [← Category.assoc, θ₀, Category.assoc]
  have θp₁ : ι₁ ≫ θ ≫ p = Ψ ≫ p := by rw [← Category.assoc, θ₁]
  obtain ⟨κ', κ'₀, κ'₁, -, hκ'κ, -⟩ := exists_inverse_transformation κ κ₀ κ₁ hκ
  obtain ⟨c, c₀, c₁, hc⟩ := MapEdge.exists_cls_eq (cls (θ ≫ p) θp₀ θp₁ ≫ cls κ' κ'₀ κ'₁)
  obtain ⟨α, α₀, α₁, hα⟩ := ProductLocalization.exists_full hi (Φ₀ ≫ p) π c c₀ c₁
  have iα₀ : ι₀ ≫ (firstVertex X ▷ Δ[1]) ≫ α = firstVertex X ≫ Φ₀ ≫ p := by
    rw [ι₀_comp_assoc, α₀]
  have iα₁ : ι₁ ≫ (firstVertex X ▷ Δ[1]) ≫ α = firstVertex X ≫ π := by
    rw [ι₁_comp_assoc, α₁]
  have hiα : cls _ iα₀ iα₁ = cls (θ ≫ p) θp₀ θp₁ ≫ cls κ' κ'₀ κ'₁ :=
    (cls_eq_of_homotopic hα iα₀ iα₁ c₀ c₁).trans hc
  have hαinv : IsInvertibleTransformation α := by
    have := MapEdge.isIso_cls (θ ≫ p) θp₀ θp₁ (hθ.image p)
    have : IsIso (cls κ κ₀ κ₁) := MapEdge.isIso_cls κ κ₀ κ₁ hκ
    have : IsIso (cls κ' κ'₀ κ'₁) := IsIso.of_isIso_fac_right hκ'κ
    have : IsIso (cls _ iα₀ iα₁) := by rw [hiα]; infer_instance
    exact isInvertibleTransformation_of_firstVertex α
      ((MapEdge.isInvertibleTransformation_iff _ iα₀ iα₁).2 fun k =>
        MapEdge.isIso_component_of_isIso_cls _ iα₀ iα₁ k)
  -- the lift to `E`
  obtain ⟨H, H₀, Hp, hH⟩ := hp.exists_lift_transformation Φ₀ α α₀.symm hαinv
  let Φ := ι₁ ≫ H
  have hΦ : Φ ≫ p = π := by rw [Category.assoc, Hp, α₁]
  obtain ⟨H', H'₀, H'₁, -, hH'H, hH'⟩ := exists_inverse_transformation H H₀ (rfl : _ = Φ) hH
  have iH'₀ : ι₀ ≫ (firstVertex X ▷ Δ[1]) ≫ H' = firstVertex X ≫ Φ := by
    rw [ι₀_comp_assoc, H'₀]
  have iH'₁ : ι₁ ≫ (firstVertex X ▷ Δ[1]) ≫ H' = firstVertex X ≫ Φ₀ := by
    rw [ι₁_comp_assoc, H'₁]
  obtain ⟨η, η₀, η₁, hη⟩ :=
    MapEdge.exists_cls_eq (cls _ iH'₀ iH'₁ ≫ cls θ θ₀ θ₁)
  refine ⟨Φ, η, η₀, η₁, hΦ, ?_, ?_⟩
  · have := MapEdge.isIso_cls θ θ₀ θ₁ hθ
    have := MapEdge.isIso_cls _ iH'₀ iH'₁ (hH'.restrict (firstVertex X))
    have : IsIso (cls η η₀ η₁) := by rw [hη]; infer_instance
    exact (MapEdge.isInvertibleTransformation_iff η η₀ η₁).2 fun k =>
      MapEdge.isIso_component_of_isIso_cls η η₀ η₁ k
  -- the image in the base
  have H'p₀ : ι₀ ≫ H' ≫ p = π := by rw [← Category.assoc, H'₀, hΦ]
  have H'p₁ : ι₁ ≫ H' ≫ p = Φ₀ ≫ p := by rw [← Category.assoc, H'₁]
  have k₀ : ι₀ ≫ (firstVertex X ▷ Δ[1]) ≫ H' ≫ p = firstVertex X ≫ π := by
    rw [ι₀_comp_assoc, H'p₀]
  have k₁ : ι₁ ≫ (firstVertex X ▷ Δ[1]) ≫ H' ≫ p = firstVertex X ≫ Φ₀ ≫ p := by
    rw [ι₁_comp_assoc, H'p₁]
  have h₁ : cls _ k₀ k₁ ≫ cls _ iα₀ iα₁ = 𝟙 _ := by
    have q := MapEdge.cls_comp_precomp (firstVertex X) (MapEdge.cls_comp_postcomp p
      (c := fst X Δ[1] ≫ Φ) (c₀ := ι₀_fst_assoc _ _) (c₁ := ι₁_fst_assoc _ _)
      (hH'H.trans (MapEdge.cls_fst Φ _ _).symm))
    have q' := MapEdge.cls_comp_congr q rfl (congrArg (_ ≫ ·) Hp)
      (c' := fst _ _ ≫ firstVertex X ≫ π)
      (by rw [Category.assoc, hΦ, whiskerRight_fst_assoc])
      k₀ k₁ iα₀ iα₁ (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)
    rwa [MapEdge.cls_fst] at q'
  have h₂ : cls _ k₀ k₁ ≫ cls (θ ≫ p) θp₀ θp₁ = cls (η ≫ p) (f := firstVertex X ≫ π)
      (by rw [← Category.assoc, η₀, Category.assoc, hΦ]) (by rw [← Category.assoc, η₁]) :=
    MapEdge.cls_comp_congr (MapEdge.cls_comp_postcomp p hη.symm) (Category.assoc _ _ _) rfl rfl
      k₀ k₁ θp₀ θp₁ _ _
  calc cls (η ≫ p) _ _ = cls _ k₀ k₁ ≫ cls (θ ≫ p) θp₀ θp₁ := h₂.symm
    _ = cls _ k₀ k₁ ≫ cls (θ ≫ p) θp₀ θp₁ ≫ cls κ' κ'₀ κ'₁ ≫ cls κ κ₀ κ₁ := by
      rw [hκ'κ, Category.comp_id]
    _ = cls κ κ₀ κ₁ := by
      rw [← Category.assoc (cls (θ ≫ p) θp₀ θp₁), ← hiα, ← Category.assoc, h₁, Category.id_comp]

/-- When the image of `η` in the base has the class of `κ`, the arrows of `η` at vertices lie,
in the homotopy category, over the components of `κ`. -/
theorem vertexArrow_over [Quasicategory B] {Φ : X ⟶ E} {π : X ⟶ B} {Ψ : nerve X.Elements ⟶ E}
    {η : nerve X.Elements ⊗ Δ[1] ⟶ E} (η₀ : ι₀ ≫ η = firstVertex X ≫ Φ) (η₁ : ι₁ ≫ η = Ψ)
    {κ : nerve X.Elements ⊗ Δ[1] ⟶ B} {κ₀ : ι₀ ≫ κ = firstVertex X ≫ π}
    {κ₁ : ι₁ ≫ κ = Ψ ≫ p} {h₀ : ι₀ ≫ η ≫ p = firstVertex X ≫ π}
    {h₁ : ι₁ ≫ η ≫ p = Ψ ≫ p} (h : cls (η ≫ p) h₀ h₁ = cls κ κ₀ κ₁) (x : X _⦋0⦌)
    (k : Edge (p.app _ (Φ.app _ x)) (p.app _ (Ψ.app _ (Pair.vertexElement x))))
    (hk : k.edge = (component κ κ₀ κ₁ (Pair.vertexElement x)).edge) :
    homotopyHom ((vertexArrow η η₀ η₁ x).map p) = homotopyHom k := by
  have hm : ((vertexArrow η η₀ η₁ x).map p).edge =
      (component (η ≫ p) h₀ h₁ (Pair.vertexElement x)).edge :=
    ((SSet.yonedaEquiv_comp _ p).symm.trans (congrArg SSet.yonedaEquiv (Category.assoc _ _ _)))
  have key := homMk_component_eq_of_cls_eq h (Pair.vertexElement x)
  have transfer : ∀ {a b a' b' : B _⦋0⦌} {e f : Edge a b} (e' f' : Edge a' b'),
      homotopyHom e = homotopyHom f → e'.edge = e.edge → f'.edge = f.edge →
        homotopyHom e' = homotopyHom f' := by
    intro a b a' b' e f e' f' he h₁ h₂
    obtain rfl : a' = a := e'.src_eq.symm.trans (h₁ ▸ e.src_eq)
    obtain rfl : b' = b := e'.tgt_eq.symm.trans (h₁ ▸ e.tgt_eq)
    rwa [Edge.ext h₁, Edge.ext h₂]
  exact transfer _ _ key hm hk

end InfinityCat.SpanDescent

end
