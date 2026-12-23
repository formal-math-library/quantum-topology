import Canon.CategoryTheory.Enriched.CompactProjective.Cocontinuous
import Canon.CategoryTheory.Enriched.Representable
import Canon.Lemmas.ComplementaryLemmas.CompactProjectiveCopower
import Canon.Lemmas.ComplementaryLemmas.CompactProjectiveExample

/-!
# Copowers are weighted colimits

A copower of `v` and `y` is a colimit over the unit `V`-category, with weight `v`. So an enriched
hom-functor that preserves small weighted colimits preserves copowers.
-/

universe w u u₁ u₂

open CategoryTheory MonoidalCategory Opposite

namespace ComplementaryLemmas.CompactProjective

attribute [local instance] MonoidalClosed.enrichedCategorySelf

/-- The object of the unit `V`-category. -/
inductive Point : Type w
  | star

section Diagram

variable (V : Type u) [Category.{w} V] [MonoidalCategory V]

/-- The unit `V`-category: one object with the unit of `V` as its endomorphisms. -/
instance : EnrichedCategory V Point.{w} where
  Hom _ _ := 𝟙_ V
  id _ := 𝟙 _
  comp _ _ _ := (λ_ _).hom
  id_comp _ _ := by simp
  comp_id _ _ := by simp [unitors_equal]
  assoc _ _ _ _ := by simp [unitors_equal]

variable {V} {E : Type u₁} [EnrichedCategory V E]

/-- The `V`-functor from the unit `V`-category to an object. -/
def Point.diagram (e : E) : EnrichedFunctor V Point.{w} E where
  obj _ := e
  map _ _ := eId V e
  map_id _ := Category.id_comp _
  map_comp _ _ _ := by
    show (λ_ _).hom ≫ eId V e = (eId V e ⊗ₘ eId V e) ≫ eComp V e e e
    rw [tensorHom_def', Category.assoc, ← cancel_epi (λ_ _).inv]
    simp

/-- The `V`-functor from the opposite of the unit `V`-category to an object. -/
def Point.opDiagram [BraidedCategory V] (e : E) : EnrichedFunctor V Point.{w}ᵒᵖ E where
  obj _ := e
  map _ _ := eId V e
  map_id _ := Category.id_comp _
  map_comp _ _ _ := by
    show ((β_ _ _).hom ≫ (λ_ _).hom) ≫ eId V e = (eId V e ⊗ₘ eId V e) ≫ eComp V e e e
    rw [tensorHom_def', Category.assoc, ← cancel_epi (λ_ _).inv]
    simp
    rw [← unitors_equal, Iso.inv_hom_id_assoc]

end Diagram

section Copower

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [MonoidalClosed V] [BraidedCategory V]
  {E : Type u₁} [EnrichedCategory V E] {v : V} {y t : E}

/-- A copower as a cocone over the unit `V`-category. -/
def Point.cocone (e : v ⟶ (y ⟶[V] t)) :
    Enriched.WeightedCocone (Point.opDiagram.{w} v) (Point.diagram.{w} y) where
  pt := t
  ι _ := e
  naturality _ _ := by
    show (β_ v (𝟙_ V)).inv ≫ MonoidalClosed.uncurry (MonoidalClosed.id v) ≫ e =
      (eId V y ⊗ₘ e) ≫ eComp V y y t
    rw [MonoidalClosed.id_eq, MonoidalClosed.uncurry_curry, tensorHom_def', Category.assoc,
      ← cancel_epi (λ_ _).inv]
    simp

/-- A cocone over the unit `V`-category with weight `v` is a colimit exactly if its leg exhibits a
copower by `v`. -/
theorem Point.isColimit_iff {F : EnrichedFunctor V Point.{w} E}
    (c : Enriched.WeightedCocone (Point.opDiagram.{w} v) F) :
    c.IsColimit ↔ Enriched.IsTensor v (F.obj .star) c.pt (c.ι .star) := by
  have hF : F.map .star .star = eId V (F.obj .star) :=
    (Category.id_comp _).symm.trans (F.map_id .star)
  have nat (A : V) (x : E) (μ : v ⊗ A ⟶ (F.obj .star ⟶[V] x)) :
      (α_ (𝟙_ V) v A).inv ≫ ((β_ v (𝟙_ V)).inv ≫
        MonoidalClosed.uncurry (MonoidalClosed.id v)) ▷ A ≫ μ =
        (F.map .star .star ⊗ₘ μ) ≫ eComp V (F.obj .star) (F.obj .star) x := by
    rw [hF, MonoidalClosed.id_eq, MonoidalClosed.uncurry_curry]
    show _ = ((eId V (F.obj .star) : 𝟙_ V ⟶ _) ⊗ₘ μ) ≫ _
    rw [tensorHom_def', Category.assoc, ← cancel_epi (λ_ _).inv]
    simp
  constructor
  · intro hc A x μ
    obtain ⟨g, hg, hu⟩ := hc A x (fun _ => μ) (fun _ _ => nat A x μ)
    exact ⟨g, hg .star, fun g' h' => hu g' (fun _ => h')⟩
  · intro hc A x μ _
    obtain ⟨g, hg, hu⟩ := hc A x (μ .star)
    exact ⟨g, fun _ => hg, fun g' h' => hu g' (h' .star)⟩

/-- If the enriched hom-functor out of `x` preserves small colimits, it preserves copowers: for a
copower `t` of `v` and `y` composition is an isomorphism from `X(x, y) ⊗ v` to `X(x, t)`. -/
theorem isIso_of_preservesWeightedColimits {x : E}
    (h : PreservesWeightedColimits (closedEnrichedCoyoneda V x)) (e : v ⟶ (y ⟶[V] t))
    (ht : Enriched.IsTensor v y t e) : IsIso ((x ⟶[V] y) ◁ e ≫ eComp V x y t) := by
  have h' := h _ _ _ _ ((Point.isColimit_iff (Point.cocone e)).2 ht)
  have h₂ : IsIso (MonoidalClosed.uncurry (e ≫ (closedEnrichedCoyoneda V x).map y t)) :=
    Copower.isIso_uncurry _ ((Point.isColimit_iff _).1 h')
  rwa [MonoidalClosed.uncurry_natural_left, show MonoidalClosed.uncurry
    ((closedEnrichedCoyoneda V x).map y t) = eComp V x y t from MonoidalClosed.uncurry_curry _]
    at h₂

end Copower

/-- The hom-functor out of the set `{1}` of natural numbers preserves the ordinary colimits, but
not all weighted colimits. -/
theorem not_preservesWeightedColimits_one : ¬ PreservesWeightedColimits
    (closedEnrichedCoyoneda Copower.NatSet (Copower.NatSet.mk fun n => n = 1)) := fun h =>
  let ⟨_, _, _, e, ht, he⟩ := Copower.NatSet.not_isIso_one
  he (isIso_of_preservesWeightedColimits h e ht)

end ComplementaryLemmas.CompactProjective
