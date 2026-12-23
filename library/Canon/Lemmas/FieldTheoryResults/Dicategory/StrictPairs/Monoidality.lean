/-
Monoidal natural isomorphisms out of functors through pairs with one image.
-/
import Canon.Lemmas.FieldTheoryResults.Dicategory.StrictPairs.Braided

/-!
# Monoidal isomorphisms out of split composites

An isomorphism of strong monoidal functors that respects the comparisons of tensor products
respects those of units. For a functor into pairs with one image followed by a split functor this
is one equation, in which the comparison of pairs has the comparisons of the two components as
its components.

## Main results

* `FieldTheoryResults.isMonoidal_of_tensor`: monoidality from tensor products alone.
* `FieldTheoryResults.StrictPullback.Splitting.isMonoidal_comp`: monoidality on a split composite.
* `FieldTheoryResults.StrictPullback.lift_μ_fst`, `FieldTheoryResults.StrictPullback.lift_μ_snd`: the components.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal (ε μ left_unitality)

noncomputable section

namespace FieldTheoryResults

universe u v

section

variable {C D : Type u} [Category.{v} C] [Category.{v} D] [MonoidalCategory C]
  [MonoidalCategory D] {F G : C ⥤ D} [F.Monoidal] [G.Monoidal]

/-- **An isomorphism of strong monoidal functors compatible with tensor products is monoidal.** -/
theorem isMonoidal_of_tensor (e : F ≅ G)
    (h : ∀ x y, μ F x y ≫ e.hom.app (x ⊗ y) = (e.hom.app x ⊗ₘ e.hom.app y) ≫ μ G x y) :
    NatTrans.IsMonoidal e.hom where
  tensor := h
  unit := by
    have hF := left_unitality F (𝟙_ C)
    have hG := left_unitality G (𝟙_ C)
    have key : (ε F ≫ e.hom.app (𝟙_ C)) ▷ G.obj (𝟙_ C) = ε G ▷ G.obj (𝟙_ C) := by
      rw [← cancel_epi (𝟙_ D ◁ e.hom.app (𝟙_ C)),
        ← cancel_mono (μ G (𝟙_ C) (𝟙_ C) ≫ G.map (λ_ (𝟙_ C)).hom), Category.assoc, Category.assoc,
        ← hG, leftUnitor_naturality, hF, Category.assoc, Category.assoc, e.hom.naturality,
        ← Category.assoc (μ F _ _), h, comp_whiskerRight, MonoidalCategory.tensorHom_def]
      simp only [Category.assoc, ← whisker_exchange_assoc]
    have key' : (ε F ≫ e.hom.app (𝟙_ C)) ▷ 𝟙_ D = ε G ▷ 𝟙_ D := by
      have := congrArg (_ ◁ ε G ≫ ·) key
      simp only [whisker_exchange] at this
      exact (cancel_mono (G.obj (𝟙_ C) ◁ ε G)).1 this
    exact (whiskerRight_iff _ _).1 key'

end

namespace StrictPullback

variable {A B C D X : Type u} [Category.{v} A] [Category.{v} B] [Category.{v} C]
  [Category.{v} D] [Category.{v} X] [MonoidalCategory A] [SymmetricCategory A]
  [MonoidalCategory B] [SymmetricCategory B] [MonoidalCategory C] [SymmetricCategory C]
  [MonoidalCategory D] [SymmetricCategory D] [MonoidalCategory X] [SymmetricCategory X]
  {F : A ⥤ B} {G : C ⥤ B} [F.Braided] [G.Braided] [IsStrictlyMonoidal F] [IsStrictlyMonoidal G]
  [IsIsofibration G]

/-- **Monoidality on a split composite**: the value at the comparison of pairs followed by the
isomorphism is the splitting followed by the two isomorphisms and the comparison. -/
theorem Splitting.isMonoidal_comp {H : StrictPullback F G ⥤ D} (S : Splitting H)
    (L : X ⥤ StrictPullback F G) [L.Braided] {K : X ⥤ D} [K.Braided] (e : L ⋙ H ≅ K)
    (h : ∀ x y, H.map ((tensorIso (L.obj x) (L.obj y)).inv ≫ μ L x y) ≫ e.hom.app (x ⊗ y) =
      (S.split (L.obj x) (L.obj y)).hom ≫ (e.hom.app x ⊗ₘ e.hom.app y) ≫ μ K x y) :
    letI := S.braided
    NatTrans.IsMonoidal e.hom := by
  let := S.braided
  refine isMonoidal_of_tensor e fun x y => ?_
  show (((S.split (L.obj x) (L.obj y)).inv ≫ H.map (tensorIso _ _).inv) ≫
    H.map (μ L x y)) ≫ _ = _
  rw [Category.assoc, Category.assoc, ← H.map_comp_assoc, h, Iso.inv_hom_id_assoc]

attribute [local instance] ConcreteTwoCategory.liftBraided in
/-- The upper component of the comparison of pairs of a lift is the comparison of the first
functor. -/
theorem lift_μ_fst {L : X ⥤ A} {M : X ⥤ C} [L.Braided] [M.Braided] (h : L ⋙ F = M ⋙ G)
    [NatTrans.IsMonoidal (eqToHom h)] (x y : X) :
    ((tensorIso ((lift L M h).obj x) ((lift L M h).obj y)).inv ≫ μ (lift L M h) x y).fst =
      μ L x y := by
  rw [comp_fst, ← μ_fst]
  exact congrArg (fun c : L.Braided => c.toLaxMonoidal.μ x y)
    (ConcreteTwoCategory.liftBraided_fst F G h)

attribute [local instance] ConcreteTwoCategory.liftBraided in
/-- The lower component of the comparison of pairs of a lift is the comparison of the second
functor. -/
theorem lift_μ_snd {L : X ⥤ A} {M : X ⥤ C} [L.Braided] [M.Braided] (h : L ⋙ F = M ⋙ G)
    [NatTrans.IsMonoidal (eqToHom h)] (x y : X) :
    ((tensorIso ((lift L M h).obj x) ((lift L M h).obj y)).inv ≫ μ (lift L M h) x y).snd =
      μ M x y := by
  rw [comp_snd, ← μ_snd]
  exact congrArg (fun c : M.Braided => c.toLaxMonoidal.μ x y)
    (ConcreteTwoCategory.liftBraided_snd F G h)

end StrictPullback

end FieldTheoryResults

end
