/-
Strings of 1-morphisms of 2-vector spaces are strings of right exact functors.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.RepresentedEdges
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.RepresentedKelly
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.RexEdges
import Canon.Lemmas.FurtherProofs.CatC.Proofs.TwoVectHom

/-!
# Strings of 1-morphisms as strings of right exact functors

When the 1-morphisms over `⟨1⟩` are those of 2-vector spaces, the strings of 1-morphisms represent
strings of right exact linear functors.

## Main results

* `FurtherProofs.CatC.Skeleton.prop_represented`
-/

open CategoryTheory CategoryTheory.Limits HigherCat Bicategory

noncomputable section

namespace FurtherProofs.CatC.Skeleton

variable {Q : SegalGamma × SimplexCategoryᵒᵖ ⥤ Cat.{0, 0}} [IsStringGamma Q] [HasEdgeFamilies Q]
  {b : ∀ k, StringBicat Q k}
  (hb : ∀ {k l : SegalGamma} (g : k ⟶ l), (Images.push g).obj (b k) = b l)
  [Preadditive (b (1 : ℕ) ⟶ b (1 : ℕ))] [Linear ℂ (b (1 : ℕ) ⟶ b (1 : ℕ))]
  (hC : IsTwoVect (b (1 : ℕ))) {m : SegalGamma}

include hb hC

/-- A point represents a family of finitely cocomplete linear categories. -/
theorem isRexFamily_represented (x : Skeleton Q m (Fin 1)) :
    (x.represented b fun z => z • 𝟙 (𝟙 (b (1 : ℕ)))).IsRexFamily where
  exists_isCocart g u := ⟨_, _, x.isCocart_pushOb _ hb (le_refl 0) g u⟩
  exists_obj u := exists_family hb u
  bijective a ha := bijective_comp hb a ha
  hasFiniteColimits r := by
    obtain ⟨_, _, _, _, _⟩ := hC.exists_linear ((Images.push r).obj (x.pt 0))
    exact x.hasFiniteColimits_fib b _ 0 r
  exists_isKelly := exists_isKelly_represented hb hC x rfl

/-- An edge represents a family of right exact linear functors. -/
theorem isRexEdge_represented (x : Skeleton Q m (Fin 2)) :
    (x.represented b fun z => z • 𝟙 (𝟙 (b (1 : ℕ)))).IsRexEdge where
  isRexFamily i := (congrArg Displayed.IsRexFamily (x.represented_restrict _ _ _ _)).mp
    (isRexFamily_represented hb hC (x.restrict (𝟙 m) (OrderHom.const (Fin 1) i)))
  exists_isCocart h _ _ _ g u := ⟨_, _, x.isCocart_pushOb _ hb h g u⟩
  exists_preservesFiniteColimits {i j} h r := by
    obtain ⟨F⟩ := Displayed.nonempty_pushFunctor
      (W := x.represented b fun z => z • 𝟙 (𝟙 (b (1 : ℕ)))) (h := h) (r := r) (g := 𝟙 _)
      fun u => ⟨_, _, x.isCocart_pushOb _ hb h (𝟙 _) u⟩
    have := hC.preservesFiniteColimits_postcomp (x.edgeHom h r)
    exact ⟨F, x.preservesFiniteColimits_functor b _ F⟩
  scal_comp a z := x.scal_comp b _ a z

/-- Strings of 1-morphisms represent strings of right exact functors. -/
theorem prop_represented {P : Type} [Preorder P] (x : Skeleton Q m P) :
    rexEdge.toCondition.prop (x.represented b fun z => z • 𝟙 (𝟙 (b (1 : ℕ)))) :=
  ⟨x.hasPushes_represented _ hb, fun t => (congrArg Displayed.IsRexEdge
    (x.represented_restrict _ _ _ _)).mp (isRexEdge_represented hb hC (x.restrict (𝟙 m) t))⟩

end FurtherProofs.CatC.Skeleton

end
