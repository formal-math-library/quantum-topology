import Canon.Lemmas.FactorizationHomology.Properties.Exact
import Canon.Lemmas.InfinityCat.CoherentFullCoCartesian

/-!
# CoCartesian edges of the families of pieces

A coCartesian edge of the families of pieces is an exact morphism followed by a homotopy
equivalence.

## Main results

* `FactorizationHomology.FrOp.exists_isExact_comp_of_isCoCartesianEdge`.
-/

universe w

open CategoryTheory SSet Simplicial Opposite InfinityCat

noncomputable section

namespace FactorizationHomology

variable {n : ℕ}

namespace FrOp

/-- A coCartesian edge of the families of pieces is an exact morphism followed by a morphism
with a homotopy inverse. -/
theorem exists_isExact_comp_of_isCoCartesianEdge {X Y : FrFam.{w} n} (f : X ⟶ Y)
    (hf : IsCoCartesianEdge (proj.{w} n)
      ((ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f))) :
    ∃ (X' : FrFam.{w} n) (e : X ⟶ X') (g : X' ⟶ Y) (g' : Y ⟶ X')
      (γ₁ : (SimplicialCategory.sHom X' X') _⦋1⦌) (γ₂ : (SimplicialCategory.sHom Y Y) _⦋1⦌),
      FrFam.Hom.IsExact e ∧ e ≫ g = f ∧
      (SimplicialCategory.sHom X' X').δ 1 γ₁ = SimplicialCategory.homEquiv' X' X' (𝟙 X') ∧
      (SimplicialCategory.sHom X' X').δ 0 γ₁ = SimplicialCategory.homEquiv' X' X' (g ≫ g') ∧
      (SimplicialCategory.sHom Y Y).δ 1 γ₂ = SimplicialCategory.homEquiv' Y Y (𝟙 Y) ∧
      (SimplicialCategory.sHom Y Y).δ 0 γ₂ = SimplicialCategory.homEquiv' Y Y (g' ≫ g) := by
  obtain ⟨U, e, he, hex⟩ :=
    FrFam.exists_isExact X (k := Y.card) (FrFam.Hom.index f)
  have htop : ∀ {d : ℕ} (x : (FrOp.{w} n) _⦋d⦌),
      x ∈ (InfinityCat.fullSubcomplex (SimplicialNerve (FrFam.{w} n)) Set.univ).obj _ :=
    fun _ _ => Set.mem_univ _
  have hι : IsPullback (InfinityCat.fullSubcomplex (SimplicialNerve (FrFam.{w} n)) Set.univ).ι
      ((InfinityCat.fullSubcomplex (SimplicialNerve (FrFam.{w} n)) Set.univ).ι ≫ proj.{w} n)
      (proj.{w} n) (𝟙 _) := by
    have : IsIso (InfinityCat.fullSubcomplex (SimplicialNerve (FrFam.{w} n)) Set.univ).ι := by
      rw [NatTrans.isIso_iff_isIso_app]
      intro d
      rw [isIso_iff_bijective]
      exact ⟨Subtype.val_injective, fun x => ⟨⟨x, fun _ => Set.mem_univ _⟩, rfl⟩⟩
    exact IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id]⟩
  obtain ⟨g, g', γ₁, γ₂, h, h1, h2, h3, h4⟩ :=
    CoherentNerve.exists_homotopyInverse_of_isCoCartesianEdge_fullSubcomplex
      (FrFam.indexFunctor.{w} n) (FrFam.isConstantOnEdges_indexFunctor n) (proj.{w} n)
      (fun _ _ => rfl) Set.univ e hex.isStrictlyCoCartesian f (𝟙 _) (𝟙 _)
      (Category.comp_id _) (Category.comp_id _) ((Category.comp_id _).trans he)
      (htop _) (htop _) (IsCoCartesianEdge.of_isPullback hι hf)
  exact ⟨_, e, g, g', γ₁, γ₂, hex, h, h1, h2, h3, h4⟩

end FrOp

end FactorizationHomology
