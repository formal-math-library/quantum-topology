/-
Natural equivalences into products of simplicial sets.
-/
import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Good
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.SectionConservative

/-!
# Natural equivalences into products

Maps into a product with naturally equivalent components are naturally equivalent; maps into the
source of an equivalence are naturally equivalent if their composites with it are.

## Main results

* `InfinityCat.areNaturallyEquivalent_piLift`
* `InfinityCat.AreNaturallyEquivalent.of_comp_isEquivalence`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

variable {ι : Type} {A : ι → SSet.{u}} {K : SSet.{u}}

/-- Simplices of a product are given by their components. -/
theorem exists_pi_simplex {d : ℕ} (a : ∀ i, (A i) _⦋d⦌) :
    ∃ x : (∏ᶜ A : SSet.{u}) _⦋d⦌, ∀ i, (Pi.π A i).app _ x = a i :=
  ⟨SSet.yonedaEquiv (Pi.lift fun i => SSet.yonedaEquiv.symm (a i)), fun i => by
    rw [← SSet.yonedaEquiv_comp, Pi.lift_π, Equiv.apply_symm_apply]⟩

/-- Simplices of a product with the same components are equal. -/
theorem pi_simplex_ext {d : ℕ} {x y : (∏ᶜ A : SSet.{u}) _⦋d⦌}
    (h : ∀ i, (Pi.π A i).app _ x = (Pi.π A i).app _ y) : x = y :=
  SSet.yonedaEquiv.symm.injective (Pi.hom_ext _ _ fun i => by
    rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h])

/-- Maps into a product with naturally equivalent components are naturally equivalent. -/
theorem areNaturallyEquivalent_piLift {f g : ∀ i, K ⟶ A i}
    (h : ∀ i, AreNaturallyEquivalent (f i) (g i)) :
    AreNaturallyEquivalent (Pi.lift f) (Pi.lift g) := by
  choose H h₀ h₁ hH using h
  refine ⟨Pi.lift H, Pi.hom_ext _ _ fun i => ?_, Pi.hom_ext _ _ fun i => ?_,
    fun k => isInvertibleEdge_pi _ fun i => ?_⟩
  · rw [Category.assoc, Pi.lift_π, Pi.lift_π, h₀]
  · rw [Category.assoc, Pi.lift_π, Pi.lift_π, h₁]
  · refine isInvertibleEdge_of_edge_eq ?_ (hH i k)
    refine Eq.trans ?_ (congrArg SSet.yonedaEquiv (Category.assoc _ _ _).symm |>.trans
      (SSet.yonedaEquiv_comp _ _))
    exact congrArg (fun φ => SSet.yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ φ)) (Pi.lift_π H i).symm

variable {X Y : SSet.{u}}

/-- Maps with naturally equivalent composites with an equivalence are naturally equivalent. -/
theorem AreNaturallyEquivalent.of_comp_isEquivalence {P : X ⟶ Y} (hP : IsEquivalence P)
    {f g : K ⟶ X} (h : AreNaturallyEquivalent (f ≫ P) (g ≫ P)) : AreNaturallyEquivalent f g := by
  obtain ⟨hX, -, R, hη, -⟩ := hP
  have h' := h.comp_right R
  rw [Category.assoc, Category.assoc] at h'
  have hf := hη.comp_left f
  have hg := hη.comp_left g
  rw [Category.comp_id] at hf hg
  exact (hf.trans_of_quasicategory h').trans_of_quasicategory hg.symm_of_quasicategory

end InfinityCat
