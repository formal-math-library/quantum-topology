import Canon.AlgebraicGeometry.Prestack.DeformationTheory
import Canon.Lemmas.ComplementaryLemmas.DeformationTheory.AnimatedPullbacks
import Canon.Lemmas.ComplementaryLemmas.DeformationTheory.AugmentationEdges
import Canon.Lemmas.ComplementaryLemmas.DeformationTheory.InvertibleSquares

/-!
# Square-zero extensions exist

Animated algebras have pullbacks, so every map `B ⟶ B ⊕ I[1]` over `B` gives a square-zero extension
of `B`, in particular the zero section.  If `I[1]` is zero the extension is equivalent to `B`.

## Main results

* `ComplementaryLemmas.DeformationTheory.exists_squareZeroExtension`: the extension of a map to `B ⊕ I[1]`.
* `ComplementaryLemmas.DeformationTheory.exists_squareZeroExtension_zero`: that of the zero section.
* `ComplementaryLemmas.DeformationTheory.SquareZeroExtension.isInvertibleEdge`: the extension by the zero
  module.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
open SSet InfinityCat DerivedGeometry FoundationalLemmas.Spectrification

namespace ComplementaryLemmas.DeformationTheory

variable {k : Type u} [CommRing k] {B : (animatedAlgebras k) _⦋0⦌}

/-- **Every map `B ⟶ B ⊕ I[1]` over `B` gives a square-zero extension of `B`.** -/
theorem exists_squareZeroExtension (I : (modulesOver B : SSet.{u + 1}) _⦋0⦌)
    (hI : Subsingleton ((animatedModules.components I.1).obj (op ⟨⟨0⟩, 1⟩)))
    {d : (animatedAlgebras k) _⦋2⦌} (h₀ : SSet.yonedaEquiv.symm ((animatedAlgebras k).δ 0 d) =
      homOfVertex ((augmentation k).app _ I.1))
    (h₁ : (animatedAlgebras k).δ 1 d = (animatedAlgebras k).σ 0 B) :
    ∃ E : SquareZeroExtension B, E.shiftedIdeal = I ∧ E.derivation = d :=
  let ⟨z, hr, hl, hp⟩ := exists_isPullbackSquare I.1 h₀
  ⟨⟨I, hI, d, h₀, h₁, z, hr, hl, hp⟩, rfl, rfl⟩

/-- The zero section `B ⟶ B ⊕ I[1]` gives a square-zero extension of `B`. -/
theorem exists_squareZeroExtension_zero (I : (modulesOver B : SSet.{u + 1}) _⦋0⦌)
    (hI : Subsingleton ((animatedModules.components I.1).obj (op ⟨⟨0⟩, 1⟩))) :
    ∃ E : SquareZeroExtension B, E.shiftedIdeal = I ∧
      SSet.yonedaEquiv.symm ((animatedAlgebras k).δ 2 E.derivation) =
        homOfVertex ((zeroSection k).app _ I.1) :=
  let ⟨E, hE, hd⟩ := exists_squareZeroExtension I hI (yonedaEquiv_symm_δ_splitTriangle I.1 0)
    (δ_one_splitTriangle I)
  ⟨E, hE, hd ▸ yonedaEquiv_symm_δ_splitTriangle I.1 2⟩

section

variable (E : SquareZeroExtension B) (h : animatedModules.IsZero E.shiftedIdeal.1)

include h

/-- The map `B ⟶ B ⊕ I[1]` of an extension by the zero module is invertible. -/
theorem SquareZeroExtension.isInvertibleEdge_derivation :
    (animatedAlgebras k : SSet.{u + 1}).IsInvertibleEdge
      (SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ E.square)) := by
  have := animatedAlgebras.quasicategory k
  rw [E.square_derivation, Equiv.apply_symm_apply]
  refine isInvertibleEdge_of_comp_eq_identity ?_ E.derivation_comp
  rw [← Equiv.apply_symm_apply SSet.yonedaEquiv ((animatedAlgebras k).δ 0 E.derivation),
    E.derivation_augmentation]
  exact isInvertibleEdge_augmentation h

/-- **A square-zero extension by the zero module is an equivalence.** -/
theorem SquareZeroExtension.isInvertibleEdge :
    (animatedAlgebras k : SSet.{u + 1}).IsInvertibleEdge
      (E.square.app _ (unitSquareEdge 0 0 0 1 le_rfl (by decide)).edge) := by
  have := animatedAlgebras.quasicategory k
  refine isInvertibleEdge_left E.isPullbackSquare ?_
  rw [square_app_right]
  exact E.isInvertibleEdge_derivation h

/-- Every prestack takes a square-zero extension by the zero module to a pullback. -/
theorem SquareZeroExtension.takesToPullback (Y : Prestack k) : TakesToPullback Y E.square := by
  have := animatedAlgebras.quasicategory k
  refine isLocalAlong_of_isPullbackSquare E.isPullbackSquare (E.isInvertibleEdge_derivation h)
    ?_ Y.property
  rw [E.square_zeroSection]
  exact isInvertibleEdge_zeroSection h

end

end ComplementaryLemmas.DeformationTheory
