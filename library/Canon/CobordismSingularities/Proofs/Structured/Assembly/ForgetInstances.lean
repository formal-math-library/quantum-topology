import Canon.CobordismLow.Structured.Proofs.SmallSimplices.Exhaustion
import Canon.CobordismSingularities.Proofs.Structured.Assembly.ForgetFrames
import Canon.CobordismSingularities.Structured.Smoothing
import Canon.HigherCat.SingularAction
import Canon.Lemmas.CobordismLow.Equivariant.SingularOrbits
import Canon.Lemmas.HigherCat.SegalComposition

/-!
# Forgetting the smoothings of frames on equivariant maps

The frames of the bundle of the greatest codimension of a singularity datum form a free Kan
complex, and forgetting the smoothings is equivariant.  So when it is a weak homotopy equivalence
of Kan complexes, restriction along it of equivariant maps is one into any target, and so is the
map it induces from pairs over frames to pairs over smoothed frames.

## Main results

* `CobordismSingularities.Structured.isWeakEquivalence_precomp_forgetSmoothing`: restriction of
  equivariant maps along forgetting.
* `CobordismSingularities.Structured.isWeakEquivalence_hoPullback_map_forgetSmoothing`: the map
  of pairs.
-/

open CategoryTheory Simplicial MonoidalCategory Opposite Bundle HigherBord HigherCat

open scoped SSet.modelCategoryQuillen

open CobordismLow (equivariantVertex equivariantPostcomp)

namespace CobordismSingularities.Structured

variable {n k : ℕ} (X : StructuredSingularityDatum n (k + 1))

/-- The simplicial group of `O(n - (k + 1))`, acting on the frames of the greatest codimension. -/
noncomputable abbrev topGroup (n k : ℕ) : SSet.{0} :=
  ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)

/-- The singular simplices of the frames of the greatest codimension. -/
noncomputable abbrev topFrames : SSet.{0} := ContinuousMap.yonedaPresheaf extSimplexTop
  (orthonormalFrameBundle (n - (k + 1)) X.topBundle.Fiber).TotalSpace

/-- The group acts freely on the simplices of the frames. -/
theorem smulApp_topFrames_injective (c : SimplexCategoryᵒᵖ) (p : (topFrames X).obj c) :
    Function.Injective fun g : (topGroup n k).obj c => smulApp (topGroup n k) (topFrames X) g p :=
  CobordismLow.smulApp_frames_injective (E := X.topBundle.Fiber) c p

/-- The group acts freely on the smoothed frames. -/
theorem smulApp_smoothFrames_injective (c : SimplexCategoryᵒᵖ) (p : X.smoothFrames.obj c) :
    Function.Injective fun g : (topGroup n k).obj c => smulApp (topGroup n k) X.smoothFrames g p :=
  have := X.isModHom_forgetSmoothing
  smulApp_injective_of_equivariant X.forgetSmoothing (smulApp_topFrames_injective X) c p

/-- **Restriction of equivariant maps along forgetting the smoothings is a weak homotopy
equivalence** when forgetting is one and the smoothed frames form a Kan complex. -/
theorem isWeakEquivalence_precomp_forgetSmoothing [SSet.KanComplex X.smoothFrames]
    (hw : IsWeakEquivalence X.forgetSmoothing) (Y : SSet.{0}) [ModObj (topGroup n k) Y]
    [IsModHom (topGroup n k) X.forgetSmoothing] :
    IsWeakEquivalence (equivariantHom.precomp (Y := Y)
      (equivariantVertex (G := (topGroup n k)) X.forgetSmoothing)) :=
  have : SSet.KanComplex (topFrames X) := extSing.kanComplex _
  isWeakEquivalence_precomp_of_free X.forgetSmoothing (smulApp_topFrames_injective X) hw Y

/-- **Forgetting the smoothings on pairs is a weak homotopy equivalence**: over a Kan complex `A`
with a map to the equivariant maps from the smoothed frames to `F`, the map of homotopy pullbacks
given by restriction along forgetting of the equivariant maps to `Fb`. -/
theorem isWeakEquivalence_hoPullback_map_forgetSmoothing [SSet.KanComplex X.smoothFrames]
    (hw : IsWeakEquivalence X.forgetSmoothing) [IsModHom (topGroup n k) X.forgetSmoothing]
    {A F Fb : SSet.{0}} [ModObj (topGroup n k) F] [ModObj (topGroup n k) Fb] [SSet.KanComplex A]
    [SSet.KanComplex F] [SSet.KanComplex Fb]
    {r : A ⟶ (equivariantHom (topGroup n k) X.smoothFrames F).toSSet}
    {j : (equivariantHom (topGroup n k) X.smoothFrames Fb).toSSet ⟶
      (equivariantHom (topGroup n k) X.smoothFrames F).toSSet}
    {j' : (equivariantHom (topGroup n k) (topFrames X) Fb).toSSet ⟶
      (equivariantHom (topGroup n k) X.smoothFrames F).toSSet}
    (hr : r ≫ 𝟙 _ = 𝟙 A ≫ r)
    (hj : j' ≫ 𝟙 _ =
      equivariantHom.precomp (equivariantVertex (G := (topGroup n k)) X.forgetSmoothing) ≫ j) :
    IsWeakEquivalence (hoPullback.map (𝟙 A)
      (equivariantHom.precomp (equivariantVertex (G := (topGroup n k)) X.forgetSmoothing)) (𝟙 _)
      hr hj) :=
  have := kanComplex_equivariantHom (smulApp_topFrames_injective X) Fb
  have := kanComplex_equivariantHom (smulApp_smoothFrames_injective X) Fb
  have := kanComplex_equivariantHom (smulApp_smoothFrames_injective X) F
  isWeakEquivalence_hoPullback_map (isWeakEquivalence_id A)
    (isWeakEquivalence_precomp_forgetSmoothing X hw Fb) hr hj

end CobordismSingularities.Structured
