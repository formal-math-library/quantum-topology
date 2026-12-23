/-
The sign of a rigid curve for a general test of frames.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Sign

/-!
# Signs with a test of frames

The sign of a rigid curve with boundary on a threefold asks that frames along the boundary close up
in a spin structure.  On a threefold with several components, or without a base frame, it is enough
to know which loops of frames close up.

## Main definitions

* `BareCurves.IsSpinTest closes`: the tests that tell which loops of frames lift to a spin
  structure.
* `BareCurves.HasSignFor J i closes u σ`: the sign.

## Main result

* `BareCurves.hasSign_iff_hasSignFor`: for the test of a spin structure it is `SkeinCount.HasSign`.
-/

open Manifold Set SkeinCount SingularInstanton
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M}

/-- The predicate `closes` tells the loops of frames that lift to a double covering of the frame
bundle from the others, where the second and the third vector of the frames do not turn once in a
loop that lifts.  In this covering paths have a multiplicative sign, too. -/
structure IsSpinTest (closes : C(Circle, OrientedFrameBundle o) → Prop) : Prop where
  exists_pathSign : ∃ s : ∀ x y : OrientedFrameBundle o, Path x y → ℤˣ,
    (∀ x y (γ γ' : Path x y), γ.Homotopic γ' → s x y γ = s x y γ') ∧
    (∀ x y z (γ : Path x y) (γ' : Path y z), s x z (γ.trans γ') = s x y γ * s y z γ') ∧
    ∀ c, closes c ↔ s _ _ (FundamentalGroup.circleLoop c) = 1
  of_homotopic : ∀ c c' : C(Circle, OrientedFrameBundle o), c.Homotopic c' → closes c → closes c'
  pow : ∀ (c : C(Circle, OrientedFrameBundle o)) (k : ℤ), closes c →
    closes (c.comp ⟨fun z => z ^ k, continuous_zpow k⟩)
  turn : ∀ (c c' : C(Circle, OrientedFrameBundle o)) (k : ℤ), (∀ z, (c' z).1 = ((c z).1.1, fun l =>
    ⟨(c z).1.1, OrientedFrameBundle.rotatedVec (c z) (finCongr finrank_euclideanSpace_fin.symm 1)
      (finCongr finrank_euclideanSpace_fin.symm 2) (z ^ k) l⟩)) → (closes c' ↔ (closes c ↔ Even k))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S]
  (J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (i : M → X)
  (closes : C(Circle, OrientedFrameBundle o) → Prop) (u : S → X)

/-- The holomorphic curve `u` is cut out transversally and has the sign `σ`, for frames that close
up in the sense of `closes`. -/
def HasSignFor (σ : ℤˣ) : Prop :=
  (∀ p v, curveDeriv (E := E) u p (turn v) = structureAt J (u p) (curveDeriv u p v)) ∧
    ∃ (I : S → E →L[ℝ] E) (f : C((𝓡∂ 2).boundary S, OrientedFrameBundle o))
      (c : Border (S → E) (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E)),
      IsNormalRotation J u I ∧
      (∀ p, i (f p).1.1 = u p ∧ ∃ r > 0,
        frameVector i (f p) 0 = curveDeriv (E := E) u p (EuclideanSpace.single 1 r)) ∧
      (∀ γ : C(Circle, (𝓡∂ 2).boundary S), closes (f.comp γ)) ∧
      IsAdapted J u i I f ∧
      c.IsComplexFraming (normalOperator J u I 1) (fun w p => I p (w p))
        (fun h p => (I p).comp (h p)) (normalSections u i I) (normalForms J u I) (pointForms S E) ∧
      TransportSign (normalOperator J u I) (normalSections u i I) (normalForms J u I)
        (pointForms S E) ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩ c σ

/-- For a compact surface, and an almost complex structure tamed by a symplectic form for which the
threefold is Lagrangian, this is the sign of the curve, with the loops of frames that close up in a
spin structure. -/
theorem hasSign_iff_hasSignFor [FiniteDimensional ℝ E] [ConnectedSpace M]
    {p₀ : OrientedFrameBundle o} (s : SpinStructureB o p₀) (σ : ℤˣ) :
    HasSign J u i s σ ↔ IsAlmostComplexStructure J ∧
      (∃ η : SymplecticForm 𝓘(ℝ, E) X, η.IsTamed J ∧ η.IsLagrangianEmbedding (𝓡 3) i) ∧
      CompactSpace S ∧ HasSignFor J i (fun c => ∀ g : FundamentalGroup (OrientedFrameBundle o) p₀,
        FundamentalGroup.RepresentsLoop g c → s.1 g = 1) u σ := by
  constructor
  · rintro ⟨-, hJ, hη, hS, hu, I, f, c, -, hI, hf, h⟩
    exact ⟨hJ, hη, hS, hu, I, f, c, hI, hf.1, hf.2, h⟩
  · rintro ⟨hJ, hη, hS, hu, I, f, c, hI, hf, hf', h⟩
    exact ⟨fun p => -(I p).comp (I p), hJ, hη, hS, hu, I, f, c, fun _ => (neg_neg _).symm, hI,
      ⟨hf, hf'⟩, h⟩

end BareCurves

end
