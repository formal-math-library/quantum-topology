/-
The cells with incoming circles in place of the closed boundary.
-/
import Canon.Lemmas.ChainFactorization.CircleResolution.Proofs.Incoming
import Canon.Lemmas.ChainFactorization.CircleResolution.Unions
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.CircleReplacement

/-!
# Resolutions of circles for the cells

The category of the cells of surfaces is quasi-isomorphic to the category on the unions of open
boundaries and resolutions of circles among its twisted complexes.

## Main results

* `ChainFactorization.CircleResolution.isHomologyIso_leftComp_circleArrow`,
  `ChainFactorization.CircleResolution.isHomologyIso_rightComp_circleArrow`
* `ChainFactorization.CircleResolution.joined_openClosed`
-/

universe u

noncomputable section

namespace ChainFactorization.CircleResolution

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory MarkedCategory TwistedComplexes
  FurtherNotions.OpenCategory FurtherNotions.OpenClosedModuli

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u}

theorem exists_hasRank_tensor (X Y : TwistedComplexes.{u} K (OpenClosed K d L)) :
    (∃ r, Twisted.HasRank X r) → (∃ r, Twisted.HasRank Y r) → ∃ r, Twisted.HasRank (tensorObj X Y) r
  | ⟨_, hr⟩, ⟨_, hs⟩ => ⟨_, hr.tensor hs⟩

/-- Composition with the unions of annuli is a quasi-isomorphism on the morphisms to `Z`. -/
theorem isHomologyIso_leftComp_circleArrow (b : L) (s : OpenClosedBoundary L)
    (Z : OpenClosed K d L) : IsHomologyIso
      (ChainDGCategory.d (circleArrow (F := OpenClosed.mk) closed_annuli s).target
        ((inclusion.{u} K (OpenClosed K d L)).obj Z))
      (ChainDGCategory.d (circleArrow (F := OpenClosed.mk) closed_annuli s).source _)
      (Linear.leftComp K _ (circleArrow (F := OpenClosed.mk) closed_annuli s).hom) :=
  ClosedArrow.isHomologyIso_leftComp_power exists_hasRank_tensor closed_annuli
    ⟨_, hasRank_closedResolution⟩ ⟨fun _ => 0, hasRank_inclusion _ _⟩
    ⟨fun _ => 0, hasRank_inclusion _ _⟩ _ fun _ ⟨_, hX⟩ =>
      isHomologyIso_leftComp_union hX closed_annuli fun _ => isHomologyIso_leftComp_annuli b _ Z

/-- Composition with the unions of annuli is a quasi-isomorphism on the morphisms from complexes of
open boundaries. -/
theorem isHomologyIso_rightComp_circleArrow {W : TwistedComplexes.{u} K (OpenClosed K d L)}
    (hW : HasOpenSummands W) {ρ : W.obj.ι → ℕ} (hρ : Twisted.HasRank W ρ)
    (s : OpenClosedBoundary L) : IsHomologyIso
      (ChainDGCategory.d W (circleArrow (F := OpenClosed.mk) closed_annuli s).source)
      (ChainDGCategory.d W (circleArrow (F := OpenClosed.mk) closed_annuli s).target)
      (Linear.rightComp K W (circleArrow (F := OpenClosed.mk) closed_annuli s).hom) :=
  ClosedArrow.isHomologyIso_rightComp_power exists_hasRank_tensor closed_annuli
    ⟨_, hasRank_closedResolution⟩ ⟨fun _ => 0, hasRank_inclusion _ _⟩
    ⟨fun _ => 0, hasRank_inclusion _ _⟩ _ fun _ ⟨_, hX⟩ => isHomologyIso_rightComp_union hW hρ hX

variable {I : Type u} {o : OpenClosedBoundary L} {T : I → Set (OpenClosedBoundary L)}
  {V : I → MorphismProperty (OpenClosed K d L)}

/-- The cells are quasi-isomorphic to the category on the unions of open boundaries and resolutions
of circles, with classes of morphisms between open boundaries. -/
theorem joined_openClosed (b : L) (hV : ∀ i, IsHomological K (V i))
    {x : ObjectFamily K (TwistedComplexes.{u} K (OpenClosed K d L))
      (OpenClosedBoundary.union (Λ := L))}
    (ho : IsSelfUnit (R := K) (⟨o⟩ : OpenClosed K d L)) (hx' : IsSelfUnit (R := K) (x.obj o))
    (hx : ∀ s, ClosedIso (power (closedResolution K d L) s.numClosed
      ((inclusion K (OpenClosed K d L)).obj ⟨withCircles s 0⟩)) (x.obj s))
    (h₀ : o.numClosed = 0) (hT : ∀ i, ∀ s ∈ T i, s.numClosed = 0) :
    Joined (ofClasses OpenClosed.mk ho T hV)
      (ofFamily x hx' T fun i => isHomological_classOf (hV i)) := by
  refine joined_of_circle (F := OpenClosed.mk) (fun _ _ => rfl)
    ⟨fun _ _ => congrArg OpenClosed.boundary, fun X => ⟨X.boundary, rfl⟩⟩ hV closed_annuli ho hx' hx
    (isHomologyIso_leftComp_circleArrow b) (fun s t => ?_) h₀ hT
  obtain ⟨ρ, hρ⟩ := exists_hasRank_power (R := K) ⟨_, hasRank_closedResolution⟩
    ⟨fun _ => 0, hasRank_inclusion (⟨withCircles s 0⟩ : OpenClosed K d L) _⟩ s.numClosed
  exact ClosedArrow.isHomologyIso_rightComp_of_iso (hx s).symm (isHomologyIso_rightComp_circleArrow
    (hasOpenSummands_closedResolution.power (hasOpenSummands_inclusion ⟨⟨withCircles s 0⟩, rfl⟩) _)
      hρ t)

end ChainFactorization.CircleResolution
