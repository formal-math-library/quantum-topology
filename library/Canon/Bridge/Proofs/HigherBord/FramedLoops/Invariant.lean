import Canon.Bordism.Higher.BordFrGamma
import Canon.Bordism.Higher.ClosedFramedManifold.Witnesses.FramedLoopCategory
import Canon.Manifold.ClosedTangentFramed

/-!
# Closed framed manifolds in completions of the framed bordisms

In every completion of a replacement of the framed bordisms the levels over the empty pointed set
are weakly contractible.  So every closed framed manifold is a loop at the image of every empty
tuple, and any two such loops lie in one component of the looping.

## Main results

* `HigherBord.isWeakEquivalence_toUnit_completion_zero`
* `HigherBord.exists_unique_isLoopImage`
* `HigherBord.exists_unique_isClosedFramedLoop_of_isFramedBordismCategory`
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace
open scoped Manifold ContDiff

noncomputable section

namespace HigherBord

variable {n : ℕ}

/-- The levels at the empty pointed set of a completion of a replacement of the framed bordisms
are weakly contractible. -/
theorem isWeakEquivalence_toUnit_completion_zero {P' B : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}
    (j : frGammaLift.{w} n ⟶ P') (i : P' ⟶ B)
    (hj : ∀ m K, IsWeakEquivalence ((j.app m).app K)) (hi : ∀ m, IsCompletion (i.app m))
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (toUnit ((B.obj (0 : ℕ)).obj K)) :=
  IsFramedBordismCategory.isWeakEquivalence_toUnit_obj_zero ⟨P', j, i, rfl, hj, hi⟩ K

variable [NeZero n]

/-- In a completion of a replacement of the framed bordisms every closed framed manifold is a
loop at the image of every empty tuple, and any two such loops lie in one component of the
looping. -/
theorem exists_unique_isLoopImage {P' B : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}
    (j : frGammaLift.{w} n ⟶ P') (i : P' ⟶ B)
    (hj : ∀ m K, IsWeakEquivalence ((j.app m).app K)) (hi : ∀ m, IsCompletion (i.app m))
    (e : ((frGammaLift.{w} n).obj (0 : ℕ)).Obj)
    (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] [CompactSpace M]
    [BoundarylessManifold (𝓡∂ n) M]
    (F : (x : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡∂ n) x)
    (hF : Manifold.IsTangentFraming F) :
    let b : (B.obj (0 : ℕ)).Obj :=
      (((j ≫ i).app (0 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌) e
    (∃ γ, PBordFrGamma.IsLoopImage (j ≫ i) (b := b) γ M F) ∧
      ∀ γ γ', PBordFrGamma.IsLoopImage (j ≫ i) (b := b) γ M F →
        PBordFrGamma.IsLoopImage (j ≫ i) (b := b) γ' M F →
          SSet.π₀.mk γ = SSet.π₀.mk γ' := by
  intro b
  refine ⟨?_, fun γ γ' h h' => π₀_mk_eq_of_isLoopImage (j ≫ i)
    (fun m K => (hi m).2.1.2.1 K.unop)
    (isWeakEquivalence_toUnit_completion_zero j i hj hi _) h h'⟩
  obtain ⟨γ₀, hγ₀⟩ := exists_loop_isClosedFramedManifold hF.1 e
  exact ⟨_, e, rfl, γ₀, hγ₀, rfl⟩

/-- In every framed bordism category every closed framed manifold is a loop at the image of
every empty tuple, and any two such loops lie in one component of the looping. -/
theorem exists_unique_isClosedFramedLoop_of_isFramedBordismCategory
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{w} n} (k : frGammaLift.{w} n ⟶ B)
    (hk : IsFramedBordismCategory k) (e : ((frGammaLift.{w} n).obj (0 : ℕ)).Obj)
    (M : Manifold.ClosedTangentFramed (𝓡∂ n)) :
    let b : (B.obj (0 : ℕ)).Obj := ((k.app (0 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌) e
    (∃ γ, PBordFrGamma.IsClosedFramedLoop k (b := b) γ M.carrier M.framing) ∧
      ∀ γ γ', PBordFrGamma.IsClosedFramedLoop k (b := b) γ M.carrier M.framing →
        PBordFrGamma.IsClosedFramedLoop k (b := b) γ' M.carrier M.framing →
          SSet.π₀.mk γ = SSet.π₀.mk γ' := by
  obtain ⟨P', j, i, rfl, hj, hi⟩ := hk
  obtain ⟨⟨γ, hγ⟩, huniq⟩ :=
    exists_unique_isLoopImage j i hj hi e M.carrier M.framing M.isTangentFraming
  refine ⟨⟨γ, ⟨P', j, i, rfl, hj, hi⟩, γ, hγ, rfl⟩, ?_⟩
  rintro γ γ' ⟨-, δ, hδ, e₁⟩ ⟨-, δ', hδ', e₂⟩
  exact e₁.trans ((huniq δ δ' hδ hδ').trans e₂.symm)

end HigherBord
