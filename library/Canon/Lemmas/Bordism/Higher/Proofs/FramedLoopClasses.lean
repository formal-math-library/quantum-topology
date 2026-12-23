import Canon.Bordism.Higher.ClosedFramedManifold.Witnesses.FramedLoopCategory

/-!
# Closed framed manifolds as `n`-morphisms from the unit to itself

In a framed bordism category the loops at a unit that are a given closed framed manifold are
exactly one path component of the looping, so a closed framed manifold is one `n`-morphism from
the unit to itself up to paths.  A family of linear isomorphisms onto the tangent spaces that is
not continuous is no loop.

## Main results

* `HigherBord.PBordFrGamma.continuous_iff_existsUnique_isClosedFramedLoop`
-/

universe w

open CategoryTheory Simplicial Opposite Bundle HigherCat
open scoped Manifold ContDiff

namespace HigherBord

variable {n : ℕ} [NeZero n] {M : Type} [TopologicalSpace M] [T2Space M]
  [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [CompactSpace M] [BoundarylessManifold (𝓡∂ n) M]
  {F : (x : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡∂ n) x}

/-- **A closed framed manifold is an `n`-morphism from the unit to itself.**  A family `F` of
linear isomorphisms from `ℝ^n` onto the tangent spaces of a closed manifold `M` is a framing
exactly if, in a framed bordism category and at the unit that an empty tuple of bordisms gives,
there is exactly one path component whose loops are those that are `M` with `F`. -/
theorem PBordFrGamma.continuous_iff_existsUnique_isClosedFramedLoop
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{w} n} {k : frGammaLift.{w} n ⟶ B}
    (hk : IsFramedBordismCategory k) (e : ((frGammaLift.{w} n).obj (0 : ℕ)).Obj) :
    (Continuous fun q : M × EuclideanSpace ℝ (Fin n) =>
        (⟨q.1, F q.1 q.2⟩ : TangentBundle (𝓡∂ n) M)) ↔
      ∃! c, ∀ γ, PBordFrGamma.IsClosedFramedLoop k
        (b := ((k.app (0 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌) e) γ M F ↔
          SSet.π₀.mk γ = c := by
  refine ⟨fun hF => ?_, fun ⟨c, hc, _⟩ => ?_⟩
  · obtain ⟨γ₀, h₀⟩ := exists_loop_isClosedFramedManifold hF e
    obtain ⟨_, _, c, -, -, hc⟩ := id hk
    refine ⟨SSet.π₀.mk (NUpleSimplicialSpace.objMap ((nFoldLoopGammaMap n (Functor.whiskerRight k
        (NUpleSimplicialSpace.extensionFunctor n)) rfl).app (1 : ℕ)) γ₀), fun γ =>
      ⟨fun ⟨_, δ, hδ, h⟩ => h.trans (π₀_mk_eq_of_isLoopImage k (fun m K => (hc m).2.1.2.1 K.unop)
        (hk.isWeakEquivalence_toUnit_obj_zero _) hδ ⟨e, rfl, γ₀, h₀, rfl⟩), fun h =>
        ⟨hk, _, ⟨e, rfl, γ₀, h₀, rfl⟩, h⟩⟩, fun c hc => ?_⟩
    exact ((hc _).1 ⟨hk, _, ⟨e, rfl, γ₀, h₀, rfl⟩, rfl⟩).symm
  · obtain ⟨γ, rfl⟩ := SSet.π₀.mk_surjective c
    obtain ⟨-, _, ⟨_, _, _, h, -⟩, -⟩ := (hc γ).2 rfl
    exact h.2.1

end HigherBord
