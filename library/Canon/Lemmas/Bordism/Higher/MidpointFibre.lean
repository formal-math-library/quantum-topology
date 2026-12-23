/-
Every object of the bordisms cut along one direction is a closed manifold.
-/
import Canon.Lemmas.Bordism.Higher.MidpointFunctor

/-!
# The closed manifold of an object

The fibre of an object of the bordisms cut along one direction over the midpoint of its interval is
a closed manifold.  It is the value of the object under the comparison with the category of
bordisms.

## Main results

* `HigherBord.OneBord.exists_isEmbeddedClosedManifold`: every object has exactly one fibre, up to
  diffeomorphism.
-/

open scoped Manifold ContDiff

namespace HigherBord.OneBord

/-- **The fibre of an object over the midpoint of its interval is a closed manifold.**  It is unique
up to a diffeomorphism that carries one embedding to the other. -/
theorem exists_isEmbeddedClosedManifold {k : ℕ} (x : (OneBord k).Obj) :
    ∃ (M : Unoriented.BordismB.ClosedManifold k) (j : M.carrier → TotalInf 1 0),
      @PBordGamma.IsEmbeddedClosedManifold k 0 _ x M j ∧
        ∀ (M' : Unoriented.BordismB.ClosedManifold k) (j' : M'.carrier → TotalInf 1 0),
          @PBordGamma.IsEmbeddedClosedManifold k 0 _ x M' j' →
            ∃ φ : M'.carrier ≃ₘ^∞⟮𝓡 k, 𝓡 k⟯ M.carrier, j ∘ φ = j' := by
  obtain ⟨j, hj, -⟩ := isMidpointFibreFunctor_edgeValues k
  exact ⟨_, j x, hj x, fun M' j' h => (h.exists_diffeomorph (hj x)).imp fun _ h => funext h⟩

end HigherBord.OneBord
