/-
Decorated cobordisms induce maps of state spaces.
-/
import Canon.Lemmas.CGP.GluingAssociative
import Canon.Lemmas.CGP.UnionMapExists

/-!
# The maps of the universal construction exist

A pairing with `N` read after gluing a decorated cobordism `Q` to the fillings is a pairing with a
gluing of `Q` and `N`, by the associativity of gluing and the invariance of `Z` under
diffeomorphisms.  So gluing with `Q` descends to the state spaces, for decorated surfaces of every
genus.  A closed decorated cobordism is not assumed to have one value of `Z` only.  The map depends on the diffeomorphism class of `Q` only.

## Main results

* `CGP.exists_isStateMap`: a decorated cobordism has a map `V`.
* `CGP.IsStateMap.of_isDiffeomorphic`: diffeomorphic decorated cobordisms have the same maps `V`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB Set

noncomputable section

namespace CGP

variable {r : ℕ} [NeZero r] {R S T U : DecoratedSurface r}

/-- **The map `V(Q)` exists**, for every decorated cobordism `Q`. -/
theorem exists_isStateMap (Q : DecoratedCobordism S T) :
    ∃ f : StateSpace r S →ₗ[ℂ] StateSpace r T, IsStateMap Q f := by
  choose X hX using fun M : Filling S => M.2.exists_isGluing Q
  let g : Filling S → Filling T := fun M => ⟨M.1, X M⟩
  refine ⟨Submodule.mapQ _ _ (Finsupp.lmapDomain ℂ ℂ g) fun x hx =>
    mapDomain_mem_stateKernel_of_pairingValues (g := g) (fun E' hE' N => ?_)
      (fun M M' h E' N z hz => ?_) hx, fun E hE W Y hY => ?_⟩
  · obtain ⟨N₀, hN₀⟩ := Q.exists_isGluing N
    refine ⟨E', hE', N₀, fun M => ?_⟩
    obtain ⟨Z, hZ⟩ := (X M).exists_isGluing N
    rw [pairingValues_eq N₀ M ((hX M).assoc hN₀ hZ), pairingValues_eq N (g M) hZ]
  · exact (hz (g M)).2 _ ((hX M).isDiffeomorphic_congr h (.refl Q) (hX ⟨M.1, M'⟩))
  · refine (Submodule.mapQ_apply _ _ _ _).trans ?_
    exact (congrArg (Submodule.Quotient.mk (p := stateKernel T)) Finsupp.mapDomain_single).trans
      ((hX ⟨⟨E, hE⟩, W⟩).isDiffeomorphic hY).mk_eq_mk

/-- Diffeomorphic decorated cobordisms have the same maps `V`. -/
theorem IsStateMap.of_isDiffeomorphic {Q Q' : DecoratedCobordism S T}
    {f : StateSpace r S →ₗ[ℂ] StateSpace r T} (hf : IsStateMap Q f) (h : Q.IsDiffeomorphic Q') :
    IsStateMap Q' f := fun E _ W Y hY => by
  obtain ⟨X, hX⟩ := W.exists_isGluing Q
  exact (hf E W X hX).trans (hX.isDiffeomorphic_congr (.refl W) h hY).mk_eq_mk

end CGP
