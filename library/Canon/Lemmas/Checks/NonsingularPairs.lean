/-
A variety in a product of two Grassmannians is nonsingular exactly when its local rings are regular.
-/
import Canon.Lemmas.Checks.NonsingularPoints
import Canon.Lemmas.FurtherTheory.Grassmannian.ClopenPart
import Canon.Lemmas.FurtherNotions.WeightFiltration.Pairs.Retract

/-!
# Nonsingular varieties in a product of two Grassmannians

A closed subvariety of a product of two Grassmannians is nonsingular in the sense of
`Module.Grassmannian.IsNonsingularPair`, that is, the coframes of its points form a complex
submanifold, exactly when the local rings of the variety of the coframes are regular.

## Main definitions

* `Checks.SmoothPoints.coframePoints S`: the coframes of the points of `S`, as points of an affine
  space.

## Main results

* `Checks.SmoothPoints.isNonsingularPair_iff_isRegularLocalRing`.
-/

open MvPolynomial Topology Filter Module.Grassmannian FurtherNotions.WeightFiltration

namespace Checks.SmoothPoints

variable {n a b : ℕ}
  {S : Set (Module.Grassmannian ℂ (Fin n → ℂ) a × Module.Grassmannian ℂ (Fin n → ℂ) b)}

/-- The pairs of coframes of the points of `S`, as points of an affine space with the entries of the
matrices as coordinates. -/
def coframePoints
    (S : Set (Module.Grassmannian ℂ (Fin n → ℂ) a × Module.Grassmannian ℂ (Fin n → ℂ) b)) :
    Set ((Fin a ⊕ Fin b) × Fin n → ℂ) :=
  {x | (fun i j => x (i, j)) ∈ coframeSpace S}

/-- Near a coframe of a point of a closed variety, the coframes are given by the polynomials that
vanish at all of them. -/
theorem eventually_mem_coframePoints (hS : IsZariskiClosedPair S)
    {x : (Fin a ⊕ Fin b) × Fin n → ℂ} (hx : x ∈ coframePoints S) :
    ∀ᶠ y in 𝓝 x, (∀ p ∈ vanishingIdeal ℂ (coframePoints S), eval y p = 0) →
      y ∈ coframePoints S := by
  obtain ⟨P, hP⟩ := hS
  obtain ⟨W, hW, h₁, h₂⟩ := hx
  have hcont : Continuous fun (y : (Fin a ⊕ Fin b) × Fin n → ℂ) i j => y (i, j) :=
    continuous_pi fun i => continuous_pi fun j => continuous_apply (i, j)
  filter_upwards [(FurtherTheory.isOpen_independentRows.preimage hcont).mem_nhds
    ⟨h₁.linearIndependent, h₂.linearIndependent⟩] with y hy hp
  obtain ⟨W₁, hW₁⟩ := FurtherTheory.exists_isCoframe_rowForm hy.1
  obtain ⟨W₂, hW₂⟩ := FurtherTheory.exists_isCoframe_rowForm hy.2
  refine ⟨(W₁, W₂), (hP _ _ _ hW₁ hW₂).2 fun p hpP => ?_, hW₁, hW₂⟩
  obtain ⟨q, hq⟩ := FurtherTheory.exists_eval_pairCoord p
  refine (hq fun i j => y (i, j)).symm.trans (hp q fun z ⟨W', hW', h₁', h₂'⟩ => ?_)
  rw [aeval_eq_eval]
  exact (hq fun i j => z (i, j)).trans ((hP _ _ _ h₁' h₂').1 hW' p hpP)

/-- **A closed variety of pairs of subspaces is nonsingular exactly when its coframes are
nonsingular points of an algebraic variety**: their local rings are regular. -/
theorem isNonsingularPair_iff_isRegularLocalRing (hS : IsZariskiClosedPair S) :
    IsNonsingularPair S ↔ ∀ x ∈ coframePoints S,
      ∀ (m : Ideal (MvPolynomial ((Fin a ⊕ Fin b) × Fin n) ℂ ⧸ vanishingIdeal ℂ (coframePoints S)))
        [m.IsPrime], m.comap (Ideal.Quotient.mk _) = RingHom.ker (eval x) →
          IsRegularLocalRing (Localization.AtPrime m) := by
  let e : ((Fin a ⊕ Fin b) × Fin n → ℂ) ≃L[ℂ] (Fin a ⊕ Fin b → Fin n → ℂ) :=
    (LinearEquiv.curry ℂ ℂ _ _).toContinuousLinearEquiv
  rw [isNonsingularPair_iff_isSubmanifoldAt]
  refine ⟨fun h x hx m _ hm => isRegularLocalRing hx (eventually_mem_coframePoints hS hx) hm
    (IsSubmanifoldAt.preimage e (h _ hx)), fun h A hA => ?_⟩
  have hx : e.symm A ∈ coframePoints S := hA
  obtain ⟨m, hmp, hm⟩ := exists_pointIdeal (J := vanishingIdeal ℂ (coframePoints S))
    (w := e.symm A) fun p hp => hp _ hx
  exact IsSubmanifoldAt.preimage e.symm
    (isSubmanifoldAt hx (eventually_mem_coframePoints hS hx) hm (h _ hx m hm))

end Checks.SmoothPoints
