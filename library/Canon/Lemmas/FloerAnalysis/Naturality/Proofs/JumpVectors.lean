/-
Characteristic vectors given by the jumps of triply periodic domains across one family.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Maslov.TripleSignature
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.DegreeBoundary
import Canon.Lemmas.FloerTheory.AbsoluteGrading.PermutedBoundary
import Canon.Lemmas.FloerAnalysis.Naturality.TripleAdmissible

/-!
# Characteristic vectors from jumps

Where the second and the third family of a triple-diagram do not meet in homology, twice every
integral combination of the jumps of triply periodic domains across the first family is a
characteristic vector.  It is zero on the domains of the last two families.

## Main definition

* `FloerAnalysis.jumpVector`: the vector with given coefficients.

## Main results

* `FloerAnalysis.jumpVector_apply`: its values.
* `FloerAnalysis.jumpVector_eq_zero_of_isDoublyPeriodicDomain`: it is zero on the domains of the
  last two families.
-/

open Set Topology HeegaardFloer HeegaardFloer.CurveFamily FloerTheory.AbsoluteGrading

noncomputable section

namespace FloerAnalysis

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b c : Fin d → Circle → S} {z : S} {P P' : S → ℤ} {ja jb jc ja' jb' jc' : Fin d → ℤ}

/-- **The jumps across the first family** depend only on the values off the circles. -/
theorem HasPeriodicBoundary.first_eq (hT : IsPointedTriple a b c z)
    (h : HasPeriodicBoundary a b c z P ja jb jc) (h' : HasPeriodicBoundary a b c z P' ja' jb' jc')
    (he : EqOn P P' (offTriple a b c)) : ja = ja' := by
  have : Nonempty S := ⟨z⟩
  refine funext fun i => (h.2.2.1 i).eq_of_eqOn (U := offTriple b a c)
    ((hasFreeSides_of_isPointedTriple hT.swap).1 i) (h'.2.2.1 i) ?_
  rwa [offTriple, union_comm (Manifold3.circleSet b)]

open Classical in
/-- Twice the sum of the jumps of a triply periodic domain across the circles of the first family
with the coefficients `w`, and zero for other functions. -/
def jumpSum (a b c : Fin d → Circle → S) (z : S) (w : Fin d → ℤ) (P : S → ℤ) : ℤ :=
  if h : IsTriplyPeriodicDomain a b c z P then 2 * (h.choose ⬝ᵥ w) else 0

theorem jumpSum_eq (hT : IsPointedTriple a b c z) (h : HasPeriodicBoundary a b c z P ja jb jc)
    (w : Fin d → ℤ) : jumpSum a b c z w P = 2 * (ja ⬝ᵥ w) := by
  have h' : IsTriplyPeriodicDomain a b c z P := ⟨ja, jb, jc, h⟩
  obtain ⟨_, _, hc⟩ := h'.choose_spec
  rw [jumpSum, dif_pos h', hc.first_eq hT h fun _ _ => rfl]

variable (hT : IsPointedTriple a b c z) (h0 : ∀ i j, algebraicIntersection (b i) (c j) = 0)
  (w : Fin d → ℤ)

/-- **The characteristic vector with the coefficients** `w`. -/
def jumpVector : CharacteristicVector a b c z :=
  .ofPairing h0 (jumpSum a b c z w) (fun _ h => dif_neg h)
    (fun P Q ⟨ja, jb, jc, hP⟩ ⟨ja', jb', jc', hQ⟩ => by
      have h := hP.combination 1 1 hQ
      simp only [one_smul] at h
      rw [jumpSum_eq hT hP, jumpSum_eq hT hQ, jumpSum_eq hT h, add_dotProduct, mul_add])
    (fun P Q ⟨ja, jb, jc, hP⟩ ⟨ja', jb', jc', hQ⟩ h => by
      rw [jumpSum_eq hT hP, jumpSum_eq hT hQ, hP.first_eq hT hQ h])
    fun P ⟨ja, jb, jc, hP⟩ => jumpSum_eq hT hP w ▸ even_two_mul _

variable {w}

theorem jumpVector_apply (h : HasPeriodicBoundary a b c z P ja jb jc) :
    jumpVector hT h0 w P = 2 * (ja ⬝ᵥ w) :=
  jumpSum_eq hT h w

/-- **The vector is zero where the first family does not count**: on the domains that agree off the
circles with a function that is locally constant off the last two families. -/
theorem jumpVector_eq_zero (hP : IsTriplyPeriodicDomain a b c z P) {W : S → ℤ}
    (hW : ∀ q ∉ Manifold3.circleSet b ∪ Manifold3.circleSet c, ∀ᶠ y in 𝓝 q, W y = W q)
    (he : EqOn P W (offTriple a b c)) : jumpVector hT h0 w P = 0 := by
  have : Nonempty S := ⟨z⟩
  obtain ⟨ja, jb, jc, hP⟩ := hP
  have hW0 : ∀ i, HasCircleJump W
      (otherCircles a (Manifold3.circleSet b ∪ Manifold3.circleSet c) i) (a i) 0 := fun i => by
    refine hasCircleJump_of_forall_hasJump fun θ hθ => ?_
    have ht := tendsto_sidePoint (a i) θ
    have hev := hW (a i (Circle.exp θ)) fun h => hθ (.inl h)
    filter_upwards [(ht.eventually hev).filter_mono nhdsWithin_le_nhds,
      ((ht.comp (continuous_neg.tendsto' 0 0 neg_zero)).eventually hev).filter_mono
        nhdsWithin_le_nhds] with ε h h'
    exact sub_eq_zero.2 (h.trans h'.symm)
  have hj : ja = 0 := funext fun i => (hP.2.2.1 i).eq_of_eqOn (U := offTriple b a c)
    ((hasFreeSides_of_isPointedTriple hT.swap).1 i) (hW0 i) (by
      rwa [offTriple, union_comm (Manifold3.circleSet b)])
  rw [jumpVector_apply hT h0 hP, hj, zero_dotProduct, mul_zero]

/-- **The vector is zero on the domains of the last two families.** -/
theorem jumpVector_eq_zero_of_isDoublyPeriodicDomain (hP : IsDoublyPeriodicDomain b c z P) :
    jumpVector hT h0 w P = 0 :=
  jumpVector_eq_zero hT h0 (hT.isTriplyPeriodicDomain.2.1 hP) (fun _ hq =>
    DomainBoundary.eventually_eq_of_regions
      (DomainBoundary.isClosed_curves
        (Diag.isCurveFamily_of_isSmoothEmbedding hT.2.2.1.1 hT.2.2.1.2.1))
      (DomainBoundary.isClosed_curves
        (Diag.isCurveFamily_of_isSmoothEmbedding hT.2.2.2.1.1 hT.2.2.2.1.2.1))
      (DomainBoundary.eq_on_regions_of_isPeriodicDomain hP) hq) fun _ _ => rfl

end FloerAnalysis

end
