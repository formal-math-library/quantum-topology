/-
What Vassiliev's conjecture says about γ_n-equivalence and about the reversal of knots.
-/
import Canon.Lemmas.Braid.GammaGroup.Goussarov
import Canon.Lemmas.Knot.SingularLinkMap
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.VassilievSphere
import Canon.Lemmas.FurtherProofs.NonReversible.Knot

/-!
# Vassiliev's conjecture, γ_n-equivalence and reversal

No Vassiliev invariant separates two knots exactly when they are γ_n-equivalent for every `n`, so
the conjecture that Vassiliev invariants distinguish oriented knots says that knots that are
γ_n-equivalent for every `n` are isotopic.  Some knots are not isotopic to their reverses, so it
also implies that some Vassiliev invariant takes different values on a knot and its reverse; no
such invariant is known.  These are partial results, not proofs of the conjecture.
-/

open scoped Manifold
open Metric

namespace ConjectureProofs.Separation

open Knot

/-- No Vassiliev invariant separates the images in the 3-sphere of two knots of `ℝ³` exactly when
the knots are γ_{n+1}-equivalent for every `n`. -/
theorem forall_isVassilievOfOrderLE_toSphere_iff
    (L₁ L₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    (∀ (A : Type) [AddCommGroup A] (d : ℕ)
      (v : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → A),
      Link.IsVassilievOfOrderLE d v → v L₁.toSphere = v L₂.toSphere) ↔
    ∀ n, Braid.GammaEquivalent (n + 1) L₁ L₂ := by
  refine ⟨fun h n => Braid.gammaEquivalent_succ_iff_forall_isVassilievOfOrderLE.2
    fun A _ v hv => ?_, fun h A _ d v hv =>
      Braid.gammaEquivalent_succ_iff_forall_isVassilievOfOrderLE.1 (h d) A _ hv.comp_toSphere⟩
  choose k hk using fun K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 =>
    K.exists_isotopic_toSphere
  have hkL (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) : v (k L.toSphere) = v L :=
    hv.1 _ _ (Link.isotopic_of_isotopic_toSphere (hk L.toSphere).symm)
  rw [← hkL L₁, ← hkL L₂]
  refine h A n (fun K => v (k K)) (Link.isVassilievOfOrderLE_of_comp_toSphere
    (fun K K' hK => hv.1 _ _ (Link.isotopic_of_isotopic_toSphere
      ((hk K).symm.trans (hK.trans (hk K'))))) ?_)
  simpa only [hkL] using hv

/-- **Vassiliev invariants distinguish oriented knots if and only if knots that are
γ_n-equivalent for every `n` are isotopic.** -/
theorem isotopic_of_forall_isVassilievOfOrderLE_iff_gammaEquivalent :
    (∀ K₁ K₂ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      (∀ (A : Type) [AddCommGroup A] (d : ℕ)
        (v : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → A),
        Link.IsVassilievOfOrderLE d v → v K₁ = v K₂) → K₁.IsotopicB K₂) ↔
    ∀ L₁ L₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      (∀ n, Braid.GammaEquivalent (n + 1) L₁ L₂) → L₁.IsotopicB L₂ := by
  refine ⟨fun h L₁ L₂ hL => Link.isotopic_of_isotopic_toSphere
    (h _ _ ((forall_isVassilievOfOrderLE_toSphere_iff L₁ L₂).2 hL)), fun h K₁ K₂ hK => ?_⟩
  obtain ⟨L₁, h₁⟩ := K₁.exists_isotopic_toSphere
  obtain ⟨L₂, h₂⟩ := K₂.exists_isotopic_toSphere
  refine h₁.trans ((h L₁ L₂ ((forall_isVassilievOfOrderLE_toSphere_iff L₁ L₂).1
    fun A _ d v hv => ?_)).toSphere.trans h₂.symm)
  rw [← hv.1 _ _ h₁, ← hv.1 _ _ h₂]
  exact hK A d v hv

/-- **If Vassiliev invariants distinguish oriented knots, then one of them tells some knot from its
reverse.** -/
theorem exists_isVassilievOfOrderLE_ne_reverse
    (h : ∀ K₁ K₂ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      (∀ (A : Type) [AddCommGroup A] (d : ℕ)
        (v : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → A),
        Link.IsVassilievOfOrderLE d v → v K₁ = v K₂) → K₁.IsotopicB K₂) :
    ∃ (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (A : Type)
      (_ : AddCommGroup A) (d : ℕ)
      (v : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → A),
      Link.IsVassilievOfOrderLE d v ∧ v K ≠ v K.reverse := by
  obtain ⟨k, hk⟩ := FurtherProofs.NonReversible.exists_not_isotopic_reverse
  by_contra! hv
  exact hk (h _ _ fun A _ d v => hv _ A _ d v)

end ConjectureProofs.Separation
