/-
Four joined arcs are not related by the spheres and the tori alone.
-/
import Canon.Lemmas.BarNatan.EmbeddedLocal.Coefficients
import Canon.Lemmas.BarNatan.EmbeddedLocal.FourArcs

/-!
# The coefficients of four joined arcs

The four surfaces of `joinedArcs` have no closed components, and the first one is isotopic to none
of the others.

## Main results

* `RefinedNotions.EmbeddedLocal.closedPieces_joinedArcs`: there are no closed components.
* `RefinedNotions.EmbeddedLocal.coeff_joinedHom`: the first surface occurs once in the combination of
  the relation `4Tu`.
-/

open Set Metric CategoryTheory BarNatan BarNatan.CylinderCobordism BarNatan.EmbeddedCob3
open BarNatan.Underlying

noncomputable section

namespace RefinedNotions.EmbeddedLocal

/-- Every component of the surfaces has a boundary. -/
theorem closedPieces_joinedArcs (k : ℕ) : closedPieces (joinedArcs k) = ∅ := by
  refine eq_empty_of_forall_notMem fun P hP => ?_
  obtain ⟨⟨⟨w, t⟩, hq, rfl⟩, hint⟩ := hP
  have h1 : Complex.I ^ k * ((-Complex.I) ^ k * w) = w := by
    rw [← mul_assoc, ← mul_pow]
    simp
  rw [← h1, turn_mem_joinedArcs_iff] at hq
  obtain ⟨v, s, hs, hv⟩ := exists_mem_connectedComponentIn_joinedArcs hq
  have h2 := turn_mem_connectedComponentIn k hv
  simp only [h1] at h2
  have h := (hint h2).2
  rcases hs with rfl | rfl
  · exact lt_irrefl _ h.1
  · exact lt_irrefl _ h.2

/-- Only the first surface joins the first two arcs. -/
theorem joinedHom_ne {k : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 3) : joinedHom k ≠ joinedHom 0 := by
  intro e
  obtain ⟨H, ε, hε, hH, hs, -, hHC⟩ : BoundaryIsotopic (joinedArcs 0) (joinedArcs k) :=
    Quotient.exact e.symm
  have h := mem_connectedComponentIn_joinedArcs_zero
  have h0 := connectedComponentIn_nonempty_iff.1 ⟨_, h⟩
  have hsub : joinedArcs 0 ⊆ solidCylinder := fun q hq => hq.1
  have hfix : ∀ z : ℂ, (z, (0 : ℝ)) ∈ solidCylinder → H 1 (z, 0) = (z, 0) := fun z hz => by
    obtain ⟨G, -, -, -, hp⟩ := hs 1 ⟨zero_le_one, le_rfl⟩
    exact (hp _ hz).2.2.2 (Or.inl hε)
  have hc : ContinuousOn (H 1) solidCylinder :=
    hH.continuousOn.comp (f := fun q : ℂ × ℝ => ((1 : ℝ), q))
      (continuous_const.prodMk continuous_id).continuousOn
      fun q hq => ⟨⟨zero_le_one, le_rfl⟩, hq⟩
  have h1 := (hc.mono hsub).image_connectedComponentIn_subset h0 (mem_image_of_mem _ h)
  rw [hHC, hfix _ (hsub h0), hfix _ (hsub (connectedComponentIn_subset _ _ h))] at h1
  exact notMem_connectedComponentIn_joinedArcs hk (by norm_num) (by norm_num)
    (connectedComponentIn_nonempty_iff.1 ⟨_, h1⟩) h1

/-- The first surface occurs once in the combination of the relation `4Tu`. -/
theorem coeff_joinedHom : coeff (freeMk (joinedHom 0) + freeMk (joinedHom 2) -
    (freeMk (joinedHom 1) + freeMk (joinedHom 3))) (joinedHom 0) = 1 := by
  classical
  have h : ∀ x y : freeOf fourArcsObj ⟶ freeOf fourArcsObj, coeff (x + y) (joinedHom 0) =
    coeff x (joinedHom 0) + coeff y (joinedHom 0) := fun _ _ => rfl
  rw [coeff_sub, h, h]
  simp only [coeff_freeMk]
  rw [if_pos trivial, if_neg (joinedHom_ne (Or.inr (Or.inl rfl))),
    if_neg (joinedHom_ne (Or.inl rfl)), if_neg (joinedHom_ne (Or.inr (Or.inr rfl)))]
  rfl

end RefinedNotions.EmbeddedLocal
