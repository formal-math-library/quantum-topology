/-
The canonical spinᶜ structure of a plumbed manifold.
-/
import Canon.Lemmas.Checks.Plumbing.BlowUpMove
import Canon.Lemmas.Plumbing.ZhatRelabel

/-!
# The canonical spinᶜ structure of a plumbed manifold

The plumbing of a negative definite tree is a neighbourhood of complex curves in a complex surface.
The canonical class of the surface takes the value `-w v - 2` on the sphere of the vertex `v` of
weight `w v`, and the label of its spinᶜ structure is `v ↦ deg v - 2`.  A blow-up of the surface
carries the canonical class to that of the new surface.  So a chain of blow-ups carries the
canonical label to the canonical one, and never to its conjugate where the two differ.

## Main definitions and results

* `CanonicalLabel.canonicalLabel`: the label of the canonical spinᶜ structure.
* `CanonicalLabel.isBlowUpLabel`: the canonical labels of a graph and of a blow-up correspond.
* `CanonicalLabel.sameSpinCLabel_iff`: along a chain of blow-ups a canonical label stays one.
-/

open Matrix Plumbing Plumbing.Graph

namespace Checks.CanonicalLabel

variable {s t : ℕ}

/-- The label of the canonical spinᶜ structure of a plumbing graph: the degrees less two. -/
noncomputable def canonicalLabel (Γ : Graph s) : Fin s → ℤ := fun v ↦ Γ.degree v - 2

/-- The canonical label is a label. -/
theorem isSpinCLabel (Γ : Graph s) : Γ.IsSpinCLabel (canonicalLabel Γ) := fun v ↦
  Int.modEq_iff_dvd.2 ⟨1, by simp [canonicalLabel]⟩

/-- The characteristic vector of the canonical label is, up to the image of twice the linking
matrix, the canonical class `v ↦ -w v - 2`. -/
theorem sameSpinCLabel_characteristicVector (Γ : Graph s) :
    Γ.SameSpinCLabel (Γ.characteristicVector (canonicalLabel Γ)) fun v ↦ -Γ.weight v - 2 := by
  refine ⟨-1, funext fun v ↦ ?_⟩
  have h := degree_eq_sum_linkingMatrix Γ v
  simp [characteristicVector, canonicalLabel, mulVec, dotProduct, h]
  ring

/-- **Blow-ups carry the canonical spinᶜ structure along.** -/
theorem isBlowUpLabel {Γ : Graph s} {Γ' : Graph (s + 1)} (h : Γ.IsBlowUp Γ') :
    Γ.IsBlowUpLabel Γ' (canonicalLabel Γ) (canonicalLabel Γ') := by
  obtain ⟨χ, hold, hcol, hrow, hnew, hχ⟩ := h.exists_indicator
  refine isBlowUpLabel_of_sameSpinCLabel hold hcol hrow hnew h (isSpinCLabel Γ) (isSpinCLabel Γ')
    ⟨0, funext fun w ↦ ?_⟩
  obtain ⟨h1, h2⟩ := degree_of_blowUp hold hcol hrow hnew
  have h3 : χ w * χ w = χ w := by
    obtain ⟨v, rfl⟩ | ⟨u, v, huv, rfl⟩ := hχ
    · obtain rfl | hw := eq_or_ne w v <;> simp [*]
    · obtain rfl | hw := eq_or_ne w u
      · simp [huv]
      · obtain rfl | hw' := eq_or_ne w v <;> simp [*]
  simp only [canonicalLabel, Fin.init, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    mulVec_zero, smul_zero, Pi.zero_apply, h1, h2]
  linear_combination h3

/-- **Along a chain of blow-ups a canonical label stays one.** -/
theorem sameSpinCLabel_iff {Γ : Graph s} {b : Fin s → ℤ} {Γ' : Graph t} {b' : Fin t → ℤ}
    (h : BlowUpEquivalent Γ b Γ' b') :
    Γ.SameSpinCLabel (canonicalLabel Γ) b ↔ Γ'.SameSpinCLabel (canonicalLabel Γ') b' := by
  induction h with
  | relabel Γ b σ =>
    have hc : canonicalLabel ⟨Γ.graph.map σ.toEmbedding, Γ.weight ∘ σ.symm⟩ =
        canonicalLabel Γ ∘ σ.symm := funext fun v ↦
      congrArg (fun n : ℕ ↦ (n : ℤ) - 2) (degree_relabel Γ σ v)
    rw [hc]
    simp only [SameSpinCLabel, linkingMatrix_relabel, submatrix_mulVec_equiv]
    refine ⟨fun ⟨n, hn⟩ ↦ ⟨n ∘ σ.symm, funext fun i ↦ ?_⟩,
      fun ⟨n, hn⟩ ↦ ⟨n ∘ σ, funext fun i ↦ ?_⟩⟩
    · simpa [Function.comp_assoc] using congrFun hn (σ.symm i)
    · simpa using congrFun hn (σ i)
  | sameLabel Γ b b' _ _ _ h => exact ⟨fun h' ↦ h'.trans h, fun h' ↦ h'.trans h.symm⟩
  | blowUp Γ Γ' b b' _ _ _ _ h =>
    have hc := isBlowUpLabel h.1
    have h1 := (BlowUpMove.isBlowUpLabel_iff h.1 hc.2.1 hc.2.2.1).1 hc
    have h2 := (BlowUpMove.isBlowUpLabel_iff h.1 h.2.1 h.2.2.1).1 h
    rw [← BlowUpMove.sameSpinCLabel_restrict_iff h.1 hc.2.2.1 h.2.2.1]
    exact ⟨fun h' ↦ h1.symm.trans (h'.trans h2), fun h' ↦ h1.trans (h'.trans h2.symm)⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'

/-- **A spinᶜ structure and its conjugate are told apart**: no chain of blow-ups joins the vertex of
weight `-3` with the label `2` to the same vertex with the label `-2`, which is the canonical one. -/
theorem not_blowUpEquivalent_neg : ¬ BlowUpEquivalent (⟨⊥, fun _ ↦ -3⟩ : Graph 1) (fun _ ↦ 2)
    (⟨⊥, fun _ ↦ -3⟩ : Graph 1) fun _ ↦ -2 := by
  intro h
  have hc : canonicalLabel ⟨⊥, fun _ ↦ -3⟩ = fun _ : Fin 1 ↦ (-2 : ℤ) := funext fun v ↦ by
    simp [canonicalLabel, degree, SimpleGraph.neighborSet]
  obtain ⟨n, hn⟩ := (sameSpinCLabel_iff h).2 ⟨0, by simp [hc]⟩
  have h0 := congrFun hn 0
  simp [hc, mulVec, dotProduct, linkingMatrix] at h0
  omega

end Checks.CanonicalLabel
