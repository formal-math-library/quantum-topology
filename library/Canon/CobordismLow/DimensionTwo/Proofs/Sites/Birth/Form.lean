import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Aligned
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Classes
import Canon.CobordismLow.DimensionTwo.Proofs.Small.Narrow

/-!
# The form of a part with a birth

The form of a birth of sign `ε` is the fold form with positive third derivative, such that at
every point of the patch the frame and the label, read in the coordinates of the patch, are aligned
with the fold.  A piece of a part with this form has it again.

## Main definitions

* `CobordismLow.Sites.IsAlignedPatch`, `IsBirthForm`.

## Main results

* `CobordismLow.Sites.IsBirthForm.piece`, `IsBirthForm.restrict`.
-/

open CategoryTheory Set Canon Canon.Bordism
open CobordismLow.DimensionTwo.Framed (labelType)
open CobordismLow.Opens (value)

namespace CobordismLow.Sites

variable {m m' : ℕ} {k k' : Fin 2 → ℕ} {a b : SimplexCategory}

/-- At every point of a patch the frame and the label are aligned with the fold of critical values
`μ`. -/
def IsAlignedPatch {N : ℕ} (ε : ℝ) (σ : StructuredFamily (fieldStructure labelType) m k a)
    (dom : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex a.len))
    (φ : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × (Fin 2 → ℝ))
    (μ : ℝ × Canon.TopologicalSimplex a.len → ℝ) : Prop :=
  ∀ q ∈ dom, ∀ h : inclPoint N (φ q, q.2) ∈ σ.family.total, ∃ M : Fin 2 → Fin 2 → ℝ,
    (∀ j, (value σ ⟨_, h⟩).1 j = inclLinear 2 N (fibreDeriv φ q (M j))) ∧
      IsAligned ε (iteratedDeriv 2 (fun x ↦ μ (x, q.2)) (q.1 0)) M (value σ ⟨_, h⟩).2

/-- The form of a birth of sign `ε`: a fold with positive third derivative, aligned with frames
and labels. -/
def IsBirthForm (ε : ℝ) : Tower.PartProperty labelType :=
  fun _ _ a σ W ↦ ∃ (N : ℕ) (dom : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex a.len))
    (φ : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × (Fin 2 → ℝ))
    (μ : ℝ × Canon.TopologicalSimplex a.len → ℝ),
    IsPatchOf σ.family.total W dom φ ∧ IsSmoothAlongFibres μ univ ∧
      (∀ s, HasPositiveThird fun x ↦ μ (x, s)) ∧
      (∀ q ∈ dom, (φ q).2 0 = q.1 0 ∧ (φ q).2 1 = μ (q.1 0, q.2) + ε * q.1 1 ^ 2) ∧
      IsAlignedPatch ε σ dom φ μ

variable {ε : ℝ} {σ : StructuredFamily (fieldStructure labelType) m k a}
  {W : Set (Point 2 a.len)}

/-- A piece of a part with the form of a birth has it. -/
theorem IsBirthForm.piece (h : IsBirthForm ε σ W) {i : ℕ}
    {τ : StructuredFamily (fieldStructure labelType) m' k' b}
    {u : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)}
    (hτ : Stage.IsPiece i σ τ u) :
    IsBirthForm ε τ ((fun q : Point 2 b.len ↦ ((q.1, u q.2) : Point 2 a.len)) ⁻¹' W) := by
  obtain ⟨N, dom, φ, μ, hφ, hμ, hR, ht, hal⟩ := h
  refine ⟨N, _, _, fun q ↦ μ (q.1, u q.2), hφ.piece hτ,
    (hμ.pullback u.continuous).mono fun _ _ ↦ trivial, fun s ↦ hR (u s), fun q hq ↦ ht _ hq.1,
    fun q hq hp ↦ ?_⟩
  obtain ⟨M, hM, hA⟩ := hal (q.1, u q.2) hq.1 (by
    have := hτ.mem_total _ hp
    simpa [inclPoint_eq] using this)
  have hv : value τ ⟨_, hp⟩ = value σ ⟨inclPoint N (φ (q.1, u q.2), u q.2),
      by simpa [inclPoint_eq] using hτ.mem_total _ hp⟩ :=
    (hτ.value_eq _ hp).trans (congrArg (value σ) (Subtype.ext (by simp [inclPoint_eq])))
  exact ⟨M, fun j ↦ by rw [hv]; exact hM j, by rw [hv]; exact hA⟩

/-- The form passes to an open part. -/
theorem IsBirthForm.restrict {W' : Set (Point 2 a.len)} (h : IsBirthForm ε σ W)
    (hW' : IsOpen W') (hsub : W' ∩ σ.family.total ⊆ W) : IsBirthForm ε σ W' := by
  obtain ⟨N, dom, φ, μ, hφ, hμ, hR, ht, hal⟩ := h
  exact ⟨N, _, φ, μ, hφ.restrict hW' hsub, hμ, hR, fun q hq ↦ ht q hq.1,
    fun q hq ↦ hal q hq.1⟩

end CobordismLow.Sites
