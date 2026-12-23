/-
Maps written as sums of compressions.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusionResolution
import Canon.Lemmas.FieldTheoryResults.ConformalNets.TensorQuasiBasis

/-!
# Maps written as sums of compressions

A family `R` of operators compresses `g` to `h` when `∑ (R k)⋆ g (R k) = h` weakly. Two families
compose, and an expectation with a finite quasi-basis is compressed by a family in the commutant
of the small algebra.

## Main definitions

* `FieldTheoryResults.ConformalNets.Compresses`: `∑ (R k)⋆ g (R k) = h`.

## Main results

* `FieldTheoryResults.ConformalNets.Compresses.comp`: composed families.
* `FieldTheoryResults.ConformalNets.exists_compresses_expectation`: the family of an expectation.
-/

universe u

open Filter Topology VonNeumannAlgebra Subfactor
open scoped InnerProductSpace

noncomputable section

namespace FieldTheoryResults.ConformalNets

variable {κ ι D E F : Type u} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {R : κ → (E →L[ℂ] F)} {B : ι → (D →L[ℂ] E)} {g : F →L[ℂ] F} {h : E →L[ℂ] E}

/-- The family `R` compresses `g` to `h`: `∑ (R k)⋆ g (R k) = h`, weakly. -/
def Compresses (R : κ → (E →L[ℂ] F)) (g : F →L[ℂ] F) (h : E →L[ℂ] E) : Prop :=
  ∀ v w : E, HasSum (fun k => ⟪R k w, g (R k v)⟫_ℂ) ⟪w, h v⟫_ℂ

/-- The squared norms of a family that compresses one are summable. -/
theorem Compresses.hasSum_norm_sq (hR : Compresses R 1 h) (v : E) :
    HasSum (fun k => ‖R k v‖ ^ 2) (⟪v, h v⟫_ℂ).re := by
  refine (Complex.hasSum_re (hR v v)).congr_fun fun k => ?_
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) (R k v)).symm

/-- A family after one operator compresses to the compressed value. -/
theorem Compresses.comp_single [CompleteSpace D] [CompleteSpace E] (hR : Compresses R g h)
    (T : D →L[ℂ] E) :
    Compresses (fun k => R k ∘L T) g (ContinuousLinearMap.adjoint T ∘L h ∘L T) := fun v w => by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  exact hR (T v) (T w)

/-- **Composed families compress to the composed value.** -/
theorem Compresses.comp {h₁ : E →L[ℂ] E} {y₁ y : D →L[ℂ] D} (hR : Compresses R g h)
    (hR₁ : Compresses R 1 h₁) (hB : Compresses B h y) (hB₁ : Compresses B h₁ y₁) :
    Compresses (fun p : ι × κ => R p.2 ∘L B p.1) g y := fun v w => by
  have hn : ∀ u : D, Summable fun p : ι × κ => ‖R p.2 (B p.1 u)‖ ^ 2 := fun u => by
    refine (summable_prod_of_nonneg fun p => sq_nonneg _).2
      ⟨fun i => (hR₁.hasSum_norm_sq (B i u)).summable, ?_⟩
    refine (Complex.hasSum_re (hB₁ u u)).summable.congr fun i => ?_
    exact (hR₁.hasSum_norm_sq (B i u)).tsum_eq.symm
  have hs : Summable fun p : ι × κ => ⟪R p.2 (B p.1 w), g (R p.2 (B p.1 v))⟫_ℂ := by
    refine Summable.of_norm_bounded (((hn w).add (hn v)).mul_left ‖g‖) fun p => ?_
    refine (norm_inner_le_norm _ _).trans ?_
    refine (mul_le_mul_of_nonneg_left (g.le_opNorm _) (norm_nonneg _)).trans ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg g)
    nlinarith [two_mul_le_add_sq ‖R p.2 (B p.1 w)‖ ‖R p.2 (B p.1 v)‖,
      norm_nonneg (R p.2 (B p.1 w)), norm_nonneg (R p.2 (B p.1 v))]
  have hfib := hs.hasSum.prod_fiberwise fun i => hR (B i v) (B i w)
  rw [(hB v w).unique hfib]
  exact hs.hasSum

/-- The compressed operator kills a vector that the operator kills after every member. -/
theorem Compresses.eq_zero (hR : Compresses R g h) {u : E} (hu : ∀ k, g (R k u) = 0) : h u = 0 :=
  ext_inner_left ℂ fun w => by
    rw [inner_zero_right]
    exact (hR u w).unique (by simp [hu])

section Resolution

variable [CompleteSpace E] [CompleteSpace F] {a : E →L[ℂ] E} {b : F →L[ℂ] F}

/-- A resolution preserves inner products. -/
theorem IsResolution.hasSum_inner (hR : IsResolution R) (v w : E) :
    HasSum (fun k => ⟪R k w, R k v⟫_ℂ) ⟪w, v⟫_ℂ := by
  refine ((tendsto_const_nhds (x := w)).inner (hR.tendsto v)).congr fun s => ?_
  rw [sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]

/-- An intertwining resolution compresses the one operator to the other. -/
theorem IsResolution.compresses (hR : IsResolution R) (hab : ∀ k, R k ∘L a = b ∘L R k) :
    Compresses R b a := fun v w =>
  (hR.hasSum_inner (a v) w).congr_fun fun k =>
    congrArg (⟪R k w, ·⟫_ℂ) (DFunLike.congr_fun (hab k) v).symm

/-- A resolution compresses one to one. -/
theorem IsResolution.compresses_one (hR : IsResolution R) : Compresses R 1 1 :=
  hR.compresses fun _ => rfl

end Resolution

section Expectation

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {n : ℕ} {b : Fin n → H →L[ℂ] H}
  {e : (H →L[ℂ] H) → (H →L[ℂ] H)}

/-- **An expectation with a finite quasi-basis is a sum of compressions by a family in the
commutant of the small algebra.** -/
theorem exists_compresses_expectation (he : IsExpectation N M e) (hb : IsQuasiBasis M e b) :
    ∃ (κ : Type u) (R : κ → (H →L[ℂ] H)), (∀ k, R k ∈ N.commutant) ∧
      ∀ x ∈ M, Compresses R x (e x) := by
  obtain ⟨L, _, π, V, hπ, -, hV, hVN⟩ := exists_dilation he hb
  obtain ⟨κ, T, hT, hTi⟩ := exists_resolution π hπ M.toStarSubalgebra.subtype
    (isNormalMap_subtype M) Subtype.val_injective
  refine ⟨κ, fun k => T k ∘L V, fun k => mem_commutant_iff.2 fun a ha => ?_, fun x hx => ?_⟩
  · refine ContinuousLinearMap.ext fun v => ?_
    have h₁ := DFunLike.congr_fun (hVN ⟨a, he.le ha⟩ ha) v
    have h₂ := DFunLike.congr_fun (hTi k ⟨a, he.le ha⟩) (V v)
    exact h₂.symm.trans (congrArg (T k) h₁)
  · rw [hV ⟨x, hx⟩]
    exact (hT.compresses fun k => hTi k ⟨x, hx⟩).comp_single V

end Expectation

end FieldTheoryResults.ConformalNets
