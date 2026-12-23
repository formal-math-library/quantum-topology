import Canon.Homfly.FramedAnnulus.SkeinCount.Winding.Sanity
import Canon.FurtherProofs.OoguriVafa.SkeinSeries

/-!
# Tests for the formal series over the skein of the solid torus

A link and a power of `Q` make a series exactly if the exponent is not negative, and then only with
the winding number of the link.  The series are a module, and they may have infinitely many terms.
-/

noncomputable section

open Homfly Homfly.Annulus SkeinCount SkeinCount.WindingSanity
open scoped LaurentPolynomial LaurentSeries

namespace FurtherProofs.OoguriVafa.SkeinSeriesSanity

variable {D : ClosedLink region} {Z Z' : ℤ → ℤ → CompletedSkein region}

/-- The one term `Q ^ m ⟨D⟩`, put at the winding number `n`, is a series exactly if `m` is not
negative and the link `D` winds `n` times. -/
theorem single_mem {m n : ℤ} :
    (fun d k => if d = m ∧ k = n then CompletedSkein.of (linkClass D) else 0) ∈ skeinSeries ↔
      0 ≤ m ∧ HasWinding D n := by
  refine ⟨fun h => ?_, fun h d k => ?_⟩
  · have h1 := h m n
    beta_reduce at h1
    rw [if_pos ⟨rfl, rfl⟩] at h1
    refine ⟨not_lt.1 fun hm => ?_, of_linkClass_mem_windingPart.1 h1.1⟩
    obtain ⟨N, hN⟩ := exists_linkClass_notMem_orderSubgroup D
    exact hN ((QuotientAddGroup.eq_zero_iff _).1 (congrFun (congrArg Subtype.val (h1.2 hm)) N))
  · beta_reduce
    split_ifs with hdk
    · exact ⟨of_linkClass_mem_windingPart.2 (hdk.2 ▸ h.2), fun hd => absurd hd
        (not_lt.2 (hdk.1 ▸ h.1))⟩
    · exact ⟨Submodule.zero_mem _, fun _ => rfl⟩

/-- A series may have terms for all degrees `d ≥ 0` and, in each degree, for all winding numbers:
nothing has to be finite or to tend to zero. -/
theorem exists_mem_forall_ne_zero : ∃ Z ∈ skeinSeries, ∀ d ≥ 0, ∀ k, Z d k ≠ 0 := by
  obtain ⟨C, -, hC⟩ := hasWinding_core
  obtain ⟨E, -, hE⟩ := hasWinding_backwards ((hC 1).2 rfl)
  have hD (k : ℤ) : ∃ D : ClosedLink region, HasWinding D k := by
    induction k with
    | zero => exact ⟨_, add_neg_cancel (1 : ℤ) ▸ hasWinding_union ((hC 1).2 rfl) hE⟩
    | succ n h => exact ⟨_, hasWinding_union h.choose_spec ((hC 1).2 rfl)⟩
    | pred n h => exact ⟨_, hasWinding_union h.choose_spec hE⟩
  choose D hD using hD
  refine ⟨fun d k => if 0 ≤ d then CompletedSkein.of (linkClass (D k)) else 0, fun d k => ?_,
    fun d hd k h => ?_⟩
  · beta_reduce
    split_ifs with h0
    · exact ⟨of_linkClass_mem_windingPart.2 (hD k), fun hd => absurd h0 (not_le.2 hd)⟩
    · exact ⟨Submodule.zero_mem _, fun _ => rfl⟩
  · obtain ⟨N, hN⟩ := exists_linkClass_notMem_orderSubgroup (D k)
    exact hN ((QuotientAddGroup.eq_zero_iff _).1 (congrFun (congrArg Subtype.val
      ((if_pos hd).symm.trans h)) N))

/-- The sum of two series is a series. -/
theorem add_mem (h : Z ∈ skeinSeries) (h' : Z' ∈ skeinSeries) : Z + Z' ∈ skeinSeries := fun d k =>
  ⟨Submodule.add_mem _ (h d k).1 (h' d k).1, fun hd =>
    (congrArg₂ (· + ·) ((h d k).2 hd) ((h' d k).2 hd)).trans (add_zero _)⟩

/-- A multiple of a series is a series. -/
theorem smul_mem (r : ℚ[T;T⁻¹]⸨X⸩) (h : Z ∈ skeinSeries) : r • Z ∈ skeinSeries := fun d k =>
  ⟨Submodule.smul_mem _ r (h d k).1, fun hd => (congrArg (r • ·) ((h d k).2 hd)).trans
    (smul_zero r)⟩

/-- Multiplication with `Q` moves the coefficients of a series by one degree, and every series
without constant term in `Q` arises in this way. -/
theorem shift_mem (h : ∀ k, Z 0 k = 0) : Z ∈ skeinSeries ↔ (fun d => Z (d + 1)) ∈ skeinSeries := by
  refine ⟨fun h' d k => ⟨(h' (d + 1) k).1, fun hd => ?_⟩, fun h' d k => ?_⟩
  · rcases (Int.add_one_le_iff.2 hd).eq_or_lt with h0 | h0
    · exact (congrArg (Z · k) h0).trans (h k)
    · exact (h' (d + 1) k).2 h0
  · have h1 := h' (d - 1) k
    simp only [sub_add_cancel] at h1
    exact ⟨h1.1, fun hd => h1.2 (by omega)⟩

end FurtherProofs.OoguriVafa.SkeinSeriesSanity

end
