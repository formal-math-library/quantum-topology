/-
The projective line over a local field as a profinite set.
-/
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Separation.Profinite

/-!
# The projective line over a local field

Let `K` be a normed field whose closed balls are compact.  The projective line over `K` is the
one-point compactification of `K`.  Multiplication by units and the inverse are continuous on it,
and it is totally disconnected if `K` is.

## Main definitions

* `ComplementaryLemmas.ProfiniteVSite.scale`: multiplication by an element of `K`.
* `ComplementaryLemmas.ProfiniteVSite.inverse`: the inverse, which exchanges `0` and `∞`.

## Main results

* `ComplementaryLemmas.ProfiniteVSite.totallyDisconnectedSpace_onePoint`
* `ComplementaryLemmas.ProfiniteVSite.continuousOn_scale`, `ComplementaryLemmas.ProfiniteVSite.continuous_scale`
* `ComplementaryLemmas.ProfiniteVSite.continuous_inverse`
-/

open Bornology Filter Topology OnePoint

namespace ComplementaryLemmas.ProfiniteVSite

/-- The one-point compactification of a totally disconnected space is totally disconnected. -/
theorem totallyDisconnectedSpace_onePoint (X : Type*) [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [TotallyDisconnectedSpace X] :
    TotallyDisconnectedSpace (OnePoint X) := by
  have h (x : X) (y : OnePoint X) (hxy : y ≠ x) :
      ∃ U : Set (OnePoint X), IsClopen U ∧ (x : OnePoint X) ∈ U ∧ y ∈ Uᶜ := by
    obtain ⟨C, hC, hx⟩ := exists_compact_mem_nhds x
    have hO : IsOpen (interior C ∩ ((↑) ⁻¹' {y}ᶜ)) :=
      isOpen_interior.inter (isOpen_compl_singleton.preimage continuous_coe)
    have hxO : x ∈ interior C ∩ ((↑) ⁻¹' {y}ᶜ) := ⟨mem_interior_iff_mem_nhds.mpr hx, hxy.symm⟩
    obtain ⟨V, hV, hxV, hVC⟩ :=
      loc_compact_Haus_tot_disc_of_zero_dim.exists_subset_of_mem_open hxO hO
    refine ⟨(↑) '' V, ⟨isClosed_image_coe.mpr ⟨hV.1, hC.of_isClosed_subset hV.1 fun v hv ↦
      interior_subset (hVC hv).1⟩, isOpen_image_coe.mpr hV.2⟩, ⟨x, hxV, rfl⟩, ?_⟩
    rintro ⟨v, hv, rfl⟩
    exact (hVC hv).2 rfl
  have : TotallySeparatedSpace (OnePoint X) := by
    refine totallySeparatedSpace_iff_exists_isClopen.mpr fun x y hxy ↦ ?_
    induction x using OnePoint.rec with
    | coe x => exact h x y hxy.symm
    | infty =>
      obtain ⟨y, rfl⟩ := ne_infty_iff_exists.mp hxy.symm
      obtain ⟨U, hU, hy, hx⟩ := h y ∞ hxy
      exact ⟨Uᶜ, hU.compl, hx, not_not.mpr hy⟩
  infer_instance

variable {K : Type*} [NormedField K]

/-- Multiplication by an element of the field, with `t ∞ = ∞`. -/
def scale (t : K) : OnePoint K → OnePoint K :=
  OnePoint.map (t * ·)

/-- The inverse, which exchanges `0` and `∞`. -/
noncomputable def inverse (x : OnePoint K) : OnePoint K :=
  open Classical in x.elim ((0 : K) : OnePoint K) fun x ↦ if x = 0 then ∞ else (x⁻¹ : K)

/-- Multiplication by `1` is the identity. -/
theorem scale_one (x : OnePoint K) : scale 1 x = x := by
  induction x using OnePoint.rec with
  | coe x => exact congrArg _ (one_mul x)
  | infty => rfl

/-- Multiplication by a product. -/
theorem scale_mul (t u : K) (x : OnePoint K) : scale (t * u) x = scale t (scale u x) := by
  induction x using OnePoint.rec with
  | coe x => exact congrArg _ (mul_assoc t u x)
  | infty => rfl

/-- The inverse of a nonzero element of the field. -/
theorem inverse_coe {x : K} (hx : x ≠ 0) : inverse (x : OnePoint K) = (x⁻¹ : K) :=
  if_neg hx

/-- The inverse of `0`. -/
theorem inverse_zero : inverse ((0 : K) : OnePoint K) = ∞ :=
  if_pos rfl

/-- The inverse is an involution. -/
theorem inverse_inverse (x : OnePoint K) : inverse (inverse x) = x := by
  induction x using OnePoint.rec with
  | coe x =>
    rcases eq_or_ne x 0 with rfl | hx
    · rw [inverse_zero]
      rfl
    · rw [inverse_coe hx, inverse_coe (inv_ne_zero hx), inv_inv]
  | infty => exact inverse_zero

/-- The inverse exchanges multiplication by an element with multiplication by its inverse. -/
theorem inverse_scale {t : K} (ht : t ≠ 0) (x : OnePoint K) :
    inverse (scale t x) = scale t⁻¹ (inverse x) := by
  induction x using OnePoint.rec with
  | coe x =>
    rcases eq_or_ne x 0 with rfl | hx
    · rw [inverse_zero, scale, OnePoint.map_some, mul_zero, inverse_zero]
      rfl
    · rw [inverse_coe hx, scale, OnePoint.map_some, inverse_coe (mul_ne_zero ht hx), mul_inv]
      rfl
  | infty => exact congrArg _ (mul_zero t⁻¹).symm

variable [ProperSpace K]

/-- Multiplication by elements that are not zero is continuous on the projective line. -/
theorem continuousOn_scale :
    ContinuousOn (fun p : K × OnePoint K ↦ scale p.1 p.2) {p | p.1 ≠ 0} := by
  rintro ⟨t, x⟩ ht
  refine ContinuousAt.continuousWithinAt ?_
  induction x using OnePoint.rec with
  | coe x =>
    rw [ContinuousAt, nhds_prod_eq, nhds_coe_eq, prod_map_right, ← nhds_prod_eq, tendsto_map'_iff]
    exact (continuous_coe.comp continuous_mul).tendsto (t, x)
  | infty =>
    rw [ContinuousAt, nhds_prod_eq, nhds_infty_eq, prod_sup, tendsto_sup, prod_map_right, prod_pure,
      tendsto_map'_iff, tendsto_map'_iff, coclosedCompact_eq_cocompact,
      ← Metric.cobounded_eq_cocompact]
    refine ⟨?_, tendsto_const_nhds⟩
    have h : Tendsto (fun p : K × K ↦ p.1 * p.2) (𝓝 t ×ˢ cobounded K) (coclosedCompact K) := by
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
        ← tendsto_norm_atTop_iff_cobounded]
      simp only [norm_mul]
      exact (tendsto_fst.norm).pos_mul_atTop (norm_pos_iff.mpr ht)
        (tendsto_norm_cobounded_atTop.comp tendsto_snd)
    exact tendsto_coe_infty.comp h

/-- The product of a continuous family of points with a continuous family of elements that are not
zero is continuous. -/
theorem continuous_scale {T : Type*} [TopologicalSpace T] {a : T → K} {x : T → OnePoint K}
    (ha : Continuous a) (h : ∀ t, a t ≠ 0) (hx : Continuous x) :
    Continuous fun t ↦ scale (a t) (x t) :=
  continuousOn_scale.comp_continuous (ha.prodMk hx) h

/-- The inverse is continuous on the projective line. -/
theorem continuous_inverse : Continuous (inverse (K := K)) := by
  have h (x : K) (hx : x ≠ 0) : ((x⁻¹ : K) : OnePoint K) = inverse (x : OnePoint K) :=
    (inverse_coe hx).symm
  refine (OnePoint.continuous_iff _).mpr ⟨?_, continuous_iff_continuousAt.mpr fun x ↦ ?_⟩
  · rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    exact (continuous_coe.continuousAt.tendsto.comp tendsto_inv₀_cobounded).congr'
      ((eventually_ne_cobounded 0).mono h)
  · rcases eq_or_ne x 0 with rfl | hx
    · rw [← continuousWithinAt_compl_self, ContinuousWithinAt, inverse_zero]
      refine (tendsto_coe_infty.comp (f := Inv.inv) ?_).congr' (eventually_mem_nhdsWithin.mono h)
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
      exact tendsto_inv₀_nhdsNE_zero
    · exact (continuous_coe.continuousAt.comp (continuousAt_inv₀ hx)).congr
        ((eventually_ne_nhds hx).mono h)

end ComplementaryLemmas.ProfiniteVSite
