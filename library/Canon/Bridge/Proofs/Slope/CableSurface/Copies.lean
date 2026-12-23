import Canon.Other.Proofs.Lemmas.Knot.ConnectedSumSurface.Copies
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerProdFinite

/-!
# Parallel copies of a line surface with several components

An even number `L` of copies of a line surface with alternating normals make up a line surface
with `L` times as many lines, homeomorphic to the product of the surface with `L` points, also
when the surface is not connected.

## Main results

* `Canon.CableSurface.exists_productCopies`
* `Canon.CableSurface.hasEulerChar_productCopies`
-/

noncomputable section

open Set Filter Topology
open scoped Real unitInterval
open Canon.TorusExamples (expPair continuous_expPair)
open Canon.ConnectedSumSurface Canon.ConnectedSumSurface.LineSurface

namespace Canon.CableSurface

variable {X : Type} [TopologicalSpace X] {L : ℕ}

/-- An even number of copies of a line surface with alternating normals is a line surface with
alternating speeds, as small as wanted, homeomorphic to the product with the levels. -/
theorem exists_productCopies (P₀ : LineSurface X)
    (hS : IsTopologicalManifoldWithBoundary 2 P₀.carrier)
    (hbd : manifoldBoundary 3 X = range P₀.torus)
    (hspeed : ∀ z, P₀.torus z ∈ P₀.carrier → |P₀.speed z| = 2 * π / P₀.num)
    (hinj : IsPi1Injective P₀.carrier) (hbinj : P₀.IsBoundaryInjective)
    (hL : Even L) (hL0 : 0 < L) (hreach : 1 / 2 - 1 / (8 * L) ≤ P₀.reach) :
    ∃ κ₀ > 0, ∀ κ ∈ Ioc 0 κ₀, ∃ P : LineSurface X, P.torus = P₀.torus ∧ P.slope = P₀.slope ∧
      (∀ u, P.shape u = P₀.shape u + π / (P₀.num * L)) ∧ P.num = P₀.num * L ∧ 1 ≤ P.reach ∧
      (∀ (k : ℤ) (u : ℝ), P.speed (expPair (P.linePoint k u)) = (-1) ^ k * κ) ∧
      IsTopologicalManifoldWithBoundary 2 P.carrier ∧
      Nonempty (P₀.carrier × copyLevels L ≃ₜ P.carrier) ∧
      IsPi1Injective P.carrier ∧ P.IsBoundaryInjective := by
  have he := P₀.isOpenEmbedding_width
  set ψ := levelCopiesHomeomorph he (copyLevels L)
  have hfin := finite_copyLevels L
  have : Finite (copyLevels L) := hfin.to_subtype
  have hLR : (0 : ℝ) < L := Nat.cast_pos.2 hL0
  have hgap := P₀.gap_pos
  let sg : P₀.carrier × copyLevels L → ℝ := fun p => Real.sin (π * L * (p.2 : Ioo (-1 : ℝ) 1))
  have hσ : ∀ p, |sg p| = 1 := fun p => abs_sin_of_mem_copyLevels hL p.2.2
  obtain ⟨r, c, hr, hc, hc₀, hcv⟩ := exists_bicollar_levelCopies he hfin sg
    ((IsLocallyConstant.of_discrete fun l : copyLevels L =>
      Real.sin (π * L * (l : Ioo (-1 : ℝ) 1))).comp_continuous continuous_snd) hσ
  have hlev : ∀ l ∈ copyLevels L, |((l : Ioo (-1 : ℝ) 1) : ℝ)| + 1 / (4 * L) < P₀.reach := by
    intro l hl
    have h := abs_le_of_mem_copyLevels hl
    have h1 : 1 / (4 * (L : ℝ)) = 2 * (1 / (8 * L)) := by field_simp; norm_num
    have h2 : 1 / (2 * (L : ℝ)) = 4 * (1 / (8 * L)) := by field_simp; norm_num
    linarith [show 0 < 1 / (8 * (L : ℝ)) by positivity]
  have hl0 : ∀ l ∈ copyLevels L, |((l : Ioo (-1 : ℝ) 1) : ℝ)| < P₀.reach := fun l hl =>
    lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) (hlev l hl)
  refine ⟨min r (1 / (4 * L)) * (2 * π / P₀.num), by positivity, fun κ ⟨hκ, hκ'⟩ => ?_⟩
  set q := κ / (2 * π / P₀.num)
  have hq : 0 < q ∧ q ≤ r ∧ q ≤ 1 / (4 * L) :=
    ⟨div_pos hκ hgap, le_min_iff.1 ((div_le_iff₀ hgap).2 hκ')⟩
  have hsc : ∀ t : Ioo (-1 : ℝ) 1, q / r * (t : ℝ) ∈ Ioo (-1 : ℝ) 1 := fun t => by
    refine abs_lt.1 ?_
    rw [abs_mul, abs_of_pos (div_pos hq.1 hr)]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hr).2 hq.2.1)).trans_lt (abs_lt.2 t.2)
  have hsco : IsOpenEmbedding fun t : Ioo (-1 : ℝ) 1 => (⟨_, hsc t⟩ : Ioo (-1 : ℝ) 1) :=
    (IsOpenEmbedding.of_comp_iff _ isOpen_Ioo.isOpenEmbedding_subtypeVal).1
      ((Homeomorph.mulLeft₀ (q / r) (div_pos hq.1 hr).ne').isOpenEmbedding.comp
        isOpen_Ioo.isOpenEmbedding_subtypeVal)
  have hmem := P₀.mem_levelCopies_iff hspeed hS hbd hl0 hL hL0
  have hcv' : ∀ (p : P₀.carrier × copyLevels L) (t : Ioo (-1 : ℝ) 1),
      ∃ h, c (ψ p, ⟨_, hsc t⟩) =
        P₀.width (p.1, ⟨((p.2 : Ioo (-1 : ℝ) 1) : ℝ) + sg p * (q * t), h⟩) := fun p t => by
    obtain ⟨h, hh⟩ := hcv p ⟨_, hsc t⟩
    have e' : r * (q / r * (t : ℝ)) = q * t := by field_simp
    simp only [e'] at h hh
    exact ⟨h, hh⟩
  have hwt : ∀ z (hz : P₀.torus z ∈ levelCopies P₀.width (copyLevels L)) (t : Ioo (-1 : ℝ) 1),
      c (⟨P₀.torus z, hz⟩, ⟨_, hsc t⟩) =
        P₀.torus (z.1, z.2 * Circle.exp (P₀.copySpeed L κ z * t)) := by
    intro z hz t
    obtain ⟨⟨⟨a, ha⟩, l⟩, hp⟩ := ψ.surjective ⟨P₀.torus z, hz⟩
    have hpz : P₀.width (⟨a, ha⟩, l.1) = P₀.torus z := congrArg Subtype.val hp
    obtain ⟨z₀, hz₀, rfl⟩ := P₀.exists_of_width_mem_torus hS hbd hl0 l.2 hpz.symm
    subst hz₀
    obtain ⟨h, hh⟩ := hcv' (⟨_, ha⟩, l) t
    rw [← hp, hh]
    dsimp only
    rw [P₀.width_torus z₀ ha _ ?_, P₀.copySpeed_shift hspeed hL hL0 κ ha]
    · refine congrArg P₀.torus (Prod.ext rfl ?_)
      simp only [sg, q, mul_assoc z₀.2, ← Circle.exp_add]
      congr 2
      field_simp
    · show |((l : Ioo (-1 : ℝ) 1) : ℝ) + sg _ * (q * t)| < _
      refine (abs_add_le _ _).trans_lt (lt_of_le_of_lt ?_ (hlev _ l.2))
      rw [abs_mul, hσ, one_mul, abs_mul, abs_of_pos hq.1]
      linarith [mul_le_of_le_one_right hq.1.le (abs_le.2 ⟨t.2.1.le, t.2.2.le⟩), hq.2.2]
  have hne : ∀ z ∈ P₀.torus ⁻¹' levelCopies P₀.width (copyLevels L), P₀.copySpeed L κ z ≠ 0 := by
    rintro z ⟨⟨⟨a, ha⟩, l⟩, ⟨-, hl⟩, hp⟩
    obtain ⟨z₀, hz₀, rfl⟩ := P₀.exists_of_width_mem_torus hS hbd hl0 hl hp.symm
    subst hz₀
    rw [P₀.copySpeed_shift hspeed hL hL0 κ ha]
    refine mul_ne_zero (mul_ne_zero hκ.ne' (div_ne_zero (P₀.speed_ne_zero z₀ ha) hgap.ne')) ?_
    intro h0
    simpa [h0] using abs_sin_of_mem_copyLevels hL hl
  let P : LineSurface X :=
    { torus := P₀.torus
      isEmbedding_torus := P₀.isEmbedding_torus
      carrier := levelCopies P₀.width (copyLevels L)
      isCompact_carrier := by
        have : CompactSpace P₀.carrier := isCompact_iff_compactSpace.1 P₀.isCompact_carrier
        exact (isCompact_univ.prod hfin.isCompact).image he.continuous
      width := fun p => c (p.1, ⟨_, hsc p.2⟩)
      isOpenEmbedding_width := hc.comp (IsOpenEmbedding.id.prodMap hsco)
      width_zero := fun x => by simp [hc₀]
      shape := ⟨fun u => P₀.shape u + π / (P₀.num * L), by fun_prop⟩
      slope := P₀.slope
      shape_add := fun u => by
        show P₀.shape (u + 2 * π) + _ = P₀.shape u + _ + _
        rw [P₀.shape_add]
        ring
      num := P₀.num * L
      num_pos := mul_pos P₀.num_pos hL0
      mem_iff := hmem
      speed := P₀.copySpeed L κ
      continuousOn_speed := (P₀.continuous_copySpeed hL κ).continuousOn
      speed_ne_zero := hne
      reach := 1
      reach_pos := one_pos
      width_torus := fun z hz t _ => hwt z hz t }
  refine ⟨P, rfl, rfl, fun u => rfl, rfl, le_rfl, fun k u => ?_,
    hS.prod_discrete.of_homeomorph ψ, ⟨ψ⟩, P₀.isPi1Injective_levelCopies hfin hinj,
    P₀.exists_path_in_torus_levelCopies hS hbd hl0 hbinj⟩
  · show P₀.copySpeed L κ _ = _
    rw [P₀.copySpeed_expPair hL, mul_comm]
    congr 1
    rw [← Real.cos_int_mul_pi]
    show Real.cos _ = Real.cos _
    congr 1
    have hN : (P₀.num : ℝ) ≠ 0 := Nat.cast_ne_zero.2 P₀.num_pos.ne'
    simp only [linePoint, P, ContinuousMap.coe_mk]
    push_cast
    field_simp
    ring

/-- There are `L` levels. -/
theorem natCard_copyLevels (L : ℕ) : Nat.card (copyLevels L) = L := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp [copyLevels]
  have hLR : (0 : ℝ) < L := Nat.cast_pos.2 hL
  rw [copyLevels, Nat.card_coe_set_eq, ncard_preimage_of_injective_subset_range
    Subtype.val_injective ?_, ncard_image_of_injective _ ?_, ← Finset.coe_Iio, ncard_coe_finset,
    Nat.card_Iio]
  · intro a b h
    dsimp only at h
    field_simp at h
    exact_mod_cast (by linarith : (a : ℝ) = b)
  · rintro _ ⟨j, hj, rfl⟩
    have hj' : (j : ℝ) + 1 ≤ L := by exact_mod_cast Nat.succ_le_of_lt (mem_Iio.1 hj)
    rw [Subtype.range_coe_subtype, mem_ofPred_eq, mem_Ioo, lt_div_iff₀ (by positivity),
      div_lt_iff₀ (by positivity)]
    constructor <;> linarith [j.cast_nonneg (α := ℝ)]

/-- The Euler characteristic of a product with the levels. -/
theorem hasEulerChar_productCopies {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {χ : ℤ}
    (hχ : HasEulerChar A χ) (e : A × copyLevels L ≃ₜ B) : HasEulerChar B (χ * L) := by
  have : Finite (copyLevels L) := (finite_copyLevels L).to_subtype
  have h := (hχ.prod_finite (copyLevels L)).of_homeomorph e
  rwa [natCard_copyLevels, mul_comm] at h

end Canon.CableSurface

end
