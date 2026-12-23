/-
The links of the cusps of a developed triangulation with normalised vectors.
-/
import Canon.Lemmas.FareySet.Pleating.Development
import Canon.Lemmas.FareySet.Pleating.LiftData
import Canon.Lemmas.Hyperbolic.CuspLink.TrianglePair
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-!
# The links of the cusps

At a chosen corner the fan gives a polygon in the link of its cusp, whose turning ratios are the
parameters.  For vectors normalised as the parabolic vectors of a discrete group the polygon is
periodic, its chords are long when their ends are far apart, and so segments far apart do not
cross and the far angles vanish.

## Main results

* `FareySet.LiftData.link_div_eq`: the turning ratio is the parameter.
* `FareySet.LiftData.exists_far`: far apart, the chords point one way.
* `FareySet.LiftData.farAngles_eq_zero`: the far angles vanish.
* `FareySet.LiftData.norm_prod_eq_one`: the product of the parameters has norm one.
-/

open Complex Finset
open FareySet.Developing (hdet hdet_swap hdet_self IsDeveloping)
open PlanarPolygon (chordAt angle chord)
open scoped Real

namespace FareySet

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} {T : IdealTriangulation G p cusp ι}

/-- The properties of the normalised parabolic vectors of a discrete group that act as developing
vectors: determinants at least one, exact invariance, finitely many in each bounded set. -/
structure IsNormalised (T : IdealTriangulation G p cusp ι) (x : ι → ℂ) (W : C → ℂ × ℂ) :
    Prop where
  /-- The vectors are developing for the parameters. -/
  developing : IsDeveloping T x W
  /-- The parameters do not vanish. -/
  ne_zero : ∀ i, x i ≠ 0
  /-- Two vectors have determinant at least one. -/
  one_le : ∀ u v, u ≠ v → 1 ≤ ‖hdet (W u) (W v)‖
  /-- The determinants are invariant up to sign. -/
  norm_hdet_smul : ∀ (g : G) u v, ‖hdet (W (g • u)) (W (g • v))‖ = ‖hdet (W u) (W v)‖
  /-- The links are invariant. -/
  chordAt_smul : ∀ (g : G) v a b,
    chordAt (W (g • v)) (W (g • a)) (W (g • b)) = chordAt (W v) (W a) (W b)
  /-- Bounded sets contain finitely many of the vectors. -/
  finite : ∀ R : ℝ, {c | ‖W c‖ ≤ R}.Finite

namespace LiftData

variable (D : LiftData T)

/-- The cusp of a chosen corner. -/
def apex (a : Fin D.n × Fin 3) : C := D.vertex a.1 a.2

/-- The index of the side that ends at a chosen corner. -/
noncomputable def sideLabel (a : Fin D.n × Fin 3) : ι :=
  (Option.isSome_iff_exists.mp (D.isCorner a.1 a.2).2.1).choose

/-- The index of the side at a corner labels that side. -/
theorem sideLabel_spec (a : Fin D.n × Fin 3) :
    T.label s(D.vertex a.1 a.2, D.vertex a.1 (a.2 + 1)) = some (D.sideLabel a) :=
  (Option.isSome_iff_exists.mp (D.isCorner a.1 a.2).2.1).choose_spec

/-- Every index is the index of two sides. -/
theorem card_sideLabel [DecidableEq ι] (i : ι) :
    (univ.filter fun a => D.sideLabel a = i).card = 2 := by
  rw [← D.ncard_label i, ← Set.ncard_coe_finset]
  congr 1
  ext a
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  rw [D.sideLabel_spec a]
  exact ⟨congrArg some, fun h => Option.some_injective _ h⟩

/-- A product over the sides is the square of the product over the edges. -/
theorem prod_sideLabel [Fintype ι] {M : Type*} [CommMonoid M] (f : ι → M) :
    ∏ a, f (D.sideLabel a) = (∏ i, f i) ^ 2 := by
  classical
  rw [← Finset.prod_fiberwise' univ D.sideLabel f, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun i _ => by rw [Finset.prod_const, D.card_sideLabel]

/-- A sum over the sides is twice the sum over the edges. -/
theorem sum_sideLabel [Fintype ι] {M : Type*} [AddCommMonoid M] (f : ι → M) :
    ∑ a, f (D.sideLabel a) = 2 • ∑ i, f i := by
  classical
  rw [← Finset.sum_fiberwise' univ D.sideLabel f, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_const, D.card_sideLabel]

/-- The last side at a chosen corner. -/
def lastSide : Equiv.Perm (Fin D.n × Fin 3) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.addRight 2)

/-- A chosen corner is not at its own ends, and its fan consists of edges. -/
theorem isEdge_fan (a : Fin D.n × Fin 3) (i : ℤ) : T.IsEdge s(D.apex a, D.fan a i) :=
  (D.isCorner_fan a i).2.1

/-- The lifted square at the second edge of the fan. -/
theorem isLiftedSquare_fan (a : Fin D.n × Fin 3) :
    T.IsLiftedSquare (D.fan a 0) (D.fan a 1) (D.fan a 2) (D.apex a) := by
  have h0 := D.isCorner_fan a 0
  have h1 := D.isCorner_fan a 1
  rw [zero_add] at h0
  rw [show (1 : ℤ) + 1 = 2 from rfl] at h1
  obtain ⟨s0, e0, f0, g0⟩ := h0
  obtain ⟨s1, e1, f1, g1⟩ := h1
  refine ⟨?_, ?_, f0, f1, g1, e0, T.isEdge_comm.mp e1⟩
  all_goals
    obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw (D.vertex a.1 a.2)
    have := hbot (D.fan a 0)
    have := hbot (D.fan a 1)
    have := hbot (D.fan a 2)
    simp only [apex, hL] at *
    grind

/-- The chord of the link of the cusp of a corner between two members of its fan. -/
noncomputable def linkChord (Z : C → ℂ × ℂ) (a : Fin D.n × Fin 3) (i j : ℤ) : ℂ :=
  chordAt (Z (D.apex a)) (Z (D.fan a i)) (Z (D.fan a j))

/-- The polygon in the link of the cusp of a corner. -/
noncomputable def link (Z : C → ℂ × ℂ) (a : Fin D.n × Fin 3) (i : ℤ) : ℂ := D.linkChord Z a 0 i

variable {D}

section Developing

variable {x : ι → ℂ} {Z : C → ℂ × ℂ} (hZ : IsDeveloping T x Z)
include hZ

/-- The vectors of an apex and of a cusp of its fan are independent. -/
theorem hdet_apex_fan_ne_zero (a : Fin D.n × Fin 3) (i : ℤ) :
    hdet (Z (D.apex a)) (Z (D.fan a i)) ≠ 0 :=
  hZ.1 _ _ (D.isEdge_fan a i)

/-- The chords are the differences of the vertices of the polygon. -/
theorem linkChord_eq (a : Fin D.n × Fin 3) (i j : ℤ) :
    chord (D.link Z a) i j = D.linkChord Z a i j := by
  rw [chord, link, link, sub_eq_iff_eq_add, linkChord, linkChord, linkChord, add_comm]
  exact (PlanarPolygon.chordAt_add (hdet_apex_fan_ne_zero hZ a 0) (hdet_apex_fan_ne_zero hZ a i)
    (hdet_apex_fan_ne_zero hZ a j)).symm

/-- The first segment does not degenerate. -/
theorem linkChord_zero_one_ne_zero (a : Fin D.n × Fin 3) : D.linkChord Z a 0 1 ≠ 0 := by
  refine div_ne_zero (hZ.1 _ _ ?_) (mul_ne_zero (hdet_apex_fan_ne_zero hZ a 0)
    (hdet_apex_fan_ne_zero hZ a 1))
  have := (D.isCorner_fan a 0).2.2.1
  rw [zero_add] at this
  exact this

/-- **The turning ratio** of the polygon at its second vertex is the parameter of the edge from
there to the cusp. -/
theorem link_div_eq (a : Fin D.n × Fin 3) :
    D.linkChord Z a 1 2 / D.linkChord Z a 0 1 = x (D.sideLabel (D.lastSide a)) := by
  have hsq := D.isLiftedSquare_fan a
  have hl : T.label s(D.fan a 1, D.apex a) = some (D.sideLabel (D.lastSide a)) := by
    rw [← D.sideLabel_spec (D.lastSide a), D.fan_one]
    simp only [lastSide, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_fst, Prod.map_snd,
      Equiv.coe_addRight, apex]
    rw [show a.2 + 2 + 1 = a.2 by generalize a.2 = k; revert k; decide]
  have e := hZ.2 _ _ _ _ _ hsq hl
  obtain ⟨-, -, e01, e12, -, -, -⟩ := hsq
  have n0 := hdet_apex_fan_ne_zero hZ a 0
  have n1 := hdet_apex_fan_ne_zero hZ a 1
  have n2 := hdet_apex_fan_ne_zero hZ a 2
  have n01 := hZ.1 _ _ e01
  have n12 := hZ.1 _ _ e12
  have key : x (D.sideLabel (D.lastSide a)) * hdet (Z (D.fan a 0)) (Z (D.fan a 1)) *
      hdet (Z (D.apex a)) (Z (D.fan a 2)) =
      hdet (Z (D.apex a)) (Z (D.fan a 0)) * hdet (Z (D.fan a 1)) (Z (D.fan a 2)) := by
    simp only [hdet] at e ⊢
    linear_combination -e
  simp only [linkChord, chordAt]
  field_simp
  linear_combination -key

end Developing

section Normalised

variable {x : ι → ℂ} {W : C → ℂ × ℂ} (hW : IsNormalised T x W)
include hW

/-- The link of the next corner is the same polygon one step on. -/
theorem linkChord_next (a : Fin D.n × Fin 3) (i j : ℤ) :
    D.linkChord W (D.next a) i j = D.linkChord W a (i + 1) (j + 1) := by
  obtain ⟨g, hg, hfan⟩ := D.exists_smul_fan a
  rw [linkChord, linkChord, ← hfan i, ← hfan j, ← hW.chordAt_smul g]
  simp only [apex, hg]

/-- The links of the corners at one vertex of the surface are one periodic polygon. -/
theorem linkChord_zpow (m : ℤ) (a : Fin D.n × Fin 3) (i j : ℤ) :
    D.linkChord W ((D.next ^ m) a) i j = D.linkChord W a (i + m) (j + m) := by
  induction m using Int.induction_on generalizing a i j with
  | zero => simp
  | succ k ih =>
    rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply, linkChord_next hW, ih]
    ring_nf
  | pred k ih =>
    have h := linkChord_next hW ((D.next ^ (-(k : ℤ) - 1)) a) (i - 1) (j - 1)
    rw [← Equiv.Perm.mul_apply, mul_self_zpow, sub_add_cancel, sub_add_cancel, sub_add_cancel,
      ih] at h
    rw [← h]
    ring_nf

/-- **Chords with far apart ends are long.** -/
theorem finite_norm_linkChord_le (a : Fin D.n × Fin 3) (M : ℝ) :
    {d : ℤ | ‖D.linkChord W a 0 d‖ ≤ M}.Finite := by
  classical
  obtain ⟨R, hR⟩ := (Finset.univ.image fun b : Fin D.n × Fin 3 =>
    ‖hdet (W (D.apex b)) (W (D.fan b 0))‖).bddAbove
  have hbound : ∀ i, ‖hdet (W (D.apex a)) (W (D.fan a i))‖ ≤ R := by
    intro i
    obtain ⟨q, ⟨hv, hx, -⟩, -⟩ := D.existsUnique _ _ _ (D.isCorner_fan a i)
    have := hW.norm_hdet_smul q.1 (D.vertex q.2.1 q.2.2) (D.vertex q.2.1 (q.2.2 + 1))
    rw [hv, hx, ← D.fan_zero] at this
    rw [apex, this]
    exact hR (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  set B := max R (M * R * R)
  have hfin : {c : C | ‖W c‖ ≤ B * (‖W (D.apex a)‖ + ‖W (D.fan a 0)‖)}.Finite := hW.finite _
  refine (hfin.preimage (D.fan_injective a).injOn).subset fun d hd => ?_
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hd ⊢
  have h0 := hW.developing.1 _ _ (D.isEdge_fan a 0)
  have hd' := hW.developing.1 _ _ (D.isEdge_fan a d)
  refine PlanarPolygon.norm_le_of_norm_hdet_le
    (hW.one_le _ _ (D.isEdge_fan a 0).ne) ((hbound d).trans (le_max_left _ _))
    (le_trans ?_ (le_max_right _ _))
  rw [linkChord, chordAt, norm_div, div_le_iff₀ (norm_pos_iff.mpr (mul_ne_zero h0 hd')),
    norm_mul] at hd
  refine hd.trans ?_
  have hM : 0 ≤ M * (‖hdet (W (D.apex a)) (W (D.fan a 0))‖ *
      ‖hdet (W (D.apex a)) (W (D.fan a d))‖) := (norm_nonneg _).trans hd
  have hM' : 0 ≤ M := nonneg_of_mul_nonneg_left hM
    (mul_pos (norm_pos_iff.mpr h0) (norm_pos_iff.mpr hd'))
  rw [mul_assoc M R R]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hbound 0) (hbound d) (norm_nonneg _)
    ((norm_nonneg _).trans (hbound 0))) hM'

/-- **Far apart, the chords point one way.** -/
theorem exists_far {ε : ℝ} (hε : 0 < ε) : ∃ K : ℕ, 2 ≤ K ∧ ∀ a (d : ℤ), (K : ℤ) ≤ |d| →
    ‖D.linkChord W a 1 d / D.linkChord W a 0 d - 1‖ < ε ∧
    ‖D.linkChord W a 0 (d + 1) / D.linkChord W a 0 d - 1‖ < ε ∧
    ‖D.linkChord W a 1 (d + 1) / D.linkChord W a 1 d - 1‖ < ε ∧
    ‖D.linkChord W a 0 (d + 1) / D.linkChord W a 1 (d + 1) - 1‖ < ε ∧
    ‖D.linkChord W a 1 (d + 1) / D.linkChord W a 0 (d + 1) - 1‖ < ε := by
  classical
  obtain ⟨H, hH⟩ := (Finset.univ.image fun b => ‖D.linkChord W b 0 1‖).bddAbove
  have hH' : ∀ b, ‖D.linkChord W b 0 1‖ ≤ H := fun b =>
    hH (Finset.mem_image_of_mem _ (Finset.mem_univ b))
  set M := H / ε + 2 * |H| + 1 with hM
  have hfin : (⋃ a, {d : ℤ | ‖D.linkChord W a 0 d‖ ≤ M + |H|}).Finite :=
    Set.finite_iUnion fun a => finite_norm_linkChord_le hW a _
  obtain ⟨K, hK⟩ := (hfin.image Int.natAbs).bddAbove
  refine ⟨K + 2, by omega, fun a d hd => ?_⟩
  have far : ∀ e : ℤ, (K : ℤ) < |e| → M + |H| < ‖D.linkChord W a 0 e‖ := fun e he => by
    by_contra hle
    have := hK ⟨e, Set.mem_iUnion.mpr ⟨a, not_lt.mp hle⟩, rfl⟩
    rw [Int.abs_eq_natAbs] at he
    omega
  have hadd : ∀ i j k, D.linkChord W a i j + D.linkChord W a j k = D.linkChord W a i k :=
    fun i j k => PlanarPolygon.chordAt_add (hdet_apex_fan_ne_zero hW.developing a i)
      (hdet_apex_fan_ne_zero hW.developing a j) (hdet_apex_fan_ne_zero hW.developing a k)
  have n01 : ‖D.linkChord W a 0 1‖ ≤ H := hH' a
  have nd : ‖D.linkChord W a d (d + 1)‖ ≤ H := by
    have := linkChord_zpow hW d a 0 1
    rw [zero_add, add_comm (1 : ℤ)] at this
    exact this ▸ hH' _
  have l0 : M < ‖D.linkChord W a 0 d‖ := by linarith [far d (by omega), abs_nonneg H]
  have hd1 : (K : ℤ) < |d + 1| := by
    rcases abs_cases d with h | h <;> rcases abs_cases (d + 1) with h' | h' <;> omega
  have l0' : M < ‖D.linkChord W a 0 (d + 1)‖ := by linarith [far (d + 1) hd1, abs_nonneg H]
  have l1 : ∀ e, (K : ℤ) < |e| → M < ‖D.linkChord W a 1 e‖ := fun e he => by
    have := norm_sub_norm_le (D.linkChord W a 0 e) (D.linkChord W a 0 1)
    rw [← hadd 0 1 e, add_sub_cancel_left] at this
    linarith [far e he, le_abs_self H, hadd 0 1 e ▸ far e he]
  have ratio : ∀ {u v : ℂ}, M < ‖u‖ → ‖v - u‖ ≤ H → ‖v / u - 1‖ < ε := by
    intro u v hu hvu
    have hH0 : 0 ≤ H := (norm_nonneg _).trans hvu
    have hM0 : 0 < M := by positivity
    have hune : u ≠ 0 := fun e => by rw [e, norm_zero] at hu; linarith
    rw [div_sub_one hune, norm_div, div_lt_iff₀ (hM0.trans hu)]
    have : H < ε * M := by
      rw [hM, mul_add, mul_add, mul_div_cancel₀ _ hε.ne']
      linarith [mul_nonneg hε.le (abs_nonneg H)]
    nlinarith
  refine ⟨ratio l0 ?_, ratio l0 ?_, ratio (l1 d (by omega)) ?_,
    ratio (l1 (d + 1) hd1) ?_, ratio l0' ?_⟩
  · rw [← hadd 0 1 d, sub_add_cancel_right, norm_neg]; exact n01
  · rw [← hadd 0 d (d + 1), add_sub_cancel_left]; exact nd
  · rw [← hadd 1 d (d + 1), add_sub_cancel_left]; exact nd
  · rw [← hadd 0 1 (d + 1), add_sub_cancel_right]; exact n01
  · rw [← hadd 0 1 (d + 1), sub_add_cancel_right, norm_neg]; exact n01

/-- **The far angles vanish**, from some distance on. -/
theorem farAngles_eq_zero {K : ℕ}
    (hfar : ∀ a, |angle (D.linkChord W a 0 (K + 1)) (D.linkChord W a 1 (K + 1))| +
      |angle (D.linkChord W a 0 K) (D.linkChord W a 0 (K + 1))| < π / (D.n * 3 + 1))
    (hne : ∀ a, D.linkChord W a 0 K ≠ 0 ∧ D.linkChord W a 0 (K + 1) ≠ 0) :
    PlanarPolygon.farAngles (D.link W) K = 0 := by
  have hcoe : ((PlanarPolygon.farAngles (D.link W) K : ℝ) : Real.Angle) = 0 := by
    have e : ∀ a, ((angle (D.linkChord W a 0 (K + 1)) (D.linkChord W a 1 (K + 1)) +
        angle (D.linkChord W a 0 K) (D.linkChord W a 0 (K + 1)) : ℝ) : Real.Angle) =
        (arg (D.linkChord W (D.next a) 0 K) : Real.Angle) -
          (arg (D.linkChord W a 0 K) : Real.Angle) := by
      intro a
      have h1 : D.linkChord W a 1 (K + 1) = D.linkChord W (D.next a) 0 K := by
        rw [linkChord_next hW, zero_add]
      rw [Real.Angle.coe_add, angle, angle, h1, arg_div_coe_angle (hne _).1 (hne a).2,
        arg_div_coe_angle (hne a).2 (hne a).1]
      abel
    simp only [PlanarPolygon.farAngles, linkChord_eq hW.developing]
    rw [← Real.Angle.coe_coeHom, map_sum]
    simp only [Real.Angle.coe_coeHom, e, Finset.sum_sub_distrib,
      Equiv.sum_comp D.next fun a => ((arg (D.linkChord W a 0 K) : ℝ) : Real.Angle), sub_self]
  obtain ⟨k, hk⟩ := Real.Angle.coe_eq_zero_iff.mp hcoe
  rw [zsmul_eq_mul] at hk
  have hb : |PlanarPolygon.farAngles (D.link W) K| < π := by
    have hπ := Real.pi_pos
    refine lt_of_le_of_lt ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ =>
      (abs_add_le _ _).trans ?_)) (b := ∑ _a : Fin D.n × Fin 3, π / (D.n * 3 + 1)) ?_
    · simp only [linkChord_eq hW.developing]
      exact (hfar a).le
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin, nsmul_eq_mul, mul_div_assoc', div_lt_iff₀ (by positivity)]
      push_cast
      linarith
  rw [← hk, abs_mul, abs_of_pos Real.two_pi_pos] at hb
  have hk0 : k = 0 := by
    by_contra h
    have : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs h
    nlinarith [Real.pi_pos]
  rw [← hk, hk0, Int.cast_zero, zero_mul]

/-- The product of the parameters has norm one. -/
theorem norm_prod_eq_one [Fintype ι] (D : LiftData T) : ‖∏ i, x i‖ = 1 := by
  have h : ∏ a, x (D.sideLabel (D.lastSide a)) = 1 := by
    simp only [← link_div_eq hW.developing]
    rw [Finset.prod_div_distrib, div_eq_one_iff_eq]
    · rw [← Equiv.prod_comp D.next fun a => D.linkChord W a 0 1]
      exact Finset.prod_congr rfl fun a _ => by rw [linkChord_next hW]; norm_num
    · exact Finset.prod_ne_zero_iff.mpr fun a _ => linkChord_zero_one_ne_zero hW.developing a
  rw [Equiv.prod_comp D.lastSide fun b => x (D.sideLabel b), D.prod_sideLabel] at h
  have := congrArg norm h
  rw [norm_pow, norm_one] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this

end Normalised

end LiftData

end FareySet
