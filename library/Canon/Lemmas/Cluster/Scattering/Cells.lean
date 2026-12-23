import Canon.Lemmas.Cluster.Scattering.Crossings
import Canon.Lemmas.Cluster.Scattering.WallProduct
import Canon.Lemmas.Cluster.PolyhedralCone

/-!
# A scattering diagram with prescribed wall functions

For each primitive degree `n` let a wall function be given at every generic point of its
hyperplane, whose coefficient at `X ^ j` depends only on the signs of the degrees up to `j |n|`.
The hyperplane is cut into cells by these signs, and a wall with the function `1 + c * X ^ j` on
each cell, with `c` fixed by the lower coefficients, gives a diagram with these wall functions.
When the given function is trivial far along the direction `p*(n)`, the cells that contain
`p*(n)` carry no wall, so that the walls other than the initial ones are outgoing.

## Main definitions

* `Cluster.HasSignInvariance`: the coefficients depend only on the signs of the degrees.
* `Cluster.cellCoeff`: the coefficient `c` of a cell.

## Main statements

* `Cluster.exists_scatteringDiagram_of_wallFunctions`.
-/

namespace Cluster

open Matrix Finset Filter

variable {ι : Type*} [Fintype ι] {ex : Finset ι} {B : Matrix ι ex ℤ} {k : Type*} [CommRing k]

/-- The exponent map is injective on `ℤ ^ ex` when it is on the degrees. -/
theorem mulVec_injective_of_wallExponent (h : Function.Injective (wallExponent B)) :
    Function.Injective B.mulVec := by
  intro u v huv
  let pos : (ex → ℤ) → ex →₀ ℕ := fun w => Finsupp.equivFunOnFinite.symm fun j => (w j).toNat
  have hval : ∀ w : ex → ℤ, (Nat.cast ∘ (pos w) : ex → ℤ) = fun j => ((w j).toNat : ℤ) :=
    fun w => funext fun j => by simp [pos]
  have h1 : wallExponent B (pos (u - v)) = wallExponent B (pos (v - u)) := by
    have hsub : (Nat.cast ∘ (pos (u - v)) : ex → ℤ) - (Nat.cast ∘ (pos (v - u))) = u - v := by
      rw [hval, hval]
      funext j
      simp only [Pi.sub_apply]
      omega
    have := congrArg B.mulVec hsub
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, huv, sub_self, sub_eq_zero] at this
    exact this
  funext j
  have h2 := DFunLike.congr_fun (h h1) j
  simp only [pos, Finsupp.equivFunOnFinite_symm_apply_apply, Pi.sub_apply] at h2
  omega

/-- The coefficient of a family of series at `X ^ j` depends only on the signs of the degrees up
to `j` times that of the normal. -/
def HasSignInvariance (F : (ex →₀ ℕ) → (ι → ℝ) → PowerSeries k) : Prop :=
  ∀ n : ex →₀ ℕ, Finset.univ.gcd n = 1 → ∀ y y' : ι → ℝ,
    IsGenericOn (wallNormal n) y → IsGenericOn (wallNormal n) y' → ∀ j : ℕ,
      (∀ ν : ex →₀ ℕ, ν.degree ≤ j * n.degree →
        SignType.sign (intPairing (wallNormal ν) y') =
          SignType.sign (intPairing (wallNormal ν) y)) →
      PowerSeries.coeff j (F n y) = PowerSeries.coeff j (F n y')

/-- The series of the coefficient `c` at `X ^ j`. -/
noncomputable def levelSeries (c : k) (j : ℕ) : PowerSeries k :=
  1 + PowerSeries.C c * PowerSeries.X ^ j

/-- The coefficients of `1 + c * X ^ j`. -/
theorem coeff_levelSeries (c : k) {j : ℕ} (hj : 0 < j) (i : ℕ) :
    PowerSeries.coeff i (levelSeries c j) = if i = 0 then 1 else if i = j then c else 0 := by
  rw [levelSeries, map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul_X_pow]
  split_ifs with h1 h2 <;> simp_all

/-- The constants `c i`, one for each level, with `∏ (1 + c i * X ^ i)` equal to `f`, by recursion
on the level. -/
noncomputable def cellCoeff (f : PowerSeries k) : ℕ → k
  | j => PowerSeries.coeff j f -
      PowerSeries.coeff j (∏ i ∈ (Finset.Ico 1 j).attach, levelSeries (cellCoeff f i.1) i.1)
  termination_by j => j
  decreasing_by exact (Finset.mem_Ico.1 i.2).2

/-- The recursion of `cellCoeff`. -/
theorem cellCoeff_eq (f : PowerSeries k) (j : ℕ) :
    cellCoeff f j = PowerSeries.coeff j f -
      PowerSeries.coeff j (∏ i ∈ Finset.Ico 1 j, levelSeries (cellCoeff f i) i) := by
  conv_lhs => rw [cellCoeff]
  rw [Finset.prod_attach (Finset.Ico 1 j) fun i => levelSeries (cellCoeff f i) i]

/-- The constants up to a level depend only on the coefficients up to it. -/
theorem cellCoeff_congr {f f' : PowerSeries k} (J : ℕ)
    (h : ∀ j, 1 ≤ j → j ≤ J → PowerSeries.coeff j f = PowerSeries.coeff j f') :
    ∀ j, 1 ≤ j → j ≤ J → cellCoeff f j = cellCoeff f' j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro h1 hj
    rw [cellCoeff_eq, cellCoeff_eq, h j h1 hj, Finset.prod_congr rfl fun i hi => by
      rw [ih i (Finset.mem_Ico.1 hi).2 (Finset.mem_Ico.1 hi).1
        ((Finset.mem_Ico.1 hi).2.le.trans hj)]]

/-- The constants of `1` vanish. -/
theorem cellCoeff_one {j : ℕ} (hj : 1 ≤ j) : cellCoeff (1 : PowerSeries k) j = 0 := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rw [cellCoeff_eq, Finset.prod_eq_one fun i hi => by
      rw [ih i (Finset.mem_Ico.1 hi).2 (Finset.mem_Ico.1 hi).1, levelSeries, map_zero,
        zero_mul, add_zero], sub_self]

/-- Above its level a factor does not change a coefficient. -/
theorem coeff_mul_levelSeries (g : PowerSeries k) (c : k) {i j : ℕ} (hij : j < i) :
    PowerSeries.coeff j (g * levelSeries c i) = PowerSeries.coeff j g := by
  rw [levelSeries, mul_add, mul_one, map_add, ← mul_assoc, PowerSeries.coeff_mul_X_pow',
    if_neg (by omega), add_zero]

/-- The product of the levels up to `M` has the coefficients of `f` up to `M`. -/
theorem coeff_prod_levelSeries {f : PowerSeries k} (hf : PowerSeries.constantCoeff f = 1)
    (M : ℕ) : ∀ j ≤ M, PowerSeries.coeff j
      (∏ i ∈ Finset.Icc 1 M, levelSeries (cellCoeff f i) i) = PowerSeries.coeff j f := by
  induction M with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := by omega
    simp [hf]
  | succ M ih =>
    intro j hj
    rw [Finset.prod_Icc_succ_top (show 1 ≤ M + 1 by omega)]
    rcases eq_or_lt_of_le hj with rfl | hlt
    · have hconst : PowerSeries.constantCoeff
          (∏ i ∈ Finset.Icc 1 M, levelSeries (cellCoeff f i) i) = 1 := by
        have := ih 0 (Nat.zero_le M)
        rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply,
          PowerSeries.coeff_zero_eq_constantCoeff_apply, hf] at this
      rw [levelSeries, mul_add, mul_one, map_add, ← mul_assoc, PowerSeries.coeff_mul_X_pow',
        if_pos le_rfl, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
        hconst, PowerSeries.constantCoeff_C, one_mul, cellCoeff_eq f (M + 1),
        Finset.Ico_add_one_right_eq_Icc, add_sub_cancel]
    · rw [coeff_mul_levelSeries _ _ hlt, ih j (by omega)]

/-! ### Cells -/

/-- The covectors, with their signs at `y`, of the degrees up to `J` that do not vanish at `y`:
they cut out the cell of `y`. -/
noncomputable def cellCovectors (ex : Finset ι) (J : ℕ) (y : ι → ℝ) : Finset (ι → ℤ) :=
  open Classical in
  ((Finset.Iic (∑ i : ex, Finsupp.single i J)).filter fun ν : ex →₀ ℕ =>
    ν.degree ≤ J ∧ intPairing (wallNormal ν) y ≠ 0).image fun ν =>
      if 0 < intPairing (wallNormal ν) y then wallNormal ν else -wallNormal ν

omit [Fintype ι] in
open Classical in
/-- The degrees up to a bound lie in a finite box. -/
theorem mem_Iic_of_degree_le {ν : ex →₀ ℕ} {J : ℕ} (hν : ν.degree ≤ J) :
    ν ∈ Finset.Iic (∑ i : ex, Finsupp.single i J) := by
  classical
  refine Finset.mem_Iic.2 fun j => ?_
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single j
    (fun i _ h => Finsupp.single_eq_of_ne h.symm) (fun h => absurd (Finset.mem_univ j) h),
    Finsupp.single_eq_same]
  exact (Finsupp.le_degree j ν).trans hν

/-- The value of an opposite covector. -/
theorem intPairing_neg_left (c : ι → ℤ) (x : ι → ℝ) : intPairing (-c) x = -intPairing c x := by
  simp [intPairing, dotProduct, Finset.sum_neg_distrib]

/-- The covectors of a cell are positive at its point. -/
theorem intPairing_pos_of_mem_cellCovectors {J : ℕ} {y : ι → ℝ} {a : ι → ℤ}
    (ha : a ∈ cellCovectors ex J y) : 0 < intPairing a y := by
  classical
  rw [cellCovectors, Finset.mem_image] at ha
  obtain ⟨ν, hν, rfl⟩ := ha
  split_ifs with h
  · exact h
  · rw [intPairing_neg_left]
    linarith [lt_of_le_of_ne (not_lt.1 h) (Finset.mem_filter.1 hν).2.2]

/-- The cell of `y`: the points of the hyperplane of `n` at which the degrees up to `J` have
weakly the signs that they have at `y`. -/
noncomputable def cellSupport (n : ex →₀ ℕ) (J : ℕ) (y : ι → ℝ) : Set (ι → ℝ) :=
  wallHyperplane n ∩ ⋂ a ∈ cellCovectors ex J y, intPairing a ⁻¹' Set.Ici 0

/-- The cell of a point depends only on the signs there. -/
theorem cellCovectors_congr {J : ℕ} {y y' : ι → ℝ}
    (h : ∀ ν : ex →₀ ℕ, ν.degree ≤ J →
      SignType.sign (intPairing (wallNormal ν) y') = SignType.sign (intPairing (wallNormal ν) y)) :
    cellCovectors ex J y' = cellCovectors ex J y := by
  classical
  have h0 : ∀ ν : ex →₀ ℕ, ν.degree ≤ J →
      (intPairing (wallNormal ν) y' = 0 ↔ intPairing (wallNormal ν) y = 0) := fun ν hν => by
    rw [← sign_eq_zero_iff, h ν hν, sign_eq_zero_iff]
  have hpos : ∀ ν : ex →₀ ℕ, ν.degree ≤ J →
      (0 < intPairing (wallNormal ν) y' ↔ 0 < intPairing (wallNormal ν) y) := fun ν hν => by
    rw [← sign_eq_one_iff, h ν hν, sign_eq_one_iff]
  unfold cellCovectors
  rw [Finset.filter_congr (q := fun ν => ν.degree ≤ J ∧ intPairing (wallNormal ν) y ≠ 0)
    fun ν _ => and_congr_right fun hν => not_congr (h0 ν hν)]
  refine Finset.image_congr fun ν hν => ?_
  have hνJ := (Finset.mem_filter.1 (Finset.mem_coe.1 hν)).2.1
  by_cases hp : 0 < intPairing (wallNormal ν) y
  · rw [if_pos hp, if_pos ((hpos ν hνJ).2 hp)]
  · rw [if_neg hp, if_neg fun h' => hp ((hpos ν hνJ).1 h')]

/-- The weak inequality that a degree gives on a cell. -/
theorem nonneg_mul_of_mem_cellSupport {n ν : ex →₀ ℕ} {J : ℕ} {y z : ι → ℝ}
    (hν : ν.degree ≤ J) (hz : z ∈ cellSupport n J y) :
    0 ≤ intPairing (wallNormal ν) y * intPairing (wallNormal ν) z := by
  classical
  rcases lt_trichotomy (intPairing (wallNormal ν) y) 0 with h | h | h
  · have hmem : -wallNormal ν ∈ cellCovectors ex J y := Finset.mem_image.2
      ⟨ν, Finset.mem_filter.2 ⟨mem_Iic_of_degree_le hν, hν, h.ne⟩, if_neg h.not_gt⟩
    have h2 : 0 ≤ intPairing (-wallNormal ν) z := Set.mem_iInter₂.1 hz.2 _ hmem
    rw [intPairing_neg_left] at h2
    exact mul_nonneg_of_nonpos_of_nonpos h.le (by linarith)
  · rw [h, zero_mul]
  · have hmem : wallNormal ν ∈ cellCovectors ex J y := Finset.mem_image.2
      ⟨ν, Finset.mem_filter.2 ⟨mem_Iic_of_degree_le hν, hν, h.ne'⟩, if_pos h⟩
    exact mul_nonneg h.le (Set.mem_iInter₂.1 hz.2 _ hmem)

/-- A generic point of a cell has the signs of its point. -/
theorem sign_eq_of_mem_cellSupport {n : ex →₀ ℕ} (hn : Finset.univ.gcd n = 1) {J : ℕ}
    {y z : ι → ℝ} (hy : IsGenericOn (wallNormal n) y) (hzg : IsGenericOn (wallNormal n) z)
    (hz : z ∈ cellSupport n J y) (ν : ex →₀ ℕ) (hν : ν.degree ≤ J) :
    SignType.sign (intPairing (wallNormal ν) z) = SignType.sign (intPairing (wallNormal ν) y) := by
  have hzero : ∀ {w w' : ι → ℝ}, IsGenericOn (wallNormal n) w → IsGenericOn (wallNormal n) w' →
      intPairing (wallNormal ν) w = 0 → intPairing (wallNormal ν) w' = 0 := fun hw hw' h0 => by
    obtain ⟨c, rfl⟩ := hw.exists_eq_nsmul hn h0
    rw [wallNormal_nsmul, intPairing_zsmul_left, hw'.1, mul_zero]
  have h := nonneg_mul_of_mem_cellSupport hν hz
  rcases lt_trichotomy (intPairing (wallNormal ν) y) 0 with h' | h' | h'
  · have h2 : intPairing (wallNormal ν) z < 0 := lt_of_le_of_ne (by nlinarith)
      fun h0 => h'.ne (hzero hzg hy h0)
    rw [sign_neg h2, sign_neg h']
  · rw [h', hzero hy hzg h']
  · have h2 : 0 < intPairing (wallNormal ν) z := lt_of_le_of_ne (by nlinarith)
      fun h0 => h'.ne' (hzero hzg hy h0.symm)
    rw [sign_pos h2, sign_pos h']

/-- The point of a cell lies in it. -/
theorem mem_cellSupport_self {n : ex →₀ ℕ} (J : ℕ) {y : ι → ℝ}
    (hy : intPairing (wallNormal n) y = 0) : y ∈ cellSupport n J y :=
  ⟨hy, Set.mem_iInter₂.2 fun _ ha => (intPairing_pos_of_mem_cellCovectors ha).le⟩

/-- A cell spans the hyperplane of its normal. -/
theorem finrank_span_cellSupport {n : ex →₀ ℕ} (hn : n ≠ 0) (J : ℕ) {y : ι → ℝ}
    (hy : intPairing (wallNormal n) y = 0) :
    Module.finrank ℝ (Submodule.span ℝ (cellSupport n J y)) + 1 = Fintype.card ι := by
  classical
  have hc : (Int.cast ∘ wallNormal n : ι → ℝ) ≠ 0 := fun h =>
    wallNormal_ne_zero hn (funext fun i => by simpa using congrFun h i)
  let cast : (ι → ℤ) → ι → ℝ := fun a => Int.cast ∘ a
  have heq : cellSupport n J y = {x : ι → ℝ | (Int.cast ∘ wallNormal n : ι → ℝ) ⬝ᵥ x = 0 ∧
      ∀ a ∈ (cellCovectors ex J y).image cast, 0 ≤ a ⬝ᵥ x} := by
    ext x
    simp only [cellSupport, wallHyperplane, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
      Set.mem_Ici, Set.mem_ofPred_eq, Finset.forall_mem_image]
    rfl
  rw [heq]
  refine finrank_span_polyhedralCone hc _ (p := y) hy ?_
  rw [Finset.forall_mem_image]
  exact fun a ha => intPairing_pos_of_mem_cellCovectors ha

/-- The wall of the level `j` on the cell of `y`. -/
noncomputable def cellWall (hB : ∀ i l : ex, B i l = -B l i)
    (hinj : Function.Injective B.mulVec) {n : ex →₀ ℕ} (hn : Finset.univ.gcd n = 1) {y : ι → ℝ}
    (hy : intPairing (wallNormal n) y = 0) (f : PowerSeries k) {j : ℕ} (hj : 0 < j) : Wall B k where
  support := cellSupport n (j * n.degree) y
  normal := n
  series := levelSeries (cellCoeff f j) j
  skew := hB
  injective := hinj
  normal_primitive := hn
  series_constantCoeff := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_levelSeries _ hj, if_pos rfl]
  support_polyhedral := ⟨cellCovectors ex (j * n.degree) y, rfl⟩
  support_dim := finrank_span_cellSupport (ne_zero_of_gcd_eq_one hn) _ hy

/-- The initial wall of an index. -/
noncomputable def initialWall (hB : ∀ i l : ex, B i l = -B l i)
    (hinj : Function.Injective B.mulVec) (i : ex) : Wall B k where
  support := wallHyperplane (Finsupp.single i 1)
  normal := Finsupp.single i 1
  series := 1 + PowerSeries.X
  skew := hB
  injective := hinj
  normal_primitive := gcd_single_one i
  series_constantCoeff := by simp
  support_polyhedral := ⟨∅, by simp⟩
  support_dim := by
    have hc : (Int.cast ∘ wallNormal (Finsupp.single i 1 : ex →₀ ℕ) : ι → ℝ) ≠ 0 := fun h =>
      wallNormal_ne_zero (Finsupp.single_ne_zero.2 one_ne_zero : (Finsupp.single i 1 : ex →₀ ℕ) ≠ 0)
        (funext fun l => by simpa using congrFun h l)
    rw [show wallHyperplane (Finsupp.single i 1 : ex →₀ ℕ) = ((LinearMap.ker (dotProductBilin ℝ ℝ
      (Int.cast ∘ wallNormal (Finsupp.single i 1 : ex →₀ ℕ) : ι → ℝ)) :
        Submodule ℝ (ι → ℝ)) : Set (ι → ℝ)) from rfl, Submodule.span_eq]
    exact finrank_ker_dotProduct hc

/-- Walls with the same support, normal and function are equal. -/
theorem Wall.eq_of_data {W W' : Wall B k} (h1 : W.support = W'.support)
    (h2 : W.normal = W'.normal) (h3 : W.series = W'.series) : W = W' := by
  cases W
  cases W'
  simp_all

/-- There is a diagram that contains the initial walls, has all its other walls outgoing and has
the given wall functions at the generic points, when these depend only on the signs, are `1 + X`
on the hyperplanes of the unit vectors and are trivial far along `p*(n)` for the other `n`. -/
theorem exists_scatteringDiagram_of_wallFunctions (hB : ∀ i l : ex, B i l = -B l i)
    (hinj : Function.Injective (wallExponent B)) (F : (ex →₀ ℕ) → (ι → ℝ) → PowerSeries k)
    (hone : ∀ n : ex →₀ ℕ, Finset.univ.gcd n = 1 → ∀ y : ι → ℝ,
      IsGenericOn (wallNormal n) y → PowerSeries.constantCoeff (F n y) = 1)
    (hsign : HasSignInvariance F)
    (hinit : ∀ (i : ex) (y : ι → ℝ), IsGenericOn (wallNormal (Finsupp.single i 1 : ex →₀ ℕ)) y →
      F (Finsupp.single i 1) y = 1 + PowerSeries.X)
    (hout : ∀ n : ex →₀ ℕ, Finset.univ.gcd n = 1 → (∀ i : ex, n ≠ Finsupp.single i 1) →
      ∀ y : ι → ℝ, IsGenericOn (wallNormal n) y → ∀ j : ℕ, 0 < j → ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
        IsGenericOn (wallNormal n) (y + T • fun i => (wallExponent B n i : ℝ)) →
          PowerSeries.coeff j (F n (y + T • fun i => (wallExponent B n i : ℝ))) = 0) :
    ∃ 𝔇 : ScatteringDiagram B k, (∀ i : ex, ∃ W ∈ 𝔇.walls, W.IsInitial i) ∧
      (∀ W ∈ 𝔇.walls, (∀ i : ex, ¬ W.IsInitial i) → ¬ W.IsIncoming) ∧
      ∀ n : ex →₀ ℕ, Finset.univ.gcd n = 1 → ∀ y : ι → ℝ, IsGenericOn (wallNormal n) y →
        ∀ N j : ℕ, j * n.degree ≤ N →
          PowerSeries.coeff j (𝔇.wallProductAt N y) = PowerSeries.coeff j (F n y) := by
  classical
  have hinjB := mulVec_injective_of_wallExponent hinj
  let IsCell : Wall B k → Prop := fun W => ∃ (n : ex →₀ ℕ) (hn : Finset.univ.gcd n = 1)
    (y : ι → ℝ) (hy : IsGenericOn (wallNormal n) y) (j : ℕ) (hj : 0 < j),
      (∀ i : ex, n ≠ Finsupp.single i 1) ∧ cellCoeff (F n y) j ≠ 0 ∧
        W = cellWall hB hinjB hn hy.1 (F n y) hj
  -- equal signs give the same constants and the same cell
  have hcongr : ∀ (n : ex →₀ ℕ), Finset.univ.gcd n = 1 → ∀ (y y' : ι → ℝ),
      IsGenericOn (wallNormal n) y → IsGenericOn (wallNormal n) y' → ∀ (j : ℕ),
      (∀ ν : ex →₀ ℕ, ν.degree ≤ j * n.degree →
        SignType.sign (intPairing (wallNormal ν) y') =
          SignType.sign (intPairing (wallNormal ν) y)) →
      ∀ i, 1 ≤ i → i ≤ j → cellCoeff (F n y') i = cellCoeff (F n y) i := by
    intro n hn y y' hy hy' j h
    refine cellCoeff_congr j fun i _ hi => (hsign n hn y y' hy hy' i fun ν hν => h ν ?_).symm
    exact hν.trans (Nat.mul_le_mul_right _ hi)
  have hwallEq : ∀ (n : ex →₀ ℕ) (hn : Finset.univ.gcd n = 1) (y y' : ι → ℝ)
      (hy : IsGenericOn (wallNormal n) y) (hy' : IsGenericOn (wallNormal n) y') (j : ℕ)
      (hj : 0 < j), (∀ ν : ex →₀ ℕ, ν.degree ≤ j * n.degree →
        SignType.sign (intPairing (wallNormal ν) y') =
          SignType.sign (intPairing (wallNormal ν) y)) →
      cellWall hB hinjB hn hy'.1 (F n y') hj = cellWall hB hinjB hn hy.1 (F n y) hj := by
    intro n hn y y' hy hy' j hj h
    refine Wall.eq_of_data ?_ rfl ?_
    · simp only [cellWall, cellSupport, cellCovectors_congr h]
    · simp only [cellWall, hcongr n hn y y' hy hy' j h j hj le_rfl]
  -- finitely many walls to each order
  have hfin : ∀ N, {W : Wall B k |
      ((∃ i, W = initialWall hB hinjB i) ∨ IsCell W) ∧ W.NontrivialAt N}.Finite := by
    intro N
    have h1 : (Set.range fun i : ex => (initialWall hB hinjB i : Wall B k)).Finite :=
      Set.finite_range _
    set box := Finset.Iic (∑ i : ex, Finsupp.single i N)
    let key : Wall B k → (ex →₀ ℕ) × Finset (ι → ℤ) × ℕ → Prop := fun W t =>
      ∃ (hn : Finset.univ.gcd t.1 = 1) (y : ι → ℝ) (hy : IsGenericOn (wallNormal t.1) y)
        (hj : 0 < t.2.2), cellCovectors ex (t.2.2 * t.1.degree) y = t.2.1 ∧
          W = cellWall hB hinjB hn hy.1 (F t.1 y) hj
    set covs := ((box.image wallNormal) ∪ (box.image fun ν => -wallNormal ν)).powerset
    refine (h1.union ((box ×ˢ covs ×ˢ Finset.Icc 1 N).finite_toSet.biUnion fun t _ =>
      Set.Subsingleton.finite (s := {W | key W t}) fun W hW W' hW' => ?_)).subset ?_
    · obtain ⟨hn, y, hy, hj, hc, rfl⟩ := hW
      obtain ⟨_, y', hy', _, hc', rfl⟩ := hW'
      refine hwallEq t.1 hn y' y hy' hy t.2.2 hj fun ν hν => ?_
      refine sign_eq_of_mem_cellSupport hn hy' hy ?_ ν hν
      refine ⟨hy.1, ?_⟩
      rw [hc', ← hc]
      exact (mem_cellSupport_self _ hy.1).2
    · rintro W ⟨⟨i, rfl⟩ | ⟨n, hn, y, hy, j, hj, -, -, rfl⟩, i', hi', hiN, hcoeff⟩
      · exact Or.inl ⟨i, rfl⟩
      right
      simp only [cellWall] at hiN hcoeff
      rw [coeff_levelSeries _ hj, if_neg hi'.ne'] at hcoeff
      obtain rfl : i' = j := by
        by_contra hne
        exact hcoeff (if_neg hne)
      have hdeg := Nat.pos_of_ne_zero fun h0 =>
        ne_zero_of_gcd_eq_one hn ((Finsupp.degree_eq_zero_iff n).1 h0)
      have hjN : i' ≤ N := le_trans (Nat.le_mul_of_pos_right _ hdeg) hiN
      refine Set.mem_iUnion₂.2 ⟨(n, cellCovectors ex (i' * n.degree) y, i'), ?_,
        hn, y, hy, hj, rfl, rfl⟩
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Icc]
      refine ⟨mem_Iic_of_degree_le ((Nat.le_mul_of_pos_left _ hj).trans hiN), ?_, hj, hjN⟩
      rw [Finset.mem_powerset]
      intro a ha
      rw [cellCovectors, Finset.mem_image] at ha
      obtain ⟨ν, hν, rfl⟩ := ha
      have hmem := mem_Iic_of_degree_le ((Finset.mem_filter.1 hν).2.1.trans hiN)
      split_ifs
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hmem)
      · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨ν, hmem, rfl⟩)
  let 𝔇 : ScatteringDiagram B k :=
    ⟨{W | (∃ i, W = initialWall hB hinjB i) ∨ IsCell W}, hfin⟩
  refine ⟨𝔇, fun i => ⟨initialWall hB hinjB i, Or.inl ⟨i, rfl⟩, rfl, rfl, rfl⟩, ?_, ?_⟩
  · rintro W (⟨i, rfl⟩ | ⟨n, hn, y, hy, j, hj, hunit, hne, rfl⟩) hW
    · exact absurd ⟨rfl, rfl, rfl⟩ (hW i)
    intro hinc
    refine hne ?_
    set p : ι → ℝ := fun i => (wallExponent B n i : ℝ)
    have hp : p ∈ cellSupport n (j * n.degree) y := hinc
    have hnp : intPairing (wallNormal n) p = 0 := hp.1
    choose! T₀ hT₀ using fun i (hi : 0 < i) => hout n hn hunit y hy i hi
    obtain ⟨Tm, hTm⟩ := ((Finset.range (j + 1)).image T₀).bddAbove
    obtain ⟨T, hT, hTg⟩ := hy.exists_add_smul_ge hnp (max Tm 0)
    set z := y + T • p
    have hmem : z ∈ cellSupport n (j * n.degree) y := by
      refine ⟨hTg.1, Set.mem_iInter₂.2 fun a ha => ?_⟩
      change 0 ≤ intPairing a z
      rw [intPairing_add_right, intPairing_smul_right]
      exact add_nonneg (intPairing_pos_of_mem_cellCovectors ha).le
        (mul_nonneg ((le_max_right _ _).trans hT) (Set.mem_iInter₂.1 hp.2 a ha))
    rw [← hcongr n hn y z hy hTg j (sign_eq_of_mem_cellSupport hn hy hTg hmem) j hj le_rfl,
      ← cellCoeff_one (k := k) hj]
    refine cellCoeff_congr j (fun i h1 hi => ?_) j hj le_rfl
    rw [PowerSeries.coeff_one, if_neg (by omega)]
    refine hT₀ i h1 T ((hTm ?_).trans ((le_max_left _ _).trans hT)) hTg
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega)))
  · intro n hn y hy N j hj
    have hdeg := Nat.pos_of_ne_zero fun h0 =>
      ne_zero_of_gcd_eq_one hn ((Finsupp.degree_eq_zero_iff n).1 h0)
    have hnormal : ∀ W ∈ 𝔇.walls, y ∈ W.support → W.normal = n := fun W _ hW =>
      hy.normal_eq hn W.normal_primitive (W.intPairing_eq_zero hW)
    by_cases hunit : ∃ i : ex, n = Finsupp.single i 1
    · obtain ⟨i, rfl⟩ := hunit
      rw [hinit i y hy]
      have honly : ∀ W ∈ 𝔇.wallsAt N y, W = initialWall hB hinjB i := by
        intro W hW
        obtain ⟨hmem, hyW, -⟩ := ScatteringDiagram.mem_wallsAt.1 hW
        have hWn := hnormal W hmem hyW
        rcases hmem with ⟨i', rfl⟩ | ⟨n', hn', y', hy', j', hj', hunit', -, rfl⟩
        · rw [Finsupp.single_left_injective one_ne_zero hWn]
        · exact absurd hWn (hunit' i)
      rw [ScatteringDiagram.wallProductAt]
      by_cases hmem : initialWall hB hinjB i ∈ 𝔇.wallsAt N y
      · rw [Finset.eq_singleton_iff_unique_mem.2 ⟨hmem, honly⟩, Finset.prod_singleton]
        rfl
      · rw [Finset.eq_empty_of_forall_notMem fun W hW => hmem (honly W hW ▸ hW),
          Finset.prod_empty, map_add, PowerSeries.coeff_X]
        rcases eq_or_ne j 1 with rfl | hj1
        · have h10 : (1 : k) = 0 := by
            by_contra h10
            refine hmem (ScatteringDiagram.mem_wallsAt.2 ⟨Or.inl ⟨i, rfl⟩, hy.1,
              1, one_pos, hj, ?_⟩)
            simp [initialWall, PowerSeries.coeff_one, h10]
          rw [if_pos rfl, h10, add_zero]
        · rw [if_neg hj1, add_zero]
    push Not at hunit
    set f := F n y
    set I := (Finset.Icc 1 (N / n.degree)).filter fun i => cellCoeff f i ≠ 0
    have hI : ∀ i ∈ I, 0 < i := fun i hi => (Finset.mem_Icc.1 (Finset.mem_filter.1 hi).1).1
    let w : {i // i ∈ I} → Wall B k := fun i => cellWall hB hinjB hn hy.1 f (hI i i.2)
    have hwinj : Function.Injective w := fun a b hab => by
      have h := congrArg (fun W : Wall B k => PowerSeries.coeff (a : ℕ) W.series) hab
      simp only [w, cellWall, coeff_levelSeries _ (hI a a.2),
        coeff_levelSeries _ (hI b b.2), if_neg (hI a a.2).ne'] at h
      refine Subtype.ext (by_contra fun hne => (Finset.mem_filter.1 a.2).2 ?_)
      simpa [hne] using h
    have hset : 𝔇.wallsAt N y = Finset.univ.image w := by
      ext W
      rw [ScatteringDiagram.mem_wallsAt]
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hmem, hyW, i, hi, hiN, hcoeff⟩
        have hWn := hnormal W hmem hyW
        rcases hmem with ⟨i', rfl⟩ | ⟨n', hn', y', hy', j', hj', -, hne, rfl⟩
        · exact absurd hWn.symm (hunit i')
        obtain rfl : n' = n := hWn
        simp only [cellWall] at hiN hcoeff hyW
        rw [coeff_levelSeries _ hj', if_neg hi.ne'] at hcoeff
        obtain rfl : i = j' := by
          by_contra hne'
          exact hcoeff (if_neg hne')
        have hs := sign_eq_of_mem_cellSupport hn hy' hy hyW
        have hc := hcongr n' hn y' y hy' hy i hs i hi le_rfl
        refine ⟨⟨i, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hi, ?_⟩, by rw [hc]; exact hne⟩⟩, ?_⟩
        · exact (Nat.le_div_iff_mul_le hdeg).2 hiN
        · exact hwallEq n' hn y' y hy' hy i hi hs
      · rintro ⟨⟨i, hiI⟩, rfl⟩
        obtain ⟨hiIcc, hne⟩ := Finset.mem_filter.1 hiI
        refine ⟨Or.inr ⟨n, hn, y, hy, i, hI i hiI, hunit, hne, rfl⟩,
          mem_cellSupport_self _ hy.1, i, hI i hiI,
          (Nat.le_div_iff_mul_le hdeg).1 (Finset.mem_Icc.1 hiIcc).2, ?_⟩
        simp only [w, cellWall, coeff_levelSeries _ (hI i hiI), if_neg (hI i hiI).ne']
        simpa using hne
    rw [ScatteringDiagram.wallProductAt, hset, Finset.prod_image hwinj.injOn,
      show (∏ a, (w a).series) = ∏ i ∈ I, levelSeries (cellCoeff f i) i from
        Finset.prod_coe_sort I fun i => levelSeries (cellCoeff f i) i,
      show (∏ i ∈ I, levelSeries (cellCoeff f i) i) =
          ∏ i ∈ Finset.Icc 1 (N / n.degree), levelSeries (cellCoeff f i) i from
        Finset.prod_filter_of_ne (p := fun i => cellCoeff f i ≠ 0) fun i _ h h0 => h (by
          rw [h0, levelSeries, map_zero, zero_mul, add_zero]),
      coeff_prod_levelSeries (hone n hn y hy) _ j ((Nat.le_div_iff_mul_le hdeg).2 hj)]

end Cluster
