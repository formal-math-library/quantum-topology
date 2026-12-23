/-
Tests for the limit set of a group of isometries of hyperbolic 3-space.
-/
import Canon.Hyperbolic.LimitSet
import Canon.Hyperbolic.CuspCompactification
import Canon.Geometry.Hyperbolic.PoincareBall.LimitSet.Sanity
import Canon.Lemmas.Hyperbolic.AffineMatrix
import Canon.Lemmas.Hyperbolic.HalfSpaceTopology
import Canon.Lemmas.Hyperbolic.IdealMoebius
import Canon.Lemmas.Hyperbolic.PicardCanonicalCell
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Tests for `Hyperbolic.limitSet`

* A finite point `w` is in the limit set when orbit points come arbitrarily near `(w, 0)`; the
  point at infinity is when the orbit is unbounded in `ℂ × ℝ`.
* The set is closed, grows with the group and does not depend on the base point.  Conjugating the
  group by a matrix moves it by that Möbius transformation, so the orientation preserving elements
  of the group leave it invariant.
* A subgroup of finite index has the same limit set.
* A finite group has no limit point; a loxodromic cyclic group has its two fixed points, so `1` is
  not one of them; a parabolic cyclic group has its fixed point alone.
* The modular group, which is not elementary, has the circle `ℝ ∪ {∞}` as limit set.
* It is the limit set of the Poincaré ball model, read through stereographic projection.
* For the classes of a subgroup of `SL(2, ℂ)` in `PSL(2, ℂ)` it is that of their isometries.
  Conjugating a subgroup of `PSL(2, ℂ)` by the class of a matrix moves its limit set by the Möbius
  transformation of the matrix, and a subgroup of finite index has the same limit set.
-/

noncomputable section

namespace Hyperbolic.LimitSetSanity

open Complex Matrix Set Filter Topology OnePoint
open scoped MatrixGroups

/-- The coordinates of the orbit of `x` under `Γ`. -/
def orbitCoords (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) (x : UpperHalfSpace) :
    Set (ℂ × ℝ) :=
  {v | ∃ γ ∈ Γ, (γ x).coords = v}

/-- The base point `(0, 1)`. -/
def base : UpperHalfSpace :=
  UpperHalfSpace.mk 0 1 one_pos

variable {Γ Γ' : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}

/-- Orbit points lie near a point at infinity exactly when it is in the closure of the orbit. -/
theorem frequently_idealNhds_iff (x : UpperHalfSpace) (p : OnePoint ℂ) :
    (∃ᶠ y in idealNhds p, ∃ γ ∈ Γ, γ x = y) ↔ OnePoint.map (fun z : ℂ => (z, (0 : ℝ))) p ∈
      closure (((↑) : ℂ × ℝ → OnePoint (ℂ × ℝ)) '' orbitCoords Γ x) := by
  rw [mem_closure_iff_frequently, idealNhds, frequently_comap]
  refine frequently_congr (Eventually.of_forall fun q => ?_)
  constructor
  · rintro ⟨y, rfl, γ, hγ, rfl⟩
    exact ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩
    exact ⟨γ x, rfl, γ, hγ, rfl⟩

/-- The limit set through the coordinates of the orbit of the base point. -/
theorem mem_limitSet_iff (p : OnePoint ℂ) :
    p ∈ limitSet Γ ↔ OnePoint.map (fun z : ℂ => (z, (0 : ℝ))) p ∈
      closure (((↑) : ℂ × ℝ → OnePoint (ℂ × ℝ)) '' orbitCoords Γ base) :=
  frequently_idealNhds_iff base p

/-- A finite point is in the closure of a set in the one-point compactification exactly when it
is in the closure of the set. -/
theorem coe_mem_closure_image {X : Type*} [TopologicalSpace X] {S : Set X} {x : X} :
    (x : OnePoint X) ∈ closure (((↑) : X → OnePoint X) '' S) ↔ x ∈ closure S := by
  rw [isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image S]
  rfl

/-- The point at infinity is in the closure of a set exactly when the set is unbounded. -/
theorem infty_mem_closure_image {X : Type*} [PseudoMetricSpace X] [ProperSpace X] {S : Set X} :
    (∞ : OnePoint X) ∈ closure (((↑) : X → OnePoint X) '' S) ↔ ¬ Bornology.IsBounded S := by
  constructor
  · intro h hb
    have hK : IsCompact (closure S) := hb.isCompact_closure
    have hcl : IsClosed (((↑) : X → OnePoint X) '' closure S) :=
      OnePoint.isClosed_image_coe.2 ⟨isClosed_closure, hK⟩
    exact OnePoint.infty_notMem_image_coe
      (closure_minimal (image_mono subset_closure) hcl h)
  · intro hS
    rw [mem_closure_iff_nhds_basis OnePoint.hasBasis_nhds_infty]
    rintro K ⟨-, hK⟩
    by_contra hcon
    refine hS (hK.isBounded.subset fun x hx => ?_)
    by_contra hxK
    exact hcon ⟨x, mem_image_of_mem _ hx, Or.inl ⟨x, hxK, rfl⟩⟩

/-- A finite limit point is a point of the plane to which orbit points come arbitrarily near. -/
theorem coe_mem_limitSet_iff (w : ℂ) :
    (w : OnePoint ℂ) ∈ limitSet Γ ↔ ((w, (0 : ℝ)) : ℂ × ℝ) ∈ closure (orbitCoords Γ base) := by
  rw [mem_limitSet_iff]
  exact coe_mem_closure_image

/-- Infinity is a limit point exactly when the orbit is unbounded. -/
theorem infty_mem_limitSet_iff :
    ∞ ∈ limitSet Γ ↔ ¬ Bornology.IsBounded (orbitCoords Γ base) := by
  rw [mem_limitSet_iff]
  exact infty_mem_closure_image

/-- The limit set is closed. -/
theorem isClosed_limitSet : IsClosed (limitSet Γ) := by
  have heq : limitSet Γ = OnePoint.map (fun z : ℂ => (z, (0 : ℝ))) ⁻¹'
      closure (((↑) : ℂ × ℝ → OnePoint (ℂ × ℝ)) '' orbitCoords Γ base) :=
    Set.ext mem_limitSet_iff
  rw [heq]
  refine isClosed_closure.preimage ?_
  have h : IsClosedEmbedding fun z : ℂ => ((z, (0 : ℝ)) : ℂ × ℝ) :=
    Isometry.isClosedEmbedding (Isometry.of_dist_eq fun a b => by simp [Prod.dist_eq])
  exact continuous_map h.continuous
    (by rw [coclosedCompact_eq_cocompact, coclosedCompact_eq_cocompact]; exact h.tendsto_cocompact)

/-- A larger group has a larger limit set. -/
theorem limitSet_mono (h : Γ ≤ Γ') : limitSet Γ ⊆ limitSet Γ' :=
  fun _ hp => hp.mono fun _ ⟨γ, hγ, hx⟩ => ⟨γ, h hγ, hx⟩

/-! ### The base point -/

/-- A bound on the Euclidean distance of the images of two points. -/
theorem dist_coords_apply_le (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (x y : UpperHalfSpace) :
    dist (γ x).coords (γ y).coords ≤ (γ y).t * (Real.exp (dist x y) - 1) := by
  have h := HalfSpaceAux.dist_prod_le_rawDist (γ x).z (γ y).z (γ x).t_pos (γ y).t_pos
  rwa [show HalfSpaceAux.rawDist (γ x).z (γ x).t (γ y).z (γ y).t = dist x y from
    γ.isometry.dist_eq x y] at h

/-- The orbit of any point accumulates at the same points of the plane. -/
theorem closure_orbitCoords_plane_mono (x y : UpperHalfSpace) (w : ℂ)
    (h : ((w, (0 : ℝ)) : ℂ × ℝ) ∈ closure (orbitCoords Γ y)) :
    ((w, (0 : ℝ)) : ℂ × ℝ) ∈ closure (orbitCoords Γ x) := by
  rw [Metric.mem_closure_iff] at h ⊢
  intro ε hε
  set C := Real.exp (dist x y)
  have hC : 0 < C := Real.exp_pos _
  obtain ⟨_, ⟨γ, hγ, rfl⟩, hd⟩ := h (ε / C) (div_pos hε hC)
  refine ⟨_, ⟨γ, hγ, rfl⟩, ?_⟩
  have ht : (γ y).t ≤ dist ((w, (0 : ℝ)) : ℂ × ℝ) (γ y).coords := by
    rw [Prod.dist_eq]
    refine le_trans ?_ (le_max_right _ _)
    simp [Real.dist_eq, abs_of_pos (γ y).t_pos]
  have hC1 : 0 ≤ C - 1 := sub_nonneg.2 (Real.one_le_exp dist_nonneg)
  calc dist ((w, (0 : ℝ)) : ℂ × ℝ) (γ x).coords
      ≤ dist ((w, (0 : ℝ)) : ℂ × ℝ) (γ y).coords + dist (γ x).coords (γ y).coords := by
        rw [dist_comm (γ x).coords]
        exact dist_triangle _ _ _
    _ ≤ dist ((w, (0 : ℝ)) : ℂ × ℝ) (γ y).coords
        + dist ((w, (0 : ℝ)) : ℂ × ℝ) (γ y).coords * (C - 1) := by
        gcongr
        exact (dist_coords_apply_le γ x y).trans (mul_le_mul_of_nonneg_right ht hC1)
    _ = dist ((w, (0 : ℝ)) : ℂ × ℝ) (γ y).coords * C := by ring
    _ < ε := by rwa [← lt_div_iff₀ hC]

/-- Boundedness of an orbit does not depend on the point. -/
theorem isBounded_orbitCoords_mono (x y : UpperHalfSpace)
    (h : Bornology.IsBounded (orbitCoords Γ y)) : Bornology.IsBounded (orbitCoords Γ x) := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ × ℝ)).1 h
  refine (Metric.isBounded_iff_subset_closedBall (0 : ℂ × ℝ)).2
    ⟨R * (Real.exp (dist x y) - 1) + R, ?_⟩
  rintro _ ⟨γ, hγ, rfl⟩
  have hγy : dist (γ y).coords (0 : ℂ × ℝ) ≤ R := hR ⟨γ, hγ, rfl⟩
  have ht : (γ y).t ≤ R := by
    refine le_trans ?_ hγy
    rw [Prod.dist_eq]
    refine le_trans ?_ (le_max_right _ _)
    simp [abs_of_pos (γ y).t_pos]
  refine (dist_triangle _ (γ y).coords _).trans ?_
  gcongr
  exact (dist_coords_apply_le γ x y).trans
    (mul_le_mul_of_nonneg_right ht (sub_nonneg.2 (Real.one_le_exp dist_nonneg)))

/-- The limit set does not depend on the base point. -/
theorem mem_limitSet_iff_of_basePoint (x : UpperHalfSpace) (p : OnePoint ℂ) :
    p ∈ limitSet Γ ↔ ∃ᶠ y in idealNhds p, ∃ γ ∈ Γ, γ x = y := by
  rw [frequently_idealNhds_iff, mem_limitSet_iff]
  induction p using OnePoint.rec with
  | infty =>
    rw [OnePoint.map_infty, infty_mem_closure_image, infty_mem_closure_image]
    exact not_congr ⟨isBounded_orbitCoords_mono x base, isBounded_orbitCoords_mono base x⟩
  | coe w =>
    rw [OnePoint.map_some, coe_mem_closure_image, coe_mem_closure_image]
    exact ⟨closure_orbitCoords_plane_mono x base w, closure_orbitCoords_plane_mono base x w⟩

/-! ### Subgroups of finite index -/

/-- If finitely many isometries carry every element of `Γ'` into `Γ`, then every limit point of
`Γ'` is one of `Γ`. -/
theorem limitSet_subset_of_finite {ι : Type*} [Finite ι] (a : ι → UpperHalfSpace ≃ᵢ UpperHalfSpace)
    (ha : ∀ γ ∈ Γ', ∃ i, γ * a i ∈ Γ) : limitSet Γ' ⊆ limitSet Γ := by
  intro p hp
  by_contra hcon
  have hall : ∀ i, ∀ᶠ y in idealNhds p, ¬∃ γ ∈ Γ, γ ((a i)⁻¹ base) = y :=
    fun i => not_frequently.1 fun hf => hcon ((mem_limitSet_iff_of_basePoint _ p).2 hf)
  refine hp ((eventually_all.2 hall).mono ?_)
  rintro y hy ⟨γ, hγ, rfl⟩
  obtain ⟨i, hi⟩ := ha γ hγ
  exact hy i ⟨γ * a i, hi, by simp [base]⟩

/-- A subgroup `Γ` of finite index in `Γ'` has the limit set of `Γ'`. -/
theorem limitSet_eq_of_relIndex_ne_zero (h : Γ ≤ Γ') (hi : Γ.relIndex Γ' ≠ 0) :
    limitSet Γ = limitSet Γ' := by
  refine Subset.antisymm (limitSet_mono h) ?_
  have : (Γ.subgroupOf Γ').FiniteIndex := ⟨hi⟩
  have : Finite (Γ' ⧸ Γ.subgroupOf Γ') := Subgroup.finite_quotient_of_finiteIndex
  refine limitSet_subset_of_finite (fun c : Γ' ⧸ Γ.subgroupOf Γ' => c.out) fun γ hγ => ?_
  let g : Γ' := ⟨γ, hγ⟩
  refine ⟨(g⁻¹ : Γ'), ?_⟩
  have := Subgroup.mem_subgroupOf.1
    (QuotientGroup.eq.1 (QuotientGroup.out_eq' ((g⁻¹ : Γ') : Γ' ⧸ Γ.subgroupOf Γ')))
  simpa [g] using Γ.inv_mem this

/-! ### Conjugation -/

/-- Conjugating by a matrix moves limit points by its Möbius transformation. -/
theorem moebiusAtInfinity_mem_limitSet (g : SL(2, ℂ)) {p : OnePoint ℂ} (hp : p ∈ limitSet Γ) :
    moebiusAtInfinity g p ∈ limitSet (Γ.map (MulAut.conj (moebius g)).toMonoidHom) := by
  rw [mem_limitSet_iff_of_basePoint (moebius g base)]
  refine (tendsto_smul_idealNhds g p).frequently (hp.mono ?_)
  rintro _ ⟨γ, hγ, rfl⟩
  exact ⟨_, Subgroup.mem_map_of_mem _ hγ, by simp [base]; rfl⟩

/-- Conjugating a group by a matrix moves the limit set by its Möbius transformation. -/
theorem limitSet_map_conj (g : SL(2, ℂ)) :
    limitSet (Γ.map (MulAut.conj (moebius g)).toMonoidHom) =
      moebiusAtInfinity g '' limitSet Γ := by
  refine Subset.antisymm (fun p hp => ⟨moebiusAtInfinity g⁻¹ p, ?_, ?_⟩) ?_
  · have h := moebiusAtInfinity_mem_limitSet g⁻¹ hp
    rwa [Subgroup.map_map, show (MulAut.conj (moebius g⁻¹)).toMonoidHom.comp
      (MulAut.conj (moebius g)).toMonoidHom = MonoidHom.id _ from MonoidHom.ext fun a => by
        simp [mul_assoc], Subgroup.map_id] at h
  · change Matrix.SpecialLinearGroup.toGL g • Matrix.SpecialLinearGroup.toGL g⁻¹ • p = p
    rw [← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
  · rintro _ ⟨p, hp, rfl⟩
    exact moebiusAtInfinity_mem_limitSet g hp

/-- The orientation preserving elements of a group leave its limit set invariant. -/
theorem moebiusAtInfinity_image_limitSet {g : SL(2, ℂ)} (hg : moebius g ∈ Γ) :
    moebiusAtInfinity g '' limitSet Γ = limitSet Γ := by
  rw [← limitSet_map_conj]
  congr 1
  refine le_antisymm ?_ fun γ hγ => ?_
  · rintro _ ⟨γ, hγ, rfl⟩
    exact Γ.mul_mem (Γ.mul_mem hg hγ) (Γ.inv_mem hg)
  · exact ⟨(moebius g)⁻¹ * γ * moebius g, Γ.mul_mem (Γ.mul_mem (Γ.inv_mem hg) hγ) hg,
      by simp [mul_assoc]⟩

/-! ### Examples -/

/-- A finite group has empty limit set. -/
theorem limitSet_eq_empty_of_finite [Finite Γ] : limitSet Γ = ∅ := by
  have hfin : (orbitCoords Γ base).Finite :=
    (Set.finite_range fun γ : Γ => ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) base).coords).subset
      fun _ ⟨γ, hγ, h⟩ => ⟨⟨γ, hγ⟩, h⟩
  refine eq_empty_of_forall_notMem fun p hp => ?_
  induction p using OnePoint.rec with
  | infty => exact infty_mem_limitSet_iff.1 hp hfin.isBounded
  | coe w =>
    rw [coe_mem_limitSet_iff, hfin.isClosed.closure_eq] at hp
    obtain ⟨γ, -, hγ⟩ := hp
    exact (γ base).t_pos.ne' (congrArg Prod.snd hγ)

/-- The trivial group has empty limit set. -/
theorem limitSet_bot : limitSet (⊥ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) = ∅ :=
  limitSet_eq_empty_of_finite

/-- The powers of a dilation. -/
theorem affineMatrix_zpow (u : ℂ) (n : ℤ) : affineMatrix u 0 ^ n = affineMatrix (n * u) 0 := by
  let f : Multiplicative ℂ →* SL(2, ℂ) :=
    { toFun := fun v => affineMatrix v.toAdd 0
      map_one' := affineMatrix_zero_zero
      map_mul' := fun v w => by rw [affineMatrix_mul]; simp }
  have := map_zpow f (Multiplicative.ofAdd u) n
  simpa [f] using this.symm

/-- The powers of a translation. -/
theorem affineMatrix_translation_zpow (c : ℂ) (n : ℤ) :
    affineMatrix 0 c ^ n = affineMatrix 0 (n * c) := by
  let f : Multiplicative ℂ →* SL(2, ℂ) :=
    { toFun := fun v => affineMatrix 0 v.toAdd
      map_one' := affineMatrix_zero_zero
      map_mul' := fun v w => by
        rw [affineMatrix_mul]
        simp [add_comm] }
  have := map_zpow f (Multiplicative.ofAdd c) n
  simpa [f] using this.symm

/-- An orbit of the cyclic group of a matrix. -/
theorem orbitCoords_zpowers (g : SL(2, ℂ)) (x : UpperHalfSpace) :
    orbitCoords (Subgroup.zpowers (moebius g)) x = range fun n : ℤ => ((g ^ n) • x).coords := by
  ext v
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hγ
    exact ⟨n, by rw [← map_zpow]; rfl⟩
  · rintro ⟨n, rfl⟩
    exact ⟨moebius g ^ n, Subgroup.mem_zpowers_iff.2 ⟨n, rfl⟩, by rw [← map_zpow]; rfl⟩

/-- The orbit of the base point under the dilations by powers of `exp u`. -/
theorem orbitCoords_dilation (u : ℂ) :
    orbitCoords (Subgroup.zpowers (moebius (affineMatrix u 0))) base =
      range fun n : ℤ => ((0 : ℂ), Real.exp (n * u.re)) := by
  rw [orbitCoords_zpowers]
  congr 1
  funext n
  refine Prod.ext ?_ ?_
  · simp [affineMatrix_zpow, affineMatrix_smul_z, base]
  · simp [affineMatrix_zpow, affineMatrix_smul_t, base]

/-- The limit set of the cyclic group of a dilation `z ↦ exp u * z` with `re u ≠ 0` is the pair of
its fixed points `0` and `∞`. -/
theorem limitSet_dilation {u : ℂ} (hu : u.re ≠ 0) :
    limitSet (Subgroup.zpowers (moebius (affineMatrix u 0))) = {((0 : ℂ) : OnePoint ℂ), ∞} := by
  have hlarge : ∀ R : ℝ, ∃ n : ℤ, R < Real.exp (n * u.re) := by
    intro R
    rcases hu.lt_or_gt with hneg | hpos
    · obtain ⟨m, hm⟩ := exists_nat_gt (R / (-u.re))
      refine ⟨-(m : ℤ), lt_of_lt_of_le ?_ (Real.add_one_le_exp _)⟩
      rw [div_lt_iff₀ (neg_pos.2 hneg)] at hm
      push_cast
      linarith
    · obtain ⟨m, hm⟩ := exists_nat_gt (R / u.re)
      refine ⟨(m : ℤ), lt_of_lt_of_le ?_ (Real.add_one_le_exp _)⟩
      rw [div_lt_iff₀ hpos] at hm
      push_cast
      linarith
  ext p
  induction p using OnePoint.rec with
  | infty =>
    rw [infty_mem_limitSet_iff, orbitCoords_dilation]
    refine iff_of_true (fun hb => ?_) (Or.inr rfl)
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ × ℝ)).1 hb
    obtain ⟨n, hn⟩ := hlarge R
    have := hR ⟨n, rfl⟩
    simp [abs_of_pos (Real.exp_pos _)] at this
    linarith [this.2]
  | coe w =>
    rw [coe_mem_limitSet_iff, orbitCoords_dilation]
    constructor
    · intro h
      have hsub : (range fun n : ℤ => ((0 : ℂ), Real.exp (n * u.re))) ⊆
          Prod.fst ⁻¹' {(0 : ℂ)} := by
        rintro _ ⟨n, rfl⟩
        rfl
      have := closure_minimal hsub (isClosed_singleton.preimage continuous_fst) h
      exact Or.inl (congrArg _ this)
    · rintro (hw | hw)
      · obtain rfl : w = 0 := OnePoint.coe_injective hw
        rw [Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨n, hn⟩ := hlarge ε⁻¹
        refine ⟨_, ⟨-n, rfl⟩, ?_⟩
        simp only [Prod.dist_eq, dist_self, Real.dist_eq, zero_sub, abs_neg]
        rw [max_lt_iff, abs_of_pos (Real.exp_pos _), Int.cast_neg, neg_mul, Real.exp_neg]
        exact ⟨hε, inv_lt_of_inv_lt₀ hε hn⟩
      · exact absurd hw (coe_ne_infty w)

/-- The point `1` is no limit point of the group generated by `z ↦ exp 2 * z`. -/
theorem one_notMem_limitSet_dilation :
    ((1 : ℂ) : OnePoint ℂ) ∉ limitSet (Subgroup.zpowers (moebius (affineMatrix 2 0))) := by
  rw [limitSet_dilation (by norm_num)]
  simp

/-- The translation by `c` moves a point of the sphere as it should. -/
theorem moebiusAtInfinity_translation (c : ℂ) :
    moebiusAtInfinity (affineMatrix 0 c) ∞ = ∞ ∧ ∀ z : ℂ,
      moebiusAtInfinity (affineMatrix 0 c) (z : OnePoint ℂ) = ((z + c : ℂ) : OnePoint ℂ) := by
  obtain ⟨h00, h01, h10, h11⟩ := affineMatrix_apply 0 c
  constructor
  · simp [moebiusAtInfinity, OnePoint.smul_infty_eq_ite, h10]
  · intro z
    simp [moebiusAtInfinity, OnePoint.smul_some_eq_ite, h00, h01, h10, h11]

/-- The loxodromic group with fixed points `I` and `∞` has these two limit points. -/
theorem limitSet_dilation_at_I :
    limitSet ((Subgroup.zpowers (moebius (affineMatrix 2 0))).map
        (MulAut.conj (moebius (affineMatrix 0 I))).toMonoidHom) =
      {((I : ℂ) : OnePoint ℂ), ∞} := by
  rw [limitSet_map_conj, limitSet_dilation (by norm_num), image_pair,
    (moebiusAtInfinity_translation I).1, (moebiusAtInfinity_translation I).2]
  simp

/-- The limit set of the cyclic group of `z ↦ z + 1` is its fixed point `∞` alone. -/
theorem limitSet_translation :
    limitSet (Subgroup.zpowers (moebius (affineMatrix 0 1))) = {∞} := by
  have horb : orbitCoords (Subgroup.zpowers (moebius (affineMatrix 0 1))) base =
      range fun n : ℤ => ((n : ℂ), (1 : ℝ)) := by
    rw [orbitCoords_zpowers]
    congr 1
    funext n
    refine Prod.ext ?_ ?_
    · simp [affineMatrix_translation_zpow, affineMatrix_smul_z, base]
    · simp [affineMatrix_translation_zpow, affineMatrix_smul_t, base]
  ext p
  induction p using OnePoint.rec with
  | infty =>
    rw [infty_mem_limitSet_iff, horb]
    refine iff_of_true (fun hb => ?_) rfl
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ × ℝ)).1 hb
    obtain ⟨m, hm⟩ := exists_nat_gt R
    have := hR ⟨(m : ℤ), rfl⟩
    simp at this
    linarith [this.1]
  | coe w =>
    rw [coe_mem_limitSet_iff, horb]
    refine iff_of_false (fun h => ?_) (coe_ne_infty w)
    have hsub : (range fun n : ℤ => ((n : ℂ), (1 : ℝ))) ⊆ Prod.snd ⁻¹' {(1 : ℝ)} := by
      rintro _ ⟨n, rfl⟩
      rfl
    exact zero_ne_one (closure_minimal hsub (isClosed_singleton.preimage continuous_snd) h :
      (0 : ℝ) = 1)

/-! ### Subgroups of `PSL(2, ℂ)` -/

/-- The scalar matrices give the identity isometry. -/
theorem moebius_of_mem_center {z : SL(2, ℂ)} (hz : z ∈ Subgroup.center SL(2, ℂ)) :
    moebius z = 1 := by
  obtain ⟨r, hr, hzr⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hz
  refine IsometryEquiv.ext fun x => ?_
  change z • x = x
  rcases (sq_eq_one_iff (a := r)).1 (by simpa using hr) with rfl | rfl <;>
    exact UpperHalfSpace.ext (by simp [smul_z_eq, ← hzr]) (by simp [smul_t_eq, ← hzr])

/-- The classes of a subgroup of `SL(2, ℂ)` have the limit set of its isometries. -/
theorem pslLimitSet_map (K : Subgroup SL(2, ℂ)) :
    pslLimitSet (K.map (QuotientGroup.mk' _)) = limitSet (K.map moebius) := by
  unfold pslLimitSet
  congr 1
  refine le_antisymm ?_ (Subgroup.map_mono fun k hk => Subgroup.mem_map_of_mem _ hk)
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨k, hk, hkg⟩ := hg
  refine ⟨k, hk, ?_⟩
  rw [show g = k * (k⁻¹ * g) by group, map_mul, moebius_of_mem_center (QuotientGroup.eq.1 hkg),
    mul_one]

/-- The matrices with integer entries in `SL(2, ℂ)`: the modular group. -/
def modularGroup : Subgroup SL(2, ℂ) :=
  (Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ)).range

/-- The limit set of the modular group is the circle through the real numbers and `∞`. -/
theorem limitSet_modularGroup :
    limitSet (modularGroup.map moebius) =
      insert ∞ (((↑) : ℂ → OnePoint ℂ) '' {w : ℂ | w.im = 0}) := by
  have hentry : ∀ (M : SL(2, ℤ)) (i j : Fin 2),
      Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ) M i j = ((M i j : ℤ) : ℂ) :=
    fun _ _ _ => rfl
  have hinf : ∞ ∈ limitSet (modularGroup.map moebius) := by
    refine limitSet_mono (Γ := Subgroup.zpowers (moebius (affineMatrix 0 1))) ?_
      (by rw [limitSet_translation]; rfl)
    rw [Subgroup.zpowers_le]
    refine Subgroup.mem_map_of_mem _ ⟨⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩, ?_⟩
    obtain ⟨h00, h01, h10, h11⟩ := affineMatrix_apply 0 1
    ext i j
    refine (hentry _ i j).trans ?_
    fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
  ext p
  induction p using OnePoint.rec with
  | infty => exact iff_of_true hinf (mem_insert _ _)
  | coe w =>
    simp only [mem_insert_iff, coe_ne_infty, false_or, mem_image, OnePoint.coe_eq_coe,
      exists_eq_right, mem_ofPred_eq]
    constructor
    · intro h
      rw [coe_mem_limitSet_iff] at h
      have hsub : orbitCoords (modularGroup.map moebius) base ⊆
          (fun v : ℂ × ℝ => v.1.im) ⁻¹' {(0 : ℝ)} := by
        rintro _ ⟨_, ⟨_, ⟨M, rfl⟩, rfl⟩, rfl⟩
        change (Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ) M • base).z.im = 0
        simp [smul_z_eq, base, Complex.div_ofReal_im, -Complex.ofReal_add, hentry]
      exact closure_minimal hsub
        (isClosed_singleton.preimage (Complex.continuous_im.comp continuous_fst)) h
    · intro hw
      obtain ⟨x, rfl⟩ : ∃ x : ℝ, (x : ℂ) = w := ⟨w.re, Complex.ext rfl (by simp [hw])⟩
      have hcl : IsClosed {x : ℝ | ((x : ℂ) : OnePoint ℂ) ∈ limitSet (modularGroup.map moebius)} :=
        isClosed_limitSet.preimage (continuous_coe.comp Complex.continuous_ofReal)
      have hrat : range ((↑) : ℚ → ℝ) ⊆
          {x : ℝ | ((x : ℂ) : OnePoint ℂ) ∈ limitSet (modularGroup.map moebius)} := by
        rintro _ ⟨q, rfl⟩
        obtain ⟨u, v, huv⟩ : IsCoprime q.num (q.den : ℤ) :=
          Int.isCoprime_iff_gcd_eq_one.2 (by simpa [Int.gcd] using q.reduced)
        let M : SL(2, ℤ) := ⟨!![q.num, -v; (q.den : ℤ), u], by
          simp [Matrix.det_fin_two]
          linarith⟩
        have hM : moebius (Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ) M) ∈
            modularGroup.map moebius := Subgroup.mem_map_of_mem _ ⟨M, rfl⟩
        rw [mem_ofPred_eq, ← moebiusAtInfinity_image_limitSet hM]
        refine ⟨∞, hinf, ?_⟩
        rw [moebiusAtInfinity_infty_of_ne (by rw [hentry]; simp [M]), hentry, hentry]
        simp [M, Rat.cast_def]
      exact closure_minimal hrat hcl (Rat.denseRange_cast x)

/-- The classes of the modular group in `PSL(2, ℂ)` have the same circle as limit set. -/
theorem pslLimitSet_modularGroup :
    pslLimitSet (modularGroup.map (QuotientGroup.mk' _)) =
      insert ∞ (((↑) : ℂ → OnePoint ℂ) '' {w : ℂ | w.im = 0}) := by
  rw [pslLimitSet_map, limitSet_modularGroup]

/-- The trivial subgroup of `PSL(2, ℂ)` has empty limit set. -/
theorem pslLimitSet_bot :
    pslLimitSet (⊥ : Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)) = ∅ := by
  rw [← Subgroup.map_bot (QuotientGroup.mk' (Subgroup.center SL(2, ℂ))), pslLimitSet_map,
    Subgroup.map_bot, limitSet_bot]

/-- The loxodromic class of `z ↦ exp 2 * z` has the limit points `0` and `∞`. -/
theorem pslLimitSet_dilation :
    pslLimitSet (Subgroup.zpowers
        (affineMatrix 2 0 : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)) =
      {((0 : ℂ) : OnePoint ℂ), ∞} := by
  have h := pslLimitSet_map (Subgroup.zpowers (affineMatrix 2 0))
  rw [MonoidHom.map_zpowers, MonoidHom.map_zpowers, limitSet_dilation (by norm_num)] at h
  exact h

/-- A subgroup `H` of finite index in `G` has the limit set of `G`. -/
theorem pslLimitSet_eq_of_relIndex_ne_zero
    {H G : Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)} (h : H ≤ G)
    (hi : H.relIndex G ≠ 0) : pslLimitSet H = pslLimitSet G := by
  refine Subset.antisymm (limitSet_mono (Subgroup.map_mono (Subgroup.comap_mono h))) ?_
  have : (H.subgroupOf G).FiniteIndex := ⟨hi⟩
  have : Finite (G ⧸ H.subgroupOf G) := Subgroup.finite_quotient_of_finiteIndex
  choose B hB using QuotientGroup.mk'_surjective (Subgroup.center SL(2, ℂ))
  refine limitSet_subset_of_finite (fun c : G ⧸ H.subgroupOf G => moebius (B c.out)) ?_
  rintro _ ⟨A, hA, rfl⟩
  let g : G := ⟨QuotientGroup.mk' _ A, hA⟩
  refine ⟨(g⁻¹ : G), _, ?_, map_mul moebius A _⟩
  have := Subgroup.mem_subgroupOf.1
    (QuotientGroup.eq.1 (QuotientGroup.out_eq' ((g⁻¹ : G) : G ⧸ H.subgroupOf G)))
  have := H.inv_mem this
  rw [SetLike.mem_coe, Subgroup.mem_comap, map_mul, hB]
  simpa [g] using this

/-- Conjugating a subgroup of `PSL(2, ℂ)` by the class of a matrix moves its limit set by the
Möbius transformation of the matrix. -/
theorem pslLimitSet_map_conj (g : SL(2, ℂ))
    (G : Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)) :
    pslLimitSet (G.map (MulAut.conj (QuotientGroup.mk' _ g)).toMonoidHom) =
      moebiusAtInfinity g '' pslLimitSet G := by
  set K := G.comap (QuotientGroup.mk' (Subgroup.center SL(2, ℂ)))
  have hG : G = K.map (QuotientGroup.mk' _) :=
    (Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _) G).symm
  have h1 : (MulAut.conj (QuotientGroup.mk' (Subgroup.center SL(2, ℂ)) g)).toMonoidHom.comp
      (QuotientGroup.mk' _) = (QuotientGroup.mk' _).comp (MulAut.conj g).toMonoidHom :=
    MonoidHom.ext fun a => by simp
  have h2 : moebius.comp (MulAut.conj g).toMonoidHom =
      (MulAut.conj (moebius g)).toMonoidHom.comp moebius := MonoidHom.ext fun a => by simp
  rw [hG, pslLimitSet_map, ← limitSet_map_conj, Subgroup.map_map, h1, ← Subgroup.map_map,
    pslLimitSet_map, Subgroup.map_map, h2, ← Subgroup.map_map]

/-- The class of `z ↦ z + 1` generates a group whose only limit point is `∞`. -/
theorem pslLimitSet_translation :
    pslLimitSet (Subgroup.zpowers
        (affineMatrix 0 1 : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)) = {∞} := by
  have h := pslLimitSet_map (Subgroup.zpowers (affineMatrix 0 1))
  rw [MonoidHom.map_zpowers, MonoidHom.map_zpowers, limitSet_translation] at h
  exact h

/-- The loxodromic class with the fixed points `I` and `∞` has these two limit points, and not
`-I`. -/
theorem pslLimitSet_dilation_at_I :
    pslLimitSet ((Subgroup.zpowers
        (affineMatrix 2 0 : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)).map
        (MulAut.conj (QuotientGroup.mk' _ (affineMatrix 0 I))).toMonoidHom) =
      {((I : ℂ) : OnePoint ℂ), ∞} := by
  rw [pslLimitSet_map_conj, pslLimitSet_dilation, image_pair,
    (moebiusAtInfinity_translation I).1, (moebiusAtInfinity_translation I).2, zero_add]

/-! ### The Poincaré ball -/

/-- Euclidean space of dimension three, in which the ball model lies. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The centre of the inversion from the half-space to the ball is `(0, -1)`: the squared distance
from it. -/
def inversionDen (v : ℂ × ℝ) : ℝ :=
  normSq v.1 + (v.2 + 1) ^ 2

/-- The inversion carrying the upper half-space to the unit ball. -/
def toBall (v : ℂ × ℝ) : E3 :=
  !₂[2 * v.1.re / inversionDen v, 2 * v.1.im / inversionDen v,
    (normSq v.1 + v.2 ^ 2 - 1) / inversionDen v]

/-- The north pole, the image of the point at infinity. -/
def north : E3 :=
  !₂[0, 0, 1]

/-- The inversion has no pole in the closed upper half-space. -/
theorem inversionDen_pos {v : ℂ × ℝ} (h : 0 ≤ v.2) : 0 < inversionDen v := by
  unfold inversionDen
  nlinarith [normSq_nonneg v.1]

/-- The distance of the images under the inversion. -/
theorem norm_sq_toBall_sub {v w : ℂ × ℝ} (hv : 0 ≤ v.2) (hw : 0 ≤ w.2) :
    ‖toBall v - toBall w‖ ^ 2 =
      4 * (normSq (v.1 - w.1) + (v.2 - w.2) ^ 2) / (inversionDen v * inversionDen w) := by
  have hv' := (inversionDen_pos hv).ne'
  have hw' := (inversionDen_pos hw).ne'
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, toBall, PiLp.sub_apply]
  simp
  field_simp
  simp only [inversionDen, normSq_apply, sub_re, sub_im]
  ring

/-- The distance of an image from the north pole. -/
theorem norm_sq_toBall_sub_north {v : ℂ × ℝ} (hv : 0 ≤ v.2) :
    ‖toBall v - north‖ ^ 2 = 4 / inversionDen v := by
  have hv' := (inversionDen_pos hv).ne'
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, toBall, north, PiLp.sub_apply]
  simp
  field_simp
  simp only [inversionDen, normSq_apply]
  ring

/-- The norm of an image. -/
theorem one_sub_norm_sq_toBall {v : ℂ × ℝ} (hv : 0 ≤ v.2) :
    1 - ‖toBall v‖ ^ 2 = 4 * v.2 / inversionDen v := by
  have hv' := (inversionDen_pos hv).ne'
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, toBall]
  simp
  field_simp
  simp only [inversionDen, normSq_apply]
  ring

/-- The squared distance from the north pole, in coordinates of the ball. -/
def ballDen (v : E3) : ℝ :=
  v 0 ^ 2 + v 1 ^ 2 + (1 - v 2) ^ 2

/-- The inverse inversion, from the ball to the half-space. -/
def fromBall (v : E3) : ℂ × ℝ :=
  (⟨2 * v 0 / ballDen v, 2 * v 1 / ballDen v⟩, (1 - ‖v‖ ^ 2) / ballDen v)

/-- The inverse inversion has no pole off the north pole. -/
theorem ballDen_pos {v : E3} (hv : v 2 ≠ 1) : 0 < ballDen v := by
  unfold ballDen
  have : 0 < (1 - v 2) ^ 2 := by positivity [sub_ne_zero.2 (Ne.symm hv)]
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

/-- The inverse inversion is a right inverse. -/
theorem toBall_fromBall {v : E3} (hv : v 2 ≠ 1) : toBall (fromBall v) = v := by
  have h := (ballDen_pos hv).ne'
  have hden : inversionDen (fromBall v) = 4 / ballDen v := by
    simp only [inversionDen, fromBall, normSq_apply]
    field_simp
    simp only [ballDen, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    ring
  ext i
  fin_cases i <;> simp only [toBall, hden] <;> simp [fromBall, normSq_apply] <;> field_simp
  · ring
  · ring
  · simp only [ballDen, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    ring

/-- The inverse inversion is a left inverse. -/
theorem fromBall_toBall {v : ℂ × ℝ} (hv : 0 ≤ v.2) : fromBall (toBall v) = v := by
  have h := (inversionDen_pos hv).ne'
  have hden : ballDen (toBall v) = 4 / inversionDen v := by
    simp only [ballDen, toBall]
    simp
    field_simp
    simp only [inversionDen, normSq_apply]
    ring
  refine Prod.ext (Complex.ext ?_ ?_) ?_
  · simp only [fromBall, hden]
    simp [toBall]
    field_simp
    ring
  · simp only [fromBall, hden]
    simp [toBall]
    field_simp
    ring
  · simp only [fromBall, hden, one_sub_norm_sq_toBall hv]
    field_simp

/-- The third coordinate of a point of the open ball is not `1`. -/
theorem apply_two_ne_one (v : Metric.ball (0 : E3) 1) : (v : E3) 2 ≠ 1 := fun h => by
  have hv := mem_ball_zero_iff.1 v.2
  have := PiLp.norm_apply_le (p := 2) (v : E3) 2
  simp [h] at this
  linarith

/-- The bijection of the upper half-space with the ball. -/
def ballEquiv : UpperHalfSpace ≃ Metric.ball (0 : E3) 1 where
  toFun p := ⟨toBall p.coords, mem_ball_zero_iff.2 (by
    have h := one_sub_norm_sq_toBall (v := p.coords) p.t_pos.le
    have : 0 < 4 * p.coords.2 / inversionDen p.coords :=
      div_pos (by linarith [p.t_pos, UpperHalfSpace.coords_snd p]) (inversionDen_pos p.t_pos.le)
    nlinarith [norm_nonneg (toBall p.coords)])⟩
  invFun v := UpperHalfSpace.mk (fromBall v).1 (fromBall v).2 (by
    refine div_pos ?_ (ballDen_pos (apply_two_ne_one v))
    nlinarith [mem_ball_zero_iff.1 v.2, norm_nonneg (v : E3)])
  left_inv p := UpperHalfSpace.coords_injective (fromBall_toBall (v := p.coords) p.t_pos.le)
  right_inv v := Subtype.ext (toBall_fromBall (apply_two_ne_one v))

/-- The bijection with the ball carries the base point to the centre. -/
theorem ballEquiv_base : ballEquiv base = PoincareBall.centre := by
  refine Subtype.ext ?_
  change toBall base.coords = 0
  ext i
  fin_cases i <;> simp [toBall, base, inversionDen, UpperHalfSpace.coords]

/-- The bijection with the ball is an isometry of the two hyperbolic distances. -/
theorem hyperbolicDist_ballEquiv (p q : UpperHalfSpace) :
    PoincareBall.hyperbolicDist (ballEquiv p) (ballEquiv q) = dist p q := by
  rw [← Real.arcosh_cosh (dist_nonneg (x := p) (y := q)), PoincareBall.hyperbolicDist]
  congr 1
  have hd : Real.cosh (dist p q) = _ :=
    HalfSpaceAux.cosh_rawDist p.z q.z p.t_pos q.t_pos
  rw [hd]
  change 1 + 2 * ‖toBall p.coords - toBall q.coords‖ ^ 2 /
    ((1 - ‖toBall p.coords‖ ^ 2) * (1 - ‖toBall q.coords‖ ^ 2)) = _
  rw [norm_sq_toBall_sub (v := p.coords) (w := q.coords) p.t_pos.le q.t_pos.le,
    one_sub_norm_sq_toBall (v := p.coords) p.t_pos.le,
    one_sub_norm_sq_toBall (v := q.coords) q.t_pos.le]
  have hp := (inversionDen_pos (v := p.coords) p.t_pos.le).ne'
  have hq := (inversionDen_pos (v := q.coords) q.t_pos.le).ne'
  have := p.t_pos.ne'
  have := q.t_pos.ne'
  simp only [UpperHalfSpace.coords_fst, UpperHalfSpace.coords_snd]
  field_simp
  ring

/-- An isometry of the half-space as an isometry of the ball model. -/
def ballAction :
    (UpperHalfSpace ≃ᵢ UpperHalfSpace) →* PoincareBall.isometryGroup E3 where
  toFun γ := ⟨ballEquiv.permCongr γ.toEquiv, fun u v => by
    obtain ⟨x, rfl⟩ := ballEquiv.surjective u
    obtain ⟨y, rfl⟩ := ballEquiv.surjective v
    simp [hyperbolicDist_ballEquiv, γ.isometry.dist_eq]⟩
  map_one' := Subtype.ext (Equiv.ext fun u => by simp)
  map_mul' γ δ := Subtype.ext (Equiv.ext fun u => by simp)

/-- The orbit of the centre of the ball is the image of the orbit of the base point. -/
theorem orbit_map_ballAction :
    PoincareBall.orbit (Γ.map ballAction) PoincareBall.centre = toBall '' orbitCoords Γ base := by
  ext v
  constructor
  · rintro ⟨⟨_, γ, hγ, rfl⟩, rfl⟩
    refine ⟨_, ⟨γ, hγ, rfl⟩, ?_⟩
    simp [ballAction, ← ballEquiv_base]
    rfl
  · rintro ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩
    refine ⟨⟨ballAction γ, γ, hγ, rfl⟩, ?_⟩
    simp [ballAction, ← ballEquiv_base]
    rfl

/-- Stereographic projection onto the unit sphere. -/
def toSphere : OnePoint ℂ → E3 :=
  fun p => p.elim north fun z => toBall (z, 0)

/-- An orbit avoids the boundary plane. -/
theorem snd_nonneg_of_mem {x : UpperHalfSpace} {v : ℂ × ℝ}
    (hv : v ∈ orbitCoords Γ x) : 0 ≤ v.2 := by
  obtain ⟨γ, -, rfl⟩ := hv
  exact (γ x).t_pos.le

/-- A point of the plane is in the closure of a subset of the upper half-space exactly when its
image is in the closure of the image. -/
theorem toBall_mem_closure_iff {S : Set (ℂ × ℝ)} (hS : ∀ v ∈ S, 0 ≤ v.2) (w : ℂ) :
    toBall (w, 0) ∈ closure (toBall '' S) ↔ ((w, (0 : ℝ)) : ℂ × ℝ) ∈ closure S := by
  set q : ℂ × ℝ := (w, 0)
  have hq : 0 ≤ q.2 := le_rfl
  constructor
  · intro h
    rw [Metric.mem_closure_iff] at h ⊢
    intro ε hε
    have hD := inversionDen_pos hq
    set a := ‖toBall q - north‖
    have ha2 : a ^ 2 = 4 / inversionDen q := norm_sq_toBall_sub_north hq
    have ha : 0 < a := by
      refine (norm_nonneg _).lt_of_ne fun h0 => ?_
      have h4 : a = 0 := h0.symm
      have : (4 : ℝ) / inversionDen q = 0 := by rw [← ha2, h4]; ring
      exact absurd this (div_pos four_pos hD).ne'
    obtain ⟨_, ⟨v, hv, rfl⟩, hd⟩ :=
      h (min (a / 2) (ε / inversionDen q)) (lt_min (by linarith) (div_pos hε hD))
    refine ⟨v, hv, ?_⟩
    rw [dist_eq_norm, lt_min_iff] at hd
    have hv' := inversionDen_pos (hS v hv)
    have hb : a / 2 ≤ ‖toBall v - north‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub (toBall q) (toBall v) north
      linarith [hd.1]
    have hDv : inversionDen v ≤ 4 * inversionDen q := by
      have h1 : (a / 2) ^ 2 ≤ 4 / inversionDen v := by
        rw [← norm_sq_toBall_sub_north (hS v hv)]
        exact pow_le_pow_left₀ (by linarith) hb 2
      rw [div_pow, ha2, div_div, div_le_div_iff₀ (by positivity) hv'] at h1
      linarith
    set δ := ‖toBall q - toBall v‖
    have hsum : normSq (q.1 - v.1) + (q.2 - v.2) ^ 2 =
        δ ^ 2 * (inversionDen q * inversionDen v) / 4 := by
      rw [norm_sq_toBall_sub hq (hS v hv)]
      field_simp
    have hle : normSq (q.1 - v.1) + (q.2 - v.2) ^ 2 ≤ (δ * inversionDen q) ^ 2 := by
      rw [hsum]
      nlinarith [mul_le_mul_of_nonneg_left hDv (mul_nonneg (sq_nonneg δ) hD.le)]
    have hlt : δ * inversionDen q < ε := by
      have := hd.2
      rwa [lt_div_iff₀ hD] at this
    have hnn : 0 ≤ δ * inversionDen q := mul_nonneg (norm_nonneg _) hD.le
    rw [Prod.dist_eq, max_lt_iff]
    constructor
    · refine lt_of_le_of_lt ?_ hlt
      rw [Complex.dist_eq]
      refine le_of_sq_le_sq ?_ hnn
      rw [Complex.sq_norm]
      nlinarith [sq_nonneg (q.2 - v.2)]
    · refine lt_of_le_of_lt ?_ hlt
      rw [Real.dist_eq]
      refine le_of_sq_le_sq ?_ hnn
      rw [sq_abs]
      nlinarith [normSq_nonneg (q.1 - v.1)]
  · intro h
    have hc : ContinuousAt toBall q := by
      have hne : inversionDen q ≠ 0 := (inversionDen_pos hq).ne'
      unfold toBall inversionDen at *
      fun_prop (disch := assumption)
    exact mem_closure_image hc h

/-- The north pole is in the closure of the image exactly when the set is unbounded. -/
theorem north_mem_closure_iff {S : Set (ℂ × ℝ)} (hS : ∀ v ∈ S, 0 ≤ v.2) :
    north ∈ closure (toBall '' S) ↔ ¬ Bornology.IsBounded S := by
  rw [Metric.mem_closure_iff, Metric.isBounded_iff_subset_closedBall (0 : ℂ × ℝ)]
  constructor
  · rintro h ⟨R, hR⟩
    set C := R ^ 2 + (R + 1) ^ 2
    have hC : 0 < C := by nlinarith [sq_nonneg R, sq_nonneg (R + 1)]
    obtain ⟨_, ⟨v, hv, rfl⟩, hd⟩ := h (Real.sqrt (4 / C)) (by positivity)
    have hvR := hR hv
    simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, sup_le_iff,
      Real.norm_eq_abs, abs_of_nonneg (hS v hv)] at hvR
    have hvC : inversionDen v ≤ C := by
      unfold inversionDen
      rw [← Complex.sq_norm]
      nlinarith [norm_nonneg v.1, hS v hv, hvR.1, hvR.2]
    rw [dist_comm, dist_eq_norm, Real.lt_sqrt (norm_nonneg _),
      norm_sq_toBall_sub_north (hS v hv)] at hd
    exact absurd hd (not_lt.2 (div_le_div_of_nonneg_left four_pos.le
      (inversionDen_pos (hS v hv)) hvC))
  · intro h ε hε
    simp only [not_exists, not_subset] at h
    obtain ⟨v, hv, hvR⟩ := h (2 / ε)
    refine ⟨_, mem_image_of_mem _ hv, ?_⟩
    rw [dist_comm, dist_eq_norm]
    refine abs_lt_of_sq_lt_sq' ?_ hε.le |>.2
    rw [norm_sq_toBall_sub_north (hS v hv), div_lt_iff₀ (inversionDen_pos (hS v hv))]
    simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, sup_le_iff, not_and_or,
      not_le, Real.norm_eq_abs, abs_of_nonneg (hS v hv)] at hvR
    unfold inversionDen
    rw [← Complex.sq_norm]
    have h2 : (2 / ε) * ε = 2 := div_mul_cancel₀ 2 hε.ne'
    rcases hvR with hz | ht
    · have : 2 < ‖v.1‖ * ε := by nlinarith
      nlinarith [mul_self_lt_mul_self two_pos.le this, sq_nonneg (v.2 + 1)]
    · have : 2 < (v.2 + 1) * ε := by nlinarith
      nlinarith [mul_self_lt_mul_self two_pos.le this, sq_nonneg ‖v.1‖]

/-- In the ball model the limit set is that of `PoincareBall.limitSet`: stereographic projection
carries the one to the other. -/
theorem toSphere_image_limitSet :
    toSphere '' limitSet Γ = PoincareBall.limitSet (Γ.map ballAction) PoincareBall.centre := by
  have hS : ∀ v ∈ orbitCoords Γ base, 0 ≤ v.2 := fun _ => snd_nonneg_of_mem
  ext v
  rw [PoincareBall.mem_limitSet_iff, orbit_map_ballAction]
  constructor
  · rintro ⟨p, hp, rfl⟩
    induction p using OnePoint.rec with
    | infty =>
      refine ⟨?_, (north_mem_closure_iff hS).2 (infty_mem_limitSet_iff.1 hp)⟩
      simp [toSphere, north, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    | coe w =>
      refine ⟨?_, (toBall_mem_closure_iff hS w).2 ((coe_mem_limitSet_iff w).1 hp)⟩
      have := one_sub_norm_sq_toBall (v := ((w, 0) : ℂ × ℝ)) le_rfl
      simp at this
      change ‖toBall (w, 0)‖ = 1
      nlinarith [norm_nonneg (toBall (w, 0))]
  · rintro ⟨hv, hcl⟩
    by_cases h2 : v 2 = 1
    · have hvn : v = north := by
        have := EuclideanSpace.real_norm_sq_eq v
        rw [hv, Fin.sum_univ_three, h2] at this
        have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
        have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
        ext i
        fin_cases i <;> simp [north, h0, h1, h2]
      subst hvn
      exact ⟨∞, infty_mem_limitSet_iff.2 ((north_mem_closure_iff hS).1 hcl), rfl⟩
    · have hz : (fromBall v).2 = 0 := by simp [fromBall, hv]
      have hpair : ((fromBall v).1, (0 : ℝ)) = fromBall v := Prod.ext rfl hz.symm
      have hto : toBall ((fromBall v).1, 0) = v := by rw [hpair, toBall_fromBall h2]
      refine ⟨((fromBall v).1 : OnePoint ℂ), ?_, hto⟩
      rw [coe_mem_limitSet_iff]
      exact (toBall_mem_closure_iff hS _).1 (hto.symm ▸ hcl)

end Hyperbolic.LimitSetSanity

end
