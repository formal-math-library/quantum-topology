/-
Tests for Anosov representations over a flow space.
-/
import Canon.FockGoncharov.HigherTeichmuller.Anosov.Sanity
import Canon.GroupTheory.WordHyperbolic.Sanity
import Canon.Lemmas.FurtherTheory.HitchinProperties
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Fuchsian.Presentation
import Canon.Lemmas.FurtherNotions.FlowSpace.Equivalence
import Canon.Lemmas.FurtherNotions.FlowSpace.EquivariantMetric
import Canon.Lemmas.FurtherNotions.FlowSpace.IntegerFlags
import Canon.FurtherNotions.AnosovFlow.Representation

/-!
# Tests for Anosov representations over a flow space
-/

namespace FurtherNotions.RepresentationSanity

open FockGoncharov Matrix FurtherNotions.FlowSpace
open FockGoncharov.AnosovSanity (LabourieSplitting closure_gen)
open IntegerLines (gens wordLength_int diagGL coe_diagGL diagPowers diagPowers_apply)
open scoped MatrixGroups

universe u v w

variable {m : ℕ}

/-! ### The members of a flag and the lines of two flags -/

/-- The first vectors of any frame span the members. -/
theorem flagMember_coe (f : GL (Fin m) ℝ) (a : ℕ) :
    flagMember (f : RealFlag m) a = Submodule.span ℝ (f.val.col '' {j | j < a}) := by
  ext v
  refine (mem_flagMember_iff rfl).trans (((mem_span_columns_iff f _ v).trans ?_).symm)
  simp

/-- The member with the number `a` has the dimension `a`. -/
theorem finrank_flagMember (F : RealFlag m) {a : ℕ} (ha : a ≤ m) :
    Module.finrank ℝ (flagMember F a) = a := by
  induction F using QuotientGroup.induction_on with
  | H f =>
    have h := (linearIndependent_cols_of_isUnit f.isUnit).comp
      (Subtype.val : {j : Fin m // j < a} → Fin m) Subtype.val_injective
    rw [flagMember_coe, Set.image_eq_range]
    exact (finrank_span_eq_card h).trans (Fintype.card_fin_lt_of_le ha)

section Line

variable {G : Type u} [Group G] {S : Set G} {Φ : FlowSpace.{u, v} S}
  {ξ : GromovBoundary S → RealFlag m} {u : Φ.Point}

/-- The lines split the fibre: each vector is a sum of vectors of the lines in one way. -/
theorem existsUnique_sum_line
    (h : HasRelativePosition (ξ (Φ.ends u).1.1) (ξ (Φ.ends u).1.2) Fin.revPerm) (v : Fin m → ℝ) :
    ∃! w : Fin m → Fin m → ℝ, (∀ i : Fin m, w i ∈ Φ.line ξ u i) ∧ ∑ i, w i = v := by
  have h := hasRelativePosition_revPerm_iff.1 h
  have hP := isLineSplitting_pairLine h
  have hw {i : Fin m} {w : Fin m → ℝ} : w ∈ Φ.line ξ u i ↔ _ := (pairLine_mulVec_eq_self_iff h).symm
  set P := pairLine (ξ (Φ.ends u).1.1) (ξ (Φ.ends u).1.2)
  refine ⟨fun i => P i *ᵥ v, ⟨fun i => hw.2 ?_, ?_⟩, fun w hw' => funext fun i => ?_⟩
  · rw [mulVec_mulVec, hP.mul_eq, if_pos rfl]
  · rw [← Matrix.sum_mulVec, hP.sum_eq, one_mulVec]
  · rw [← hw'.2, mulVec_sum, Finset.sum_eq_single i, hw.1 (hw'.1 i)]
    · intro j _ hj
      rw [← hw.1 (hw'.1 j), mulVec_mulVec, hP.mul_eq, if_neg hj.symm, zero_mulVec]
    · simp

/-- Over a point whose orbit goes from the opposite to the standard flag, the lines are the axes of
the coordinates. -/
theorem mem_line_iff_of_standard (h : ξ (Φ.ends u).1.1 = plusFlag m)
    (h' : ξ (Φ.ends u).1.2 = minusFlag m) (i : Fin m) (v : Fin m → ℝ) :
    v ∈ Φ.line ξ u i ↔ ∀ j, j ≠ i → v j = 0 := by
  have h1 : GarsideBaxter.HigherTeichmuller.IsTransverse (plusFlag m) (minusFlag m) :=
    ⟨1, one_smul _ _, one_smul _ _⟩
  have h2 := isLineFrame_iff.1 (isLineFrame_pairLine (g := 1) (one_smul _ (plusFlag m))
    (one_smul _ (minusFlag m))) i
  rw [FlowSpace.line, h, h', ← pairLine_mulVec_eq_self_iff h1, h2]
  simp only [inv_one, Units.val_one, one_mul, mul_one, single_mulVec, funext_iff,
    Function.update_apply, Pi.zero_apply]
  refine forall_congr' fun j => ?_
  split_ifs with hj
  · simp [hj]
  · simp [hj, eq_comm]

end Line

/-! ### Properties -/

section Property

variable {G : Type u} [Group G] {S : Set G} (hG : Group.IsWordHyperbolic G) (hS : S.Finite)
  (hgen : Subgroup.closure S = ⊤) {Φ : FlowSpace.{u, v} S} {ρ : G →* RealPGL m}

include hG hS hgen

/-- The flow space does not matter. -/
theorem isBorelAnosov_iff_of_flowSpace (Φ : FlowSpace.{u, v} S) (Φ' : FlowSpace.{u, w} S) :
    Φ.IsBorelAnosov ρ ↔ Φ'.IsBorelAnosov ρ :=
  (isBorelAnosov_iff hG hS hgen).trans (isBorelAnosov_iff hG hS hgen).symm

/-- The order of the lines does not matter: it is enough that the flow contracts, for one of the two
orders, each line against the next. -/
theorem isBorelAnosov_iff_exists_order :
    Φ.IsBorelAnosov ρ ↔ ∃ ξ : GromovBoundary S → RealFlag m, Continuous ξ ∧
      (∀ (g : G) (A : GL (Fin m) ℝ), (A : RealPGL m) = ρ g → ∀ x, ξ (g • x) = A • ξ x) ∧
      (∀ x y, x ≠ y → HasRelativePosition (ξ x) (ξ y) Fin.revPerm) ∧
      ∃ N, Φ.IsEquivariantMetric ρ N ∧ ∃ c C : ℝ, 0 < c ∧
        ((∀ u t, 0 ≤ t → ∀ i, i + 1 < m → ∀ v ∈ Φ.line ξ u i, ∀ w ∈ Φ.line ξ u (i + 1),
          N (Φ.flow t u) v * N u w ≤ C * Real.exp (-c * t) * (N u v * N (Φ.flow t u) w)) ∨
        ∀ u t, 0 ≤ t → ∀ i, i + 1 < m → ∀ v ∈ Φ.line ξ u i, ∀ w ∈ Φ.line ξ u (i + 1),
          N (Φ.flow t u) w * N u v ≤ C * Real.exp (-c * t) * (N u w * N (Φ.flow t u) v)) :=
  ⟨fun ⟨ξ, h1, h2, h3, N, hN, c, C, hc, h⟩ => ⟨ξ, h1, h2, h3, N, hN, c, C, hc, Or.inl h⟩,
    fun ⟨_, h1, h2, h3, _, hN, _, _, hc, h⟩ => (isBorelAnosov_iff hG hS hgen).2
      (isBorelAnosov_of_contraction hG hS hgen h1 h2 h3 hN hc h)⟩

/-- An Anosov representation of a group without torsion is faithful with discrete image. -/
theorem isDiscreteFaithful_of_isBorelAnosov [IsMulTorsionFree G] (hm : 2 ≤ m)
    (h : Φ.IsBorelAnosov ρ) : IsDiscreteFaithful ρ :=
  FurtherTheory.isDiscreteFaithful_of_isBorelAnosov hm ((isBorelAnosov_iff hG hS hgen).1 h)

omit hG hS hgen in
/-- The flow contracts the lines for every equivariant metric. -/
theorem exists_contraction_of_isEquivariantMetric (h : Φ.IsBorelAnosov ρ)
    {N : Φ.Point → Seminorm ℝ (Fin m → ℝ)} (hN : Φ.IsEquivariantMetric ρ N) :
    ∃ ξ : GromovBoundary S → RealFlag m, Continuous ξ ∧
      (∀ x y, x ≠ y → HasRelativePosition (ξ x) (ξ y) Fin.revPerm) ∧ ∃ c C : ℝ, 0 < c ∧
        ∀ u t, 0 ≤ t → ∀ i, i + 1 < m → ∀ v ∈ Φ.line ξ u i, ∀ w ∈ Φ.line ξ u (i + 1),
          N (Φ.flow t u) v * N u w ≤ C * Real.exp (-c * t) * (N u v * N (Φ.flow t u) w) := by
  obtain ⟨ξ, h1, -, h3, N', hN', c, C, hc, h⟩ := h
  obtain ⟨C', hC'⟩ := hN'.exists_contraction hN
    (r := fun u v w => ∃ i, i + 1 < m ∧ v ∈ Φ.line ξ u i ∧ w ∈ Φ.line ξ u (i + 1))
    fun u t ht v w ⟨i, hi, hv, hw⟩ => h u t ht i hi v hv w hw
  exact ⟨ξ, h1, h3, c, C', hc, fun u t ht i hi v hv w hw => hC' u t ht v w ⟨i, hi, hv, hw⟩⟩

end Property

/-! ### Examples -/

section Example

/-- The logarithms of the ratios of the singular values for the powers of a diagonal matrix. -/
theorem log_gap_diagPowers {d : Fin m → ℝˣ} {n : Multiplicative ℤ} {A : GL (Fin m) ℝ}
    (hA : (A : RealPGL m) = diagPowers d n) {e : Equiv.Perm (Fin m)}
    (he : Antitone fun i => n.toAdd * Real.log (d (e i))) (i j : Fin m) :
    Real.log (singularValue A.val i / singularValue A.val j) =
      n.toAdd * Real.log (d (e i)) - n.toAdd * Real.log (d (e j)) := by
  have h' := QuotientGroup.eq.1 (hA.trans (diagPowers_apply d n)).symm
  rw [GeneralLinearGroup.center_eq_range_scalar] at h'
  obtain ⟨u, hu⟩ := h'
  have h1 : A.val = diagonal fun i => (u : ℝ) * d i ^ n.toAdd := by
    rw [← mul_inv_cancel_left (diagGL m (d ^ n.toAdd)) A, ← hu, Units.val_mul, coe_diagGL]
    ext i j
    by_cases hij : i = j <;> simp [hij, mul_comm]
  have h2 (i : Fin m) : |(u : ℝ) * d i ^ n.toAdd| =
      Real.exp (Real.log u + n.toAdd * Real.log (d i)) := by
    have := zpow_ne_zero n.toAdd (d i).ne_zero
    rw [← Real.log_zpow, ← Real.log_mul u.ne_zero this,
      Real.exp_log_eq_abs (mul_ne_zero u.ne_zero this)]
  have h3 := singularValues_toEuclideanLin_diagonal (fun i => (u : ℝ) * d i ^ n.toAdd) e (by
    simp only [h2]
    exact fun i j hij => Real.exp_le_exp.2 (add_le_add_right (he hij) _))
  rw [h1, singularValue, singularValue, h3, h3, h2, h2, ← Real.exp_sub, Real.log_exp]
  ring

variable (Φ : FlowSpace.{0, v} gens)

theorem isBorelAnosov_int_iff (ρ : Multiplicative ℤ →* RealPGL m) :
    Φ.IsBorelAnosov ρ ↔ FockGoncharov.IsBorelAnosov gens ρ :=
  isBorelAnosov_iff Group.WordHyperbolicSanity.int (Set.finite_singleton _) closure_gen

/-- The powers of a diagonal matrix are an Anosov representation of the integers exactly when the
absolute values of its entries are different. -/
theorem isBorelAnosov_diagPowers_iff (d : Fin m → ℝˣ) :
    Φ.IsBorelAnosov (diagPowers d) ↔ Function.Injective fun i => |(d i : ℝ)| := by
  rw [isBorelAnosov_int_iff]
  obtain rfl | ⟨k, rfl⟩ : m = 0 ∨ ∃ k, m = k + 1 := by cases m <;> simp
  · exact iff_of_true ⟨Set.finite_singleton _, closure_gen, 1, 0, one_pos, le_rfl,
      fun _ _ _ i hi => absurd hi (by omega)⟩ (Function.injective_of_subsingleton _)
  set e := Tuple.sort fun i => -Real.log (d i)
  have he : Antitone fun i => Real.log (d (e i)) := fun i j hij =>
    neg_le_neg_iff.1 (Tuple.monotone_sort (fun i => -Real.log (d i)) hij)
  have hL : (Function.Injective fun i => |(d i : ℝ)|) ↔ StrictAnti fun i => Real.log (d (e i)) := by
    refine Iff.trans ?_ ((e.injective_comp fun i => Real.log (d i)).symm.trans
      he.strictAnti_iff_injective.symm)
    refine forall₂_congr fun i j => imp_congr ?_ Iff.rfl
    beta_reduce
    rw [← Real.log_abs (d i), ← Real.log_abs (d j)]
    exact (Real.log_injOn_pos.eq_iff (by simp) (by simp)).symm
  rw [hL, Fin.strictAnti_iff_succ_lt]
  constructor
  · rintro ⟨-, -, c, C, hc, -, h⟩ i
    by_contra! hi
    obtain ⟨N, hN⟩ := exists_nat_gt (C / c)
    rw [div_lt_iff₀ hc] at hN
    have h1 := h (Multiplicative.ofAdd N) _ (diagPowers_apply d _).symm i (by omega)
    have h2 := log_gap_diagPowers (diagPowers_apply d (Multiplicative.ofAdd (N : ℤ))).symm (e := e)
      (he.const_mul (by simp)) i.castSucc i.succ
    rw [Fin.val_castSucc, Fin.val_succ] at h2
    rw [h2, wordLength_int] at h1
    simp only [toAdd_ofAdd, Int.natAbs_natCast, Int.cast_natCast] at h1
    nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  · intro hd
    obtain ⟨c, hc, h⟩ : ∃ c, 0 < c ∧ ∀ i : Fin k,
        c ≤ Real.log (d (e i.castSucc)) - Real.log (d (e i.succ)) := by
      cases isEmpty_or_nonempty (Fin k)
      · exact ⟨1, one_pos, isEmptyElim⟩
      · obtain ⟨i, hi⟩ := Finite.exists_min fun i : Fin k =>
          Real.log (d (e i.castSucc)) - Real.log (d (e i.succ))
        exact ⟨_, sub_pos.2 (hd i), hi⟩
    refine ⟨Set.finite_singleton _, closure_gen, c, 0, hc, le_rfl,
      fun n A hA i hi => ?_⟩
    rw [wordLength_int, sub_zero, mul_comm, Nat.cast_natAbs, Int.cast_abs]
    have hi : i < k := by omega
    rcases le_total 0 n.toAdd with hn | hn
    · have h1 := log_gap_diagPowers hA (e := e) (he.const_mul (by exact_mod_cast hn))
        (Fin.castSucc ⟨i, hi⟩) (Fin.succ ⟨i, hi⟩)
      rw [Fin.val_castSucc, Fin.val_succ] at h1
      rw [h1, ← mul_sub, abs_of_nonneg (by exact_mod_cast hn)]
      exact mul_le_mul_of_nonneg_left (h _) (by exact_mod_cast hn)
    · have h1 := log_gap_diagPowers hA (e := Fin.revPerm.trans e)
        ((he.comp Fin.rev_anti).const_mul_of_nonpos (by exact_mod_cast hn))
        (Fin.castSucc ⟨i, hi⟩) (Fin.succ ⟨i, hi⟩)
      rw [Fin.val_castSucc, Fin.val_succ] at h1
      rw [h1, ← mul_sub, abs_of_nonpos (by exact_mod_cast hn), neg_mul_comm]
      refine mul_le_mul_of_nonpos_left ?_ (by exact_mod_cast hn)
      have := h (Fin.rev ⟨i, hi⟩)
      rw [← Fin.rev_succ, ← Fin.rev_castSucc] at this
      simp only [Equiv.trans_apply, Fin.revPerm_apply]
      linarith

/-- The trivial homomorphism of the integers is not Anosov. -/
theorem not_isBorelAnosov_one : ¬ Φ.IsBorelAnosov (1 : Multiplicative ℤ →* RealPGL 2) :=
  fun h => AnosovSanity.not_isBorelAnosov_one ((isBorelAnosov_int_iff Φ _).1 h)

open scoped Matrix.Norms.L2Operator in
/-- Discrete and faithful homomorphisms need not be Anosov: the powers of a unipotent matrix grow
too slowly. -/
theorem not_isBorelAnosov_parabolic :
    ¬ Φ.IsBorelAnosov (HitchinSanity.parabolic.comp (Int.castAddHom ℝ).toMultiplicative) := by
  rw [isBorelAnosov_int_iff]
  rintro ⟨-, -, c, C, hc, -, h⟩
  set E : Matrix (Fin 2) (Fin 2) ℝ := single 0 1 1
  obtain ⟨K, hK, hE⟩ : ∃ K, 0 < K ∧ ∀ n : ℕ, ∀ t : ℝ, |t| = n →
      ‖(HitchinSanity.unipotent t).val‖ ≤ K * (n + 1) := by
    refine ⟨1 + ‖E‖, by positivity, fun n t ht => ?_⟩
    have h1 : (HitchinSanity.unipotent t).val = 1 + t • E := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [HitchinSanity.unipotent, E]
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, ht, norm_one]
    nlinarith [norm_nonneg E, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  set a := 4 * K / c
  have ha : 0 < a := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt ((c / 2 + C + 2 * Real.log a) / (c / 2))
  rw [div_lt_iff₀ (by positivity)] at hn
  set A := HitchinSanity.unipotent n
  have h1 : singularValue A.val 0 ≤ K * (n + 1) :=
    (Anosov.singularValue_le_norm _ _).trans (hE n _ (by simp))
  have h2 : (singularValue A.val 1)⁻¹ ≤ K * (n + 1) :=
    (Anosov.inv_singularValue_le A (k := 0) rfl).trans
      ((Anosov.singularValue_le_norm _ _).trans (hE n (-n) (by simp)))
  have h3 := Anosov.singularValue_pos A (k := 0) (by norm_num)
  have h4 := Anosov.singularValue_pos A (k := 1) (by norm_num)
  have h5 := h (Multiplicative.ofAdd n) A (by simp [HitchinSanity.parabolic, A]) 0 (by norm_num)
  have h6 := Real.log_le_log (mul_pos h3 (inv_pos.2 h4)) (mul_le_mul h1 h2 (inv_nonneg.2 h4.le)
    (by positivity))
  have h7 := Real.log_le_sub_one_of_pos (x := K * (n + 1) / a) (by positivity)
  rw [Real.log_div (by positivity) ha.ne'] at h7
  have h9 : 0 < K * ((n : ℝ) + 1) := by positivity
  rw [← div_eq_mul_inv, Real.log_mul h9.ne' h9.ne'] at h6
  rw [wordLength_int] at h5
  have h8 : K * (n + 1) / a = c * (n + 1) / 4 := by simp only [a]; field_simp
  simp only [toAdd_ofAdd, Int.natAbs_natCast] at h5
  linarith

end Example

section Surface

variable {X : Type u} [TopologicalSpace X] {g : ℕ} (hX : Surface.IsOfType X g 0 0) (hg : 2 ≤ g)
  (x₀ : X) {S : Set (FundamentalGroup X x₀)} (hS : S.Finite) (hgen : Subgroup.closure S = ⊤)
  (Φ : FlowSpace.{u, v} S)

include hX hg in
/-- The group of a closed surface of genus at least two is word-hyperbolic. -/
theorem isWordHyperbolic_surface : Group.IsWordHyperbolic (FundamentalGroup X x₀) := by
  obtain ⟨e⟩ :=
    GarsideBaxter.HigherTeichmuller.nonempty_fundamentalGroup_mulEquiv_surfaceGroup hX x₀
  exact (Group.isWordHyperbolic_surfaceGroup hg).of_mulEquiv e.symm

include hX hg hS hgen in
/-- **Labourie's definition.**  For a closed surface with a hyperbolic structure `ρ₀` the flow space
can be replaced by the unit tangent bundle with its geodesic flow. -/
theorem isBorelAnosov_iff_nonempty_labourieSplitting {ρ₀ : FundamentalGroup X x₀ →* PSL(2, ℝ)}
    (h₀ : IsDiscreteFaithful ρ₀) (ρ : FundamentalGroup X x₀ →* RealPGL m) :
    Φ.IsBorelAnosov ρ ↔ Nonempty (LabourieSplitting ρ₀ ρ) :=
  (isBorelAnosov_iff (isWordHyperbolic_surface hX hg x₀) hS hgen).trans
    (AnosovSanity.isBorelAnosov_iff_nonempty_labourieSplitting hX hg x₀ h₀ hS hgen ρ)

include hX hg hS hgen in
/-- The Hitchin representations of a closed surface are Anosov. -/
theorem isBorelAnosov_of_isHitchinRep (hm : 2 ≤ m) {ρ : FundamentalGroup X x₀ →* RealPGL m}
    (h : IsHitchinRep ρ) : Φ.IsBorelAnosov ρ := by
  obtain ⟨ρ₀, h₀⟩ := FurtherTheory.exists_isDiscreteFaithful_of_surface hX hg x₀
  exact (isBorelAnosov_iff (isWordHyperbolic_surface hX hg x₀) hS hgen).2
    ((AnosovSanity.isHitchinRep_iff_exists_hyperconvex hX hg x₀ h₀ hS hgen hm ρ).1 h).1

end Surface

end FurtherNotions.RepresentationSanity
