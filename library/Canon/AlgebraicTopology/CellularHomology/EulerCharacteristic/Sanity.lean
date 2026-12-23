import Canon.AlgebraicTopology.CellularHomology.EulerCharacteristic
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID

open Set CategoryTheory Limits Topology

namespace EulerCharacteristic.Sanity

/-- The one-point space. -/
abbrev pt : TopCat.{0} := TopCat.of PUnit.{1}

instance : Unique pt := inferInstanceAs (Unique PUnit.{1})

instance : TotallyDisconnectedSpace pt := ⟨fun _ _ _ ↦ Set.subsingleton_of_subsingleton⟩

/-- Singular homology of the point vanishes in positive degrees. -/
theorem isZero_homology_pt (R : Type) [CommRing R] {n : ℕ} (hn : n ≠ 0) :
    IsZero (((TopCat.singularChainComplex R).obj pt).homology n) :=
  AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
    (ModuleCat.{0} R) n (ModuleCat.of R R) pt hn

/-- `H₀(pt; R) ≅ R`. -/
noncomputable def homology₀IsoPt (R : Type) [CommRing R] :
    ((TopCat.singularChainComplex R).obj pt).homology 0 ≅ ModuleCat.of R R :=
  AlgebraicTopology.singularHomologyFunctorZeroOfTotallyDisconnectedSpace
    (ModuleCat.{0} R) (ModuleCat.of R R) pt ≪≫ coproductUniqueIso _

/-- `dim_ℚ H₀(pt; ℚ) = 1`. -/
theorem finrank_homology₀_rat_pt :
    Module.finrank ℚ (((TopCat.singularChainComplex ℚ).obj pt).homology 0) = 1 :=
  (homology₀IsoPt ℚ).toLinearEquiv.finrank_eq.trans (Module.finrank_self ℚ)

/-- `rank H₀(pt; ℤ) = 1`. -/
theorem finrank_homology₀_int_pt :
    Module.finrank ℤ ((TopCat.singularHomology (ULift.{0} ℤ) 0).obj pt) = 1 :=
  (((homology₀IsoPt (ULift.{0} ℤ)).toLinearEquiv.toAddEquiv.trans
    AddEquiv.ulift).toIntLinearEquiv.finrank_eq).trans (by convert Module.finrank_self ℤ)

instance finite_homology_pt (q : ℕ) :
    Module.Finite ℤ ((TopCat.singularHomology (ULift.{0} ℤ) q).obj pt) := by
  rcases eq_or_ne q 0 with rfl | hq
  · have : @Module.Finite ℤ ℤ _ _ (AddCommGroup.toIntModule ℤ) := by
      convert Module.Finite.self ℤ
    exact Module.Finite.equiv (((homology₀IsoPt (ULift.{0} ℤ)).toLinearEquiv.toAddEquiv.trans
      AddEquiv.ulift).toIntLinearEquiv.symm)
  · have h : IsZero ((TopCat.singularHomology (ULift.{0} ℤ) q).obj pt) :=
      isZero_homology_pt _ hq
    have := ModuleCat.isZero_iff_subsingleton.1 h
    infer_instance

instance (n : SimplexCategoryᵒᵖ) : Subsingleton ((TopCat.toSSet.obj pt).obj n) :=
  ⟨fun _ _ ↦ (TopCat.toSSetObjEquiv pt n).injective
    (ContinuousMap.ext fun _ ↦ Subsingleton.elim _ _)⟩

instance : (TopCat.toSSet.obj pt).HasDimensionLT 1 where
  degenerate_eq_top n hn := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine Set.eq_univ_of_forall fun x ↦ ?_
    rw [Subsingleton.elim x ((TopCat.toSSet.obj pt).σ 0
      ((TopCat.toSSetObjEquiv pt _).symm (ContinuousMap.const _ default)))]
    exact SSet.σ_mem_degenerate (X := TopCat.toSSet.obj pt) 0 _

noncomputable instance : Unique ((TopCat.toSSet.obj pt).nonDegenerate 0) where
  default := ⟨(TopCat.toSSetObjEquiv pt _).symm (ContinuousMap.const _ default), by simp⟩
  uniq _ := Subtype.ext (Subsingleton.elim _ _)

/-- The normalized singular chains of the point vanish outside degree `0`. -/
theorem isZero_normalizedChains_pt (k : Type) [Field k] {q : ℤ} (hq : q ≠ 0) :
    IsZero ((TopCat.normalizedSingularChains k pt).X q) := by
  rcases lt_or_gt_of_ne hq with h | h
  · exact HomologicalComplex.isZero_extend_X _ _ q fun i hi ↦ by
      change ((i : ℕ) : ℤ) = q at hi; omega
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, q = n := ⟨q.toNat, by omega⟩
    exact (SSet.isZero_normalizedChainComplex_X_of_hasDimensionLT (X := TopCat.toSSet.obj pt)
      (R := ModuleCat.of k k) n 1 (by omega)).of_iso
      (HomologicalComplex.extendXIso _ ComplexShape.embeddingDownNatToInt (i := n) rfl)

/-- `dim_k C₀(pt; k) = 1` for the normalized chains. -/
theorem finrank_normalizedChains_zero_pt (k : Type) [Field k] :
    Module.finrank k ((TopCat.normalizedSingularChains k pt).X 0) = 1 :=
  ((HomologicalComplex.extendXIso _ ComplexShape.embeddingDownNatToInt (i := 0) rfl ≪≫
    IsColimit.coconePointUniqueUpToIso
      ((TopCat.toSSet.obj pt).isColimitCofanNormalizedChainComplex (ModuleCat.of k k) 0)
      (coproductIsCoproduct _) ≪≫ coproductUniqueIso _).toLinearEquiv.finrank_eq).trans
    (Module.finrank_self k)

/-- The singular cochains of the point vanish outside degree `0`. -/
theorem isZero_cochains_pt (k : Type) [Field k] {q : ℤ} (hq : q ≠ 0) :
    IsZero ((TopCat.normalizedSingularCochainComplex k pt (ModuleCat.of k k)).X q) := by
  have := ModuleCat.isZero_iff_subsingleton.1 (isZero_normalizedChains_pt k hq)
  refine ModuleCat.isZero_iff_subsingleton.2 ⟨fun (f g : (TopCat.normalizedSingularChains
    k pt).X q →ₗ[k] ModuleCat.of k k) ↦ LinearMap.ext fun x ↦ ?_⟩
  rw [Subsingleton.elim x 0, map_zero, map_zero]

/-- `dim_k H⁰(pt; k) = 1`. -/
theorem finrank_cohomology₀_pt (k : Type) [Field k] :
    Module.finrank k ((TopCat.normalizedSingularCochainComplex k pt (ModuleCat.of k k)).homology
      0) = 1 := by
  have : Module.Finite k ((TopCat.normalizedSingularChains k pt).X 0) :=
    Module.finite_of_finrank_pos (by rw [finrank_normalizedChains_zero_pt]; norm_num)
  have h₁ := isZero_cochains_pt k (q := (ComplexShape.up ℤ).prev 0) (by simp)
  have h₃ := isZero_cochains_pt k (q := (ComplexShape.up ℤ).next 0) (by simp)
  let H := ShortComplex.LeftHomologyData.ofZeros
    ((TopCat.normalizedSingularCochainComplex k pt (ModuleCat.of k k)).sc 0)
    (h₁.eq_of_src _ _) (h₃.eq_of_tgt _ _)
  exact H.homologyIso.toLinearEquiv.finrank_eq.trans
    (Subspace.dual_finrank_eq.trans (finrank_normalizedChains_zero_pt k))

/-- `A / Torsion(A)` is a torsion-free `ℤ`-module. -/
instance isTorsionFree_quotient_torsion (A : Type*) [AddCommGroup A] :
    Module.IsTorsionFree ℤ (A ⧸ (AddCommGroup.torsion A).toIntSubmodule) := by
  rw [← Submodule.torsion_int, Submodule.toAddSubgroup_toIntSubmodule]
  infer_instance

/-- The rank of `ℤ`, for the `ℤ`-module structure of an abelian group. -/
theorem finrank_int_toIntModule :
    @Module.finrank ℤ ℤ _ _ (AddCommGroup.toIntModule ℤ) = 1 := by
  convert Module.finrank_self ℤ

/-- `rank (ℤ × ℤ/2) = 1`, for the `ℤ`-module structure of an abelian group. -/
theorem finrank_int_prod_zmod_two :
    @Module.finrank ℤ (ℤ × ZMod 2) _ _ (AddCommGroup.toIntModule _) = 1 := by
  have hker : LinearMap.ker (LinearMap.fst ℤ ℤ (ZMod 2)) ≤ Submodule.torsion ℤ (ℤ × ZMod 2) := by
    rintro ⟨a, b⟩ hx
    rw [LinearMap.mem_ker, LinearMap.fst_apply] at hx
    subst hx
    refine (Submodule.mem_torsion_iff _).2 ⟨⟨2, mem_nonZeroDivisors_of_ne_zero two_ne_zero⟩, ?_⟩
    rw [Submonoid.smul_def]
    ext
    · simp
    · show (2 : ℤ) • b = 0
      fin_cases b <;> decide
  have := (finrank_quotient_eq_of_le_torsion hker).symm.trans
    ((LinearMap.quotKerEquivOfSurjective _ Prod.fst_surjective).finrank_eq.trans
      (Module.finrank_self ℤ))
  convert this

/-- The discrete two-point space. -/
abbrev two : TopCat.{0} := TopCat.of Bool

instance : Fintype two := inferInstanceAs (Fintype Bool)

instance : DiscreteTopology two := inferInstanceAs (DiscreteTopology Bool)

instance : TotallyDisconnectedSpace two := inferInstanceAs (TotallyDisconnectedSpace Bool)

/-- Singular homology of the two-point space vanishes in positive degrees. -/
theorem isZero_homology_two (R : Type) [CommRing R] {n : ℕ} (hn : n ≠ 0) :
    IsZero (((TopCat.singularChainComplex R).obj two).homology n) :=
  AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
    (ModuleCat.{0} R) n (ModuleCat.of R R) two hn

/-- `dim_ℚ H₀(two; ℚ) = 2`. -/
theorem finrank_homology₀_rat_two :
    Module.finrank ℚ (((TopCat.singularChainComplex ℚ).obj two).homology 0) = 2 :=
  ((AlgebraicTopology.singularHomologyFunctorZeroOfTotallyDisconnectedSpace
    (ModuleCat.{0} ℚ) (ModuleCat.of ℚ ℚ) two ≪≫ (biproduct.isoCoproduct _).symm ≪≫
    ModuleCat.biproductIsoPi _).toLinearEquiv.finrank_eq).trans
    ((Module.finrank_fintype_fun_eq_card ℚ).trans Fintype.card_bool)

open Simplicial in
instance : (TopCat.toSSet.obj two).HasDimensionLT 1 where
  degenerate_eq_top n hn := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine Set.eq_univ_of_forall fun x ↦ ?_
    let e := TopCat.toSSetIsoConst two
    have hx : x = (TopCat.toSSet.obj two).σ 0
        (e.inv.app (Opposite.op ⦋m⦌) (e.hom.app (Opposite.op ⦋m + 1⦌) x)) := by
      rw [SimplicialObject.σ, ← NatTrans.naturality_apply]
      exact (Iso.hom_inv_id_app_apply e (Opposite.op ⦋m + 1⦌) x).symm
    rw [hx]
    exact SSet.σ_mem_degenerate (X := TopCat.toSSet.obj two) 0 _

/-- The two-point space has two nondegenerate singular `0`-simplices. -/
theorem card_nonDegenerate_zero_two :
    Nat.card ((TopCat.toSSet.obj two).nonDegenerate 0) = 2 := by
  rw [SSet.nondegenerate_zero, Nat.card_congr (Equiv.Set.univ _),
    Nat.card_congr TopCat.toSSetObj₀Equiv]
  exact (Nat.card_eq_fintype_card (α := Bool)).trans Fintype.card_bool

/-- The normalized chains of the two-point space vanish outside degree `0`. -/
theorem isZero_normalizedChains_two (k : Type) [Field k] {q : ℤ} (hq : q ≠ 0) :
    IsZero ((TopCat.normalizedSingularChains k two).X q) := by
  rcases lt_or_gt_of_ne hq with h | h
  · exact HomologicalComplex.isZero_extend_X _ _ q fun i hi ↦ by
      change ((i : ℕ) : ℤ) = q at hi; omega
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, q = n := ⟨q.toNat, by omega⟩
    exact (SSet.isZero_normalizedChainComplex_X_of_hasDimensionLT (X := TopCat.toSSet.obj two)
      (R := ModuleCat.of k k) n 1 (by omega)).of_iso
      (HomologicalComplex.extendXIso _ ComplexShape.embeddingDownNatToInt (i := n) rfl)

/-- `dim_k C₀(two; k) = 2` for the normalized chains. -/
theorem finrank_normalizedChains_zero_two (k : Type) [Field k] :
    Module.finrank k ((TopCat.normalizedSingularChains k two).X 0) = 2 := by
  have : Finite ((TopCat.toSSet.obj two).nonDegenerate 0) :=
    Nat.finite_of_card_ne_zero (by rw [card_nonDegenerate_zero_two]; norm_num)
  have := Fintype.ofFinite ((TopCat.toSSet.obj two).nonDegenerate 0)
  refine ((HomologicalComplex.extendXIso _ ComplexShape.embeddingDownNatToInt (i := 0) rfl ≪≫
    IsColimit.coconePointUniqueUpToIso
      ((TopCat.toSSet.obj two).isColimitCofanNormalizedChainComplex (ModuleCat.of k k) 0)
      (coproductIsCoproduct _) ≪≫ (biproduct.isoCoproduct _).symm ≪≫
      ModuleCat.biproductIsoPi _).toLinearEquiv.finrank_eq).trans ?_
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_eq_nat_card, card_nonDegenerate_zero_two]

/-- The singular cochains of the two-point space vanish outside degree `0`. -/
theorem isZero_cochains_two (k : Type) [Field k] {q : ℤ} (hq : q ≠ 0) :
    IsZero ((TopCat.normalizedSingularCochainComplex k two (ModuleCat.of k k)).X q) := by
  have := ModuleCat.isZero_iff_subsingleton.1 (isZero_normalizedChains_two k hq)
  refine ModuleCat.isZero_iff_subsingleton.2 ⟨fun (f g : (TopCat.normalizedSingularChains
    k two).X q →ₗ[k] ModuleCat.of k k) ↦ LinearMap.ext fun x ↦ ?_⟩
  rw [Subsingleton.elim x 0, map_zero, map_zero]

/-- `dim_k H⁰(two; k) = 2`. -/
theorem finrank_cohomology₀_two (k : Type) [Field k] :
    Module.finrank k ((TopCat.normalizedSingularCochainComplex k two (ModuleCat.of k k)).homology
      0) = 2 := by
  have : Module.Finite k ((TopCat.normalizedSingularChains k two).X 0) :=
    Module.finite_of_finrank_pos (by rw [finrank_normalizedChains_zero_two]; norm_num)
  have h₁ := isZero_cochains_two k (q := (ComplexShape.up ℤ).prev 0) (by simp)
  have h₃ := isZero_cochains_two k (q := (ComplexShape.up ℤ).next 0) (by simp)
  let H := ShortComplex.LeftHomologyData.ofZeros
    ((TopCat.normalizedSingularCochainComplex k two (ModuleCat.of k k)).sc 0)
    (h₁.eq_of_src _ _) (h₃.eq_of_tgt _ _)
  exact H.homologyIso.toLinearEquiv.finrank_eq.trans
    (Subspace.dual_finrank_eq.trans (finrank_normalizedChains_zero_two k))

/-- Singular homology of the discrete space `ℕ` vanishes in positive degrees. -/
theorem isZero_homology_natD (R : Type) [CommRing R] {n : ℕ} (hn : n ≠ 0) :
    IsZero (((TopCat.singularChainComplex R).obj (TopCat.of ℕ)).homology n) :=
  AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
    (ModuleCat.{0} R) n (ModuleCat.of R R) (TopCat.of ℕ) hn

/-- `H₀(ℕ; ℚ) ≅ ℕ →₀ ℚ` for the discrete space `ℕ`. -/
noncomputable def homology₀IsoFinsuppNatD :
    ((TopCat.singularChainComplex ℚ).obj (TopCat.of ℕ)).homology 0 ≅ ModuleCat.of ℚ (ℕ →₀ ℚ) :=
  AlgebraicTopology.singularHomologyFunctorZeroOfTotallyDisconnectedSpace
    (ModuleCat.{0} ℚ) (ModuleCat.of ℚ ℚ) (TopCat.of ℕ) ≪≫
    colimit.isoColimitCocone ⟨_, ModuleCat.finsuppCoconeIsColimit ℚ ℚ ℕ⟩

/-- `H₀(ℕ; ℚ)` is infinite-dimensional for the discrete space `ℕ`. -/
theorem not_finite_homology₀_rat_natD :
    ¬ Module.Finite ℚ (((TopCat.singularChainComplex ℚ).obj (TopCat.of ℕ)).homology 0) := by
  intro h
  have h' : Module.Finite ℚ (ℕ →₀ ℚ) := Module.Finite.equiv homology₀IsoFinsuppNatD.toLinearEquiv
  have := Module.rank_lt_aleph0 ℚ (ℕ →₀ ℚ)
  rw [rank_finsupp_self, Cardinal.mk_nat, Cardinal.lift_aleph0] at this
  exact lt_irrefl _ this

/-- `dim_ℚ H₀(ℕ; ℚ)` is Mathlib's junk value `0` for the discrete space `ℕ`. -/
theorem finrank_homology₀_rat_natD :
    Module.finrank ℚ (((TopCat.singularChainComplex ℚ).obj (TopCat.of ℕ)).homology 0) = 0 :=
  Module.finrank_of_not_finite not_finite_homology₀_rat_natD

namespace Models

open Metric Real

/-- `arg (exp (θ i)) = θ` for `θ ∈ (-π, π)`. -/
theorem arg_exp_mul_I_of_mem {θ : ℝ} (h₁ : -π < θ) (h₂ : θ < π) :
    Complex.arg (Complex.exp (θ * Complex.I)) = θ := by
  rw [Complex.arg_exp_mul_I, toIocMod_eq_self]
  exact ⟨h₁, by linarith⟩

/-- On the unit circle, `exp (arg y · i) = y`. -/
theorem exp_arg_mul_I_circle (y : Circle) :
    Complex.exp (Complex.arg (y : ℂ) * Complex.I) = y := by
  simpa [Circle.norm_coe] using Complex.norm_mul_exp_arg_mul_I (y : ℂ)

/-- A point `x` of `ℝ¹` lies in the open unit ball iff `|x 0| < 1`. -/
theorem mem_ball_fin_one {x : Fin 1 → ℝ} : x ∈ ball (0 : Fin 1 → ℝ) 1 ↔ |x 0| < 1 := by
  rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one, Fin.forall_fin_one, Real.norm_eq_abs]

/-- A point `x` of `ℝ¹` lies in the closed unit ball iff `|x 0| ≤ 1`. -/
theorem mem_closedBall_fin_one {x : Fin 1 → ℝ} :
    x ∈ closedBall (0 : Fin 1 → ℝ) 1 ↔ |x 0| ≤ 1 := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one, Fin.forall_fin_one,
    Real.norm_eq_abs]

/-- For `y ≠ 1` on the circle, `arg (-y) ≠ π`. -/
theorem arg_neg_ne_pi {y : Circle} (hy : y ≠ 1) : Complex.arg (-(y : ℂ)) ≠ π := fun h ↦ hy <| by
  have := exp_arg_mul_I_circle (-y)
  rw [Circle.coe_neg, h, Complex.exp_pi_mul_I] at this
  exact Circle.ext (by simpa using this.symm)

/-- The characteristic map of the 1-cell of `S¹ = e⁰ ∪ e¹`: `x ↦ -exp (π x₀ i)`. -/
noncomputable def circleCellMap : PartialEquiv (Fin 1 → ℝ) Circle where
  toFun x := -Circle.exp (π * x 0)
  invFun y := fun _ ↦ Complex.arg (-(y : ℂ)) / π
  source := ball 0 1
  target := {y | y ≠ 1}
  map_source' x hx := by
    rw [mem_ball_fin_one, abs_lt] at hx
    intro h
    have h' : ((-Circle.exp (π * x 0) : Circle) : ℂ) = 1 := by rw [h]; rfl
    rw [Circle.coe_neg, Circle.coe_exp, neg_eq_iff_eq_neg] at h'
    have := congrArg Complex.arg h'
    rw [arg_exp_mul_I_of_mem (by nlinarith [pi_pos]) (by nlinarith [pi_pos]),
      Complex.arg_neg_one] at this
    nlinarith [pi_pos]
  map_target' y hy := by
    rw [mem_ball_fin_one, abs_div, abs_of_pos pi_pos, div_lt_one pi_pos, abs_lt]
    exact ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _) (arg_neg_ne_pi hy)⟩
  left_inv' x hx := by
    rw [mem_ball_fin_one, abs_lt] at hx
    funext i
    rw [Fin.fin_one_eq_zero i, Circle.coe_neg, neg_neg, Circle.coe_exp,
      arg_exp_mul_I_of_mem (by nlinarith [pi_pos]) (by nlinarith [pi_pos])]
    field_simp [pi_ne_zero]
  right_inv' y hy := by
    apply Circle.ext
    rw [Circle.coe_neg, Circle.coe_exp, mul_div_cancel₀ _ pi_ne_zero, neg_eq_iff_eq_neg]
    simpa using exp_arg_mul_I_circle (-y)

/-- The endpoints `±1` of `D¹` go to the 0-cell `1`. -/
theorem circleCellMap_of_abs_eq_one {x : Fin 1 → ℝ} (hx : |x 0| = 1) : circleCellMap x = 1 := by
  apply Circle.ext
  show -Complex.exp (↑(π * x 0) * Complex.I) = 1
  rcases abs_eq (zero_le_one' ℝ) |>.1 hx with h | h <;> rw [h]
  · push_cast
    rw [mul_one, Complex.exp_pi_mul_I, neg_neg]
  · rw [show (↑(π * -1) : ℂ) * Complex.I = -(π * Complex.I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num

/-- The unique point of `ℝ⁰` lies in the open unit ball. -/
theorem mem_zero_ball : ![] ∈ ball (0 : Fin 0 → ℝ) 1 := by
  rw [Subsingleton.elim ![] 0]
  exact mem_ball_self zero_lt_one

/-- The unique point of `ℝ⁰` lies in the closed unit ball. -/
theorem mem_zero_closedBall : ![] ∈ closedBall (0 : Fin 0 → ℝ) 1 :=
  ball_subset_closedBall mem_zero_ball

/-- The cells of `S¹ = e⁰ ∪ e¹`. -/
def circleCell : ℕ → Type
  | 0 => Unit
  | 1 => Unit
  | _ + 2 => PEmpty

/-- The characteristic maps of `S¹ = e⁰ ∪ e¹`: the point `1`, and `circleCellMap`. -/
noncomputable def circleMap : (n : ℕ) → circleCell n → PartialEquiv (Fin n → ℝ) Circle
  | 0, _ => PartialEquiv.single ![] 1
  | 1, _ => circleCellMap
  | _ + 2, i => PEmpty.elim i

/-- The CW structure `S¹ = e⁰ ∪ e¹` on the unit circle (one vertex `1`, one edge). -/
@[instance_reducible]
noncomputable def circleCWComplex : _root_.Topology.CWComplex (univ : Set Circle) :=
  _root_.Topology.CWComplex.mkFinite univ circleCell circleMap
    (eventually_isEmpty_cell := Filter.eventually_atTop.2 ⟨2, fun n hn ↦ by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      exact (inferInstance : IsEmpty PEmpty.{1})⟩)
    (finite_cell := fun n ↦ match n with
      | 0 => (inferInstance : _root_.Finite Unit)
      | 1 => (inferInstance : _root_.Finite Unit)
      | _ + 2 => (inferInstance : _root_.Finite PEmpty.{1}))
    (source_eq := fun n i ↦ match n, i with
      | 0, _ => by simp [circleMap, ball, Matrix.empty_eq, eq_univ_iff_forall]
      | 1, _ => rfl
      | _ + 2, i => PEmpty.elim i)
    (continuousOn := fun n i ↦ match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => by
        refine Continuous.continuousOn (continuous_induced_rng.2 ?_)
        show Continuous fun x : Fin 1 → ℝ ↦ -Complex.exp (↑(π * x 0) * Complex.I)
        fun_prop
      | _ + 2, i => PEmpty.elim i)
    (continuousOn_symm := fun n i ↦ match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => by
        intro y hy
        have hy : y ≠ 1 := hy
        refine ContinuousAt.continuousWithinAt (continuousAt_pi.2 fun _ ↦ ?_)
        show ContinuousAt (fun y : Circle ↦ Complex.arg (-(y : ℂ)) / π) y
        refine ContinuousAt.div_const ?_ _
        refine (Complex.continuousAt_arg ?_).comp continuous_subtype_val.neg.continuousAt
        rw [Complex.mem_slitPlane_iff_arg]
        exact ⟨arg_neg_ne_pi hy, neg_ne_zero.2 (Circle.coe_ne_zero y)⟩
      | _ + 2, i => PEmpty.elim i)
    (pairwiseDisjoint' := by
      rintro ⟨n, i⟩ - ⟨m, j⟩ - hne
      rcases n with _ | _ | n <;> rcases m with _ | _ | m
      · obtain ⟨⟩ := i; obtain ⟨⟩ := j; exact (hne rfl).elim
      · rw [Function.onFun, Set.disjoint_left]
        rintro _ ⟨a, -, rfl⟩ ⟨b, hb, hba⟩
        have h : circleCellMap b ≠ 1 := circleCellMap.map_source hb
        exact h hba
      · exact PEmpty.elim j
      · rw [Function.onFun, Set.disjoint_left]
        rintro _ ⟨b, hb, rfl⟩ ⟨a, -, hab⟩
        have h : circleCellMap b ≠ 1 := circleCellMap.map_source hb
        exact h hab.symm
      · obtain ⟨⟩ := i; obtain ⟨⟩ := j; exact (hne rfl).elim
      · exact PEmpty.elim j
      all_goals exact PEmpty.elim i)
    (mapsTo_iff_image_subset := fun n i ↦ match n, i with
      | 0, _ => by simp [sphere_eq_empty_of_subsingleton one_ne_zero]
      | 1, _ => by
        intro x hx
        have hx' : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
        have h1 : |x 0| = 1 := le_antisymm
          (mem_closedBall_fin_one.1 (mem_closedBall_zero_iff.2 hx'.le))
          (not_lt.1 fun h ↦ (mem_ball_zero_iff.1 (mem_ball_fin_one.2 h)).ne hx')
        simp only [mem_iUnion, mem_image]
        refine ⟨0, zero_lt_one, (show circleCell 0 from ()), ![], mem_zero_closedBall, ?_⟩
        exact (circleCellMap_of_abs_eq_one h1).symm
      | _ + 2, i => PEmpty.elim i)
    (union' := by
      refine eq_univ_of_forall fun y ↦ ?_
      simp only [mem_iUnion, mem_image]
      by_cases hy : y = 1
      · exact ⟨0, (show circleCell 0 from ()), ![], mem_zero_closedBall, hy.symm⟩
      · exact ⟨1, (show circleCell 1 from ()), circleCellMap.symm y,
          ball_subset_closedBall (circleCellMap.map_target hy), circleCellMap.right_inv hy⟩)

/-- The characteristic map of the edge of the interval: `x ↦ x₀` on `D¹ = [-1, 1]`. -/
def intervalCellMap : PartialEquiv (Fin 1 → ℝ) ℝ where
  toFun x := x 0
  invFun y := fun _ ↦ y
  source := ball 0 1
  target := Ioo (-1) 1
  map_source' x hx := abs_lt.1 (mem_ball_fin_one.1 hx)
  map_target' y hy := mem_ball_fin_one.2 (abs_lt.2 hy)
  left_inv' x _ := by funext i; rw [Fin.fin_one_eq_zero i]
  right_inv' _ _ := rfl

/-- The cells of the interval: two vertices (`true ↦ 1`, `false ↦ -1`), one edge. -/
def intervalCell : ℕ → Type
  | 0 => Bool
  | 1 => Unit
  | _ + 2 => PEmpty

/-- The vertex `±1` of the interval indexed by `b`. -/
def intervalVertex (b : Bool) : ℝ := if b then 1 else -1

/-- The characteristic maps of the interval: the points `±1`, and `intervalCellMap`. -/
noncomputable def intervalMap : (n : ℕ) → intervalCell n → PartialEquiv (Fin n → ℝ) ℝ
  | 0, b => PartialEquiv.single ![] (intervalVertex b)
  | 1, _ => intervalCellMap
  | _ + 2, i => PEmpty.elim i

/-- The image of the open ball under the characteristic map of a vertex is that vertex. -/
theorem intervalMap_zero_image (b : intervalCell 0) :
    intervalMap 0 b '' ball 0 1 = {intervalVertex b} :=
  Set.Nonempty.image_const ⟨_, mem_zero_ball⟩ _

/-- The image of the open ball under the characteristic map of the edge is `(-1, 1)`. -/
theorem intervalMap_one_image (i : intervalCell 1) :
    intervalMap 1 i '' ball 0 1 = Ioo (-1) 1 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact intervalCellMap.map_source hx
  · intro hy
    exact ⟨fun _ ↦ y, intervalCellMap.map_target hy, rfl⟩

/-- The CW structure on the interval `[-1, 1] ⊆ ℝ`: vertices `±1`, one edge. -/
@[instance_reducible]
noncomputable def intervalCWComplex : _root_.Topology.CWComplex (Icc (-1 : ℝ) 1) :=
  _root_.Topology.CWComplex.mkFinite (Icc (-1 : ℝ) 1) intervalCell intervalMap
    (eventually_isEmpty_cell := Filter.eventually_atTop.2 ⟨2, fun n hn ↦ by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      exact (inferInstance : IsEmpty PEmpty.{1})⟩)
    (finite_cell := fun n ↦ match n with
      | 0 => (inferInstance : _root_.Finite Bool)
      | 1 => (inferInstance : _root_.Finite Unit)
      | _ + 2 => (inferInstance : _root_.Finite PEmpty.{1}))
    (source_eq := fun n i ↦ match n, i with
      | 0, _ => by simp [intervalMap, ball, Matrix.empty_eq, eq_univ_iff_forall]
      | 1, _ => rfl
      | _ + 2, i => PEmpty.elim i)
    (continuousOn := fun n i ↦ match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => (continuous_apply 0).continuousOn
      | _ + 2, i => PEmpty.elim i)
    (continuousOn_symm := fun n i ↦ match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => (continuous_pi fun _ ↦ continuous_id).continuousOn
      | _ + 2, i => PEmpty.elim i)
    (pairwiseDisjoint' := by
      rintro ⟨n, i⟩ - ⟨m, j⟩ - hne
      rw [Function.onFun]
      rcases n with _ | _ | n <;> rcases m with _ | _ | m
      · rw [intervalMap_zero_image, intervalMap_zero_image, disjoint_singleton]
        intro h
        refine hne ?_
        cases i <;> cases j
        · rfl
        · norm_num [intervalVertex] at h
        · norm_num [intervalVertex] at h
        · rfl
      · rw [intervalMap_zero_image, intervalMap_one_image, disjoint_singleton_left]
        cases i <;> norm_num [intervalVertex]
      · exact PEmpty.elim j
      · rw [intervalMap_zero_image, intervalMap_one_image, disjoint_singleton_right]
        cases j <;> norm_num [intervalVertex]
      · obtain ⟨⟩ := i; obtain ⟨⟩ := j; exact (hne rfl).elim
      · exact PEmpty.elim j
      all_goals exact PEmpty.elim i)
    (mapsTo_iff_image_subset := fun n i ↦ match n, i with
      | 0, _ => by simp [sphere_eq_empty_of_subsingleton one_ne_zero]
      | 1, _ => by
        intro x hx
        have hx' : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
        have h1 : |x 0| = 1 := le_antisymm
          (mem_closedBall_fin_one.1 (mem_closedBall_zero_iff.2 hx'.le))
          (not_lt.1 fun h ↦ (mem_ball_zero_iff.1 (mem_ball_fin_one.2 h)).ne hx')
        simp only [mem_iUnion, mem_image]
        rcases abs_eq (zero_le_one' ℝ) |>.1 h1 with h | h
        · refine ⟨0, zero_lt_one, (show intervalCell 0 from true), ![], mem_zero_closedBall, ?_⟩
          change intervalVertex true = x 0
          rw [h]
          norm_num [intervalVertex]
        · refine ⟨0, zero_lt_one, (show intervalCell 0 from false), ![], mem_zero_closedBall, ?_⟩
          change intervalVertex false = x 0
          rw [h]
          norm_num [intervalVertex]
      | _ + 2, i => PEmpty.elim i)
    (union' := by
      ext y
      simp only [mem_iUnion, mem_image]
      constructor
      · rintro ⟨n, i, x, hx, rfl⟩
        match n, i with
        | 0, b =>
          change intervalVertex b ∈ Icc (-1 : ℝ) 1
          cases b <;> norm_num [intervalVertex]
        | 1, _ => exact abs_le.1 (mem_closedBall_fin_one.1 hx)
        | _ + 2, i => exact PEmpty.elim i
      · intro hy
        exact ⟨1, (show intervalCell 1 from ()), fun _ ↦ y,
          mem_closedBall_fin_one.2 (abs_le.2 hy), rfl⟩)

attribute [local instance] circleCWComplex intervalCWComplex

instance finite_unit : RelCWComplex.Finite (univ : Set Unit) where
  eventually_isEmpty_cell := Filter.eventually_atTop.2 ⟨1, fun n hn ↦ by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact (inferInstance : IsEmpty PEmpty.{1})⟩
  finite_cell n := match n with
    | 0 => (inferInstance : _root_.Finite (univ : Set Unit))
    | _ + 1 => (inferInstance : _root_.Finite PEmpty.{1})

instance finite_circle : RelCWComplex.Finite (univ : Set Circle) where
  eventually_isEmpty_cell := Filter.eventually_atTop.2 ⟨2, fun n hn ↦ by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    exact (inferInstance : IsEmpty PEmpty.{1})⟩
  finite_cell n := match n with
    | 0 => (inferInstance : _root_.Finite Unit)
    | 1 => (inferInstance : _root_.Finite Unit)
    | _ + 2 => (inferInstance : _root_.Finite PEmpty.{1})

instance finite_interval : RelCWComplex.Finite (Icc (-1 : ℝ) 1) where
  eventually_isEmpty_cell := Filter.eventually_atTop.2 ⟨2, fun n hn ↦ by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    exact (inferInstance : IsEmpty PEmpty.{1})⟩
  finite_cell n := match n with
    | 0 => (inferInstance : _root_.Finite Bool)
    | 1 => (inferInstance : _root_.Finite Unit)
    | _ + 2 => (inferInstance : _root_.Finite PEmpty.{1})

instance isGraph_circle : CWComplex.IsGraph (univ : Set Circle) :=
  ⟨fun n hn ↦ by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    exact (inferInstance : IsEmpty PEmpty.{1})⟩

instance isGraph_interval : CWComplex.IsGraph (Icc (-1 : ℝ) 1) :=
  ⟨fun n hn ↦ by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    exact (inferInstance : IsEmpty PEmpty.{1})⟩

/-- The discrete point is a graph: one vertex, no edges. -/
instance isGraph_unit : CWComplex.IsGraph (univ : Set Unit) :=
  ⟨fun n hn ↦ by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact (inferInstance : IsEmpty PEmpty.{1})⟩

theorem card_circle_zero : Nat.card (RelCWComplex.cell (univ : Set Circle) 0) = 1 :=
  Nat.card_unique (α := Unit)

theorem card_circle_one : Nat.card (RelCWComplex.cell (univ : Set Circle) 1) = 1 :=
  Nat.card_unique (α := Unit)

theorem card_interval_zero : Nat.card (RelCWComplex.cell (Icc (-1 : ℝ) 1) 0) = 2 :=
  (Nat.card_eq_fintype_card (α := Bool)).trans Fintype.card_bool

theorem card_interval_one : Nat.card (RelCWComplex.cell (Icc (-1 : ℝ) 1) 1) = 1 :=
  Nat.card_unique (α := Unit)

/-- A point (one 0-cell) has Euler characteristic `1`. Catches a sign flip
`(-1)ⁿ⁺¹`. Catalogue: ht-def-euler-characteristic-of-a-finite-cw-complex. -/
theorem eulerChar_unit : CWComplex.eulerChar (univ : Set Unit) = 1 := by
  have h : ∀ n ≠ 0, (-1 : ℤ) ^ n * (Nat.card (RelCWComplex.cell (univ : Set Unit) n) : ℤ) = 0 :=
    fun n hn ↦ by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have : Nat.card (RelCWComplex.cell (univ : Set Unit) (m + 1)) = 0 :=
        Nat.card_of_isEmpty (α := PEmpty.{1})
      rw [this]; simp
  have h0 : Nat.card (RelCWComplex.cell (univ : Set Unit) 0) = 1 :=
    (Nat.card_univ (α := Unit)).trans Nat.card_unique
  rw [CWComplex.eulerChar, finsum_eq_single _ 0 h, h0]
  norm_num

/-- The circle `S¹ = e⁰ ∪ e¹` has `χ = 1 - 1 = 0`. Catches a count of all cells without signs
(which gives `2`). Catalogue: ht-def-euler-characteristic-of-a-finite-cw-complex. -/
theorem eulerChar_circle : CWComplex.eulerChar (univ : Set Circle) = 0 := by
  have h : ∀ n ∉ Finset.range 2,
      (-1 : ℤ) ^ n * (Nat.card (RelCWComplex.cell (univ : Set Circle) n) : ℤ) = 0 := fun n hn ↦ by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by simp at hn; omega⟩
    have : Nat.card (RelCWComplex.cell (univ : Set Circle) (m + 2)) = 0 :=
      Nat.card_of_isEmpty (α := PEmpty.{1})
    rw [this]; simp
  rw [CWComplex.eulerChar,
    finsum_eq_sum_of_support_subset _ (s := Finset.range 2) (Function.support_subset_iff'.2 h)]
  simp [Finset.sum_range_succ, card_circle_zero, card_circle_one]

/-- The interval `[-1, 1] = e⁰ ∪ e⁰ ∪ e¹` (a tree) has `χ = 2 - 1 = 1` (a tree
has Euler characteristic `1`). Catches a sign flip. Catalogue:
ht-def-euler-characteristic-of-a-finite-cw-complex. -/
theorem eulerChar_interval : CWComplex.eulerChar (Icc (-1 : ℝ) 1) = 1 := by
  have h : ∀ n ∉ Finset.range 2,
      (-1 : ℤ) ^ n * (Nat.card (RelCWComplex.cell (Icc (-1 : ℝ) 1) n) : ℤ) = 0 := fun n hn ↦ by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by simp at hn; omega⟩
    have : Nat.card (RelCWComplex.cell (Icc (-1 : ℝ) 1) (m + 2)) = 0 :=
      Nat.card_of_isEmpty (α := PEmpty.{1})
    rw [this]; simp
  rw [CWComplex.eulerChar,
    finsum_eq_sum_of_support_subset _ (s := Finset.range 2) (Function.support_subset_iff'.2 h)]
  simp [Finset.sum_range_succ, card_interval_zero, card_interval_one]

/-- The circle, one vertex and one edge, has `V − E = 0`. Catches `V + E`.
Catalogue: ht-def-euler-characteristic-5. -/
theorem graphEulerChar_circle : CWComplex.graphEulerChar (univ : Set Circle) = 0 := by
  simp [CWComplex.graphEulerChar, card_circle_zero, card_circle_one]

/-- The interval, two vertices and one edge, has `V − E = 1`. Catches `E − V` (which is `-1`).
Catalogue: ht-def-euler-characteristic-5. -/
theorem graphEulerChar_interval : CWComplex.graphEulerChar (Icc (-1 : ℝ) 1) = 1 := by
  simp [CWComplex.graphEulerChar, card_interval_zero, card_interval_one]

/-- A single vertex with no edges has `V − E = 1` (the degenerate,
dimension-zero case). Catches `E − V` (`-1`) and the junk value `0`. Catalogue:
ht-def-euler-characteristic-5. -/
theorem graphEulerChar_unit : CWComplex.graphEulerChar (univ : Set Unit) = 1 := by
  have h0 : Nat.card (RelCWComplex.cell (univ : Set Unit) 0) = 1 :=
    (Nat.card_univ (α := Unit)).trans Nat.card_unique
  have h1 : Nat.card (RelCWComplex.cell (univ : Set Unit) 1) = 0 :=
    Nat.card_of_isEmpty (α := PEmpty.{1})
  simp [CWComplex.graphEulerChar, h0, h1]

end Models

/-- The point has integral Euler characteristic `1`: `H₀ = ℤ`, `Hᵢ = 0` for `i > 0`. Catches a
sign flip and reduced homology. Catalogue: ht-def-euler-characteristic-4. -/
theorem integralHomologyEulerChar_pt : pt.integralHomologyEulerChar = 1 := by
  have h : ∀ q ≠ 0, (-1 : ℤ) ^ q *
      (Module.finrank ℤ ((TopCat.singularHomology (ULift.{0} ℤ) q).obj pt) : ℤ) = 0 := fun q hq ↦ by
    have hz : IsZero ((TopCat.singularHomology (ULift.{0} ℤ) q).obj pt) := isZero_homology_pt _ hq
    have := ModuleCat.isZero_iff_subsingleton.1 hz
    rw [Module.finrank_zero_of_subsingleton]; simp
  rw [TopCat.integralHomologyEulerChar, finsum_eq_single _ 0 h, finrank_homology₀_int_pt]
  norm_num

/-- The point has `χ(pt; ℚ) = 1`. Catches the chain-level Euler characteristic
`Σ (-1)ⁿ dim Sₙ(pt; ℚ)` (infinitely many `Sₙ(pt) = ℚ`, so `0`) and a sign flip. Catalogue:
ht-def-euler-characteristic. -/
theorem fieldEulerChar_rat_pt : TopCat.fieldEulerChar ℚ pt = 1 := by
  rw [TopCat.fieldEulerChar,
    HomologicalComplex.homologyEulerChar_eq_sum_finSet_of_finrankSupport_subset _ {0}]
  · rw [Finset.sum_singleton, finrank_homology₀_rat_pt]; simp [ComplexShape.χ]
  · rw [GradedObject.finrankSupport_subset_iff]
    intro i hi
    have hi : i ≠ 0 := by simpa using hi
    have : Subsingleton (((TopCat.singularChainComplex ℚ).obj pt).homology i) :=
      ModuleCat.isZero_iff_subsingleton.1 (isZero_homology_pt ℚ hi)
    exact Module.finrank_zero_of_subsingleton

/-- Agreement with Mathlib: on the point, `TopCat.fieldEulerChar ℚ` is Mathlib's
`HomologicalComplex.homologyEulerChar` of `S_*(pt; ℚ)`, with value `1`. Catalogue:
ht-def-euler-characteristic. -/
theorem fieldEulerChar_rat_pt_eq_homologyEulerChar :
    TopCat.fieldEulerChar ℚ pt =
      HomologicalComplex.homologyEulerChar ((TopCat.singularChainComplex ℚ).obj pt) ∧
    TopCat.fieldEulerChar ℚ pt = 1 :=
  ⟨rfl, fieldEulerChar_rat_pt⟩

/-- The discrete two-point space has `χ(−; ℚ) = dim_ℚ H₀ = 2`. Catches reduced homology (`1`), a
value independent of the space (the point's `1`), a sign flip (`-2`) and the junk value `0`.
Catalogue: ht-def-euler-characteristic. -/
theorem fieldEulerChar_rat_two : TopCat.fieldEulerChar ℚ two = 2 := by
  rw [TopCat.fieldEulerChar,
    HomologicalComplex.homologyEulerChar_eq_sum_finSet_of_finrankSupport_subset _ {0}]
  · rw [Finset.sum_singleton, finrank_homology₀_rat_two]; simp [ComplexShape.χ]
  · rw [GradedObject.finrankSupport_subset_iff]
    intro i hi
    have hi : i ≠ 0 := by simpa using hi
    have : Subsingleton (((TopCat.singularChainComplex ℚ).obj two).homology i) :=
      ModuleCat.isZero_iff_subsingleton.1 (isZero_homology_two ℚ hi)
    exact Module.finrank_zero_of_subsingleton

/-- `χ(pt; ℚ)` is defined: `H₀(pt; ℚ) = ℚ`, `Hₙ(pt; ℚ) = 0` for `n > 0`. Catalogue:
ht-def-euler-characteristic. -/
theorem hasFieldEulerChar_rat_pt : TopCat.HasFieldEulerChar ℚ pt := by
  refine ⟨fun n ↦ ?_, (Set.finite_singleton 0).subset fun n hn ↦ ?_⟩
  · rcases eq_or_ne n 0 with rfl | hn
    · exact Module.finite_of_finrank_pos (by rw [finrank_homology₀_rat_pt]; norm_num)
    · have := ModuleCat.isZero_iff_subsingleton.1 (isZero_homology_pt ℚ hn)
      infer_instance
  · by_contra h
    have := ModuleCat.isZero_iff_subsingleton.1 (isZero_homology_pt ℚ h)
    exact not_nontrivial_iff_subsingleton.2 this hn

/-- `χ(−; ℚ)` of the discrete two-point space is defined: `H₀ = ℚ²`, `Hₙ = 0` for `n > 0`.
Catalogue: ht-def-euler-characteristic. -/
theorem hasFieldEulerChar_rat_two : TopCat.HasFieldEulerChar ℚ two := by
  refine ⟨fun n ↦ ?_, (Set.finite_singleton 0).subset fun n hn ↦ ?_⟩
  · rcases eq_or_ne n 0 with rfl | hn
    · exact Module.finite_of_finrank_pos (by rw [finrank_homology₀_rat_two]; norm_num)
    · have := ModuleCat.isZero_iff_subsingleton.1 (isZero_homology_two ℚ hn)
      infer_instance
  · by_contra h
    have := ModuleCat.isZero_iff_subsingleton.1 (isZero_homology_two ℚ h)
    exact not_nontrivial_iff_subsingleton.2 this hn

/-- `χ(ℕ; ℚ)` of the discrete space `ℕ` is not defined: `H₀(ℕ; ℚ) ≅ ℕ →₀ ℚ` is
infinite-dimensional. Catches a predicate that holds of every space, and one that only asks
finitely many nonzero `Hₙ`. Catalogue: ht-def-euler-characteristic. -/
theorem not_hasFieldEulerChar_rat_natD : ¬ TopCat.HasFieldEulerChar ℚ (TopCat.of ℕ) :=
  fun h ↦ not_finite_homology₀_rat_natD (h.1 0)

/-- The junk value: `fieldEulerChar ℚ ℕ = 0` for the discrete space `ℕ`, where `χ` is not
defined (`H₀` is infinite-dimensional, so `finrank` gives `0`). The same integer as `χ(S¹)`.
Catalogue: ht-def-euler-characteristic. -/
theorem fieldEulerChar_rat_natD : TopCat.fieldEulerChar ℚ (TopCat.of ℕ) = 0 := by
  rw [TopCat.fieldEulerChar,
    HomologicalComplex.homologyEulerChar_eq_sum_finSet_of_finrankSupport_subset _ ∅]
  · simp
  · rw [GradedObject.finrankSupport_subset_iff]
    intro i _
    rcases eq_or_ne i 0 with rfl | hi
    · exact finrank_homology₀_rat_natD
    · have : Subsingleton (((TopCat.singularChainComplex ℚ).obj (TopCat.of ℕ)).homology i) :=
        ModuleCat.isZero_iff_subsingleton.1 (isZero_homology_natD ℚ hi)
      exact Module.finrank_zero_of_subsingleton

/-- The point has `χ = Σ (-1)ᵏ dim_ℚ Hᵏ(pt; ℚ) = 1`. Catches a sign flip.
Catalogue: ht-def-euler-characteristic-6. -/
theorem cohomologyEulerChar_rat_pt : TopCat.cohomologyEulerChar ℚ pt = 1 := by
  rw [TopCat.cohomologyEulerChar,
    HomologicalComplex.homologyEulerChar_eq_sum_finSet_of_finrankSupport_subset _ {0}]
  · rw [Finset.sum_singleton, finrank_cohomology₀_pt]; simp [ComplexShape.χ]
  · rw [GradedObject.finrankSupport_subset_iff]
    intro i hi
    have hi : i ≠ 0 := by simpa using hi
    have : Subsingleton
        ((TopCat.normalizedSingularCochainComplex ℚ pt (ModuleCat.of ℚ ℚ)).homology i) :=
      ModuleCat.isZero_iff_subsingleton.1 (ShortComplex.isZero_homology_of_isZero_X₂
        (S := (TopCat.normalizedSingularCochainComplex ℚ pt (ModuleCat.of ℚ ℚ)).sc i)
        (isZero_cochains_pt ℚ hi))
    exact Module.finrank_zero_of_subsingleton

/-- Agreement with Mathlib: on the point, `TopCat.cohomologyEulerChar ℚ` is Mathlib's
`HomologicalComplex.homologyEulerChar` of the cochain complex `C^*(pt; ℚ)`, with value `1`.
Catalogue: ht-def-euler-characteristic-6. -/
theorem cohomologyEulerChar_rat_pt_eq_homologyEulerChar :
    TopCat.cohomologyEulerChar ℚ pt = HomologicalComplex.homologyEulerChar
      (TopCat.normalizedSingularCochainComplex ℚ pt (ModuleCat.of ℚ ℚ)) ∧
    TopCat.cohomologyEulerChar ℚ pt = 1 :=
  ⟨rfl, cohomologyEulerChar_rat_pt⟩

/-- The discrete two-point space has `χ = dim_ℚ H⁰(−; ℚ) = 2`. Catches reduced cohomology (`1`),
a value independent of the space (the point's `1`), a sign flip (`-2`) and the junk value `0`.
Catalogue: ht-def-euler-characteristic-6. -/
theorem cohomologyEulerChar_rat_two : TopCat.cohomologyEulerChar ℚ two = 2 := by
  rw [TopCat.cohomologyEulerChar,
    HomologicalComplex.homologyEulerChar_eq_sum_finSet_of_finrankSupport_subset _ {0}]
  · rw [Finset.sum_singleton, finrank_cohomology₀_two]; simp [ComplexShape.χ]
  · rw [GradedObject.finrankSupport_subset_iff]
    intro i hi
    have hi : i ≠ 0 := by simpa using hi
    have : Subsingleton
        ((TopCat.normalizedSingularCochainComplex ℚ two (ModuleCat.of ℚ ℚ)).homology i) :=
      ModuleCat.isZero_iff_subsingleton.1 (ShortComplex.isZero_homology_of_isZero_X₂
        (S := (TopCat.normalizedSingularCochainComplex ℚ two (ModuleCat.of ℚ ℚ)).sc i)
        (isZero_cochains_two ℚ hi))
    exact Module.finrank_zero_of_subsingleton

section Trace

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- The trace of an endomorphism that is the identity is the rank (for `A = ℤⁿ`, `tr id = n`), also when `A` has torsion. Catches Mathlib's `LinearMap.trace ℤ A` taken on
`A` itself (`0` when `A` has torsion). Catalogue: ht-def-trace-of-an-endomorphism. -/
theorem trace_eq_finrank [Module.Finite ℤ A] (φ : A →+ A) (h : ∀ a, φ a = a) :
    φ.trace = Module.finrank ℤ A := by
  unfold AddMonoidHom.trace
  rw [← finrank_quotient_torsion_eq, ← LinearMap.trace_id]
  congr 1
  exact Submodule.linearMap_qext _ (LinearMap.ext fun a ↦ by
    show Submodule.Quotient.mk (φ a) = Submodule.Quotient.mk a
    rw [h])

/-- `tr(-id) = -rank`. Catches a ⸢trace⸣ that ignores the map. Catalogue:
ht-def-trace-of-an-endomorphism. -/
theorem trace_neg_id [Module.Finite ℤ A] :
    (-AddMonoidHom.id A).trace = -(Module.finrank ℤ A : ℤ) := by
  unfold AddMonoidHom.trace
  rw [← finrank_quotient_torsion_eq, ← LinearMap.trace_id, ← map_neg]
  congr 1

/-- Trace is cyclic: `tr(ψ ∘ φ) = tr(φ ∘ ψ)` for `φ : A → B`, `ψ : B → A`. Catches a trace that
ignores the map. Catalogue: ht-def-trace-of-an-endomorphism. -/
theorem trace_comp_comm [Module.Finite ℤ A] [Module.Finite ℤ B] (φ : A →+ B) (ψ : B →+ A) :
    (ψ.comp φ).trace = (φ.comp ψ).trace := by
  unfold AddMonoidHom.trace
  have hφ : (AddCommGroup.torsion A).toIntSubmodule ≤
      (AddCommGroup.torsion B).toIntSubmodule.comap φ.toIntLinearMap :=
    fun _ hx ↦ AddCommGroup.le_comap_torsion φ hx
  have hψ : (AddCommGroup.torsion B).toIntSubmodule ≤
      (AddCommGroup.torsion A).toIntSubmodule.comap ψ.toIntLinearMap :=
    fun _ hx ↦ AddCommGroup.le_comap_torsion ψ hx
  convert LinearMap.trace_comp_comm' ((AddCommGroup.torsion A).toIntSubmodule.mapQ _ _ hφ)
    ((AddCommGroup.torsion B).toIntSubmodule.mapQ _ _ hψ) using 2
  · exact Submodule.linearMap_qext _ (LinearMap.ext fun _ ↦ rfl)
  · exact Submodule.linearMap_qext _ (LinearMap.ext fun _ ↦ rfl)

end Trace

/-- The identity of `ℤ³` has trace `3`. Catches the determinant (`1`) or a
trace normalised by the rank (`1`) in place of `Σ aᵢᵢ`. Catalogue:
ht-def-trace-of-an-endomorphism. -/
theorem trace_id_int_three : (AddMonoidHom.id (Fin 3 → ℤ)).trace = 3 := by
  rw [trace_eq_finrank (AddMonoidHom.id _) fun _ ↦ rfl]
  have : @Module.finrank ℤ (Fin 3 → ℤ) _ _ (AddCommGroup.toIntModule _) = 3 := by
    convert Module.finrank_fin_fun ℤ (n := 3)
  exact_mod_cast this

/-- The identity of `ℤ × ℤ/2` has trace `1`, the trace on `(ℤ × ℤ/2)/Torsion = ℤ`. Catches
Mathlib's `LinearMap.trace ℤ` taken on the group itself (no basis, so `0`). Catalogue:
ht-def-trace-of-an-endomorphism. -/
theorem trace_id_int_prod_zmod_two : (AddMonoidHom.id (ℤ × ZMod 2)).trace = 1 := by
  rw [trace_eq_finrank (AddMonoidHom.id _) fun _ ↦ rfl, finrank_int_prod_zmod_two]
  rfl

/-- Agreement with Mathlib on `ℤ`: the trace of `-id` is Mathlib's `LinearMap.trace` of `-id`,
namely `-1`. Catches a trace that ignores the map (giving the rank `1`). Catalogue:
ht-def-trace-of-an-endomorphism. -/
theorem trace_neg_id_int :
    (-AddMonoidHom.id ℤ).trace = LinearMap.trace ℤ ℤ (-LinearMap.id) ∧
    (-AddMonoidHom.id ℤ).trace = -1 := by
  have h : (-AddMonoidHom.id ℤ).trace = -1 := by
    rw [trace_neg_id, finrank_int_toIntModule]; rfl
  refine ⟨h.trans ?_, h⟩
  rw [map_neg, LinearMap.trace_id, Module.finrank_self]; rfl

/-- `τ(id_X) = χ(X)` when the integral homology of `X` is finitely generated.
Catches a sign flip in either definition. Catalogue: ht-def-lefschetz-number. -/
theorem lefschetzNumber_id (X : TopCat.{0})
    [∀ q, Module.Finite ℤ ((TopCat.singularHomology (ULift.{0} ℤ) q).obj X)] :
    TopCat.lefschetzNumber (𝟙 X) = X.integralHomologyEulerChar := by
  unfold TopCat.lefschetzNumber TopCat.integralHomologyEulerChar
  refine finsum_congr fun q ↦ ?_
  rw [trace_eq_finrank ((TopCat.singularHomology (ULift.{0} ℤ) q).map (𝟙 X)).hom.toAddMonoidHom
    fun _ ↦ by rw [CategoryTheory.Functor.map_id]; rfl]

/-- `τ(g ∘ f) = τ(f ∘ g)` for `f : X → Y`, `g : Y → X` with finitely generated homology. Catches a
Lefschetz number that ignores the map (the Euler characteristic of the source). Catalogue:
ht-def-lefschetz-number. -/
theorem lefschetzNumber_comp_comm {X Y : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ X)
    [∀ q, Module.Finite ℤ ((TopCat.singularHomology (ULift.{0} ℤ) q).obj X)]
    [∀ q, Module.Finite ℤ ((TopCat.singularHomology (ULift.{0} ℤ) q).obj Y)] :
    TopCat.lefschetzNumber (f ≫ g) = TopCat.lefschetzNumber (g ≫ f) := by
  unfold TopCat.lefschetzNumber
  refine finsum_congr fun q ↦ ?_
  rw [Functor.map_comp, Functor.map_comp]
  congr 1
  exact trace_comp_comm ((TopCat.singularHomology (ULift.{0} ℤ) q).map f).hom.toAddMonoidHom
    ((TopCat.singularHomology (ULift.{0} ℤ) q).map g).hom.toAddMonoidHom

/-- The identity of the point has Lefschetz number `1` (`H₀ = ℤ`, `tr id = 1`). Catches a sign
flip `(-1)ⁿ⁺¹` (`-1`), reduced homology (`0`) and the junk value `0`. Catalogue:
ht-def-lefschetz-number. -/
theorem lefschetzNumber_id_pt : TopCat.lefschetzNumber (𝟙 pt) = 1 :=
  (lefschetzNumber_id pt).trans integralHomologyEulerChar_pt

end EulerCharacteristic.Sanity
