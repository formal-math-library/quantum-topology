import Canon.Braid.PlaneConfiguration
import Canon.Lemmas.ConfigurationSpace.PureFundamentalGroup
import Canon.Lemmas.ConfigurationSpace.StrandSplitting
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Values and tests of the configuration braid groups

The base points are `1, …, n`, numbered from left to right in the ordered base configuration and
in no order in the unordered one; a half twist turns counterclockwise and fixes the other points;
its class has infinite order for two points and its square is the pure full twist; the classes
satisfy the braid relations and those of three points do not commute; pure braids inject and miss
every half twist; one point gives the trivial pure group, three points a non-commutative one.
-/

noncomputable section

namespace Braid.PlaneConfigurationSanity

open Function MulOpposite unitInterval

theorem orderedBase_three : (orderedBase 3).1 = ![1, 2, 3] := by
  funext k
  fin_cases k <;> norm_num [orderedBase, slot]

theorem planeBase_points :
    UnorderedConfigurationSpace.descend (fun w => Set.range w.1)
      (fun τ w => τ.surjective.range_comp w.1) (planeBase 2) = {1, 2} := by
  show Set.range (orderedBase 2).1 = _
  ext z
  simp [orderedBase, slot, Fin.exists_fin_two, eq_comm, one_add_one_eq_two]

/-- The points of the ordered base configuration lie on the real line and are numbered from left
to right. -/
theorem orderedBase_increasing (n : ℕ) :
    (∀ k, ((orderedBase n).1 k).im = 0) ∧ StrictMono fun k => ((orderedBase n).1 k).re := by
  refine ⟨fun k => by simp [orderedBase, slot], fun i j hij => ?_⟩
  simpa [orderedBase, slot] using hij

/-- The ordered base configuration has an order: with its points in any other order it is another
configuration. -/
theorem permute_orderedBase_eq_iff {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    UnorderedConfigurationSpace.permute τ (orderedBase n) = orderedBase n ↔ τ = 1 := by
  refine ⟨fun h => Equiv.ext fun k => (orderedBase n).2 (congrFun (congrArg Subtype.val h) k), ?_⟩
  rintro rfl
  rfl

/-- The unordered base configuration has none: the points of the ordered one, taken in any order,
give it back. -/
theorem mk_permute_orderedBase {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    UnorderedConfigurationSpace.mk (UnorderedConfigurationSpace.permute τ (orderedBase n)) =
      planeBase n :=
  UnorderedConfigurationSpace.mk_permute τ _

/-- The points of the unordered base configuration are the natural numbers from `1` to `n`. -/
theorem planeBase_points_eq_image (n : ℕ) :
    UnorderedConfigurationSpace.descend (fun w => Set.range w.1)
      (fun τ w => τ.surjective.range_comp w.1) (planeBase n) =
        ((↑) : ℕ → ℂ) '' Set.Icc 1 n := by
  show Set.range (orderedBase n).1 = _
  ext z
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k + 1, ⟨by omega, k.isLt⟩, by simp [orderedBase, slot]⟩
  · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
    refine ⟨⟨k - 1, by omega⟩, ?_⟩
    simp [orderedBase, slot, Nat.cast_sub h1]

/-- The configuration `{0, …, n - 1}` is not the base configuration. -/
theorem mk_natCast_ne_planeBase {n : ℕ} (hn : n ≠ 0) :
    UnorderedConfigurationSpace.mk
      ⟨fun k : Fin n => ((k : ℕ) : ℂ), Nat.cast_injective.comp Fin.val_injective⟩ ≠
        planeBase n := by
  intro h
  obtain ⟨τ, hτ⟩ := UnorderedConfigurationSpace.mk_eq_mk_iff.1 h.symm
  have h0 : ((0 : ℕ) : ℂ) = slot (τ ⟨0, Nat.pos_of_ne_zero hn⟩) :=
    congrFun hτ ⟨0, Nat.pos_of_ne_zero hn⟩
  have h1 : 0 = (τ ⟨0, Nat.pos_of_ne_zero hn⟩ : ℕ) + 1 := by
    rw [slot] at h0
    exact_mod_cast h0
  omega

theorem mem_loopGraph_refl {n : ℕ} (p : ℂ × I) :
    p ∈ loopGraph (Path.refl (planeBase n)) ↔ ∃ k : Fin n, ((k : ℕ) : ℂ) + 1 = p.1 :=
  Iff.rfl

theorem mem_loopGraph_halfTwistLoop {n : ℕ} (j : Fin (n - 1)) (p : ℂ × I) :
    p ∈ loopGraph (halfTwistLoop j) ↔ ∃ k : Fin n, halfTwistPoints j p.2 k = p.1 :=
  Iff.rfl

/-- A quarter of the time, in `[0, 1]`. -/
def quarter : I := ⟨1 / 4, by constructor <;> norm_num⟩

theorem exp_quarter :
    Complex.exp (Real.pi * ((1 / 4 : ℝ) : ℂ) * Complex.I) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
  rw [show (Real.pi : ℂ) * ((1 / 4 : ℝ) : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
    Real.sin_pi_div_four]

/-- After an eighth of a full turn the right-hand point has risen: the turn is
counterclockwise. -/
theorem halfTwistLoop_counterclockwise :
    ((3 / 2 : ℂ) + 1 / 2 * (((Real.sqrt 2 / 2 : ℝ) : ℂ) +
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I), quarter) ∈
        loopGraph (halfTwistLoop (n := 2) 0) := by
  refine (mem_loopGraph_halfTwistLoop _ _).2 ⟨1, ?_⟩
  simp only [halfTwistPoints, quarter, slot]
  rw [exp_quarter]
  norm_num

theorem not_clockwise :
    ((3 / 2 : ℂ) + 1 / 2 * (((Real.sqrt 2 / 2 : ℝ) : ℂ) -
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I), quarter) ∉
        loopGraph (halfTwistLoop (n := 2) 0) := by
  rw [mem_loopGraph_halfTwistLoop]
  rintro ⟨k, hk⟩
  have hs : 0 < Real.sqrt 2 := by positivity
  fin_cases k <;> simp only [halfTwistPoints, quarter, slot, exp_quarter] at hk <;>
    norm_num [Complex.ext_iff] at hk <;> linarith

/-- With three points the twist of the last two leaves the first in place. -/
theorem halfTwistLoop_other_fixed (t : I) : ((1 : ℂ), t) ∈ loopGraph (halfTwistLoop (n := 3) 1) :=
  (mem_loopGraph_halfTwistLoop _ _).2 ⟨0, by norm_num [halfTwistPoints, slot]⟩

theorem halfTwistClass_mul {n : ℕ} (i j : Fin (n - 1)) :
    halfTwistClass i * halfTwistClass j = op (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk ((halfTwistLoop i).trans (halfTwistLoop j)))) :=
  rfl

/-- The square of the difference of two points. -/
def disc : C(UnorderedConfigurationSpace (Fin 2) ℂ, {z : ℂ // z ≠ 0}) :=
  ⟨UnorderedConfigurationSpace.descend (fun w => ⟨(w.1 0 - w.1 1) ^ 2,
      pow_ne_zero 2 (sub_ne_zero.2 (w.2.ne (by decide)))⟩) fun s w => Subtype.ext (by
        have hs : ∀ s : Equiv.Perm (Fin 2), s = 1 ∨ s = Equiv.swap 0 1 := by decide
        rcases hs s with rfl | rfl
        · rfl
        · simp only [UnorderedConfigurationSpace.permute, Function.comp_apply,
            Equiv.swap_apply_left, Equiv.swap_apply_right]
          ring),
    UnorderedConfigurationSpace.continuous_descend _ (Continuous.subtype_mk
      (((UnorderedConfigurationSpace.continuous_entry 0).sub
        (UnorderedConfigurationSpace.continuous_entry 1)).pow 2) _)⟩

theorem disc_planeBase : disc (planeBase 2) = ⟨1, one_ne_zero⟩ := by
  refine Subtype.ext ?_
  show (((0 : Fin 2).val : ℂ) + 1 - (((1 : Fin 2).val : ℂ) + 1)) ^ 2 = 1
  norm_num

/-- Over `1`, the logarithm `0`. -/
def zeroOverOne : (fun z : ℂ ↦ (⟨_, z.exp_ne_zero⟩ : {z : ℂ // z ≠ 0})) ⁻¹'
    {⟨1, one_ne_zero⟩} :=
  ⟨0, Subtype.ext Complex.exp_zero⟩

/-- Over `1`, the logarithm `2πi`. -/
def twoPiIOverOne : (fun z : ℂ ↦ (⟨_, z.exp_ne_zero⟩ : {z : ℂ // z ≠ 0})) ⁻¹'
    {⟨1, one_ne_zero⟩} :=
  ⟨2 * Real.pi * Complex.I, Subtype.ext Complex.exp_two_pi_mul_I⟩

/-- The winding of the squared difference. -/
def wind : FundamentalGroup (UnorderedConfigurationSpace (Fin 2) ℂ) (planeBase 2) →*
    (Multiplicative (AddSubgroup.zmultiples (2 * Real.pi * Complex.I)))ᵐᵒᵖ :=
  (Complex.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite zeroOverOne).comp
    (FundamentalGroup.mapOfEq disc disc_planeBase)

/-- The path `t ↦ 2πit`. -/
def windLine : Path (0 : ℂ) (2 * Real.pi * Complex.I) where
  toFun t := 2 * Real.pi * Complex.I * (t : ℝ)
  continuous_toFun := by fun_prop
  source' := by simp only [Set.Icc.coe_zero, Complex.ofReal_zero, mul_zero]
  target' := by simp only [Set.Icc.coe_one, Complex.ofReal_one, mul_one]

theorem wind_halfTwistClass : wind (halfTwistClass (n := 2) 0).unop =
    op (Multiplicative.ofAdd ⟨2 * Real.pi * Complex.I, AddSubgroup.mem_zmultiples _⟩) := by
  rw [halfTwistClass, unop_op, wind, MonoidHom.comp_apply,
    IsAddQuotientCoveringMap.fundamentalGroupToMulOpposite_apply_eq_Iff,
    Complex.isCoveringMap_exp.monodromy_eq_of_map_eq (ey := twoPiIOverOne)
      (Path.Homotopic.Quotient.mk windLine) ?_]
  · show (2 * Real.pi * Complex.I : ℂ) + 0 = 2 * Real.pi * Complex.I
    rw [add_zero]
  · rw [FundamentalGroup.mapOfEq_apply]
    refine eq_of_heq (Path.Homotopic.hpath_hext fun t => Subtype.ext ?_)
    show Complex.exp (2 * Real.pi * Complex.I * (t : ℝ)) =
      (halfTwistPoints (n := 2) 0 t 0 - halfTwistPoints (n := 2) 0 t 1) ^ 2
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (t : ℝ) =
      (2 : ℕ) * (Real.pi * (t : ℝ) * Complex.I) by push_cast; ring, Complex.exp_nat_mul]
    simp [halfTwistPoints]
    ring

/-- With two points the half twist has infinite order. -/
theorem halfTwistClass_pow_ne_one (k : ℕ) : halfTwistClass (n := 2) 0 ^ (k + 1) ≠ 1 := by
  intro h
  have h' := congrArg (fun x : ConfigBraidGroup 2 => unop (wind x.unop)) h
  simp only [unop_pow, map_pow, wind_halfTwistClass, unop_op, unop_one, map_one] at h'
  rw [← ofAdd_nsmul, ofAdd_eq_one, ← Subtype.val_inj] at h'
  simp [Real.pi_ne_zero, Complex.I_ne_zero] at h'
  exact absurd h' (Nat.cast_add_one_ne_zero k)

theorem nontrivial_configBraidGroup_two : Nontrivial (ConfigBraidGroup 2) :=
  ⟨⟨halfTwistClass (n := 2) 0, 1, by simpa using halfTwistClass_pow_ne_one 0⟩⟩

theorem exists_presented (n : ℕ) :
    ∃ Φ : BraidGroup n →* ConfigBraidGroup n, Bijective Φ ∧
      (∀ j, Φ (BraidGroup.σ j) = halfTwistClass j) ∧
        ∀ b, b ∈ PureBraidGroup n ↔ Φ b ∈ (ConfigPureBraidGroup.toBraid n).range := by
  obtain ⟨φ, ψ, hφ, hψ, hcomp, hσ⟩ := ConfigurationSpace.exists_pure_hom_bijective_natTuple n
  refine ⟨φ, hφ, fun j => hσ j (halfTwistLoop j) fun t =>
    ⟨⟨halfTwistPoints j t, halfTwistPoints_injective j t⟩, rfl, fun k => ?_⟩, fun b =>
      ⟨fun hb => ⟨ψ ⟨b, hb⟩, hcomp ⟨b, hb⟩⟩, fun ⟨x, hx⟩ => ?_⟩⟩
  · show halfTwistPoints j t k = ConfigurationSpace.halfTurnPoint j k t
    rw [halfTwistPoints, ConfigurationSpace.halfTurnPoint, slot, slot]
    split_ifs <;> ring
  · obtain ⟨b', rfl⟩ := hψ.2 x
    exact hφ.1 ((hcomp b').symm.trans hx) ▸ b'.2

theorem toBraid_injective (n : ℕ) : Injective (ConfigPureBraidGroup.toBraid n) :=
  op_injective.comp ((ConfigurationSpace.map_mk_injective _).comp unop_injective)

theorem halfTwistClass_not_mem_range (n : ℕ) (j : Fin (n - 1)) :
    halfTwistClass j ∉ (ConfigPureBraidGroup.toBraid n).range := by
  obtain ⟨Φ, -, hσ, hP⟩ := exists_presented n
  rw [← hσ j, ← hP, PureBraidGroup.mem_iff, BraidGroup.toPerm, BraidGroup.lift_σ,
    BraidGroup.adjSwap]
  exact fun h => by simpa [Fin.ext_iff] using Equiv.swap_eq_one_iff.1 h

theorem halfTwistClass_relations (n : ℕ) (i j : Fin (n - 1)) :
    (i.val + 2 ≤ j.val → halfTwistClass i * halfTwistClass j =
        halfTwistClass j * halfTwistClass i) ∧
      (i.val + 1 = j.val → halfTwistClass i * halfTwistClass j * halfTwistClass i =
        halfTwistClass j * halfTwistClass i * halfTwistClass j) := by
  obtain ⟨Φ, -, hσ, -⟩ := exists_presented n
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← hσ i, ← hσ j, ← map_mul, ← map_mul, BraidGroup.σ_comm h]
  · rw [← hσ i, ← hσ j]
    simp only [← map_mul, BraidGroup.σ_braid h]

/-- The braid group of three points is not commutative. -/
theorem halfTwistClass_not_commute :
    halfTwistClass (n := 3) 0 * halfTwistClass 1 ≠ halfTwistClass 1 * halfTwistClass 0 := by
  obtain ⟨Φ, hΦ, hσ, -⟩ := exists_presented 3
  intro h
  rw [← hσ 0, ← hσ 1, ← map_mul, ← map_mul] at h
  have h' := congrArg (BraidGroup.toPerm 3) (hΦ.1 h)
  rw [map_mul, map_mul, BraidGroup.toPerm, BraidGroup.lift_σ, BraidGroup.lift_σ] at h'
  exact absurd h' (by decide)

/-- The two generators on three points differ. -/
theorem halfTwistClass_zero_ne_one : halfTwistClass (n := 3) 0 ≠ halfTwistClass 1 := fun h =>
  halfTwistClass_not_commute (h ▸ rfl)

/-- The pure braid group of three points is not commutative. -/
theorem configPureBraidGroup_three_not_commute :
    ∃ x y : ConfigPureBraidGroup 3, x * y ≠ y * x := by
  obtain ⟨g⟩ := ConfigPureBraidGroup.nonempty_freeGroup_mulEquiv_ker 2
  refine ⟨g (FreeGroup.of 0), g (FreeGroup.of 1), fun h => ?_⟩
  have h' : FreeGroup.of (0 : Fin 2) * FreeGroup.of 1 = FreeGroup.of 1 * FreeGroup.of 0 :=
    g.injective (Subtype.ext (by simpa using h))
  exact absurd h' (by decide)

theorem subsingleton_configBraidGroup_zero : Subsingleton (ConfigBraidGroup 0) := by
  have : Subsingleton (UnorderedConfigurationSpace (Fin 0) ℂ) := ⟨fun a b => by
    obtain ⟨a, rfl⟩ := UnorderedConfigurationSpace.mk_surjective a
    obtain ⟨b, rfl⟩ := UnorderedConfigurationSpace.mk_surjective b
    exact congrArg _ (Subtype.ext (funext fun k => k.elim0))⟩
  refine ⟨fun x y => unop_injective ?_⟩
  exact Path.Homotopic.Quotient.ind₂ (fun p q => congrArg _ (Path.ext (funext fun t =>
    Subsingleton.elim _ _))) x.unop y.unop

/-- One point moves freely in `ℂ`. -/
def onePoint : TopCat.configurationSpace (Fin 1) ℂ ≃ₜ ℂ where
  toFun w := w.1 0
  invFun z := ⟨fun _ => z, Function.injective_of_subsingleton _⟩
  left_inv w := Subtype.ext (funext fun k => congrArg w.1 (Subsingleton.elim 0 k))
  right_inv _ := rfl
  continuous_toFun := UnorderedConfigurationSpace.continuous_entry 0
  continuous_invFun := UnorderedConfigurationSpace.continuous_tuple fun _ => continuous_id

theorem subsingleton_configPureBraidGroup_one : Subsingleton (ConfigPureBraidGroup 1) := by
  have : ContractibleSpace (TopCat.configurationSpace (Fin 1) ℂ) := onePoint.contractibleSpace
  have : SimplyConnectedSpace (TopCat.configurationSpace (Fin 1) ℂ) := inferInstance
  refine ⟨fun x y => unop_injective ?_⟩
  exact Path.Homotopic.Quotient.ind₂ (fun p q => Path.Homotopic.Quotient.eq.2
    (SimplyConnectedSpace.paths_homotopic p q)) x.unop y.unop

/-- The two points exchanged. -/
def swapped : TopCat.configurationSpace (Fin 2) ℂ :=
  UnorderedConfigurationSpace.permute (Equiv.swap 0 1) (orderedBase 2)

/-- The first half of the full twist of two ordered points. -/
def firstTurn : Path (orderedBase 2) swapped where
  toFun t := ⟨halfTwistPoints (n := 2) 0 t, halfTwistPoints_injective _ _⟩
  continuous_toFun := UnorderedConfigurationSpace.continuous_tuple fun k =>
    continuous_halfTwistPoints (n := 2) 0 k
  source' := Subtype.ext (funext fun k => by
    fin_cases k <;> simp [halfTwistPoints, orderedBase, slot]; norm_num)
  target' := Subtype.ext (funext fun k => by
    fin_cases k <;> simp [halfTwistPoints, orderedBase, slot, swapped,
      UnorderedConfigurationSpace.permute, Complex.exp_pi_mul_I] <;> norm_num)

/-- The second half of the full twist of two ordered points. -/
def secondTurn : Path swapped (orderedBase 2) where
  toFun t := UnorderedConfigurationSpace.permute (Equiv.swap 0 1) (firstTurn t)
  continuous_toFun := (UnorderedConfigurationSpace.continuous_permute _).comp firstTurn.continuous
  source' := by rw [Path.source]; rfl
  target' := by
    rw [Path.target]
    exact Subtype.ext (funext fun k => by simp [swapped, UnorderedConfigurationSpace.permute])

/-- Forgetting the order takes the full twist to the square of the half twist, which is not
trivial. -/
theorem toBraid_fullTwist :
    ConfigPureBraidGroup.toBraid 2 (op (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (firstTurn.trans secondTurn)))) =
        halfTwistClass (n := 2) 0 * halfTwistClass (n := 2) 0 := by
  rw [halfTwistClass_mul]
  refine congrArg (fun γ => op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) ?_
  refine Path.ext (funext fun t => ?_)
  show UnorderedConfigurationSpace.mk ((firstTurn.trans secondTurn) t) =
    ((halfTwistLoop (n := 2) 0).trans (halfTwistLoop 0)) t
  simp only [Path.trans_apply]
  split_ifs
  · rfl
  · exact UnorderedConfigurationSpace.mk_permute _ _

theorem toBraid_fullTwist_ne_one :
    ConfigPureBraidGroup.toBraid 2 (op (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (firstTurn.trans secondTurn)))) ≠ 1 := by
  rw [toBraid_fullTwist, ← sq]
  exact halfTwistClass_pow_ne_one 1

end Braid.PlaneConfigurationSanity

end
