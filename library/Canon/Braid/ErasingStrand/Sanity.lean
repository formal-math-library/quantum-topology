import Canon.Braid.ErasingStrand
import Canon.Lemmas.ConfigurationSpace.StrandSplitting
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Tests of erasing and adjoining strands

Erasing undoes adjoining and kills the fibre; adjoining a strand to a loop on the left of it
gives a constant strand; a turn of the last point around the first is not trivial; the first
strand subgroup is trivial; `1`, `F₁` and `F₂ × F₁` are iterated products, while `1` is none on
two strands and no commutative group is one on three; the semidirect product for any action is one,
with the free group as a normal subgroup; the fibre gives the whole, free kernel of erasing and the
strand subgroups comb every pure braid in one way.
-/

noncomputable section

namespace Braid.ErasingStrandSanity

open Function MulOpposite unitInterval

open ConfigPureBraidGroup

theorem eraseStrand_adjoinStrand (m : ℕ) (x : ConfigPureBraidGroup m) :
    eraseStrand m (adjoinStrand m x) = x := by
  induction x using MulOpposite.rec' with
  | _ g =>
    induction g using Path.Homotopic.Quotient.ind with
    | _ p =>
      simp only [eraseStrand, adjoinStrand, MonoidHom.op, MonoidHom.coe_mk, OneHom.coe_mk,
        Equiv.coe_fn_mk, comp_apply, unop_op, FundamentalGroup.mapOfEq_apply]
      refine congrArg op (eq_of_heq (Path.Homotopic.hpath_hext fun t =>
        Subtype.ext (funext fun i => ?_)))
      show (Fin.snoc (p t).1 (rightPoint (p t).1) : Fin (m + 1) → ℂ) i.castSucc = (p t).1 i
      simp

theorem eraseStrand_surjective (m : ℕ) : Surjective (eraseStrand m) := fun x =>
  ⟨adjoinStrand m x, eraseStrand_adjoinStrand m x⟩

theorem eraseStrand_fibreHom (m : ℕ) (x : (FundamentalGroup (PuncturedPlane m) (fibreBase m))ᵐᵒᵖ) :
    eraseStrand m (fibreHom m x) = 1 := by
  induction x using MulOpposite.rec' with
  | _ g =>
    induction g using Path.Homotopic.Quotient.ind with
    | _ p =>
      simp only [eraseStrand, fibreHom, MonoidHom.op, MonoidHom.coe_mk, OneHom.coe_mk,
        Equiv.coe_fn_mk, comp_apply, unop_op, FundamentalGroup.mapOfEq_apply]
      rw [← op_one]
      refine congrArg op (eq_of_heq (Path.Homotopic.hpath_hext (p₂ := Path.refl (orderedBase m))
        fun t => Subtype.ext (funext fun i => ?_)))
      show (Fin.snoc (fun k : Fin m => slot k) (p t).1 : Fin (m + 1) → ℂ) i.castSucc =
        (orderedBase m).1 i
      simp [orderedBase]

/-- The base point is on the real axis, to the right of every puncture. -/
theorem fibreBase_right (m : ℕ) (k : Fin m) :
    (fibreBase m).1.im = 0 ∧ ((k : ℕ) : ℝ) + 1 < (fibreBase m).1.re := by
  simp [fibreBase]

theorem puncturedPlane_points {m : ℕ} (w : PuncturedPlane m) (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ m) :
    w.1 ≠ (k : ℂ) := fun h => w.2 ⟨k - 1, by omega⟩ (by
  rw [h, Nat.cast_sub hk]
  simp)

/-- The punctured plane is exactly the complement of `1, …, m`. -/
theorem exists_puncturedPlane_iff (m : ℕ) (z : ℂ) :
    (∃ w : PuncturedPlane m, w.1 = z) ↔ ∀ k : ℕ, 1 ≤ k → k ≤ m → z ≠ (k : ℂ) := by
  constructor
  · rintro ⟨w, rfl⟩ k hk hk'
    exact puncturedPlane_points w k hk hk'
  · intro h
    exact ⟨⟨z, fun k hk => h (k + 1) (by omega) (by omega) (by rw [← hk]; push_cast; ring)⟩, rfl⟩

/-- The fibre inclusion keeps the first strands and lets the last follow the loop. -/
theorem fibreHom_fromPath (m : ℕ) (p : Path (fibreBase m) (fibreBase m)) :
    ∃ q : Path (orderedBase (m + 1)) (orderedBase (m + 1)),
      (∀ t, (q t).1 = Fin.snoc (fun k : Fin m => slot k) (p t).1) ∧
        fibreHom m (op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))) =
          op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) := by
  refine ⟨(p.map (fibreIncl m).continuous).cast (fibreIncl_fibreBase m).symm
    (fibreIncl_fibreBase m).symm, fun t => rfl, ?_⟩
  simp only [fibreHom, MonoidHom.op, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.coe_fn_mk,
    comp_apply, unop_op, FundamentalGroup.mapOfEq_apply]
  rfl

theorem puncturesCompl_values :
    (0 : ℂ) ∈ puncturesCompl 3 ∧ (1 : ℂ) ∉ puncturesCompl 3 ∧ (3 : ℂ) ∉ puncturesCompl 3 ∧
      (4 : ℂ) ∈ puncturesCompl 3 ∧ puncturesCompl 0 = Set.univ := by
  refine ⟨fun k => ?_, fun h => h 0 (by norm_num), fun h => h 2 (by norm_num), fun k => ?_,
    Set.eq_univ_of_forall fun _ k => k.elim0⟩ <;>
  fin_cases k <;> norm_num

theorem zero_mem_puncturedPlane (m : ℕ) : ∃ w : PuncturedPlane m, w.1 = 0 :=
  ⟨⟨0, fun _ => Nat.cast_add_one_ne_zero _⟩, rfl⟩

/-- To a loop on the left of `m + 1` a strand is adjoined that stays at `m + 1`. -/
theorem adjoinStrand_fromPath (m : ℕ) (p : Path (orderedBase m) (orderedBase m))
    (hp : ∀ t i, ((p t).1 i).re ≤ m) :
    ∃ q : Path (orderedBase (m + 1)) (orderedBase (m + 1)),
      (∀ t, (q t).1 = Fin.snoc (p t).1 (slot m)) ∧
        adjoinStrand m (op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))) =
          op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) := by
  refine ⟨(p.map (adjoinRight m).continuous).cast (adjoinRight_orderedBase m).symm
    (adjoinRight_orderedBase m).symm, fun t => ?_, ?_⟩
  · show (Fin.snoc (p t).1 (rightPoint (p t).1) : Fin (m + 1) → ℂ) = _
    have h : rightPoint (p t).1 = slot m := by
      rw [rightPoint, Finset.sum_eq_zero fun i _ => max_eq_right (sub_nonpos.2 (hp t i))]
      simp [slot]
    rw [h]
  · simp only [adjoinStrand, MonoidHom.op, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.coe_fn_mk,
      comp_apply, unop_op, FundamentalGroup.mapOfEq_apply]
    rfl

/-- The second point turns once around the first. -/
def circleLoop : Path (fibreBase 1) (fibreBase 1) where
  toFun t := ⟨1 + Complex.exp (2 * Real.pi * Complex.I * (t : ℝ)), fun k h => by
    fin_cases k
    simp at h⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext (by simp [fibreBase])
  target' := Subtype.ext (by simp [fibreBase, Complex.exp_two_pi_mul_I])

/-- The difference of the two points. -/
def difference : C(TopCat.configurationSpace (Fin 2) ℂ, {z : ℂ // z ≠ 0}) :=
  ⟨fun w => ⟨w.1 1 - w.1 0, sub_ne_zero.2 (w.2.ne (by decide))⟩,
    ((UnorderedConfigurationSpace.continuous_entry 1).sub
      (UnorderedConfigurationSpace.continuous_entry 0)).subtype_mk _⟩

theorem difference_orderedBase : difference (orderedBase 2) = ⟨1, one_ne_zero⟩ := by
  refine Subtype.ext ?_
  show ((1 : Fin 2).val : ℂ) + 1 - (((0 : Fin 2).val : ℂ) + 1) = 1
  norm_num

/-- Over `1`, the logarithm `0`. -/
def zeroOverOne : (fun z : ℂ ↦ (⟨_, z.exp_ne_zero⟩ : {z : ℂ // z ≠ 0})) ⁻¹'
    {⟨1, one_ne_zero⟩} :=
  ⟨0, Subtype.ext Complex.exp_zero⟩

/-- Over `1`, the logarithm `2πi`. -/
def twoPiIOverOne : (fun z : ℂ ↦ (⟨_, z.exp_ne_zero⟩ : {z : ℂ // z ≠ 0})) ⁻¹'
    {⟨1, one_ne_zero⟩} :=
  ⟨2 * Real.pi * Complex.I, Subtype.ext Complex.exp_two_pi_mul_I⟩

/-- The winding of the difference. -/
def wind : FundamentalGroup (TopCat.configurationSpace (Fin 2) ℂ) (orderedBase 2) →*
    (Multiplicative (AddSubgroup.zmultiples (2 * Real.pi * Complex.I)))ᵐᵒᵖ :=
  (Complex.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite zeroOverOne).comp
    (FundamentalGroup.mapOfEq difference difference_orderedBase)

/-- The path `t ↦ 2πit`. -/
def windLine : Path (0 : ℂ) (2 * Real.pi * Complex.I) where
  toFun t := 2 * Real.pi * Complex.I * (t : ℝ)
  continuous_toFun := by fun_prop
  source' := by simp only [Set.Icc.coe_zero, Complex.ofReal_zero, mul_zero]
  target' := by simp only [Set.Icc.coe_one, Complex.ofReal_one, mul_one]

theorem wind_circleLoop : wind (fibreHom 1
      (op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk circleLoop)))).unop =
    op (Multiplicative.ofAdd ⟨2 * Real.pi * Complex.I, AddSubgroup.mem_zmultiples _⟩) := by
  rw [wind, MonoidHom.comp_apply,
    IsAddQuotientCoveringMap.fundamentalGroupToMulOpposite_apply_eq_Iff,
    Complex.isCoveringMap_exp.monodromy_eq_of_map_eq (ey := twoPiIOverOne)
      (Path.Homotopic.Quotient.mk windLine) ?_]
  · show (2 * Real.pi * Complex.I : ℂ) + 0 = 2 * Real.pi * Complex.I
    rw [add_zero]
  · simp only [fibreHom, MonoidHom.op, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.coe_fn_mk,
      comp_apply, unop_op, FundamentalGroup.mapOfEq_apply]
    refine eq_of_heq (Path.Homotopic.hpath_hext fun t => Subtype.ext ?_)
    show Complex.exp (2 * Real.pi * Complex.I * (t : ℝ)) =
      (Fin.snoc (fun k : Fin 1 => slot k) (circleLoop t).1 : Fin 2 → ℂ) 1 -
        (Fin.snoc (fun k : Fin 1 => slot k) (circleLoop t).1 : Fin 2 → ℂ) 0
    show _ = _
    simp [Fin.snoc, slot]
    simp [circleLoop]

theorem fibreHom_one_ne_one :
    ∃ x, fibreHom 1 x ≠ (1 : ConfigPureBraidGroup 2) := by
  refine ⟨op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk circleLoop)), fun h => ?_⟩
  have h' := wind_circleLoop
  rw [h, unop_one, map_one] at h'
  have h'' := congrArg (fun x => (Multiplicative.toAdd x.unop).1) h'
  simp [Real.pi_ne_zero, Complex.I_ne_zero] at h''

theorem strandSubgroup_last (n : ℕ) : strandSubgroup (n + 1) (Fin.last n) = (fibreHom n).range :=
  Fin.lastCases_last

theorem strandSubgroup_castSucc (n : ℕ) (k : Fin n) :
    strandSubgroup (n + 1) k.castSucc = (strandSubgroup n k).map (adjoinStrand n) :=
  Fin.lastCases_castSucc k

theorem strandSubgroup_two_ne_bot : strandSubgroup 2 (Fin.last 1) ≠ ⊥ := by
  obtain ⟨x, hx⟩ := fibreHom_one_ne_one
  rw [strandSubgroup_last, ne_eq, MonoidHom.range_eq_bot_iff]
  exact fun h => hx (DFunLike.congr_fun h x)

theorem strandSubgroup_zero : ∀ n : ℕ, strandSubgroup (n + 1) 0 = ⊥
  | 0 => by
    rw [show (0 : Fin 1) = Fin.last 0 from rfl, strandSubgroup_last, MonoidHom.range_eq_bot_iff]
    let e : PuncturedPlane 0 ≃ₜ ℂ :=
      { toFun := Subtype.val
        invFun := fun z => ⟨z, fun k => k.elim0⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := continuous_subtype_val
        continuous_invFun := continuous_id.subtype_mk _ }
    have : ContractibleSpace (PuncturedPlane 0) := e.contractibleSpace
    have : SimplyConnectedSpace (PuncturedPlane 0) := inferInstance
    have hs : Subsingleton (FundamentalGroup (PuncturedPlane 0) (fibreBase 0)) :=
      ⟨Path.Homotopic.Quotient.ind₂ fun p q => Path.Homotopic.Quotient.eq.2
        (SimplyConnectedSpace.paths_homotopic p q)⟩
    exact MonoidHom.ext fun x => by
      rw [show x = 1 from unop_injective (Subsingleton.elim _ _), map_one, map_one]
  | n + 1 => by
    rw [show (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc from rfl, strandSubgroup_castSucc,
      strandSubgroup_zero n, Subgroup.map_bot]

theorem isIteratedFreeSemidirect_one (G : Type) [Group G] :
    Group.IsIteratedFreeSemidirect 1 G ↔ Subsingleton G :=
  Iff.rfl

theorem isIteratedFreeSemidirect_zero (G : Type) [Group G] :
    Group.IsIteratedFreeSemidirect 0 G ↔ Subsingleton G :=
  Iff.rfl

theorem isIteratedFreeSemidirect_two :
    Group.IsIteratedFreeSemidirect 2 (FreeGroup (Fin 1)) :=
  ⟨PUnit, inferInstance, 1, inferInstanceAs (Subsingleton PUnit),
    ⟨{ toFun := SemidirectProduct.inl
       invFun := fun x => x.left
       left_inv := fun x => SemidirectProduct.left_inl x
       right_inv := fun _ => SemidirectProduct.ext (SemidirectProduct.left_inl _) rfl
       map_mul' := map_mul _ }⟩⟩

theorem isIteratedFreeSemidirect_three :
    Group.IsIteratedFreeSemidirect 3 (FreeGroup (Fin 2) × FreeGroup (Fin 1)) :=
  ⟨FreeGroup (Fin 1), inferInstance, 1, isIteratedFreeSemidirect_two,
    ⟨SemidirectProduct.mulEquivProd.symm⟩⟩

theorem not_isIteratedFreeSemidirect_two_punit :
    ¬ Group.IsIteratedFreeSemidirect 2 PUnit := by
  rintro ⟨H, _, φ, -, ⟨e⟩⟩
  have hs := e.symm.toEquiv.subsingleton
  exact (by decide : FreeGroup.of (0 : Fin 1) ≠ 1) (SemidirectProduct.inl_injective
    (φ := φ) (Subsingleton.elim (SemidirectProduct.inl _) (SemidirectProduct.inl 1)))

theorem not_isIteratedFreeSemidirect_three_comm (G : Type) [CommGroup G] :
    ¬ Group.IsIteratedFreeSemidirect 3 G := by
  rintro ⟨H, _, φ, -, ⟨e⟩⟩
  have h : (FreeGroup.of 0 * FreeGroup.of 1 : FreeGroup (Fin 2)) =
      FreeGroup.of 1 * FreeGroup.of 0 := SemidirectProduct.inl_injective (φ := φ)
    (e.symm.injective (by rw [map_mul, map_mul, map_mul, map_mul, mul_comm]))
  exact absurd h (by decide)

/-- Any action gives an example, also a non-trivial one. -/
theorem isIteratedFreeSemidirect_semidirect {n : ℕ} (H : Type) [Group H]
    (φ : H →* MulAut (FreeGroup (Fin (n + 1))))
    (h : Group.IsIteratedFreeSemidirect (n + 1) H) :
    Group.IsIteratedFreeSemidirect (n + 2) (FreeGroup (Fin (n + 1)) ⋊[φ] H) :=
  ⟨H, inferInstance, φ, h, ⟨MulEquiv.refl _⟩⟩

/-- The automorphism of `F₂` that exchanges the generators, as an action of `F₁`. -/
def swapAction : FreeGroup (Fin 1) →* MulAut (FreeGroup (Fin 2)) :=
  FreeGroup.lift fun _ => FreeGroup.freeGroupCongr (Equiv.swap 0 1)

theorem isIteratedFreeSemidirect_twisted :
    Group.IsIteratedFreeSemidirect 3 (FreeGroup (Fin 2) ⋊[swapAction] FreeGroup (Fin 1)) ∧
      swapAction (FreeGroup.of 0) (FreeGroup.of 0) = FreeGroup.of 1 :=
  ⟨isIteratedFreeSemidirect_semidirect _ _ isIteratedFreeSemidirect_two, by simp [swapAction]⟩

/-- The free group of the largest rank is normal. -/
theorem exists_normal_free {n : ℕ} {G : Type} [Group G]
    (h : Group.IsIteratedFreeSemidirect (n + 2) G) :
    ∃ N : Subgroup G, N.Normal ∧ Nonempty (N ≃* FreeGroup (Fin (n + 1))) := by
  obtain ⟨H, _, φ, -, ⟨e⟩⟩ := h
  have hN : (SemidirectProduct.inl : FreeGroup (Fin (n + 1)) →* _ ⋊[φ] H).range.Normal := by
    rw [SemidirectProduct.range_inl_eq_ker_rightHom]
    infer_instance
  refine ⟨(SemidirectProduct.inl : FreeGroup (Fin (n + 1)) →* _ ⋊[φ] H).range.map
    e.symm.toMonoidHom, hN.map _ e.symm.surjective, ?_⟩
  exact ⟨((MonoidHom.ofInjective SemidirectProduct.inl_injective).trans
    (Subgroup.equivMapOfInjective _ _ e.symm.injective)).symm⟩

theorem isIteratedFreeSemidirect_configPureBraidGroup (n : ℕ) :
    Group.IsIteratedFreeSemidirect n (ConfigPureBraidGroup n) :=
  ConfigPureBraidGroup.isIteratedFreeSemidirect n

theorem fibreHom_kernel (m : ℕ) :
    Injective (fibreHom m) ∧ (eraseStrand m).ker = (fibreHom m).range ∧
      Nonempty (FreeGroup (Fin m) ≃* (eraseStrand m).ker) :=
  ⟨fibreHom_injective m, ker_eraseStrand m, nonempty_freeGroup_mulEquiv_ker m⟩

theorem strandSubgroup_combing (n : ℕ) (x : ConfigPureBraidGroup n) :
    ∃! b : Fin n → ConfigPureBraidGroup n,
      (∀ k, b k ∈ strandSubgroup n k) ∧ ((List.ofFn b).reverse).prod = x :=
  existsUnique_strand_factors n x

end Braid.ErasingStrandSanity

end
