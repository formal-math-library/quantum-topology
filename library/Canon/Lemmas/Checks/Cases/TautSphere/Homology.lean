import Canon.Lemmas.Checks.Cases.TautSphere.Lattice
import Canon.Lemmas.Checks.Cases.TautSphere.Rotation
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Topology.Covering.Quotient

/-!
# The quotient of the two by two matrices by the group has finite first homology

A turn by the angle `2 π / n` in the group closes to a loop of the quotient whose `n`-th power is
the loop of all turns. Three such turns and the loop of all turns generate the fundamental group. A
relation between four of them makes the loop of all turns an element of finite order in the
abelianised group, so that this group is finite.

## Main results

* `Checks.TautSphere.finite_abelianization`: the abelianised fundamental group is finite.
* `Checks.TautSphere.finite_homology`: the first singular homology is finite.
-/

open Matrix Matrix.SpecialLinearGroup MulOpposite Set Topology UpperHalfPlane unitInterval
open scoped MatrixGroups Real

noncomputable section

namespace Checks.TautSphere

/-! ### Loops and their lifts -/

/-- The class of the identity in the quotient. -/
abbrev base : SL(2, ℝ) ⧸ lattice := QuotientGroup.mk 1

lemma isQuotientCoveringMap_mk :
    IsQuotientCoveringMap (QuotientGroup.mk (s := lattice)) lattice.op :=
  lattice.isQuotientCoveringMap (SetLike.isDiscrete_iff_discreteTopology.2 inferInstance)

/-- The end point of the lift of a loop that starts at the identity. -/
def deck : FundamentalGroup (SL(2, ℝ) ⧸ lattice) base →* (lattice.op)ᵐᵒᵖ :=
  isQuotientCoveringMap_mk.fundamentalGroupToMulOpposite ⟨1, rfl⟩

/-- The class of a loop in the fundamental group. -/
abbrev classOf (ℓ : Path base base) : FundamentalGroup (SL(2, ℝ) ⧸ lattice) base :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ)

lemma deck_classOf (ℓ : Path base base) (c : C(I, SL(2, ℝ))) (h₀ : c 0 = 1)
    (h : ∀ t, QuotientGroup.mk (c t) = ℓ t) (h₁ : c 1 ∈ lattice) :
    deck (classOf ℓ) = op ⟨op (c 1), h₁⟩ := by
  have hc : c = isQuotientCoveringMap_mk.isCoveringMap.liftPath ℓ 1 (by simp) :=
    (isQuotientCoveringMap_mk.isCoveringMap.eq_liftPath_iff' _).2 ⟨funext h, h₀⟩
  rw [deck, IsQuotientCoveringMap.fundamentalGroupToMulOpposite_apply_eq_Iff]
  change op (c 1) • (1 : SL(2, ℝ)) = isQuotientCoveringMap_mk.isCoveringMap.liftPath ℓ 1 _ 1
  rw [← hc, op_smul_eq_mul, one_mul]

/-- The loop of the turns about `z` up to the angle `a`, when the last of them is in the group. -/
def arc (z : ℍ) (a : ℝ) (h : turn z a ∈ lattice) : Path base base where
  toFun t := QuotientGroup.mk (turn z (a * t))
  continuous_toFun :=
    QuotientGroup.continuous_mk.comp (continuous_turn continuous_const (by fun_prop))
  source' := by simp
  target' := by simpa using QuotientGroup.mk_mul_of_mem 1 h

lemma deck_arc (z : ℍ) (a : ℝ) (h : turn z a ∈ lattice) :
    deck (classOf (arc z a h)) = op ⟨op (turn z a), h⟩ := by
  rw [deck_classOf (arc z a h) ⟨fun t : I => turn z (a * t),
    continuous_turn continuous_const (by fun_prop)⟩ (by simp) (fun t => rfl) (by simpa using h)]
  simp

/-- The loop of the turns up to the angle `n a` is the `n`-th power of the loop up to `a`. -/
lemma classOf_arc_mul (z : ℍ) {a : ℝ} (ha : 0 < a) (h : turn z a ∈ lattice) (n : ℤ)
    (hn : turn z (n * a) ∈ lattice) : classOf (arc z (n * a) hn) = classOf (arc z a h) ^ n := by
  have : Fact (0 < a) := ⟨ha⟩
  have hp : Function.Periodic (fun θ => (QuotientGroup.mk (turn z θ) : SL(2, ℝ) ⧸ lattice)) a :=
    fun θ => by
      simp only [turn_add]
      exact QuotientGroup.mk_mul_of_mem _ h
  let f : C(AddCircle a, SL(2, ℝ) ⧸ lattice) := ⟨hp.lift,
    (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples a)).continuous_iff.2
      (QuotientGroup.continuous_mk.comp (continuous_turn continuous_const continuous_id))⟩
  have hf : f ((0 : ℝ) : AddCircle a) = base := by
    change hp.lift ((0 : ℝ) : AddCircle a) = base
    rw [hp.lift_coe, turn_zero]
  have key (k : ℤ) {b : ℝ} (hb : b = k * a) (hk : turn z b ∈ lattice) : classOf (arc z b hk) =
      FundamentalGroup.mapOfEq f hf
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (AddCircle.loop a 0 k))) := by
    rw [FundamentalGroup.mapOfEq_apply]
    change _ = (Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk _) f).cast _ _
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
    refine congrArg classOf (Path.ext (funext fun t => ?_))
    change QuotientGroup.mk (turn z (b * t)) = hp.lift ((0 + k * t * a : ℝ) : AddCircle a)
    rw [hp.lift_coe, hb]
    ring_nf
  have hl : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (AddCircle.loop a 0 n)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (AddCircle.loop a 0 1)) ^ n := by
    apply (AddCircle.fundamentalGroupEquiv a _).injective
    rw [map_zpow, AddCircle.fundamentalGroupEquiv_loop, AddCircle.fundamentalGroupEquiv_loop,
      ← ofAdd_zsmul, smul_eq_mul, mul_one]
  rw [key n rfl hn, key 1 (by simp) h, hl, map_zpow]

/-! ### The loop of all turns -/

lemma turn_two_pi_mem (z : ℍ) : turn z (2 * π) ∈ lattice := by simp

/-- The class of the loop of all turns about the point `i`. -/
def fullTurn : FundamentalGroup (SL(2, ℝ) ⧸ lattice) base :=
  classOf (arc UpperHalfPlane.I (2 * π) (turn_two_pi_mem _))

/-- The class of the loop of all turns about a point does not depend on the point. -/
lemma classOf_arc_two_pi (z : ℍ) : classOf (arc z (2 * π) (turn_two_pi_mem z)) = fullTurn := by
  obtain ⟨q⟩ := PathConnectedSpace.joined z UpperHalfPlane.I
  refine congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 ⟨?_⟩)
  exact
    { toFun := fun x => QuotientGroup.mk (turn (q x.1) (2 * π * x.2))
      continuous_toFun := QuotientGroup.continuous_mk.comp
        (continuous_turn (q.continuous.comp continuous_fst) (by fun_prop))
      map_zero_left := fun t => by simp [arc]
      map_one_left := fun t => by simp [arc]
      prop' := fun s t ht => by rcases ht with rfl | rfl <;> simp [arc] }

/-- A turn whose angle goes `n` times into the full circle is an `n`-th root of the full turn. -/
lemma classOf_arc_zpow {z : ℍ} {a : ℝ} (ha : 0 < a) (h : turn z a ∈ lattice) {n : ℤ}
    (hn : n * a = 2 * π) : classOf (arc z a h) ^ n = fullTurn := by
  have h' : turn z (n * a) ∈ lattice := by
    rw [hn]
    exact turn_two_pi_mem z
  rw [← classOf_arc_mul z ha h n h', ← classOf_arc_two_pi z]
  congr 2

/-- A loop with a closed lift is a power of the loop of all turns. -/
lemma exists_eq_zpow_of_deck_eq_one {κ : FundamentalGroup (SL(2, ℝ) ⧸ lattice) base}
    (h : deck κ = 1) : ∃ n : ℤ, κ = fullTurn ^ n := by
  have h' : κ ∈ deck.ker := h
  rw [deck, IsQuotientCoveringMap.ker_fundamentalGroupToMulOpposite,
    isQuotientCoveringMap_mk.ker_monodromyPerm ⟨1, rfl⟩] at h'
  obtain ⟨g, rfl⟩ := h'
  obtain ⟨ℓ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  obtain ⟨n, hn⟩ := exists_homotopic_turnLoop ℓ
  refine ⟨n, ?_⟩
  have hmem : turn UpperHalfPlane.I (n * (2 * π)) ∈ lattice := by
    rw [mul_comm, turn_two_pi_mul_int]
    exact one_mem _
  rw [fullTurn, ← classOf_arc_mul _ (by positivity) _ _ hmem]
  refine (FundamentalGroup.mapOfEq_apply _ _ _).trans ?_
  change (Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk ℓ) _).cast _ _ = _
  rw [Path.Homotopic.Quotient.eq.2 hn, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_cast]
  refine congrArg classOf (Path.ext (funext fun t => ?_))
  change QuotientGroup.mk (turn _ (2 * π * n * t)) = QuotientGroup.mk (turn _ (n * (2 * π) * t))
  ring_nf

/-- Loops whose lifts have the same end point differ by a power of the loop of all turns. -/
lemma exists_eq_mul_zpow {α β : FundamentalGroup (SL(2, ℝ) ⧸ lattice) base}
    (h : deck α = deck β) : ∃ n : ℤ, α = β * fullTurn ^ n := by
  obtain ⟨n, hn⟩ := exists_eq_zpow_of_deck_eq_one (κ := β⁻¹ * α)
    (by rw [map_mul, map_inv, h, inv_mul_cancel])
  exact ⟨n, by rw [← hn, mul_inv_cancel_left]⟩

/-! ### Four turns of finite order -/

/-- The fixed point of `sixthTurn`. -/
def sixthPoint : ℍ := ⟨⟨1 / (√3 + 1), 1 / (√3 + 1)⟩, by positivity⟩

/-- The fixed point of `mirrorTurn`. -/
def mirrorPoint : ℍ := ⟨⟨-(1 / (√3 + 1)), 1 / (√3 + 1)⟩, by positivity⟩

/-- The fixed point of another quarter turn of the group. -/
def quarterPoint : ℍ := ⟨⟨-(√3 / 2), 1 / 2⟩, by positivity⟩

lemma quarterTurn_eq : quarterTurn = turn UpperHalfPlane.I (π / 2) := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := turn_entries UpperHalfPlane.I (π / 2)
  refine ext_entries ?_ ?_ ?_ ?_ <;> simp [h₀, h₁, h₂, h₃, quarterTurn]

lemma sixthTurn_eq : sixthTurn = turn sixthPoint (π / 3) := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := turn_entries sixthPoint (π / 3)
  obtain ⟨u₀, u₁, u₂, u₃⟩ := sixthTurn_entries
  have h3 := sqrt_three_mul_self
  have hp : √3 + 1 ≠ 0 := by positivity
  have hr : sixthPoint.re = 1 / (√3 + 1) := rfl
  have hi : sixthPoint.im = 1 / (√3 + 1) := rfl
  simp only [hr, hi, Real.cos_pi_div_three, Real.sin_pi_div_three] at h₀ h₁ h₂ h₃
  refine ext_entries ?_ ?_ ?_ ?_
  · rw [h₀, u₀]
    field_simp
  · rw [h₁, u₁]
    field_simp
    linear_combination h3
  · rw [h₂, u₂]
    field_simp
    linear_combination -h3
  · rw [h₃, u₃]
    field_simp

lemma mirrorTurn_eq : mirrorTurn = turn mirrorPoint (π / 3) := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := turn_entries mirrorPoint (π / 3)
  obtain ⟨u₀, u₁, u₂, u₃⟩ := mirrorTurn_entries
  have h3 := sqrt_three_mul_self
  have hp : √3 + 1 ≠ 0 := by positivity
  have hr : mirrorPoint.re = -(1 / (√3 + 1)) := rfl
  have hi : mirrorPoint.im = 1 / (√3 + 1) := rfl
  simp only [hr, hi, Real.cos_pi_div_three, Real.sin_pi_div_three] at h₀ h₁ h₂ h₃
  refine ext_entries ?_ ?_ ?_ ?_
  · rw [h₀, u₀]
    field_simp
    ring
  · rw [h₁, u₁]
    field_simp
    linear_combination h3
  · rw [h₂, u₂]
    field_simp
    linear_combination -h3
  · rw [h₃, u₃]
    field_simp
    ring

/-- The relation between the four turns. -/
lemma sixthTurn_mul_mirrorTurn :
    sixthTurn * mirrorTurn = quarterTurn * turn quarterPoint (π / 2) := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := turn_entries quarterPoint (π / 2)
  obtain ⟨u₀, u₁, u₂, u₃⟩ := sixthTurn_entries
  obtain ⟨v₀, v₁, v₂, v₃⟩ := mirrorTurn_entries
  have h3 := sqrt_three_mul_self
  have hr : quarterPoint.re = -(√3 / 2) := rfl
  have hi : quarterPoint.im = 1 / 2 := rfl
  simp only [hr, hi, Real.cos_pi_div_two, Real.sin_pi_div_two] at h₀ h₁ h₂ h₃
  obtain ⟨q₀, q₁, q₂, q₃⟩ := quarterTurn_mul (turn quarterPoint (π / 2))
  refine ext_entries ?_ ?_ ?_ ?_
  · rw [q₀, h₂, coe_mul, mul_apply, Fin.sum_univ_two, u₀, u₁, v₀, v₂]
    grind
  · rw [q₁, h₃, coe_mul, mul_apply, Fin.sum_univ_two, u₀, u₁, v₁, v₃]
    grind
  · rw [q₂, h₀, coe_mul, mul_apply, Fin.sum_univ_two, u₂, u₃, v₀, v₂]
    grind
  · rw [q₃, h₁, coe_mul, mul_apply, Fin.sum_univ_two, u₂, u₃, v₁, v₃]
    grind

lemma turn_I_mem : turn UpperHalfPlane.I (π / 2) ∈ lattice := quarterTurn_eq ▸ quarterTurn_mem

lemma turn_sixthPoint_mem : turn sixthPoint (π / 3) ∈ lattice := sixthTurn_eq ▸ sixthTurn_mem

lemma turn_mirrorPoint_mem : turn mirrorPoint (π / 3) ∈ lattice := mirrorTurn_eq ▸ mirrorTurn_mem

lemma turn_quarterPoint_mem : turn quarterPoint (π / 2) ∈ lattice := by
  have h : turn quarterPoint (π / 2) = quarterTurn⁻¹ * (sixthTurn * mirrorTurn) := by
    rw [sixthTurn_mul_mirrorTurn, inv_mul_cancel_left]
  rw [h]
  exact mul_mem (inv_mem quarterTurn_mem) (mul_mem sixthTurn_mem mirrorTurn_mem)

/-! ### The fundamental group -/

/-- The generators of the fundamental group: three turns and the loop of all turns. -/
def generators : Set (FundamentalGroup (SL(2, ℝ) ⧸ lattice) base) :=
  {classOf (arc _ _ turn_I_mem), classOf (arc _ _ turn_sixthPoint_mem),
    classOf (arc _ _ turn_mirrorPoint_mem), fullTurn}

lemma closure_generators : Subgroup.closure generators = ⊤ := by
  have hmem (x) (hx : x ∈ generators) : x ∈ Subgroup.closure generators :=
    Subgroup.subset_closure hx
  have key (g : SL(2, ℝ)) (hg : g ∈ lattice) :
      ∃ β ∈ Subgroup.closure generators, deck β = op ⟨op g, hg⟩ := by
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      rcases hg with rfl | rfl | rfl
      · refine ⟨_, hmem _ (by simp [generators]), (deck_arc _ _ turn_I_mem).trans ?_⟩
        simp [quarterTurn_eq]
      · refine ⟨_, hmem _ (by simp [generators]), (deck_arc _ _ turn_sixthPoint_mem).trans ?_⟩
        simp [sixthTurn_eq]
      · refine ⟨_, hmem _ (by simp [generators]), (deck_arc _ _ turn_mirrorPoint_mem).trans ?_⟩
        simp [mirrorTurn_eq]
    | one =>
      refine ⟨1, one_mem _, ?_⟩
      rw [map_one]
      rfl
    | mul g h _ _ hg hh =>
      obtain ⟨β, hβ, hβ'⟩ := hg
      obtain ⟨γ, hγ, hγ'⟩ := hh
      refine ⟨β * γ, mul_mem hβ hγ, ?_⟩
      rw [map_mul, hβ', hγ']
      rfl
    | inv g _ hg =>
      obtain ⟨β, hβ, hβ'⟩ := hg
      refine ⟨β⁻¹, inv_mem hβ, ?_⟩
      rw [map_inv, hβ']
      rfl
  refine eq_top_iff.2 fun α _ => ?_
  obtain ⟨β, hβ, h⟩ := key (unop (deck α).unop.1) (deck α).unop.2
  obtain ⟨n, rfl⟩ := exists_eq_mul_zpow (α := α) (β := β) h.symm
  exact mul_mem hβ (zpow_mem (hmem _ (by simp [generators])) n)

/-- In a commutative group, let `a`, `b` be fourth roots and `u`, `v` sixth roots of `h`. If `u v`
and `a b` differ by a power of `h`, then `h` has finite order. -/
lemma isOfFinOrder_of_mul_eq {A : Type*} [CommGroup A] {a b u v h : A} {n : ℤ}
    (ha : a ^ (4 : ℤ) = h) (hb : b ^ (4 : ℤ) = h) (hu : u ^ (6 : ℤ) = h) (hv : v ^ (6 : ℤ) = h)
    (huv : u * v = a * b * h ^ n) : IsOfFinOrder h := by
  have h₁ : (u * v) ^ (12 : ℤ) = h ^ (4 : ℤ) := by
    rw [mul_zpow, show (12 : ℤ) = 6 * 2 by norm_num, zpow_mul, zpow_mul, hu, hv, ← zpow_add]
    norm_num
  have h₂ : (a * b * h ^ n) ^ (12 : ℤ) = h ^ (6 + 12 * n) := by
    rw [mul_zpow, mul_zpow, ← zpow_mul h, show (12 : ℤ) = 4 * 3 by norm_num, zpow_mul a, zpow_mul b,
      ha, hb, ← zpow_add, ← zpow_add]
    congr 1
    ring
  refine isOfFinOrder_iff_zpow_eq_one.2 ⟨2 + 12 * n, by omega, ?_⟩
  rw [show 2 + 12 * n = 6 + 12 * n - 4 by ring, zpow_sub, ← h₂, ← huv, h₁, mul_inv_cancel]

/-- **The abelianised fundamental group is finite.** -/
theorem finite_abelianization :
    Finite (Abelianization (FundamentalGroup (SL(2, ℝ) ⧸ lattice) base)) := by
  have ha := classOf_arc_zpow (by positivity) turn_I_mem (n := 4) (by push_cast; ring)
  have hb := classOf_arc_zpow (by positivity) turn_quarterPoint_mem (n := 4) (by push_cast; ring)
  have hu := classOf_arc_zpow (by positivity) turn_sixthPoint_mem (n := 6) (by push_cast; ring)
  have hv := classOf_arc_zpow (by positivity) turn_mirrorPoint_mem (n := 6) (by push_cast; ring)
  obtain ⟨n, hn⟩ := exists_eq_mul_zpow
    (α := classOf (arc _ _ turn_sixthPoint_mem) * classOf (arc _ _ turn_mirrorPoint_mem))
    (β := classOf (arc _ _ turn_I_mem) * classOf (arc _ _ turn_quarterPoint_mem)) (by
      rw [map_mul, map_mul, deck_arc, deck_arc, deck_arc, deck_arc]
      refine congrArg op (Subtype.ext (congrArg op ?_))
      change turn sixthPoint (π / 3) * turn mirrorPoint (π / 3) =
        turn UpperHalfPlane.I (π / 2) * turn quarterPoint (π / 2)
      rw [← sixthTurn_eq, ← mirrorTurn_eq, ← quarterTurn_eq, sixthTurn_mul_mirrorTurn])
  have hfin : IsOfFinOrder (Abelianization.of fullTurn) :=
    isOfFinOrder_of_mul_eq (n := n) ((map_zpow _ _ _).symm.trans (congrArg _ ha))
      ((map_zpow _ _ _).symm.trans (congrArg _ hb)) ((map_zpow _ _ _).symm.trans (congrArg _ hu))
      ((map_zpow _ _ _).symm.trans (congrArg _ hv))
      (by rw [← map_mul, hn, map_mul, map_mul, map_zpow])
  have hroot {α : FundamentalGroup (SL(2, ℝ) ⧸ lattice) base} {m : ℕ} (hm : m ≠ 0)
      (h : α ^ (m : ℤ) = fullTurn) : IsOfFinOrder (Abelianization.of α) := by
    refine IsOfFinOrder.of_pow (n := m) ?_ hm
    rwa [← map_pow, ← zpow_natCast, h]
  have htop := congrArg (Subgroup.map Abelianization.of) closure_generators
  rw [MonoidHom.map_closure, ← MonoidHom.range_eq_map,
    MonoidHom.range_eq_top.2 QuotientGroup.mk_surjective] at htop
  have : Group.FG (Abelianization (FundamentalGroup (SL(2, ℝ) ⧸ lattice) base)) :=
    Group.fg_iff.2 ⟨_, htop, Set.Finite.image _ (by simp [generators])⟩
  refine CommGroup.finite_of_fg_isMulTorsion _ fun x => ?_
  have hx : x ∈ Subgroup.closure _ := htop ▸ Subgroup.mem_top x
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨α, rfl | rfl | rfl | rfl, rfl⟩ := hx
    exacts [hroot (by norm_num) ha, hroot (by norm_num) hu, hroot (by norm_num) hv, hfin]
  | one => exact IsOfFinOrder.one
  | mul x y _ _ hx hy => exact hx.mul hy
  | inv x _ hx => exact hx.inv

instance pathConnectedSpace_quotient : PathConnectedSpace (SL(2, ℝ) ⧸ lattice) :=
  have := pathConnectedSpace
  QuotientGroup.mk_surjective.pathConnectedSpace QuotientGroup.continuous_mk

/-- **The first homology of the quotient is finite.** -/
theorem finite_homology :
    Finite (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (SL(2, ℝ) ⧸ lattice))) :=
  have := finite_abelianization
  Finite.of_equiv _ (Hurewicz.hurewiczAddEquiv ULift.moduleEquiv base).toEquiv

end Checks.TautSphere
