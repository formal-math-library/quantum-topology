import Canon.GroupTheory.DimensionSubgroup
import Canon.Algebra.Lie.Free.Lyndon
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.FreeGroup.Basic

noncomputable section

open DualNumber

/-- The infinite cyclic group written multiplicatively. -/
abbrev CyclicZ : Type := Multiplicative ℤ

/-- The generator of `CyclicZ`. -/
def cyclicGen : CyclicZ := Multiplicative.ofAdd 1

/-- The character `n ↦ 1 + n ε` of `CyclicZ` into the dual numbers. -/
private def dualChar : CyclicZ →* DualNumber ℤ where
  toFun n := 1 + (Multiplicative.toAdd n) • ε
  map_one' := by simp
  map_mul' a b := by ext <;> simp [add_comm]

/-- Its linear extension to the group ring. -/
private def dualHom : MonoidAlgebra ℤ CyclicZ →ₐ[ℤ] DualNumber ℤ :=
  MonoidAlgebra.lift ℤ _ _ dualChar

private theorem fst_dualHom (p : MonoidAlgebra ℤ CyclicZ) :
    (dualHom p).fst = MonoidAlgebra.lift ℤ ℤ CyclicZ 1 p := by
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single m r => simp [dualHom, dualChar]

private theorem dualHom_sq {p : MonoidAlgebra ℤ CyclicZ}
    (hp : p ∈ MonoidAlgebra.augmentationIdeal ℤ CyclicZ ^ 2) : dualHom p = 0 := by
  rw [Ideal.IsTwoSided.pow_succ, Submodule.pow_one] at hp
  refine RingHom.mem_ker.1 (Ideal.mul_le.2 (fun a ha b hb => ?_) hp)
  have ha' : (dualHom a).fst = 0 := (fst_dualHom a).trans (RingHom.mem_ker.1 ha)
  have hb' : (dualHom b).fst = 0 := (fst_dualHom b).trans (RingHom.mem_ker.1 hb)
  rw [RingHom.mem_ker, map_mul]
  ext <;> simp [ha', hb']

/-- `3 × 3` integer matrices. -/
private abbrev M3 : Type := Matrix (Fin 3) (Fin 3) ℤ

/-- Strictly upper triangular matrices. -/
private def SU (A : M3) : Prop :=
  A 0 0 = 0 ∧ A 1 0 = 0 ∧ A 1 1 = 0 ∧ A 2 0 = 0 ∧ A 2 1 = 0 ∧ A 2 2 = 0

/-- Matrices whose columns `0` and `1` vanish. -/
private def Col01 (A : M3) : Prop :=
  A 0 0 = 0 ∧ A 1 0 = 0 ∧ A 2 0 = 0 ∧ A 0 1 = 0 ∧ A 1 1 = 0 ∧ A 2 1 = 0

private theorem su_add {A B : M3} (hA : SU A) (hB : SU B) : SU (A + B) := by
  obtain ⟨_, _, _, _, _, _⟩ := hA; obtain ⟨_, _, _, _, _, _⟩ := hB
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [*]

private theorem su_smul (r : ℤ) {A : M3} (hA : SU A) : SU (r • A) := by
  obtain ⟨_, _, _, _, _, _⟩ := hA
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [*]

private theorem su_mul {A B : M3} (hA : SU A) (hB : SU B) : SU (A * B) := by
  obtain ⟨_, _, _, _, _, _⟩ := hA; obtain ⟨_, _, _, _, _, _⟩ := hB
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Matrix.mul_apply, Fin.sum_univ_three, *]

/-- The product of two strictly upper triangular matrices has columns `0, 1` zero. -/
private theorem su_mul_su_col {A B : M3} (hA : SU A) (hB : SU B) : Col01 (A * B) := by
  obtain ⟨_, _, _, _, _, _⟩ := hA; obtain ⟨_, _, _, _, _, _⟩ := hB
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Matrix.mul_apply, Fin.sum_univ_three, *]

private theorem col_mul_su {C B : M3} (hC : Col01 C) (hB : SU B) : C * B = 0 := by
  obtain ⟨_, _, _, _, _, _⟩ := hC; obtain ⟨_, _, _, _, _, _⟩ := hB
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, *]

/-- The unitriangular units `1 + N`, `N` strictly upper triangular. -/
private def unitri : Subgroup M3ˣ where
  carrier := {u | SU ((u : M3) - 1)}
  one_mem' := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
  mul_mem' {u v} hu hv := by
    simp only [Set.mem_ofPred_eq, Units.val_mul] at hu hv ⊢
    rw [show (u : M3) * v - 1 = (u - 1) * (v - 1) + (u - 1) + (v - 1) by noncomm_ring]
    exact su_add (su_add (su_mul hu hv) hu) hv
  inv_mem' {u} hu := by
    simp only [Set.mem_ofPred_eq] at hu ⊢
    have h3 : ((u : M3) - 1) * (u - 1) * (u - 1) = 0 :=
      col_mul_su (su_mul_su_col hu hu) hu
    have hinv : (u : M3) * (1 - (u - 1) + (u - 1) * (u - 1)) = 1 := by
      rw [show (u : M3) * (1 - (u - 1) + (u - 1) * (u - 1)) =
        1 + (u - 1) * (u - 1) * (u - 1) by noncomm_ring, h3, add_zero]
    rw [Units.inv_eq_of_mul_eq_one_right hinv,
      show (1 : M3) - (u - 1) + (u - 1) * (u - 1) - 1 = (-1 : ℤ) • (u - 1) + (u - 1) * (u - 1) by
        rw [neg_one_smul]; noncomm_ring]
    exact su_add (su_smul _ hu) (su_mul hu hu)

/-- The group-ring representation induced by a unitriangular representation. -/
private def triHom {G : Type*} [Group G] (ρ : G →* unitri) : MonoidAlgebra ℤ G →ₐ[ℤ] M3 :=
  MonoidAlgebra.lift ℤ M3 G ((Units.coeHom M3).comp (unitri.subtype.comp ρ))

private theorem su_triHom {G : Type*} [Group G] (ρ : G →* unitri)
    {p : MonoidAlgebra ℤ G} (hp : p ∈ MonoidAlgebra.augmentationIdeal ℤ G) : SU (triHom ρ p) := by
  suffices h : ∀ p, SU (triHom ρ p - MonoidAlgebra.lift ℤ ℤ G 1 p • 1) by
    simpa [RingHom.mem_ker.1 hp] using h p
  intro p
  induction p using MonoidAlgebra.induction_linear with
  | zero => refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
  | add x y hx hy =>
    rw [map_add, map_add, add_smul, add_sub_add_comm]; exact su_add hx hy
  | single g r =>
    rw [triHom, MonoidAlgebra.lift_single, MonoidAlgebra.lift_single, MonoidHom.one_apply,
      smul_eq_mul, mul_one, ← smul_sub]
    exact su_smul r (ρ g).2

/-- A unitriangular representation kills `J³`. -/
private theorem triHom_cube {G : Type*} [Group G] (ρ : G →* unitri)
    {p : MonoidAlgebra ℤ G} (hp : p ∈ MonoidAlgebra.augmentationIdeal ℤ G ^ 3) :
    triHom ρ p = 0 := by
  let K : Ideal (MonoidAlgebra ℤ G) :=
    { carrier := {p | Col01 (triHom ρ p)}
      add_mem' := fun {a b} ha hb => by
        obtain ⟨_, _, _, _, _, _⟩ := ha; obtain ⟨_, _, _, _, _, _⟩ := hb
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [*]
      zero_mem' := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
      smul_mem' := fun c p hp => by
        obtain ⟨_, _, _, _, _, _⟩ := hp
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp [smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_three, *] }
  have h2 : MonoidAlgebra.augmentationIdeal ℤ G ^ 2 ≤ K := by
    rw [Ideal.IsTwoSided.pow_succ, Submodule.pow_one]
    refine Ideal.mul_le.2 fun a ha b hb => ?_
    show Col01 _
    rw [map_mul]; exact su_mul_su_col (su_triHom ρ ha) (su_triHom ρ hb)
  rw [show 3 = 2 + 1 from rfl, Ideal.IsTwoSided.pow_add, Submodule.pow_one] at hp
  refine RingHom.mem_ker.1 (Ideal.mul_le.2 (fun a ha b hb => ?_) hp)
  rw [RingHom.mem_ker, map_mul]
  exact col_mul_su (h2 ha) (su_triHom ρ hb)

/-- The unit `1 + N` with inverse `1 - N + N²`, for `N = E₀₁ + E₁₂`. -/
private def unitN : unitri :=
  ⟨⟨!![1, 1, 0; 0, 1, 1; 0, 0, 1], !![1, -1, 1; 0, 1, -1; 0, 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]⟩,
    by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl⟩

/-- The unit `1 + E₀₁`. -/
private def unitX : unitri :=
  ⟨⟨!![1, 1, 0; 0, 1, 0; 0, 0, 1], !![1, -1, 0; 0, 1, 0; 0, 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]⟩,
    by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl⟩

/-- The unit `1 + E₁₂`. -/
private def unitY : unitri :=
  ⟨⟨!![1, 0, 0; 0, 1, 1; 0, 0, 1], !![1, 0, 0; 0, 1, -1; 0, 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]⟩,
    by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl⟩

/-- `D_1(G, R) = G` for every ring `R` and group `G`. -/
theorem dimensionSubgroup_one (R G : Type*) [CommRing R] [Group G] :
    dimensionSubgroup R G 1 = ⊤ :=
  eq_top_iff.2 fun g _ => by
    rw [mem_dimensionSubgroup, Submodule.pow_one, RingHom.mem_ker]
    simp

/-- Degenerate: `D_0(G, R) = G`, since `J^0 = R[G]`. -/
theorem dimensionSubgroup_zero (R G : Type*) [CommRing R] [Group G] :
    dimensionSubgroup R G 0 = ⊤ :=
  eq_top_iff.2 fun g _ => by
    rw [mem_dimensionSubgroup, Submodule.pow_zero, Ideal.one_eq_top]; trivial

/-- Agreement: `t² ∈ D_2(ℤ, 𝔽₂)`, since `t² - 1 = (t - 1)² + 2 (t - 1)` (the coefficients
matter: `t² ∉ D_2(ℤ)`, `generator_sq_not_mem_dimensionSeries_two`). -/
theorem generator_sq_mem_dimensionSubgroup_zmod_two :
    (Multiplicative.ofAdd 2 : CyclicZ) ∈ dimensionSubgroup (ZMod 2) CyclicZ 2 := by
  have hx : MonoidAlgebra.of (ZMod 2) CyclicZ cyclicGen - 1 ∈
      MonoidAlgebra.augmentationIdeal (ZMod 2) CyclicZ := by
    rw [RingHom.mem_ker]; simp
  have h2 : (2 : MonoidAlgebra (ZMod 2) CyclicZ) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 2) (MonoidAlgebra (ZMod 2) CyclicZ)) 2,
      show (OfNat.ofNat 2 : ZMod 2) = 0 from rfl, map_zero]
  rw [mem_dimensionSubgroup, show (Multiplicative.ofAdd 2 : CyclicZ) = cyclicGen * cyclicGen
    from rfl, map_mul, show ∀ x : MonoidAlgebra (ZMod 2) CyclicZ,
      x * x - 1 = (x - 1) ^ 2 + 2 * (x - 1) from fun x => by ring, h2, zero_mul, add_zero]
  exact Ideal.pow_mem_pow hx 2

/-- Non-instance: the generator `cyclicGen` of `ℤ` is not in `D_2(ℤ)`. -/
theorem generator_not_mem_dimensionSeries_two : cyclicGen ∉ dimensionSeries CyclicZ 2 := by
  intro h
  have h0 := congrArg TrivSqZeroExt.snd
    (dualHom_sq (p := MonoidAlgebra.of ℤ CyclicZ cyclicGen - 1) h)
  simp [dualHom, dualChar, cyclicGen] at h0

/-- Non-instance: `t²` is not in `D_2(ℤ)` (it is in `D_2(ℤ, 𝔽₂)`: the coefficients matter). -/
theorem generator_sq_not_mem_dimensionSeries_two :
    (Multiplicative.ofAdd 2 : CyclicZ) ∉ dimensionSeries CyclicZ 2 := by
  intro h
  have h0 := congrArg TrivSqZeroExt.snd
    (dualHom_sq (p := MonoidAlgebra.of ℤ CyclicZ (Multiplicative.ofAdd 2) - 1) h)
  simp [dualHom, dualChar] at h0
  have h2 : TrivSqZeroExt.fst (2 : DualNumber ℤ) = 2 := TrivSqZeroExt.fst_natCast 2
  exact absurd (h2.symm.trans h0) (by decide)

/-- Characterisation: the dimension series is descending, `D_{k+1}(G) ≤ D_k(G)`. -/
theorem dimensionSeries_succ_le (G : Type*) [Group G] (k : ℕ) :
    dimensionSeries G (k + 1) ≤ dimensionSeries G k :=
  fun _ hg => Ideal.pow_le_pow_right k.le_succ hg

/-- `cyclicGen` as an element of `D_1(ℤ)`. -/
def cyclicGen₁ : dimensionSubgroup ℤ CyclicZ 1 :=
  ⟨cyclicGen, by rw [dimensionSubgroup_one]; trivial⟩

/-- Non-instance: the class of `cyclicGen` in `D_1(ℤ) / D_2(ℤ)` is not trivial. -/
theorem dimensionQuotient_generator_ne_one :
    (QuotientGroup.mk cyclicGen₁ : DimensionQuotient ℤ CyclicZ 1) ≠ 1 := by
  rw [Ne, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  exact generator_not_mem_dimensionSeries_two

/-- Non-instance: `D(ℤ)` has a nonzero element in degree `1`, the class of `cyclicGen`. -/
theorem dimensionGraded_degree_one_ne_zero :
    (DirectSum.of (fun n : ℕ+ => Additive (DimensionQuotient ℤ CyclicZ n)) 1
      (Additive.ofMul (QuotientGroup.mk cyclicGen₁)) : DimensionGraded ℤ CyclicZ) ≠ 0 :=
  fun h => dimensionQuotient_generator_ne_one <| ofMul_eq_zero.1 <|
    DirectSum.of_injective (β := fun n : ℕ+ => Additive (DimensionQuotient ℤ CyclicZ n)) 1
      (h.trans (map_zero _).symm)

/-- The degree-one class in `D(G, R)` of an element of `G = D_1(G, R)`. -/
def DimensionGraded.ofDegreeOne (R : Type*) [CommRing R] {G : Type*} [Group G] (g : G) :
    DimensionGraded R G :=
  DirectSum.of (fun n : ℕ+ => Additive (DimensionQuotient R G n)) 1
    (Additive.ofMul (QuotientGroup.mk ⟨g, by rw [PNat.one_coe, dimensionSubgroup_one]; trivial⟩))

/-- The representation `x ↦ 1 + E₀₁`, `y ↦ 1 + E₁₂` of `F(x, y)`. -/
private def freeTri : FreeGroup (Fin 2) →* unitri := FreeGroup.lift ![unitX, unitY]

/-- Non-instance: in `D(F(x, y))` the bracket of the degree-one classes of `x` and `y` is nonzero
(in degree two): the commutator `xyx⁻¹y⁻¹` is not in `D_3(F)`. -/
theorem dimensionGraded_bracket_free_ne_zero :
    ⁅DimensionGraded.ofDegreeOne ℤ (FreeGroup.of (0 : Fin 2)),
      DimensionGraded.ofDegreeOne ℤ (FreeGroup.of (1 : Fin 2))⁆ ≠ 0 := by
  intro h
  simp only [Bracket.bracket, DimensionGraded.bracket, DimensionGraded.ofDegreeOne,
    DirectSum.toAddMonoid_of, AddMonoidHom.flip_apply, AddMonoidHom.coe_comp,
    Function.comp_apply, AddMonoidHom.compHom_apply_apply] at h
  have h1 := DirectSum.of_injective
    (β := fun n : ℕ+ => Additive (DimensionQuotient ℤ (FreeGroup (Fin 2)) n)) _
      (h.trans (map_zero _).symm)
  change (QuotientGroup.mk _ : DimensionQuotient ℤ (FreeGroup (Fin 2)) (1 + 1 : ℕ+)) = 1 at h1
  rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf, mem_dimensionSubgroup] at h1
  have h3 : MonoidAlgebra.of ℤ (FreeGroup (Fin 2)) (FreeGroup.of 0 * FreeGroup.of 1 *
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹) - 1 ∈
        MonoidAlgebra.augmentationIdeal ℤ (FreeGroup (Fin 2)) ^ 3 := h1
  have h2 := congrFun (congrFun (triHom_cube freeTri h3) 0) 2
  simp [triHom, freeTri, unitX, unitY, Units.inv_mk] at h2

/-- Agreement: for an abelian group every bracket in `D(G, R)` vanishes (commutators are `1`). -/
theorem dimensionGraded_bracket_eq_zero_of_comm (R : Type*) [CommRing R] (G : Type*)
    [CommGroup G] (a b : DimensionGraded R G) : ⁅a, b⁆ = 0 := by
  change DimensionGraded.bracket R G a b = 0
  induction a using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, AddMonoidHom.add_apply, hx, hy, add_zero]
  | of p x =>
    induction b using DirectSum.induction_on with
    | zero => simp
    | add y z hy hz => rw [map_add, hy, hz, add_zero]
    | of q y =>
      simp only [DimensionGraded.bracket, DirectSum.toAddMonoid_of, AddMonoidHom.flip_apply,
        AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.compHom_apply_apply]
      induction x using Additive.rec with | _ x => ?_
      induction y using Additive.rec with | _ y => ?_
      induction x using QuotientGroup.induction_on with | H g => ?_
      induction y using QuotientGroup.induction_on with | H h => ?_
      convert map_zero (DirectSum.of (fun n : ℕ+ => Additive (DimensionQuotient R G n)) (p + q))
      change (QuotientGroup.mk _ : DimensionQuotient R G (p + q : ℕ+)) = 1
      rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
      show (g : G) * h * (g : G)⁻¹ * (h : G)⁻¹ ∈ _
      rw [mul_right_comm (g : G) h, mul_inv_cancel, one_mul, mul_inv_cancel]
      exact one_mem _

/-- Agreement: `IsLyndon w` is the source's definition — `w` is a nonempty word, the necklace of
`w` is aperiodic (no nontrivial rotation of `w` equals `w`), and `w` is the lexicographically
smallest of its cyclic shifts.
Catalogue: qt-def-lyndon-word. -/
theorem isLyndon_iff_aperiodic_least_rotation_agreement {α : Type*} [LinearOrder α]
    (w : FreeMonoid α) :
    w.IsLyndon ↔ w.toList ≠ [] ∧ ∀ i < w.toList.length, 0 < i →
      w.toList.rotate i ≠ w.toList ∧ ¬ List.Lex (· < ·) (w.toList.rotate i) w.toList := by
  have key : ∀ l r : List α,
      List.Lex (· < ·) l r ↔ r ≠ l ∧ ¬ List.Lex (· < ·) r l := by
    intro l r
    constructor
    · intro h
      refine ⟨fun e => ?_, fun h' => asymm h h'⟩
      subst e
      exact irrefl _ h
    · rintro ⟨hne, hn⟩
      rcases trichotomous_of (List.Lex (· < ·)) l r with h | h | h
      · exact h
      · exact absurd h.symm hne
      · exact absurd h hn
  unfold FreeMonoid.IsLyndon
  exact and_congr_right fun _ => forall₂_congr fun _ _ => imp_congr_right fun _ => key _ _

/-- Agreement: the aperiodic necklace with one bead `1` and two beads `2` gives the
Lyndon word `x₁x₂x₂`; its other rotations and the periodic word `x₁x₂x₁x₂` are not Lyndon.
Catalogue: qt-def-lyndon-word. -/
theorem isLyndon_test_agreement :
    (FreeMonoid.ofList [(0 : Fin 2), 1, 1]).IsLyndon ∧
      ¬ (FreeMonoid.ofList [(1 : Fin 2), 1, 0]).IsLyndon ∧
      ¬ (FreeMonoid.ofList [(1 : Fin 2), 0, 1]).IsLyndon ∧
      ¬ (FreeMonoid.ofList [(0 : Fin 2), 1, 0, 1]).IsLyndon := by
  decide

/-- Agreement: the Lyndon basis follows the source's recursive rule — `x₁x₂ ↦ ⁅x₁, x₂⁆` in degree
two, and in higher degree `w = uv` with `v` the lexicographically smallest proper suffix:
`x₁x₁x₂ = x₁ · x₁x₂`, `x₁x₂x₂ = x₁x₂ · x₂`, `x₁x₂x₁x₂x₂ = x₁x₂ · x₁x₂x₂`.
Catalogue: qt-con-lyndon-basis. -/
theorem lyndonBasis_agreement :
    FreeMonoid.lyndonBasis ℤ ⟨FreeMonoid.ofList [(0 : Fin 2), 1], by decide⟩ =
        ⁅FreeLieAlgebra.of ℤ (0 : Fin 2), FreeLieAlgebra.of ℤ (1 : Fin 2)⁆ ∧
      FreeMonoid.lyndonBasis ℤ ⟨FreeMonoid.ofList [(0 : Fin 2), 0, 1], by decide⟩ =
        ⁅FreeLieAlgebra.of ℤ (0 : Fin 2),
          ⁅FreeLieAlgebra.of ℤ (0 : Fin 2), FreeLieAlgebra.of ℤ (1 : Fin 2)⁆⁆ ∧
      FreeMonoid.lyndonBasis ℤ ⟨FreeMonoid.ofList [(0 : Fin 2), 1, 1], by decide⟩ =
        ⁅⁅FreeLieAlgebra.of ℤ (0 : Fin 2), FreeLieAlgebra.of ℤ (1 : Fin 2)⁆,
          FreeLieAlgebra.of ℤ (1 : Fin 2)⁆ ∧
      FreeMonoid.lyndonBasis ℤ ⟨FreeMonoid.ofList [(0 : Fin 2), 1, 0, 1, 1], by decide⟩ =
        ⁅⁅FreeLieAlgebra.of ℤ (0 : Fin 2), FreeLieAlgebra.of ℤ (1 : Fin 2)⁆,
          ⁅⁅FreeLieAlgebra.of ℤ (0 : Fin 2), FreeLieAlgebra.of ℤ (1 : Fin 2)⁆,
            FreeLieAlgebra.of ℤ (1 : Fin 2)⁆⁆ :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `g - 1` lies in the augmentation ideal. -/
private theorem of_sub_one_mem {R : Type*} [CommRing R] {G : Type*} [Group G] (g : G) :
    MonoidAlgebra.of R G g - 1 ∈ MonoidAlgebra.augmentationIdeal R G := by
  rw [RingHom.mem_ker, map_sub, MonoidAlgebra.lift_of, map_one, MonoidHom.one_apply, sub_self]

/-- The augmentation ideal of `R[G]` is the left ideal generated by the elements `g - 1` with
`g ∈ G`: a test of `MonoidAlgebra.augmentationIdeal`.
Catalogue: nt-def-augmentation-ideal. -/
theorem augmentationIdeal_eq_span (R G : Type*) [CommRing R] [Group G] :
    MonoidAlgebra.augmentationIdeal R G =
      Ideal.span (Set.range fun g : G => MonoidAlgebra.of R G g - 1) := by
  refine le_antisymm (fun x hx => ?_) (Ideal.span_le.2 ?_)
  · have key : ∀ y : MonoidAlgebra R G,
        y - MonoidAlgebra.single 1 (MonoidAlgebra.lift R R G 1 y) ∈
          Ideal.span (Set.range fun g : G => MonoidAlgebra.of R G g - 1) := by
      intro y
      induction y using MonoidAlgebra.induction_linear with
      | zero => rw [map_zero, MonoidAlgebra.single_zero, sub_zero]; exact zero_mem _
      | add a b ha hb =>
        rw [map_add, MonoidAlgebra.single_add, add_sub_add_comm]; exact add_mem ha hb
      | single g r =>
        rw [MonoidAlgebra.lift_single, MonoidHom.one_apply, smul_eq_mul, mul_one,
          show MonoidAlgebra.single g r - MonoidAlgebra.single 1 r =
            MonoidAlgebra.single 1 r * (MonoidAlgebra.of R G g - 1) by
          rw [mul_sub, mul_one, MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, one_mul,
            mul_one]]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨g, rfl⟩)
    have h := key x
    rwa [RingHom.mem_ker.1 hx, MonoidAlgebra.single_zero, sub_zero] at h
  · rintro _ ⟨g, rfl⟩
    exact of_sub_one_mem g

section FreeValues

local notation "F" => FreeGroup (Fin 2)
local notation "x" => (FreeGroup.of 0 : FreeGroup (Fin 2))
local notation "y" => (FreeGroup.of 1 : FreeGroup (Fin 2))
local notation "o" => MonoidAlgebra.of ℤ (FreeGroup (Fin 2))
local notation "J" => MonoidAlgebra.augmentationIdeal ℤ (FreeGroup (Fin 2))

/-- Value: in `D(F(x, y))` the bracket of the degree-one classes of `x` and `y`, in this order, is
the degree-two class of the commutator `xyx⁻¹y⁻¹`.
Catalogue: qt-con-associated-graded-lie-ring-of-a-filtered-group. -/
theorem bracket_x_y_value
    (hx : x ∈ dimensionSubgroup ℤ F _) (hy : y ∈ dimensionSubgroup ℤ F _)
    (hc : x * y * x⁻¹ * y⁻¹ ∈ dimensionSubgroup ℤ F _) :
    ⁅(DirectSum.of _ 1 (Additive.ofMul (QuotientGroup.mk ⟨x, hx⟩)) : DimensionGraded ℤ F),
      (DirectSum.of _ 1 (Additive.ofMul (QuotientGroup.mk ⟨y, hy⟩)) : DimensionGraded ℤ F)⁆
      = (DirectSum.of _ (1 + 1) (Additive.ofMul (QuotientGroup.mk ⟨x * y * x⁻¹ * y⁻¹, hc⟩)) :
          DimensionGraded ℤ F) := by
  simp only [Bracket.bracket, DimensionGraded.bracket, DirectSum.toAddMonoid_of,
    AddMonoidHom.flip_apply, AddMonoidHom.coe_comp, Function.comp_apply,
    AddMonoidHom.compHom_apply_apply]
  rfl

end FreeValues

section CommutatorBracket

variable {R : Type*} [CommRing R] {G : Type*} [Group G]

/-- `J^a J^b ⊆ J^c` for `c ≤ a + b`. -/
private theorem mul_mem_pow {a b c : ℕ} {u v : MonoidAlgebra R G}
    (hu : u ∈ MonoidAlgebra.augmentationIdeal R G ^ a)
    (hv : v ∈ MonoidAlgebra.augmentationIdeal R G ^ b) (h : c ≤ a + b) :
    u * v ∈ MonoidAlgebra.augmentationIdeal R G ^ c :=
  Ideal.pow_le_pow_right h (Ideal.IsTwoSided.pow_add
    (I := MonoidAlgebra.augmentationIdeal R G) a b ▸ Ideal.mul_mem_mul hu hv)

/-- `w - 1 ∈ J = J^1` for every `w ∈ G`. -/
private theorem of_sub_one_mem_pow_one (w : G) :
    MonoidAlgebra.of R G w - 1 ∈ MonoidAlgebra.augmentationIdeal R G ^ 1 := by
  rw [Submodule.pow_one]; exact of_sub_one_mem w

/-- With `E = (g-1)(h-1) - (h-1)(g-1)` and `w = g⁻¹h⁻¹` in `R[G]`,
`ghg⁻¹h⁻¹ - 1 = E w` and `g⁻¹h⁻¹gh - 1 = w E`. -/
private theorem commutators_sub_one (g h : G) :
    MonoidAlgebra.of R G (g * h * g⁻¹ * h⁻¹) - 1 =
        ((MonoidAlgebra.of R G g - 1) * (MonoidAlgebra.of R G h - 1) -
          (MonoidAlgebra.of R G h - 1) * (MonoidAlgebra.of R G g - 1)) *
          MonoidAlgebra.of R G (g⁻¹ * h⁻¹) ∧
      MonoidAlgebra.of R G (g⁻¹ * h⁻¹ * g * h) - 1 =
        MonoidAlgebra.of R G (g⁻¹ * h⁻¹) *
          ((MonoidAlgebra.of R G g - 1) * (MonoidAlgebra.of R G h - 1) -
            (MonoidAlgebra.of R G h - 1) * (MonoidAlgebra.of R G g - 1)) := by
  have hba : MonoidAlgebra.of R G h * MonoidAlgebra.of R G g *
      MonoidAlgebra.of R G (g⁻¹ * h⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, show h * g * (g⁻¹ * h⁻¹) = 1 by group, map_one]
  have hwba : MonoidAlgebra.of R G (g⁻¹ * h⁻¹) * MonoidAlgebra.of R G h *
      MonoidAlgebra.of R G g = 1 := by
    rw [← map_mul, ← map_mul, show g⁻¹ * h⁻¹ * h * g = 1 by group, map_one]
  constructor
  · rw [show g * h * g⁻¹ * h⁻¹ = g * h * (g⁻¹ * h⁻¹) by group, map_mul, map_mul,
      show ∀ a b w : MonoidAlgebra R G, a * b * w - 1 =
        ((a - 1) * (b - 1) - (b - 1) * (a - 1)) * w + (b * a * w - 1) by
      intros; noncomm_ring, hba, sub_self, add_zero]
  · rw [map_mul, map_mul, show ∀ a b w : MonoidAlgebra R G, w * a * b - 1 =
        w * ((a - 1) * (b - 1) - (b - 1) * (a - 1)) + (w * b * a - 1) by
      intros; noncomm_ring, hwba, sub_self, add_zero]

/-- For `g ∈ D_p(G, R)`, `h ∈ D_q(G, R)`, `(g-1)(h-1) - (h-1)(g-1) ∈ J^{p+q}`. -/
private theorem lieCommutator_mem {p q : ℕ} {g h : G} (hg : g ∈ dimensionSubgroup R G p)
    (hh : h ∈ dimensionSubgroup R G q) :
    (MonoidAlgebra.of R G g - 1) * (MonoidAlgebra.of R G h - 1) -
        (MonoidAlgebra.of R G h - 1) * (MonoidAlgebra.of R G g - 1) ∈
      MonoidAlgebra.augmentationIdeal R G ^ (p + q) :=
  sub_mem (mul_mem_pow hg hh le_rfl) (mul_mem_pow hh hg (Nat.add_comm p q).le)

/-- Value: the printed commutator. The `(p, q)`-component of the bracket sends the classes of
`g ∈ D_p(G, R)` and `h ∈ D_q(G, R)` to the class of `[g, h] = g⁻¹h⁻¹gh` in
`D_{p+q}(G, R) / D_{p+q+1}(G, R)`, although it is built from `ghg⁻¹h⁻¹`: the two commutators
differ by an element of `D_{p+q+1}(G, R)`. -/
theorem dimensionQuotient_bracket_mk_mk_printed (p q : ℕ+) {g h : G}
    (hg : g ∈ dimensionSubgroup R G p) (hh : h ∈ dimensionSubgroup R G q)
    (hc : g⁻¹ * h⁻¹ * g * h ∈ dimensionSubgroup R G (p + q : ℕ+)) :
    DimensionQuotient.bracket R G p q (Additive.ofMul (QuotientGroup.mk ⟨g, hg⟩))
        (Additive.ofMul (QuotientGroup.mk ⟨h, hh⟩)) =
      Additive.ofMul (QuotientGroup.mk ⟨g⁻¹ * h⁻¹ * g * h, hc⟩) := by
  refine congrArg Additive.ofMul ?_
  change (QuotientGroup.mk ⟨g * h * g⁻¹ * h⁻¹, _⟩ : DimensionQuotient R G (p + q : ℕ+)) = _
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, mem_dimensionSubgroup]
  show MonoidAlgebra.of R G ((g * h * g⁻¹ * h⁻¹)⁻¹ * (g⁻¹ * h⁻¹ * g * h)) - 1 ∈ _
  rw [show MonoidAlgebra.of R G ((g * h * g⁻¹ * h⁻¹)⁻¹ * (g⁻¹ * h⁻¹ * g * h)) - 1 =
      MonoidAlgebra.of R G (g * h * g⁻¹ * h⁻¹)⁻¹ *
        ((MonoidAlgebra.of R G (g⁻¹ * h⁻¹ * g * h) - 1) -
          (MonoidAlgebra.of R G (g * h * g⁻¹ * h⁻¹) - 1)) by
      rw [sub_sub_sub_cancel_right, mul_sub, ← map_mul, ← map_mul, inv_mul_cancel, map_one],
    (commutators_sub_one g h).1, (commutators_sub_one g h).2, PNat.add_coe,
    show ∀ e w : MonoidAlgebra R G, w * e - e * w = (w - 1) * e - e * (w - 1) by
      intros; noncomm_ring]
  exact Ideal.mul_mem_left _ _ (sub_mem
    (mul_mem_pow (of_sub_one_mem_pow_one _) (lieCommutator_mem hg hh) (Nat.add_comm _ _).le)
    (mul_mem_pow (lieCommutator_mem hg hh) (of_sub_one_mem_pow_one _) le_rfl))

/-- Degenerate: for a commutative group every component of the bracket vanishes, because every
commutator is `1`. -/
theorem dimensionQuotient_bracket_eq_zero_of_comm (R : Type*) [CommRing R] (G : Type*)
    [CommGroup G] (p q : ℕ+) (a : Additive (DimensionQuotient R G p))
    (b : Additive (DimensionQuotient R G q)) : DimensionQuotient.bracket R G p q a b = 0 := by
  induction a using Additive.rec with | _ a => ?_
  induction b using Additive.rec with | _ b => ?_
  induction a using QuotientGroup.induction_on with | H g => ?_
  induction b using QuotientGroup.induction_on with | H h => ?_
  change (QuotientGroup.mk _ : DimensionQuotient R G (p + q : ℕ+)) = 1
  rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  show (g : G) * h * (g : G)⁻¹ * (h : G)⁻¹ ∈ _
  rw [mul_right_comm (g : G) h, mul_inv_cancel, one_mul, mul_inv_cancel]
  exact one_mem _

/-- Example: in the free group `F(x, y)` over `ℤ`, the generators lie in `D_1` and the
`(1, 1)`-component of the bracket does not kill the pair of their classes: the commutator of
`x` and `y` is not in `D_3(F)`. -/
theorem dimensionQuotient_bracket_free_ne_zero :
    ∃ (hx : (FreeGroup.of 0 : FreeGroup (Fin 2)) ∈
          dimensionSubgroup ℤ (FreeGroup (Fin 2)) (1 : ℕ+))
      (hy : (FreeGroup.of 1 : FreeGroup (Fin 2)) ∈
          dimensionSubgroup ℤ (FreeGroup (Fin 2)) (1 : ℕ+)),
      DimensionQuotient.bracket ℤ (FreeGroup (Fin 2)) 1 1
          (Additive.ofMul (QuotientGroup.mk ⟨FreeGroup.of 0, hx⟩))
          (Additive.ofMul (QuotientGroup.mk ⟨FreeGroup.of 1, hy⟩)) ≠ 0 := by
  have hg : ∀ g : FreeGroup (Fin 2), g ∈ dimensionSubgroup ℤ (FreeGroup (Fin 2)) (1 : ℕ+) :=
    fun g => by rw [PNat.one_coe, dimensionSubgroup_one]; trivial
  refine ⟨hg _, hg _, fun h => ?_⟩
  change (QuotientGroup.mk _ : DimensionQuotient ℤ (FreeGroup (Fin 2)) (1 + 1 : ℕ+)) = 1 at h
  rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf, mem_dimensionSubgroup] at h
  have h3 : MonoidAlgebra.of ℤ (FreeGroup (Fin 2)) (FreeGroup.of 0 * FreeGroup.of 1 *
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹) - 1 ∈
        MonoidAlgebra.augmentationIdeal ℤ (FreeGroup (Fin 2)) ^ 3 := h
  have h2 := congrFun (congrFun (triHom_cube freeTri h3) 0) 2
  simp [triHom, freeTri, unitX, unitY, Units.inv_mk] at h2

/-- Characterisation: on homogeneous elements the bracket of `D(G, R)` is its `(p, q)`-component,
placed in degree `p + q`. -/
theorem dimensionGraded_bracket_of_of (p q : ℕ+) (a : Additive (DimensionQuotient R G p))
    (b : Additive (DimensionQuotient R G q)) :
    DimensionGraded.bracket R G
        (DirectSum.of (fun n : ℕ+ => Additive (DimensionQuotient R G n)) p a)
        (DirectSum.of (fun n : ℕ+ => Additive (DimensionQuotient R G n)) q b) =
      DirectSum.of (fun n : ℕ+ => Additive (DimensionQuotient R G n)) (p + q)
        (DimensionQuotient.bracket R G p q a b) := by
  rw [DimensionGraded.bracket, DirectSum.toAddMonoid_of, AddMonoidHom.flip_apply,
    DirectSum.toAddMonoid_of]
  rfl

/-- Value: the source's rule for `R = ℤ`. In `D(G)` the bracket of the class of `g ∈ D_p(G)` in
degree `p` with the class of `h ∈ D_q(G)` in degree `q` is the class of the printed commutator
`[g, h] = g⁻¹h⁻¹gh` in degree `p + q`. -/
theorem dimensionGraded_bracket_of_mk_of_mk_printed (p q : ℕ+) {g h : G}
    (hg : g ∈ dimensionSubgroup ℤ G p) (hh : h ∈ dimensionSubgroup ℤ G q)
    (hc : g⁻¹ * h⁻¹ * g * h ∈ dimensionSubgroup ℤ G (p + q : ℕ+)) :
    DimensionGraded.bracket ℤ G
        (DirectSum.of (fun n : ℕ+ => Additive (DimensionQuotient ℤ G n)) p
          (Additive.ofMul (QuotientGroup.mk ⟨g, hg⟩)))
        (DirectSum.of (fun n : ℕ+ => Additive (DimensionQuotient ℤ G n)) q
          (Additive.ofMul (QuotientGroup.mk ⟨h, hh⟩))) =
      DirectSum.of (fun n : ℕ+ => Additive (DimensionQuotient ℤ G n)) (p + q)
        (Additive.ofMul (QuotientGroup.mk ⟨g⁻¹ * h⁻¹ * g * h, hc⟩)) := by
  rw [dimensionGraded_bracket_of_of, dimensionQuotient_bracket_mk_mk_printed p q hg hh hc]

/-- Property: the series is compatible with commutators, `[D_p, D_q] ⊆ D_{p+q}`, for the
printed commutator `g⁻¹h⁻¹gh`. -/
theorem printedCommutator_mem_dimensionSubgroup {p q : ℕ} {g h : G}
    (hg : g ∈ dimensionSubgroup R G p) (hh : h ∈ dimensionSubgroup R G q) :
    g⁻¹ * h⁻¹ * g * h ∈ dimensionSubgroup R G (p + q) := by
  rw [mem_dimensionSubgroup, (commutators_sub_one g h).2]
  exact Ideal.mul_mem_left _ _ (lieCommutator_mem hg hh)

/-- Value, nothing assumed on the commutator: for `g ∈ D_p(G, R)` and `h ∈ D_q(G, R)` the
printed commutator `g⁻¹h⁻¹gh` lies in `D_{p+q}(G, R)`, and the `(p, q)`-component of the bracket
sends the classes of `g` and `h` to its class. -/
theorem dimensionQuotient_bracket_mk_mk (p q : ℕ+) {g h : G}
    (hg : g ∈ dimensionSubgroup R G p) (hh : h ∈ dimensionSubgroup R G q) :
    ∃ hc : g⁻¹ * h⁻¹ * g * h ∈ dimensionSubgroup R G (p + q : ℕ+),
      DimensionQuotient.bracket R G p q (Additive.ofMul (QuotientGroup.mk ⟨g, hg⟩))
          (Additive.ofMul (QuotientGroup.mk ⟨h, hh⟩)) =
        Additive.ofMul (QuotientGroup.mk ⟨g⁻¹ * h⁻¹ * g * h, hc⟩) :=
  ⟨by rw [PNat.add_coe]; exact printedCommutator_mem_dimensionSubgroup hg hh,
    dimensionQuotient_bracket_mk_mk_printed p q hg hh _⟩

/-- Characterisation (`D_1 = G`): the `(1, 1)`-component of the bracket is defined on the
classes of all pairs of elements of the group. Every `g` and `h` in `G` lie in `D_1(G, R)`,
their printed commutator lies in `D_2(G, R)`, and the bracket of their classes is its class. -/
theorem dimensionQuotient_bracket_one_one_mk_mk (g h : G) :
    ∃ (hg : g ∈ dimensionSubgroup R G (1 : ℕ+)) (hh : h ∈ dimensionSubgroup R G (1 : ℕ+))
      (hc : g⁻¹ * h⁻¹ * g * h ∈ dimensionSubgroup R G (1 + 1 : ℕ+)),
      DimensionQuotient.bracket R G 1 1 (Additive.ofMul (QuotientGroup.mk ⟨g, hg⟩))
          (Additive.ofMul (QuotientGroup.mk ⟨h, hh⟩)) =
        Additive.ofMul (QuotientGroup.mk ⟨g⁻¹ * h⁻¹ * g * h, hc⟩) := by
  have hG : ∀ x : G, x ∈ dimensionSubgroup R G (1 : ℕ+) := fun x => by
    rw [PNat.one_coe, dimensionSubgroup_one]; trivial
  obtain ⟨hc, h1⟩ := dimensionQuotient_bracket_mk_mk (1 : ℕ+) 1 (hG g) (hG h)
  exact ⟨hG g, hG h, hc, h1⟩

/-- Characterisation (the series is descending, and the quotient kills exactly the next term):
an element `g` of `D_{p+1}(G, R)` lies in `D_p(G, R)`, and the `(p, q)`-component of the bracket
kills its class, whatever the second argument. (For `x ∈ D_1 ∖ D_2` of the free group the class
is not killed: `dimensionQuotient_bracket_free_ne_zero`.) -/
theorem dimensionQuotient_bracket_mk_eq_zero_of_mem_succ (p q : ℕ+) {g : G}
    (hg : g ∈ dimensionSubgroup R G (p + 1)) (b : Additive (DimensionQuotient R G q)) :
    ∃ hg' : g ∈ dimensionSubgroup R G p,
      DimensionQuotient.bracket R G p q (Additive.ofMul (QuotientGroup.mk ⟨g, hg'⟩)) b = 0 := by
  have hg' : g ∈ dimensionSubgroup R G p := Ideal.pow_le_pow_right (Nat.le_succ _) hg
  refine ⟨hg', ?_⟩
  have h1 : (QuotientGroup.mk ⟨g, hg'⟩ : DimensionQuotient R G p) = 1 :=
    (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_subgroupOf.2 hg)
  rw [h1, ofMul_one, map_zero, AddMonoidHom.zero_apply]

/-- Value, nothing assumed on the commutator, for every ring of coefficients: in `D(G, R)` the
bracket of the class of `g ∈ D_p(G, R)` in degree `p` with the class of `h ∈ D_q(G, R)` in
degree `q` is the class in degree `p + q` of the printed commutator, which lies in
`D_{p+q}(G, R)`. -/
theorem dimensionGraded_bracket_of_mk_of_mk (p q : ℕ+) {g h : G}
    (hg : g ∈ dimensionSubgroup R G p) (hh : h ∈ dimensionSubgroup R G q) :
    ∃ hc : g⁻¹ * h⁻¹ * g * h ∈ dimensionSubgroup R G (p + q : ℕ+),
      DimensionGraded.bracket R G
          (DirectSum.of (fun n : ℕ+ => Additive (DimensionQuotient R G n)) p
            (Additive.ofMul (QuotientGroup.mk ⟨g, hg⟩)))
          (DirectSum.of (fun n : ℕ+ => Additive (DimensionQuotient R G n)) q
            (Additive.ofMul (QuotientGroup.mk ⟨h, hh⟩))) =
        DirectSum.of (fun n : ℕ+ => Additive (DimensionQuotient R G n)) (p + q)
          (Additive.ofMul (QuotientGroup.mk ⟨g⁻¹ * h⁻¹ * g * h, hc⟩)) := by
  obtain ⟨hc, h1⟩ := dimensionQuotient_bracket_mk_mk p q hg hh
  exact ⟨hc, by rw [dimensionGraded_bracket_of_of, h1]⟩

/-- Characterisation (`D_1 = G`): the degree-one part of `D(G, R)` receives every element of the
group. For all `g` and `h` in `G`, both lie in `D_1(G, R)` and the bracket of their classes in
degree one is the class in degree two of the printed commutator. -/
theorem dimensionGraded_bracket_degree_one (g h : G) :
    ∃ (hg : g ∈ dimensionSubgroup R G (1 : ℕ+)) (hh : h ∈ dimensionSubgroup R G (1 : ℕ+))
      (hc : g⁻¹ * h⁻¹ * g * h ∈ dimensionSubgroup R G (1 + 1 : ℕ+)),
      DimensionGraded.bracket R G
          (DirectSum.of (fun n : ℕ+ => Additive (DimensionQuotient R G n)) 1
            (Additive.ofMul (QuotientGroup.mk ⟨g, hg⟩)))
          (DirectSum.of (fun n : ℕ+ => Additive (DimensionQuotient R G n)) 1
            (Additive.ofMul (QuotientGroup.mk ⟨h, hh⟩))) =
        DirectSum.of (fun n : ℕ+ => Additive (DimensionQuotient R G n)) (1 + 1)
          (Additive.ofMul (QuotientGroup.mk ⟨g⁻¹ * h⁻¹ * g * h, hc⟩)) := by
  have hG : ∀ x : G, x ∈ dimensionSubgroup R G (1 : ℕ+) := fun x => by
    rw [PNat.one_coe, dimensionSubgroup_one]; trivial
  obtain ⟨hc, h1⟩ := dimensionGraded_bracket_of_mk_of_mk (1 : ℕ+) 1 (hG g) (hG h)
  exact ⟨hG g, hG h, hc, h1⟩

/-- Characterisation (the series is descending, and degree `p` is `D_p` modulo the next term):
an element `g` of `D_{p+1}(G, R)` lies in `D_p(G, R)`, and its class in degree `p` of `D(G, R)`
brackets to zero with every element. -/
theorem dimensionGraded_bracket_of_mk_eq_zero_of_mem_succ (p : ℕ+) {g : G}
    (hg : g ∈ dimensionSubgroup R G (p + 1)) (b : DimensionGraded R G) :
    ∃ hg' : g ∈ dimensionSubgroup R G p,
      DimensionGraded.bracket R G
        (DirectSum.of (fun n : ℕ+ => Additive (DimensionQuotient R G n)) p
          (Additive.ofMul (QuotientGroup.mk ⟨g, hg'⟩))) b = 0 := by
  have hg' : g ∈ dimensionSubgroup R G p := Ideal.pow_le_pow_right (Nat.le_succ _) hg
  refine ⟨hg', ?_⟩
  have h1 : (QuotientGroup.mk ⟨g, hg'⟩ : DimensionQuotient R G p) = 1 :=
    (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_subgroupOf.2 hg)
  rw [h1, ofMul_one, map_zero, map_zero, AddMonoidHom.zero_apply]

/-- The class of `g` in degree `m` of `D(G, R)` does not depend on how the degree is
written. -/
private theorem of_mk_congr {m n : ℕ+} (hmn : m = n) {g : G}
    (hm : g ∈ dimensionSubgroup R G m) (hn : g ∈ dimensionSubgroup R G n) :
    DirectSum.of (fun k : ℕ+ => Additive (DimensionQuotient R G k)) m
        (Additive.ofMul (QuotientGroup.mk ⟨g, hm⟩)) =
      DirectSum.of (fun k : ℕ+ => Additive (DimensionQuotient R G k)) n
        (Additive.ofMul (QuotientGroup.mk ⟨g, hn⟩)) := by
  subst hmn; rfl

/-- Property: the bracket of `D(G, R)` is antisymmetric, since `[g, h] [h, g] = 1` in `G`. -/
theorem dimensionGraded_bracket_antisymm (a b : DimensionGraded R G) :
    DimensionGraded.bracket R G a b = -DimensionGraded.bracket R G b a := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, AddMonoidHom.add_apply, hx, hy, map_add, neg_add]
  | of p x =>
    induction b using DirectSum.induction_on with
    | zero => simp
    | add y z hy hz => rw [map_add, hy, hz, map_add, AddMonoidHom.add_apply, neg_add]
    | of q y =>
      induction x using Additive.rec with | _ x => ?_
      induction y using Additive.rec with | _ y => ?_
      induction x using QuotientGroup.induction_on with | H g => ?_
      induction y using QuotientGroup.induction_on with | H h => ?_
      obtain ⟨g, hg⟩ := g
      obtain ⟨h, hh⟩ := h
      rw [dimensionGraded_bracket_of_of, dimensionGraded_bracket_of_of, eq_neg_iff_add_eq_zero]
      have hc : g * h * g⁻¹ * h⁻¹ ∈ dimensionSubgroup R G (p + q : ℕ+) := by
        rw [mem_dimensionSubgroup, PNat.add_coe, (commutators_sub_one g h).1]
        exact Ideal.mul_mem_right _ _ (lieCommutator_mem hg hh)
      have hc' : h * g * h⁻¹ * g⁻¹ ∈ dimensionSubgroup R G (q + p : ℕ+) := by
        rw [mem_dimensionSubgroup, PNat.add_coe, (commutators_sub_one h g).1]
        exact Ideal.mul_mem_right _ _ (lieCommutator_mem hh hg)
      have hc'' : h * g * h⁻¹ * g⁻¹ ∈ dimensionSubgroup R G (p + q : ℕ+) := by
        rw [add_comm p q]; exact hc'
      change DirectSum.of (fun k : ℕ+ => Additive (DimensionQuotient R G k)) (p + q)
            (Additive.ofMul (QuotientGroup.mk ⟨g * h * g⁻¹ * h⁻¹, hc⟩)) +
          DirectSum.of (fun k : ℕ+ => Additive (DimensionQuotient R G k)) (q + p)
            (Additive.ofMul (QuotientGroup.mk ⟨h * g * h⁻¹ * g⁻¹, hc'⟩)) = 0
      rw [of_mk_congr (add_comm q p) hc' hc'', ← map_add, ← ofMul_mul, ← QuotientGroup.mk_mul,
        show (⟨g * h * g⁻¹ * h⁻¹, hc⟩ * ⟨h * g * h⁻¹ * g⁻¹, hc''⟩ :
          dimensionSubgroup R G (p + q : ℕ+)) = 1 from Subtype.ext (by
            show g * h * g⁻¹ * h⁻¹ * (h * g * h⁻¹ * g⁻¹) = 1
            group), QuotientGroup.mk_one, ofMul_one, map_zero]

/-- Property: the bracket of `D(G, R)` is alternating, `[a, a] = 0`. -/
theorem dimensionGraded_bracket_self (a : DimensionGraded R G) :
    DimensionGraded.bracket R G a a = 0 := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add, AddMonoidHom.add_apply, AddMonoidHom.add_apply, hx, hy,
      dimensionGraded_bracket_antisymm y x]
    abel
  | of p x =>
    induction x using Additive.rec with | _ x => ?_
    induction x using QuotientGroup.induction_on with | H g => ?_
    rw [dimensionGraded_bracket_of_of]
    convert map_zero (DirectSum.of (fun n : ℕ+ => Additive (DimensionQuotient R G n)) (p + p))
    change (QuotientGroup.mk _ : DimensionQuotient R G (p + p : ℕ+)) = 1
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    show (g : G) * g * (g : G)⁻¹ * (g : G)⁻¹ ∈ _
    rw [mul_inv_cancel_right, mul_inv_cancel]
    exact one_mem _

/-- For `g ∈ D_a(G, R)` and `h ∈ D_b(G, R)`, `ghg⁻¹h⁻¹ ∈ D_{a+b}(G, R)`. -/
private theorem commutator_mem {a b : ℕ} {g h : G} (hg : g ∈ dimensionSubgroup R G a)
    (hh : h ∈ dimensionSubgroup R G b) : g * h * g⁻¹ * h⁻¹ ∈ dimensionSubgroup R G (a + b) := by
  rw [mem_dimensionSubgroup, (commutators_sub_one g h).1]
  exact Ideal.mul_mem_right _ _ (lieCommutator_mem hg hh)

/-- For `g ∈ D_a(G, R)` and `h ∈ D_b(G, R)`,
`ghg⁻¹h⁻¹ - 1 ≡ (g-1)(h-1) - (h-1)(g-1)` modulo `J^{a+b+1}`. -/
private theorem commutator_sub_lie_mem {a b : ℕ} {g h : G} (hg : g ∈ dimensionSubgroup R G a)
    (hh : h ∈ dimensionSubgroup R G b) :
    MonoidAlgebra.of R G (g * h * g⁻¹ * h⁻¹) - 1 -
        ((MonoidAlgebra.of R G g - 1) * (MonoidAlgebra.of R G h - 1) -
          (MonoidAlgebra.of R G h - 1) * (MonoidAlgebra.of R G g - 1)) ∈
      MonoidAlgebra.augmentationIdeal R G ^ (a + b + 1) := by
  rw [(commutators_sub_one g h).1,
    show ∀ e w : MonoidAlgebra R G, e * w - e = e * (w - 1) by intros; noncomm_ring]
  exact mul_mem_pow (lieCommutator_mem hg hh) (of_sub_one_mem_pow_one _) le_rfl

/-- For `g ∈ D_a`, `h ∈ D_b`, `k ∈ D_c`, the iterated commutator `[g, [h, k]]` of the
group is congruent to the iterated ring commutator of `g - 1`, `h - 1`, `k - 1` modulo
`J^{a+b+c+1}`. -/
private theorem commutator_commutator_sub_lie_mem {a b c : ℕ} {g h k : G}
    (hg : g ∈ dimensionSubgroup R G a) (hh : h ∈ dimensionSubgroup R G b)
    (hk : k ∈ dimensionSubgroup R G c) :
    MonoidAlgebra.of R G (g * (h * k * h⁻¹ * k⁻¹) * g⁻¹ * (h * k * h⁻¹ * k⁻¹)⁻¹) - 1 -
        ((MonoidAlgebra.of R G g - 1) *
            ((MonoidAlgebra.of R G h - 1) * (MonoidAlgebra.of R G k - 1) -
              (MonoidAlgebra.of R G k - 1) * (MonoidAlgebra.of R G h - 1)) -
          ((MonoidAlgebra.of R G h - 1) * (MonoidAlgebra.of R G k - 1) -
              (MonoidAlgebra.of R G k - 1) * (MonoidAlgebra.of R G h - 1)) *
            (MonoidAlgebra.of R G g - 1)) ∈
      MonoidAlgebra.augmentationIdeal R G ^ (a + b + c + 1) := by
  have h1 := commutator_sub_lie_mem hg (commutator_mem hh hk)
  have h2 := commutator_sub_lie_mem hh hk
  have h3 := add_mem (Ideal.pow_le_pow_right (by omega : a + b + c + 1 ≤ a + (b + c) + 1) h1)
    (sub_mem (mul_mem_pow hg h2 (by omega : a + b + c + 1 ≤ a + (b + c + 1)))
      (mul_mem_pow h2 hg (by omega : a + b + c + 1 ≤ b + c + 1 + a)))
  convert h3 using 1
  noncomm_ring

/-- The Jacobi identity in the group, to first order. For `g ∈ D_a`, `h ∈ D_b`,
`k ∈ D_c` with `a, b, c ≥ 1`, the product `[g, [h, k]] [h, [k, g]] [k, [g, h]]` lies in
`D_{a+b+c+1}`, because the ring commutator satisfies the Jacobi identity. -/
private theorem jacobi_mem {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) {g h k : G}
    (hg : g ∈ dimensionSubgroup R G a) (hh : h ∈ dimensionSubgroup R G b)
    (hk : k ∈ dimensionSubgroup R G c) :
    g * (h * k * h⁻¹ * k⁻¹) * g⁻¹ * (h * k * h⁻¹ * k⁻¹)⁻¹ *
        (h * (k * g * k⁻¹ * g⁻¹) * h⁻¹ * (k * g * k⁻¹ * g⁻¹)⁻¹) *
        (k * (g * h * g⁻¹ * h⁻¹) * k⁻¹ * (g * h * g⁻¹ * h⁻¹)⁻¹) ∈
      dimensionSubgroup R G (a + b + c + 1) := by
  have m1 := commutator_mem hg (commutator_mem hh hk)
  have m2 := commutator_mem hh (commutator_mem hk hg)
  have m3 := commutator_mem hk (commutator_mem hg hh)
  have t1 := commutator_commutator_sub_lie_mem hg hh hk
  have t2 := commutator_commutator_sub_lie_mem hh hk hg
  have t3 := commutator_commutator_sub_lie_mem hk hg hh
  rw [mem_dimensionSubgroup] at m1 m2 m3 ⊢
  have key := add_mem (add_mem (add_mem t1
    (Ideal.pow_le_pow_right (by omega : a + b + c + 1 ≤ b + c + a + 1) t2))
    (Ideal.pow_le_pow_right (by omega : a + b + c + 1 ≤ c + a + b + 1) t3))
    (add_mem (add_mem (add_mem
      (mul_mem_pow m1 m2 (by omega : a + b + c + 1 ≤ a + (b + c) + (b + (c + a))))
      (mul_mem_pow m1 m3 (by omega : a + b + c + 1 ≤ a + (b + c) + (c + (a + b)))))
      (mul_mem_pow m2 m3 (by omega : a + b + c + 1 ≤ b + (c + a) + (c + (a + b)))))
      (mul_mem_pow (mul_mem_pow m1 m2 le_rfl) m3
        (by omega : a + b + c + 1 ≤ a + (b + c) + (b + (c + a)) + (c + (a + b)))))
  rw [map_mul, map_mul]
  convert key using 1
  noncomm_ring

/-- The bracket of `D(G, R)` on the classes of `g ∈ D_p` and `h ∈ D_q`, as the class of
`ghg⁻¹h⁻¹`. -/
private theorem bracket_of_mk_of_mk (p q : ℕ+) {g h : G} (hg : g ∈ dimensionSubgroup R G p)
    (hh : h ∈ dimensionSubgroup R G q)
    (hc : g * h * g⁻¹ * h⁻¹ ∈ dimensionSubgroup R G (p + q : ℕ+)) :
    DimensionGraded.bracket R G
        (DirectSum.of (fun n : ℕ+ => Additive (DimensionQuotient R G n)) p
          (Additive.ofMul (QuotientGroup.mk ⟨g, hg⟩)))
        (DirectSum.of (fun n : ℕ+ => Additive (DimensionQuotient R G n)) q
          (Additive.ofMul (QuotientGroup.mk ⟨h, hh⟩))) =
      DirectSum.of (fun n : ℕ+ => Additive (DimensionQuotient R G n)) (p + q)
        (Additive.ofMul (QuotientGroup.mk ⟨g * h * g⁻¹ * h⁻¹, hc⟩)) := by
  rw [dimensionGraded_bracket_of_of]
  rfl

/-- The Jacobi identity on homogeneous elements of `D(G, R)`. -/
private theorem jacobi_of_of_of (p q r : ℕ+) (x : Additive (DimensionQuotient R G p))
    (y : Additive (DimensionQuotient R G q)) (z : Additive (DimensionQuotient R G r)) :
    DimensionGraded.bracket R G (DirectSum.of _ p x)
          (DimensionGraded.bracket R G (DirectSum.of _ q y) (DirectSum.of _ r z)) +
        DimensionGraded.bracket R G (DirectSum.of _ q y)
          (DimensionGraded.bracket R G (DirectSum.of _ r z) (DirectSum.of _ p x)) +
        DimensionGraded.bracket R G (DirectSum.of _ r z)
          (DimensionGraded.bracket R G (DirectSum.of _ p x) (DirectSum.of _ q y)) = 0 := by
  induction x using Additive.rec with | _ x => ?_
  induction y using Additive.rec with | _ y => ?_
  induction z using Additive.rec with | _ z => ?_
  induction x using QuotientGroup.induction_on with | H g => ?_
  induction y using QuotientGroup.induction_on with | H h => ?_
  induction z using QuotientGroup.induction_on with | H k => ?_
  obtain ⟨g, hg⟩ := g
  obtain ⟨h, hh⟩ := h
  obtain ⟨k, hk⟩ := k
  have cm : ∀ (m n : ℕ+) {u v : G}, u ∈ dimensionSubgroup R G m → v ∈ dimensionSubgroup R G n →
      u * v * u⁻¹ * v⁻¹ ∈ dimensionSubgroup R G (m + n : ℕ+) := fun m n u v hu hv => by
    rw [PNat.add_coe]; exact commutator_mem hu hv
  have e2 : q + (r + p) = p + (q + r) := by rw [← add_assoc, add_comm]
  have e3 : r + (p + q) = p + (q + r) := by rw [add_comm, add_assoc]
  have m1 := cm p (q + r) hg (cm q r hh hk)
  have m2 := cm q (r + p) hh (cm r p hk hg)
  have m3 := cm r (p + q) hk (cm p q hg hh)
  rw [bracket_of_mk_of_mk q r hh hk (cm q r hh hk), bracket_of_mk_of_mk r p hk hg (cm r p hk hg),
    bracket_of_mk_of_mk p q hg hh (cm p q hg hh), bracket_of_mk_of_mk p (q + r) hg _ m1,
    bracket_of_mk_of_mk q (r + p) hh _ m2, bracket_of_mk_of_mk r (p + q) hk _ m3,
    of_mk_congr e2 m2 (e2 ▸ m2), of_mk_congr e3 m3 (e3 ▸ m3), ← map_add, ← map_add,
    ← ofMul_mul, ← ofMul_mul, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
  convert map_zero (DirectSum.of (fun n : ℕ+ => Additive (DimensionQuotient R G n)) (p + (q + r)))
  change (QuotientGroup.mk _ : DimensionQuotient R G (p + (q + r) : ℕ+)) = 1
  rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  have h := jacobi_mem p.pos q.pos r.pos hg hh hk
  rw [show (p : ℕ) + q + r + 1 = ((p + (q + r) : ℕ+) : ℕ) + 1 by
    simp only [PNat.add_coe]; omega] at h
  exact h

/-- Property: the bracket of `D(G, R)` satisfies the Jacobi identity. With
`dimensionGraded_bracket_self` this makes `D(G, R)` a Lie ring, as the source asserts. -/
theorem dimensionGraded_bracket_jacobi (a b c : DimensionGraded R G) :
    DimensionGraded.bracket R G a (DimensionGraded.bracket R G b c) +
        DimensionGraded.bracket R G b (DimensionGraded.bracket R G c a) +
        DimensionGraded.bracket R G c (DimensionGraded.bracket R G a b) = 0 := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy =>
    have key := congrArg₂ (· + ·) hx hy
    simp only [add_zero] at key
    rw [← key]
    simp only [map_add, AddMonoidHom.add_apply]
    abel
  | of p x =>
    induction b using DirectSum.induction_on with
    | zero => simp
    | add y z hy hz =>
      have key := congrArg₂ (· + ·) hy hz
      simp only [add_zero] at key
      rw [← key]
      simp only [map_add, AddMonoidHom.add_apply]
      abel
    | of q y =>
      induction c using DirectSum.induction_on with
      | zero => simp
      | add z w hz hw =>
        have key := congrArg₂ (· + ·) hz hw
        simp only [add_zero] at key
        rw [← key]
        simp only [map_add, AddMonoidHom.add_apply]
        abel
      | of r z => exact jacobi_of_of_of p q r x y z

/-- Agreement: the bracket notation `⁅a, b⁆` on `D(G, R)` is `DimensionGraded.bracket`, with the
two arguments in the same order. -/
theorem bracket_eq_dimensionGraded_bracket (a b : DimensionGraded R G) :
    ⁅a, b⁆ = DimensionGraded.bracket R G a b :=
  rfl

end CommutatorBracket

end
