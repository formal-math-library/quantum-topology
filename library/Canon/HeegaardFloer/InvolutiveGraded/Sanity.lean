/-
Tests for graded isomorphisms of involutive homology.
-/
import Canon.HeegaardFloer.InvolutiveGraded
import Canon.Lemmas.HeegaardFloer.HomogeneousClasses
import Canon.Lemmas.HeegaardFloer.Involutive.Cone
import Canon.Lemmas.HeegaardFloer.Involutive.Invariance
import Mathlib.Tactic

/-!
# Tests for graded isomorphisms of involutive homology

* Being isomorphic is an equivalence relation, and raising the integral grading by a number while
  lowering the shift by it gives an isomorphic graded module.
* On one generator with the identity, the shifts `0` and `1/2` give modules that are not
  isomorphic, although the modules without grading are equal.
* One generator with the identity and two generators with `x ↦ x + y` have graded `F[U]`-modules
  of involutive homology of the same ranks in the same degrees, and different actions of `Q`: the
  modules are not isomorphic.
* Multiplication by `Q` lowers the rational degree by one.
* Two generators with zero differential and the identity: with `U = 0` and with `U a = a'` the
  modules have the same parts in every degree and are not isomorphic.
* Adding a pair `b ↦ c` to the second of these gives another complex with the same graded module.
* One generator with the identity and three with an `ι` only homotopic to the identity are
  isomorphic: the homotopy puts the class in one degree because `Q` lowers degrees by one.
* For homogeneous `δ` and `ι` that commute with `U` the homology is the direct sum of its parts of
  rational degree, and being isomorphic is being so as graded modules over the ring
  `F[U, Q] / (Q²)`.
-/

namespace HeegaardFloer.InvolutiveGradedSanity

open scoped Polynomial
open Polynomial Involutive PolynomialHomology

variable {B B' B'' : Type*} {U δ ι : Module.End (ZMod 2) (B →₀ ZMod 2)}
  {U' δ' ι' : Module.End (ZMod 2) (B' →₀ ZMod 2)}
  {U'' δ'' ι'' : Module.End (ZMod 2) (B'' →₀ ZMod 2)}
  {gr : B → ℤ} {gr' : B' → ℤ} {gr'' : B'' → ℤ} {c c' c'' : ℚ}

/-- Property. Every graded involutive homology is isomorphic to itself. -/
theorem refl : AreGradedIsomorphic U δ gr c ι U δ gr c ι :=
  ⟨LinearEquiv.refl _ _, fun _ => rfl, fun _ _ => Iff.rfl⟩

/-- Property. Being isomorphic is symmetric. -/
theorem symm (h : AreGradedIsomorphic U δ gr c ι U' δ' gr' c' ι') :
    AreGradedIsomorphic U' δ' gr' c' ι' U δ gr c ι := by
  obtain ⟨φ, hQ, hd⟩ := h
  refine ⟨φ.symm, fun v => φ.injective ?_, fun q v => ?_⟩
  · rw [hQ, φ.apply_symm_apply, φ.apply_symm_apply]
  · rw [hd q (φ.symm v), φ.apply_symm_apply]

/-- Property. Being isomorphic is transitive. -/
theorem trans (h : AreGradedIsomorphic U δ gr c ι U' δ' gr' c' ι')
    (h' : AreGradedIsomorphic U' δ' gr' c' ι' U'' δ'' gr'' c'' ι'') :
    AreGradedIsomorphic U δ gr c ι U'' δ'' gr'' c'' ι'' := by
  obtain ⟨φ, hQ, hd⟩ := h
  obtain ⟨ψ, hQ', hd'⟩ := h'
  exact ⟨φ.trans ψ, fun v => by simp [hQ, hQ'], fun q v => (hd q v).trans (hd' q (φ v))⟩

/-- The part of one integral degree does not move when all degrees are raised by `m`. -/
theorem homologyPiece_add (m k : ℤ) :
    homologyPiece (coneU U) (differential δ ι) (grading fun b => gr b + m) (k + m) =
      homologyPiece (coneU U) (differential δ ι) (grading gr) k := by
  have : {b | grading (fun b => gr b + m) b = k + m} = {b : B ⊕ B | grading gr b = k} := by
    ext (b | b) <;> simp [grading] <;> omega
  simp only [homologyPiece, this]

/-- Link. Raising the integral grading by `m` and lowering the shift by `m` changes nothing. -/
theorem of_shift (U δ ι : Module.End (ZMod 2) (B →₀ ZMod 2)) (gr : B → ℤ) (c : ℚ) (m : ℤ) :
    AreGradedIsomorphic U δ gr c ι U δ (fun b => gr b + m) (c - m) ι := by
  refine ⟨LinearEquiv.refl _ _, fun _ => rfl, fun q v => ?_⟩
  have h : degreePiece U δ ι gr c q = degreePiece U δ ι (fun b => gr b + m) (c - m) q := by
    refine le_antisymm (iSup₂_le fun k hk => ?_) (iSup₂_le fun k hk => ?_)
    · rw [← homologyPiece_add m k]
      exact le_iSup₂ (f := fun k (_ : ((k : ℤ) : ℚ) + (c - m) = q) =>
        homologyPiece (coneU U) (differential δ ι) (grading fun b => gr b + m) k) (k + m)
        (by push_cast; linarith)
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + m := ⟨k - m, by ring⟩
      rw [homologyPiece_add m j]
      exact le_iSup₂ (f := fun k (_ : ((k : ℤ) : ℚ) + c = q) =>
        homologyPiece (coneU U) (differential δ ι) (grading gr) k) j
        (by push_cast at hk; linarith)
  rw [h]
  rfl

/-- In the complex of one generator with zero differential and the identity the differential of
the cone is zero. -/
theorem differential_one : differential (0 : Module.End (ZMod 2) (Fin 1 →₀ ZMod 2)) 1 = 0 := by
  refine Cone.lhom_ext (fun x => ?_) fun y => ?_
  · rw [Cone.differential_inclFirst, Module.End.one_apply, ← two_nsmul,
      ZModModule.char_nsmul_eq_zero 2]
    simp
  · simp [differential_inclSecond]

/-- The cone of an example with `U = 0` is one of modules. -/
theorem commute_zero {B : Type*} (ι : Module.End (ZMod 2) (B →₀ ZMod 2)) :
    Commute (coneU (0 : Module.End (ZMod 2) (B →₀ ZMod 2))) (differential 0 ι) :=
  Cone.commute (Commute.zero_left _) (Commute.zero_left _)

/-- Non-example. The rational shift counts: the shifts `0` and `1/2` give graded modules that are
not isomorphic. -/
theorem not_isomorphic_half :
    ¬ AreGradedIsomorphic (0 : Module.End (ZMod 2) (Fin 1 →₀ ZMod 2)) 0 0 0 1
      (0 : Module.End (ZMod 2) (Fin 1 →₀ ZMod 2)) 0 0 (1 / 2) 1 := by
  rintro ⟨φ, -, hd⟩
  have hz : differential (0 : Module.End (ZMod 2) (Fin 1 →₀ ZMod 2)) 1
      (inclFirst _ (Finsupp.single 0 1)) = 0 := by rw [differential_one]; rfl
  have hmem : cycleClass (commute_zero 1) _ hz ∈
      degreePiece (0 : Module.End (ZMod 2) (Fin 1 →₀ ZMod 2)) 0 1 0 0 0 :=
    le_iSup₂ (f := fun k (_ : ((k : ℤ) : ℚ) + 0 = 0) => homologyPiece (coneU 0)
      (differential 0 (1 : Module.End (ZMod 2) (Fin 1 →₀ ZMod 2))) (grading 0) k) 0 (by simp)
      (cycleClass_mem_piece (commute_zero 1) (by
        rw [inclFirst, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
        exact Finsupp.single_mem_supported _ _ (by simp [grading])))
  have h0 : φ (cycleClass (commute_zero 1) _ hz) = 0 := by
    refine AddSubgroup.mem_bot.1 ((?_ : degreePiece _ _ _ _ _ _ ≤ ⊥) ((hd 0 _).1 hmem))
    refine iSup₂_le fun k hk => ?_
    have : (2 * k + 1 : ℤ) = 0 := by exact_mod_cast (by linarith : (2 * k + 1 : ℚ) = 0)
    omega
  obtain ⟨z, hz'⟩ := (cycleClass_eq_zero (commute_zero 1)).1 (φ.map_eq_zero_iff.1 h0)
  rw [differential_one, LinearMap.zero_apply] at hz'
  simpa [inclFirst] using DFunLike.congr_fun hz' (Sum.inl (0 : Fin 1))

/-- Non-example. The action of `Q` counts: with the identity of one generator `Q` is not zero on
the involutive homology, with `x ↦ x + y` on two generators it is, and the ranks in each degree
are the same. -/
theorem not_isomorphic_q :
    ¬ AreGradedIsomorphic (0 : Module.End (ZMod 2) (Fin 1 →₀ ZMod 2)) 0 0 0 1
      (0 : Module.End (ZMod 2) (Fin 2 →₀ ZMod 2)) 0 0 0
      (Finsupp.linearCombination (ZMod 2)
        ![Finsupp.single 0 1 + Finsupp.single 1 1, Finsupp.single 1 1]) := by
  set τ : Module.End (ZMod 2) (Fin 2 →₀ ZMod 2) := Finsupp.linearCombination (ZMod 2)
    ![Finsupp.single 0 1 + Finsupp.single 1 1, Finsupp.single 1 1] with hτ
  rintro ⟨φ, hQ, -⟩
  have hq : ∀ w : homology 0 0 τ, qMap 0 0 τ w = 0 := fun w => by
    obtain ⟨z, hz, rfl⟩ := exists_cycleClass_eq (commute_zero τ) w
    obtain ⟨x, y, rfl⟩ := Cone.exists_eq_add z
    have hx : x + τ x = 0 := by simpa using ((Cone.differential_eq_zero_iff).1 hz).2
    rw [Cone.qMap_cycleClass, cycleClass_eq_zero, map_add, coneQ_apply_inclFirst,
      coneQ_apply_inclSecond, add_zero]
    refine ⟨inclFirst _ (Finsupp.single 0 (x 1)), ?_⟩
    rw [Cone.differential_inclFirst, LinearMap.zero_apply, map_zero, zero_add]
    refine congrArg _ (Finsupp.ext fun i => ?_)
    have h1 := DFunLike.congr_fun hx 1
    fin_cases i <;>
      simp [hτ, Finsupp.linearCombination_apply, Finsupp.sum_fintype, Fin.sum_univ_two] at h1 ⊢
    · rw [← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul, eq_comm]
      revert h1; generalize x 0 = a; generalize x 1 = b; revert a b; decide
  have hz : differential (0 : Module.End (ZMod 2) (Fin 1 →₀ ZMod 2)) 1
      (inclFirst _ (Finsupp.single 0 1)) = 0 := by rw [differential_one]; rfl
  have h0 := hQ (cycleClass (commute_zero 1) _ hz)
  rw [hq, φ.map_eq_zero_iff, Cone.qMap_cycleClass, cycleClass_eq_zero,
    coneQ_apply_inclFirst] at h0
  obtain ⟨z, hz'⟩ := h0
  rw [differential_one, LinearMap.zero_apply] at hz'
  simpa [inclSecond] using DFunLike.congr_fun hz' (Sum.inr (0 : Fin 1))

/-- Property. Multiplication by `Q` lowers the rational degree by one. -/
theorem qMap_mem (hU : Commute U δ) (hι : Commute U ι) {q : ℚ} {v : homology U δ ι}
    (hv : v ∈ degreePiece U δ ι gr c q) : qMap U δ ι v ∈ degreePiece U δ ι gr c (q - 1) := by
  have hc := Cone.commute hU hι
  by_cases hq : ∃ k : ℤ, (k : ℚ) + c = q
  · obtain ⟨k, hk⟩ := hq
    rw [degreePiece_eq hk] at hv
    rw [degreePiece_eq (k := k - 1) (by push_cast; linarith)]
    obtain ⟨z, hz, hs, rfl⟩ := exists_of_mem_piece hc hv
    rw [Cone.qMap_cycleClass]
    refine cycleClass_mem_piece hc ?_
    obtain ⟨x, y, rfl⟩ := Cone.exists_eq_add z
    rw [map_add, coneQ_apply_inclFirst, coneQ_apply_inclSecond, add_zero]
    rw [Finsupp.mem_supported'] at hs ⊢
    rintro (b | b) hb
    · simp [inclSecond, Finsupp.mapDomain_of_notMem_range]
    · have := hs (Sum.inl b) (by simp [grading] at hb ⊢; omega)
      simpa [inclFirst, inclSecond, Finsupp.mapDomain_apply, Sum.inl_injective, Sum.inr_injective,
        Finsupp.mapDomain_of_notMem_range] using this
  · rw [degreePiece_eq_bot fun k hk => hq ⟨k, hk⟩, AddSubgroup.mem_bot] at hv
    rw [hv, map_zero]
    exact zero_mem _

/-- Two generators `a`, `a'` with `U a = a'` and `U a' = 0`. -/
noncomputable abbrev chainTwo : Module.End (ZMod 2) (Fin 2 →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) ![Finsupp.single 1 1, 0]

/-- The degrees `0` and `-2` of the two generators. -/
abbrev degreeTwo : Fin 2 → ℤ := ![0, -2]

/-- Non-example. The action of `U` counts: two generators with zero differential and the identity
give the same parts in every degree for `U = 0` and for `U a = a'`, and the modules differ. -/
theorem not_isomorphic_u :
    ¬ AreGradedIsomorphic (0 : Module.End (ZMod 2) (Fin 2 →₀ ZMod 2)) 0 degreeTwo 0 1
      chainTwo 0 degreeTwo 0 1 := by
  rintro ⟨φ, -, -⟩
  have h : Commute (coneU chainTwo) (differential 0 1) :=
    Cone.commute (Commute.zero_right _) (Commute.one_right _)
  have hd : differential (0 : Module.End (ZMod 2) (Fin 2 →₀ ZMod 2)) 1 = 0 := by
    refine Cone.lhom_ext (fun x => ?_) fun y => ?_
    · rw [Cone.differential_inclFirst, Module.End.one_apply, ← two_nsmul,
        ZModModule.char_nsmul_eq_zero 2]
      simp
    · simp [differential_inclSecond]
  have hz : differential (0 : Module.End (ZMod 2) (Fin 2 →₀ ZMod 2)) 1
      (inclFirst _ (Finsupp.single 0 1)) = 0 := by rw [hd]; rfl
  obtain ⟨w, hw⟩ := φ.surjective (cycleClass h _ hz)
  have h0 : (X ^ 1 : (ZMod 2)[X]) • w = 0 := by
    obtain ⟨z, hz', rfl⟩ := exists_cycleClass_eq (commute_zero 1) w
    rw [pow_smul_cycleClass, cycleClass_eq_zero]
    obtain ⟨x, y, rfl⟩ := Cone.exists_eq_add z
    simp [Cone.coneU_inclFirst, coneU_inclSecond]
  have h1 : (X ^ 1 : (ZMod 2)[X]) • cycleClass h _ hz = 0 := by
    rw [← hw, ← map_smul, h0, map_zero]
  rw [pow_smul_cycleClass, cycleClass_eq_zero, hd] at h1
  obtain ⟨z, hz'⟩ := h1
  rw [LinearMap.zero_apply, pow_one, Cone.coneU_inclFirst] at hz'
  have := DFunLike.congr_fun hz' (Sum.inl (1 : Fin 2))
  simp [chainTwo, inclFirst] at this

/-- The pair `b ↦ c` added to two generators. -/
noncomputable abbrev pairDifferential : Module.End (ZMod 2) (Fin 4 →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) ![0, 0, Finsupp.single 3 1, 0]

/-- The action of `U` on the enlarged complex. -/
noncomputable abbrev chainFour : Module.End (ZMod 2) (Fin 4 →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) ![Finsupp.single 1 1, 0, 0, 0]

/-- Example. Two different complexes with one graded module: the pair `b ↦ c` in degrees `1`, `0`
changes nothing. -/
theorem example_acyclicPair :
    AreGradedIsomorphic chainTwo 0 degreeTwo (1 / 2) 1
      chainFour pairDifferential ![0, -2, 1, 0] (1 / 2) 1 := by
  let f : (Fin 2 →₀ ZMod 2) →ₗ[ZMod 2] (Fin 4 →₀ ZMod 2) :=
    Finsupp.linearCombination (ZMod 2) ![Finsupp.single 0 1, Finsupp.single 1 1]
  let g : (Fin 4 →₀ ZMod 2) →ₗ[ZMod 2] (Fin 2 →₀ ZMod 2) :=
    Finsupp.linearCombination (ZMod 2) ![Finsupp.single 0 1, Finsupp.single 1 1, 0, 0]
  let h' : Module.End (ZMod 2) (Fin 4 →₀ ZMod 2) :=
    Finsupp.linearCombination (ZMod 2) ![0, 0, 0, Finsupp.single 2 1]
  have ext2 : ∀ {N : Type} [AddCommMonoid N] [Module (ZMod 2) N]
      {u v : (Fin 2 →₀ ZMod 2) →ₗ[ZMod 2] N}, (∀ i, u (Finsupp.single i 1) =
        v (Finsupp.single i 1)) → ∀ x, u x = v x := fun hu x =>
    LinearMap.congr_fun (Finsupp.lhom_ext' fun i => LinearMap.ext_ring (hu i)) x
  have ext4 : ∀ {N : Type} [AddCommMonoid N] [Module (ZMod 2) N]
      {u v : (Fin 4 →₀ ZMod 2) →ₗ[ZMod 2] N}, (∀ i, u (Finsupp.single i 1) =
        v (Finsupp.single i 1)) → ∀ x, u x = v x := fun hu x =>
    LinearMap.congr_fun (Finsupp.lhom_ext' fun i => LinearMap.ext_ring (hu i)) x
  have hU : Commute chainFour pairDifferential :=
    LinearMap.ext (ext4 (u := chainFour * pairDifferential) (v := pairDifferential * chainFour)
      fun i => by fin_cases i <;> simp [Module.End.mul_apply, chainFour, pairDifferential])
  have hδ : pairDifferential * pairDifferential = 0 :=
    LinearMap.ext (ext4 fun i => by fin_cases i <;> simp [Module.End.mul_apply, pairDifferential])
  refine areGradedIsomorphic_of_equivalence (f := f) (g := g) (h := 0) (h' := h') (K := 0)
    (s := 0) (Commute.zero_right _) hU (Commute.one_right _) (Commute.one_right _) (by simp)
    (by simp) (by simp) hδ (LocalMap.isHomogeneous_id _) (LocalMap.isHomogeneous_id _) ?_ (by simp)
  refine ⟨fun v => ?_, fun v => ?_, fun v => by simp, fun v => ?_, fun v => by simp,
    fun v => ?_, fun v => ?_, fun v => ?_, fun v => ?_, fun v => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ext2 (u := f ∘ₗ chainTwo) (v := chainFour ∘ₗ f) (fun i => by
      fin_cases i <;> simp [f, chainTwo, chainFour]) v
  · exact ext4 (u := g ∘ₗ chainFour) (v := chainTwo ∘ₗ g) (fun i => by
      fin_cases i <;> simp [g, chainTwo, chainFour]) v
  · exact ext4 (u := h' ∘ₗ chainFour) (v := chainFour ∘ₗ h') (fun i => by
      fin_cases i <;> simp [h', chainFour]) v
  · exact ext2 (u := f ∘ₗ (0 : Module.End (ZMod 2) (Fin 2 →₀ ZMod 2)))
      (v := pairDifferential ∘ₗ f) (fun i => by fin_cases i <;> simp [f, pairDifferential]) v
  · exact ext4 (u := g ∘ₗ pairDifferential)
      (v := (0 : Module.End (ZMod 2) (Fin 2 →₀ ZMod 2)) ∘ₗ g) (fun i => by
      fin_cases i <;> simp [g, pairDifferential]) v
  · have := ext2 (u := g ∘ₗ f + LinearMap.id) (v := 0) (fun i => by
      fin_cases i <;> simp [f, g, ZModModule.add_self]) v
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
      LinearMap.zero_apply] at this
    rw [this]
    simp
  · exact ext4 (u := f ∘ₗ g + LinearMap.id)
      (v := pairDifferential ∘ₗ h' + h' ∘ₗ pairDifferential) (fun i => by
      fin_cases i <;> simp [f, g, h', pairDifferential, ZModModule.add_self]) v
  · simp [ZModModule.add_self]
  · intro p r hr
    fin_cases p <;> fin_cases r <;> simp [f, degreeTwo] at hr ⊢
  · intro p r hr
    fin_cases p <;> fin_cases r <;> simp [g, degreeTwo] at hr ⊢
  · exact fun _ _ hr => absurd hr (by simp)
  · intro p r hr
    fin_cases p <;> fin_cases r <;> simp [h'] at hr ⊢
  · exact fun _ _ hr => absurd hr (by simp)

/-- Generators `x`, `z`, `y` of degrees `0`, `0`, `1` with the boundary of `y` equal to `z`. -/
noncomputable abbrev boundaryThree : Module.End (ZMod 2) (Fin 3 →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) ![0, 0, Finsupp.single 1 1]

/-- The chain map `x ↦ x + z` fixing `z` and `y`, homotopic to the identity and different from
it. -/
noncomputable abbrev shearThree : Module.End (ZMod 2) (Fin 3 →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2)
    ![Finsupp.single 0 1 + Finsupp.single 1 1, Finsupp.single 1 1, Finsupp.single 2 1]

/-- Example. One generator with the identity against three with an `ι` other than the identity:
the class of `x` is that of `x + Q y`, of degree `0` as `y` has degree `1` and `Q` degree `-1`,
and the graded modules are isomorphic. -/
theorem example_homotopyOne :
    AreGradedIsomorphic (0 : Module.End (ZMod 2) (Fin 1 →₀ ZMod 2)) 0 0 0 1
      (0 : Module.End (ZMod 2) (Fin 3 →₀ ZMod 2)) boundaryThree ![0, 0, 1] 0 shearThree := by
  let f : (Fin 1 →₀ ZMod 2) →ₗ[ZMod 2] (Fin 3 →₀ ZMod 2) :=
    Finsupp.linearCombination (ZMod 2) ![Finsupp.single 0 1]
  let K : (Fin 1 →₀ ZMod 2) →ₗ[ZMod 2] (Fin 3 →₀ ZMod 2) :=
    Finsupp.linearCombination (ZMod 2) ![Finsupp.single 2 1]
  let g : (Fin 3 →₀ ZMod 2) →ₗ[ZMod 2] (Fin 1 →₀ ZMod 2) :=
    Finsupp.linearCombination (ZMod 2) ![Finsupp.single 0 1, 0, 0]
  let h' : Module.End (ZMod 2) (Fin 3 →₀ ZMod 2) :=
    Finsupp.linearCombination (ZMod 2) ![0, Finsupp.single 2 1, 0]
  have ext1 : ∀ {N : Type} [AddCommMonoid N] [Module (ZMod 2) N]
      {u v : (Fin 1 →₀ ZMod 2) →ₗ[ZMod 2] N}, (∀ i, u (Finsupp.single i 1) =
        v (Finsupp.single i 1)) → ∀ x, u x = v x := fun hu x =>
    LinearMap.congr_fun (Finsupp.lhom_ext' fun i => LinearMap.ext_ring (hu i)) x
  have ext3 : ∀ {N : Type} [AddCommMonoid N] [Module (ZMod 2) N]
      {u v : (Fin 3 →₀ ZMod 2) →ₗ[ZMod 2] N}, (∀ i, u (Finsupp.single i 1) =
        v (Finsupp.single i 1)) → ∀ x, u x = v x := fun hu x =>
    LinearMap.congr_fun (Finsupp.lhom_ext' fun i => LinearMap.ext_ring (hu i)) x
  have hιδ : shearThree * boundaryThree = boundaryThree * shearThree :=
    LinearMap.ext (ext3 fun i => by
      fin_cases i <;> simp [Module.End.mul_apply, shearThree, boundaryThree])
  have hδ : boundaryThree * boundaryThree = 0 :=
    LinearMap.ext (ext3 fun i => by fin_cases i <;> simp [Module.End.mul_apply, boundaryThree])
  have hι : KnotFloer.IsHomogeneous ![0, 0, 1] ![0, 0, 1] 0 shearThree := by
    intro p r hr
    fin_cases p <;> fin_cases r <;> simp [shearThree] at hr ⊢
  refine areGradedIsomorphic_of_equivalence (f := f) (g := g) (h := 0) (h' := h') (K := K)
    (s := 0) (Commute.zero_left _) (Commute.zero_left _) (Commute.zero_left _)
    (Commute.zero_left _) (by simp) hιδ (by simp) hδ (LocalMap.isHomogeneous_id _) hι ?_ (by simp)
  refine ⟨fun v => by simp, fun v => by simp, fun v => by simp, fun v => by simp,
    fun v => by simp, fun v => ?_, fun v => ?_, fun v => ?_, fun v => ?_, fun v => ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · exact ext1 (u := f ∘ₗ (0 : Module.End (ZMod 2) (Fin 1 →₀ ZMod 2)))
      (v := boundaryThree ∘ₗ f) (fun i => by fin_cases i; simp [f, boundaryThree]) v
  · exact ext3 (u := g ∘ₗ boundaryThree)
      (v := (0 : Module.End (ZMod 2) (Fin 1 →₀ ZMod 2)) ∘ₗ g) (fun i => by
      fin_cases i <;> simp [g, boundaryThree]) v
  · have := ext1 (u := g ∘ₗ f + LinearMap.id) (v := 0) (fun i => by
      fin_cases i; simp [f, g, ZModModule.add_self]) v
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
      LinearMap.zero_apply] at this
    rw [this]
    simp
  · exact ext3 (u := f ∘ₗ g + LinearMap.id)
      (v := boundaryThree ∘ₗ h' + h' ∘ₗ boundaryThree) (fun i => by
      fin_cases i <;> simp [f, g, h', boundaryThree, ZModModule.add_self]) v
  · exact ext1 (u := f ∘ₗ LinearMap.id + shearThree ∘ₗ f)
      (v := boundaryThree ∘ₗ K + K ∘ₗ (0 : Module.End (ZMod 2) (Fin 1 →₀ ZMod 2))) (fun i => by
      fin_cases i
      simp [f, K, shearThree, boundaryThree, ← add_assoc, ZModModule.add_self]) v
  · intro p r hr
    fin_cases p; fin_cases r <;> simp [f] at hr ⊢
  · intro p r hr
    fin_cases p <;> fin_cases r <;> simp [g] at hr ⊢
  · exact fun _ _ hr => absurd hr (by simp)
  · intro p r hr
    fin_cases p <;> fin_cases r <;> simp [h'] at hr ⊢
  · intro p r hr
    fin_cases p; fin_cases r <;> simp [K] at hr ⊢

/-- The differential of the cone lowers degrees by one. -/
theorem lowersByOne_differential (hδ : KnotFloer.IsHomogeneous gr gr (-1) δ)
    (hι : KnotFloer.IsHomogeneous gr gr 0 ι) : LowersByOne (differential δ ι) (grading gr) := by
  have h1 : ∀ (x : B →₀ ZMod 2) (a : B), inclFirst B x (Sum.inl a) = x a ∧
      inclFirst B x (Sum.inr a) = 0 ∧ inclSecond B x (Sum.inl a) = 0 ∧
      inclSecond B x (Sum.inr a) = x a := fun x a => by
    simp [inclFirst, inclSecond, Finsupp.mapDomain_apply, Sum.inl_injective, Sum.inr_injective,
      Finsupp.mapDomain_of_notMem_range]
  have hl : ∀ b : B, differential δ ι (Finsupp.single (Sum.inl b) 1) =
      inclFirst B (δ (Finsupp.single b 1)) +
        inclSecond B (Finsupp.single b 1 + ι (Finsupp.single b 1)) := fun b => by
    rw [← Cone.differential_inclFirst]
    simp [inclFirst]
  have hr : ∀ b : B, differential δ ι (Finsupp.single (Sum.inr b) 1) =
      inclSecond B (δ (Finsupp.single b 1)) := fun b => by
    rw [← differential_inclSecond (ι := ι)]
    simp [inclSecond]
  rintro (b | b) (a | a) h
  · have := hδ b a (by simpa [hl, h1] using h)
    simp [grading]
    omega
  · have : gr a = gr b := by
      by_contra hne
      have h2 : ι (Finsupp.single b 1) a = 0 := by
        by_contra h3
        exact hne (by simpa using hι b a (Finsupp.mem_support_iff.2 h3))
      exact h (by simp [hl, h1, h2, show b ≠ a from fun e => hne (e ▸ rfl)])
    simp [grading, this]
  · simp [hr, h1] at h
  · have := hδ b a (by simpa [hr, h1] using h)
    simp [grading]
    omega

/-- Property. In the setting of the source, with `δ` of degree `-1` and `ι` of degree zero, both
commuting with `U`, the involutive homology is the direct sum of its parts of rational degree. -/
theorem isInternal_degreePiece (hU : Commute U δ) (hι : Commute U ι)
    (hδ : KnotFloer.IsHomogeneous gr gr (-1) δ) (h0 : KnotFloer.IsHomogeneous gr gr 0 ι) :
    DirectSum.IsInternal (degreePiece U δ ι gr c) := by
  have h := isInternal_homologyPiece (Cone.commute hU hι) (lowersByOne_differential hδ h0)
  have hind := iSupIndep_of_dfinsuppSumAddHom_injective' _ h.1
  refine ⟨iSupIndep.dfinsuppSumAddHom_injective fun q => ?_, fun v => ?_⟩
  · by_cases hq : ∃ k : ℤ, (k : ℚ) + c = q
    · obtain ⟨k, hk⟩ := hq
      rw [degreePiece_eq hk]
      refine (hind k).mono_right (iSup₂_le fun r hr => iSup₂_le fun j hj => ?_)
      exact le_iSup₂ (f := fun j (_ : j ≠ k) =>
        homologyPiece (coneU U) (differential δ ι) (grading gr) j) j
        fun e => hr (by rw [← hj, e, hk])
    · rw [degreePiece_eq_bot fun k hk => hq ⟨k, hk⟩]
      exact disjoint_bot_left
  · obtain ⟨f, rfl⟩ := h.2 v
    induction f using DirectSum.induction_on with
    | zero => exact ⟨0, by simp⟩
    | of k x =>
      refine ⟨DirectSum.of (fun q => degreePiece U δ ι gr c q) (k + c)
        ⟨x, by rw [degreePiece_eq rfl]; exact x.2⟩, ?_⟩
      rw [DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]
    | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [map_add, map_add, ha, hb]⟩

/-- The ring `F[U, Q] / (Q²)`. -/
abbrev CoefficientRing : Type :=
  (ZMod 2)[X][X] ⧸ Ideal.span {(X : (ZMod 2)[X][X]) ^ 2}

/-- The square of the action of `Q` on the involutive homology is zero. -/
theorem qMap_mul_self : qMap U δ ι * qMap U δ ι = 0 := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  have h : coneQLinear U (coneQLinear U z) = 0 := by
    obtain ⟨x, y, h⟩ := Cone.exists_eq_add ((Module.AEval'.of (coneU U)).symm z)
    rw [← (Module.AEval'.of (coneU U)).apply_symm_apply (z : Module.AEval' (coneU U)), h,
      coneQLinear_of, coneQLinear_of, map_add, map_add, coneQ_apply_inclFirst,
      coneQ_apply_inclSecond, coneQ_apply_inclSecond, map_zero, add_zero, map_zero]
  exact congrArg Submodule.Quotient.mk (Subtype.ext h)

/-- The action of `F[U, Q] / (Q²)` on the involutive homology. -/
noncomputable def action (U δ ι : Module.End (ZMod 2) (B →₀ ZMod 2)) :
    CoefficientRing →+* Module.End (ZMod 2)[X] (homology U δ ι) :=
  Ideal.Quotient.lift _ (aeval (R := (ZMod 2)[X]) (qMap U δ ι)).toRingHom fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    simp [sq, qMap_mul_self]

/-- Link. Being isomorphic is what the source says: with the modules over the ring
`F[U, Q] / (Q²)` in which `F[U]` and `Q` act on the homologies as they do, there is an isomorphism
of modules over this ring that keeps the rational degrees. -/
theorem iff_linearEquiv :
    AreGradedIsomorphic U δ gr c ι U' δ' gr' c' ι' ↔
      ∃ (_ : Module CoefficientRing (homology U δ ι))
        (_ : Module CoefficientRing (homology U' δ' ι')),
        ((∀ (r : (ZMod 2)[X]) (v : homology U δ ι),
            (Ideal.Quotient.mk _ (C r) : CoefficientRing) • v = r • v) ∧
          ∀ v : homology U δ ι, (Ideal.Quotient.mk _ X : CoefficientRing) • v = qMap U δ ι v) ∧
        ((∀ (r : (ZMod 2)[X]) (v : homology U' δ' ι'),
            (Ideal.Quotient.mk _ (C r) : CoefficientRing) • v = r • v) ∧
          ∀ v : homology U' δ' ι',
            (Ideal.Quotient.mk _ X : CoefficientRing) • v = qMap U' δ' ι' v) ∧
        ∃ φ : homology U δ ι ≃ₗ[CoefficientRing] homology U' δ' ι',
          ∀ q v, v ∈ degreePiece U δ ι gr c q ↔ φ v ∈ degreePiece U' δ' ι' gr' c' q := by
  constructor
  · rintro ⟨φ, hQ, hd⟩
    let m : Module CoefficientRing (homology U δ ι) := Module.compHom _ (action U δ ι)
    let m' : Module CoefficientRing (homology U' δ' ι') := Module.compHom _ (action U' δ' ι')
    refine ⟨m, m', ⟨fun r => LinearMap.congr_fun (aeval_C (qMap U δ ι) r),
      LinearMap.congr_fun (aeval_X (R := (ZMod 2)[X]) (qMap U δ ι))⟩,
      ⟨fun r => LinearMap.congr_fun (aeval_C (qMap U' δ' ι') r),
      LinearMap.congr_fun (aeval_X (R := (ZMod 2)[X]) (qMap U' δ' ι'))⟩,
      { φ.toAddEquiv with map_smul' := fun r v => ?_ }, hd⟩
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
    change φ (aeval (qMap U δ ι) p v) = aeval (qMap U' δ' ι') p (φ v)
    induction p using Polynomial.induction_on generalizing v with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | monomial n a h =>
      simp only [map_mul, aeval_C, map_pow, aeval_X, Module.End.mul_apply,
        Module.algebraMap_end_apply, map_smul, pow_succ] at h ⊢
      rw [h, hQ]
  · rintro ⟨m, m', ⟨h1, h2⟩, ⟨h3, h4⟩, φ, hd⟩
    refine ⟨{ φ.toAddEquiv with map_smul' := fun r v => ?_ }, fun v => ?_, hd⟩
    · change φ (r • v) = r • φ v
      rw [← h1, map_smul, h3]
    · change φ (qMap U δ ι v) = qMap U' δ' ι' (φ v)
      rw [← h2, map_smul, h4]

end HeegaardFloer.InvolutiveGradedSanity
