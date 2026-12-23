/-
Highest weight modules of the restricted quantum group of an arbitrary lattice datum.
-/
import Canon.Lemmas.Tilting.Ribbon.HighestWeightIdeal
import Canon.Lemmas.Tilting.IntegralLattice
import Canon.Lemmas.QuantumGroup.RestrictedOfRootLattice
import Canon.Lemmas.QuantumGroup.HighestWeight.Integrable
import Canon.Lemmas.QuantumGroup.KBinomial
import Canon.QuantumGroup.RestrictedWeight

/-!
# A highest weight module over an arbitrary lattice datum

For a lattice datum `R` and an additive weight `f` on its lattice, the lattice spanned over
Lusztig's integral form by the highest weight vector of the generic simple module is base changed
to a unit `ζ`.  The weight vector is nonzero there and generates already over the restricted
quantum group of the root lattice.

* `ChainFactorization.HighestModule R f B ζ`: the module, with action `HighestModule.action`
  and generator `HighestModule.vac`.
* `ChainFactorization.HighestModule.vac_ne_zero`: the generator is not zero.
* `ChainFactorization.HighestModule.exists_ofRootLattice_apply_vac`: it generates over the root
  lattice.
-/

noncomputable section

namespace ChainFactorization

open QuantumGroup TensorProduct

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)
  (f : Λ →+ ℤ)

/-- The lattice spanned over the integral form by the generic highest weight vector. -/
abbrev highestLattice :=
  Submodule.span (Uq.lusztigForm ℤ ℚ R) {simpleVac (genericParameter ℚ) R f}

/-- The scalars `ℤ[X, X⁻¹]` act on the lattice through the integral form. -/
@[reducible] def highestLatticeModule :
    Module (laurentSubalgebra ℤ ℚ) (highestLattice R f) :=
  Module.compHom _ (algebraMap (laurentSubalgebra ℤ ℚ) (Uq.lusztigForm ℤ ℚ R))

attribute [local instance] highestLatticeModule

/-- The scalars of the lattice are compatible with the integral form. -/
theorem highestLattice_tower :
    IsScalarTower (laurentSubalgebra ℤ ℚ) (Uq.lusztigForm ℤ ℚ R) (highestLattice R f) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

attribute [local instance] highestLattice_tower

variable (B : Type*) [CommRing B] (ζ : Bˣ)

/-- The base change to `ζ` of the lattice of the generic highest weight vector. -/
def HighestModule : Type _ :=
  letI := specializationAlgebra B ζ
  B ⊗[laurentSubalgebra ℤ ℚ] highestLattice R f

namespace HighestModule

noncomputable instance instAddCommGroup : AddCommGroup (HighestModule R f B ζ) := by
  delta HighestModule; infer_instance

noncomputable instance instModule : Module B (HighestModule R f B ζ) := by
  delta HighestModule; infer_instance

/-- The action of the restricted quantum group. -/
def action : RestrictedUq R B ζ →ₐ[B] Module.End B (HighestModule R f B ζ) :=
  letI := specializationAlgebra B ζ
  Tilting.baseChangeAction (laurentSubalgebra ℤ ℚ) B (Uq.lusztigForm ℤ ℚ R) (highestLattice R f)

/-- The highest weight vector `1 ⊗ v`. -/
def vac : HighestModule R f B ζ :=
  letI := specializationAlgebra B ζ
  ((1 : B) ⊗ₜ[laurentSubalgebra ℤ ℚ]
    (⟨simpleVac (genericParameter ℚ) R f, Submodule.subset_span rfl⟩ : highestLattice R f) :
    B ⊗[laurentSubalgebra ℤ ℚ] highestLattice R f)

/-- The divided powers of the `E_i` kill the generator. -/
theorem action_E_vac (i : I) {r : ℕ} (hr : r ≠ 0) :
    action R f B ζ (RestrictedUq.E R B ζ i r) (vac R f B ζ) = 0 :=
  letI := specializationAlgebra B ζ
  Tilting.baseChangeAction_dividedPower_E_generator (v := simpleVac (genericParameter ℚ) R f) B
    (E_smul_simpleVac _ R f) i hr

/-- `K_μ` multiplies the generator by `ζ ^ f μ`. -/
theorem action_K_vac (μ : Λ) :
    action R f B ζ (RestrictedUq.K R B ζ μ) (vac R f B ζ) =
      ((ζ ^ f μ : Bˣ) : B) • vac R f B ζ :=
  letI := specializationAlgebra B ζ
  Tilting.baseChangeAction_K_generator (v := simpleVac (genericParameter ℚ) R f) B
    (K_smul_simpleVac _ R f) (laurentUnit ℤ ℚ) (map_laurentUnit ℤ ℚ) μ ζ
    (map_specialization_laurentUnit B ζ)

/-- The binomial elements multiply the generator by the Gaussian binomials of its weight. -/
theorem action_kBinomial_vac (i : I) {m : ℤ} (hm : f (R.root i) = (C.d i : ℤ) * m) (c : ℤ)
    (t : ℕ) :
    action R f B ζ (RestrictedUq.kBinomial R B ζ i c t) (vac R f B ζ) =
      qBinomialInt (ζ ^ C.d i) (m + c) t • vac R f B ζ :=
  letI := specializationAlgebra B ζ
  Tilting.baseChangeAction_kBinom_generator (v := simpleVac (genericParameter ℚ) R f) B
    (K_smul_simpleVac _ R f) (laurentUnit ℤ ℚ) (map_laurentUnit ℤ ℚ)
    (fun _ hm => genericParameter_pow_ne_one ℚ hm) i m hm c t _ ζ
    (map_specialization_laurentUnit B ζ)

/-- A high enough divided power of `F_i` kills the generator. -/
theorem action_F_vac (i : I) {n r : ℕ} (hn : f (R.root i) = (C.d i : ℤ) * n) (hr : n < r) :
    action R f B ζ (RestrictedUq.F R B ζ i r) (vac R f B ζ) = 0 := by
  let := specializationAlgebra B ζ
  have h0 : (⟨dividedPowerB (genericParameter ℚ ^ C.d i)
      (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) r, Uq.dividedPower_F_mem_lusztigForm i r⟩ :
        Uq.lusztigForm ℤ ℚ R) •
      (⟨simpleVac (genericParameter ℚ) R f, Submodule.subset_span rfl⟩ : highestLattice R f) =
        0 := by
    apply Subtype.ext
    change dividedPowerB (genericParameter ℚ ^ C.d i)
      (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) r • simpleVac (genericParameter ℚ) R f = 0
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hr
    rw [dividedPowerB, smul_assoc, add_comm (n + 1), pow_add, mul_smul, F_pow_smul_simpleVac hn,
      smul_zero, smul_zero]
  exact (Tilting.baseChangeAction_tmul (1 : B) (1 : B) _ _).trans
    (by rw [h0, TensorProduct.tmul_zero]; rfl)

/-- The image of the lower vectors in the generic simple module. -/
def lowerImage : Submodule (RatFunc ℚ) (SimpleModule (genericParameter ℚ) R f) :=
  (VermaModuleB.lowerSpan (genericParameter ℚ) R f).map
    ((SimpleModule.mk (genericParameter ℚ) R f).restrictScalars (RatFunc ℚ))

/-- The highest weight vector is not a lower vector. -/
theorem simpleVac_notMem_lowerImage :
    simpleVac (genericParameter ℚ) R f ∉ lowerImage R f := by
  rintro ⟨m, hm, h⟩
  change SimpleModule.mk (genericParameter ℚ) R f m = _ at h
  rw [← SimpleModule.mk_vermaVac, ← sub_eq_zero, ← map_sub, SimpleModule.mk_eq_zero_iff] at h
  have := VermaModuleB.mem_lowerSpan_of_mem_maximalSubmodule _ R f h
  exact VermaModuleB.vermaVac_notMem_lowerSpan _ R f
    ((Submodule.sub_mem_iff_right _ hm).1 this)

/-- The `F_i` keep the lower vectors. -/
theorem F_smul_mem_lowerImage (i : I) {m : SimpleModule (genericParameter ℚ) R f}
    (hm : m ∈ lowerImage R f ∨ m = simpleVac (genericParameter ℚ) R f) :
    Uq.F (RatFunc ℚ) (genericParameter ℚ) R i • m ∈ lowerImage R f := by
  rcases hm with ⟨z, hz, rfl⟩ | rfl
  · refine ⟨Uq.F (RatFunc ℚ) (genericParameter ℚ) R i • z, ?_,
      (SimpleModule.mk (genericParameter ℚ) R f).map_smul _ _⟩
    change z ∈ VermaModuleB.lowerSpan (genericParameter ℚ) R f at hz
    change _ ∈ VermaModuleB.lowerSpan (genericParameter ℚ) R f
    rw [VermaModuleB.lowerSpan] at hz ⊢
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, -, rfl⟩ := hx
      exact Submodule.subset_span ⟨i :: w, List.cons_ne_nil _ _,
        by rw [List.map_cons, List.prod_cons, mul_smul]⟩
    | zero => rw [smul_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [smul_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [smul_comm]; exact Submodule.smul_mem _ c ha
  · exact ⟨_, Submodule.subset_span ⟨[i], List.cons_ne_nil _ _, by simp⟩,
      ((SimpleModule.mk (genericParameter ℚ) R f).map_smul _ _).trans
        (congrArg _ (SimpleModule.mk_vermaVac _ R f))⟩

/-- A linear form on the generic simple module that is `1` at the highest weight vector and
vanishes on the lower vectors. -/
theorem exists_vacForm :
    ∃ φ : SimpleModule (genericParameter ℚ) R f →ₗ[RatFunc ℚ] RatFunc ℚ,
      φ (simpleVac (genericParameter ℚ) R f) = 1 ∧ ∀ m ∈ lowerImage R f, φ m = 0 := by
  obtain ⟨φ, hφ, hker⟩ :=
    Submodule.exists_le_ker_of_notMem (simpleVac_notMem_lowerImage R f)
  exact ⟨(φ (simpleVac (genericParameter ℚ) R f))⁻¹ • φ, by simp [hφ],
    fun m hm => by simp [LinearMap.mem_ker.1 (hker hm)]⟩

section Generated

variable {x : I → ℤ} (hx : ∀ i, f (R.root i) = (C.d i : ℤ) * x i)
include hx

/-- Every vector of the lattice is the image of the highest weight vector under an element of the
negative part of the integral form. -/
theorem exists_neg_smul_eq (w : highestLattice R f) :
    ∃ y ∈ Uq.lusztigFormNegOver (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) R,
      y • simpleVac (genericParameter ℚ) R f = (w : SimpleModule (genericParameter ℚ) R f) := by
  obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.1 w.2
  obtain ⟨y, hy, hy'⟩ := Uq.exists_smul_eq_smul_of_isHighestWeight
    (L := SimpleModule (genericParameter ℚ) R f)
    (fun _ hm => genericParameter_pow_ne_one ℚ hm) (map_laurentUnit ℤ ℚ) hx u.2
  exact ⟨y, hy, (hy' _ (E_smul_simpleVac _ R f) (K_smul_simpleVac _ R f)).symm.trans hu⟩

omit hx in
/-- An element of the negative part of the integral form moves the highest weight vector to an
integral multiple of it modulo lower vectors, and keeps the lower vectors. -/
theorem neg_smul_vac_mem {y : Uq (RatFunc ℚ) (genericParameter ℚ) R}
    (hy : y ∈ Uq.lusztigFormNegOver (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) R) :
    (∀ m ∈ lowerImage R f, y • m ∈ lowerImage R f) ∧ ∃ a : laurentSubalgebra ℤ ℚ,
      y • simpleVac (genericParameter ℚ) R f - (a : RatFunc ℚ) •
        simpleVac (genericParameter ℚ) R f ∈ lowerImage R f := by
  induction hy using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨i, n, rfl⟩ := hz
    have hpow : ∀ (n : ℕ), ∀ m ∈ lowerImage R f,
        Uq.F (RatFunc ℚ) (genericParameter ℚ) R i ^ n • m ∈ lowerImage R f := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        intro m hm
        rw [pow_succ, mul_smul]
        exact ih _ (F_smul_mem_lowerImage R f i (Or.inl hm))
    refine ⟨fun m hm => ?_, ?_⟩
    · rw [dividedPowerB, smul_assoc]
      exact Submodule.smul_mem _ _ (hpow n m hm)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨1, by simp [dividedPower_zero]⟩
    · refine ⟨0, ?_⟩
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      rw [ZeroMemClass.coe_zero, zero_smul, sub_zero, dividedPowerB, smul_assoc, pow_succ,
        mul_smul]
      exact Submodule.smul_mem _ _ (hpow n _ (F_smul_mem_lowerImage R f i (Or.inr rfl)))
  | algebraMap a =>
    have h : ∀ m : SimpleModule (genericParameter ℚ) R f,
        algebraMap (laurentSubalgebra ℤ ℚ) (Uq (RatFunc ℚ) (genericParameter ℚ) R) a • m =
          (a : RatFunc ℚ) • m := fun m =>
      algebraMap_smul (Uq (RatFunc ℚ) (genericParameter ℚ) R) (a : RatFunc ℚ) m
    exact ⟨fun m hm => Eq.mpr (congrArg (· ∈ lowerImage R f) (h m)) (Submodule.smul_mem _ _ hm),
      a, Eq.mpr (congrArg (· ∈ lowerImage R f) (sub_eq_zero.2 (h _))) (Submodule.zero_mem _)⟩
  | add y z _ _ hy hz =>
    obtain ⟨hy1, a, ha⟩ := hy
    obtain ⟨hz1, b, hb⟩ := hz
    refine ⟨fun m hm => by rw [add_smul]; exact Submodule.add_mem _ (hy1 m hm) (hz1 m hm),
      a + b, ?_⟩
    rw [add_smul, AddMemClass.coe_add, add_smul, add_sub_add_comm]
    exact Submodule.add_mem _ ha hb
  | mul y z _ _ hy hz =>
    obtain ⟨hy1, a, ha⟩ := hy
    obtain ⟨hz1, b, hb⟩ := hz
    refine ⟨fun m hm => by rw [mul_smul]; exact hy1 _ (hz1 m hm), b * a, ?_⟩
    have h := Submodule.add_mem _ (hy1 _ hb) (Submodule.smul_mem _ (b : RatFunc ℚ) ha)
    rw [smul_sub, smul_comm y (b : RatFunc ℚ), smul_sub, smul_smul, sub_add_sub_cancel] at h
    rwa [MulMemClass.coe_mul, mul_smul (b : RatFunc ℚ)]

/-- A form that is `1` at the highest weight vector and kills the lower vectors takes values in
`ℤ[X, X⁻¹]` on the lattice. -/
theorem vacForm_mem_range {φ : SimpleModule (genericParameter ℚ) R f →ₗ[RatFunc ℚ] RatFunc ℚ}
    (h1 : φ (simpleVac (genericParameter ℚ) R f) = 1) (h0 : ∀ m ∈ lowerImage R f, φ m = 0)
    (w : highestLattice R f) :
    ∃ a : laurentSubalgebra ℤ ℚ,
      (a : RatFunc ℚ) = φ (w : SimpleModule (genericParameter ℚ) R f) := by
  obtain ⟨y, hy, h⟩ := exists_neg_smul_eq R f hx w
  obtain ⟨-, a, ha⟩ := neg_smul_vac_mem R f hy
  have := h0 _ ha
  rw [map_sub, φ.map_smul, h1, smul_eq_mul, mul_one, h, sub_eq_zero] at this
  exact ⟨a, this.symm⟩

/-- The highest weight vector of the base change is not zero. -/
theorem vac_ne_zero [Nontrivial B] : vac R f B ζ ≠ 0 := by
  let := specializationAlgebra B ζ
  obtain ⟨φ, h1, h0⟩ := exists_vacForm R f
  choose g hg using vacForm_mem_range R f hx h1 h0
  let gl : highestLattice R f →ₗ[laurentSubalgebra ℤ ℚ] laurentSubalgebra ℤ ℚ :=
    { toFun := g
      map_add' := fun v w => Subtype.ext (by simp [hg])
      map_smul' := fun a w => Subtype.ext (by
        change (g _ : RatFunc ℚ) = (a : RatFunc ℚ) * (g w : RatFunc ℚ)
        rw [hg, hg, ← smul_eq_mul, ← map_smul]
        exact congrArg φ (algebraMap_smul (Uq (RatFunc ℚ) (genericParameter ℚ) R) (a : RatFunc ℚ)
          (w : SimpleModule (genericParameter ℚ) R f))) }
  intro h
  have h' := congrArg (gl.baseChange B) (show ((1 : B) ⊗ₜ[laurentSubalgebra ℤ ℚ]
    (⟨simpleVac (genericParameter ℚ) R f, Submodule.subset_span rfl⟩ : highestLattice R f)) = 0
      from h)
  have hv : gl ⟨simpleVac (genericParameter ℚ) R f, Submodule.subset_span rfl⟩ = 1 :=
    Subtype.ext ((hg _).trans h1)
  rw [map_zero, LinearMap.baseChange_tmul, hv] at h'
  simpa using congrArg (AlgebraTensorModule.rid (laurentSubalgebra ℤ ℚ) B B) h'

omit hx in
/-- The negative part of the integral form comes from the root lattice. -/
theorem exists_ofRootLattice_eq_of_mem_neg {y : Uq (RatFunc ℚ) (genericParameter ℚ) R}
    (hy : y ∈ Uq.lusztigFormNegOver (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) R) :
    ∃ z : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C),
      ((Uq.lusztigFormOfRootLattice R z : Uq.lusztigForm ℤ ℚ R) :
        Uq (RatFunc ℚ) (genericParameter ℚ) R) = y := by
  induction hy using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨i, n, rfl⟩ := hz
    exact ⟨⟨_, Uq.dividedPower_F_mem_lusztigForm i n⟩,
      (map_dividedPower _ _ (Uq.ofRootLattice (genericParameter ℚ) R) n).trans
        (by rw [Uq.ofRootLattice_F])⟩
  | algebraMap a => exact ⟨algebraMap _ _ a, by rw [AlgHom.commutes]; rfl⟩
  | add y z _ _ hy hz =>
    obtain ⟨a, rfl⟩ := hy
    obtain ⟨b, rfl⟩ := hz
    exact ⟨a + b, by rw [map_add]; rfl⟩
  | mul y z _ _ hy hz =>
    obtain ⟨a, rfl⟩ := hy
    obtain ⟨b, rfl⟩ := hz
    exact ⟨a * b, by rw [map_mul]; rfl⟩

/-- The highest weight vector generates over the quantum group of the root lattice. -/
theorem exists_ofRootLattice_apply_vac (w : HighestModule R f B ζ) :
    ∃ u : RestrictedUq (RootDatum.rootLattice C) B ζ,
      action R f B ζ (RestrictedUq.ofRootLattice R B ζ u) (vac R f B ζ) = w := by
  let := specializationAlgebra B ζ
  refine TensorProduct.induction_on
    (motive := fun w : B ⊗[laurentSubalgebra ℤ ℚ] highestLattice R f =>
      ∃ u : RestrictedUq (RootDatum.rootLattice C) B ζ,
        action R f B ζ (RestrictedUq.ofRootLattice R B ζ u) (vac R f B ζ) = w)
    w ⟨0, by rw [map_zero, map_zero, LinearMap.zero_apply]; rfl⟩ (fun b m => ?_) ?_
  · obtain ⟨y, hy, hym⟩ := exists_neg_smul_eq R f hx m
    obtain ⟨z, hz⟩ := exists_ofRootLattice_eq_of_mem_neg R hy
    refine ⟨b • RestrictedUq.ofLusztigForm (RootDatum.rootLattice C) B ζ z, ?_⟩
    rw [map_smul, map_smul, LinearMap.smul_apply, RestrictedUq.ofRootLattice_ofLusztigForm]
    change b • Tilting.baseChangeAction (laurentSubalgebra ℤ ℚ) B (Uq.lusztigForm ℤ ℚ R)
      (highestLattice R f) ((1 : B) ⊗ₜ[laurentSubalgebra ℤ ℚ] Uq.lusztigFormOfRootLattice R z)
      ((1 : B) ⊗ₜ[laurentSubalgebra ℤ ℚ]
        (⟨simpleVac (genericParameter ℚ) R f, Submodule.subset_span rfl⟩ : highestLattice R f)) = _
    rw [Tilting.baseChangeAction_tmul, one_mul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    congr 1
    exact Subtype.ext ((congrArg (fun u => u • simpleVac (genericParameter ℚ) R f) hz).trans hym)
  · rintro a b ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨u + v, by rw [map_add, map_add, LinearMap.add_apply, hu, hv]; rfl⟩

/-- The generator has weight `x` over the root lattice. -/
theorem vac_mem_weightSpace :
    vac R f B ζ ∈ RestrictedUq.weightSpace
      ((action R f B ζ).comp (RestrictedUq.ofRootLattice R B ζ)) x := by
  intro i
  refine ⟨?_, fun t => ?_⟩
  · rw [AlgHom.comp_apply, RestrictedUq.ofRootLattice_K, Uq.rootSum_root, action_K_vac, hx]
    congr 2
    rw [← zpow_natCast ζ (C.d i), ← zpow_mul]
  · have e : RestrictedUq.ofRootLattice R B ζ
        (RestrictedUq.kBinomial (RootDatum.rootLattice C) B ζ i 0 t) =
          RestrictedUq.kBinomial R B ζ i 0 t :=
      congrArg (RestrictedUq.ofLusztigForm R B ζ) (Subtype.ext
        ((map_kBinom (Uq.ofRootLattice (genericParameter ℚ) R) _ _ _ _ _).trans
          (by rw [Uq.ofRootLattice_K, Uq.ofRootLattice_K, map_neg, Uq.rootSum_root])))
    rw [AlgHom.comp_apply, e, action_kBinomial_vac R f B ζ i (hx i), add_zero]

end Generated

end HighestModule

end ChainFactorization

end
