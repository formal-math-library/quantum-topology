/-
The global basis and the canonical basis of the root lattice form of `V(λ)`: sample values.
-/
import Canon.Crystal.Witnesses.RankOneCanonical
import Canon.Crystal.Witnesses.RankOneModule
import Canon.Lemmas.Crystal.CrystalImage
import Canon.Lemmas.Crystal.ExtremalGlobal
import Canon.Lemmas.Crystal.GlobalBasis
import Canon.Lemmas.Crystal.Global.Comparison
import Canon.Lemmas.Crystal.Global.Final
import Canon.Lemmas.Crystal.Global.ModuleCanonical
import Canon.Lemmas.Crystal.Global.Step
import Canon.Lemmas.Crystal.Loop.Output
import Canon.Lemmas.Crystal.RootFormGlobal
import Canon.Lemmas.Crystal.GlobalImage
import Canon.Lemmas.QuantumGroup.Integrality
import Canon.Lemmas.Crystal.ExtremalVector

/-!
# Members of the global basis of the root lattice form of `V(λ)`

For a Cartan datum `C` and natural numbers `n i`, the root lattice form
`IntegrableModule.RootForm C n` of the integrable highest weight module with `⟨h_i, λ⟩ = n i` has
the lower global basis `IntegrableModule.RootForm.globalBasis C n` and the canonical basis
`IntegrableModule.RootForm.canonicalBasis C n`.  This file computes with them: members and
non-members among the multiples of the highest weight vector and the vectors `θ_i^(k) • v_λ`, the
two sets in rank one, the description through the crystal, the comparison of the two sets, and a
lowest weight vector among the members in finite type.  The tests of
`QuantumGroup.IntegrableModule.globalBasis` and `QuantumGroup.IntegrableModule.canonicalBasis`
read these facts on the module of a weight lattice, which has the same space.
-/

namespace QuantumGroup

namespace RootFormGlobal

open scoped Pointwise

variable {I : Type*} (C : CartanDatum I)

/-! ### The lower global basis -/

variable (n : I → ℕ)

/-- The highest weight vector `v_λ` belongs to the lower global basis of `V(λ)`. -/
theorem vector_mem_globalBasis :
    IntegrableModule.RootForm.vector C n ∈ IntegrableModule.RootForm.globalBasis C n :=
  (IntegrableModule.RootForm.mem_globalBasis_iff C n).mpr
    ⟨IntegrableModule.RootForm.vector_mem_dividedPowerSpan C n _,
      IntegrableModule.RootForm.vector_mem_crystalLattice C n,
      IntegrableModule.RootForm.bar_vector C n, IntegrableModule.RootForm.mk_vector_mem_crystalImage C n⟩

/-- The vectors `θ_i^(k) • v_λ` with `k ≤ ⟨h_i, λ⟩` belong to the lower global basis of
`V(λ)`. -/
theorem dividedPower_smul_vector_mem_globalBasis (i : I) {k : ℕ} (hk : k ≤ n i) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (LusztigAlgebraB.theta C i) k • IntegrableModule.RootForm.vector C n ∈
        IntegrableModule.RootForm.globalBasis C n :=
  (IntegrableModule.RootForm.mem_globalBasis_iff C n).mpr
    ⟨IntegrableModule.RootForm.dividedPower_smul_vector_mem_dividedPowerSpan C n _ i k,
      IntegrableModule.RootForm.dividedPower_theta_smul_vector_mem_crystalLattice C n i k,
      IntegrableModule.RootForm.bar_dividedPower_smul_vector C n i k,
      IntegrableModule.RootForm.mk_dividedPower_theta_smul_vector_mem_crystalImage C n i hk⟩

/-- `0` does not belong to the lower global basis of `V(λ)`. -/
theorem zero_not_mem_globalBasis_module :
    (0 : IntegrableModule.RootForm C n) ∉ IntegrableModule.RootForm.globalBasis C n :=
  fun h => IntegrableModule.RootForm.zero_not_mem_crystalImage C n
    (IntegrableModule.RootForm.mk_mem_crystalImage_of_mem_globalBasis h)

/-- The vectors `θ_i^(k) • v_λ` with `k > ⟨h_i, λ⟩` vanish, so they do not belong to the lower
global basis of `V(λ)`. -/
theorem dividedPower_smul_vector_not_mem_globalBasis (i : I) {k : ℕ} (hk : n i < k) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (LusztigAlgebraB.theta C i) k • IntegrableModule.RootForm.vector C n ∉
        IntegrableModule.RootForm.globalBasis C n := by
  rw [IntegrableModule.RootForm.dividedPower_theta_smul_vector_eq_zero C n i hk]
  exact zero_not_mem_globalBasis_module C n

/-- Among the scalar multiples of the highest weight vector only `v_λ` itself belongs to the
lower global basis of `V(λ)`. -/
theorem smul_vector_mem_globalBasis_iff (a : RatFunc ℚ) :
    a • IntegrableModule.RootForm.vector C n ∈ IntegrableModule.RootForm.globalBasis C n ↔ a = 1 := by
  constructor
  · intro h
    obtain ⟨h1, -, h3, h4⟩ := (IntegrableModule.RootForm.mem_globalBasis_iff C n).mp h
    obtain ⟨y, hy, hay⟩ :=
      (IntegrableModule.RootForm.mk_ratFunc_smul_vector_mem_crystalImage_iff C n a).mp h4
    have h5 := eq_rat_of_mem_laurentSubalgebra
      ((IntegrableModule.RootForm.smul_vector_mem_dividedPowerSpan_iff C n _ a).mp h1)
      ((IntegrableModule.RootForm.bar_ratFunc_smul_vector_eq_iff C n a).mp h3) (c := 1) hy
      (by rw [map_one, hay])
    rw [h5, map_one]
  · rintro rfl
    rw [one_smul]
    exact vector_mem_globalBasis C n

/-- `-v_λ` does not belong to the lower global basis of `V(λ)`: the signs of its members are
fixed. -/
theorem neg_vector_not_mem_globalBasis :
    -IntegrableModule.RootForm.vector C n ∉ IntegrableModule.RootForm.globalBasis C n := by
  intro h
  have h1 : (-1 : RatFunc ℚ) • IntegrableModule.RootForm.vector C n ∈ IntegrableModule.RootForm.globalBasis C n := by
    rwa [neg_smul, one_smul]
  have h2 := (smul_vector_mem_globalBasis_iff C n (-1)).mp h1
  norm_num at h2

/-- `q • v_λ` does not belong to the lower global basis of `V(λ)`: its class modulo `q L(λ)` is
zero. -/
theorem X_smul_vector_not_mem_globalBasis :
    (RatFunc.X : RatFunc ℚ) • IntegrableModule.RootForm.vector C n ∉ IntegrableModule.RootForm.globalBasis C n := by
  intro h
  have h2 := (smul_vector_mem_globalBasis_iff C n _).mp h
  exact ratFunc_X_pow_ne_one (n := 1) one_ne_zero (by rw [pow_one, h2])

/-- `2 • v_λ` does not belong to the lower global basis of `V(λ)`: its class modulo `q L(λ)` is
not in `B(λ)`. -/
theorem two_smul_vector_not_mem_globalBasis :
    (2 : RatFunc ℚ) • IntegrableModule.RootForm.vector C n ∉ IntegrableModule.RootForm.globalBasis C n := by
  intro h
  have h2 := (smul_vector_mem_globalBasis_iff C n _).mp h
  norm_num at h2

/-- `(1 + q) • v_λ` does not belong to the lower global basis of `V(λ)`: the bar involution
sends it to `(1 + q⁻¹) • v_λ`. -/
theorem one_add_X_smul_vector_not_mem_globalBasis :
    (1 + RatFunc.X : RatFunc ℚ) • IntegrableModule.RootForm.vector C n ∉
      IntegrableModule.RootForm.globalBasis C n := by
  intro h
  have h2 := (smul_vector_mem_globalBasis_iff C n _).mp h
  exact RatFunc.X_ne_zero (add_eq_left.mp h2)

/-- `((1 + q + q²) / (1 + q²)) • v_λ` does not belong to the lower global basis of `V(λ)`: it is
fixed by the bar involution and has the class of `v_λ` modulo `q L(λ)`, but its coefficient is not
a Laurent polynomial in `q`. -/
theorem symmetric_quotient_smul_vector_not_mem_globalBasis :
    ((1 + RatFunc.X + RatFunc.X ^ 2) / (1 + RatFunc.X ^ 2) : RatFunc ℚ) •
      IntegrableModule.RootForm.vector C n ∉ IntegrableModule.RootForm.globalBasis C n :=
  fun h => symmetricQuotient_ne_one ((smul_vector_mem_globalBasis_iff C n _).mp h)

/-- For `λ = 0` the module `V(λ)` is the line spanned by `v_λ` and its lower global basis is
`{v_λ}`. -/
theorem globalBasis_eq_of_eq_zero (hn : ∀ i, n i = 0) :
    IntegrableModule.RootForm.globalBasis C n = {IntegrableModule.RootForm.vector C n} := by
  ext x
  rw [Set.mem_singleton_iff, IntegrableModule.eq_counit_smul_vector_of_eq_zero C n hn x,
    smul_vector_mem_globalBasis_iff]
  constructor
  · intro h
    rw [h, one_smul]
  · intro h
    have h1 := congrArg (IntegrableModule.counit C n) h
    rwa [IntegrableModule.RootForm.counit_ratFunc_smul_vector, IntegrableModule.counit_vector] at h1

/-! ### The canonical basis -/

/-- The highest weight vector `v_λ` belongs to Lusztig's canonical basis of `V(λ)`. -/
theorem vector_mem_canonicalBasis :
    IntegrableModule.RootForm.vector C n ∈ IntegrableModule.RootForm.canonicalBasis C n :=
  ⟨IntegrableModule.vector_ne_zero C n, 1, LusztigAlgebraB.one_mem_canonicalBasis C,
    (one_smul _ _).symm⟩

/-- `θ_i • v_λ` belongs to Lusztig's canonical basis of `V(λ)` when `⟨h_i, λ⟩ ≥ 1`. -/
theorem theta_smul_vector_mem_canonicalBasis (i : I) (hi : 1 ≤ n i) :
    LusztigAlgebraB.theta C i • IntegrableModule.RootForm.vector C n ∈
      IntegrableModule.RootForm.canonicalBasis C n :=
  ⟨IntegrableModule.theta_smul_vector_ne_zero C n hi, LusztigAlgebraB.theta C i,
    LusztigAlgebraB.theta_mem_canonicalBasis C i, rfl⟩

/-- The vectors `θ_i^(k) • v_λ` with `k ≤ ⟨h_i, λ⟩` belong to Lusztig's canonical basis of
`V(λ)`. -/
theorem dividedPower_smul_vector_mem_canonicalBasis (i : I) {k : ℕ} (hk : k ≤ n i) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (LusztigAlgebraB.theta C i) k • IntegrableModule.RootForm.vector C n ∈
        IntegrableModule.RootForm.canonicalBasis C n :=
  ⟨IntegrableModule.RootForm.dividedPower_theta_smul_vector_ne_zero C n i hk, _,
    LusztigAlgebraB.dividedPower_theta_mem_canonicalBasis C i k, rfl⟩

/-- `0` does not belong to Lusztig's canonical basis of `V(λ)`. -/
theorem zero_not_mem_canonicalBasis :
    (0 : IntegrableModule.RootForm C n) ∉ IntegrableModule.RootForm.canonicalBasis C n :=
  fun h => h.1 rfl

/-- When `⟨h_i, λ⟩ = 0` the vector `θ_i • v_λ` vanishes: the element `θ_i` of the canonical
basis of `f` gives no element of the canonical basis of `V(λ)`. -/
theorem theta_smul_vector_not_mem_canonicalBasis (i : I) (hi : n i = 0) :
    LusztigAlgebraB.theta C i • IntegrableModule.RootForm.vector C n ∉
      IntegrableModule.RootForm.canonicalBasis C n := by
  have h := IntegrableModule.RootForm.dividedPower_theta_smul_vector_eq_zero C n i (k := 1) (by omega)
  rw [dividedPower_one] at h
  rw [h]
  exact zero_not_mem_canonicalBasis C n

/-- The members of Lusztig's canonical basis of `V(λ)` are fixed by the bar involution. -/
theorem bar_eq_of_mem_canonicalBasis {x : IntegrableModule.RootForm C n}
    (hx : x ∈ IntegrableModule.RootForm.canonicalBasis C n) : IntegrableModule.RootForm.bar C n x = x := by
  obtain ⟨-, b, hb, rfl⟩ := hx
  rw [IntegrableModule.RootForm.bar_smul_vector, LusztigAlgebraB.bar_eq_of_mem_canonicalBasis C hb]

/-- The members of Lusztig's canonical basis of `V(λ)` lie in the form of `V(λ)` over
`ℤ[q, q⁻¹]`. -/
theorem mem_integralForm_of_mem_canonicalBasis {x : IntegrableModule.RootForm C n}
    (hx : x ∈ IntegrableModule.RootForm.canonicalBasis C n) :
    x ∈ IntegrableModule.RootForm.integralForm C n := by
  obtain ⟨-, b, hb, rfl⟩ := hx
  exact IntegrableModule.RootForm.smul_vector_mem_dividedPowerSpan C n _
    (LusztigAlgebraB.mem_integralForm_of_mem_canonicalBasis C hb)

/-- Among the scalar multiples of the highest weight vector only `v_λ` itself belongs to
Lusztig's canonical basis of `V(λ)`. -/
theorem smul_vector_mem_canonicalBasis_iff (a : RatFunc ℚ) :
    a • IntegrableModule.RootForm.vector C n ∈ IntegrableModule.RootForm.canonicalBasis C n ↔ a = 1 := by
  constructor
  · rintro ⟨h0, b, hb, hab⟩
    have h1 := congrArg (IntegrableModule.counit C n) hab
    rw [IntegrableModule.RootForm.counit_ratFunc_smul_vector, IntegrableModule.counit_smul_vector] at h1
    rcases LusztigAlgebraB.form_one_eq_zero_or_one_of_mem_canonicalBasis C hb with h2 | h2
    · rw [h2] at h1
      rw [h1, zero_smul] at h0
      exact absurd rfl h0
    · rw [h1, h2]
  · rintro rfl
    rw [one_smul]
    exact vector_mem_canonicalBasis C n

/-- `-v_λ` does not belong to Lusztig's canonical basis of `V(λ)`: the signs of its members are
fixed. -/
theorem neg_vector_not_mem_canonicalBasis :
    -IntegrableModule.RootForm.vector C n ∉ IntegrableModule.RootForm.canonicalBasis C n := by
  intro h
  have h1 : (-1 : RatFunc ℚ) • IntegrableModule.RootForm.vector C n ∈
      IntegrableModule.RootForm.canonicalBasis C n := by
    rwa [neg_smul, one_smul]
  have h2 := (smul_vector_mem_canonicalBasis_iff C n (-1)).mp h1
  norm_num at h2

/-- The highest weight vector belongs to both the canonical basis and the lower global basis of
`V(λ)`, and so does `θ_i • v_λ` when `⟨h_i, λ⟩ ≥ 1`. -/
theorem theta_smul_vector_mem_inter (i : I) (hi : 1 ≤ n i) :
    LusztigAlgebraB.theta C i • IntegrableModule.RootForm.vector C n ∈
      IntegrableModule.RootForm.canonicalBasis C n ∩ IntegrableModule.RootForm.globalBasis C n := by
  refine ⟨theta_smul_vector_mem_canonicalBasis C n i hi, ?_⟩
  have h := dividedPower_smul_vector_mem_globalBasis C n i (k := 1) hi
  rwa [dividedPower_one] at h

/-! ### Every Cartan datum -/

/-- The members of the lower global basis of `V(λ)`, through the crystal `B(λ)`: a vector `G` is
a member exactly when it lies in the form over `ℚ[q, q⁻¹]`, is fixed by the bar involution and
lies in `L(λ)` with its class in `L(λ) / q L(λ)` a member of `B(λ)`. -/
theorem mem_globalBasis_module_iff_crystal (G : IntegrableModule.RootForm C n) :
    G ∈ IntegrableModule.RootForm.globalBasis C n ↔ G ∈ IntegrableModule.RootForm.rationalForm C n ∧
      IntegrableModule.RootForm.bar C n G = G ∧ ∃ x : IntegrableModule.RootForm.crystalLattice C n,
        (x : IntegrableModule.RootForm C n) = G ∧
          Submodule.Quotient.mk x ∈ IntegrableModule.RootForm.crystal C n := by
  constructor
  · rintro ⟨h1, -, h3, h4⟩
    exact ⟨h1, h3, h4⟩
  · rintro ⟨h1, h3, x, rfl, hx⟩
    exact ⟨h1, x.2, h3, x, rfl, hx⟩

/-- For every Cartan datum and every `λ`, each member `b` of `B(λ)` is the class in
`L(λ) / q L(λ)` of exactly one member `G(b)` of the lower global basis of `V(λ)`. -/
theorem existsUnique_mem_globalBasis_module
    {b : ↥(IntegrableModule.RootForm.crystalLattice C n) ⧸
      Submodule.comap (IntegrableModule.RootForm.crystalLattice C n).subtype
        ((RatFunc.X : RatFunc ℚ) • IntegrableModule.RootForm.crystalLattice C n)}
    (hb : b ∈ IntegrableModule.RootForm.crystal C n) :
    ∃! G : IntegrableModule.RootForm.crystalLattice C n,
      (G : IntegrableModule.RootForm C n) ∈ IntegrableModule.RootForm.globalBasis C n ∧
        Submodule.Quotient.mk G = b := by
  refine Crystal.existsUnique_mk_eq_of_image_toAmbient (fun G hG => hG.2.1) ?_ hb
  rw [IntegrableModule.RootForm.image_toAmbient_crystal]
  exact ((global_basis_existence_of_globalInv (IntegrableModule.RootForm.loopOutput C)
    (LusztigAlgebraB.toSubmodule_rationalForm_le_iSup C) (LusztigAlgebraB.globalInv C)
    (IntegrableModule.RootForm.globalInv C)).2.2.2.2.2.2 n).2.1

/-- For every Cartan datum and every `λ`, Lusztig's canonical basis of `V(λ)` and Kashiwara's
lower global basis of `V(λ)` are the same set. -/
theorem canonicalBasis_module_eq_globalBasis :
    IntegrableModule.RootForm.canonicalBasis C n = IntegrableModule.RootForm.globalBasis C n := by
  have hR7 := global_basis_existence_of_globalInv (IntegrableModule.RootForm.loopOutput C)
    (LusztigAlgebraB.toSubmodule_rationalForm_le_iSup C) (LusztigAlgebraB.globalInv C)
    (IntegrableModule.RootForm.globalInv C)
  exact IntegrableModule.RootForm.canonicalBasis_eq_globalBasis_of C n hR7.2.1 (hR7.2.2.2.2.2.2 n).1
    (LusztigAlgebraB.canonicalBasis_eq_globalBasis (IntegrableModule.RootForm.loopOutput C)
    (LusztigAlgebraB.globalInv C))

/-- The lower global basis of `V(λ)` is the set of the nonzero vectors `G • v_λ`, for `G` in the
lower global basis of the negative part. -/
theorem globalBasis_module_eq_smul_vector :
    IntegrableModule.RootForm.globalBasis C n =
      {x | x ≠ 0 ∧ ∃ G ∈ LusztigAlgebraB.globalBasis C, x = G • IntegrableModule.RootForm.vector C n} := by
  rw [← canonicalBasis_module_eq_globalBasis C n,
    ← LusztigAlgebraB.canonicalBasis_eq_globalBasis (IntegrableModule.RootForm.loopOutput C)
      (LusztigAlgebraB.globalInv C)]
  rfl

/-- For every Cartan datum and every `λ` the lower global basis of `V(λ)` is a basis over
`ℚ(q)`: its members are linearly independent and span `V(λ)`. -/
theorem linearIndependent_and_span_globalBasis_module :
    LinearIndependent (RatFunc ℚ)
        (fun G : IntegrableModule.RootForm.globalBasis C n => (G : IntegrableModule.RootForm C n)) ∧
      Submodule.span (RatFunc ℚ) (IntegrableModule.RootForm.globalBasis C n) = ⊤ :=
  ((global_basis_existence_of_globalInv (IntegrableModule.RootForm.loopOutput C)
    (LusztigAlgebraB.toSubmodule_rationalForm_le_iSup C) (LusztigAlgebraB.globalInv C)
    (IntegrableModule.RootForm.globalInv C)).2.2.2.2.2.2 n).2.2.2.2

/-- For every Cartan datum and every `λ`, the members of Lusztig's canonical basis of `V(λ)` are
linearly independent over `ℚ(q)`. -/
theorem linearIndependent_canonicalBasis_module :
    LinearIndependent (RatFunc ℚ)
      (fun x : IntegrableModule.RootForm.canonicalBasis C n => (x : IntegrableModule.RootForm C n)) := by
  rw [canonicalBasis_module_eq_globalBasis C n]
  exact (linearIndependent_and_span_globalBasis_module C n).1

/-- For every Cartan datum and every `λ`, Lusztig's canonical basis of `V(λ)` spans `V(λ)` over
`ℚ(q)`: with the linear independence, it is a basis of `V(λ)`. -/
theorem span_canonicalBasis_module :
    Submodule.span (RatFunc ℚ) (IntegrableModule.RootForm.canonicalBasis C n) = ⊤ := by
  rw [canonicalBasis_module_eq_globalBasis C n]
  exact (linearIndependent_and_span_globalBasis_module C n).2

/-! ### Rank one -/

section RankOne

variable {I : Type*} [Unique I] (C : CartanDatum I)

/-- In rank one, over a ring `S` of scalars containing `q` and `q⁻¹`, the `S`-form of `f` lies
in the `S`-span of the divided powers `θ^(k)`. -/
theorem mem_span_dividedPower_of_mem_integralForm {R₀ : Type*} [CommRing R₀]
    {_ : Algebra R₀ (RatFunc ℚ)} (S : Subalgebra R₀ (RatFunc ℚ)) (hX : (RatFunc.X : RatFunc ℚ) ∈ S)
    (hX' : (RatFunc.X : RatFunc ℚ)⁻¹ ∈ S) {x : LusztigAlgebraB C}
    (hx : x ∈ LusztigAlgebraB.dividedPowerSubalgebra C S) :
    x ∈ Submodule.span S (Set.range fun k : ℕ =>
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
        (LusztigAlgebraB.theta C default) k) := by
  set W := Submodule.span S (Set.range fun k : ℕ =>
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
        (LusztigAlgebraB.theta C default) k) with hW
  have hv : ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default : (RatFunc ℚ)ˣ) :
      RatFunc ℚ) ∈ S := by
    rw [Units.val_pow_eq_pow_val]
    exact pow_mem hX _
  have hv' : (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)⁻¹ :
      (RatFunc ℚ)ˣ) : RatFunc ℚ) ∈ S := by
    rw [← inv_pow, Units.val_pow_eq_pow_val]
    exact pow_mem hX' _
  have hq : ∀ a b : ℕ,
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
        (LusztigAlgebraB.theta C default) a *
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
        (LusztigAlgebraB.theta C default) b ∈ W := fun a b => by
    rw [dividedPower_mul_dividedPower _ _
      (qFactorial_X_pow_ne_zero (C.d_pos default) (a + b))]
    exact W.smul_mem (⟨_, qBinomial_mem S _ hv hv' (a + b) a⟩ : S)
      (Submodule.subset_span ⟨a + b, rfl⟩)
  have h1 : ∀ a : ℕ, ∀ y ∈ W,
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
        (LusztigAlgebraB.theta C default) a * y ∈ W := by
    intro a y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b, rfl⟩ := hy
      exact hq a b
    | zero =>
      rw [mul_zero]
      exact zero_mem _
    | add y z _ _ hy hz =>
      rw [mul_add]
      exact add_mem hy hz
    | smul s y _ hy =>
      rw [mul_smul_comm]
      exact W.smul_mem s hy
  have h2 : ∀ x ∈ W, ∀ y ∈ W, x * y ∈ W := by
    intro x hx y hy
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      exact h1 a y hy
    | zero =>
      rw [zero_mul]
      exact zero_mem _
    | add x z _ _ hx hz =>
      rw [add_mul]
      exact add_mem hx hz
    | smul s x _ hx =>
      rw [smul_mul_assoc]
      exact W.smul_mem s hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, k, rfl⟩ := hx
    rw [Subsingleton.elim i default]
    exact Submodule.subset_span ⟨k, rfl⟩
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]
    refine W.smul_mem r (Submodule.subset_span ⟨0, ?_⟩)
    exact dividedPower_zero _ _
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact h2 x hx y hy

variable (n : I → ℕ)

/-- In rank one, over a ring `S` of scalars containing `q` and `q⁻¹`, the `S`-form of `V(λ)`
lies in the `S`-span of the vectors `θ^(k) • v_λ`. -/
theorem mem_span_dividedPower_smul_vector_of_mem_integralForm {R₀ : Type*} [CommRing R₀]
    {_ : Algebra R₀ (RatFunc ℚ)} (S : Subalgebra R₀ (RatFunc ℚ)) (hX : (RatFunc.X : RatFunc ℚ) ∈ S)
    (hX' : (RatFunc.X : RatFunc ℚ)⁻¹ ∈ S) {x : IntegrableModule.RootForm C n}
    (hx : x ∈ IntegrableModule.RootForm.dividedPowerSpan C n S) :
    x ∈ Submodule.span S (Set.range fun k : ℕ =>
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
        (LusztigAlgebraB.theta C default) k • IntegrableModule.RootForm.vector C n) := by
  obtain ⟨P, hP, rfl⟩ := IntegrableModule.RootForm.exists_smul_vector_of_mem_dividedPowerSpan C n S hx
  have hP' := mem_span_dividedPower_of_mem_integralForm C S hX hX' hP
  clear hP hx
  induction hP' using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨k, rfl⟩ := hP
    exact Submodule.subset_span ⟨k, rfl⟩
  | zero =>
    rw [zero_smul]
    exact zero_mem _
  | add P Q _ _ hP hQ =>
    rw [add_smul]
    exact add_mem hP hQ
  | smul s P _ hP =>
    have h : (s • P) • IntegrableModule.RootForm.vector C n = s • P • IntegrableModule.RootForm.vector C n :=
      smul_assoc (s : RatFunc ℚ) P (IntegrableModule.RootForm.vector C n)
    rw [h]
    exact Submodule.smul_mem _ s hP

/-- In rank one, for `k ≤ ⟨h, λ⟩`, the functional `x ↦ coefficient of v_λ in ẽ^k x` maps the
`S`-span of the vectors `θ^(m) • v_λ` into `S`. -/
theorem counit_kashiwaraE_pow_mem_of_mem_span {R₀ : Type*} [CommRing R₀]
    {_ : Algebra R₀ (RatFunc ℚ)} (S : Subalgebra R₀ (RatFunc ℚ)) {k : ℕ} (hk : k ≤ n default)
    {x : IntegrableModule.RootForm C n}
    (hx : x ∈ Submodule.span S (Set.range fun k : ℕ =>
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
        (LusztigAlgebraB.theta C default) k • IntegrableModule.RootForm.vector C n)) :
    IntegrableModule.counit C n ((IntegrableModule.RootForm.kashiwaraE C n default ^ k) x) ∈ S := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, rfl⟩ := hx
    beta_reduce
    rw [IntegrableModule.RootForm.RankOne.counit_kashiwaraE_pow_dividedPower_smul_vector C n _ hk]
    split_ifs
    · exact one_mem S
    · exact zero_mem S
  | zero =>
    rw [map_zero, map_zero]
    exact zero_mem S
  | add x y _ _ hx hy =>
    rw [map_add, map_add]
    exact add_mem hx hy
  | smul s x _ hx =>
    have h : s • x = (s : RatFunc ℚ) • x := rfl
    rw [h, map_smul, map_smul, smul_eq_mul]
    exact mul_mem s.2 hx

/-- In rank one the vectors `θ^(k) • v_λ` span `V(λ)` over `ℚ(q)`. -/
theorem mem_span_dividedPower_smul_vector (x : IntegrableModule.RootForm C n) :
    x ∈ Submodule.span (RatFunc ℚ) (Set.range fun k : ℕ =>
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
        (LusztigAlgebraB.theta C default) k • IntegrableModule.RootForm.vector C n) := by
  obtain ⟨P, rfl⟩ := IntegrableModule.exists_smul_vector C n x
  have hP : P ∈ Submodule.span (RatFunc ℚ) (Set.range fun n : ℕ =>
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
        (LusztigAlgebraB.theta C default) n) := by
    rw [LusztigAlgebraB.RankOne.span_dividedPower]
    exact Submodule.mem_top
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨k, rfl⟩ := hP
    exact Submodule.subset_span ⟨k, rfl⟩
  | zero =>
    rw [zero_smul]
    exact zero_mem _
  | add P Q _ _ hP hQ =>
    rw [add_smul]
    exact add_mem hP hQ
  | smul a P _ hP =>
    rw [smul_assoc]
    exact Submodule.smul_mem _ a hP

/-- In rank one, for `k ≤ ⟨h, λ⟩`, the functional `x ↦ coefficient of v_λ in ẽ^k x` intertwines
the bar involutions of `V(λ)` and of `ℚ(q)`. -/
theorem counit_kashiwaraE_pow_bar {k : ℕ} (hk : k ≤ n default) (x : IntegrableModule.RootForm C n) :
    IntegrableModule.counit C n ((IntegrableModule.RootForm.kashiwaraE C n default ^ k)
      (IntegrableModule.RootForm.bar C n x)) =
      ratFuncBar (IntegrableModule.counit C n
        ((IntegrableModule.RootForm.kashiwaraE C n default ^ k) x)) := by
  induction mem_span_dividedPower_smul_vector C n x using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, rfl⟩ := hx
    beta_reduce
    rw [IntegrableModule.RootForm.bar_dividedPower_smul_vector,
      IntegrableModule.RootForm.RankOne.counit_kashiwaraE_pow_dividedPower_smul_vector C n _ hk]
    split_ifs
    · rw [map_one]
    · rw [map_zero]
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, map_add, hx, hy, map_add, map_add, map_add]
  | smul a x _ hx =>
    rw [IntegrableModule.RootForm.bar_smul, map_smul, map_smul, hx, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul, map_mul]

/-- In rank one a vector of `V(λ)` is zero as soon as the coefficient of `v_λ` in `ẽ^k x`
vanishes for every `k ≤ ⟨h, λ⟩`. -/
theorem eq_zero_of_counit_kashiwaraE_pow_eq_zero {x : IntegrableModule.RootForm C n}
    (h : ∀ k ≤ n default,
      IntegrableModule.counit C n ((IntegrableModule.RootForm.kashiwaraE C n default ^ k) x) = 0) :
    x = 0 := by
  classical
  obtain ⟨c, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp
    (mem_span_dividedPower_smul_vector C n x)
  refine Finset.sum_eq_zero fun m hm0 => ?_
  beta_reduce
  rcases Nat.lt_or_ge (n default) m with hm | hm
  · rw [IntegrableModule.RootForm.dividedPower_theta_smul_vector_eq_zero C n default hm, smul_zero]
  · have hk := h m hm
    rw [Finsupp.sum, map_sum, map_sum] at hk
    simp only [map_smul,
      IntegrableModule.RootForm.RankOne.counit_kashiwaraE_pow_dividedPower_smul_vector C n _ hm,
      smul_eq_mul, mul_ite, mul_one, mul_zero] at hk
    rw [Finset.sum_ite_eq' c.support m, if_pos hm0] at hk
    rw [hk, zero_smul]

/-- For `𝔰𝔩₂`, that is for a Cartan datum on a one-element index set, the lower global basis
of `V(λ)` is the set of the vectors `θ^(k) • v_λ` with `k ≤ ⟨h, λ⟩`. -/
theorem globalBasis_module_eq_of_unique :
    IntegrableModule.RootForm.globalBasis C n = (fun k : ℕ =>
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
        (LusztigAlgebraB.theta C default) k • IntegrableModule.RootForm.vector C n) ''
      {k | k ≤ n default} := by
  ext G
  constructor
  · intro h
    obtain ⟨h1, -, h3, h4⟩ := (IntegrableModule.RootForm.mem_globalBasis_iff C n).mp h
    rw [IntegrableModule.RootForm.crystalImage_eq_of_unique] at h4
    obtain ⟨m, hm, h4⟩ := h4
    have hm' := (Submodule.Quotient.eq _).mp h4.symm
    refine ⟨m, hm, ?_⟩
    symm
    rw [← sub_eq_zero]
    refine eq_zero_of_counit_kashiwaraE_pow_eq_zero C n fun k hk => ?_
    obtain ⟨y, hy, hxy⟩ := IntegrableModule.RootForm.counit_kashiwaraE_pow_of_mem_smul C n default k hm'
    rw [map_sub, map_sub,
      IntegrableModule.RootForm.RankOne.counit_kashiwaraE_pow_dividedPower_smul_vector C n _ hk] at hxy ⊢
    have hA := counit_kashiwaraE_pow_mem_of_mem_span C n _ hk
      (mem_span_dividedPower_smul_vector_of_mem_integralForm C n _ (X_mem_laurentSubalgebra ℚ)
        (inv_X_mem_laurentSubalgebra ℚ) h1)
    have hbar : ratFuncBar (IntegrableModule.counit C n
        ((IntegrableModule.RootForm.kashiwaraE C n default ^ k) G)) =
        IntegrableModule.counit C n ((IntegrableModule.RootForm.kashiwaraE C n default ^ k) G) := by
      rw [← counit_kashiwaraE_pow_bar C n hk, h3]
    have h5 := eq_rat_of_mem_laurentSubalgebra hA hbar (c := if m = k then 1 else 0) hy (by
      rw [← hxy]
      split_ifs <;> simp)
    rw [h5]
    split_ifs <;> simp
  · rintro ⟨k, hk, rfl⟩
    exact dividedPower_smul_vector_mem_globalBasis C n default hk

/-- For `𝔰𝔩₂`, the lower global basis of `V(λ)` spans it over `ℚ(q)`. -/
theorem span_globalBasis_module_of_unique :
    Submodule.span (RatFunc ℚ) (IntegrableModule.RootForm.globalBasis C n) = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  refine Submodule.span_le.mpr ?_ (mem_span_dividedPower_smul_vector C n x)
  rintro _ ⟨k, rfl⟩
  rcases Nat.lt_or_ge (n default) k with hk | hk
  · beta_reduce
    rw [IntegrableModule.RootForm.dividedPower_theta_smul_vector_eq_zero C n default hk]
    exact zero_mem _
  · exact Submodule.subset_span (dividedPower_smul_vector_mem_globalBasis C n default hk)

/-- For `𝔰𝔩₂`, Lusztig's canonical basis of `V(λ)` is the set of the vectors `θ^(k) • v_λ` with
`k ≤ ⟨h, λ⟩`. -/
theorem canonicalBasis_module_eq_of_unique :
    IntegrableModule.RootForm.canonicalBasis C n = (fun k : ℕ =>
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
        (LusztigAlgebraB.theta C default) k • IntegrableModule.RootForm.vector C n) ''
      {k | k ≤ n default} := by
  ext x
  constructor
  · rintro ⟨h0, b, hb, rfl⟩
    rw [LusztigAlgebraB.RankOne.canonicalBasis_eq] at hb
    obtain ⟨k, rfl⟩ := hb
    refine ⟨k, ?_, rfl⟩
    by_contra hk
    exact h0 (IntegrableModule.RootForm.dividedPower_theta_smul_vector_eq_zero C n default
      (Nat.lt_of_not_ge hk))
  · rintro ⟨k, hk, rfl⟩
    exact dividedPower_smul_vector_mem_canonicalBasis C n default hk

/-- The comparison of Lusztig's canonical basis with Kashiwara's lower global basis, for the
modules `V(λ)` of `𝔰𝔩₂`: the two are the same set. -/
theorem canonicalBasis_module_eq_globalBasis_of_unique :
    IntegrableModule.RootForm.canonicalBasis C n = IntegrableModule.RootForm.globalBasis C n := by
  rw [canonicalBasis_module_eq_of_unique, globalBasis_module_eq_of_unique]

end RankOne

/-! ### Finite type -/

section Extremal

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) (n : I → ℕ)

/-- In finite type the lower global basis contains a lowest weight vector (Kamnitzer and Tingley,
Comment 5.10): one of its members is killed by every `F_j`. -/
theorem exists_mem_globalBasis_forall_opF_eq_zero (hC : C.IsFiniteType) :
    ∃ b ∈ IntegrableModule.RootForm.globalBasis C n, ∀ j, IntegrableModule.opF C n j b = 0 := by
  obtain ⟨l, hl⟩ := (CartanDatum.exists_isLongestWord_iff C).2 hC
  obtain ⟨x, hx, hS⟩ := IntegrableModule.RootForm.exists_mem_globalBasis_prod_map_braidOp_eq_vector
    C n hC hl.1
  exact ⟨x, hx, fun j =>
    IntegrableModule.RootForm.opF_eq_zero_of_prod_map_braidOp_eq_vector C n hC hl hS j⟩

end Extremal

end RootFormGlobal

end QuantumGroup
