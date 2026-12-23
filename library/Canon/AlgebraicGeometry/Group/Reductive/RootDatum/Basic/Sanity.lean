import Canon.AlgebraicGeometry.Group.Reductive.RootDatum.Basic

open TensorProduct RootPairing

noncomputable section

namespace RootDatumBasicSanity

/-- The multiplication pairing `ℤ × ℤ → ℤ` is perfect. -/
instance mulPerfPairInt : (LinearMap.mul ℤ ℤ).IsPerfPair where
  bijective_left := ⟨fun x y h => by simpa using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring (by simp)⟩⟩
  bijective_right := ⟨fun x y h => by simpa using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring (by simp)⟩⟩

/-- Roots `±2` of `SL₂`. -/
def sl2Root : Fin 2 ↪ ℤ :=
  ⟨![2, -2], fun i j h => by fin_cases i <;> fin_cases j <;> simp_all⟩

/-- Coroots `±1` of `SL₂`. -/
def sl2Coroot : Fin 2 ↪ ℤ :=
  ⟨![1, -1], fun i j h => by fin_cases i <;> fin_cases j <;> simp_all⟩

@[simp] lemma sl2Root_apply (i : Fin 2) : sl2Root i = ![2, -2] i := rfl
@[simp] lemma sl2Coroot_apply (i : Fin 2) : sl2Coroot i = ![1, -1] i := rfl

/-- The root datum of `SL₂`. -/
def sl2 : RootPairing (Fin 2) ℤ ℤ ℤ where
  toLinearMap := LinearMap.mul ℤ ℤ
  root := sl2Root
  coroot := sl2Coroot
  root_coroot_two i := by fin_cases i <;> norm_num
  reflectionPerm _ := Equiv.swap 0 1
  reflectionPerm_root i j := by
    fin_cases i <;> fin_cases j <;> norm_num [Equiv.swap_apply_def]
  reflectionPerm_coroot i j := by
    fin_cases i <;> fin_cases j <;> norm_num [Equiv.swap_apply_def]

/-- The base `Δ = {2}` of `SL₂`. -/
def sl2Base : sl2.Base where
  support := {0}
  linearIndepOn_root := by simp [sl2]
  linearIndepOn_coroot := by simp [sl2]
  root_mem_or_neg_mem i := by
    fin_cases i
    · exact Or.inl (AddSubmonoid.subset_closure (Set.mem_image_of_mem _ (by simp)))
    · exact Or.inr (AddSubmonoid.subset_closure ⟨0, by simp, by simp [sl2]⟩)
  coroot_mem_or_neg_mem i := by
    fin_cases i
    · exact Or.inl (AddSubmonoid.subset_closure (Set.mem_image_of_mem _ (by simp)))
    · exact Or.inr (AddSubmonoid.subset_closure ⟨0, by simp, by simp [sl2]⟩)

/-- The root datum of the split torus `𝔾_m`: `X = Y = ℤ`, no roots. -/
def torus : RootPairing Empty ℤ ℤ ℤ where
  toLinearMap := LinearMap.mul ℤ ℤ
  root := ⟨isEmptyElim, fun a => isEmptyElim a⟩
  coroot := ⟨isEmptyElim, fun a => isEmptyElim a⟩
  root_coroot_two := isEmptyElim
  reflectionPerm := isEmptyElim
  reflectionPerm_root := isEmptyElim
  reflectionPerm_coroot := isEmptyElim

/-- The empty base of `𝔾_m`. -/
def torusBase : torus.Base where
  support := ∅
  linearIndepOn_root := by simp
  linearIndepOn_coroot := by simp
  root_mem_or_neg_mem := isEmptyElim
  coroot_mem_or_neg_mem := isEmptyElim

/-- The standard pairing `⟨x, y⟩ = x₁ y₁ + x₂ y₂` on `ℤ²`. -/
def dot : ℤ × ℤ →ₗ[ℤ] ℤ × ℤ →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ (fun x y => x.1 * y.1 + x.2 * y.2) (fun _ _ _ => by simp; ring)
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)

@[simp] lemma dot_apply (x y : ℤ × ℤ) : dot x y = x.1 * y.1 + x.2 * y.2 := rfl

lemma dot_flip : dot.flip = dot := by
  ext <;> simp [mul_comm]

lemma dot_bijective : Function.Bijective dot := by
  refine ⟨fun x y h => ?_, fun f => ⟨(f (1, 0), f (0, 1)), ?_⟩⟩
  · have h1 := LinearMap.congr_fun h (1, 0)
    have h2 := LinearMap.congr_fun h (0, 1)
    simp at h1 h2
    exact Prod.ext h1 h2
  · ext <;> simp

/-- The standard pairing on `ℤ²` is perfect. -/
instance dotPerfPair : dot.IsPerfPair where
  bijective_left := dot_bijective
  bijective_right := by rw [dot_flip]; exact dot_bijective

/-- Roots of `A₂`: `α, β, α + β, -α, -β, -(α + β)`. -/
def a2Root : Fin 6 ↪ ℤ × ℤ :=
  ⟨![(1, 0), (0, 1), (1, 1), (-1, 0), (0, -1), (-1, -1)], by decide⟩

/-- Coroots of `A₂`. -/
def a2Coroot : Fin 6 ↪ ℤ × ℤ :=
  ⟨![(2, -1), (-1, 2), (1, 1), (-2, 1), (1, -2), (-1, -1)], by decide⟩

/-- The reflections of `A₂` as permutations of the six roots. -/
def a2Perm : Fin 6 → Equiv.Perm (Fin 6) :=
  ![Equiv.swap 0 3 * Equiv.swap 1 2 * Equiv.swap 4 5,
    Equiv.swap 1 4 * Equiv.swap 0 2 * Equiv.swap 3 5,
    Equiv.swap 2 5 * Equiv.swap 0 4 * Equiv.swap 1 3,
    Equiv.swap 0 3 * Equiv.swap 1 2 * Equiv.swap 4 5,
    Equiv.swap 1 4 * Equiv.swap 0 2 * Equiv.swap 3 5,
    Equiv.swap 2 5 * Equiv.swap 0 4 * Equiv.swap 1 3]

/-- The root datum of type `A₂` (of `PGL₃`). -/
def a2 : RootPairing (Fin 6) ℤ (ℤ × ℤ) (ℤ × ℤ) where
  toLinearMap := dot
  root := a2Root
  coroot := a2Coroot
  root_coroot_two i := by fin_cases i <;> decide
  reflectionPerm := a2Perm
  reflectionPerm_root i j := by fin_cases i <;> fin_cases j <;> decide
  reflectionPerm_coroot i j := by fin_cases i <;> fin_cases j <;> decide

lemma a2_root_mem_closure {s : Set (ℤ × ℤ)} (h0 : a2.root 0 ∈ AddSubmonoid.closure s)
    (h1 : a2.root 1 ∈ AddSubmonoid.closure s) (i : Fin 6) :
    a2.root i ∈ AddSubmonoid.closure s ∨ -a2.root i ∈ AddSubmonoid.closure s := by
  have h2 : a2.root 2 = a2.root 0 + a2.root 1 := by decide
  have h3 : -a2.root 3 = a2.root 0 := by decide
  have h4 : -a2.root 4 = a2.root 1 := by decide
  have h5 : -a2.root 5 = a2.root 0 + a2.root 1 := by decide
  fin_cases i
  · exact Or.inl h0
  · exact Or.inl h1
  · exact Or.inl (h2 ▸ add_mem h0 h1)
  · exact Or.inr (h3 ▸ h0)
  · exact Or.inr (h4 ▸ h1)
  · exact Or.inr (h5 ▸ add_mem h0 h1)

lemma a2_coroot_mem_closure {s : Set (ℤ × ℤ)} (h0 : a2.coroot 0 ∈ AddSubmonoid.closure s)
    (h1 : a2.coroot 1 ∈ AddSubmonoid.closure s) (i : Fin 6) :
    a2.coroot i ∈ AddSubmonoid.closure s ∨ -a2.coroot i ∈ AddSubmonoid.closure s := by
  have h2 : a2.coroot 2 = a2.coroot 0 + a2.coroot 1 := by decide
  have h3 : -a2.coroot 3 = a2.coroot 0 := by decide
  have h4 : -a2.coroot 4 = a2.coroot 1 := by decide
  have h5 : -a2.coroot 5 = a2.coroot 0 + a2.coroot 1 := by decide
  fin_cases i
  · exact Or.inl h0
  · exact Or.inl h1
  · exact Or.inl (h2 ▸ add_mem h0 h1)
  · exact Or.inr (h3 ▸ h0)
  · exact Or.inr (h4 ▸ h1)
  · exact Or.inr (h5 ▸ add_mem h0 h1)

/-- The base `Δ = {α, β}` of `A₂`. -/
def a2Base : a2.Base where
  support := {0, 1}
  linearIndepOn_root := by
    rw [Finset.coe_insert, Finset.coe_singleton, LinearIndepOn.pair_iff _ (by decide)]
    intro c d h
    simp [a2, a2Root] at h
    exact h
  linearIndepOn_coroot := by
    rw [Finset.coe_insert, Finset.coe_singleton, LinearIndepOn.pair_iff _ (by decide)]
    intro c d h
    simp [a2, a2Coroot] at h
    omega
  root_mem_or_neg_mem := a2_root_mem_closure
    (AddSubmonoid.subset_closure ⟨0, by simp, rfl⟩)
    (AddSubmonoid.subset_closure ⟨1, by simp, rfl⟩)
  coroot_mem_or_neg_mem := a2_coroot_mem_closure
    (AddSubmonoid.subset_closure ⟨0, by simp, rfl⟩)
    (AddSubmonoid.subset_closure ⟨1, by simp, rfl⟩)

@[simp] lemma a2_toLinearMap : a2.toLinearMap = dot := rfl
@[simp] lemma a2_root_zero : a2.root 0 = (1, 0) := rfl
@[simp] lemma a2_root_one : a2.root 1 = (0, 1) := rfl
@[simp] lemma a2_root_two : a2.root 2 = (1, 1) := rfl
@[simp] lemma a2_coroot_zero : a2.coroot 0 = (2, -1) := rfl
@[simp] lemma a2_coroot_one : a2.coroot 1 = (-1, 2) := rfl
@[simp] lemma a2_coroot_two : a2.coroot 2 = (1, 1) := rfl

/-- The simple root `α` of `A₂`, i.e. the parabolic `P_α ⊋ B` with Levi quotient `GL₂`. -/
def alphaA2 : a2Base.support := ⟨0, by simp [a2Base]⟩

lemma image_alphaA2 :
    a2.root '' (Subtype.val '' ({alphaA2} : Set a2Base.support)) = {a2.root 0} := by
  simp [alphaA2]

/-- Positivity is read off the coefficients on the simple roots. -/
lemma isPos_iff_of_eq_sum {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} (b : P.Base) {i : ι} {f : ι → ℤ}
    (h : P.root i = ∑ j ∈ b.support, f j • P.root j) :
    b.IsPos i ↔ 0 < ∑ j ∈ b.support, f j := by
  rw [Base.isPos_iff, Base.height_eq_sum h]

lemma sl2_isPos_zero : sl2Base.IsPos 0 := Base.isPos_of_mem_support (by simp [sl2Base])

lemma sl2_not_isPos_one : ¬ sl2Base.IsPos 1 := by
  rw [isPos_iff_of_eq_sum sl2Base (f := fun _ => -1) (by simp [sl2Base, sl2])]
  simp [sl2Base]

lemma a2_isPos_zero : a2Base.IsPos 0 := Base.isPos_of_mem_support (by simp [a2Base])
lemma a2_isPos_one : a2Base.IsPos 1 := Base.isPos_of_mem_support (by simp [a2Base])
lemma a2_isPos_two : a2Base.IsPos 2 := a2_isPos_zero.add a2_isPos_one (by decide)

lemma a2_not_isPos {i : Fin 6} (c : ℤ × ℤ) (hc : c.1 + c.2 < 0)
    (h : a2.root i = c.1 • a2.root 0 + c.2 • a2.root 1) : ¬ a2Base.IsPos i := by
  rw [isPos_iff_of_eq_sum a2Base (f := ![c.1, c.2, 0, 0, 0, 0])]
  · simp [a2Base]; omega
  · rw [show a2Base.support = {0, 1} from rfl, Finset.sum_pair (by decide)]
    simpa using h

lemma a2_not_isPos_three : ¬ a2Base.IsPos 3 := a2_not_isPos (-1, 0) (by decide) (by decide)
lemma a2_not_isPos_four : ¬ a2Base.IsPos 4 := a2_not_isPos (0, -1) (by decide) (by decide)
lemma a2_not_isPos_five : ¬ a2Base.IsPos 5 := a2_not_isPos (-1, -1) (by decide) (by decide)

/-- `SL₂` is semisimple and simply connected: its coroot `1` spans `X_*(T) = ℤ`.
Catalogue: rt-def-root-theoretic-setup-g-borel-cartan-abstract-cartan-weight-l. -/
theorem isSemisimpleSimplyConnected_sl2 : sl2.IsSemisimpleSimplyConnected := by
  refine eq_top_iff.2 fun x _ => ?_
  have h1 : (1 : ℤ) ∈ sl2.corootSpan ℤ := Submodule.subset_span ⟨0, rfl⟩
  simpa using Submodule.smul_mem _ x h1

/-- Non-instance: `PGL₂` is not simply connected: its coroots `±2` span `2ℤ ≠ ℤ`.
Catalogue: rt-def-root-theoretic-setup-g-borel-cartan-abstract-cartan-weight-l. -/
theorem not_isSemisimpleSimplyConnected_pgl2 : ¬ sl2.flip.IsSemisimpleSimplyConnected := by
  intro h
  have hle : sl2.flip.corootSpan ℤ ≤ Ideal.span {(2 : ℤ)} := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact Ideal.mem_span_singleton.2 ⟨1, by simp [sl2]⟩
    · exact Ideal.mem_span_singleton.2 ⟨-1, by simp [sl2]⟩
  have h1 := Ideal.mem_span_singleton.1 (hle (h ▸ Submodule.mem_top : (1 : ℤ) ∈ _))
  norm_num at h1

/-- Degenerate case: the torus `𝔾_m` is not semisimple (no coroots, `X_*(T) = ℤ`).
Catalogue: rt-def-root-theoretic-setup-g-borel-cartan-abstract-cartan-weight-l. -/
theorem not_isSemisimpleSimplyConnected_torus : ¬ torus.IsSemisimpleSimplyConnected := by
  intro h
  have h1 : (1 : ℤ) ∈ torus.corootSpan ℤ := h ▸ Submodule.mem_top
  simp only [RootPairing.corootSpan, Set.range_eq_empty, Submodule.span_empty,
    Submodule.mem_bot] at h1
  exact one_ne_zero h1

/-- `Q⁺` of `SL₂` contains the positive root `2`.
Catalogue: rt-def-root-theoretic-setup-g-borel-cartan-abstract-cartan-weight-l. -/
theorem two_mem_positiveRootMonoid_sl2 : (2 : ℤ) ∈ sl2Base.positiveRootMonoid :=
  AddSubmonoid.subset_closure ⟨0, sl2_isPos_zero, rfl⟩

/-- Non-instance: the negative root `-2` is not in `Q⁺` of `SL₂` (`Q⁺ = 2ℕ`).
Catalogue: rt-def-root-theoretic-setup-g-borel-cartan-abstract-cartan-weight-l. -/
theorem neg_two_notMem_positiveRootMonoid_sl2 : (-2 : ℤ) ∉ sl2Base.positiveRootMonoid := by
  intro h
  have hs : sl2.root '' {i | sl2Base.IsPos i} = {2} := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      fin_cases i
      · rfl
      · exact absurd hi sl2_not_isPos_one
    · rintro rfl
      exact ⟨0, sl2_isPos_zero, rfl⟩
  rw [Base.positiveRootMonoid, hs, AddSubmonoid.mem_closure_singleton] at h
  obtain ⟨n, hn⟩ := h
  simp only [nsmul_eq_mul] at hn
  omega

open Classical in
/-- For `SL₂`, `2ρ = α = 2`.
Catalogue: rt-not-weyl-vector. -/
theorem sumPositiveRoots_sl2 : sl2Base.sumPositiveRoots = 2 := by
  rw [Base.sumPositiveRoots, Finset.sum_filter, Fin.sum_univ_two, if_pos sl2_isPos_zero,
    if_neg sl2_not_isPos_one]
  decide

open Classical in
/-- For `A₂`, `2ρ = 2α + 2β = (2, 2)`; not `α + β` (sum of simple roots), not `0`.
Catalogue: rt-not-weyl-vector. -/
theorem sumPositiveRoots_a2 : a2Base.sumPositiveRoots = (2, 2) := by
  rw [Base.sumPositiveRoots, Finset.sum_filter, Fin.sum_univ_six, if_pos a2_isPos_zero,
    if_pos a2_isPos_one, if_pos a2_isPos_two, if_neg a2_not_isPos_three,
    if_neg a2_not_isPos_four, if_neg a2_not_isPos_five]
  decide

/-- For `SL₂`, `ρ = ½ · 2 = 1 ⊗ 1` (a weight: `SL₂` is simply connected).
Catalogue: rt-not-weyl-vector. -/
theorem rationalWeylVector_sl2 : sl2Base.rationalWeylVector = (1 : ℚ) ⊗ₜ[ℤ] (1 : ℤ) := by
  rw [Base.rationalWeylVector, sumPositiveRoots_sl2,
    show (2 : ℤ) = (2 : ℤ) • (1 : ℤ) by norm_num, ← TensorProduct.smul_tmul]
  congr 1
  norm_num

/-- The base `Δ = {1}` of `PGL₂` (the dual of `SL₂`: roots `±1`, coroots `±2`). -/
def pgl2Base : sl2.flip.Base := sl2Base.flip

open Classical in
/-- For `PGL₂`, `2ρ = α = 1`.
Catalogue: rt-not-weyl-vector. -/
theorem sumPositiveRoots_pgl2 : pgl2Base.sumPositiveRoots = 1 := by
  have h0 : pgl2Base.IsPos 0 := Base.isPos_of_mem_support (by simp [pgl2Base, sl2Base])
  have h1 : ¬ pgl2Base.IsPos 1 := by
    rw [isPos_iff_of_eq_sum pgl2Base (f := fun _ => -1) (by simp [pgl2Base, sl2Base, sl2])]
    simp [pgl2Base, sl2Base]
  rw [Base.sumPositiveRoots, Finset.sum_filter, Fin.sum_univ_two, if_pos h0, if_neg h1]
  simp [sl2]

/-- For `PGL₂`, `ρ = ½ ⊗ 1`.
Catalogue: rt-not-weyl-vector. -/
theorem rationalWeylVector_pgl2 : pgl2Base.rationalWeylVector = (1 / 2 : ℚ) ⊗ₜ[ℤ] (1 : ℤ) := by
  rw [Base.rationalWeylVector, sumPositiveRoots_pgl2]

/-- Non-instance: for `PGL₂`, `ρ = ½ ⊗ 1` is not the image `1 ⊗ x` of a weight `x ∈ X = ℤ`
(`PGL₂` is not simply connected; the reason `ρ` lives in `X ⊗ ℚ`).
Catalogue: rt-not-weyl-vector. -/
theorem rationalWeylVector_pgl2_ne_one_tmul (x : ℤ) :
    pgl2Base.rationalWeylVector ≠ (1 : ℚ) ⊗ₜ[ℤ] x := by
  intro hx
  have h := congrArg (TensorProduct.rid ℤ ℚ) (rationalWeylVector_pgl2.symm.trans hx)
  simp only [TensorProduct.rid_tmul, one_smul, zsmul_eq_mul, mul_one] at h
  have h2 : (2 * x : ℚ) = 1 := by rw [← h]; norm_num
  have h3 : 2 * x = 1 := by exact_mod_cast h2
  omega

/-- Degenerate case: for a torus (no roots) `2ρ = 0`.
Catalogue: rt-not-weyl-vector. -/
theorem sumPositiveRoots_torus : torusBase.sumPositiveRoots = 0 := by
  simp [Base.sumPositiveRoots]

/-- Degenerate case: for a torus (no roots) `ρ = 0`.
Catalogue: rt-not-weyl-vector. -/
theorem rationalWeylVector_torus : torusBase.rationalWeylVector = 0 := by
  rw [Base.rationalWeylVector, sumPositiveRoots_torus, TensorProduct.tmul_zero]

/-- Agreement: over `ℤ`, `sumPositiveRoots` is `RootPairing.Base.twoRho` of
`Canon.LinearAlgebra.RootSystem.Parity`.
Catalogue: rt-not-weyl-vector. -/
theorem sumPositiveRoots_eq_twoRho {ι M N : Type*} [Fintype ι] [AddCommGroup M] [AddCommGroup N]
    {P : RootDatum ι M N} (b : P.Base) : b.sumPositiveRoots = b.twoRho :=
  rfl

open Classical in
/-- For `A₂`, `⟨ρ, α̌⟩ = 1, 1, 2` on the positive coroots, so `R = 2`.
Catalogue: rt-not-constant-r. -/
theorem rhoCorootProduct_a2 : a2Base.rhoCorootProduct = 2 := by
  rw [Base.rhoCorootProduct, sumPositiveRoots_a2, Finset.prod_filter, Fin.prod_univ_six,
    if_pos a2_isPos_zero, if_pos a2_isPos_one, if_pos a2_isPos_two, if_neg a2_not_isPos_three,
    if_neg a2_not_isPos_four, if_neg a2_not_isPos_five]
  simp only [a2_toLinearMap, a2_coroot_zero, a2_coroot_one, a2_coroot_two, dot_apply]
  norm_num

open Classical in
/-- For `SL₂`, `R = ⟨ρ, α̌⟩ = 1`.
Catalogue: rt-not-constant-r. -/
theorem rhoCorootProduct_sl2 : sl2Base.rhoCorootProduct = 1 := by
  rw [Base.rhoCorootProduct, sumPositiveRoots_sl2, Finset.prod_filter, Fin.prod_univ_two,
    if_pos sl2_isPos_zero, if_neg sl2_not_isPos_one]
  norm_num [sl2]

/-- Degenerate case: for a torus (no roots) `R = 1`, the empty product.
Catalogue: rt-not-constant-r. -/
theorem rhoCorootProduct_torus : torusBase.rhoCorootProduct = 1 := by
  simp [Base.rhoCorootProduct]

/-- For `A₂` and `P = P_α` (Levi `GL₂`), `2ρ_P = 2ρ − α = α + 2β = (1, 2)`.
Catalogue: rt-def-weight-2-p-associated-parabolic-subgroup. -/
theorem sumNilradicalRoots_a2 : a2Base.sumNilradicalRoots {alphaA2} = (1, 2) := by
  have h1 : a2.root 1 ∉ Submodule.span ℤ {a2.root 0} := by
    rw [Submodule.mem_span_singleton]
    rintro ⟨a, ha⟩
    have := congrArg Prod.snd ha
    simp at this
  have h2 : a2.root 2 ∉ Submodule.span ℤ {a2.root 0} := by
    rw [Submodule.mem_span_singleton]
    rintro ⟨a, ha⟩
    have := congrArg Prod.snd ha
    simp at this
  rw [Base.sumNilradicalRoots, Base.sumLeviPositiveRoots, image_alphaA2, sumPositiveRoots_a2]
  simp only [Finset.sum_filter, Fin.sum_univ_six, a2_isPos_zero, a2_isPos_one, a2_isPos_two,
    a2_not_isPos_three, a2_not_isPos_four, a2_not_isPos_five, Submodule.mem_span_singleton_self,
    h1, h2, and_true, and_false, false_and, if_true, if_false, add_zero]
  decide

/-- Degenerate case: for `P = B` (`Θ = ∅`, Levi `T`) `2ρ_P = 2ρ`.
Catalogue: rt-def-weight-2-p-associated-parabolic-subgroup. -/
theorem sumNilradicalRoots_empty {ι M N : Type*} [Fintype ι] [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} (b : P.Base) : b.sumNilradicalRoots ∅ = b.sumPositiveRoots := by
  rw [Base.sumNilradicalRoots, sub_eq_self, Base.sumLeviPositiveRoots]
  refine Finset.sum_eq_zero fun i hi => ?_
  simp only [Set.image_empty, Submodule.span_empty, Submodule.mem_bot, Finset.mem_filter] at hi
  exact absurd hi.2.2 (P.ne_zero i)

/-- The degree `χ ↦ ⟨χ, (0, 1)⟩` on `Hom(P_α, 𝔾_m) = ℤ (1, 2)` of `A₂`. -/
def lA2 : Module.Dual ℤ (a2Base.leviCharacters {alphaA2}) :=
  (dot.flip (0, 1)).domRestrict _

/-- The degree `χ ↦ ⟨χ, (1, -1)⟩`, negative on the generator `(1, 2)` of `Hom(P_α, 𝔾_m)`. -/
def lA2' : Module.Dual ℤ (a2Base.leviCharacters {alphaA2}) :=
  (dot.flip (1, -1)).domRestrict _

/-- Degenerate case: for `P = G` (`Θ = Δ`) every degree is strictly dominant (no condition).
Catalogue: rt-def-strictly-dominant-degree. -/
theorem isStrictlyDominant_univ {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} (b : P.Base) (l : Module.Dual ℤ (b.leviCharacters Set.univ)) :
    b.IsStrictlyDominant Set.univ l :=
  fun i hi => absurd (Set.mem_univ i) hi

/-- Non-instance: the zero degree is not strictly dominant when some simple root is outside `Θ`.
Catalogue: rt-def-strictly-dominant-degree. -/
theorem not_isStrictlyDominant_zero {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} (b : P.Base) (Θ : Set b.support) (i : b.support) (hi : i ∉ Θ) :
    ¬ b.IsStrictlyDominant Θ 0 := by
  intro h
  obtain ⟨n, χ, -, -, hχ⟩ := h i hi
  simp at hχ

/-- For `A₂`, `P = P_α`, the degree `⟨·, (0, 1)⟩` is strictly dominant: `p(β) = ½ (1, 2)`
(`2β − (1, 2) = −α`) and `⟨(1, 2), (0, 1)⟩ = 2 > 0`.
Catalogue: rt-def-strictly-dominant-degree. -/
theorem isStrictlyDominant_a2 : a2Base.IsStrictlyDominant {alphaA2} lA2 := by
  rintro ⟨j, hj⟩ hi
  have hj' : j = 0 ∨ j = 1 := by simpa [a2Base] using hj
  rcases hj' with rfl | rfl
  · exact (hi rfl).elim
  have hmem : ((1, 2) : ℤ × ℤ) ∈ a2Base.leviCharacters {alphaA2} := by
    simp only [Base.leviCharacters, Submodule.mem_iInf, Set.mem_singleton_iff, forall_eq,
      LinearMap.mem_ker, LinearMap.flip_apply, alphaA2, a2_toLinearMap, a2_coroot_zero, dot_apply]
    norm_num
  refine ⟨2, ⟨(1, 2), hmem⟩, two_pos, ?_, ?_⟩
  · rw [image_alphaA2]
    exact Submodule.mem_span_singleton.2 ⟨-1, by norm_num⟩
  · simp [lA2]

/-- Non-instance: for `A₂`, `P = P_α`, the degree `⟨·, (1, -1)⟩` is not strictly dominant:
`p(β) = ½ (1, 2)` has degree `-½`. (It would be if `Hom(P, 𝔾_m)` were all of `X`.)
Catalogue: rt-def-strictly-dominant-degree. -/
theorem not_isStrictlyDominant_a2 : ¬ a2Base.IsStrictlyDominant {alphaA2} lA2' := by
  intro h
  obtain ⟨n, ⟨χ, hχ⟩, hn, hspan, hl⟩ :=
    h ⟨1, by simp [a2Base]⟩
      (fun h' => absurd (congrArg Subtype.val (Set.mem_singleton_iff.1 h')) (by decide))
  have h1 : χ.1 * 2 + χ.2 * -1 = 0 := by
    have := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hχ alphaA2) rfl
    rw [LinearMap.mem_ker] at this
    simpa [alphaA2] using this
  rw [image_alphaA2, Submodule.mem_span_singleton] at hspan
  obtain ⟨a, ha⟩ := hspan
  have h2 := congrArg Prod.snd ha
  simp at h2
  simp [lA2'] at hl
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  linarith

end RootDatumBasicSanity

namespace LieAlgebra.IsKilling

open LieModule

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  (b : (rootSystem H).Base) (Θ : Set H.root)

/-- The weights `0` and the negative roots, those of `𝔟⁻ = 𝔭⁻_∅`. -/
def negWeights : Set (H → K) :=
  {0} ∪ {χ | ∃ α : H.root, ¬ b.IsPos α ∧ (α.1 : H → K) = χ}

/-- A sum of two negative roots that is a weight of `𝔤` is a negative root. -/
theorem add_mem_negWeights {χ ψ : H → K} (hχ : χ ∈ negWeights H b) (hψ : ψ ∈ negWeights H b)
    (hne : genWeightSpace L (χ + ψ) ≠ ⊥) : χ + ψ ∈ negWeights H b := by
  rcases hχ with hχ | ⟨α, hα, rfl⟩
  · rw [Set.mem_singleton_iff.mp hχ, zero_add]; exact hψ
  rcases hψ with hψ | ⟨β, hβ, rfl⟩
  · rw [Set.mem_singleton_iff.mp hψ, add_zero]; exact Or.inr ⟨α, hα, rfl⟩
  let γ : Weight K H L := ⟨_, hne⟩
  by_cases hγ : γ.IsZero
  · exfalso
    have hroot : (rootSystem H).root β = -(rootSystem H).root α := by
      ext h
      have := congr_fun hγ.eq h
      simp only [rootSystem_root_apply, LinearMap.neg_apply]
      simp [γ] at this
      simp [Weight.toLinear_apply]
      linear_combination this
    rw [RootPairing.root_eq_neg_iff] at hroot
    subst hroot
    exact hβ ((RootPairing.Base.IsPos.neg_iff_not b α).mpr hα)
  · let γ' : H.root := ⟨γ, by simpa using hγ⟩
    have hk : (rootSystem H).root γ' = (rootSystem H).root α + (rootSystem H).root β := by
      ext h
      simp [γ', γ]
    refine Or.inr ⟨γ', ?_, rfl⟩
    rw [RootPairing.Base.isPos_iff'] at hα hβ ⊢
    rw [b.height_add hk]
    omega

/-- `𝔥 ⊕ ⨁_{α < 0} 𝔤_α`, as a Lie subalgebra. -/
def negUpper : LieSubalgebra K L :=
  { (⨆ χ ∈ negWeights H b, genWeightSpace L χ : LieSubmodule K H L).toSubmodule with
    lie_mem' := by
      intro x y hx hy
      simp only [Submodule.carrier_eq_coe, SetLike.mem_coe, LieSubmodule.mem_toSubmodule] at hx hy ⊢
      rw [← iSup_subtype''] at hx hy ⊢
      refine LieSubmodule.iSup_induction _ (motive := fun x => ⁅x, y⁆ ∈ _) hx ?_ ?_ ?_
      · rintro ⟨χ, hχ⟩ x hx
        refine LieSubmodule.iSup_induction _ (motive := fun y => ⁅x, y⁆ ∈ _) hy ?_ ?_ ?_
        · rintro ⟨ψ, hψ⟩ y hy
          have hxy := lie_mem_genWeightSpace_of_mem_genWeightSpace hx hy
          by_cases hne : genWeightSpace L (χ + ψ) = ⊥
          · rw [hne, LieSubmodule.mem_bot] at hxy
            rw [hxy]; exact zero_mem _
          · exact LieSubmodule.mem_iSup_of_mem
              (⟨χ + ψ, add_mem_negWeights H b hχ hψ hne⟩ : negWeights H b) hxy
        · simp
        · intro y₁ y₂ h₁ h₂; rw [lie_add]; exact add_mem h₁ h₂
      · simp
      · intro x₁ x₂ h₁ h₂; rw [add_lie]; exact add_mem h₁ h₂ }

/-- `𝔭⁻_∅ = 𝔟⁻ ⊆ 𝔥 ⊕ ⨁_{α < 0} 𝔤_α`. -/
theorem oppositeParabolic_empty_le : oppositeParabolic H b ∅ ≤ negUpper H b := by
  rw [oppositeParabolic, LieSubalgebra.lieSpan_le]
  rintro x ((hx | hx) | hx)
  · have hx' : x ∈ rootSpace H (0 : H → K) := by
      rw [rootSpace_zero_eq K L H]; exact hx
    exact LieSubmodule.mem_iSup_of_mem (i := (0 : H → K))
      (LieSubmodule.mem_iSup_of_mem (i := Or.inl rfl) hx')
  · obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.1 hx
    exact LieSubmodule.mem_iSup_of_mem (i := (i.1 : H → K))
      (LieSubmodule.mem_iSup_of_mem (i := Or.inr ⟨i, hi, rfl⟩) hx)
  · obtain ⟨i, hi, -⟩ := Set.mem_iUnion₂.1 hx
    exact absurd hi (Set.notMem_empty i)

/-- Lower bound: the Cartan `𝔥` lies in `𝔟(M)` (it would not in `𝔭⁻ ∩ 𝔫`).
Catalogue: rt-def-borel-subalgebra. -/
theorem cartan_le_leviBorel : H ≤ leviBorel H b Θ :=
  le_inf (fun _ hx => LieSubalgebra.subset_lieSpan (Or.inl (Or.inl hx)))
    (fun _ hx => LieSubalgebra.subset_lieSpan (Or.inl (Or.inl hx)))

/-- Lower bound: for a positive root `α ∈ Θ` (a positive root of `M`), `𝔤_α ⊆ 𝔫(M)`; this fails
if `𝔭⁻` forgot the root spaces of `M`, or `𝔫` were the negative nilradical.
Catalogue: rt-def-borel-subalgebra. -/
theorem rootSpace_le_leviNilradical {i : H.root} (hi : i ∈ Θ) (hpos : b.IsPos i) {x : L}
    (hx : x ∈ rootSpace H (i.1 : H → K)) : x ∈ leviNilradical H b Θ := by
  rw [leviNilradical, LieSubalgebra.mem_inf]
  exact ⟨LieSubalgebra.subset_lieSpan (Or.inr (Set.mem_iUnion₂.2 ⟨i, hi, hx⟩)),
    LieSubalgebra.subset_lieSpan (Set.mem_iUnion₂.2 ⟨i, hpos, hx⟩)⟩

/-- The positive roots, the weights of `𝔫`. -/
def posWeights : Set (H → K) :=
  {χ | ∃ α : H.root, b.IsPos α ∧ (α.1 : H → K) = χ}

/-- A sum of two positive roots that is a weight of `𝔤` is a positive root. -/
theorem add_mem_posWeights {χ ψ : H → K} (hχ : χ ∈ posWeights H b) (hψ : ψ ∈ posWeights H b)
    (hne : genWeightSpace L (χ + ψ) ≠ ⊥) : χ + ψ ∈ posWeights H b := by
  obtain ⟨α, hα, rfl⟩ := hχ
  obtain ⟨β, hβ, rfl⟩ := hψ
  let γ : Weight K H L := ⟨_, hne⟩
  by_cases hγ : γ.IsZero
  · exfalso
    have hroot : (rootSystem H).root β = -(rootSystem H).root α := by
      ext h
      have := congr_fun hγ.eq h
      simp only [rootSystem_root_apply, LinearMap.neg_apply]
      simp [γ] at this
      simp [Weight.toLinear_apply]
      linear_combination this
    rw [RootPairing.root_eq_neg_iff] at hroot
    subst hroot
    exact (RootPairing.Base.IsPos.neg_iff_not b α).mp hβ hα
  · let γ' : H.root := ⟨γ, by simpa using hγ⟩
    have hk : (rootSystem H).root γ' = (rootSystem H).root α + (rootSystem H).root β := by
      ext h
      simp [γ', γ]
    exact ⟨γ', hα.add hβ hk, rfl⟩

/-- The weights `0` and the positive roots, those of `𝔟`. -/
def posWeightsZero : Set (H → K) :=
  {0} ∪ posWeights H b

/-- `⨁_{χ ∈ S} 𝔤_χ` is a Lie subalgebra when `S` contains every weight `χ + ψ`,
`χ, ψ ∈ S`. -/
def weightSupSubalgebra (S : Set (H → K))
    (hS : ∀ {χ ψ}, χ ∈ S → ψ ∈ S → genWeightSpace L (χ + ψ) ≠ ⊥ → χ + ψ ∈ S) :
    LieSubalgebra K L :=
  { (⨆ χ ∈ S, genWeightSpace L χ : LieSubmodule K H L).toSubmodule with
    lie_mem' := by
      intro x y hx hy
      simp only [Submodule.carrier_eq_coe, SetLike.mem_coe, LieSubmodule.mem_toSubmodule] at hx hy ⊢
      rw [← iSup_subtype''] at hx hy ⊢
      refine LieSubmodule.iSup_induction _ (motive := fun x => ⁅x, y⁆ ∈ _) hx ?_ ?_ ?_
      · rintro ⟨χ, hχ⟩ x hx
        refine LieSubmodule.iSup_induction _ (motive := fun y => ⁅x, y⁆ ∈ _) hy ?_ ?_ ?_
        · rintro ⟨ψ, hψ⟩ y hy
          have hxy := lie_mem_genWeightSpace_of_mem_genWeightSpace hx hy
          by_cases hne : genWeightSpace L (χ + ψ) = ⊥
          · rw [hne, LieSubmodule.mem_bot] at hxy
            rw [hxy]; exact zero_mem _
          · exact LieSubmodule.mem_iSup_of_mem (⟨χ + ψ, hS hχ hψ hne⟩ : S) hxy
        · simp
        · intro y₁ y₂ h₁ h₂; rw [lie_add]; exact add_mem h₁ h₂
      · simp
      · intro x₁ x₂ h₁ h₂; rw [add_lie]; exact add_mem h₁ h₂ }

/-- `⨁_{α > 0} 𝔤_α`, as a Lie subalgebra. -/
def posLower : LieSubalgebra K L :=
  weightSupSubalgebra H (posWeights H b) (add_mem_posWeights H b)

/-- `𝔥 ⊕ ⨁_{α > 0} 𝔤_α`, as a Lie subalgebra. -/
def posUpper : LieSubalgebra K L :=
  weightSupSubalgebra H (posWeightsZero H b) fun {χ ψ} hχ hψ hne => by
    rcases hχ with hχ | hχ
    · rw [Set.mem_singleton_iff.mp hχ, zero_add]; exact hψ
    rcases hψ with hψ | hψ
    · rw [Set.mem_singleton_iff.mp hψ, add_zero]; exact Or.inr hχ
    exact Or.inr (add_mem_posWeights H b hχ hψ hne)

/-- `𝔫 ⊆ ⨁_{α > 0} 𝔤_α`. -/
theorem positiveNilradical_le_posLower : positiveNilradical H b ≤ posLower H b := by
  rw [positiveNilradical, LieSubalgebra.lieSpan_le]
  intro x hx
  obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.1 hx
  exact LieSubmodule.mem_iSup_of_mem (i := (i.1 : H → K))
    (LieSubmodule.mem_iSup_of_mem (i := ⟨i, hi, rfl⟩) hx)

/-- `𝔟 = 𝔭_∅ ⊆ 𝔥 ⊕ ⨁_{α > 0} 𝔤_α`. -/
theorem standardParabolic_empty_le : standardParabolic H b ∅ ≤ posUpper H b := by
  rw [standardParabolic, LieSubalgebra.lieSpan_le]
  rintro x ((hx | hx) | hx)
  · have hx' : x ∈ rootSpace H (0 : H → K) := by
      rw [rootSpace_zero_eq K L H]; exact hx
    exact LieSubmodule.mem_iSup_of_mem (i := (0 : H → K))
      (LieSubmodule.mem_iSup_of_mem (i := Or.inl rfl) hx')
  · obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.1 hx
    exact LieSubmodule.mem_iSup_of_mem (i := (i.1 : H → K))
      (LieSubmodule.mem_iSup_of_mem (i := Or.inr ⟨i, hi, rfl⟩) hx)
  · obtain ⟨i, hi, -⟩ := Set.mem_iUnion₂.1 hx
    exact absurd hi (Set.notMem_empty i)

/-- Degenerate case (`P = B`, `M = T`): `𝔫(T) = 𝔟⁻ ∩ 𝔫 = 0`; fails if `𝔫(M)` were `𝔭⁻ ∩ 𝔟`
(which contains `𝔥`) or `𝔫` contained `𝔥`.
Catalogue: rt-def-borel-subalgebra. -/
theorem leviNilradical_empty_eq_bot : leviNilradical H b ∅ = ⊥ := by
  have hst : Disjoint (negWeights H b) (posWeights H b) := by
    refine Set.disjoint_left.2 ?_
    rintro χ (h | ⟨α, hα, rfl⟩) ⟨β, hβ, hβχ⟩
    · have hβ0 : β.1.IsNonZero := (Finset.mem_filter.mp β.2).2
      exact hβ0 (by ext x; simpa using congr_fun (hβχ.trans (Set.mem_singleton_iff.mp h)) x)
    · have hαβ : β = α := Subtype.ext (DFunLike.coe_injective hβχ)
      exact hα (hαβ ▸ hβ)
  have hd := (iSupIndep_genWeightSpace K H L).disjoint_biSup_biSup hst
  rw [← LieSubmodule.disjoint_toSubmodule] at hd
  refine eq_bot_iff.2 fun x hx => ?_
  rw [leviNilradical, LieSubalgebra.mem_inf] at hx
  exact (LieSubalgebra.mem_bot x).2 (Submodule.disjoint_def.1 hd x
    (oppositeParabolic_empty_le H b hx.1) (positiveNilradical_le_posLower H b hx.2))

/-- Upper bound: for a negative root `β`, `𝔤_β ∩ 𝔟(M) = 0` (`𝔟(M) ⊆ 𝔟`); fails if `𝔟(M)` were
`𝔭⁻`, which contains every negative root space.
Catalogue: rt-def-borel-subalgebra. -/
theorem rootSpace_inf_leviBorel_eq_bot_of_not_isPos {β : H.root} (hβ : ¬ b.IsPos β) :
    (rootSpace H (β.1 : H → K)).toSubmodule ⊓ (leviBorel H b Θ).toSubmodule = ⊥ := by
  have hnot : (β.1 : H → K) ∉ posWeightsZero H b := by
    rintro (h | ⟨α, hα, h⟩)
    · have hβ0 : β.1.IsNonZero := (Finset.mem_filter.mp β.2).2
      exact hβ0 (by ext x; simpa using congr_fun (Set.mem_singleton_iff.mp h) x)
    · have hαβ : α = β := Subtype.ext (DFunLike.coe_injective h)
      exact hβ (hαβ ▸ hα)
  have hd := (iSupIndep_genWeightSpace K H L).disjoint_biSup hnot
  rw [← LieSubmodule.disjoint_toSubmodule] at hd
  exact disjoint_iff.mp (hd.mono_right
    (show leviBorel H b Θ ≤ posUpper H b from
      le_trans inf_le_right (standardParabolic_empty_le H b)))

/-- Test (`P = B`, `M = T`): for a positive root `β`, `𝔤_β ∩ 𝔟(T) = 0`: `𝔟(T) = 𝔟⁻ ∩ 𝔟 = 𝔥`,
not `𝔭 ∩ 𝔟 = 𝔟`.
Catalogue: rt-def-borel-subalgebra. -/
theorem rootSpace_inf_leviBorel_empty_eq_bot {β : H.root} (hβ : b.IsPos β) :
    (rootSpace H (β.1 : H → K)).toSubmodule ⊓ (leviBorel H b ∅).toSubmodule = ⊥ := by
  have hnot : (β.1 : H → K) ∉ negWeights H b := by
    rintro (h | ⟨α, hα, h⟩)
    · have hβ0 : β.1.IsNonZero := (Finset.mem_filter.mp β.2).2
      exact hβ0 (by ext x; simpa using congr_fun (Set.mem_singleton_iff.mp h) x)
    · have hαβ : α = β := Subtype.ext (DFunLike.coe_injective h)
      exact hα (hαβ ▸ hβ)
  have hd := (iSupIndep_genWeightSpace K H L).disjoint_biSup hnot
  rw [← LieSubmodule.disjoint_toSubmodule] at hd
  exact disjoint_iff.mp (hd.mono_right
    (show leviBorel H b ∅ ≤ negUpper H b from
      le_trans inf_le_left (oppositeParabolic_empty_le H b)))

end LieAlgebra.IsKilling
