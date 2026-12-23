/-
The R-matrix of Rep_q(G) is an R-matrix family at every unit.
-/
import Canon.Lemmas.ChainFactorization.CharacterVariety.Braiding
import Canon.Lemmas.ChainFactorization.CharacterVariety.RMatrixLaws
import Canon.Lemmas.QuantumGroup.QuasiRFamily.Hexagon

/-!
# The hexagons of the R-matrix at every unit

The coproduct formulas of the quasi-R-matrix in each height, summed over the heights and combined
with the factor `q^(-B)`, give `R_(U ⊗ V, W) = R₁₃ R₂₃` and `R_(U, V ⊗ W) = R₁₃ R₁₂`, at roots of
unity too.

## Main results

* `ChainFactorization.rFamily`: the R-matrices as a family of units.
* `ChainFactorization.isRMatrixFamily_rFamily`: it is an R-matrix family.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup Finset

universe u

noncomputable section

namespace ChainFactorization

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}
  (D : RibbonDatum G k q)

/-- The action of the quantum group of the root lattice on an object. -/
abbrev rootRep (V : LusztigRep G k q) :
    RestrictedUq (RootDatum.rootLattice G.cartan) k q →ₐ[k] Module.End k V.V :=
  V.ρ.comp (RestrictedUq.ofRootLattice G.latticeDatum k q)

/-- The quantum group of the root lattice acts on a tensor product through its coproduct. -/
theorem rootRep_tensorObj (U V : LusztigRep G k q) :
    rootRep (LusztigRep.tensorObj U V) =
      RestrictedUq.tensorRep G.isFiniteType (rootRep U) (rootRep V) :=
  RestrictedUq.tensorRep_comp_ofRootLattice G.isFiniteType G.latticeDatum U.ρ V.ρ

/-- The action of the tensor square, each leg in its place, is the external action. -/
theorem legAction_eq_extTensorRep (V W : LusztigRep G k q) :
    legAction V W = Hopf.extTensorRep (rootRep V) (rootRep W) := rfl

section levels

variable [DecidableEq I] {C : CartanDatum I}

/-- A sum over the degrees is one over the levels of the multisets below a bound. -/
theorem finsum_eq_sum_level {M : Type*} [AddCommMonoid M] (f : (I →₀ ℤ) → M) (N : ℕ)
    (hpos : ∀ ν, f ν ≠ 0 → 0 ≤ ν)
    (hN : ∀ s : Multiset I, f (Uq.multisetRoot C s) ≠ 0 → s.card < N) :
    ∑ᶠ ν, f ν = ∑ m ∈ range N, ∑ s ∈ Words.level I m, f (Uq.multisetRoot C s) := by
  classical
  rw [← Finset.sum_biUnion fun m _ n _ hmn => Finset.disjoint_left.2 fun s hs hs' =>
      hmn ((Words.mem_level.1 hs).symm.trans (Words.mem_level.1 hs')),
    ← Finset.sum_image (g := Uq.multisetRoot C) (f := f)
      fun a _ b _ h => Uq.multisetRoot_injective h]
  refine finsum_eq_sum_of_support_subset _ fun ν hν => ?_
  let s : Multiset I := ∑ i, Multiset.replicate (ν i).toNat i
  have hs : Uq.multisetRoot C s = ν := by
    ext j
    rw [Uq.multisetRoot_apply, Multiset.count_sum']
    simp only [Multiset.count_replicate, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact Int.toNat_of_nonneg (hpos ν hν j)
  refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨s, Finset.mem_biUnion.2
    ⟨s.card, Finset.mem_range.2 (hN s ?_), Words.mem_level.2 rfl⟩, hs⟩)
  rwa [hs]

omit [Fintype I] in
/-- A bound of the heights in a finite set of degrees. -/
theorem exists_card_lt {S : Set (I →₀ ℤ)} (hS : S.Finite) :
    ∃ N : ℕ, ∀ s : Multiset I, Uq.multisetRoot C s ∈ S → s.card < N := by
  refine ⟨((hS.preimage (f := Uq.multisetRoot C)
      Uq.multisetRoot_injective.injOn).toFinset.sup Multiset.card) + 1,
    fun s hs => Nat.lt_succ_of_le (Finset.le_sup (f := Multiset.card) ?_)⟩
  exact (Set.Finite.mem_toFinset _).2 hs

/-- The product of two sums over the levels. -/
theorem sum_antidiagonal_mul {A : Type*} [Semiring A] (a b : ℕ → A) (N : ℕ)
    (ha : ∀ n, N ≤ n → a n = 0) (hb : ∀ n, N ≤ n → b n = 0) :
    ∑ m ∈ range (2 * N), ∑ p ∈ antidiagonal m, a p.1 * b p.2 =
      (∑ n ∈ range N, a n) * ∑ n ∈ range N, b n := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product',
    ← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 + p.2) (t := range (2 * N))
      fun p hp => by
        simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
        omega]
  refine Finset.sum_congr rfl fun m _ =>
    (Finset.sum_subset (fun p hp => ?_) fun p hp hp' => ?_).symm
  · simp only [Finset.mem_filter] at hp
    exact Finset.HasAntidiagonal.mem_antidiagonal.2 hp.2
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.HasAntidiagonal.mem_antidiagonal.1 hp, and_true, not_and_or, not_lt] at hp'
    rcases hp' with h | h
    · rw [ha _ h, zero_mul]
    · rw [hb _ h, mul_zero]

end levels

variable {D}

theorem quasiOperator_eq_sum_level [DecidableEq I] (V W : FreeLusztigRep G k q) (N : ℕ)
    (hN : ∀ s : Multiset I, legAction V.obj W.obj (quasiFamily G q (Uq.multisetRoot G.cartan s))
      ≠ 0 → s.card < N) :
    quasiOperator V W = ∑ m ∈ range N, ∑ s ∈ Words.level I m,
      legAction V.obj W.obj (quasiFamily G q (Uq.multisetRoot G.cartan s)) :=
  finsum_eq_sum_level _ N (fun _ hν => by
    by_contra h
    exact hν (by rw [(isQuasiRMatrix_quasiFamily (G := G) (k := k) (q := q)).eq_zero h,
      map_zero])) hN

theorem finite_setOf_legAction_ne_zero (V W : FreeLusztigRep G k q) :
    {ν | legAction V.obj W.obj (quasiFamily G q ν) ≠ 0}.Finite :=
  (FreeLusztigRep.finite_setOf_flipAction_ne_zero W V
    (isQuasiRMatrix_quasiFamily (G := G) (k := k) (q := q))).subset fun _ hν h0 =>
    hν ((legAction_eq_conj _ _ _).trans ((congrArg _ h0).trans (map_zero _)))

variable (D)

/-- The R-matrices as a family of units. -/
def rFamily : RFamily G k q := fun U V =>
  ⟨rMatrix D U V, rMatrixInv D U V, rMatrix_mul_rMatrixInv D U V, rMatrixInv_mul_rMatrix D U V⟩

/-- `q^B` is multiplicative on a sum of degrees. -/
theorem bicharacter_add (x y z : Λ) :
    D.bicharacter (x + y) z = D.bicharacter x z * D.bicharacter y z ∧
      D.bicharacter x (y + z) = D.bicharacter x y * D.bicharacter x z := by
  simp only [RibbonDatum.bicharacter, map_add, AddMonoidHom.add_apply, zpow_add, and_self]

/-- `q^B` of a degree in the root lattice is the value of a `K`. -/
theorem bicharacter_linearCombination (x : Λ) (ν : I →₀ ℤ) :
    D.bicharacter x (Finsupp.linearCombination ℤ G.root ν) =
        q ^ Uq.rootSum G.latticeDatum ν x ∧
      D.bicharacter (Finsupp.linearCombination ℤ G.root ν) x =
        q ^ Uq.rootSum G.latticeDatum ν x := by
  have key : D.form x (Finsupp.linearCombination ℤ G.root ν) =
      D.denom * Uq.rootSum G.latticeDatum ν x := by
    induction ν using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, AddMonoidHom.add_apply, ha, hb, mul_add]
    | single i n =>
      rw [Finsupp.linearCombination_single, map_zsmul, D.form_root, Uq.rootSum,
        Finsupp.liftAddHom_apply_single, zmultiplesHom_apply]
      simp only [AddMonoidHom.smul_apply, smul_eq_mul]
      change n * (D.denom * G.rootPairing i x) = D.denom * (n * G.rootPairing i x)
      ring
  constructor <;> simp only [RibbonDatum.bicharacter]
  · rw [key, zpow_mul, D.qRoot_zpow]
  · rw [D.form_symm, key, zpow_mul, D.qRoot_zpow]

variable {D}

/-- A component of the quasi-R-matrix lowers the degree of the first factor as much as it raises
that of the second. -/
theorem exists_legAction_tmul (V W : LusztigRep G k q) (ν : I →₀ ℤ) {y z : Λ} {v : V.V} {w : W.V}
    (hv : v ∈ V.weight y) (hw : w ∈ W.weight z) :
    ∃ (n : ℕ) (a : Fin n → V.V) (b : Fin n → W.V),
      (∀ s, a s ∈ V.weight (y - Finsupp.linearCombination ℤ G.root ν)) ∧
      (∀ s, b s ∈ W.weight (z + Finsupp.linearCombination ℤ G.root ν)) ∧
      legAction V W (quasiFamily G q ν) (v ⊗ₜ[k] w) = ∑ s, a s ⊗ₜ[k] b s := by
  obtain ⟨Θ₀, -, hν⟩ := isQuasiRMatrix_quasiFamily (G := G) (k := k) (q := q)
  obtain ⟨n, a, b, hab, -, h2⟩ := hν ν
  have h2' : quasiFamily G q ν = ∑ s, RestrictedUq.ofLusztigForm _ k q (a s) ⊗ₜ[k]
      RestrictedUq.ofLusztigForm _ k q (b s) := h2
  refine ⟨n, fun s => rootRep V (RestrictedUq.ofLusztigForm _ k q (a s)) v,
    fun s => rootRep W (RestrictedUq.ofLusztigForm _ k q (b s)) w, fun s => ?_, fun s => ?_, ?_⟩
  · exact V.ofRootLattice_neg_apply hv (a s) (hab s).1 (hab s).2.1
  · exact (W.ofRootLattice_pos_apply hw (b s) (hab s).2.2.1 (hab s).2.2.2).1
  · rw [h2', map_sum, LinearMap.sum_apply]
    rfl

/-- The quasi-R-matrix is trivial next to a factor of degree zero. -/
theorem quasiOperator_eq_one_of_weight (V W : FreeLusztigRep G k q)
    (h : (∀ x ≠ 0, V.obj.weight x = ⊥) ∨ ∀ x ≠ 0, W.obj.weight x = ⊥) :
    quasiOperator V W = 1 := by
  rw [quasiOperator, finsum_eq_single _ 0 fun ν hν => ?_,
    (isQuasiRMatrix_quasiFamily (G := G) (k := k) (q := q)).zero, map_one]
  refine tensor_ext_homogeneous fun y v hv z w hw => ?_
  have hν' : Finsupp.linearCombination ℤ G.root ν ≠ 0 := fun e =>
    hν (G.linearCombination_root_injective (e.trans (map_zero _).symm))
  obtain ⟨n, a, b, ha, hb, he⟩ := exists_legAction_tmul V.obj W.obj ν hv hw
  rw [LinearMap.zero_apply]
  rcases h with h | h
  · by_cases hy : y = 0
    · refine he.trans (Finset.sum_eq_zero fun s _ => ?_)
      have := ha s
      rw [hy, h _ (by simpa using hν'), Submodule.mem_bot] at this
      rw [this, TensorProduct.zero_tmul]
    · rw [h y hy, Submodule.mem_bot] at hv
      rw [hv, TensorProduct.zero_tmul, map_zero]
  · by_cases hz : z = 0
    · refine he.trans (Finset.sum_eq_zero fun s _ => ?_)
      have := hb s
      rw [hz, h _ (by simpa using hν'), Submodule.mem_bot] at this
      rw [this, TensorProduct.tmul_zero]
    · rw [h z hz, Submodule.mem_bot] at hw
      rw [hw, TensorProduct.tmul_zero, map_zero]

variable (D)

/-- The trivial object lives in degree zero. -/
theorem weight_trivial_eq_bot (x : Λ) (hx : x ≠ 0) :
    (𝟙_ (FreeLusztigRep G k q)).obj.weight x = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun _ hc => eq_zero_of_mem_singleDegree k k hx hc

/-- The diagonal factor is trivial next to a factor of degree zero. -/
theorem diagonalOperator_eq_one_of_weight (V W : FreeLusztigRep G k q)
    (h : (∀ x ≠ 0, V.obj.weight x = ⊥) ∨ ∀ x ≠ 0, W.obj.weight x = ⊥) :
    diagonalOperator (fun a b => (D.bicharacter a b)⁻¹) V W = 1 := by
  refine tensor_ext_homogeneous fun x v hv y w hw => ?_
  rw [diagonalOperator_tmul _ V W hv hw, Module.End.one_apply]
  rcases h with h | h
  · by_cases hx : x = 0
    · simp [hx, RibbonDatum.bicharacter]
    · rw [h x hx, Submodule.mem_bot] at hv
      simp [hv]
  · by_cases hy : y = 0
    · simp [hy, RibbonDatum.bicharacter]
    · rw [h y hy, Submodule.mem_bot] at hw
      simp [hw]

/-- The diagonal factor multiplies a tensor in the outer two of three slots. -/
theorem p13_diagonal_tmul (c : Λ → Λ → kˣ) (U V W : FreeLusztigRep G k q) {x z : Λ}
    {u : U.obj.V} (v : V.obj.V) {w : W.obj.V} (hu : u ∈ U.obj.weight x)
    (hw : w ∈ W.obj.weight z) :
    Slot.p13 k U.obj.V V.obj.V W.obj.V (diagonalOperator c U W) ((u ⊗ₜ v) ⊗ₜ w) =
      ((c x z : kˣ) : k) • ((u ⊗ₜ v) ⊗ₜ w) := by
  change Slot.exchangeLast k U.obj.V V.obj.V W.obj.V (diagonalOperator c U W (u ⊗ₜ w) ⊗ₜ v) = _
  rw [diagonalOperator_tmul _ U W hu hw, ← TensorProduct.smul_tmul', map_smul]
  rfl

/-- The diagonal factor multiplies a tensor in the last two of three slots. -/
theorem p23_diagonal_tmul (c : Λ → Λ → kˣ) (U V W : FreeLusztigRep G k q) {y z : Λ}
    (u : U.obj.V) {v : V.obj.V} {w : W.obj.V} (hv : v ∈ V.obj.weight y)
    (hw : w ∈ W.obj.weight z) :
    Slot.p23 k U.obj.V V.obj.V W.obj.V (diagonalOperator c V W) ((u ⊗ₜ v) ⊗ₜ w) =
      ((c y z : kˣ) : k) • ((u ⊗ₜ v) ⊗ₜ w) := by
  change (TensorProduct.assoc k U.obj.V V.obj.V W.obj.V).symm
    (u ⊗ₜ diagonalOperator c V W (v ⊗ₜ w)) = _
  rw [diagonalOperator_tmul _ V W hv hw, TensorProduct.tmul_smul, map_smul]
  rfl

/-- Two maps on a threefold product that agree on homogeneous tensors are equal. -/
theorem threefold_ext_homogeneous {M : Type*} [AddCommGroup M] [Module k M]
    {U V W : FreeLusztigRep G k q} {f g : (U.obj.V ⊗[k] V.obj.V) ⊗[k] W.obj.V →ₗ[k] M}
    (h : ∀ x, ∀ u ∈ U.obj.weight x, ∀ y, ∀ v ∈ V.obj.weight y, ∀ z, ∀ w ∈ W.obj.weight z,
      f ((u ⊗ₜ v) ⊗ₜ w) = g ((u ⊗ₜ v) ⊗ₜ w)) : f = g :=
  TensorProduct.ext (tensor_ext_homogeneous fun x u hu y v hv =>
    W.obj.linearMap_ext fun z w hw => h x u hu y v hv z w hw)

/-- The action of a `K` of the root lattice on a homogeneous vector. -/
theorem rootRep_K_apply (V : LusztigRep G k q) (ν : I →₀ ℤ) {x : Λ} {v : V.V}
    (hv : v ∈ V.weight x) :
    rootRep V (RestrictedUq.K _ k q ν) v =
      ((q ^ Uq.rootSum G.latticeDatum ν x : kˣ) : k) • v := by
  rw [AlgHom.comp_apply, RestrictedUq.ofRootLattice_K]
  exact V.K_apply _ x v hv

/-- **The diagonal factor on the outer slots past the quasi-R-matrix on the last two.** -/
theorem p13_diagonal_mul_p23 (U V W : FreeLusztigRep G k q) (ν : I →₀ ℤ) :
    Slot.p13 k U.obj.V V.obj.V W.obj.V
        (diagonalOperator (fun a b => (D.bicharacter a b)⁻¹) U W) *
      Slot.p23 k U.obj.V V.obj.V W.obj.V (legAction V.obj W.obj (quasiFamily G q ν)) =
    Slot.s1 k U.obj.V V.obj.V W.obj.V (rootRep U.obj (RestrictedUq.K _ k q (-ν))) *
        Slot.p23 k U.obj.V V.obj.V W.obj.V (legAction V.obj W.obj (quasiFamily G q ν)) *
      Slot.p13 k U.obj.V V.obj.V W.obj.V
        (diagonalOperator (fun a b => (D.bicharacter a b)⁻¹) U W) := by
  refine threefold_ext_homogeneous fun x u hu y v hv z w hw => ?_
  obtain ⟨n, a, b, ha, hb, he⟩ := exists_legAction_tmul V.obj W.obj ν hv hw
  simp only [Module.End.mul_apply, p13_diagonal_tmul _ U V W v hu hw, map_smul]
  have hΘ : Slot.p23 k U.obj.V V.obj.V W.obj.V (legAction V.obj W.obj (quasiFamily G q ν))
      ((u ⊗ₜ v) ⊗ₜ w) = ∑ s, (u ⊗ₜ a s) ⊗ₜ b s := by
    change (TensorProduct.assoc k U.obj.V V.obj.V W.obj.V).symm
      (u ⊗ₜ legAction V.obj W.obj (quasiFamily G q ν) (v ⊗ₜ w)) = _
    rw [he, TensorProduct.tmul_sum, map_sum]
    rfl
  rw [hΘ, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [p13_diagonal_tmul _ U V W (a s) hu (hb s)]
  change _ = _ • ((rootRep U.obj (RestrictedUq.K _ k q (-ν)) u ⊗ₜ a s) ⊗ₜ b s)
  rw [rootRep_K_apply U.obj _ hu, ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul',
    smul_smul, ← Units.val_mul, (bicharacter_add D x z _).2, mul_inv,
    (bicharacter_linearCombination D x ν).1, map_neg, AddMonoidHom.neg_apply, zpow_neg]

/-- **The diagonal factor on the outer slots past the quasi-R-matrix on the first two.** -/
theorem p13_diagonal_mul_p12 (U V W : FreeLusztigRep G k q) (ν : I →₀ ℤ) :
    Slot.p13 k U.obj.V V.obj.V W.obj.V
        (diagonalOperator (fun a b => (D.bicharacter a b)⁻¹) U W) *
      Slot.p12 k U.obj.V V.obj.V W.obj.V (legAction U.obj V.obj (quasiFamily G q ν)) =
    Slot.p12 k U.obj.V V.obj.V W.obj.V (legAction U.obj V.obj (quasiFamily G q ν)) *
        Slot.s3 k U.obj.V V.obj.V W.obj.V (rootRep W.obj (RestrictedUq.K _ k q ν)) *
      Slot.p13 k U.obj.V V.obj.V W.obj.V
        (diagonalOperator (fun a b => (D.bicharacter a b)⁻¹) U W) := by
  refine threefold_ext_homogeneous fun x u hu y v hv z w hw => ?_
  obtain ⟨n, a, b, ha, hb, he⟩ := exists_legAction_tmul U.obj V.obj ν hu hv
  simp only [Module.End.mul_apply, p13_diagonal_tmul _ U V W v hu hw, map_smul]
  have hK : Slot.s3 k U.obj.V V.obj.V W.obj.V (rootRep W.obj (RestrictedUq.K _ k q ν))
      ((u ⊗ₜ v) ⊗ₜ w) =
        ((q ^ Uq.rootSum G.latticeDatum ν z : kˣ) : k) • ((u ⊗ₜ v) ⊗ₜ w) := by
    change (u ⊗ₜ v) ⊗ₜ rootRep W.obj (RestrictedUq.K _ k q ν) w = _
    rw [rootRep_K_apply W.obj ν hw, TensorProduct.tmul_smul]
  have hΘ : Slot.p12 k U.obj.V V.obj.V W.obj.V (legAction U.obj V.obj (quasiFamily G q ν))
      ((u ⊗ₜ v) ⊗ₜ w) = ∑ s, (a s ⊗ₜ b s) ⊗ₜ w := by
    rw [Slot.p12_tmul, he, TensorProduct.sum_tmul]
  rw [hK, map_smul, hΘ, map_sum, smul_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [p13_diagonal_tmul _ U V W (b s) (ha s) hw, ← Units.val_mul]
  congr 2
  rw [sub_eq_add_neg, (bicharacter_add D x _ z).1, mul_inv, ← map_neg,
    (bicharacter_linearCombination D z (-ν)).2, map_neg, AddMonoidHom.neg_apply, zpow_neg,
    inv_inv]

/-- The conjugate by the rebracketing of a map from its composite. -/
theorem conj_eq_of_comp {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (e : M ≃ₗ[k] N) {f : Module.End k M} {g : Module.End k N}
    (h : e.toLinearMap ∘ₗ f = g ∘ₗ e.toLinearMap) : e.conjAlgEquiv k f = g :=
  LinearMap.ext fun x => by
    rw [LinearEquiv.conjAlgEquiv_apply_apply]
    exact (LinearMap.congr_fun h _).trans (congrArg g (e.apply_symm_apply x))

section slots

variable (U V W : LusztigRep G k q)
  (t : RestrictedUq (RootDatum.rootLattice G.cartan) k q ⊗[k]
    RestrictedUq (RootDatum.rootLattice G.cartan) k q)

theorem conj_p13_legAction :
    (TensorProduct.assoc k U.V V.V W.V).conjAlgEquiv k
        (Slot.p13 k U.V V.V W.V (legAction U W t)) =
      Hopf.extTensorRep (rootRep U) (Hopf.extTensorRep (rootRep V) (rootRep W))
        (Algebra.TensorProduct.map (AlgHom.id k _) Algebra.TensorProduct.includeRight t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul a b =>
    refine conj_eq_of_comp _ (TensorProduct.ext_threefold fun u v w => ?_)
    change rootRep U a u ⊗ₜ (v ⊗ₜ rootRep W b w) =
      rootRep U a u ⊗ₜ (rootRep V 1 v ⊗ₜ rootRep W b w)
    rw [map_one, Module.End.one_apply]

theorem conj_p12_legAction :
    (TensorProduct.assoc k U.V V.V W.V).conjAlgEquiv k
        (Slot.p12 k U.V V.V W.V (legAction U V t)) =
      Hopf.extTensorRep (rootRep U) (Hopf.extTensorRep (rootRep V) (rootRep W))
        (Algebra.TensorProduct.map (AlgHom.id k _) Algebra.TensorProduct.includeLeft t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul a b =>
    refine conj_eq_of_comp _ (TensorProduct.ext_threefold fun u v w => ?_)
    change rootRep U a u ⊗ₜ (rootRep V b v ⊗ₜ w) =
      rootRep U a u ⊗ₜ (rootRep V b v ⊗ₜ rootRep W 1 w)
    rw [map_one, Module.End.one_apply]

theorem conj_s1_mul_p23 (f : Module.End k U.V) (g : Module.End k (V.V ⊗[k] W.V)) :
    (TensorProduct.assoc k U.V V.V W.V).conjAlgEquiv k
        (Slot.s1 k U.V V.V W.V f * Slot.p23 k U.V V.V W.V g) = TensorProduct.map f g := by
  refine conj_eq_of_comp _ (TensorProduct.ext_threefold fun u v w => ?_)
  change TensorProduct.assoc k U.V V.V W.V (Slot.s1 k U.V V.V W.V f
    ((TensorProduct.assoc k U.V V.V W.V).symm (u ⊗ₜ g (v ⊗ₜ w)))) = f u ⊗ₜ g (v ⊗ₜ w)
  generalize g (v ⊗ₜ w) = x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul v w => rfl
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]

theorem conj_s3 (f : Module.End k W.V) :
    (TensorProduct.assoc k U.V V.V W.V).conjAlgEquiv k (Slot.s3 k U.V V.V W.V f) =
      TensorProduct.map 1 (TensorProduct.map 1 f) :=
  conj_eq_of_comp _ (TensorProduct.ext_threefold fun _ _ _ => rfl)

end slots

/-- The quasi-R-matrices of two objects vanish above a common height. -/
theorem exists_height (U V W U' V' W' : FreeLusztigRep G k q) :
    ∃ N : ℕ, ∀ s : Multiset I, N ≤ s.card →
      legAction U.obj U'.obj (quasiFamily G q (Uq.multisetRoot G.cartan s)) = 0 ∧
      legAction V.obj V'.obj (quasiFamily G q (Uq.multisetRoot G.cartan s)) = 0 ∧
      legAction W.obj W'.obj (quasiFamily G q (Uq.multisetRoot G.cartan s)) = 0 := by
  classical
  obtain ⟨N, hN⟩ := exists_card_lt (C := G.cartan) (((finite_setOf_legAction_ne_zero U U').union
    (finite_setOf_legAction_ne_zero V V')).union (finite_setOf_legAction_ne_zero W W'))
  refine ⟨N, fun s hs => ⟨?_, ?_, ?_⟩⟩ <;> by_contra h
  exacts [absurd (hN s (Or.inl (Or.inl h))) (not_lt_of_ge hs),
    absurd (hN s (Or.inl (Or.inr h))) (not_lt_of_ge hs), absurd (hN s (Or.inr h)) (not_lt_of_ge hs)]

variable {U V W : FreeLusztigRep G k q}

/-- The diagonal factors of two pairs of three slots multiply to that of a product. -/
theorem diagonal_mul_diagonal_tmul {x y z : Λ} {u : U.obj.V} {v : V.obj.V} {w : W.obj.V}
    (hu : u ∈ U.obj.weight x) (hv : v ∈ V.obj.weight y) (hw : w ∈ W.obj.weight z) :
    (Slot.p13 k U.obj.V V.obj.V W.obj.V
          (diagonalOperator (fun a b => (D.bicharacter a b)⁻¹) U W) *
        Slot.p23 k U.obj.V V.obj.V W.obj.V
          (diagonalOperator (fun a b => (D.bicharacter a b)⁻¹) V W)) ((u ⊗ₜ v) ⊗ₜ w) =
      (((D.bicharacter (x + y) z)⁻¹ : kˣ) : k) • ((u ⊗ₜ v) ⊗ₜ w) ∧
    (Slot.p13 k U.obj.V V.obj.V W.obj.V
          (diagonalOperator (fun a b => (D.bicharacter a b)⁻¹) U W) *
        Slot.p12 k U.obj.V V.obj.V W.obj.V
          (diagonalOperator (fun a b => (D.bicharacter a b)⁻¹) U V)) ((u ⊗ₜ v) ⊗ₜ w) =
      (((D.bicharacter x (y + z))⁻¹ : kˣ) : k) • ((u ⊗ₜ v) ⊗ₜ w) := by
  refine ⟨?_, ?_⟩ <;> rw [Module.End.mul_apply]
  · rw [p23_diagonal_tmul _ U V W u hv hw, map_smul, p13_diagonal_tmul _ U V W v hu hw, smul_smul,
      ← Units.val_mul, (bicharacter_add D x y z).1, mul_inv_rev]
  · rw [Slot.p12_tmul, diagonalOperator_tmul _ U V hu hv, ← TensorProduct.smul_tmul', map_smul,
      p13_diagonal_tmul _ U V W v hu hw, smul_smul, ← Units.val_mul, (bicharacter_add D x y z).2,
      mul_inv]

/-- **`R_(U ⊗ V, W) = R₁₃ R₂₃`.** -/
theorem rMatrix_tensor_left :
    rMatrix D (U ⊗ V) W = Slot.p13 k U.obj.V V.obj.V W.obj.V (rMatrix D U W) *
      Slot.p23 k U.obj.V V.obj.V W.obj.V (rMatrix D V W) := by
  classical
  have hΘ := isQuasiRMatrix_quasiFamily (G := G) (k := k) (q := q)
  obtain ⟨N, hN⟩ := exists_height U V (U ⊗ V) W W W
  let A : ℕ → Module.End k ((U.obj.V ⊗[k] V.obj.V) ⊗[k] W.obj.V) := fun n =>
    ∑ s ∈ Words.level I n, Slot.p13 k U.obj.V V.obj.V W.obj.V
      (legAction U.obj W.obj (quasiFamily G q (Uq.multisetRoot G.cartan s)))
  let B : ℕ → Module.End k ((U.obj.V ⊗[k] V.obj.V) ⊗[k] W.obj.V) := fun n =>
    ∑ s ∈ Words.level I n, Slot.s1 k U.obj.V V.obj.V W.obj.V
        (rootRep U.obj (RestrictedUq.K _ k q (-Uq.multisetRoot G.cartan s))) *
      Slot.p23 k U.obj.V V.obj.V W.obj.V
        (legAction V.obj W.obj (quasiFamily G q (Uq.multisetRoot G.cartan s)))
  have key : ∀ m, (∑ s ∈ Words.level I m, legAction (LusztigRep.tensorObj U.obj V.obj) W.obj
      (quasiFamily G q (Uq.multisetRoot G.cartan s))) =
        ∑ p ∈ antidiagonal m, A p.1 * B p.2 := fun m => by
    refine ((TensorProduct.assoc k U.obj.V V.obj.V W.obj.V).conjAlgEquiv k).injective ?_
    have h := hΘ.sum_comul_fst (rootRep U.obj) (rootRep V.obj) (rootRep W.obj) G.isFiniteType m
    rw [← rootRep_tensorObj] at h
    refine (conj_eq_of_comp _ h).trans ?_
    refine ((map_sum _ _ _).trans (Finset.sum_congr rfl fun p _ => (map_mul _ _ _).trans
      (congrArg₂ (· * ·) ((map_sum _ _ _).trans (Finset.sum_congr rfl fun s _ => ?_))
        ((map_sum _ _ _).trans (Finset.sum_congr rfl fun s _ => ?_))))).symm
    · exact conj_p13_legAction U.obj V.obj W.obj _
    · exact conj_s1_mul_p23 U.obj V.obj W.obj _ _
  have hA : ∀ n, N ≤ n → A n = 0 := fun n hn => Finset.sum_eq_zero fun s hs => by
    rw [(hN s (Words.mem_level.1 hs ▸ hn)).1, map_zero]
  have hB : ∀ n, N ≤ n → B n = 0 := fun n hn => Finset.sum_eq_zero fun s hs => by
    rw [(hN s (Words.mem_level.1 hs ▸ hn)).2.1, map_zero, mul_zero]
  have hlt : ∀ s : Multiset I, ∀ {M : Type u} [Zero M] {x : M}, (N ≤ s.card → x = 0) → x ≠ 0 →
      s.card < N := fun s _ _ _ h h' => lt_of_not_ge fun hs => h' (h hs)
  have hU := quasiOperator_eq_sum_level U W N fun s => hlt s fun hs => (hN s hs).1
  have hV := quasiOperator_eq_sum_level V W N fun s => hlt s fun hs => (hN s hs).2.1
  have hUV : quasiOperator (U ⊗ V) W =
      Slot.p13 k U.obj.V V.obj.V W.obj.V (quasiOperator U W) * ∑ n ∈ range N, B n := by
    rw [hU, map_sum, Finset.sum_congr rfl fun n _ => map_sum _ _ _,
      ← sum_antidiagonal_mul A B N hA hB]
    refine (quasiOperator_eq_sum_level (U ⊗ V) W (2 * N) fun s h => ?_).trans
      (Finset.sum_congr rfl fun m _ => key m)
    exact (hlt s (fun hs => (hN s hs).2.2) h).trans_le (by omega)
  have hdiag : diagonalOperator (fun a b => (D.bicharacter a b)⁻¹) (U ⊗ V) W =
      Slot.p13 k U.obj.V V.obj.V W.obj.V
          (diagonalOperator (fun a b => (D.bicharacter a b)⁻¹) U W) *
        Slot.p23 k U.obj.V V.obj.V W.obj.V
          (diagonalOperator (fun a b => (D.bicharacter a b)⁻¹) V W) := by
    refine threefold_ext_homogeneous fun x u hu y v hv z w hw => ?_
    exact (diagonalOperator_tmul _ (U ⊗ V) W (Submodule.tmul_mem_tensorGrading hu hv) hw).trans
      (diagonal_mul_diagonal_tmul D hu hv hw).1.symm
  have hcomm : (∑ n ∈ range N, B n) * Slot.p13 k U.obj.V V.obj.V W.obj.V
        (diagonalOperator (fun a b => (D.bicharacter a b)⁻¹) U W) =
      Slot.p13 k U.obj.V V.obj.V W.obj.V
          (diagonalOperator (fun a b => (D.bicharacter a b)⁻¹) U W) *
        Slot.p23 k U.obj.V V.obj.V W.obj.V (quasiOperator V W) := by
    simp only [hV, map_sum, Finset.mul_sum, Finset.sum_mul, B, p13_diagonal_mul_p23]
  rw [rMatrix, rMatrix, rMatrix, map_mul, map_mul, mul_assoc, ← mul_assoc _ (Slot.p23 k _ _ _ _),
    ← hcomm, hdiag, hUV]
  simp only [mul_assoc]
  rfl

/-- **`R_(U, V ⊗ W) = R₁₃ R₁₂`.** -/
theorem rMatrix_tensor_right :
    ((TensorProduct.assoc k U.obj.V V.obj.V W.obj.V).symm.conjAlgEquiv k)
        (rMatrix D U (V ⊗ W)) = Slot.p13 k U.obj.V V.obj.V W.obj.V (rMatrix D U W) *
      Slot.p12 k U.obj.V V.obj.V W.obj.V (rMatrix D U V) := by
  classical
  have hΘ := isQuasiRMatrix_quasiFamily (G := G) (k := k) (q := q)
  obtain ⟨N, hN⟩ := exists_height U U U W V (V ⊗ W)
  let A : ℕ → Module.End k ((U.obj.V ⊗[k] V.obj.V) ⊗[k] W.obj.V) := fun n =>
    ∑ s ∈ Words.level I n, Slot.p13 k U.obj.V V.obj.V W.obj.V
      (legAction U.obj W.obj (quasiFamily G q (Uq.multisetRoot G.cartan s)))
  let B : ℕ → Module.End k ((U.obj.V ⊗[k] V.obj.V) ⊗[k] W.obj.V) := fun n =>
    ∑ s ∈ Words.level I n, Slot.p12 k U.obj.V V.obj.V W.obj.V
        (legAction U.obj V.obj (quasiFamily G q (Uq.multisetRoot G.cartan s))) *
      Slot.s3 k U.obj.V V.obj.V W.obj.V
        (rootRep W.obj (RestrictedUq.K _ k q (Uq.multisetRoot G.cartan s)))
  let Φ := (TensorProduct.assoc k U.obj.V V.obj.V W.obj.V).symm.conjAlgEquiv k
  let Ψ := (TensorProduct.assoc k U.obj.V V.obj.V W.obj.V).conjAlgEquiv k
  have key : ∀ m, Φ (∑ s ∈ Words.level I m, legAction U.obj (LusztigRep.tensorObj V.obj W.obj)
      (quasiFamily G q (Uq.multisetRoot G.cartan s))) =
        ∑ p ∈ antidiagonal m, A p.1 * B p.2 := fun m => by
    refine Ψ.injective ?_
    have h := hΘ.sum_comul_snd (rootRep U.obj) (rootRep V.obj) (rootRep W.obj) G.isFiniteType m
    rw [← rootRep_tensorObj] at h
    refine (conj_eq_of_comp _ (LinearMap.ext fun x => ?_)).trans (h.trans ?_)
    · exact ((TensorProduct.assoc k U.obj.V V.obj.V W.obj.V).apply_symm_apply _).trans rfl
    · refine ((map_sum _ _ _).trans (Finset.sum_congr rfl fun p _ => (map_mul _ _ _).trans
        (congrArg₂ (· * ·) ((map_sum _ _ _).trans (Finset.sum_congr rfl fun s _ => ?_))
          ((map_sum _ _ _).trans (Finset.sum_congr rfl fun s _ => (map_mul _ _ _).trans
            (congrArg₂ (· * ·) ?_ ?_)))))).symm
      · exact conj_p13_legAction U.obj V.obj W.obj _
      · exact conj_p12_legAction U.obj V.obj W.obj _
      · exact conj_s3 U.obj V.obj W.obj _
  have hA : ∀ n, N ≤ n → A n = 0 := fun n hn => Finset.sum_eq_zero fun s hs => by
    rw [(hN s (Words.mem_level.1 hs ▸ hn)).1, map_zero]
  have hB : ∀ n, N ≤ n → B n = 0 := fun n hn => Finset.sum_eq_zero fun s hs => by
    rw [(hN s (Words.mem_level.1 hs ▸ hn)).2.1, map_zero, zero_mul]
  have hlt : ∀ s : Multiset I, ∀ {M : Type u} [Zero M] {x : M}, (N ≤ s.card → x = 0) → x ≠ 0 →
      s.card < N := fun s _ _ _ h h' => lt_of_not_ge fun hs => h' (h hs)
  have hW := quasiOperator_eq_sum_level U W N fun s => hlt s fun hs => (hN s hs).1
  have hV := quasiOperator_eq_sum_level U V N fun s => hlt s fun hs => (hN s hs).2.1
  have hVW : Φ (quasiOperator U (V ⊗ W)) =
      Slot.p13 k U.obj.V V.obj.V W.obj.V (quasiOperator U W) * ∑ n ∈ range N, B n := by
    rw [hW, map_sum (Slot.p13 k U.obj.V V.obj.V W.obj.V),
      Finset.sum_congr rfl fun n _ => map_sum _ _ _, ← sum_antidiagonal_mul A B N hA hB]
    refine ((congrArg Φ (quasiOperator_eq_sum_level U (V ⊗ W) (2 * N) fun s h => ?_)).trans
      (map_sum Φ _ _)).trans (Finset.sum_congr rfl fun m _ => key m)
    exact (hlt s (fun hs => (hN s hs).2.2) h).trans_le (by omega)
  have hdiag : Φ (diagonalOperator (fun a b => (D.bicharacter a b)⁻¹) U (V ⊗ W)) =
      Slot.p13 k U.obj.V V.obj.V W.obj.V
          (diagonalOperator (fun a b => (D.bicharacter a b)⁻¹) U W) *
        Slot.p12 k U.obj.V V.obj.V W.obj.V
          (diagonalOperator (fun a b => (D.bicharacter a b)⁻¹) U V) := by
    refine threefold_ext_homogeneous fun x u hu y v hv z w hw => ?_
    exact ((congrArg (TensorProduct.assoc k U.obj.V V.obj.V W.obj.V).symm
      (diagonalOperator_tmul _ U (V ⊗ W) hu (Submodule.tmul_mem_tensorGrading hv hw))).trans
        ((TensorProduct.assoc k U.obj.V V.obj.V W.obj.V).symm.map_smul _ _)).trans
      (diagonal_mul_diagonal_tmul D hu hv hw).2.symm
  have hcomm : (∑ n ∈ range N, B n) * Slot.p13 k U.obj.V V.obj.V W.obj.V
        (diagonalOperator (fun a b => (D.bicharacter a b)⁻¹) U W) =
      Slot.p13 k U.obj.V V.obj.V W.obj.V
          (diagonalOperator (fun a b => (D.bicharacter a b)⁻¹) U W) *
        Slot.p12 k U.obj.V V.obj.V W.obj.V (quasiOperator U V) := by
    simp only [hV, map_sum, Finset.mul_sum, Finset.sum_mul, B, p13_diagonal_mul_p12]
  rw [rMatrix, rMatrix, rMatrix, map_mul, map_mul, mul_assoc, ← mul_assoc _ (Slot.p12 k _ _ _ _),
    ← hcomm]
  refine (map_mul Φ _ _).trans ?_
  rw [hdiag, hVW]
  simp only [mul_assoc]

/-- The inverse of a bijection that preserves the degrees preserves them. -/
theorem symm_mem_weight {X Y : LusztigRep G k q} (e : X.V ≃ₗ[k] Y.V)
    (he : ∀ x, ∀ v ∈ X.weight x, e v ∈ Y.weight x) {x : Λ} {w : Y.V} (hw : w ∈ Y.weight x) :
    e.symm w ∈ X.weight x := by
  have h : Y.proj x ∘ₗ e.toLinearMap = e.toLinearMap ∘ₗ X.proj x :=
    X.linearMap_ext fun z v hv => by
      by_cases hz : z = x
      · subst hz
        simp [X.proj_of_mem hv, Y.proj_of_mem (he z v hv)]
      · simp [X.proj_of_mem_of_ne hv hz, Y.proj_of_mem_of_ne (he z v hv) hz]
  have h' := LinearMap.congr_fun h (e.symm w)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e.apply_symm_apply,
    Y.proj_of_mem hw] at h'
  rw [h', e.symm_apply_apply]
  exact X.proj_mem x _

/-- **The R-matrices form an R-matrix family, at every unit.** -/
theorem isRMatrixFamily_rFamily : IsRMatrixFamily (rFamily D) where
  natural f g := rMatrix_natural f g
  unit_left V := Units.ext ((congrArg₂ (· * ·)
    (quasiOperator_eq_one_of_weight _ V (Or.inl weight_trivial_eq_bot))
    (diagonalOperator_eq_one_of_weight D _ V (Or.inl weight_trivial_eq_bot))).trans (one_mul 1))
  unit_right U := Units.ext ((congrArg₂ (· * ·)
    (quasiOperator_eq_one_of_weight U _ (Or.inr weight_trivial_eq_bot))
    (diagonalOperator_eq_one_of_weight D U _ (Or.inr weight_trivial_eq_bot))).trans (one_mul 1))
  tensor_left U V W x := LinearMap.congr_fun (rMatrix_tensor_left D) x
  tensor_right U V W x := LinearMap.congr_fun (rMatrix_tensor_right D) x
  exists_iso U V := by
    obtain ⟨c, hc⟩ := exists_braiding D U V
    let e : U.obj.V ⊗[k] V.obj.V ≃ₗ[k] V.obj.V ⊗[k] U.obj.V :=
      (LinearMap.GeneralLinearGroup.toLinearEquiv (rFamily D U V)).trans
        (TensorProduct.comm k U.obj.V V.obj.V)
    have he : c.hom.1 = e.toLinearMap := hc
    have hmem : ∀ x, ∀ v ∈ (U ⊗ V).obj.weight x, e v ∈ (V ⊗ U).obj.weight x := fun x v hv =>
      (LinearMap.congr_fun he v : c.hom.1 v = e v) ▸ c.hom.2.2 x v hv
    exact ⟨ObjectProperty.isoMk _ (LusztigRep.isoOfLinearEquiv
        (X := (U ⊗ V).obj) (Y := (V ⊗ U).obj) e (fun a => he ▸ c.hom.2.1 a)
        hmem (fun x w hw => symm_mem_weight (X := (U ⊗ V).obj) (Y := (V ⊗ U).obj) e hmem hw)),
      rfl⟩

end ChainFactorization

end
