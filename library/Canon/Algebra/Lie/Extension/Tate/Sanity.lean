import Canon.Algebra.Lie.Extension.Tate
import Mathlib.Algebra.LieRinehartAlgebra.Defs
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.ExteriorPower.Basis

noncomputable section

open CliffordAlgebra LieModule.Cohomology TensorProduct

namespace LieAlgebra.TateSanity

/-- The commutator of `ι x ι y` with `ι u` in a Clifford algebra. -/
theorem ι_comm_rankOne {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (Q : QuadraticForm R M) (x y u : M) :
    ι Q x * ι Q y * ι Q u - ι Q u * (ι Q x * ι Q y) =
      QuadraticMap.polar Q y u • ι Q x - QuadraticMap.polar Q x u • ι Q y := by
  rw [mul_assoc, ι_mul_ι_comm (Q := Q) y u, ← mul_assoc (ι Q u), ι_mul_ι_comm (Q := Q) u x]
  simp only [mul_sub, sub_mul, Algebra.smul_def, ← Algebra.commutes, mul_assoc,
    QuadraticMap.polar_comm Q u x]
  abel

/-- The polar form of `QuadraticForm.dualProd`. -/
theorem polar_dualProd {k F : Type*} [Field k] [AddCommGroup F] [Module k F]
    (x y : Module.Dual k F × F) :
    QuadraticMap.polar (QuadraticForm.dualProd k F) x y = x.1 y.2 + y.1 x.2 := by
  change (x + y).1 (x + y).2 - x.1 x.2 - y.1 y.2 = _
  simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]
  ring

/-- The polar form of the hyperbolic form on `F ⊕ F*`. -/
theorem polar_hyperbolicForm {k F : Type*} [Field k] [AddCommGroup F] [Module k F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] (x y : F × Module.topDual k F) :
    QuadraticMap.polar (Module.topDual.hyperbolicForm k F) x y = x.2.1 y.1 + y.2.1 x.1 := by
  change ((x + y).2 : Module.Dual k F) (x + y).1 - (x.2 : Module.Dual k F) x.1 -
    (y.2 : Module.Dual k F) y.1 = _
  simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add, LinearMap.add_apply]
  ring

/-- An element killed by the projection of an extension lies in the image of its inclusion. -/
theorem mem_range_incl {R M L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing M]
    [LieAlgebra R M] {E : Extension R M L} {e : E.L} (h : E.proj e = 0) : ∃ m, E.incl m = e :=
  (LieHom.mem_range _ _).mp (E.IsExtension.exact ▸ LieHom.mem_ker.mpr h)

section Central

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing M] [LieAlgebra R M]
  [IsLieAbelian M] [LieRingModule L M] [LieModule R L M] (c : twoCocycle R L M)

/-- The extension defined by a two-cocycle is central iff `L` acts trivially on `M`. -/
theorem isCentral_ofTwoCocycle_iff :
    (Extension.ofTwoCocycle c).IsCentral ↔ LieModule.IsTrivial L M := by
  have key : ∀ (m : M) (x : (Extension.ofTwoCocycle c).L),
      (⁅(Extension.ofTwoCocycle c).incl m, x⁆).carrier = (0, -⁅x.carrier.1, m⁆) := by
    intro m x
    show (⁅(0 : L), x.carrier.1⁆, (c : L →ₗ[R] L →ₗ[R] M) 0 x.carrier.1 +
      ⁅(0 : L), x.carrier.2⁆ - ⁅x.carrier.1, m⁆) = _
    simp
  constructor
  · intro h
    refine ⟨fun y m => ?_⟩
    have h' := congrArg (fun z : (Extension.ofTwoCocycle c).L => z.carrier.2) (h m ⟨(y, 0)⟩)
    have h'' : -⁅y, m⁆ = (0 : M) := (congrArg Prod.snd (key m ⟨(y, 0)⟩)).symm.trans h'
    exact neg_eq_zero.mp h''
  · intro _ m x
    apply (ofProd c).symm.injective
    show (⁅(Extension.ofTwoCocycle c).incl m, x⁆).carrier = (0 : L × M)
    rw [key, trivial_lie_zero, neg_zero, Prod.mk_zero_zero]

end Central

section CentralKernel

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing M] [LieAlgebra R M]

/-- The kernel of a central extension is abelian. -/
theorem isLieAbelian_of_isCentral {E : Extension R M L} (h : E.IsCentral) : IsLieAbelian M :=
  ⟨fun m m' => E.incl_injective (by rw [LieHom.map_lie, h, map_zero])⟩

/-- Degenerate case: an extension with zero kernel is central. -/
theorem isCentral_of_subsingleton [Subsingleton M] (E : Extension R M L) : E.IsCentral :=
  fun m x => by rw [Subsingleton.elim m 0, map_zero, zero_lie]

end CentralKernel

section Finite

variable {k : Type*} [Field k] {F : Type*} [AddCommGroup F] [Module k F]

set_option quotPrecheck false in
set_option hygiene false in
local notation "ιF" => (ι (QuadraticForm.dualProd k F)).comp (LinearMap.inr k (Module.Dual k F) F)
set_option quotPrecheck false in
set_option hygiene false in
local notation "ιD" => (ι (QuadraticForm.dualProd k F)).comp (LinearMap.inl k (Module.Dual k F) F)

/-- `v · φ` acts on `ι(F)` by commutator as the rank-one map `w ↦ φ(w) v`. -/
theorem comm_rankOne_dualProd (v w : F) (φ : Module.Dual k F) :
    ιF v * ιD φ * ιF w - ιF w * (ιF v * ιD φ) = ιF (φ w • v) := by
  simp only [LinearMap.comp_apply]
  rw [ι_comm_rankOne, polar_dualProd, polar_dualProd]
  simp
  rw [← map_smul, Prod.smul_mk, smul_zero]

/-- The centre `k · 1` lies in `E♭`. -/
theorem one_mem_endFlat : (1 : CliffordAlgebra (QuadraticForm.dualProd k F)) ∈ endFlat k F :=
  Submodule.subset_span (Set.mem_insert _ _)

/-- `v · φ ∈ E♭`, acting on `ι(F)` as `w ↦ φ(w) v`. -/
theorem rankOne_mem_endFlat (v w : F) (φ : Module.Dual k F) :
    ιF v * ιD φ ∈ endFlat k F ∧ ιF v * ιD φ * ιF w - ιF w * (ιF v * ιD φ) = ιF (φ w • v) :=
  ⟨Submodule.subset_span (Set.mem_insert_of_mem _ ⟨(v, φ), rfl⟩), comm_rankOne_dualProd v w φ⟩

/-- Every element of `E♭` normalises `ι(F)`: `⁅e, ι w⁆ ∈ ι(F)`. -/
theorem endFlat_normalizes {e : CliffordAlgebra (QuadraticForm.dualProd k F)}
    (he : e ∈ endFlat k F) (w : F) : ∃ u : F, e * ιF w - ιF w * e = ιF u := by
  induction he using Submodule.span_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨⟨v, φ⟩, rfl⟩
    · exact ⟨0, by simp only [one_mul, mul_one, sub_self, map_zero]⟩
    · exact ⟨φ w • v, comm_rankOne_dualProd v w φ⟩
  | zero => exact ⟨0, by simp only [zero_mul, mul_zero, sub_self, map_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [map_add, ← ha, ← hb]; simp only [add_mul, mul_add]; abel⟩
  | smul r x _ hx =>
    obtain ⟨a, ha⟩ := hx
    exact ⟨r • a, by rw [map_smul, ← ha, smul_sub, smul_mul_assoc, mul_smul_comm]⟩

/-- The central element `(0, 1)` lies in `n♭`. -/
theorem zero_one_mem_nFlat (n : Type*) [LieRing n] [LieAlgebra k n] :
    ((0 : n), (1 : CliffordAlgebra (QuadraticForm.dualProd k n))) ∈ nFlat k n :=
  ⟨one_mem_endFlat, fun w => by simp only [one_mul, mul_one, sub_self, zero_lie, map_zero]⟩

end Finite

section Matrix

attribute [local instance] LieRing.ofAssociativeRing

set_option quotPrecheck false in
set_option hygiene false in
local notation "ιM" => (ι (QuadraticForm.dualProd ℚ (Matrix (Fin 2) (Fin 2) ℚ))).comp
  (LinearMap.inr ℚ (Module.Dual ℚ (Matrix (Fin 2) (Fin 2) ℚ)) (Matrix (Fin 2) (Fin 2) ℚ))

/-- The functionals on `gl₂(ℚ)` in its Clifford algebra. -/
abbrev ιMDual : Module.Dual ℚ (Matrix (Fin 2) (Fin 2) ℚ) →ₗ[ℚ]
    CliffordAlgebra (QuadraticForm.dualProd ℚ (Matrix (Fin 2) (Fin 2) ℚ)) :=
  (ι (QuadraticForm.dualProd ℚ (Matrix (Fin 2) (Fin 2) ℚ))).comp
    (LinearMap.inl ℚ (Module.Dual ℚ (Matrix (Fin 2) (Fin 2) ℚ)) (Matrix (Fin 2) (Fin 2) ℚ))

/-- In `n = gl₂(ℚ)`, `x = E₀₀` lifts to `n♭` as `E₀₁ · E₀₁* - E₁₀ · E₁₀*` (since
`ad E₀₀ = E₀₁ ⊗ E₀₁* - E₁₀ ⊗ E₁₀*`). -/
theorem nFlat_gl2 :
    ((!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ),
      ιM !![0, 1; 0, 0] * ιMDual (Matrix.entryLinearMap ℚ ℚ 0 1) -
        ιM !![0, 0; 1, 0] * ιMDual (Matrix.entryLinearMap ℚ ℚ 1 0)) ∈
      nFlat ℚ (Matrix (Fin 2) (Fin 2) ℚ) := by
  refine ⟨sub_mem (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨(_, _), rfl⟩))
    (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨(_, _), rfl⟩)), fun w => ?_⟩
  rw [sub_mul, mul_sub, sub_sub_sub_comm, comm_rankOne_dualProd, comm_rankOne_dualProd,
    ← map_sub]
  congr 1
  rw [LieRing.of_associative_ring_bracket]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]

end Matrix

section Tate

variable {k : Type*} [Field k] {F : Type*} [AddCommGroup F] [Module k F] [TopologicalSpace F]
  [IsTopologicalAddGroup F]

set_option quotPrecheck false in
set_option hygiene false in
local notation "ClT" =>
  CliffordAlgebra (M := F × Module.topDual k F) (Module.topDual.hyperbolicForm k F)
set_option quotPrecheck false in
set_option hygiene false in
local notation "ιl" =>
  (ι (M := F × Module.topDual k F) (Module.topDual.hyperbolicForm k F)).comp
    (LinearMap.inl k F (Module.topDual k F))

/-- The zero module is not a Fock space (irreducible modules are nonzero). -/
theorem not_isFermionicFockSpace_punit : ¬ IsFermionicFockSpace k F PUnit := fun h => by
  have := h.1
  exact not_nontrivial PUnit (IsSimpleModule.nontrivial ClT PUnit)

/-- For discrete `F ⊕ F*` (finite-dimensional `F`), a Fock space is just an irreducible
`Cl(F ⊕ F*)`-module, i.e. the spin representation. -/
theorem isFermionicFockSpace_iff_of_discrete [DiscreteTopology (F × Module.topDual k F)]
    (C : Type*) [AddCommGroup C] [Module ClT C] :
    IsFermionicFockSpace k F C ↔ IsSimpleModule ClT C :=
  ⟨fun h => h.1, fun h => ⟨h, fun _ => isOpen_discrete _⟩⟩

/-- `ι v ι φ` acts on `ι(F)` as `w ↦ φ(w) v`. -/
theorem comm_rankOne_hyperbolic (v w : F) (φ : Module.topDual k F) :
    ιl v * ιTopDual k F φ * ιl w - ιl w * (ιl v * ιTopDual k F φ) = ιl (φ.1 w • v) := by
  simp only [LinearMap.comp_apply]
  rw [ι_comm_rankOne, polar_hyperbolicForm, polar_hyperbolicForm]
  simp
  rw [← map_smul, Prod.smul_mk, smul_zero]

/-- `ι v ι φ` acts on `ι(F*)` as `ψ ↦ -ψ(v) φ`. -/
theorem comm_rankOne_hyperbolic' (v : F) (φ ψ : Module.topDual k F) :
    ιl v * ιTopDual k F φ * ιTopDual k F ψ - ιTopDual k F ψ * (ιl v * ιTopDual k F φ) =
      -ιTopDual k F (ψ.1 v • φ) := by
  simp only [LinearMap.comp_apply]
  rw [ι_comm_rankOne, polar_hyperbolicForm, polar_hyperbolicForm]
  simp
  rw [← map_smul, Prod.smul_mk, smul_zero]

variable [ContinuousConstSMul k F]

/-- The centre: `(0, 1) ∈ E♮`. -/
theorem zero_one_mem_tateCentralExtension {C : Type*} [AddCommGroup C] [Module k C]
    [Module ClT C] [IsScalarTower k ClT C] (hC : IsFermionicFockSpace k F C) :
    ((0 : Module.End k F), (1 : Module.End k C)) ∈ tateCentralExtension k F C hC :=
  ⟨show Continuous fun _ : F => (0 : F) from continuous_const,
    fun v c => by
      simp only [Module.End.one_apply, sub_self, LinearMap.zero_apply, map_zero, zero_smul],
    fun φ => ⟨0, fun v => by simp, fun c => by
      simp only [Module.End.one_apply, sub_self, map_zero, zero_smul]⟩⟩

/-- An endomorphism lies over `0` exactly if it commutes with the Clifford algebra. -/
theorem zero_mem_tateCentralExtension_iff {C : Type*} [AddCommGroup C] [Module k C]
    [Module ClT C] [IsScalarTower k ClT C] (hC : IsFermionicFockSpace k F C) (e : Module.End k C) :
    ((0 : Module.End k F), e) ∈ tateCentralExtension k F C hC ↔
      ∀ (x : ClT) (c : C), e (x • c) = x • e c := by
  refine ⟨fun ⟨_, h₁, h₂⟩ x => ?_, fun he => ⟨show Continuous fun _ : F => (0 : F) from
    continuous_const, fun v c => ?_, fun φ => ⟨0, fun v => ?_, fun c => ?_⟩⟩⟩
  · induction x using CliffordAlgebra.induction with
    | algebraMap r => exact fun c => by rw [algebraMap_smul, map_smul, algebraMap_smul]
    | ι x =>
      intro c
      obtain ⟨ψ, h, h'⟩ := h₂ x.2
      have hψ : ψ = 0 := Subtype.ext (LinearMap.ext fun v => by rw [h]; simp)
      have e₁ : e (ιl x.1 • c) = ιl x.1 • e c := by
        have := h₁ x.1 c
        rwa [LinearMap.zero_apply, map_zero, zero_smul, sub_eq_zero] at this
      have e₂ : e (ιTopDual k F x.2 • c) = ιTopDual k F x.2 • e c := by
        have := h' c
        rwa [hψ, map_zero, zero_smul, sub_eq_zero] at this
      have hx : ι (M := F × Module.topDual k F) (Module.topDual.hyperbolicForm k F) x =
          ιl x.1 + ιTopDual k F x.2 := by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, ← map_add]
        simp
      rw [hx, add_smul, map_add, e₁, e₂, add_smul]
    | mul a b ha hb => exact fun c => by rw [mul_smul, ha, hb, mul_smul]
    | add a b ha hb => exact fun c => by rw [add_smul, map_add, ha, hb, add_smul]
  · simp only [he, sub_self, LinearMap.zero_apply, map_zero, zero_smul]
  · simp only [ZeroMemClass.coe_zero, LinearMap.zero_apply, map_zero, neg_zero]
  · simp only [he, sub_self, map_zero, zero_smul]

/-- On a line `F = k v` with `φ(v) = 1`, the charge operator `ι v ι φ` of the Fock space lifts
`id_F`: `(id, ι v ι φ) ∈ E♮`. -/
theorem charge_mem_tateCentralExtension {C : Type*} [AddCommGroup C] [Module k C] [Module ClT C]
    [IsScalarTower k ClT C] (hC : IsFermionicFockSpace k F C) (v : F) (φ : Module.topDual k F)
    (hφ : ∀ w : F, φ.1 w • v = w) :
    (LinearMap.id, Algebra.lsmul k k C (ιl v * ιTopDual k F φ)) ∈
      tateCentralExtension k F C hC := by
  refine ⟨continuous_id, fun w c => ?_, fun ψ => ⟨-ψ, fun w => by simp, fun c => ?_⟩⟩
  · simp only [Algebra.lsmul_coe, LinearMap.id_apply]
    rw [← mul_smul, ← mul_smul, ← sub_smul, comm_rankOne_hyperbolic, hφ]
  · have hψ : ψ.1 v • φ = ψ := by
      refine Subtype.ext (LinearMap.ext fun w => ?_)
      simp only [Submodule.coe_smul, LinearMap.smul_apply, smul_eq_mul]
      conv_rhs => rw [← hφ w]
      rw [map_smul, smul_eq_mul, mul_comm]
    simp only [Algebra.lsmul_coe]
    rw [← mul_smul, ← mul_smul, ← sub_smul, comm_rankOne_hyperbolic', hψ]
    simp
    rw [← neg_smul, ← map_neg, Prod.neg_mk, neg_zero]

variable {n : Type*} [LieRing n] [LieAlgebra k n] [TopologicalSpace n] [IsTopologicalAddGroup n]
  [ContinuousConstSMul k n] {C : Type*} [AddCommGroup C] [Module k C]
  [Module (CliffordAlgebra (M := n × Module.topDual k n) (Module.topDual.hyperbolicForm k n)) C]
  [IsScalarTower k
    (CliffordAlgebra (M := n × Module.topDual k n) (Module.topDual.hyperbolicForm k n)) C]
  (hC : IsFermionicFockSpace k n C)

/-- The centre of `n♮`: `(0, (0, 1))`. -/
theorem zero_center_mem_nNatural :
    ((0 : n), ⟨((0 : Module.End k n), (1 : Module.End k C)),
      zero_one_mem_tateCentralExtension hC⟩) ∈ nNatural k n C hC :=
  fun w => by simp

/-- For abelian `n`, every `x` lifts to `n♮` as `(x, (0, 1))`: `fst : n♮ → n` is onto. -/
theorem zero_one_mem_nNatural_of_isLieAbelian [IsLieAbelian n] (x : n) :
    (x, ⟨((0 : Module.End k n), (1 : Module.End k C)),
      zero_one_mem_tateCentralExtension hC⟩) ∈ nNatural k n C hC :=
  fun w => (trivial_lie_zero n n x w).symm

/-- If `ad x ≠ 0`, then `(x, (0, 1)) ∉ n♮`: the `E^Lie`-component must be `ad x`. -/
theorem zero_one_not_mem_nNatural {x : n} (hx : LieAlgebra.ad k n x ≠ 0) :
    (x, ⟨((0 : Module.End k n), (1 : Module.End k C)),
      zero_one_mem_tateCentralExtension hC⟩) ∉ nNatural k n C hC :=
  fun h => hx (LinearMap.ext fun w => (LieAlgebra.ad_apply k n x w).trans (h w).symm)

end Tate

section Spin

variable (k : Type*) [Field k] [TopologicalSpace k] [DiscreteTopology k]

/-- For discrete `F = k`, the functional `id` is continuous. -/
def idTopDual : Module.topDual k k := ⟨LinearMap.id, isOpen_discrete _⟩

/-- For discrete `F = k`, the continuous dual is discrete. -/
theorem discreteTopology_topDual : DiscreteTopology (Module.topDual k k) := by
  refine discreteTopology_of_isOpen_singleton_zero ?_
  have hs : ({0} : Set (Module.topDual k k)) = {x | x - 0 ∈ (⊥ : Submodule k _)} := by
    ext x
    simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, Submodule.mem_bot]
    exact (sub_eq_zero (a := x) (b := 0)).symm
  refine TopologicalSpace.isOpen_generateFrom_of_mem ⟨⊥, fun U _ => ⟨{1}, fun f _ hf => ?_⟩, 0, hs⟩
  rw [Submodule.mem_bot]
  refine Subtype.ext (LinearMap.ext fun x => ?_)
  have h1 := hf 1 (Finset.mem_singleton_self 1)
  rw [← mul_one x, ← smul_eq_mul, map_smul, h1, smul_zero]
  rfl

/-- The spin generators on `k²`: `v ↦ v E₀₁`, `φ ↦ φ(1) E₁₀`. -/
def spinGen : k × Module.topDual k k →ₗ[k] Matrix (Fin 2) (Fin 2) k where
  toFun x := x.1 • Matrix.single 0 1 1 + x.2.1 1 • Matrix.single 1 0 1
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, LinearMap.add_apply, add_smul]
    abel
  map_smul' r x := by
    simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, LinearMap.smul_apply, smul_add,
      smul_assoc, RingHom.id_apply]

theorem spinGen_mul_self (x : k × Module.topDual k k) :
    spinGen k x * spinGen k x = algebraMap k _ (Module.topDual.hyperbolicForm k k x) := by
  have hQ : Module.topDual.hyperbolicForm k k x = x.1 * x.2.1 1 := by
    change x.2.1 x.1 = _
    conv_lhs => rw [← mul_one x.1, ← smul_eq_mul, map_smul, smul_eq_mul]
  rw [hQ]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinGen, Matrix.mul_apply, Matrix.single, Matrix.algebraMap_eq_diagonal, mul_comm]

/-- `Cl(k ⊕ k*) → M₂(k)`, `ι v ↦ v E₀₁`, `ι φ ↦ φ(1) E₁₀`. -/
def spinAlg :
    CliffordAlgebra (M := k × Module.topDual k k) (Module.topDual.hyperbolicForm k k) →ₐ[k]
      Matrix (Fin 2) (Fin 2) k :=
  CliffordAlgebra.lift _ ⟨spinGen k, spinGen_mul_self k⟩

/-- The spin module `k² = Λ(k*)` of `Cl(k ⊕ k*)`. -/
def SpinModule := Fin 2 → k

instance : AddCommGroup (SpinModule k) := inferInstanceAs (AddCommGroup (Fin 2 → k))

instance : Module (CliffordAlgebra (M := k × Module.topDual k k)
    (Module.topDual.hyperbolicForm k k)) (SpinModule k) :=
  Module.compHom (Fin 2 → k)
    ((Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) k ≃ₐ[k] Module.End k (Fin 2 → k)).toAlgHom.comp
      (spinAlg k)).toRingHom

/-- `Cl(k ⊕ k*) → M₂(k)` is onto (`E₀₁`, `E₁₀` and their products are in the image). -/
theorem spinAlg_surjective : Function.Surjective (spinAlg k) := by
  have h01 : Matrix.single 0 1 1 ∈ (spinAlg k).range :=
    ⟨ι _ ((1 : k), (0 : Module.topDual k k)), by simp [spinAlg, spinGen]⟩
  have h10 : Matrix.single 1 0 1 ∈ (spinAlg k).range :=
    ⟨ι _ ((0 : k), idTopDual k), by simp [spinAlg, spinGen, idTopDual]⟩
  have hs : ∀ i j, Matrix.single i j (1 : k) ∈ (spinAlg k).range := by
    intro i j
    fin_cases i <;> fin_cases j
    · simpa using mul_mem h01 h10
    · exact h01
    · exact h10
    · simpa using mul_mem h10 h01
  intro A
  have : A ∈ (spinAlg k).range := by
    rw [Matrix.matrix_eq_sum_single A]
    refine Subalgebra.sum_mem _ fun i _ => Subalgebra.sum_mem _ fun j _ => ?_
    have := Subalgebra.smul_mem _ (hs i j) (A i j)
    simpa using this
  exact this

/-- Test (BD §7.13.16, finite-dimensional `F`): the spin representation `k² = Λ(k*)` of
`Cl(k ⊕ k*) ≅ M₂(k)`, for the discrete line `F = k`, is a fermionic Fock space. -/
theorem isFermionicFockSpace_spinModule : IsFermionicFockSpace k k (SpinModule k) := by
  have := discreteTopology_topDual k
  refine ⟨isSimpleModule_iff_toSpanSingleton_surjective.mpr ⟨?_, fun c hc y => ?_⟩,
    fun _ => isOpen_discrete _⟩
  · exact inferInstanceAs (Nontrivial (Fin 2 → k))
  · obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
      by_contra h
      push Not at h
      exact hc (funext h)
    obtain ⟨a, ha⟩ := spinAlg_surjective k (Matrix.of fun r s => if s = i then y r / c i else 0)
    refine ⟨a, ?_⟩
    change (spinAlg k a).mulVec c = y
    rw [ha]
    funext r
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact div_mul_cancel₀ _ hi

instance : Module k (SpinModule k) := inferInstanceAs (Module k (Fin 2 → k))

instance : IsScalarTower k (CliffordAlgebra (M := k × Module.topDual k k)
    (Module.topDual.hyperbolicForm k k)) (SpinModule k) where
  smul_assoc a x v := by
    let w : Fin 2 → k := v
    have h : (spinAlg k (a • x)).mulVec w = a • (spinAlg k x).mulVec w := by
      rw [map_smul, Matrix.smul_mulVec]
    exact h

/-- **Tate's extension is central by `k`**: for the spin representation only the scalars lie over
`0`. -/
theorem zero_mem_tateCentralExtension_spin (e : Module.End k (SpinModule k)) :
    ((0 : Module.End k k), e) ∈
        tateCentralExtension k k (SpinModule k) (isFermionicFockSpace_spinModule k) ↔
      ∃ a : k, e = a • 1 := by
  rw [zero_mem_tateCentralExtension_iff]
  refine ⟨fun he => ?_, ?_⟩
  · let b : Fin 2 → k := Pi.single 0 1
    let b' : SpinModule k := b
    refine ⟨e b' 0, LinearMap.ext fun v => ?_⟩
    obtain ⟨x, hx⟩ := spinAlg_surjective k (Matrix.of fun r s => if s = 0 then v r else 0)
    have hm : ∀ w : SpinModule k, x • w = w 0 • v := fun w => by
      let w' : Fin 2 → k := w
      have h : (spinAlg k x).mulVec w' = fun r => w' 0 * v r := by
        rw [hx]
        funext r
        simp [Matrix.mulVec, dotProduct, mul_comm]
      exact h
    have h := he x b'
    have h0 : b' 0 = 1 := Pi.single_eq_same (M := fun _ => k) 0 1
    rw [hm, hm, h0, one_smul] at h
    exact h
  · rintro ⟨a, rfl⟩ x c
    simp only [LinearMap.smul_apply, Module.End.one_apply]
    exact (smul_comm x a c).symm

end Spin

section Det

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

/-- If `g L₀ ⊆ L₀` with `L₀/g L₀` a line (cut out by `φ`), the fibre at `g` is
`d(L₀, g L₀) = det(g L₀/U) ⊗ det(L₀/U)^{-1} = ⋀⁰ 0 ⊗ (⋀¹ (L₀/U))^*` (degrees `0` and `1`), while
the reversed relative determinant `d(g L₀, L₀)` is `⋀¹ (L₀/U) ⊗ (⋀⁰ 0)^*`. -/
theorem canonicalDetLine_eq_of_codim_one (L₀ : Submodule k V) (g : V ≃ₗ[k] V)
    (hle : L₀.map (g : V →ₗ[k] V) ≤ L₀) (φ : L₀ →ₗ[k] k) (hφ : Function.Surjective φ)
    (hker : LinearMap.ker φ = (L₀.map (g : V →ₗ[k] V)).comap L₀.subtype) :
    L₀.canonicalDetLine g =
        (⋀[k]^0 (L₀.map (g : V →ₗ[k] V) ⧸ L₀.comap (L₀.map (g : V →ₗ[k] V)).subtype) ⊗[k]
          Module.Dual k (⋀[k]^1 (L₀ ⧸ (L₀.map (g : V →ₗ[k] V)).comap L₀.subtype))) ∧
      Submodule.RelDet (L₀.map (g : V →ₗ[k] V)) L₀ =
        (⋀[k]^1 (L₀ ⧸ (L₀.map (g : V →ₗ[k] V)).comap L₀.subtype) ⊗[k]
          Module.Dual k
            (⋀[k]^0 (L₀.map (g : V →ₗ[k] V) ⧸ L₀.comap (L₀.map (g : V →ₗ[k] V)).subtype))) := by
  have h₀ : Module.finrank k
      (L₀.map (g : V →ₗ[k] V) ⧸ L₀.comap (L₀.map (g : V →ₗ[k] V)).subtype) = 0 := by
    have := Submodule.Quotient.subsingleton_iff.mpr (Submodule.comap_subtype_eq_top.mpr hle)
    exact Module.finrank_zero_of_subsingleton
  have h₁ : Module.finrank k (L₀ ⧸ (L₀.map (g : V →ₗ[k] V)).comap L₀.subtype) = 1 :=
    ((Submodule.quotEquivOfEq _ _ hker).symm.trans
      (LinearMap.quotKerEquivOfSurjective _ hφ)).finrank_eq.trans (Module.finrank_self k)
  unfold Submodule.canonicalDetLine Submodule.RelDet
  rw [h₀, h₁]
  exact ⟨rfl, rfl⟩

/-- `⋀^a (g L₀/U) ⊗ (⋀^b (L₀/U))^*`, `U = L₀ ∩ g L₀`: the fibre `d(L₀, g L₀)` read with the
prescribed degrees `a`, `b`. -/
abbrev detOfDegrees (L₀ : Submodule k V) (g : V ≃ₗ[k] V) (a b : ℕ) : Type _ :=
  ⋀[k]^a (L₀.map (g : V →ₗ[k] V) ⧸ L₀.comap (L₀.map (g : V →ₗ[k] V)).subtype) ⊗[k]
    Module.Dual k (⋀[k]^b (L₀ ⧸ (L₀.map (g : V →ₗ[k] V)).comap L₀.subtype))

/-- If `L₀ ⊆ g L₀` with `g L₀/L₀` a line (cut out by `φ`), the fibre at `g` is
`⋀¹ (g L₀/U) ⊗ (⋀⁰ (L₀/U))^*` (degrees `1` and `0`). -/
theorem canonicalDetLine_eq_of_codim_one_of_le (L₀ : Submodule k V) (g : V ≃ₗ[k] V)
    (hle : L₀ ≤ L₀.map (g : V →ₗ[k] V)) (φ : L₀.map (g : V →ₗ[k] V) →ₗ[k] k)
    (hφ : Function.Surjective φ)
    (hker : LinearMap.ker φ = L₀.comap (L₀.map (g : V →ₗ[k] V)).subtype) :
    L₀.canonicalDetLine g = detOfDegrees L₀ g 1 0 := by
  have h₀ : Module.finrank k (L₀ ⧸ (L₀.map (g : V →ₗ[k] V)).comap L₀.subtype) = 0 := by
    have := Submodule.Quotient.subsingleton_iff.mpr (Submodule.comap_subtype_eq_top.mpr hle)
    exact Module.finrank_zero_of_subsingleton
  have h₁ : Module.finrank k
      (L₀.map (g : V →ₗ[k] V) ⧸ L₀.comap (L₀.map (g : V →ₗ[k] V)).subtype) = 1 :=
    ((Submodule.quotEquivOfEq _ _ hker).symm.trans
      (LinearMap.quotKerEquivOfSurjective _ hφ)).finrank_eq.trans (Module.finrank_self k)
  unfold Submodule.canonicalDetLine Submodule.RelDet detOfDegrees
  rw [h₀, h₁]

end Det

section Shift

variable {k : Type*} [Field k]

/-- The lattice `L₀ = k^{≥ 1}` of `V = ℤ →₀ k`. -/
def posLattice (k : Type*) [Field k] : Submodule k (ℤ →₀ k) :=
  Finsupp.supported k k {i : ℤ | 1 ≤ i}

/-- The shift `e_i ↦ e_{i+1}` of `ℤ →₀ k`. -/
def shift (k : Type*) [Field k] : (ℤ →₀ k) ≃ₗ[k] (ℤ →₀ k) :=
  Finsupp.domLCongr (Equiv.addRight 1)

theorem shift_apply (f : ℤ →₀ k) (i : ℤ) : shift k f i = f (i - 1) := by
  simp [shift, Finsupp.domLCongr_apply, Finsupp.equivMapDomain_apply, sub_eq_add_neg]

theorem shift_symm_apply (f : ℤ →₀ k) (i : ℤ) : (shift k).symm f i = f (i + 1) := by
  simp [shift, Finsupp.domLCongr_symm, Finsupp.domLCongr_apply, Finsupp.equivMapDomain_apply]

theorem mem_posLattice_iff (f : ℤ →₀ k) : f ∈ posLattice k ↔ ∀ i, f i ≠ 0 → 1 ≤ i := by
  rw [posLattice, Finsupp.mem_supported']
  exact forall_congr' fun i =>
    ⟨fun h hi => by_contra fun h' => hi (h h'), fun h hi => by_contra fun h' => hi (h h')⟩

theorem mem_map_shift_iff (f : ℤ →₀ k) :
    f ∈ (posLattice k).map (shift k : (ℤ →₀ k) →ₗ[k] (ℤ →₀ k)) ↔ ∀ i, f i ≠ 0 → 2 ≤ i := by
  constructor
  · rintro ⟨h, hh, rfl⟩ i hi
    rw [LinearEquiv.coe_coe, shift_apply] at hi
    have := (mem_posLattice_iff h).mp hh _ hi
    omega
  · intro hf
    refine ⟨(shift k).symm f, (mem_posLattice_iff _).mpr fun i hi => ?_,
      (shift k).apply_symm_apply f⟩
    rw [shift_symm_apply] at hi
    have := hf _ hi
    omega

theorem map_shift_le : (posLattice k).map (shift k : (ℤ →₀ k) →ₗ[k] (ℤ →₀ k)) ≤ posLattice k :=
  fun f hf => (mem_posLattice_iff f).mpr fun i hi => by
    have := (mem_map_shift_iff f).mp hf i hi
    omega

/-- Evaluation at `1` on `L₀`. -/
def evalOne : posLattice k →ₗ[k] k := (Finsupp.lapply 1).comp (posLattice k).subtype

theorem evalOne_surjective : Function.Surjective (evalOne (k := k)) := fun c =>
  ⟨⟨Finsupp.single 1 c, (mem_posLattice_iff _).mpr fun i hi => by
    rw [Finsupp.single_apply] at hi
    split_ifs at hi with h
    · exact h.le
    · exact absurd rfl hi⟩, by simp [evalOne]⟩

theorem ker_evalOne : LinearMap.ker (evalOne (k := k)) =
    ((posLattice k).map (shift k : (ℤ →₀ k) →ₗ[k] (ℤ →₀ k))).comap (posLattice k).subtype := by
  ext ⟨f, hf⟩
  rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply, mem_map_shift_iff]
  simp only [evalOne, LinearMap.comp_apply, Submodule.subtype_apply, Finsupp.lapply_apply]
  have h1 := (mem_posLattice_iff f).mp hf
  constructor
  · intro h0 i hi
    have := h1 i hi
    rcases eq_or_lt_of_le this with h | h
    · exact absurd (h ▸ h0) hi
    · omega
  · intro h2
    by_contra h
    have := h2 1 h
    omega

theorem mem_map_shift_symm_iff (f : ℤ →₀ k) :
    f ∈ (posLattice k).map ((shift k).symm : (ℤ →₀ k) →ₗ[k] (ℤ →₀ k)) ↔
      ∀ i, f i ≠ 0 → 0 ≤ i := by
  constructor
  · rintro ⟨h, hh, rfl⟩ i hi
    rw [LinearEquiv.coe_coe, shift_symm_apply] at hi
    have := (mem_posLattice_iff h).mp hh _ hi
    omega
  · intro hf
    refine ⟨shift k f, (mem_posLattice_iff _).mpr fun i hi => ?_,
      (shift k).symm_apply_apply f⟩
    rw [shift_apply] at hi
    have := hf _ hi
    omega

theorem le_map_shift_symm :
    posLattice k ≤ (posLattice k).map ((shift k).symm : (ℤ →₀ k) →ₗ[k] (ℤ →₀ k)) :=
  fun f hf => (mem_map_shift_symm_iff f).mpr fun i hi => by
    have := (mem_posLattice_iff f).mp hf i hi
    omega

/-- Evaluation at `0` on `g L₀ = k^{≥ 0}`, `g` the inverse shift. -/
def evalZero : (posLattice k).map ((shift k).symm : (ℤ →₀ k) →ₗ[k] (ℤ →₀ k)) →ₗ[k] k :=
  (Finsupp.lapply 0).comp (Submodule.subtype _)

theorem evalZero_surjective : Function.Surjective (evalZero (k := k)) := fun c =>
  ⟨⟨Finsupp.single 0 c, (mem_map_shift_symm_iff _).mpr fun i hi => by
    rw [Finsupp.single_apply] at hi
    split_ifs at hi with h
    · exact h.le
    · exact absurd rfl hi⟩, by simp [evalZero]⟩

theorem ker_evalZero : LinearMap.ker (evalZero (k := k)) = (posLattice k).comap
    ((posLattice k).map ((shift k).symm : (ℤ →₀ k) →ₗ[k] (ℤ →₀ k))).subtype := by
  ext ⟨f, hf⟩
  rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply, mem_posLattice_iff]
  simp only [evalZero, LinearMap.comp_apply, Submodule.subtype_apply, Finsupp.lapply_apply]
  have h1 := (mem_map_shift_symm_iff f).mp hf
  constructor
  · intro h0 i hi
    have := h1 i hi
    rcases eq_or_lt_of_le this with h | h
    · exact absurd (h ▸ h0) hi
    · omega
  · intro h2
    by_contra h
    have := h2 0 h
    omega

/-- `V = ℤ →₀ ℚ`, `L₀ = ℚ^{≥ 1}`, `g` the shift: `g L₀ ⊊ L₀` with `dim L₀/g L₀ = 1`, so the fibre
`d(L₀, g L₀)` has degrees `(0, 1)`: `⋀⁰ 0 ⊗ (⋀¹ (L₀/g L₀))^*` (the junk line has `(0, 0)`). -/
theorem canonicalDetLine_shift :
    (posLattice ℚ).canonicalDetLine (shift ℚ) = detOfDegrees (posLattice ℚ) (shift ℚ) 0 1 :=
  (canonicalDetLine_eq_of_codim_one (posLattice ℚ) (shift ℚ) map_shift_le evalOne
    evalOne_surjective ker_evalOne).1

/-- The inverse shift: `g L₀ = ℚ^{≥ 0} ⊋ L₀`, so the fibre has degrees `(1, 0)`:
`⋀¹ (g L₀/L₀) ⊗ (⋀⁰ 0)^*`. -/
theorem canonicalDetLine_shift_symm :
    (posLattice ℚ).canonicalDetLine (shift ℚ).symm =
      detOfDegrees (posLattice ℚ) (shift ℚ).symm 1 0 :=
  canonicalDetLine_eq_of_codim_one_of_le (posLattice ℚ) (shift ℚ).symm le_map_shift_symm evalZero
    evalZero_surjective ker_evalZero

end Shift

section Reduction

variable {R M L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing M] [LieAlgebra R M]
  {E₀ E₁ : Extension R M L}

/-- `(incl m, incl m')` lies in the fibre product. -/
theorem incl_mem_fiberProd (m m' : M) : (E₀.incl m, E₁.incl m') ∈ Extension.fiberProd E₀ E₁ := by
  show E₀.proj (E₀.incl m) = E₁.proj (E₁.incl m')
  simp

/-- The antidiagonal element `(incl m, -incl m)` of `b₀ ×_b b♭`. -/
def antidiag (m : M) : Extension.fiberProd E₀ E₁ :=
  ⟨(E₀.incl m, -E₁.incl m), by rw [← map_neg]; exact incl_mem_fiberProd m (-m)⟩

/-- The central element `(incl m, 0)` of `b₀ ×_b b♭`. -/
def inclLeft (m : M) : Extension.fiberProd E₀ E₁ :=
  ⟨(E₀.incl m, 0), by rw [← map_zero E₁.incl]; exact incl_mem_fiberProd m 0⟩

/-- With a `b`-invariant splitting the relations are `antidiagonal + s(n)`. -/
theorem mem_relations_iff (D : Extension.ReductionDatum E₀ E₁) (p : Extension.fiberProd E₀ E₁) :
    p ∈ D.relations ↔ ∃ (m : M) (x : D.n), p = antidiag m + D.s x := by
  let N : LieIdeal R (Extension.fiberProd E₀ E₁) :=
    { carrier := {p | ∃ (m : M) (x : D.n), p = antidiag m + D.s x}
      add_mem' := by
        rintro _ _ ⟨m, x, rfl⟩ ⟨m', x', rfl⟩
        refine ⟨m + m', x + x', Subtype.ext (Prod.ext ?_ ?_)⟩
        · simp only [antidiag, map_add, AddMemClass.coe_add, Prod.fst_add]
          abel
        · simp only [antidiag, map_add, AddMemClass.coe_add, Prod.snd_add, neg_add]
          abel
      zero_mem' := ⟨0, 0, Subtype.ext (Prod.ext (by simp [antidiag]) (by simp [antidiag]))⟩
      smul_mem' := by
        rintro r _ ⟨m, x, rfl⟩
        refine ⟨r • m, r • x, Subtype.ext (Prod.ext ?_ ?_)⟩
        · simp [antidiag]
        · simp [antidiag, smul_neg]
      lie_mem := by
        rintro y _ ⟨m, x, rfl⟩
        obtain ⟨m', hm'⟩ := D.invariant y x
        refine ⟨m', ⟨⁅E₀.proj (y : E₀.L × E₁.L).1, (x : L)⁆, D.n.lie_mem x.2⟩, ?_⟩
        have ha : ⁅y, (antidiag m : Extension.fiberProd E₀ E₁)⁆ = 0 := by
          refine Subtype.ext (Prod.ext ?_ ?_)
          · show ⁅(y : E₀.L × E₁.L).1, E₀.incl m⁆ = 0
            rw [← lie_skew, D.isCentral₀, neg_zero]
          · show ⁅(y : E₀.L × E₁.L).2, -E₁.incl m⁆ = 0
            rw [lie_neg, ← lie_skew, D.isCentral₁, neg_zero, neg_zero]
        rw [lie_add, ha, zero_add, ← sub_eq_iff_eq_add]
        exact Subtype.ext hm' }
  constructor
  · intro hp
    exact (LieSubmodule.lieSpan_le (N := N)).mpr (by
      rintro q (⟨m, hm⟩ | ⟨x, rfl⟩)
      · exact ⟨m, 0, by rw [map_zero, add_zero]; exact Subtype.ext hm⟩
      · exact ⟨0, x, by
          rw [show (antidiag 0 : Extension.fiberProd E₀ E₁) = 0 from
            Subtype.ext (Prod.ext (by simp [antidiag]) (by simp [antidiag])), zero_add]⟩) hp
  · rintro ⟨m, x, rfl⟩
    exact add_mem (LieSubmodule.subset_lieSpan (Or.inl ⟨m, rfl⟩))
      (LieSubmodule.subset_lieSpan (Or.inr ⟨x, rfl⟩))

/-- `h♭` is an extension by `M`: the centre `m ↦ [(incl m, 0)]` injects into `h♭`. -/
theorem hFlat_inclLeft_injective (D : Extension.ReductionDatum E₀ E₁) :
    Function.Injective fun m : M =>
      (LieSubmodule.Quotient.mk' D.relations (inclLeft m) : D.hFlat) := by
  intro m m' h
  have h' : inclLeft (m - m') ∈ D.relations := by
    rw [← LieSubmodule.Quotient.mk_eq_zero (N := D.relations)]
    have : (inclLeft (m - m') : Extension.fiberProd E₀ E₁) = inclLeft m - inclLeft m' :=
      Subtype.ext (Prod.ext (by simp [inclLeft]) (by simp [inclLeft]))
    rw [this, map_sub]
    exact sub_eq_zero.mpr h
  obtain ⟨μ, x, hx⟩ := (mem_relations_iff D _).mp h'
  have h₁ := congrArg (fun p : Extension.fiberProd E₀ E₁ => (p : E₀.L × E₁.L).1) hx
  have h₂ := congrArg (fun p : Extension.fiberProd E₀ E₁ => (p : E₀.L × E₁.L).2) hx
  simp only [inclLeft, antidiag, AddMemClass.coe_add, Prod.fst_add, Prod.snd_add] at h₁ h₂
  have hx0 : x = 0 := by
    have := congrArg E₀.proj h₁
    rw [map_add, D.proj_s, Extension.proj_incl, Extension.proj_incl, zero_add] at this
    exact Subtype.ext this.symm
  simp only [hx0, map_zero, ZeroMemClass.coe_zero, Prod.fst_zero, Prod.snd_zero, add_zero] at h₁ h₂
  have hμ : μ = 0 := E₁.incl_injective (by rw [map_zero, ← neg_eq_zero, ← h₂])
  rw [hμ, map_zero, ← map_zero E₀.incl] at h₁
  exact sub_eq_zero.mp (E₀.incl_injective h₁)

/-- The relations of `h♭` are the Lie ideal spanned by the antidiagonal and `s(n)` (agreement with
`LieSubmodule.lieSpan`). -/
theorem relations_eq_lieSpan (D : Extension.ReductionDatum E₀ E₁) :
    D.relations = LieSubmodule.lieSpan R (Extension.fiberProd E₀ E₁)
      ({x : Extension.fiberProd E₀ E₁ | ∃ m, (x : E₀.L × E₁.L) = (E₀.incl m, -E₁.incl m)} ∪
        Set.range D.s) :=
  rfl

/-- In `h♭` the two copies of the centre are identified (Baer sum). -/
theorem hFlat_mk_incl (D : Extension.ReductionDatum E₀ E₁) (m : M) :
    (LieSubmodule.Quotient.mk' D.relations ⟨(E₀.incl m, 0), by
        show E₀.proj _ = E₁.proj _; simp⟩ : D.hFlat) =
      LieSubmodule.Quotient.mk' D.relations ⟨(0, E₁.incl m), by
        show E₀.proj _ = E₁.proj _; simp⟩ := by
  rw [← sub_eq_zero, ← map_sub, LieSubmodule.Quotient.mk_eq_zero (N := D.relations)]
  refine LieSubmodule.subset_lieSpan (Or.inl ⟨m, ?_⟩)
  ext <;> simp

/-- In `h♭` the image of the splitting `s(n)` is killed. -/
theorem hFlat_mk_s (D : Extension.ReductionDatum E₀ E₁) (x : D.n) :
    (LieSubmodule.Quotient.mk' D.relations (D.s x) : D.hFlat) = 0 :=
  (LieSubmodule.Quotient.mk_eq_zero (N := D.relations)).mpr
    (LieSubmodule.subset_lieSpan (Or.inr ⟨x, rfl⟩))

theorem hFlatIncl_eq (D : Extension.ReductionDatum E₀ E₁) (m : M) :
    D.hFlatIncl m = LieSubmodule.Quotient.mk' D.relations (inclLeft m) :=
  rfl

theorem hFlatProj_mk (D : Extension.ReductionDatum E₀ E₁) (p : Extension.fiberProd E₀ E₁) :
    D.hFlatProj (LieSubmodule.Quotient.mk' D.relations p) =
      LieSubmodule.Quotient.mk' D.n (E₀.proj (p : E₀.L × E₁.L).1) :=
  rfl

/-- `0 → M → h♭ → b/n → 0` (the canonical maps `hFlatIncl`, `hFlatProj`) is an extension of Lie
algebras: `h♭` is an extension of `h = b/n` by `C`. -/
theorem isExtension_hFlat (D : Extension.ReductionDatum E₀ E₁) :
    LieAlgebra.IsExtension D.hFlatIncl D.hFlatProj where
  ker_eq_bot := (LieHom.ker_eq_bot _).mpr (hFlat_inclLeft_injective D)
  range_eq_top := by
    refine (LieHom.range_eq_top _).mpr fun y => ?_
    obtain ⟨l, rfl⟩ := LieSubmodule.Quotient.surjective_mk' D.n y
    obtain ⟨e₀, he₀⟩ := E₀.proj_surjective l
    obtain ⟨e₁, he₁⟩ := E₁.proj_surjective l
    exact ⟨LieSubmodule.Quotient.mk' D.relations ⟨(e₀, e₁), he₀.trans he₁.symm⟩, by
      rw [hFlatProj_mk]; exact congrArg _ he₀⟩
  exact := by
    ext z
    induction z using Quotient.inductionOn' with | h p => ?_
    rw [LieHom.mem_range]
    change _ ↔ D.hFlatProj _ = 0
    constructor
    · rintro ⟨m, hm⟩
      change _ = LieSubmodule.Quotient.mk' D.relations p at hm
      change D.hFlatProj (LieSubmodule.Quotient.mk' D.relations p) = 0
      rw [← hm, hFlatIncl_eq, hFlatProj_mk]
      simp [inclLeft]
    · intro h
      change D.hFlatProj (LieSubmodule.Quotient.mk' D.relations p) = 0 at h
      rw [hFlatProj_mk, LieSubmodule.Quotient.mk_eq_zero] at h
      set x : D.n := ⟨_, h⟩
      have h₀ : E₀.proj ((p - D.s x : Extension.fiberProd E₀ E₁) : E₀.L × E₁.L).1 = 0 := by
        simp [D.proj_s, x]
      have h₁ : E₁.proj ((p - D.s x : Extension.fiberProd E₀ E₁) : E₀.L × E₁.L).2 = 0 :=
        ((p - D.s x).2 : E₀.proj _ = E₁.proj _) ▸ h₀
      obtain ⟨m₀, hm₀⟩ := mem_range_incl h₀
      obtain ⟨m₁, hm₁⟩ := mem_range_incl h₁
      simp only [AddSubgroupClass.coe_sub, Prod.fst_sub, Prod.snd_sub] at hm₀ hm₁
      refine ⟨m₀ + m₁, ?_⟩
      change D.hFlatIncl (m₀ + m₁) = LieSubmodule.Quotient.mk' D.relations p
      rw [hFlatIncl_eq, ← sub_eq_zero, ← map_sub, LieSubmodule.Quotient.mk_eq_zero,
        mem_relations_iff]
      refine ⟨m₁, -x, Subtype.ext (Prod.ext ?_ ?_)⟩
      · simp only [inclLeft, antidiag, map_add, map_neg, AddMemClass.coe_add,
          AddSubgroupClass.coe_sub, NegMemClass.coe_neg, Prod.fst_add, Prod.fst_sub, Prod.fst_neg]
        rw [← sub_add_cancel (p : E₀.L × E₁.L).1 (D.s x : E₀.L × E₁.L).1, ← hm₀]
        abel
      · simp only [inclLeft, antidiag, map_add, map_neg, AddMemClass.coe_add,
          AddSubgroupClass.coe_sub, NegMemClass.coe_neg, Prod.snd_add, Prod.snd_sub, Prod.snd_neg]
        rw [← sub_add_cancel (p : E₀.L × E₁.L).2 (D.s x : E₀.L × E₁.L).2, ← hm₁]
        abel

end Reduction

section Model

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- `b = ℚ² × ℚ` acts trivially on `C = ℚ`. -/
abbrev modelAction : LieRingModule ((ℚ × ℚ) × ℚ) ℚ where
  bracket _ _ := 0
  add_lie _ _ _ := (add_zero 0).symm
  lie_add _ _ _ := (add_zero 0).symm
  leibniz_lie _ _ _ := (add_zero 0).symm

attribute [local instance] modelAction

theorem modelAction_lie (x : (ℚ × ℚ) × ℚ) (m : ℚ) : ⁅x, m⁆ = 0 := rfl

/-- The trivial action is a Lie module structure. -/
theorem modelModule : LieModule ℚ ((ℚ × ℚ) × ℚ) ℚ where
  smul_lie _ _ _ := (smul_zero _).symm
  lie_smul _ _ _ := (smul_zero _).symm

attribute [local instance] modelModule

theorem rat_lie_eq_zero (a b : ℚ) : ⁅a, b⁆ = 0 := by
  rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self]

/-- `ℚ` is abelian. -/
theorem ratIsLieAbelian : IsLieAbelian ℚ := ⟨rat_lie_eq_zero⟩

attribute [local instance] ratIsLieAbelian

/-- The action is trivial. -/
theorem modelIsTrivial : LieModule.IsTrivial ((ℚ × ℚ) × ℚ) ℚ := ⟨modelAction_lie⟩

attribute [local instance] modelIsTrivial

theorem model_lie_eq_zero (x y : (ℚ × ℚ) × ℚ) : ⁅x, y⁆ = 0 := by
  simp only [LieAlgebra.Prod.bracket_apply, rat_lie_eq_zero]
  rfl

/-- `ω(x, y) = x₁ y₂ - x₂ y₁` on the `ℚ²` factor; its radical is `0 × ℚ`. -/
def modelForm : ((ℚ × ℚ) × ℚ) →ₗ[ℚ] ((ℚ × ℚ) × ℚ) →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ (fun x y => x.1.1 * y.1.2 - x.1.2 * y.1.1)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

/-- The Heisenberg cocycle `ω` on the abelian `ℚ² × ℚ`, trivial coefficients `ℚ`. -/
def modelCocycle : twoCocycle ℚ ((ℚ × ℚ) × ℚ) ℚ :=
  ⟨⟨modelForm, fun x => by simp [modelForm, mul_comm]⟩,
    (mem_twoCocycle_iff_of_trivial _ _ _ _).mpr fun x y z => by
      simp only [model_lie_eq_zero, map_zero, LinearMap.zero_apply, add_zero]⟩

/-- `b₀`: the Heisenberg algebra times `ℚ`, a central extension of `ℚ² × ℚ` by `ℚ`. -/
abbrev modelExt₀ : Extension ℚ ℚ ((ℚ × ℚ) × ℚ) := Extension.ofTwoCocycle modelCocycle

/-- `b♭`: the split central extension. -/
abbrev modelExt₁ : Extension ℚ ℚ ((ℚ × ℚ) × ℚ) := Extension.ofTwoCocycle 0

/-- `n = 0 × ℚ`, the radical of `ω`. -/
def modelIdeal : LieIdeal ℚ ((ℚ × ℚ) × ℚ) := (LieHom.fst ℚ (ℚ × ℚ) ℚ).ker

theorem mem_modelIdeal {x : (ℚ × ℚ) × ℚ} : x ∈ modelIdeal ↔ x.1 = 0 := Iff.rfl

/-- Bracketing with `(x, 0)`, `x` in the radical of the cocycle, is zero. -/
theorem lie_ofProd_radical (c : twoCocycle ℚ ((ℚ × ℚ) × ℚ) ℚ) (x : (ℚ × ℚ) × ℚ)
    (hc : ∀ a, (c : (ℚ × ℚ) × ℚ →ₗ[ℚ] (ℚ × ℚ) × ℚ →ₗ[ℚ] ℚ) a x = 0)
    (z : LieAlgebra.ofTwoCocycle c) :
    ⁅z, LieAlgebra.ofProd c (x, 0)⁆ = 0 := by
  rw [LieAlgebra.bracket_ofTwoCocycle, Equiv.symm_apply_apply]
  simp only [model_lie_eq_zero, hc, modelAction_lie, zero_add, sub_zero]
  rfl

theorem modelCocycle_radical {x : (ℚ × ℚ) × ℚ} (hx : x.1 = 0) (a : (ℚ × ℚ) × ℚ) :
    (modelCocycle : (ℚ × ℚ) × ℚ →ₗ[ℚ] (ℚ × ℚ) × ℚ →ₗ[ℚ] ℚ) a x = 0 := by
  change a.1.1 * x.1.2 - a.1.2 * x.1.1 = 0
  simp [hx]

theorem ofProd_add_zero (c : twoCocycle ℚ ((ℚ × ℚ) × ℚ) ℚ) (a b : (ℚ × ℚ) × ℚ) :
    LieAlgebra.ofProd c (a + b, 0) = LieAlgebra.ofProd c (a, 0) + LieAlgebra.ofProd c (b, 0) := by
  rw [← LieAlgebra.of_add, Prod.mk_add_mk (a₁ := a), add_zero (0 : ℚ)]

theorem ofProd_smul_zero (c : twoCocycle ℚ ((ℚ × ℚ) × ℚ) ℚ) (r : ℚ) (a : (ℚ × ℚ) × ℚ) :
    LieAlgebra.ofProd c (r • a, 0) = r • LieAlgebra.ofProd c (a, 0) := by
  rw [← LieAlgebra.of_smul, Prod.smul_mk (a := a), smul_zero]

theorem zero_cocycle_apply {x : (ℚ × ℚ) × ℚ} (a : (ℚ × ℚ) × ℚ) :
    ((0 : twoCocycle ℚ ((ℚ × ℚ) × ℚ) ℚ) : (ℚ × ℚ) × ℚ →ₗ[ℚ] (ℚ × ℚ) × ℚ →ₗ[ℚ] ℚ) a x = 0 := by
  simp

/-- The splitting `x ↦ ((x, 0), (x, 0))`. -/
def modelSplitting : modelIdeal →ₗ⁅ℚ⁆ Extension.fiberProd modelExt₀ modelExt₁ where
  toFun x := ⟨(LieAlgebra.ofProd _ ((x : (ℚ × ℚ) × ℚ), 0),
    LieAlgebra.ofProd _ ((x : (ℚ × ℚ) × ℚ), 0)), rfl⟩
  map_add' x y := Subtype.ext (Prod.ext (ofProd_add_zero _ (x : (ℚ × ℚ) × ℚ) y)
    (ofProd_add_zero _ (x : (ℚ × ℚ) × ℚ) y))
  map_smul' r x := Subtype.ext (Prod.ext (ofProd_smul_zero _ r (x : (ℚ × ℚ) × ℚ))
    (ofProd_smul_zero _ r (x : (ℚ × ℚ) × ℚ)))
  map_lie' {x y} := by
    have hy : ((y : (ℚ × ℚ) × ℚ)).1 = 0 := mem_modelIdeal.mp y.2
    have hxy : ((⁅x, y⁆ : modelIdeal) : (ℚ × ℚ) × ℚ) = 0 := model_lie_eq_zero _ _
    refine Subtype.ext (Prod.ext ?_ ?_)
    · show LieAlgebra.ofProd _ (_, 0) =
        ⁅LieAlgebra.ofProd _ ((x : (ℚ × ℚ) × ℚ), 0), LieAlgebra.ofProd _ ((y : (ℚ × ℚ) × ℚ), 0)⁆
      rw [hxy]
      exact (LieAlgebra.of_zero _).trans
        (lie_ofProd_radical _ _ (modelCocycle_radical hy) _).symm
    · show LieAlgebra.ofProd _ (_, 0) =
        ⁅LieAlgebra.ofProd _ ((x : (ℚ × ℚ) × ℚ), 0), LieAlgebra.ofProd _ ((y : (ℚ × ℚ) × ℚ), 0)⁆
      rw [hxy]
      exact (LieAlgebra.of_zero _).trans (lie_ofProd_radical _ _ zero_cocycle_apply _).symm

/-- A `b`-invariant reduction datum (BD §7.13.13): `b = ℚ² × ℚ`, `C = ℚ`, `b₀` = Heisenberg
`× ℚ`, `b♭` split, `n = 0 × ℚ` the radical of `ω`, `s(x) = ((x, 0), (x, 0))`; `s(n)` is central,
so `s` is `b`-invariant, and `h = b/n ≅ ℚ²`, `h♭` the Heisenberg algebra. -/
def modelDatum : Extension.ReductionDatum modelExt₀ modelExt₁ where
  isCentral₀ := (isCentral_ofTwoCocycle_iff _).mpr modelIsTrivial
  isCentral₁ := (isCentral_ofTwoCocycle_iff _).mpr modelIsTrivial
  n := modelIdeal
  s := modelSplitting
  proj_s _ := rfl
  invariant y x := ⟨0, by
    have h₁ : ⁅y, modelSplitting x⁆ = 0 := Subtype.ext (Prod.ext
      (lie_ofProd_radical _ _ (modelCocycle_radical (mem_modelIdeal.mp x.2)) _)
      (lie_ofProd_radical _ _ zero_cocycle_apply _))
    have h₂ : (⟨⁅modelExt₀.proj (y : modelExt₀.L × modelExt₁.L).1, (x : (ℚ × ℚ) × ℚ)⁆,
        modelIdeal.lie_mem x.2⟩ : modelIdeal) = 0 := Subtype.ext (model_lie_eq_zero _ _)
    rw [h₁, h₂, map_zero, sub_zero, ZeroMemClass.coe_zero, map_zero, map_zero, neg_zero]
    rfl⟩

/-- In the model the centre `ℚ` survives in `h♭`. -/
theorem modelDatum_hFlat_inclLeft_injective :
    Function.Injective fun m : ℚ =>
      (LieSubmodule.Quotient.mk' modelDatum.relations (inclLeft m) : modelDatum.hFlat) :=
  hFlat_inclLeft_injective modelDatum

/-- In the model the centre of `h♭` is not killed: `hFlatIncl 1 ≠ 0`. -/
theorem modelDatum_hFlatIncl_ne_zero : modelDatum.hFlatIncl (1 : ℚ) ≠ 0 := fun h =>
  one_ne_zero (modelDatum_hFlat_inclLeft_injective (h.trans (map_zero modelDatum.hFlatIncl).symm))

/-- In the model `h♭ → h = b/n` sends the class of `((e₁, 0), (e₁, 0))` to `[(e₁, 0)] ≠ 0`. -/
theorem modelDatum_hFlatProj_ne_zero :
    modelDatum.hFlatProj (LieSubmodule.Quotient.mk' modelDatum.relations
      ⟨(LieAlgebra.ofProd _ ((((1 : ℚ), (0 : ℚ)), (0 : ℚ)), (0 : ℚ)),
        LieAlgebra.ofProd _ ((((1 : ℚ), (0 : ℚ)), (0 : ℚ)), (0 : ℚ))), rfl⟩) ≠ 0 := by
  rw [hFlatProj_mk, Ne, LieSubmodule.Quotient.mk_eq_zero]
  intro h
  exact one_ne_zero (congrArg Prod.fst (mem_modelIdeal.mp h))

end Model

/-- A Lie algebroid (Mathlib's `LieRinehartAlgebra`) satisfies the source's Leibniz rule
`⁅a₁, f a₂⁆ = f ⁅a₁, a₂⁆ + φ(a₁)(f) a₂`, `φ` the anchor. -/
theorem lieRinehartAlgebra_leibniz {R A L : Type*} [CommRing R] [CommRing A] [LieRing L]
    [Module A L] [LieRingModule L A] [LieRinehartRing A L] [Algebra R A] [LieAlgebra R L]
    [LieRinehartAlgebra R A L] (x y : L) (f : A) :
    ⁅x, f • y⁆ = f • ⁅x, y⁆ + (LieRinehartAlgebra.anchor R A L x) f • y := by
  rw [LieRinehartAlgebra.anchor_apply]
  exact LieRinehartRing.leibniz_smul_right x y f

end LieAlgebra.TateSanity

