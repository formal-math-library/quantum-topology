import Canon.Lemmas.DerivedGeometry.DGHom.Derivation
import Canon.DerivedGeometry.DG.RestrictScalars
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading

/-!
# Dg modules over an exterior algebra given by operators

For a module `E` over a commutative algebra `C`, the exterior algebra on `E` in degree one with
zero differential is a commutative dg algebra: the functions on the shifted total space of the
dual of `E`. A graded `C`-module with a differential and anticommuting operators of degree one
indexed by `E` is a dg module over it, and an operator of degree `-1` whose commutator with those
of `E` is a linear form `φ` lies over the contraction by `φ`. Pulled back along a map of algebras
it lies over any derivation carried to that contraction.

## Main definitions

* `DerivedGeometry.SupportConditions.exteriorDG`: the exterior algebra as a dg algebra.
* `DerivedGeometry.SupportConditions.ExteriorAction`: modules over it given by operators.
* `DerivedGeometry.SupportConditions.contractionDerivation`: the contraction by a linear form.
-/

universe u

open CategoryTheory DirectSum DerivedGeometry.Twist

namespace DerivedGeometry.SupportConditions

variable (k : Type u) [CommRing k] (C : Type u) [CommRing C] [Algebra k C]
  (E : Type u) [AddCommGroup E] [Module C E] [Module k E] [IsScalarTower k C E]

/-- The exterior powers, indexed by all integers. -/
noncomputable def exteriorDeg (n : ℤ) : Submodule k (ExteriorAlgebra C E) :=
  if 0 ≤ n then (⋀[C]^n.toNat E).restrictScalars k else ⊥

theorem exteriorDeg_natCast (n : ℕ) :
    exteriorDeg k C E (n : ℤ) = (⋀[C]^n E).restrictScalars k := by
  simp [exteriorDeg]

theorem eq_zero_of_mem_exteriorDeg {n : ℤ} (hn : n < 0) {x : ExteriorAlgebra C E}
    (hx : x ∈ exteriorDeg k C E n) : x = 0 := by
  simpa [exteriorDeg, not_le.2 hn] using hx

variable {k C E} in
theorem mem_exteriorDeg {n : ℕ} {x : ExteriorAlgebra C E} :
    x ∈ exteriorDeg k C E (n : ℤ) ↔ x ∈ ⋀[C]^n E := by
  rw [exteriorDeg_natCast]
  rfl

/-- Homogeneous elements in the splitting by all integers. -/
noncomputable def exteriorPiece (n : ℕ) :
    ⋀[C]^n E →+ ⨁ i : ℤ, exteriorDeg k C E i :=
  (DirectSum.of (fun i : ℤ => exteriorDeg k C E i) n).comp
    { toFun := fun x => ⟨x.1, mem_exteriorDeg.2 x.2⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }

noncomputable instance exteriorGradedAlgebra : GradedAlgebra (exteriorDeg k C E) where
  one_mem := by
    rw [← Nat.cast_zero, mem_exteriorDeg]
    exact SetLike.one_mem_graded _
  mul_mem i j a b ha hb := by
    rcases lt_or_ge i 0 with hi | hi
    · simp [eq_zero_of_mem_exteriorDeg k C E hi ha]
    rcases lt_or_ge j 0 with hj | hj
    · simp [eq_zero_of_mem_exteriorDeg k C E hj hb]
    obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    rw [← Nat.cast_add, mem_exteriorDeg] at *
    exact SetLike.mul_mem_graded ha hb
  decompose' := (DirectSum.toAddMonoid (exteriorPiece k C E)).comp
    (DirectSum.decomposeAddEquiv fun i : ℕ => ⋀[C]^i E).toAddMonoidHom
  left_inv x := by
    induction x using DirectSum.Decomposition.inductionOn (fun i : ℕ => ⋀[C]^i E) with
    | zero => rw [map_zero, map_zero]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | @homogeneous i a =>
      change DirectSum.coeAddMonoidHom _ (DirectSum.toAddMonoid (exteriorPiece k C E)
        (DirectSum.decompose (fun i : ℕ => ⋀[C]^i E) (a : ExteriorAlgebra C E))) = _
      rw [DirectSum.decompose_coe, DirectSum.toAddMonoid_of]
      exact DirectSum.coeAddMonoidHom_of _ _ _
  right_inv x := by
    induction x using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | of n x =>
      rw [DirectSum.coeAddMonoidHom_of]
      obtain ⟨x, hx⟩ := x
      rcases lt_or_ge n 0 with hn | hn
      · obtain rfl : x = 0 := eq_zero_of_mem_exteriorDeg k C E hn hx
        exact (map_zero _).trans (map_zero (DirectSum.of (fun i : ℤ => exteriorDeg k C E i) n)).symm
      · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hn
        change DirectSum.toAddMonoid (exteriorPiece k C E)
          (DirectSum.decompose (fun i : ℕ => ⋀[C]^i E) x) = _
        rw [DirectSum.decompose_of_mem (fun i : ℕ => ⋀[C]^i E) (mem_exteriorDeg.1 hx),
          DirectSum.toAddMonoid_of]
        rfl

variable {k C E}

/-- An element of degree one supercommutes with an element of any degree. -/
theorem ι_mul_comm (v : E) {j : ℕ} {y : ExteriorAlgebra C E} (hy : y ∈ ⋀[C]^j E) :
    ExteriorAlgebra.ι C v * y = ((j : ℤ).negOnePow : ℤ) • (y * ExteriorAlgebra.ι C v) := by
  induction hy using Submodule.pow_induction_on_left' with
  | algebraMap r => simp [Algebra.commutes]
  | add a b i _ _ ha hb => rw [mul_add, ha, hb, add_mul, smul_add]
  | mem_mul m hm i a _ ha =>
    obtain ⟨w, rfl⟩ := hm
    rw [← mul_assoc, eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap v w), neg_mul,
      mul_assoc, ha, mul_smul_comm, ← mul_assoc, ← neg_smul, Nat.cast_succ, Int.negOnePow_succ,
      Units.val_neg]

/-- The exterior algebra is graded commutative. -/
theorem exterior_mul_comm {i j : ℕ} {x y : ExteriorAlgebra C E} (hx : x ∈ ⋀[C]^i E)
    (hy : y ∈ ⋀[C]^j E) : x * y = (((i : ℤ) * j).negOnePow : ℤ) • (y * x) := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r => simp [Algebra.commutes]
  | add a b l _ _ ha hb => rw [add_mul, ha, hb, mul_add, smul_add]
  | mem_mul m hm l a _ ha =>
    obtain ⟨v, rfl⟩ := hm
    rw [mul_assoc, ha, mul_smul_comm, ← mul_assoc, ι_mul_comm v hy, smul_mul_assoc, smul_smul,
      mul_assoc, ← Units.val_mul, ← Int.negOnePow_add, Nat.cast_succ, add_mul, one_mul]

variable (k C E)

/-- The exterior algebra on `E` in degree one, with zero differential. -/
noncomputable abbrev exteriorDG : CommDGAlgCat.{u} k :=
  ⟨{  carrier := ExteriorAlgebra C E
      deg := exteriorDeg k C E
      d := 0
      d_mem := fun _ => zero_mem _
      d_d := fun _ => rfl
      d_mul := fun _ _ => by simp },
    fun {m n x y} (hx : x ∈ exteriorDeg k C E m) (hy : y ∈ exteriorDeg k C E n) => by
      rcases lt_or_ge m 0 with hm | hm
      · simp [eq_zero_of_mem_exteriorDeg k C E hm hx]
      rcases lt_or_ge n 0 with hn | hn
      · simp [eq_zero_of_mem_exteriorDeg k C E hn hy]
      obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hm
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      exact exterior_mul_comm (mem_exteriorDeg.1 hx) (mem_exteriorDeg.1 hy)⟩

variable {k C E}

/-- A generator has degree one. -/
theorem ι_mem_exteriorDG (v : E) :
    ExteriorAlgebra.ι C v ∈ (exteriorDG k C E).obj.deg 1 := by
  change _ ∈ exteriorDeg k C E ((1 : ℕ) : ℤ)
  rw [mem_exteriorDeg]
  exact (pow_one (LinearMap.range (ExteriorAlgebra.ι C (M := E)))).ge (LinearMap.mem_range_self _ v)

variable (C E) in
/-- A graded module over `C` with a differential and anticommuting operators of degree one
indexed by `E`. -/
structure ExteriorAction (V : Type u) [AddCommGroup V] [Module C V] where
  /-- The pieces. -/
  deg : ℤ → AddSubgroup V
  isInternal : DirectSum.IsInternal deg
  smul_mem : ∀ {n : ℤ} (c : C) {x : V}, x ∈ deg n → c • x ∈ deg n
  /-- The operators. -/
  γ : E →ₗ[C] Module.End C V
  γ_sq : ∀ v, γ v * γ v = 0
  γ_mem : ∀ {n : ℤ} (v : E) {x : V}, x ∈ deg n → γ v x ∈ deg (n + 1)
  /-- The differential. -/
  d : Module.End C V
  d_mem : ∀ {n : ℤ} {x : V}, x ∈ deg n → d x ∈ deg (n - 1)
  d_d : ∀ x, d (d x) = 0
  d_γ : ∀ v x, d (γ v x) + γ v (d x) = 0

namespace ExteriorAction

variable {V : Type u} [AddCommGroup V] [Module C V] (K : ExteriorAction C E V)

/-- The action of the exterior algebra. -/
noncomputable def act : ExteriorAlgebra C E →ₐ[C] Module.End C V :=
  ExteriorAlgebra.lift C ⟨K.γ, K.γ_sq⟩

theorem act_ι (v : E) : K.act (ExteriorAlgebra.ι C v) = K.γ v :=
  ExteriorAlgebra.lift_ι_apply C _ _ v

/-- The action adds degrees. -/
theorem act_mem {i : ℕ} {a : ExteriorAlgebra C E} (ha : a ∈ ⋀[C]^i E) {n : ℤ} {x : V}
    (hx : x ∈ K.deg n) : K.act a x ∈ K.deg ((i : ℤ) + n) := by
  induction ha using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [AlgHom.commutes, Module.algebraMap_end_apply, Nat.cast_zero, zero_add]
    exact K.smul_mem r hx
  | add a b l _ _ ha hb =>
    rw [map_add, LinearMap.add_apply]
    exact add_mem ha hb
  | mem_mul m hm l a _ ha =>
    obtain ⟨v, rfl⟩ := hm
    rw [map_mul, Module.End.mul_apply, act_ι, Nat.cast_succ, add_right_comm]
    exact K.γ_mem v ha

/-- The action commutes with the differential up to the sign of the degree. -/
theorem d_act {i : ℕ} {a : ExteriorAlgebra C E} (ha : a ∈ ⋀[C]^i E) (x : V) :
    K.d (K.act a x) = ((i : ℤ).negOnePow : ℤ) • K.act a (K.d x) := by
  induction ha using Submodule.pow_induction_on_left' with
  | algebraMap r => simp [AlgHom.commutes]
  | add a b l _ _ ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, smul_add]
  | mem_mul m hm l a _ ha =>
    obtain ⟨v, rfl⟩ := hm
    rw [map_mul, Module.End.mul_apply, Module.End.mul_apply, act_ι,
      eq_neg_of_add_eq_zero_left (K.d_γ v (K.act a x)), ha, map_zsmul, ← neg_smul, Nat.cast_succ,
      Int.negOnePow_succ, Units.val_neg]

variable (k)

/-- The dg module of an action. -/
noncomputable abbrev toDGModule : DGModule (exteriorDG k C E).obj where
  carrier := V
  module := Module.compHom V K.act.toRingHom
  deg := K.deg
  isInternal := K.isInternal
  smul_mem {m n a x} (ha : a ∈ exteriorDeg k C E m) hx := by
    rcases lt_or_ge m 0 with hm | hm
    · obtain rfl := eq_zero_of_mem_exteriorDeg k C E hm ha
      change K.act 0 x ∈ K.deg (m + n)
      simp
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hm
      exact K.act_mem (mem_exteriorDeg.1 ha) hx
  d := K.d.toAddMonoidHom
  d_mem hx := K.d_mem hx
  d_d := K.d_d
  d_smul {m a} x (ha : a ∈ exteriorDeg k C E m) := by
    change K.d (K.act a x) = K.act 0 x + (m.negOnePow : ℤ) • K.act a (K.d x)
    rw [map_zero, LinearMap.zero_apply, zero_add]
    rcases lt_or_ge m 0 with hm | hm
    · obtain rfl := eq_zero_of_mem_exteriorDeg k C E hm ha
      simp
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hm
      exact K.d_act (mem_exteriorDeg.1 ha) x

end ExteriorAction

open scoped CliffordAlgebra

variable (k) in
/-- The contraction by a linear form. -/
noncomputable def contractionMap (φ : Module.Dual C E) :
    ExteriorAlgebra C E →ₗ[k] ExteriorAlgebra C E :=
  (CliffordAlgebra.contractLeft φ).restrictScalars k

/-- The contraction by a linear form is a derivation, on homogeneous elements. -/
theorem contractLeft_mul {i : ℕ} {a : ExteriorAlgebra C E} (ha : a ∈ ⋀[C]^i E)
    (φ : Module.Dual C E) (b : ExteriorAlgebra C E) :
    CliffordAlgebra.contractLeft φ (a * b) = CliffordAlgebra.contractLeft φ a * b +
      ((i : ℤ).negOnePow : ℤ) • (a * CliffordAlgebra.contractLeft φ b) := by
  induction ha using Submodule.pow_induction_on_left' with
  | algebraMap r => simp [CliffordAlgebra.contractLeft_algebraMap_mul,
      CliffordAlgebra.contractLeft_algebraMap]
  | add a b l _ _ ha hb => simp only [add_mul, map_add, ha, hb, smul_add]; abel
  | mem_mul m hm l a _ ha =>
    obtain ⟨v, rfl⟩ := hm
    rw [mul_assoc, CliffordAlgebra.contractLeft_ι_mul, ha, CliffordAlgebra.contractLeft_ι_mul,
      sub_mul, smul_mul_assoc, mul_assoc, mul_add, mul_smul_comm, ← mul_assoc, mul_assoc _ a,
      Nat.cast_succ, Int.negOnePow_succ, Units.val_neg, neg_smul]
    abel

/-- The contraction by a linear form lowers degrees by one. -/
theorem contractLeft_mem {i : ℕ} {a : ExteriorAlgebra C E} (ha : a ∈ ⋀[C]^i E)
    (φ : Module.Dual C E) :
    CliffordAlgebra.contractLeft φ a ∈ exteriorDeg k C E ((i : ℤ) - 1) := by
  induction ha using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [CliffordAlgebra.contractLeft_algebraMap]
    exact zero_mem _
  | add a b l _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mem_mul m hm l a ha' ha =>
    obtain ⟨v, rfl⟩ := hm
    rw [CliffordAlgebra.contractLeft_ι_mul, Nat.cast_succ, add_sub_cancel_right]
    refine sub_mem (mem_exteriorDeg.2 (Submodule.smul_mem _ _ ha')) ?_
    rw [show (l : ℤ) = 1 + ((l : ℤ) - 1) by ring]
    exact SetLike.mul_mem_graded (ι_mem_exteriorDG (k := k) v) ha

variable (k) in
/-- The contraction by a linear form, as an odd derivation. -/
noncomputable def contractionDerivation (φ : Module.Dual C E) :
    oddDerivations (exteriorDG k C E).obj :=
  ⟨contractionMap k φ, fun {n a} (ha : a ∈ exteriorDeg k C E n) => by
    rcases lt_or_ge n 0 with hn | hn
    · obtain rfl := eq_zero_of_mem_exteriorDeg k C E hn ha
      rw [map_zero]
      exact zero_mem _
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      exact contractLeft_mem (mem_exteriorDeg.1 ha) φ, fun a b => by
    induction a using DirectSum.Decomposition.inductionOn (exteriorDG k C E).obj.deg with
    | zero => simp
    | add a a' ha ha' => simp only [add_mul, map_add, ha, ha']; abel
    | @homogeneous n a =>
      rw [twist_apply a.2, smul_mul_assoc]
      rcases lt_or_ge n 0 with hn | hn
      · simp [eq_zero_of_mem_exteriorDeg k C E hn a.2]
      · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hn
        exact contractLeft_mul (mem_exteriorDeg.1 a.2) φ b, fun a => by
    change contractionMap k φ 0 = -(0 : ExteriorAlgebra C E)
    rw [map_zero, neg_zero]⟩

namespace ExteriorAction

variable {V : Type u} [AddCommGroup V] [Module C V] (K : ExteriorAction C E V) (φ : Module.Dual C E)
  (ψ : Module.End C V) (hψ : ∀ v x, ψ (K.γ v x) + K.γ v (ψ x) = φ v • x)

include hψ in
/-- An operator with the linear form as commutator lies over the contraction, pulled back along
any map carrying a derivation to the contraction. -/
theorem map_smul_pullback {R : CommDGAlgCat.{u} k} (ρ : R ⟶ exteriorDG k C E)
    (δ : oddDerivations R.obj)
    (hδ : ∀ a, ρ.hom.toAlgHom (δ.1 a) = (contractionDerivation k φ).1 (ρ.hom.toAlgHom a))
    (a : R.obj.carrier) (x : ((K.toDGModule k).restrictScalars ρ.hom).carrier) :
    let M := (K.toDGModule k).restrictScalars ρ.hom
    let ψ' : M.carrier →+ M.carrier := ψ.toAddMonoidHom
    ψ' (a • x) = δ.1 a • x + twist R.obj a • ψ' x := by
  intro M ψ'
  have key : ∀ (b : ExteriorAlgebra C E) (x : V), ψ (K.act b x) =
      K.act (CliffordAlgebra.contractLeft φ b) x +
        K.act (twist (exteriorDG k C E).obj b) (ψ x) := fun b => by
    induction b using DirectSum.Decomposition.inductionOn (fun i : ℕ => ⋀[C]^i E) with
    | zero => simp
    | add a b ha hb => intro x; simp only [map_add, LinearMap.add_apply, ha, hb]; abel
    | @homogeneous i b =>
      intro x
      rw [twist_apply (mem_exteriorDeg (k := k).2 b.2), map_zsmul, LinearMap.smul_apply]
      obtain ⟨b, hb⟩ := b
      dsimp only
      induction hb using Submodule.pow_induction_on_left' generalizing x with
      | algebraMap r => simp [AlgHom.commutes, CliffordAlgebra.contractLeft_algebraMap]
      | add a b l _ _ ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, smul_add]; abel
      | mem_mul m hm l a _ ha =>
        obtain ⟨v, rfl⟩ := hm
        rw [map_mul, Module.End.mul_apply, Module.End.mul_apply, act_ι,
          eq_sub_of_add_eq (hψ v (K.act a x)), ha, map_add, map_zsmul,
          CliffordAlgebra.contractLeft_ι_mul, map_sub, map_smul, map_mul, LinearMap.sub_apply,
          LinearMap.smul_apply, Module.End.mul_apply, act_ι, Nat.cast_succ, Int.negOnePow_succ,
          Units.val_neg, neg_smul]
        abel
  let y : V := x
  change ψ (K.act (ρ.hom.toAlgHom a) y) = K.act (ρ.hom.toAlgHom (δ.1 a)) y +
    K.act (ρ.hom.toAlgHom (twist R.obj a)) (ψ y)
  rw [key, hδ, Twist.map_twist]
  rfl

end ExteriorAction

end DerivedGeometry.SupportConditions
