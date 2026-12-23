import Canon.AlgebraicGeometry.AbelianVariety.TateModule
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

open CategoryTheory MonObj MonoidalCategory Opposite
open scoped TensorProduct

noncomputable section

namespace AddCommGroup

/-- The Tate module of the finite group
`ℤ/ℓ ≅ ℓ⁻¹ℤ/ℤ` is zero, not `ℤ_ℓ`; the statement as catalogued is false. -/
theorem tateModule_zmod_prime_eq_bot (ℓ : ℕ) : tateModule (ZMod ℓ) (ℓ : ℤ) = ⊥ :=
  eq_bot_iff.2 fun x hx => AddSubgroup.mem_bot.2 <| funext fun n => by
    rw [← ((mem_tateModule _ _ _).1 hx).2 n, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self,
      zero_mul]
    rfl

/-- Weak form of `T_ℓ(ℚ/ℤ) ≅ ℤ_ℓ`: for every
prime `ℓ`, `(1/ℓⁿ mod ℤ)ₙ` is a non-zero element of `T_ℓ(ℚ/ℤ)`. -/
theorem one_div_pow_mem_tateModule_ratCircle (ℓ : ℕ) [hℓ : Fact ℓ.Prime] :
    (fun n => ((1 / ℓ ^ n : ℚ) : AddCircle (1 : ℚ))) ∈ tateModule (AddCircle (1 : ℚ)) (ℓ : ℤ) ∧
      (fun n => ((1 / ℓ ^ n : ℚ) : AddCircle (1 : ℚ))) ≠ 0 := by
  have hℓ0 : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hℓ.out.ne_zero
  refine ⟨⟨fun n => ?_, fun n => ?_⟩, fun h => ?_⟩
  · rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul,
      show (((ℓ : ℤ) ^ n : ℤ) : ℚ) * (1 / ℓ ^ n) = 1 by push_cast; field_simp]
    exact AddCircle.coe_period _
  · rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
    congr 1
    push_cast
    rw [pow_succ]
    field_simp
  · have h1 := congrFun h 1
    simp only [pow_one, Pi.zero_apply] at h1
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff _).1 h1
    rw [zsmul_eq_mul, _root_.mul_one] at hm
    have h3 : (m : ℚ) * ℓ = 1 := by rw [hm]; field_simp
    have h4 : m * (ℓ : ℤ) = 1 := by exact_mod_cast h3
    have h5 : (ℓ : ℤ) ∣ 1 := ⟨m, by rw [mul_comm]; exact h4.symm⟩
    exact hℓ.out.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h5)

end AddCommGroup

namespace AlgebraicGeometry.GroupScheme

universe u

variable {k : Type u} [Field k] (A : Over (Spec (.of k))) [GrpObj A] [IsCommMonObj A]

/-- Multiplication by `m`, `(𝟙 A)^m`, is a homomorphism of a commutative group scheme. -/
instance isMonHom_one_pow (m : ℕ) : IsMonHom ((𝟙 A) ^ m) := by
  induction m with
  | zero => rw [pow_zero, Hom.one_def]; infer_instance
  | succ m ih => rw [pow_succ, Hom.mul_def]; infer_instance

/-- The `K`-points of `Spec k` form the trivial group. -/
instance subsingleton_points_tensorUnit (K : Type u) [Field K] [Algebra k K] :
    Subsingleton (Points (𝟙_ (Over (Spec (.of k)))) K) :=
  ⟨fun x y => CartesianMonoidalCategory.toUnit_unique (x : _ ⟶ _) y⟩

/-- `A_1(K) = 0`. -/
theorem torsionPoints_one (K : Type u) [Field K] [Algebra k K] : torsionPoints A 1 K = ⊥ :=
  eq_bot_iff.2 fun x hx => AddSubgroup.mem_bot.2 <| by
    simpa using (AddSubgroup.torsionBy.nsmul_iff (n := 1)).1 hx

/-- Degenerate case: `A_0(K) = A(K)`. -/
theorem torsionPoints_zero (K : Type u) [Field K] [Algebra k K] : torsionPoints A 0 K = ⊤ :=
  eq_top_iff.2 fun x _ => (AddSubgroup.torsionBy.nsmul_iff (n := 0)).2 (zero_nsmul x)

/-- Characterisation: `A_n(K) ⊆ A_{nm}(K)`. -/
theorem torsionPoints_le_mul (n m : ℕ) (K : Type u) [Field K] [Algebra k K] :
    torsionPoints A n K ≤ torsionPoints A (n * m) K := fun x hx =>
  (AddSubgroup.torsionBy.nsmul_iff (n := n * m)).2 <| by
    rw [mul_nsmul, (AddSubgroup.torsionBy.nsmul_iff (n := n)).1 hx, nsmul_zero]

/-- Characterisation: the `n`-th component of an element of `T_ℓA` is an `ℓⁿ`-torsion point of
`A(k^sep)`. -/
theorem tateModule_apply_mem_torsionPoints (ℓ : ℕ) (t : tateModule A ℓ) (n : ℕ) :
    t.1 n ∈ torsionPoints A (ℓ ^ n) (SeparableClosure k) :=
  (AddSubgroup.torsionBy.nsmul_iff (n := ℓ ^ n)).2 <| by
    have h := t.2.1 n
    rwa [← Nat.cast_pow, natCast_zsmul] at h

/-- Characterisation: `T_ℓA` has no `ℓ`-torsion. -/
theorem tateModule_eq_zero_of_ell_smul_eq_zero (ℓ : ℕ) (t : tateModule A ℓ)
    (ht : (ℓ : ℤ) • t = 0) : t = 0 :=
  Subtype.ext <| funext fun n =>
    (t.2.2 n).symm.trans (congrFun (congrArg Subtype.val ht) (n + 1))

/-- Degenerate case: `T_ℓ(Spec k) = 0`. -/
theorem subsingleton_tateModule_tensorUnit (ℓ : ℕ) :
    Subsingleton (tateModule (𝟙_ (Over (Spec (.of k)))) ℓ) :=
  ⟨fun _ _ => Subtype.ext <| funext fun _ => Subsingleton.elim _ _⟩

/-- Characterisation: `ℓ` is invertible on `V_ℓA` (every vector is divisible by `ℓ`). -/
theorem rationalTateModule_exists_ell_smul_eq (ℓ : ℕ) [Fact ℓ.Prime]
    (v : rationalTateModule A ℓ) : ∃ w : rationalTateModule A ℓ, (ℓ : ℤ_[ℓ]) • w = v := by
  refine ⟨(ℓ : ℚ_[ℓ])⁻¹ • v, ?_⟩
  rw [← algebraMap_smul ℚ_[ℓ] (ℓ : ℤ_[ℓ]), smul_smul, map_natCast,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero), one_smul]

/-- Degenerate case: `V_ℓ(Spec k) = 0`. -/
theorem subsingleton_rationalTateModule_tensorUnit (ℓ : ℕ) [Fact ℓ.Prime] :
    Subsingleton (rationalTateModule (𝟙_ (Over (Spec (.of k)))) ℓ) := by
  have := subsingleton_tateModule_tensorUnit (k := k) ℓ
  refine subsingleton_of_forall_eq 0 fun v => ?_
  induction v using TensorProduct.induction_on with
  | zero => rfl
  | tmul q t => rw [Subsingleton.elim t 0, TensorProduct.tmul_zero]
  | add v w hv hw => rw [hv, hw, add_zero]

/-- Characterisation: the map on points induced by multiplication by `m` is multiplication by
`m`. -/
theorem pointsMap_one_pow (m : ℕ) (K : Type u) [Field K] [Algebra k K] (x : Points A K) :
    pointsMap ((𝟙 A) ^ m) K x = m • x :=
  (MonObj.comp_pow (𝟙 A) m (x : _ ⟶ _)).trans (congrArg (· ^ m) (Category.comp_id (x : _ ⟶ _)))

/-- Characterisation: `α : A → B` maps `A_n(K)` into `B_n(K)`. -/
theorem pointsMap_mem_torsionPoints {B : Over (Spec (.of k))} [GrpObj B] [IsCommMonObj B]
    (α : A ⟶ B) [IsMonHom α] (n : ℕ) (K : Type u) [Field K] [Algebra k K] {x : Points A K}
    (hx : x ∈ torsionPoints A n K) : pointsMap α K x ∈ torsionPoints B n K :=
  (AddSubgroup.torsionBy.nsmul_iff (n := n)).2 <| by
    rw [← map_nsmul, (AddSubgroup.torsionBy.nsmul_iff (n := n)).1 hx, map_zero]

/-- Agreement: the functor `T_ℓ` takes an abelian variety `B` to `T_ℓB = lim B_{ℓⁿ}(k^sep)`. -/
theorem tateModuleFunctor_obj_apply_mem (ℓ : ℕ) [Fact ℓ.Prime] (B : AbelianVarietyCat k)
    (t : (AbelianVarietyCat.tateModuleFunctor k ℓ).obj B) (n : ℕ) :
    (show tateModule B.obj.X ℓ from t).1 n ∈ torsionPoints B.obj.X (ℓ ^ n) (SeparableClosure k) :=
  tateModule_apply_mem_torsionPoints B.obj.X ℓ _ n

/-- Characterisation: the Galois action on points commutes with a homomorphism `α : A → B`. -/
theorem pointsMap_smul {B : Over (Spec (.of k))} [GrpObj B] [IsCommMonObj B] (α : A ⟶ B)
    [IsMonHom α] (K : Type u) [Field K] [Algebra k K] (σ : K ≃ₐ[k] K) (x : Points A K) :
    pointsMap α K (σ • x) = σ • pointsMap α K x :=
  Category.assoc ((algSpec (.of k)).map (CommAlgCat.ofHom (σ : K →ₐ[k] K)).op) (x : _ ⟶ A) α

/-- Characterisation: `T_ℓα` is `Gal(k^sep/k)`-equivariant, `T_ℓα ∘ σ = σ ∘ T_ℓα`. -/
theorem tateModuleLinearMap_comp_tateModuleGaloisRep {B : Over (Spec (.of k))} [GrpObj B]
    [IsCommMonObj B] (α : A ⟶ B) [IsMonHom α] (ℓ : ℕ) [Fact ℓ.Prime]
    (σ : SeparableClosure k ≃ₐ[k] SeparableClosure k) :
    AddCommGroup.tateModuleLinearMap (pointsMap α _) ℓ ∘ₗ tateModuleGaloisRep A ℓ σ =
      tateModuleGaloisRep B ℓ σ ∘ₗ AddCommGroup.tateModuleLinearMap (pointsMap α _) ℓ :=
  LinearMap.ext fun x => Subtype.ext <| funext fun n => pointsMap_smul A α _ σ (x.1 n)

/-- Characterisation: `σ ∈ Gal(k^sep/k)` acts on `T_ℓA` componentwise through its action on
`A(k^sep)`, `(σt)ₙ = σ • tₙ` (false for the trivial representation, as the action on points is
not trivial: `Gm.exists_smul_ne`). -/
theorem tateModuleGaloisRep_apply_apply (ℓ : ℕ) [Fact ℓ.Prime]
    (σ : SeparableClosure k ≃ₐ[k] SeparableClosure k) (t : tateModule A ℓ) (n : ℕ) :
    (tateModuleGaloisRep A ℓ σ t).1 n = σ • t.1 n :=
  rfl

/-- The `K`-point `Spec K → Spec k → A` of a `k`-point `y : Spec k → A`. -/
def pointOfBase (K : Type u) [Field K] [Algebra k K] (y : Points A k) : Points A K :=
  (algSpec (.of k)).map (CommAlgCat.ofHom (Algebra.ofId k K)).op ≫
    (y : (algSpec (.of k)).obj (op (CommAlgCat.of k k)) ⟶ A)

/-- Test (Galois invariance of rational points): the `K`-point `Spec K → Spec k → A` of a
`k`-point of `A` is fixed by every `σ ∈ Aut_k(K)`. -/
theorem smul_pointOfBase (K : Type u) [Field K] [Algebra k K] (σ : K ≃ₐ[k] K)
    (y : Points A k) : σ • pointOfBase A K y = pointOfBase A K y := by
  revert y
  change ∀ y : (algSpec (.of k)).obj (op (CommAlgCat.of k k)) ⟶ A,
    (algSpec (.of k)).map (CommAlgCat.ofHom (σ : K →ₐ[k] K)).op ≫
      (algSpec (.of k)).map (CommAlgCat.ofHom (Algebra.ofId k K)).op ≫ y =
      (algSpec (.of k)).map (CommAlgCat.ofHom (Algebra.ofId k K)).op ≫ y
  intro y
  rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, ← op_comp]
  congr 3
  exact CommAlgCat.hom_ext (Subsingleton.elim _ _)

/-- Characterisation: the representation on `V_ℓA` is the base change of the one on `T_ℓA`,
`σ(q ⊗ t) = q ⊗ σt`. -/
theorem rationalTateModuleGaloisRep_tmul (ℓ : ℕ) [Fact ℓ.Prime]
    (σ : SeparableClosure k ≃ₐ[k] SeparableClosure k) (q : ℚ_[ℓ]) (t : tateModule A ℓ) :
    rationalTateModuleGaloisRep A ℓ σ (q ⊗ₜ t) = q ⊗ₜ tateModuleGaloisRep A ℓ σ t :=
  LinearMap.baseChange_tmul _ _ _

/-- Degenerate case: `Gal(k^sep/k)` acts trivially on `T_ℓ(Spec k)`. -/
theorem tateModuleGaloisRep_tensorUnit (ℓ : ℕ) [Fact ℓ.Prime]
    (σ : SeparableClosure k ≃ₐ[k] SeparableClosure k) :
    tateModuleGaloisRep (𝟙_ (Over (Spec (.of k)))) ℓ σ = 1 :=
  have := subsingleton_tateModule_tensorUnit (k := k) ℓ
  LinearMap.ext fun _ => Subsingleton.elim _ _

/-- Degenerate case: `Gal(k^sep/k)` acts trivially on `V_ℓ(Spec k)`. -/
theorem rationalTateModuleGaloisRep_tensorUnit (ℓ : ℕ) [Fact ℓ.Prime]
    (σ : SeparableClosure k ≃ₐ[k] SeparableClosure k) :
    rationalTateModuleGaloisRep (𝟙_ (Over (Spec (.of k)))) ℓ σ = 1 :=
  have := subsingleton_rationalTateModule_tensorUnit (k := k) ℓ
  LinearMap.ext fun _ => Subsingleton.elim _ _

variable (k) in
/-- The multiplicative group `𝔾_m = Spec k[T, T⁻¹]` over `k`, a commutative group object
through the Hopf algebra `k[T, T⁻¹]`. -/
abbrev Gm : Over (Spec (.of k)) :=
  (Spec (CommRingCat.of (LaurentPolynomial k))).asOver (Spec (.of k))

namespace Gm

/-- The `k`-algebra map `k[T, T⁻¹] → K`, `T ↦ u`, of a unit `u ∈ Kˣ`. -/
def evalUnit {K : Type u} [Field K] [Algebra k K] (u : Kˣ) : LaurentPolynomial k →ₐ[k] K where
  toRingHom := LaurentPolynomial.eval₂ (algebraMap k K) u
  commutes' r := by
    rw [LaurentPolynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    exact LaurentPolynomial.eval₂_C _ _ _

variable (k) in
/-- The `K`-point `x_u : Spec K → 𝔾_m` of a unit `u ∈ Kˣ`, from `T ↦ u`. -/
def unitPoint (K : Type u) [Field K] [Algebra k K] (u : Kˣ) : Points (Gm k) K :=
  (algSpec (.of k)).map (CommAlgCat.ofHom (evalUnit (k := k) u)).op

/-- Characterisation: `σ ∈ Aut_k(K)` moves the `K`-point of `u ∈ Kˣ` to that of `σ(u)`,
`σ • x_u = x_{σ u}` (false for the trivial action). -/
theorem smul_unitPoint (K : Type u) [Field K] [Algebra k K] (σ : K ≃ₐ[k] K) (u : Kˣ) :
    σ • unitPoint k K u = unitPoint k K (Units.map (σ : K →* K) u) := by
  change (algSpec (.of k)).map (CommAlgCat.ofHom (σ : K →ₐ[k] K)).op ≫
    (algSpec (.of k)).map (CommAlgCat.ofHom (evalUnit (k := k) u)).op =
    (algSpec (.of k)).map (CommAlgCat.ofHom (evalUnit (k := k) (Units.map (σ : K →* K) u))).op
  rw [← CategoryTheory.Functor.map_comp, ← op_comp]
  congr 2
  refine CommAlgCat.hom_ext (AddMonoidAlgebra.algHom_ext (fun n => ?_) (Subsingleton.elim _ _))
  change σ (LaurentPolynomial.eval₂ (algebraMap k K) u (LaurentPolynomial.T n)) =
    LaurentPolynomial.eval₂ (algebraMap k K) (Units.map (σ : K →* K) u) (LaurentPolynomial.T n)
  rw [LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_T, ← map_zpow, Units.coe_map]
  rfl

/-- Distinct units give distinct `K`-points of `𝔾_m`. -/
theorem unitPoint_injective (K : Type u) [Field K] [Algebra k K] :
    Function.Injective (unitPoint k K) := fun u v h => by
  have h1 := congrArg CommAlgCat.Hom.hom (Quiver.Hom.op_inj (algSpec.fullyFaithful.map_injective h))
  have h2 := DFunLike.congr_fun h1 (LaurentPolynomial.T 1)
  change LaurentPolynomial.eval₂ (algebraMap k K) u (LaurentPolynomial.T 1) =
    LaurentPolynomial.eval₂ (algebraMap k K) v (LaurentPolynomial.T 1) at h2
  rw [LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_T, zpow_one, zpow_one] at h2
  exact Units.ext h2

/-- Test (the action is not trivial): every `σ ≠ 1` in `Aut_k(K)` moves some `K`-point of
`𝔾_m`, namely `x_a` for any `a ∈ K` with `σ(a) ≠ a`. -/
theorem exists_smul_ne (K : Type u) [Field K] [Algebra k K] (σ : K ≃ₐ[k] K) (hσ : σ ≠ 1) :
    ∃ x : Points (Gm k) K, σ • x ≠ x := by
  obtain ⟨a, ha⟩ : ∃ a, σ a ≠ a := by
    by_contra! h
    exact hσ (AlgEquiv.ext h)
  have ha0 : a ≠ 0 := fun h => ha (by rw [h, map_zero])
  refine ⟨unitPoint k K (Units.mk0 a ha0), fun h => ha ?_⟩
  rw [smul_unitPoint] at h
  exact congrArg Units.val (unitPoint_injective K h)

end Gm

/-- Characterisation: `A_{ℓⁿ}(k^sep) ⊆ A(ℓ^∞)` for every `n`. -/
theorem torsionPoints_le_primaryComponent (ℓ n : ℕ) :
    torsionPoints A (ℓ ^ n) (SeparableClosure k) ≤ primaryComponent A ℓ := fun _ hx =>
  AddCommGroup.mem_primaryComponent.2 ⟨n, (AddSubgroup.torsionBy.nsmul_iff (n := ℓ ^ n)).1 hx⟩

/-- Non-instance: a point of order prime to `ℓ` is not in `A(ℓ^∞)` unless it is zero. -/
theorem primaryComponent_inf_torsionPoints_eq_bot (ℓ m : ℕ) (h : Nat.Coprime ℓ m) :
    primaryComponent A ℓ ⊓ torsionPoints A m (SeparableClosure k) = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  rw [AddSubgroup.mem_inf] at hx
  obtain ⟨j, hj⟩ := AddCommGroup.mem_primaryComponent.1 hx.1
  have hm := (AddSubgroup.torsionBy.nsmul_iff (n := m)).1 hx.2
  have h1 : addOrderOf x ∣ 1 := (Nat.Coprime.pow_left j h).gcd_eq_one ▸
    Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero hj) (addOrderOf_dvd_of_nsmul_eq_zero hm)
  exact AddSubgroup.mem_bot.2 (AddMonoid.addOrderOf_eq_one_iff.1 (Nat.dvd_one.1 h1))

/-- Degenerate case: `A(ℓ^∞) = 0` for `A = Spec k`. -/
theorem primaryComponent_tensorUnit (ℓ : ℕ) :
    primaryComponent (𝟙_ (Over (Spec (.of k)))) ℓ = ⊥ :=
  eq_bot_iff.2 fun x _ => AddSubgroup.mem_bot.2 (Subsingleton.elim x 0)

end AlgebraicGeometry.GroupScheme
