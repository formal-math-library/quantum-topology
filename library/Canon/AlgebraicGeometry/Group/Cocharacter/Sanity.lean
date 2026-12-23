import Canon.AlgebraicGeometry.Group.Cocharacter
import Mathlib.Algebra.Group.MinimalAxioms

universe u

open CategoryTheory LaurentPolynomial TensorProduct

noncomputable section

namespace AlgebraicGroup.CocharacterExample

/-- The group `Rˣ ⋉ R` of affine maps `x ↦ a x + b` of `R`. -/
@[ext] structure Aff (R : Type u) [CommRing R] where
  /-- The linear part. -/
  a : Rˣ
  /-- The translation part. -/
  b : R

namespace Aff

variable {R : Type u} [CommRing R]

instance : Mul (Aff R) := ⟨fun x y => ⟨x.a * y.a, x.b + x.a * y.b⟩⟩
instance : One (Aff R) := ⟨⟨1, 0⟩⟩
instance : Inv (Aff R) := ⟨fun x => ⟨x.a⁻¹, -(↑x.a⁻¹ * x.b)⟩⟩

@[simp] theorem mul_a (x y : Aff R) : (x * y).a = x.a * y.a := rfl
@[simp] theorem mul_b (x y : Aff R) : (x * y).b = x.b + x.a * y.b := rfl
@[simp] theorem one_a : (1 : Aff R).a = 1 := rfl
@[simp] theorem one_b : (1 : Aff R).b = 0 := rfl
@[simp] theorem inv_a (x : Aff R) : x⁻¹.a = x.a⁻¹ := rfl
@[simp] theorem inv_b (x : Aff R) : x⁻¹.b = -(↑x.a⁻¹ * x.b) := rfl

instance : Group (Aff R) := Group.ofLeftAxioms
  (fun x y z => Aff.ext (mul_assoc _ _ _) (by simp only [mul_b, mul_a, Units.val_mul]; ring))
  (fun x => Aff.ext (one_mul _) (by simp))
  (fun x => Aff.ext (inv_mul_cancel _) (by simp))

end Aff

variable (k : Type u) [Field k]

/-- The group functor `R ↦ Rˣ ⋉ R` (`𝔾_m ⋉ 𝔾_a`, the Borel of `PGL₂`) over `k`. -/
def affFunctor : CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj R := GrpCat.of (Aff R)
  map f := GrpCat.ofHom
    { toFun := fun x => ⟨Units.map f.hom.toRingHom.toMonoidHom x.a, f.hom x.b⟩
      map_one' := Aff.ext (map_one _) (map_zero f.hom)
      map_mul' := fun x y => Aff.ext (map_mul _ _ _) (by simp) }
  map_id _ := GrpCat.hom_ext (MonoidHom.ext fun _ => rfl)
  map_comp _ _ := GrpCat.hom_ext (MonoidHom.ext fun _ => rfl)

theorem lid_map (A B : CommAlgCat.{u} k) (f : A ⟶ B) (x : k ⊗[k] A) :
    Algebra.TensorProduct.lid k B (Algebra.TensorProduct.map (AlgHom.id k k) f.hom x) =
      f.hom (Algebra.TensorProduct.lid k A x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a y => simp [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lid_tmul, map_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The cocharacter `µ(t) = (t, 0)` of `𝔾_m ⋉ 𝔾_a`: `ad(µ(t)) (a, b) = (a, t b)`. -/
def affCocharacter :
    AlgebraicTorus.weilRestrictionGm (F := k) k ⋙ forget₂ CommGrpCat GrpCat ⟶ affFunctor k where
  app A := GrpCat.ofHom
    { toFun := fun t => ⟨Units.map (Algebra.TensorProduct.lid k A : k ⊗[k] A →* A) t, 0⟩
      map_one' := Aff.ext (map_one _) rfl
      map_mul' := fun s t => Aff.ext (map_mul _ _ _) (by simp) }
  naturality A B f := GrpCat.hom_ext (MonoidHom.ext fun t =>
    Aff.ext (Units.ext (lid_map k A B f (Units.val (show (k ⊗[k] A)ˣ from t))))
      (map_zero f.hom).symm)

/-- The inverse cocharacter `µ⁻¹(t) = (t⁻¹, 0)` of `𝔾_m ⋉ 𝔾_a`: `ad(µ⁻¹(t)) (a, b) = (a, t⁻¹ b)`. -/
def affCocharacterInv :
    AlgebraicTorus.weilRestrictionGm (F := k) k ⋙ forget₂ CommGrpCat GrpCat ⟶ affFunctor k where
  app A := GrpCat.ofHom
    { toFun := fun t => ⟨(Units.map (Algebra.TensorProduct.lid k A : k ⊗[k] A →* A) t)⁻¹, 0⟩
      map_one' := Aff.ext
        (show (Units.map _ (1 : (k ⊗[k] A)ˣ))⁻¹ = 1 by rw [map_one, inv_one]) rfl
      map_mul' := fun s t => Aff.ext
        ((congrArg (·⁻¹) (map_mul _ _ _)).trans (mul_inv _ _)) (by simp) }
  naturality A B f := GrpCat.hom_ext (MonoidHom.ext fun t =>
    Aff.ext ((congrArg (·⁻¹) (Units.ext
        (lid_map k A B f (Units.val (show (k ⊗[k] A)ˣ from t))))).trans (map_inv _ _).symm)
      (map_zero f.hom).symm)

/-- The trivial cocharacter `µ(t) = 1`. -/
def trivialCocharacter (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) :
    AlgebraicTorus.weilRestrictionGm (F := k) k ⋙ forget₂ CommGrpCat GrpCat ⟶ G where
  app _ := GrpCat.ofHom 1
  naturality _ _ f := GrpCat.hom_ext (MonoidHom.ext fun _ => (map_one (G.map f).hom).symm)

end AlgebraicGroup.CocharacterExample

namespace AlgebraicGroup

open CocharacterExample

variable {k : Type u} [Field k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}
  (μ : AlgebraicTorus.weilRestrictionGm (F := k) k ⋙ forget₂ CommGrpCat GrpCat ⟶ G)
  (R : CommAlgCat.{u} k)

/-- `M_µ ⊆ P_µ`: on the centraliser the orbit map is constant, so `lim_{t → 0}` exists. -/
theorem cocharacterLevi_le_cocharacterParabolic :
    cocharacterLevi μ R ≤ cocharacterParabolic μ R := by
  intro g hg
  rw [cocharacterParabolic, Subgroup.mem_comap, MonoidHom.mem_range]
  refine ⟨(G.map (CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Polynomial R)))).hom g, ?_⟩
  have hι : CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Polynomial R)) ≫
      CommAlgCat.ofHom ((Polynomial.toLaurentAlg (R := R)).restrictScalars k) =
        CommAlgCat.ofHom (IsScalarTower.toAlgHom k R R[T;T⁻¹]) := by
    rw [← CommAlgCat.ofHom_comp]
    exact congrArg CommAlgCat.ofHom
      (AlgHom.ext fun r => (Polynomial.toLaurentAlg (R := R)).commutes r)
  rw [← MonoidHom.comp_apply, ← GrpCat.hom_comp, ← G.map_comp, hι]
  simp only [cocharacterConj, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  exact (mul_inv_eq_iff_eq_mul.mpr (hg _ _ _).eq.symm).symm

/-- `M_µ ⊆ P_µ^std`: on the centraliser the orbit map is constant, so `lim_{t → ∞}` exists. -/
theorem cocharacterLevi_le_cocharacterParabolicStd :
    cocharacterLevi μ R ≤ cocharacterParabolicStd μ R := by
  intro g hg
  rw [cocharacterParabolicStd, Subgroup.mem_comap, MonoidHom.mem_range]
  refine ⟨(G.map (CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Polynomial R)))).hom g, ?_⟩
  have hι : CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Polynomial R)) ≫
      CommAlgCat.ofHom (((LaurentPolynomial.invert (R := R)).toAlgHom.comp
        (Polynomial.toLaurentAlg (R := R))).restrictScalars k) =
        CommAlgCat.ofHom (IsScalarTower.toAlgHom k R R[T;T⁻¹]) := by
    rw [← CommAlgCat.ofHom_comp]
    exact congrArg CommAlgCat.ofHom (AlgHom.ext fun r =>
      ((LaurentPolynomial.invert (R := R)).toAlgHom.comp Polynomial.toLaurentAlg).commutes r)
  rw [← MonoidHom.comp_apply, ← GrpCat.hom_comp, ← G.map_comp, hι]
  simp only [cocharacterConj, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  exact (mul_inv_eq_iff_eq_mul.mpr (hg _ _ _).eq.symm).symm

/-- Degenerate case: for the trivial cocharacter, `M_µ = G`. -/
theorem cocharacterLevi_trivial : cocharacterLevi (trivialCocharacter k G) R = ⊤ :=
  eq_top_iff.2 fun _ _ _ _ _ => Commute.one_right _

/-- Degenerate case: for the trivial cocharacter, `P_µ = P_µ^std = G`. -/
theorem cocharacterParabolic_trivial :
    cocharacterParabolic (trivialCocharacter k G) R = ⊤ ∧
      cocharacterParabolicStd (trivialCocharacter k G) R = ⊤ :=
  ⟨eq_top_iff.2 ((cocharacterLevi_trivial R).ge.trans
      (cocharacterLevi_le_cocharacterParabolic _ R)),
    eq_top_iff.2 ((cocharacterLevi_trivial R).ge.trans
      (cocharacterLevi_le_cocharacterParabolicStd _ R))⟩

/-- The orbit map of `µ(t) = (t, 0)` on `𝔾_m ⋉ 𝔾_a`: `ad(µ(t)) (a, b) = (a, t b)`. -/
theorem cocharacterConj_aff (x : Aff R) : cocharacterConj (affCocharacter k) R x =
    ⟨Units.map (algebraMap R R[T;T⁻¹] : R →* R[T;T⁻¹]) x.a,
      T 1 * algebraMap R R[T;T⁻¹] x.b⟩ := by
  let τ : (R[T;T⁻¹])ˣ := Units.map
    (Algebra.TensorProduct.lid k R[T;T⁻¹] : k ⊗[k] R[T;T⁻¹] →* R[T;T⁻¹])
    (Units.map (Algebra.TensorProduct.includeRight (R := k) (A := k)
      (B := R[T;T⁻¹])).toMonoidHom (isUnit_T 1).unit)
  have hτ : (τ : R[T;T⁻¹]) = T 1 := by
    show (1 : k) • (T 1 : R[T;T⁻¹]) = T 1
    exact one_smul _ _
  have e : cocharacterConj (affCocharacter k) R x = (⟨τ, 0⟩ : Aff R[T;T⁻¹]) *
      (⟨Units.map (algebraMap R R[T;T⁻¹] : R →* R[T;T⁻¹]) x.a, algebraMap R R[T;T⁻¹] x.b⟩ :
        Aff R[T;T⁻¹]) * (⟨τ, 0⟩ : Aff R[T;T⁻¹])⁻¹ := rfl
  rw [e]
  refine Aff.ext ?_ ?_
  · show τ * _ * τ⁻¹ = _
    rw [mul_right_comm, mul_inv_cancel, one_mul]
  · show 0 + (τ : R[T;T⁻¹]) * algebraMap R R[T;T⁻¹] x.b + _ * -(_ * 0) = _
    rw [hτ, mul_zero, neg_zero, mul_zero, add_zero, zero_add]

/-- For `µ(t) = (t, 0)` on `𝔾_m ⋉ 𝔾_a`, `P_µ` is everything: `(a, t b) → (a, 0)` as
`t → 0`. -/
theorem cocharacterParabolic_aff (x : Aff R) :
    x ∈ cocharacterParabolic (affCocharacter k) R := by
  refine ⟨⟨Units.map (Polynomial.C : R →+* Polynomial R).toMonoidHom x.a,
    Polynomial.X * Polynomial.C x.b⟩, ?_⟩
  rw [cocharacterConj_aff]
  refine Aff.ext (Units.ext ?_) ?_
  · show Polynomial.toLaurentAlg (Polynomial.C (x.a : R)) = algebraMap R R[T;T⁻¹] x.a
    rw [Polynomial.toLaurentAlg_apply, Polynomial.toLaurent_C, C_eq_algebraMap]
  · show Polynomial.toLaurentAlg (Polynomial.X * Polynomial.C x.b) =
      T 1 * algebraMap R R[T;T⁻¹] x.b
    rw [Polynomial.toLaurentAlg_apply, map_mul, Polynomial.toLaurent_X, Polynomial.toLaurent_C,
      C_eq_algebraMap]

/-- For `µ(t) = (t, 0)` on `𝔾_m ⋉ 𝔾_a`, the translation `x ↦ x + 1` is not in `P_µ^std`
(`(1, t)` has no limit as `t → ∞`); so `P_µ^std ≠ P_µ`. -/
theorem translation_not_mem_cocharacterParabolicStd :
    (⟨1, 1⟩ : Aff k) ∉ cocharacterParabolicStd (affCocharacter k) (CommAlgCat.of k k) := by
  rintro ⟨y, hy⟩
  rw [cocharacterConj_aff] at hy
  have hb : LaurentPolynomial.invert (Polynomial.toLaurentAlg (Aff.b y)) =
      T 1 * algebraMap k k[T;T⁻¹] 1 := congrArg Aff.b hy
  rw [map_one, mul_one, Polynomial.toLaurentAlg_apply] at hb
  have h2 : Polynomial.toLaurent (Aff.b y) = T (-1) := by
    rw [← involutive_invert (Polynomial.toLaurent (Aff.b y)), hb, invert_T]
  have ht : (T (-1) : k[T;T⁻¹]) = C 1 * T (-1) := by rw [map_one, one_mul]
  have h3 := congrArg trunc h2
  rw [Polynomial.trunc_toLaurent, ht, trunc_C_mul_T, if_neg (by norm_num)] at h3
  rw [h3, map_zero] at h2
  exact (isUnit_T (R := k) (-1)).ne_zero h2.symm

/-- The orbit map of `µ⁻¹(t) = (t⁻¹, 0)` on `𝔾_m ⋉ 𝔾_a`: `ad(µ⁻¹(t)) (a, b) = (a, t⁻¹ b)`. -/
theorem cocharacterConj_affInv (x : Aff R) : cocharacterConj (affCocharacterInv k) R x =
    ⟨Units.map (algebraMap R R[T;T⁻¹] : R →* R[T;T⁻¹]) x.a,
      T (-1) * algebraMap R R[T;T⁻¹] x.b⟩ := by
  let τ : (R[T;T⁻¹])ˣ := Units.map
    (Algebra.TensorProduct.lid k R[T;T⁻¹] : k ⊗[k] R[T;T⁻¹] →* R[T;T⁻¹])
    (Units.map (Algebra.TensorProduct.includeRight (R := k) (A := k)
      (B := R[T;T⁻¹])).toMonoidHom (isUnit_T 1).unit)
  have hτ : (τ : R[T;T⁻¹]) = T 1 := by
    show (1 : k) • (T 1 : R[T;T⁻¹]) = T 1
    exact one_smul _ _
  have hτ' : ((τ⁻¹ : (R[T;T⁻¹])ˣ) : R[T;T⁻¹]) = T (-1) :=
    Units.inv_eq_of_mul_eq_one_right (by rw [hτ, ← T_add, add_neg_cancel, T_zero])
  have e : cocharacterConj (affCocharacterInv k) R x = (⟨τ⁻¹, 0⟩ : Aff R[T;T⁻¹]) *
      (⟨Units.map (algebraMap R R[T;T⁻¹] : R →* R[T;T⁻¹]) x.a, algebraMap R R[T;T⁻¹] x.b⟩ :
        Aff R[T;T⁻¹]) * (⟨τ⁻¹, 0⟩ : Aff R[T;T⁻¹])⁻¹ := rfl
  rw [e]
  refine Aff.ext ?_ ?_
  · show τ⁻¹ * _ * τ⁻¹⁻¹ = _
    rw [mul_right_comm, mul_inv_cancel, one_mul]
  · show 0 + ((τ⁻¹ : (R[T;T⁻¹])ˣ) : R[T;T⁻¹]) * algebraMap R R[T;T⁻¹] x.b + _ * -(_ * 0) = _
    rw [hτ', mul_zero, neg_zero, mul_zero, add_zero, zero_add]

/-- For `µ⁻¹(t) = (t⁻¹, 0)` on `𝔾_m ⋉ 𝔾_a`, the translation `x ↦ x + 1` is not in
`P_{µ⁻¹}` (`(1, t⁻¹)` has no limit as `t → 0`); so `P_{µ⁻¹} ≠ G`, and, with
`translation_not_mem_cocharacterParabolicStd`, an instance of `P_µ^std(µ) = P_µ(µ⁻¹)`. -/
theorem translation_not_mem_cocharacterParabolic_inv :
    (⟨1, 1⟩ : Aff k) ∉ cocharacterParabolic (affCocharacterInv k) (CommAlgCat.of k k) := by
  rintro ⟨y, hy⟩
  rw [cocharacterConj_affInv] at hy
  have hb : Polynomial.toLaurentAlg (Aff.b y) = T (-1) * algebraMap k k[T;T⁻¹] 1 :=
    congrArg Aff.b hy
  rw [map_one, mul_one, Polynomial.toLaurentAlg_apply] at hb
  have ht : (T (-1) : k[T;T⁻¹]) = C 1 * T (-1) := by rw [map_one, one_mul]
  have h3 := congrArg trunc hb
  rw [Polynomial.trunc_toLaurent, ht, trunc_C_mul_T, if_neg (by norm_num)] at h3
  rw [h3, map_zero] at hb
  exact (isUnit_T (R := k) (-1)).ne_zero hb.symm

/-- The linear maps `x ↦ a x` (`b = 0`) centralise `µ(t) = (t, 0)`. -/
theorem linear_mem_cocharacterLevi (a : Rˣ) :
    (⟨a, 0⟩ : Aff R) ∈ cocharacterLevi (affCocharacter k) R := fun S f t =>
  Aff.ext (mul_comm _ _) (by show f.hom 0 + _ * 0 = 0 + _ * f.hom 0; simp)

/-- The translation `x ↦ x + 1` does not centralise `µ(t) = (t, 0)`, over any field
(even `𝔽₂`, where `µ` is trivial on `k`-points). -/
theorem translation_not_mem_cocharacterLevi :
    (⟨1, 1⟩ : Aff k) ∉ cocharacterLevi (affCocharacter k) (CommAlgCat.of k k) :=
  fun h => translation_not_mem_cocharacterParabolicStd
    (cocharacterLevi_le_cocharacterParabolicStd (affCocharacter k) (CommAlgCat.of k k) h)

end AlgebraicGroup

namespace AlgebraicTorus.SplitTorusRep

variable {k : Type u} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

/-- The line `k` on which `𝔾_m` acts through the single weight `n`, `ρ(v) = z^n ⊗ v`. -/
def lineRep (n : ℤ) : SplitTorusRep k ℤ k where
  coaction := TensorProduct.mk k _ k (AddMonoidAlgebra.single n 1)
  counit_comp := LinearMap.ext_ring (by
    simp; exact AddMonoidAlgebra.counit_single (R := k) n (1 : k))
  coassoc := LinearMap.ext_ring (by
    simp only [LinearMap.comp_apply, TensorProduct.mk_apply, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, AddMonoidAlgebra.comul_single, CommSemiring.comul_apply,
      TensorProduct.map_tmul, LinearEquiv.coe_coe, TensorProduct.assoc_tmul]
    rfl)

theorem weightSpace_lineRep_self (n : ℤ) : (lineRep (k := k) n).weightSpace n = ⊤ :=
  eq_top_iff.2 fun v _ => by simp [weightSpace, lineRep]

theorem weightSpace_lineRep_of_ne {n m : ℤ} (h : m ≠ n) :
    (lineRep (k := k) n).weightSpace m = ⊥ := by
  refine eq_bot_iff.2 fun v hv => ?_
  simp only [weightSpace, lineRep, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero,
    TensorProduct.mk_apply] at hv
  have e := congrArg ((TensorProduct.lid k k).toLinearMap ∘ₗ
    (Finsupp.lapply n ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap).rTensor k) hv
  simp [h] at e
  simpa using e

/-- `Fil_•(µ)` is an ascending filtration. -/
theorem monotone_ascendingFiltration (ρ : SplitTorusRep k ℤ V) :
    Monotone ρ.ascendingFiltration := fun a b hab =>
  iSup₂_mono' fun n hn => ⟨n, by omega, le_rfl⟩

/-- `Fil^•(µ)` is a descending filtration. -/
theorem antitone_descendingFiltration (ρ : SplitTorusRep k ℤ V) :
    Antitone ρ.descendingFiltration := fun a b hab =>
  iSup₂_mono' fun n hn => ⟨n, by omega, le_rfl⟩

/-- Test (sign): a line of type `(1, q)`, i.e. `µ`-weight `-1` (`µ(z) = z^{-1}`), lies in
`Fil_1(µ)` and not in `Fil_0(µ)`. -/
theorem ascendingFiltration_lineRep_neg_one :
    (lineRep (k := k) (-1)).ascendingFiltration 1 = ⊤ ∧
      (lineRep (k := k) (-1)).ascendingFiltration 0 = ⊥ :=
  ⟨eq_top_iff.2 ((weightSpace_lineRep_self (-1)).ge.trans (le_iSup₂_of_le (-1) le_rfl le_rfl)),
    eq_bot_iff.2 (iSup₂_le fun n hn => (weightSpace_lineRep_of_ne (by omega)).le)⟩

/-- Test (sign): a line of type `(1, q)`, i.e. `µ`-weight `-1`, lies in the Hodge filtration
`Fil^1(µ)` and not in `Fil^2(µ)`. -/
theorem descendingFiltration_lineRep_neg_one :
    (lineRep (k := k) (-1)).descendingFiltration 1 = ⊤ ∧
      (lineRep (k := k) (-1)).descendingFiltration 2 = ⊥ :=
  ⟨eq_top_iff.2 ((weightSpace_lineRep_self (-1)).ge.trans (le_iSup₂_of_le (-1) le_rfl le_rfl)),
    eq_bot_iff.2 (iSup₂_le fun n hn => (weightSpace_lineRep_of_ne (by omega)).le)⟩

end AlgebraicTorus.SplitTorusRep
