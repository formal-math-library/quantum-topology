import Canon.Lemmas.ComplementaryLemmas.Shimura.PadicSquares
import Canon.Lemmas.ComplementaryLemmas.Shimura.QuaternionAdelic
import Canon.Lemmas.ComplementaryLemmas.Shimura.QuaternionTwisted

/-!
# The supersingular point of the modular curve over the field with four elements

The Kottwitz triple of a supersingular elliptic curve over `𝔽₄` whose Frobenius is `-2` has the
group `GL₂`, the elements `γ₀ = γ(ℓ) = -2` and `δ = (0, -2; 1, 0)`. Its inner twisting system is
the group of units of the Hamilton quaternions.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGroup
open scoped Quaternion

namespace ComplementaryLemmas.QuaternionGroup

section Centralizer

variable {k : Type u} [CommRing k]

/-- The centralizer of a central element is the whole group. -/
def centralizerIso (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) (γ : G.obj (.of k k))
    (h : ∀ A (x : G.obj A), x ∈ centralizerSubgroup G γ A) : G ≅ centralizer G γ :=
  NatIso.ofComponents (fun A => MulEquiv.toGrpIso
    { toFun x := (⟨x, h A x⟩ : centralizerSubgroup G γ A)
      invFun x := x.1
      left_inv _ := rfl
      right_inv _ := rfl
      map_mul' _ _ := rfl }) fun _ => rfl

/-- A scalar matrix. -/
def scalar (c : kˣ) : GL (Fin 2) k :=
  Units.map (algebraMap k (Matrix (Fin 2) (Fin 2) k)) c

/-- The image of a scalar matrix. -/
theorem map_scalar {K : Type*} [CommRing K] (f : k →+* K) (c : kˣ) :
    Matrix.GeneralLinearGroup.map f (scalar c) = scalar (Units.map f c) := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  change f (algebraMap k (Matrix (Fin 2) (Fin 2) k) c i j) = algebraMap K (Matrix _ _ K) (f c) i j
  rw [Matrix.algebraMap_matrix_apply, Matrix.algebraMap_matrix_apply]
  split_ifs <;> simp

/-- The image of a scalar matrix under two maps. -/
theorem map_map_scalar {K R : Type*} [CommRing K] [CommRing R] (f : k →+* K) (g : K →+* R)
    (c : kˣ) : Matrix.GeneralLinearGroup.map g (scalar (Units.map f c)) =
      scalar (Units.map (g.comp f) c) :=
  (map_scalar g _).trans (congrArg scalar (Units.ext rfl))

/-- Scalar matrices are central. -/
theorem scalar_mul_comm (c : kˣ) (x : GL (Fin 2) k) : scalar c * x = x * scalar c :=
  Units.ext (Algebra.commutes _ _)

theorem mem_centralizerSubgroup_scalar (c : kˣ) (A : CommAlgCat.{u} k) (x : GL (Fin 2) A) :
    x ∈ centralizerSubgroup (generalLinearFin 2) (scalar c) A := by
  have h : point (generalLinearFin 2) A (scalar c) = scalar (Units.map (algebraMap k A) c) :=
    map_scalar (algebraMap k A) c
  refine Subgroup.mem_centralizer_singleton_iff.2 ?_
  rw [h]
  exact (scalar_mul_comm _ x).symm

end Centralizer

/-- A square root of minus one. -/
theorem exists_sq_add_zero_sq : ∃ z : AlgebraicClosure ℚ, z ^ 2 + 0 ^ 2 = -1 := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure ℚ) two_pos
  exact ⟨z, by rw [hz, zero_pow two_ne_zero, add_zero]⟩

/-- A square root of minus one. -/
def imaginary : AlgebraicClosure ℚ := exists_sq_add_zero_sq.choose

theorem imaginary_sq : imaginary ^ 2 + 0 ^ 2 = -1 := exists_sq_add_zero_sq.choose_spec

theorem two_mul_half {K : Type*} [Field K] [CharZero K] : 2 * (1 / 2 : K) = 1 := by norm_num

/-- The units of the quaternions are an inner form of the group of matrices. -/
def innerTwist (c : ℚˣ) : InnerTwist ℚ (AlgebraicClosure ℚ)
    (centralizer (generalLinearFin 2) (scalar c)) (units ℚ) where
  iso := (Functor.isoWhiskerLeft (restrictScalars ℚ (AlgebraicClosure ℚ))
    (centralizerIso _ _ (mem_centralizerSubgroup_scalar c))).symm ≪≫
      (splitIso imaginary_sq two_mul_half).symm
  isInner τ := by
    have h : (τ imaginary) ^ 2 + 0 ^ 2 = -1 := by
      have := congrArg τ imaginary_sq
      simpa using this
    obtain ⟨g, hg⟩ := exists_conj (splitEquiv h two_mul_half)
      (splitEquiv imaginary_sq two_mul_half).toAlgHom
    refine ⟨⟨g, mem_centralizerSubgroup_scalar c ((restrictScalars ℚ (AlgebraicClosure ℚ)).obj
      (.of _ (AlgebraicClosure ℚ))) g⟩, fun x => Subtype.ext (Units.ext ?_)⟩
    let x' : GL (Fin 2) (AlgebraicClosure ℚ) := x.1
    change toMatrix imaginary 0 (map (τ : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ)
      (ofMatrix imaginary 0 (1 / 2) (x'.1.map τ.symm))) = g.1 * x'.1 * g⁻¹.1
    have h1 : map (τ : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ)
        (ofMatrix imaginary 0 (1 / 2) (x'.1.map τ.symm)) =
          (splitEquiv h two_mul_half).symm x'.1 := by
      rw [← ofMatrix_map]
      have h2 : (x'.1.map τ.symm).map (τ : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ) = x'.1 := by
        ext i j
        simp
      have h3 : (τ : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ) (1 / 2) = 1 / 2 := by
        simp [map_ofNat]
      rw [h2, h3, map_zero]
      rfl
    rw [h1]
    refine (hg _).trans ?_
    rw [AlgEquiv.apply_symm_apply]

section Comparison

variable {K : Type} [Field K] [Algebra ℚ K] {J : CommAlgCat.{0} K ⥤ GrpCat.{0}}

/-- An action of the quaternions on a plane over the algebraic closure of `K` is compatible with the
inner twisting. -/
theorem isInnerComparison (c : ℚˣ) (j : restrictScalars ℚ K ⋙ units ℚ ≅ J)
    (u : J.obj (.of K (AlgebraicClosure K)) →* GL (Fin 2) (AlgebraicClosure K))
    (ψ : ℍ[AlgebraicClosure K] →ₐ[AlgebraicClosure K] Matrix (Fin 2) (Fin 2) (AlgebraicClosure K))
    (h : ∀ y : ℍ[AlgebraicClosure K]ˣ,
      (u ((j.hom.app (.of K (AlgebraicClosure K))).hom y)).1 = ψ y.1)
    (f : ℚ →+* AlgebraicClosure K) :
    IsInnerComparison (innerTwist c) j u (scalar (k := AlgebraicClosure K) (Units.map f c)) := by
  have : CharZero K := algebraRat.charZero K
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
  let ι : AlgebraicClosure ℚ →+* AlgebraicClosure K :=
    (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K).toRingHom
  have hι : (ι imaginary) ^ 2 + 0 ^ 2 = -1 := by
    have := congrArg ι imaginary_sq
    simpa using this
  obtain ⟨g, hg⟩ := exists_conj (splitEquiv hι two_mul_half) ψ
  refine ⟨ι, g, ?_, fun x => ?_⟩
  · have h1 : g * Matrix.GeneralLinearGroup.map (ι.comp (algebraMap ℚ (AlgebraicClosure ℚ)))
        (scalar c) * g⁻¹ = scalar (Units.map f c) := by
      rw [map_scalar, ← scalar_mul_comm, mul_inv_cancel_right, Subsingleton.elim f]
    exact h1
  · let x' : GL (Fin 2) (AlgebraicClosure K) := x.1
    have h1 : toMatrix (ι imaginary) 0 (ofMatrix (ι imaginary) (ι 0) (ι (1 / 2)) x'.1) = x'.1 := by
      have h2 : ι (1 / 2) = 1 / 2 := by simp [map_ofNat]
      rw [map_zero, h2]
      exact (splitEquiv hι two_mul_half).apply_symm_apply x'.1
    exact Units.ext ((h _).trans ((hg _).trans (congrArg (fun M => g.1 * M * g⁻¹.1) h1)))

end Comparison

section System

/-- Solutions of `a² + b² = -1` in the `ℓ`-adic integers for odd `ℓ`. -/
theorem exists_solutions : ∃ a b : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℤ_[ℓ],
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ 2 → a ℓ ^ 2 + b ℓ ^ 2 = -1 := by
  have h (ℓ : ℕ) (hℓ : Fact ℓ.Prime) : ∃ x : ℤ_[ℓ] × ℤ_[ℓ], ℓ ≠ 2 → x.1 ^ 2 + x.2 ^ 2 = -1 := by
    by_cases h2 : ℓ = 2
    · exact ⟨0, fun h => (h h2).elim⟩
    · obtain ⟨a, b, h⟩ := PadicSquares.exists_sq_add_sq ℓ h2
      exact ⟨(a, b), fun _ => h⟩
  choose x hx using h
  exact ⟨fun ℓ hℓ => (x ℓ hℓ).1, fun ℓ hℓ => (x ℓ hℓ).2, hx⟩

/-- A solution of `a² + b² = -1` in the `ℓ`-adic integers for odd `ℓ`: the first number. -/
def firstRoot : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℤ_[ℓ] := exists_solutions.choose

/-- A solution of `a² + b² = -1` in the `ℓ`-adic integers for odd `ℓ`: the second number. -/
def secondRoot : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℤ_[ℓ] := exists_solutions.choose_spec.choose

theorem firstRoot_sq_add_secondRoot_sq (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ 2) :
    firstRoot ℓ ^ 2 + secondRoot ℓ ^ 2 = -1 :=
  exists_solutions.choose_spec.choose_spec ℓ hℓ

theorem coe_firstRoot_sq_add_secondRoot_sq (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ 2) :
    (firstRoot ℓ : ℚ_[ℓ]) ^ 2 + (secondRoot ℓ : ℚ_[ℓ]) ^ 2 = -1 := by
  rw [← PadicInt.coe_pow, ← PadicInt.coe_pow, ← PadicInt.coe_add,
    firstRoot_sq_add_secondRoot_sq ℓ hℓ, PadicInt.coe_neg, PadicInt.coe_one]

/-- The number `-2`. -/
def minusTwo : ℚˣ := Units.mk0 (-2) (by norm_num)

/-- The isomorphism at an odd prime. -/
def oddIso (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ 2) : restrictScalars ℚ ℚ_[ℓ] ⋙ units ℚ ≅
    centralizer (restrictScalars ℚ ℚ_[ℓ] ⋙ generalLinearFin 2)
      (scalar (k := ℚ_[ℓ]) (Units.map (algebraMap ℚ ℚ_[ℓ]) minusTwo)) :=
  splitIso (coe_firstRoot_sq_add_secondRoot_sq ℓ hℓ) two_mul_half ≪≫
    centralizerIso (generalLinearFin 2) _ (mem_centralizerSubgroup_scalar _)

theorem isInnerComparison_oddIso (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ 2) :
    IsInnerComparison (innerTwist minusTwo) (oddIso ℓ hℓ) (Subgroup.subtype _)
      (point (restrictScalars ℚ ℚ_[ℓ] ⋙ generalLinearFin 2) _
        (scalar (k := ℚ_[ℓ]) (Units.map (algebraMap ℚ ℚ_[ℓ]) minusTwo))) := by
  let K := AlgebraicClosure ℚ_[ℓ]
  have h : (algebraMap ℚ_[ℓ] K (firstRoot ℓ)) ^ 2 + (algebraMap ℚ_[ℓ] K (secondRoot ℓ)) ^ 2 =
      -1 := by
    rw [← map_pow, ← map_pow, ← map_add, coe_firstRoot_sq_add_secondRoot_sq ℓ hℓ, map_neg, map_one]
  have h1 := isInnerComparison minusTwo (oddIso ℓ hℓ) (Subgroup.subtype _)
    (splitEquiv h two_mul_half).toAlgHom (fun y => rfl)
    ((algebraMap ℚ_[ℓ] K).comp (algebraMap ℚ ℚ_[ℓ]))
  rw [← map_map_scalar] at h1
  exact h1

section Norm

variable {k : Type u} [CommRing k] [Nontrivial k] {c : k} (hc : 2 * c = 1)

theorem orderOf_conjugation : orderOf (conjugation k) = 2 := by
  refine orderOf_eq_prime (AlgEquiv.ext fun x => star_star x) fun h => ?_
  have h1 := congrArg QuadraticAlgebra.re (DFunLike.congr_fun h QuadraticAlgebra.omega)
  change (star (QuadraticAlgebra.omega : Cubic k)).re = (QuadraticAlgebra.omega : Cubic k).re at h1
  simp at h1

/-- The norm of the matrix `(0, -2; 1, 0)` is `-2`. -/
theorem twistedNorm_uniformizer (v : kˣ) (hv : v.1 = -2) :
    twistedNorm (generalLinearFin 2) (conjugation k) (uniformizer hc (Cubic k)) =
      scalar (Units.map (algebraMap k (Cubic k)) v) := by
  have h (f : Cubic k →ₐ[k] Cubic k) : Matrix.GeneralLinearGroup.map f.toRingHom
      (uniformizer hc (Cubic k)) = uniformizer hc (Cubic k) := by
    refine Units.ext (Matrix.ext fun i j => ?_)
    fin_cases i <;> fin_cases j
    · exact map_zero f
    · exact (map_neg f 2).trans (congrArg _ (map_ofNat f 2))
    · exact map_one f
    · exact map_zero f
  have h1 : twistedNorm (generalLinearFin 2) (conjugation k) (uniformizer hc (Cubic k)) =
      (List.ofFn fun _ : Fin (orderOf (conjugation k)) => uniformizer hc (Cubic k)).prod :=
    congrArg (fun l => (List.ofFn l).prod) (funext fun i => h _)
  rw [h1, List.ofFn_const, List.prod_replicate, orderOf_conjugation, sq]
  have h2 : (!![0, -2; 1, 0] : Matrix (Fin 2) (Fin 2) (Cubic k)) * !![0, -2; 1, 0] =
      algebraMap (Cubic k) _ (algebraMap k _ v) := by
    ext1 i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.algebraMap_matrix_apply, hv, map_ofNat]
  exact Units.ext h2

end Norm

/-- The matrix `(0, -2; 1, 0)` over the extension of the 2-adic numbers by a third root of unity. -/
def delta : GL (Fin 2) (Cubic ℚ_[2]) :=
  uniformizer (two_mul_half : 2 * (1 / 2 : ℚ_[2]) = 1) (Cubic ℚ_[2])

/-- The isomorphism at the prime two. -/
def evenIso : restrictScalars ℚ ℚ_[2] ⋙ units ℚ ≅ twistedCentralizer (Cubic ℚ_[2])
    (restrictScalars ℚ ℚ_[2] ⋙ generalLinearFin 2) (conjugation ℚ_[2]) delta :=
  twistedIso two_mul_half (t := 1 / 3) (by norm_num)

/-- An embedding of the extension by a third root of unity. -/
theorem exists_embedding : Nonempty (Cubic ℚ_[2] →ₐ[ℚ_[2]] AlgebraicClosure ℚ_[2]) := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : AlgebraicClosure ℚ_[2]) two_pos
  refine ⟨QuadraticAlgebra.lift ⟨(s - 1) / 2, ?_⟩⟩
  simp only [neg_smul, one_smul]
  linear_combination hs / 4

/-- The twisted centralizer over the algebraic closure, as a group of matrices. -/
def evenMap (τ : Cubic ℚ_[2] →ₐ[ℚ_[2]] AlgebraicClosure ℚ_[2]) :
    twistedCentralizerSubgroup (Cubic ℚ_[2]) (restrictScalars ℚ ℚ_[2] ⋙ generalLinearFin 2)
      (conjugation ℚ_[2]) delta (.of ℚ_[2] (AlgebraicClosure ℚ_[2])) →*
        GL (Fin 2) (AlgebraicClosure ℚ_[2]) :=
  MonoidHom.comp (((restrictScalars ℚ ℚ_[2] ⋙ generalLinearFin 2).map (CommAlgCat.ofHom
    (Algebra.TensorProduct.productMap τ (AlgHom.id _ _)))).hom) (Subgroup.subtype _)

theorem isInnerComparison_evenIso (τ : Cubic ℚ_[2] →ₐ[ℚ_[2]] AlgebraicClosure ℚ_[2]) :
    IsInnerComparison (innerTwist minusTwo) evenIso (evenMap τ)
      (((restrictScalars ℚ ℚ_[2] ⋙ generalLinearFin 2).map (CommAlgCat.ofHom τ)).hom
        (twistedNorm (restrictScalars ℚ ℚ_[2] ⋙ generalLinearFin 2) (conjugation ℚ_[2])
          delta)) := by
  let K := AlgebraicClosure ℚ_[2]
  have hw : (τ QuadraticAlgebra.omega) ^ 2 + τ QuadraticAlgebra.omega + 1 = 0 := by
    rw [← map_pow, ← map_add, ← map_one τ, ← map_add, omega_sq, map_zero]
  let A : CommAlgCat ℚ_[2] := .of ℚ_[2] K
  let f : TensorProduct ℚ_[2] (Cubic ℚ_[2]) K →ₐ[ℚ_[2]] K :=
    Algebra.TensorProduct.productMap τ (AlgHom.id _ K)
  have hf : f.toRingHom (root A) = τ QuadraticAlgebra.omega :=
    (Algebra.TensorProduct.productMap_apply_tmul τ (AlgHom.id _ K) _ _).trans
      ((congrArg _ (map_one _)).trans (mul_one _))
  have hi (a : K) : f.toRingHom (incl A a) = a :=
    (Algebra.TensorProduct.productMap_apply_tmul τ (AlgHom.id _ K) _ _).trans
      ((congrArg (· * a) (map_one τ)).trans (one_mul a))
  have hs : 3 * (1 / 3 : K) = 1 := by norm_num
  have h (y : ℍ[K]ˣ) : (evenMap τ ((evenIso.hom.app (.of ℚ_[2] K)).hom y)).1 =
      (cubicBasis hw hs).liftHom y.1 := by
    refine (map_twistedHom A _ f.toRingHom hw hs hf ?_ y.1).trans ?_
    · exact (hi _).trans ((map_div₀ (algebraMap ℚ_[2] K) 1 3).trans (by simp [map_ofNat]))
    · exact congrArg _ (Quaternion.ext _ _ (hi _) (hi _) (hi _) (hi _))
  have h1 := isInnerComparison minusTwo evenIso (evenMap τ) (cubicBasis hw hs).liftHom h
    ((τ.toRingHom.comp (algebraMap ℚ_[2] (Cubic ℚ_[2]))).comp (algebraMap ℚ ℚ_[2]))
  let v : ℚ_[2]ˣ := Units.map (algebraMap ℚ ℚ_[2] : ℚ →* ℚ_[2]) minusTwo
  have h2 : twistedNorm (generalLinearFin 2) (conjugation ℚ_[2]) delta =
      scalar (Units.map (algebraMap ℚ_[2] (Cubic ℚ_[2])) v) :=
    twistedNorm_uniformizer two_mul_half v (by simp [v, minusTwo])
  have h3 := map_map_scalar (algebraMap ℚ_[2] (Cubic ℚ_[2])) τ.toRingHom v
  rw [← h2] at h3
  have h4 : scalar (Units.map (τ.toRingHom.comp (algebraMap ℚ_[2] (Cubic ℚ_[2]))) v) =
      scalar (k := K) (Units.map ((τ.toRingHom.comp (algebraMap ℚ_[2] (Cubic ℚ_[2]))).comp
        (algebraMap ℚ ℚ_[2])) minusTwo) := congrArg scalar (Units.ext rfl)
  rw [← h4, ← h3] at h1
  exact h1

/-- **The inner twisting system of a supersingular point** of the modular curve over the field with
four elements: the group of units of the Hamilton quaternions. -/
def supersingularSystem : KottwitzTriple.InnerTwistingSystem (generalLinearFin 2) 2 (Cubic ℚ_[2])
    (conjugation ℚ_[2]) (scalar minusTwo)
    (fun ℓ _ _ => scalar (k := ℚ_[ℓ]) (Units.map (algebraMap ℚ ℚ_[ℓ]) minusTwo)) delta where
  I := units ℚ
  isCorepresentable := inferInstance
  a := innerTwist minusTwo
  j ℓ _ hℓ := oddIso ℓ hℓ
  jp := evenIso
  anisotropic := isAnisotropicModCentre_real
  compatible ℓ _ hℓ := isInnerComparison_oddIso ℓ hℓ
  compatible_p := exists_embedding.elim fun τ => ⟨τ, isInnerComparison_evenIso τ⟩
  unramified x := isAdelicFamily_iff firstRoot_sq_add_secondRoot_sq x _ fun _ _ _ => rfl

end System

end ComplementaryLemmas.QuaternionGroup
