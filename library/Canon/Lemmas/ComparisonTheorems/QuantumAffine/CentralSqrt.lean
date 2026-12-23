/-
Algebras with a central square root of one of their elements adjoined.
-/
import Canon.Lemmas.QuantumAffine.Borel.Affine
import Canon.Lemmas.QuantumGroup.RootLatticePresentation
import Canon.QuantumGroup.QuantumAffine.DrinfeldJimbo

/-!
# Adjoining a central square root

For an element `z` of an algebra `A`, the algebra `CentralSqrt z` is `A` with a central invertible
element `t` adjoined subject to `t ^ 2 = z`.

## Main statements

* `CentralSqrt.lift`: the universal property.
* `CentralSqrt.exists_add_mul_t`, `CentralSqrt.add_mul_t_injective`: if `z` is central and
  invertible, every element is in exactly one way `a + b t` with `a`, `b` in `A`.
-/

noncomputable section

namespace ComparisonTheorems.DrinfeldJimbo

open LaurentPolynomial

namespace CentralSqrt

variable {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B] (z : A)

/-- The quotient map from the Laurent polynomials. -/
def mk : A[T;T⁻¹] →ₐ[ℂ] CentralSqrt z :=
  RingQuot.mkAlgHom ℂ (SqrtRel z)

/-- The quotient map is onto. -/
theorem mk_surjective : Function.Surjective (mk z) :=
  RingQuot.mkAlgHom_surjective ℂ _

/-- The quotient map on constants. -/
@[simp]
theorem mk_C (a : A) : mk z (C a) = of z a :=
  rfl

/-- The quotient map on powers of the variable. -/
@[simp]
theorem mk_T (n : ℤ) : mk z (T n) = t z n :=
  rfl

/-- `t ^ 0 = 1`. -/
@[simp]
theorem t_zero : t z 0 = 1 := by
  rw [← mk_T, T_zero, map_one]

/-- `t ^ (m + n) = t ^ m t ^ n`. -/
theorem t_add (m n : ℤ) : t z (m + n) = t z m * t z n := by
  rw [← mk_T, T_add, map_mul, mk_T, mk_T]

/-- `t ^ 2 = z`. -/
theorem t_two : t z 2 = of z z :=
  RingQuot.mkAlgHom_rel ℂ ⟨rfl, rfl⟩

/-- The powers of `t` are central. -/
theorem commute_t (n : ℤ) (w : CentralSqrt z) : Commute (t z n) w := by
  obtain ⟨f, rfl⟩ := mk_surjective z w
  exact (commute_T n f).map _

/-- `t ^ n t ^ (-n) = 1`. -/
@[simp]
theorem t_mul_t_neg (n : ℤ) : t z n * t z (-n) = 1 := by
  rw [← t_add, add_neg_cancel, t_zero]

/-- `t ^ (-n) t ^ n = 1`. -/
@[simp]
theorem t_neg_mul_t (n : ℤ) : t z (-n) * t z n = 1 := by
  rw [← t_add, neg_add_cancel, t_zero]

/-- The adjoined element as a unit. -/
def tUnit : (CentralSqrt z)ˣ :=
  ⟨t z 1, t z (-1), t_mul_t_neg z 1, t_neg_mul_t z 1⟩

/-- The powers of the unit `t`. -/
theorem tUnit_zpow (n : ℤ) : ((tUnit z ^ n : (CentralSqrt z)ˣ) : CentralSqrt z) = t z n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [zpow_add_one, Units.val_mul, ih, t_add]; rfl
  | pred n ih => rw [zpow_sub_one, Units.val_mul, ih, sub_eq_add_neg, t_add]; rfl

variable {z}

/-- **The universal property**: an algebra map `f` from `A` extends to `CentralSqrt z` by any unit
`u` that commutes with its image and has the square `f z`. -/
def lift (f : A →ₐ[ℂ] B) (u : Bˣ) (hu : ∀ a, Commute (f a) u) (hz : (u : B) ^ 2 = f z) :
    CentralSqrt z →ₐ[ℂ] B :=
  RingQuot.liftAlgHom ℂ ⟨AddMonoidAlgebra.liftNCAlgHom f
    ((Units.coeHom B).comp (zpowersHom Bˣ u)) fun a n => by
      simpa using (hu a).units_zpow_right n.toAdd, by
    rintro _ _ ⟨rfl, rfl⟩
    have h1 := AddMonoidAlgebra.liftNC_single (f : A →+ B)
      ((Units.coeHom B).comp (zpowersHom Bˣ u)) (2 : ℤ) (1 : A)
    have h2 := AddMonoidAlgebra.liftNC_single (f : A →+ B)
      ((Units.coeHom B).comp (zpowersHom Bˣ u)) (0 : ℤ) z
    refine h1.trans (Eq.trans ?_ h2.symm)
    simp [← hz, zpow_ofNat]⟩

/-- The extended map on `A`. -/
@[simp]
theorem lift_of (f : A →ₐ[ℂ] B) (u : Bˣ) (hu : ∀ a, Commute (f a) u) (hz : (u : B) ^ 2 = f z)
    (a : A) : lift f u hu hz (of z a) = f a := by
  have h2 := AddMonoidAlgebra.liftNC_single (f : A →+ B)
      ((Units.coeHom B).comp (zpowersHom Bˣ u)) (0 : ℤ) a
  refine (RingQuot.liftAlgHom_mkAlgHom_apply ..).trans (h2.trans ?_)
  simp

/-- The extended map on the powers of `t`. -/
@[simp]
theorem lift_t (f : A →ₐ[ℂ] B) (u : Bˣ) (hu : ∀ a, Commute (f a) u) (hz : (u : B) ^ 2 = f z)
    (n : ℤ) : lift f u hu hz (t z n) = (u ^ n : Bˣ) := by
  have h2 := AddMonoidAlgebra.liftNC_single (f : A →+ B)
      ((Units.coeHom B).comp (zpowersHom Bˣ u)) n (1 : A)
  refine (RingQuot.liftAlgHom_mkAlgHom_apply ..).trans (h2.trans ?_)
  simp

/-- Algebra maps from `CentralSqrt z` agree if they agree on `A` and at `t`. -/
theorem hom_ext {f g : CentralSqrt z →ₐ[ℂ] B} (h : ∀ a, f (of z a) = g (of z a))
    (ht : f (t z 1) = g (t z 1)) : f = g := by
  have hu : Units.map (f : CentralSqrt z →* B) (tUnit z) =
      Units.map (g : CentralSqrt z →* B) (tUnit z) := Units.ext ht
  refine AlgHom.ext fun w => ?_
  obtain ⟨p, rfl⟩ := mk_surjective z w
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | C_mul_T n a =>
    have hn := congrArg (fun v : Bˣ => ((v ^ n : Bˣ) : B)) hu
    simp only [← map_zpow, Units.coe_map, tUnit_zpow] at hn
    rw [map_mul, map_mul, map_mul, mk_C, mk_T, h]
    exact congrArg _ hn

/-- The even powers of `t` are the powers of `z`. -/
theorem t_two_mul (u : Aˣ) (m : ℤ) : t (u : A) (2 * m) = of (u : A) (u ^ m : Aˣ) := by
  have h : Units.map (of (u : A) : A →* CentralSqrt (u : A)) u = tUnit (u : A) ^ (2 : ℤ) :=
    Units.ext ((t_two _).symm.trans (tUnit_zpow _ 2).symm)
  rw [← tUnit_zpow, zpow_mul, ← h, ← map_zpow]
  rfl

/-- If `z` is invertible, every element is of the form `a + b t`. -/
theorem exists_add_mul_t (hu : IsUnit z) (w : CentralSqrt z) :
    ∃ a b : A, w = of z a + of z b * t z 1 := by
  obtain ⟨u, rfl⟩ := hu
  obtain ⟨p, rfl⟩ := mk_surjective _ w
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, b, hp⟩ := hp
    obtain ⟨a', b', hq⟩ := hq
    refine ⟨a + a', b + b', ?_⟩
    rw [map_add, hp, hq, map_add, map_add, add_mul, add_add_add_comm]
  | C_mul_T n a =>
    obtain ⟨m, rfl | rfl⟩ := n.even_or_odd'
    · exact ⟨a * (u ^ m : Aˣ), 0, by rw [map_mul, mk_C, mk_T, t_two_mul]; simp⟩
    · refine ⟨0, a * (u ^ m : Aˣ), ?_⟩
      rw [map_mul, mk_C, mk_T, t_add, t_two_mul, map_zero, zero_add, map_mul, mul_assoc]

/-- If `z` is central and invertible, the elements `1` and `t` are independent over `A`. -/
theorem add_mul_t_injective (hz : ∀ a, Commute a z) (hu : IsUnit z) {a b a' b' : A}
    (h : of z a + of z b * t z 1 = of z a' + of z b' * t z 1) : a = a' ∧ b = b' := by
  obtain ⟨u, rfl⟩ := hu
  let v : (Matrix (Fin 2) (Fin 2) A)ˣ := ⟨!![0, (u : A); 1, 0], !![0, 1; ((u⁻¹ : Aˣ) : A), 0],
    by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩
  have hc (a : A) : Commute (Matrix.scalarAlgHom (Fin 2) ℂ a) v := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [v, Matrix.scalar, (hz a).eq]
  have hv : (v : Matrix (Fin 2) (Fin 2) A) ^ 2 = Matrix.scalarAlgHom (Fin 2) ℂ (u : A) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [v, Matrix.scalar, pow_two]
  have h' := congrArg (lift _ v hc hv) h
  rw [map_add, map_mul, map_add, map_mul, lift_of, lift_of, lift_of, lift_of, lift_t,
    zpow_one] at h'
  constructor
  · simpa [v, Matrix.scalar] using congrFun (congrFun h' 0) 0
  · simpa [v, Matrix.scalar] using congrFun (congrFun h' 1) 0

/-- If `z` is central and invertible, `A` embeds. -/
theorem of_injective (hz : ∀ a, Commute a z) (hu : IsUnit z) : Function.Injective (of z) :=
  fun a b h => (add_mul_t_injective (a := a) (b := 0) (a' := b) (b' := 0) hz hu (by simp [h])).1

/-- If `z` is central and invertible and `A` is not zero, `t` is not in the image of `A`. -/
theorem t_notMem_range_of [Nontrivial A] (hz : ∀ a, Commute a z) (hu : IsUnit z) :
    t z 1 ∉ Set.range (of z) := by
  rintro ⟨a, h⟩
  exact one_ne_zero (add_mul_t_injective (a := a) (b := 0) (a' := 0) (b' := 1) hz hu
    (by simp [h])).2.symm

end CentralSqrt

open QuantumGroup

variable {I : Type} [Fintype I] {C : CartanDatum I}

/-- The null root is orthogonal to all simple roots. -/
theorem pairing_nullRoot (hC : C.IsSimple) (i : Option I) :
    (RootDatum.rootLattice (extendedDatum hC)).pairing i (nullRoot C) = 0 := by
  classical
  have h0 : C.finiteWeight (nullRoot C) = 0 := by
    funext i
    simp [CartanDatum.finiteWeight_apply, nullRoot, Finsupp.single_apply]
  have h := CartanDatum.rootLattice_affineExtension_pairing hC.1 hC.2.1 (nullRoot C)
  rw [h0] at h
  cases i with
  | none => exact h.2.trans (by simp)
  | some i => exact (h.1 i).trans (by simp [C.toWeight_zero])

/-- The element `k_δ` is central. -/
theorem commute_K_nullRoot (hC : C.IsSimple) (q : ℂˣ) (a : Affine hC q) :
    Commute a (Uq.K ℂ q _ (nullRoot C)) := by
  induction a using Uq.induction_on with
  | algebraMap r => exact Algebra.commutes r _
  | E i => exact ((Uq.K_mul_E _ i).trans (by simp [pairing_nullRoot])).symm
  | F i => exact ((Uq.K_mul_F _ i).trans (by simp [pairing_nullRoot])).symm
  | K μ => exact Uq.K_comm _ _
  | add x y hx hy => exact hx.add_left hy
  | mul x y hx hy => exact hx.mul_left hy

/-- Algebra maps from `AffineSqrt hC q` agree if they agree on the generators. -/
theorem AffineSqrt.hom_ext {hC : C.IsSimple} {q : ℂˣ} {B : Type*} [Ring B] [Algebra ℂ B]
    {f g : AffineSqrt hC q →ₐ[ℂ] B}
    (hx : ∀ s i, f (AffineSqrt.x hC q s i) = g (AffineSqrt.x hC q s i))
    (hk : ∀ i, f (AffineSqrt.k hC q 1 i) = g (AffineSqrt.k hC q 1 i))
    (ht : f (AffineSqrt.t hC q 1) = g (AffineSqrt.t hC q 1)) : f = g := by
  have h : f.comp (CentralSqrt.of _) = g.comp (CentralSqrt.of _) :=
    Uq.hom_ext_rootLattice (hx 1) (fun i => by
      have h := hx (-1) i
      rwa [AffineSqrt.x, if_neg (by decide)] at h) hk
  exact CentralSqrt.hom_ext (DFunLike.congr_fun h) ht

end ComparisonTheorems.DrinfeldJimbo
