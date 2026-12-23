import Canon.DerivedGeometry.DG.Differentials
import Canon.DerivedGeometry.DG.PolynomialForms
import Canon.Lemmas.DerivedGeometry.DG.DifferentialsHomotopy
import Canon.Lemmas.DerivedGeometry.DGExamples.KaehlerDifferentials
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Differentials.Free
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Koszul.Algebra
import Mathlib.Algebra.DualNumber

/-!
# Tests of the differentials of a commutative dg algebra

The universal derivation obeys the graded Leibniz rule, kills the scalars, keeps degrees and
commutes with the differential, and it is universal: the graded maps from the differentials to a dg
module are the graded derivations, and the differentials of such a map are those of its derivation.
The first neighbourhood of the diagonal is the sum of the algebra and the differentials, and the
product of two differentials vanishes in it.

For an algebra in degree zero these are the Kähler differentials of Mathlib.  The differentials of a
free algebra are free on those of the generators; when the generators of degree one bound the
equations `f₁, …, fₘ` in affine space, their differentials bound the rows of the Jacobian matrix.
A quasi-isomorphism of semifree algebras over a ring that contains `ℚ` induces one of the
differentials.  For the forms on the interval the differential of the coordinate is not zero, as the
evaluation of first derivatives at a vertex shows.
-/

namespace DerivedGeometry.DifferentialsSanity

open CategoryTheory DirectSum CommDGAlgCat DG Simplicial Opposite

variable {k : Type} [CommRing k] {R : CommDGAlgCat.{0} k}

/-- The class map to the first neighbourhood. -/
noncomputable def clsMap : TensorCarrier R R →ₐ[k] (firstNeighbourhood R).obj.carrier :=
  (toNeighbourhood R).hom.toAlgHom

/-- The class of `a ⊗ b` in the first neighbourhood. -/
noncomputable def cls (a b : R.obj.carrier) : (firstNeighbourhood R).obj.carrier :=
  clsMap (tm a b)

theorem val_universalDerivation (a : R.obj.carrier) :
    (universalDerivation R a).1 = cls 1 a - cls a 1 :=
  rfl

/-- The product of the classes of `c ⊗ 1` and of `x ⊗ y`. -/
theorem cls_one_mul (c x y : R.obj.carrier) : cls c 1 * cls x y = cls (c * x) y := by
  refine (map_mul clsMap _ _).symm.trans (congrArg _ ?_)
  induction x using DirectSum.Decomposition.inductionOn R.obj.deg with
  | zero => rw [zero_tm, mul_zero, mul_zero, zero_tm]
  | add x z hx hz => rw [add_tm, mul_add, hx, hz, mul_add, add_tm]
  | @homogeneous m x => exact (tm_mul c y (SetLike.one_mem_graded _) x.2).trans (by simp)

/-- The graded Leibniz rule, with the scalars acting through the left factor. -/
theorem universalDerivation_mul {i j : ℤ} {a b : R.obj.carrier} (ha : a ∈ R.obj.deg i)
    (hb : b ∈ R.obj.deg j) :
    universalDerivation R (a * b) =
      a • universalDerivation R b + ((i * j).negOnePow : ℤ) • (b • universalDerivation R a) := by
  have one : (1 : R.obj.carrier) ∈ R.obj.deg 0 := SetLike.one_mem_graded _
  let u := tm (A := R) (B := R) 1 a - tm a 1
  let v := tm (A := R) (B := R) 1 b - tm b 1
  have hz : clsMap (u * v) = 0 :=
    DGQuotient.mk_eq_zero.2 (mul_mem_diagonalSquare R
      (show multiplicationAlgHom R (_ - _) = 0 by
        rw [map_sub, multiplicationAlgHom_tm, multiplicationAlgHom_tm, one_mul, mul_one, sub_self])
      (show multiplicationAlgHom R (_ - _) = 0 by
        rw [map_sub, multiplicationAlgHom_tm, multiplicationAlgHom_tm, one_mul, mul_one, sub_self]))
  have e : u * v = tm 1 (a * b) + tm (a * b) 1 - tm a b - ((i * j).negOnePow : ℤ) • tm b a := by
    simp only [u, v, sub_mul, mul_sub]
    rw [tm_mul _ _ ha one, tm_mul _ _ ha hb, tm_mul _ _ one one, tm_mul _ _ one hb]
    simp only [mul_zero, zero_mul, Int.negOnePow_zero, Units.val_one, one_smul, one_mul, mul_one]
    abel
  have e' : (clsMap (tm 1 (a * b)) :
      (firstNeighbourhood R).obj.carrier) + cls (a * b) 1 - cls a b -
        ((i * j).negOnePow : ℤ) • cls b a = 0 := by
    rw [e] at hz
    rw [map_sub, map_sub, map_add, map_zsmul] at hz
    exact hz
  have sm : ∀ c x y : R.obj.carrier, clsMap (tm c 1) *
      (clsMap (tm x y)) = cls (c * x) y := cls_one_mul
  apply Subtype.ext
  show cls 1 (a * b) - cls (a * b) 1 =
    cls a 1 * (cls 1 b - cls b 1) + ((i * j).negOnePow : ℤ) • (cls b 1 * (cls 1 a - cls a 1))
  rw [mul_sub, mul_sub]
  simp only [cls] at sm ⊢
  rw [sm, sm, sm, sm, mul_one, mul_one, R.property hb ha, mul_comm j i]
  simp only [cls] at e'
  rw [show tm (A := R) (B := R) (((i * j).negOnePow : ℤ) • (a * b)) 1 =
    ((i * j).negOnePow : ℤ) • tm (a * b) 1 from zsmul_tm _ _ _, map_zsmul, smul_sub, smul_smul,
    ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul, ← sub_eq_zero]
  exact ((by abel) : _ = _).trans e'

/-- The universal derivation kills the scalars. -/
theorem universalDerivation_algebraMap (c : k) :
    universalDerivation R (algebraMap k R.obj.carrier c) = 0 :=
  Subtype.ext (sub_eq_zero.2 (((derivationSection R).hom.toAlgHom.commutes c).trans
    ((zeroSection R).hom.toAlgHom.commutes c).symm))

/-- The universal derivation keeps degrees. -/
theorem universalDerivation_mem {n : ℤ} {a : R.obj.carrier} (ha : a ∈ R.obj.deg n) :
    universalDerivation R a ∈ (differentials R).deg n :=
  ((firstNeighbourhood R).obj.deg n).sub_mem ((derivationSection R).hom.map_mem ha)
    ((zeroSection R).hom.map_mem ha)

/-- The universal derivation commutes with the differentials. -/
theorem universalDerivation_d (a : R.obj.carrier) :
    universalDerivation R (R.obj.d a) = (differentials R).d (universalDerivation R a) := by
  apply Subtype.ext
  show (derivationSection R).hom.toAlgHom (R.obj.d a) - (zeroSection R).hom.toAlgHom (R.obj.d a) =
    (firstNeighbourhood R).obj.d
      ((derivationSection R).hom.toAlgHom a - (zeroSection R).hom.toAlgHom a)
  rw [map_sub, (derivationSection R).hom.map_d, (zeroSection R).hom.map_d]

/-- In the first neighbourhood the product of two differentials vanishes. -/
theorem universalDerivation_mul_eq_zero (R : CommDGAlgCat.{0} k) (a b : R.obj.carrier) :
    ((derivationSection R).hom.toAlgHom a - (zeroSection R).hom.toAlgHom a) *
      ((derivationSection R).hom.toAlgHom b - (zeroSection R).hom.toAlgHom b) = 0 := by
  show (clsMap (tm 1 a) - clsMap (tm a 1)) * (clsMap (tm 1 b) - clsMap (tm b 1)) = 0
  refine ((map_mul clsMap _ _).trans
    (congrArg₂ (· * ·) (map_sub clsMap _ _) (map_sub clsMap _ _))).symm.trans
      (DGQuotient.mk_eq_zero.2 (mul_mem_diagonalSquare R ?_ ?_)) <;>
  · show multiplicationAlgHom R (_ - _) = 0
    rw [map_sub, multiplicationAlgHom_tm, multiplicationAlgHom_tm, one_mul, mul_one, sub_self]

/-- The differentials are spanned by the `a d b`. -/
theorem differentials_generated (w : (differentials R).carrier) :
    w ∈ AddSubgroup.closure {u | ∃ a b : R.obj.carrier, a • universalDerivation R b = u} := by
  have key : ∀ z : TensorCarrier R R,
      ∃ u ∈ AddSubgroup.closure {u | ∃ a b : R.obj.carrier, a • universalDerivation R b = u},
        u.1 = clsMap z - cls (multiplicationAlgHom R z) 1 := fun z => by
    induction z using tensor_induction with
    | h0 => exact ⟨0, zero_mem _, by rw [map_zero, map_zero, cls, zero_tm, map_zero, sub_zero]; rfl⟩
    | hadd x y hx hy =>
      obtain ⟨u, hu, eu⟩ := hx
      obtain ⟨v, hv, ev⟩ := hy
      refine ⟨u + v, add_mem hu hv, ?_⟩
      show u.1 + v.1 = _
      rw [eu, ev, map_add, map_add, cls, cls, cls, add_tm, map_add]
      abel
    | h i j a b _ _ =>
      refine ⟨a • universalDerivation R b, AddSubgroup.subset_closure ⟨a, b, rfl⟩, ?_⟩
      show cls a 1 * (cls 1 b - cls b 1) = cls a b - cls (a * b) 1
      rw [mul_sub, cls_one_mul, cls_one_mul, mul_one]
  obtain ⟨z, hz⟩ := DGQuotient.mk_surjective w.1
  obtain ⟨u, hu, eu⟩ := key z
  have h0 : multiplicationAlgHom R z = 0 := by
    have h : (augmentation R).hom.toAlgHom w.1 = 0 := w.2
    rw [← hz] at h
    exact h
  rw [h0, cls, zero_tm, map_zero, sub_zero] at eu
  exact (Subtype.ext (eu.trans hz) : u = w) ▸ hu

/-- **The universal property**: the maps of degree `n` from the differentials to a dg module are the
derivations of degree `n`.  An additive map `δ` on the algebra is the universal derivation followed
by exactly one such map if it raises degrees by `n`, kills the scalars and obeys the Leibniz rule,
and only then. -/
theorem existsUnique_comp_universalDerivation_iff (M : DGModule R.obj) (n : ℤ)
    (δ : R.obj.carrier →+ M.carrier) :
    (∃! f : DGModule.gradedHom (differentials R) M n,
        ∀ a, f.1 (universalDerivation R a) = δ a) ↔
      (∀ i, ∀ a ∈ R.obj.deg i, δ a ∈ M.deg (i + n)) ∧
        (∀ c : k, δ (algebraMap k R.obj.carrier c) = 0) ∧
          ∀ i j, ∀ a ∈ R.obj.deg i, ∀ b ∈ R.obj.deg j, δ (a * b) =
            ((n * i).negOnePow : ℤ) • (a • δ b) +
              (((i + n) * j).negOnePow : ℤ) • (b • δ a) := by
  open SatakeTheory.DerivedFoundations in
  constructor
  · rintro ⟨f, hf, -⟩
    obtain ⟨h₁, h₂, h₃⟩ := comp_universalDerivation_mem f.2
    obtain rfl : f.1.comp (universalDerivation R) = δ := AddMonoidHom.ext hf
    refine ⟨fun i a ha => h₁ ha, h₂, fun i j a ha b hb => ?_⟩
    rw [h₃ ha b, Twist.twistPow_apply _ hb, smul_assoc, add_comm]
  · rintro ⟨h₁, h₂, h₃⟩
    have hδ : δ ∈ gradedDerivations M n := ⟨fun ha => h₁ _ _ ha, h₂, fun {m a} ha b => by
      induction b using DirectSum.Decomposition.inductionOn R.obj.deg with
      | zero => simp
      | add b c hb hc =>
        rw [mul_add, map_add, hb, hc, map_add, map_add, add_smul, smul_add, smul_add]
        abel
      | @homogeneous j b =>
        rw [h₃ m j a ha b b.2, Twist.twistPow_apply _ b.2, smul_assoc, add_comm]⟩
    obtain ⟨f, hf, h⟩ := exists_comp_universalDerivation hδ
    exact ⟨⟨f, hf⟩, DFunLike.congr_fun h, fun g hg => Subtype.ext
      (eq_of_comp_universalDerivation g.2 hf ((AddMonoidHom.ext hg).trans h.symm))⟩

/-- The differential of a map of degree `n` is that of its derivation. -/
theorem homD_universalDerivation (M : DGModule R.obj) (n : ℤ)
    (f : (differentials R).carrier →+ M.carrier) (a : R.obj.carrier) :
    DGModule.homD (differentials R) M n f (universalDerivation R a) =
      M.d (f (universalDerivation R a)) -
        (n.negOnePow : ℤ) • f (universalDerivation R (R.obj.d a)) := by
  rw [DGModule.homD_apply, universalDerivation_d]

/-- The inclusion of the differentials in the first neighbourhood. -/
noncomputable def incl : (differentials R).carrier →+ (firstNeighbourhood R).obj.carrier :=
  (DGModule.kernelIncl (augmentationCycle R)).1

/-- The product of any two differentials vanishes in the first neighbourhood. -/
theorem incl_mul_incl (v w : (differentials R).carrier) : incl v * incl w = 0 := by
  obtain ⟨x, hx⟩ := DGQuotient.mk_surjective (I := diagonalSquare R) v.1
  obtain ⟨y, hy⟩ := DGQuotient.mk_surjective (I := diagonalSquare R) w.1
  refine (congrArg₂ (fun p q : (firstNeighbourhood R).obj.carrier => p * q) hx hy).symm.trans ?_
  exact (map_mul (DGQuotient.mk (tensor R R).obj (diagonalSquare R)) x y).symm.trans
    (DGQuotient.mk_eq_zero.2 (mul_mem_diagonalSquare R
      ((congrArg (augmentation R).hom.toAlgHom hx).trans v.2)
      ((congrArg (augmentation R).hom.toAlgHom hy).trans w.2)))

/-- The algebra acts on the differentials through the zero section. -/
theorem zeroSection_mul_incl (a : R.obj.carrier) (w : (differentials R).carrier) :
    (zeroSection R).hom.toAlgHom a * incl w = incl (a • w) :=
  rfl

/-- The first neighbourhood is the sum of the algebra, through the zero section, and the
differentials. -/
theorem bijective_zeroSection_add_incl :
    Function.Bijective fun x : R.obj.carrier × (differentials R).carrier =>
      (zeroSection R).hom.toAlgHom x.1 + incl x.2 := by
  have h₀ (a : R.obj.carrier) :
      (augmentation R).hom.toAlgHom ((zeroSection R).hom.toAlgHom a) = a :=
    congrArg (fun φ : R ⟶ R => φ.hom.toAlgHom a) (augmentation_zeroSection R)
  have h (x : R.obj.carrier × (differentials R).carrier) :
      (augmentation R).hom.toAlgHom ((zeroSection R).hom.toAlgHom x.1 + incl x.2) = x.1 := by
    rw [map_add, h₀, show (augmentation R).hom.toAlgHom (incl x.2) = 0 from x.2.2, add_zero]
  refine ⟨fun x y e => ?_, fun z => ?_⟩
  · have e₁ : x.1 = y.1 := (h x).symm.trans ((congrArg _ e).trans (h y))
    refine Prod.ext e₁ (Subtype.ext (add_left_cancel (a := (zeroSection R).hom.toAlgHom x.1) ?_))
    exact e.trans (by rw [e₁]; rfl)
  · refine ⟨((augmentation R).hom.toAlgHom z,
      ⟨z - (zeroSection R).hom.toAlgHom ((augmentation R).hom.toAlgHom z), ?_⟩),
      add_sub_cancel _ z⟩
    change (augmentation R).hom.toAlgHom (z - _) = 0
    rw [map_sub, h₀, sub_self]

section Kaehler

open scoped KaehlerDifferential

variable (k A : Type) [CommRing k] [CommRing A] [Algebra k A]

/-- The differentials of an algebra in degree zero, as a module over the algebra. -/
noncomputable local instance : Module A (differentials (ofAlgebra k A)).carrier :=
  (differentials (ofAlgebra k A)).module

/-- The differentials of an algebra in degree zero are its Kähler differentials. -/
theorem exists_kaehlerDifferential_equiv :
    ∃ e : Ω[A⁄k] ≃ₗ[A] (differentials (ofAlgebra k A)).carrier,
      ∀ a : A, e (KaehlerDifferential.D k A a) = universalDerivation (ofAlgebra k A) a :=
  ⟨LinearEquiv.ofBijective _ (bijective_liftKaehlerDifferential k A), kaehlerEquiv_D k A⟩

end Kaehler

/-- The differentials of a free algebra are free on those of the generators, whatever the
differential of the algebra. -/
theorem bijective_linearCombination_universalDerivation [Algebra ℚ k] (G : FreeGenerators R) :
    Function.Bijective (Finsupp.linearCombination R.obj.carrier fun i =>
      universalDerivation R (G.gen i)) :=
  G.toDifferentials_bijective

/-- The chain rule for a polynomial in cycles of degree zero. -/
theorem universalDerivation_substitution {n : ℕ} (x : Fin n → R.zeroCycles)
    (p : MvPolynomial (Fin n) k) :
    universalDerivation R (Presentation.substitution x p) =
      ∑ i, Presentation.substitution x (MvPolynomial.pderiv i p) •
        universalDerivation R (x i).1 := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, universalDerivation_algebraMap]
    simp [MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp [hp, hq, add_smul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    rw [map_mul, universalDerivation_mul (Presentation.substitution_mem x p)
      (Presentation.substitution_mem x _), hp, Presentation.substitution_X]
    simp [Finset.smul_sum, smul_smul, MvPolynomial.pderiv_X, add_smul, Finset.sum_add_distrib,
      Pi.single_apply, apply_ite, Presentation.substitution_X]

/-- **The Jacobian matrix**: if `ξⱼ` bounds the equation `fⱼ` in affine space, then `D ξⱼ` bounds
the sum of the `∂fⱼ/∂xᵢ D xᵢ`. -/
theorem d_universalDerivation_equation [Algebra ℚ k] {m n : ℕ}
    (f : Fin m → MvPolynomial (Fin n) k) (j : Fin m) :
    (differentials (Koszul.algebra f)).d
        (universalDerivation _ ((Koszul.generators f).gen (Koszul.eqIndex f j))) =
      ∑ i, Presentation.substitution (Koszul.coordinate f) (MvPolynomial.pderiv i (f j)) •
        universalDerivation (Koszul.algebra f) (Koszul.coordinate f i).1 := by
  rw [← universalDerivation_d, Koszul.d_gen_eq, universalDerivation_substitution]

/-- **Invariance**: over a ring that contains `ℚ`, a quasi-isomorphism of semifree algebras induces
a surjective and injective map on the homology of the differentials. -/
theorem differentialsMap_isQuasiIso [Algebra ℚ k] {A B : CommDGAlgCat.{0} k} {f : A ⟶ B}
    (hA : IsSemifree A) (hB : IsSemifree B) (hf : DGAlgCat.IsQuasiIso f.hom) (n : ℤ) :
    (∀ w ∈ (differentials B).cycles n, ∃ v ∈ (differentials A).cycles n,
        differentialsMap f v - w ∈ (differentials B).boundaries n) ∧
      ∀ v ∈ (differentials A).cycles n,
        differentialsMap f v ∈ (differentials B).boundaries n →
          v ∈ (differentials A).boundaries n :=
  differentialsMap_bijective_on_homology hA hB hf n

/-- The value at the vertex `0` of the interval, with the first derivative. -/
noncomputable def jet : PolynomialForm k 1 →ₐ[k] DualNumber k :=
  (MvPolynomial.aeval fun _ => DualNumber.eps).comp
    ((ExteriorAlgebra.algebraMapInv (R := MvPolynomial (Fin 1) k)
      (M := Fin 1 → MvPolynomial (Fin 1) k)).restrictScalars k)

/-- The value at the vertex `0` of the interval. -/
noncomputable def valueAtVertex : PolynomialForm k 1 →ₐ[k] DualNumber k :=
  (Algebra.ofId k (DualNumber k)).comp ((TrivSqZeroExt.fstHom k k k).comp jet)

theorem jet_eq_zero {n : ℤ} (hn : n ≠ 0) {x : PolynomialForm k 1}
    (hx : x ∈ PolynomialForm.deg k 1 n) : jet x = 0 := by
  obtain rfl | ⟨i, rfl, hi⟩ := PolynomialForm.mem_deg_iff.1 hx
  · exact map_zero _
  obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [PolynomialForm.form, Submodule.restrictScalars_mem] at hi
  have : ∀ y : PolynomialForm k 1, y ∈ ⋀[MvPolynomial (Fin 1) k]^(i + 1)
      (Fin 1 → MvPolynomial (Fin 1) k) → ExteriorAlgebra.algebraMapInv y = 0 := fun y hy => by
    change y ∈ LinearMap.range (ExteriorAlgebra.ι _) ^ (i + 1) at hy
    rw [pow_succ] at hy
    induction hy using Submodule.mul_induction_on' with
    | mem_mul_mem p _ q hq =>
      obtain ⟨v, rfl⟩ := hq
      simp [ExteriorAlgebra.algebraMapInv]
    | add p _ q _ hp hq => rw [map_add, hp, hq, add_zero]
  show MvPolynomial.aeval _ (ExteriorAlgebra.algebraMapInv x) = 0
  rw [this x hi, map_zero]

/-- The forms on the interval. -/
noncomputable abbrev interval (k : Type) [CommRing k] : CommDGAlgCat.{0} k :=
  (polynomialForms k).obj (op ⦋1⦌)

/-- The coordinate `t` of the interval. -/
noncomputable def coordinate (k : Type) [CommRing k] : (interval k).obj.carrier :=
  algebraMap (MvPolynomial (Fin 1) k) (PolynomialForm k 1) (MvPolynomial.X 0)

/-- The pairing `a ⊗ b ↦ a(0) (b(0) + b'(0) ε)` of forms on the interval. -/
noncomputable def jetPairing (k : Type) [CommRing k] :
    TensorCarrier (interval k) (interval k) →ₐ[k] DualNumber k :=
  let j₀ : (interval k).obj.carrier →ₐ[k] DualNumber k := valueAtVertex
  let j₁ : (interval k).obj.carrier →ₐ[k] DualNumber k := jet
  GradedTensorProduct.lift (interval k).obj.deg (interval k).obj.deg j₀ j₁ fun i j a b => by
    rcases eq_or_ne j 0 with rfl | hj
    · rw [zero_mul, uzpow_zero, one_smul, mul_comm]
    · rw [show j₁ b.1 = 0 from jet_eq_zero hj b.2, mul_zero, zero_mul, smul_zero]

theorem fst_jetPairing (k : Type) [CommRing k] (x : TensorCarrier (interval k) (interval k)) :
    TrivSqZeroExt.fst (jetPairing k x) =
      TrivSqZeroExt.fst (jet (multiplicationAlgHom (interval k) x)) := by
  let j₀ : (interval k).obj.carrier →ₐ[k] DualNumber k := valueAtVertex
  let j₁ : (interval k).obj.carrier →ₐ[k] DualNumber k := jet
  show _ = TrivSqZeroExt.fst (j₁ (multiplicationAlgHom (interval k) x))
  induction x using tensor_induction with
  | h0 => rw [map_zero, map_zero, map_zero]
  | hadd x y hx hy =>
    rw [map_add, TrivSqZeroExt.fst_add, hx, hy, map_add, map_add, TrivSqZeroExt.fst_add]
  | h i j a b _ _ =>
    show TrivSqZeroExt.fst (j₀ a * j₁ b) = TrivSqZeroExt.fst (j₁ (a * b))
    rw [map_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_mul]
    rfl

theorem jetPairing_eq_zero (k : Type) [CommRing k] {z : TensorCarrier (interval k) (interval k)}
    (hz : z ∈ diagonalSquare (interval k)) : jetPairing k z = 0 := by
  let j₁ : (interval k).obj.carrier →ₐ[k] DualNumber k := jet
  replace hz := (mem_diagonalSquare _).1 hz
  induction hz using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨x, y, hx, hy, rfl⟩ := hz
    have h0 : TrivSqZeroExt.fst (j₁ 0) = 0 := by rw [map_zero, TrivSqZeroExt.fst_zero]
    have hx' : TrivSqZeroExt.fst (jetPairing k x) = 0 :=
      (fst_jetPairing k x).trans ((congrArg (fun w => TrivSqZeroExt.fst (j₁ w)) hx).trans h0)
    have hy' : TrivSqZeroExt.fst (jetPairing k y) = 0 :=
      (fst_jetPairing k y).trans ((congrArg (fun w => TrivSqZeroExt.fst (j₁ w)) hy).trans h0)
    have hmul : ∀ p q : DualNumber k,
        TrivSqZeroExt.fst p = 0 → TrivSqZeroExt.fst q = 0 → p * q = 0 := fun p q hp hq => by
      ext <;> simp [hp, hq]
    exact (map_mul (jetPairing k) x y).trans (hmul _ _ hx' hy')
  | zero => exact map_zero (jetPairing k)
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | neg x _ hx => exact (map_neg (jetPairing k) x).trans ((congrArg Neg.neg hx).trans neg_zero)

/-- The differential of the coordinate of the interval has the first derivative `+1` at the
vertex: all its representatives pair to `ε`. -/
theorem jetPairing_universalDerivation (k : Type) [CommRing k]
    (z : TensorCarrier (interval k) (interval k))
    (hz : clsMap z = (universalDerivation (interval k) (coordinate k)).1) :
    jetPairing k z = DualNumber.eps := by
  let j₀ : (interval k).obj.carrier →ₐ[k] DualNumber k := valueAtVertex
  let j₁ : (interval k).obj.carrier →ₐ[k] DualNumber k := jet
  have hz' : clsMap z = clsMap (tm 1 (coordinate k) - tm (coordinate k) 1) :=
    hz.trans ((val_universalDerivation _).trans (map_sub clsMap _ _).symm)
  have h0 := jetPairing_eq_zero k (DGQuotient.mk_eq_zero.1
    ((map_sub clsMap z (tm 1 (coordinate k) - tm (coordinate k) 1)).trans (sub_eq_zero.2 hz')))
  rw [map_sub, sub_eq_zero] at h0
  refine h0.trans ((map_sub (jetPairing k) _ _).trans ?_)
  show j₀ 1 * j₁ (coordinate k) - j₀ (coordinate k) * j₁ 1 = _
  rw [map_one, map_one, one_mul, mul_one]
  show jet (algebraMap (MvPolynomial (Fin 1) k) (PolynomialForm k 1) (MvPolynomial.X 0)) -
    valueAtVertex (algebraMap (MvPolynomial (Fin 1) k) (PolynomialForm k 1)
      (MvPolynomial.X 0)) = _
  simp [valueAtVertex, jet]

/-- The differential of the coordinate of the interval is not zero. -/
theorem universalDerivation_coordinate_ne_zero (k : Type) [CommRing k] [Nontrivial k] :
    universalDerivation ((polynomialForms k).obj (op ⦋1⦌))
      (algebraMap (MvPolynomial (Fin 1) k) (PolynomialForm k 1) (MvPolynomial.X 0)) ≠ 0 := by
  intro h
  have he := jetPairing_universalDerivation k 0
    ((map_zero clsMap).trans (congrArg Subtype.val h).symm)
  rw [map_zero] at he
  simpa using congrArg TrivSqZeroExt.snd he

end DerivedGeometry.DifferentialsSanity
