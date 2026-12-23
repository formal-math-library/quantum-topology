import Canon.DerivedGeometry.DG.DegreeZeroAlgebra
import Canon.Lemmas.DerivedGeometry.AnimatedDG.HomotopyLifting
import Canon.Lemmas.DerivedGeometry.AffineProduct.TensorSemifree
import Canon.Lemmas.DerivedGeometry.AnimatedDG.TensorDesc
import Canon.Lemmas.DerivedGeometry.Cells.PolynomialExtension
import Canon.Lemmas.DerivedGeometry.Cells.SemifreeFactorization
import Canon.Lemmas.DerivedGeometry.ClosedSupport.KoszulCells
import Mathlib.RingTheory.PolynomialAlgebra

/-!
# The Koszul algebra of a graph over the line retracts by a quasi-isomorphism

Let `C` be an algebra that is the polynomial algebra in an element `τ` and `b` a cycle of degree
zero of a commutative dg algebra `R`.  In `T = R ⊗ C` the element `f = τ - b` is no zero divisor
and generates the kernel of the map to `R` with `τ ↦ b`.  So the algebra `T[e]`, `d e = f`, has
the homology of `R`.

## Main results

* `DerivedGeometry.IsOddCell.isHomologyBijective_of_retraction`: an odd cell on a regular
  generator of the kernel of a surjection.
* `DerivedGeometry.isHomologyBijective_tensorLeft_koszulIncl`: the map from `R` to `T[e]`.
-/

universe u

open CategoryTheory Polynomial CommDGAlgCat
open scoped TensorProduct

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A section of a surjection with acyclic kernel is bijective on homology. -/
theorem isHomologyBijective_of_section {R A : CommDGAlgCat.{u} k} {g : A ⟶ R} {i : R ⟶ A}
    (hg : IsHomologyBijective g) (hi : i ≫ g = 𝟙 R) : IsHomologyBijective i := by
  have hi' (a : R.obj.carrier) : g.hom.toAlgHom (i.hom.toAlgHom a) = a :=
    congrArg (fun h : R ⟶ R => h.hom.toAlgHom a) hi
  refine ⟨fun y hy => ?_, fun a _ ⟨b, hb⟩ => ⟨g.hom.toAlgHom b, ?_⟩⟩
  · obtain ⟨b, hb⟩ := hg.2 (y - i.hom.toAlgHom (g.hom.toAlgHom y))
      (by rw [map_sub, hy, ← i.hom.map_d, ← g.hom.map_d, hy, map_zero, map_zero, sub_zero])
      ⟨0, by rw [map_zero, map_sub, hi', sub_self]⟩
    refine ⟨g.hom.toAlgHom y, b, ?_, ?_⟩
    · rw [← g.hom.map_d, hy, map_zero]
    · rw [hb, add_sub_cancel]
  · rw [← g.hom.map_d, hb, hi']

/-- **An odd cell on a regular generator of the kernel of a surjection**: if `π : T → R` is
surjective with kernel `f T` and `f` is no zero divisor, then `T[e] → R`, `e ↦ 0`, is bijective on
homology. -/
theorem IsOddCell.isHomologyBijective_of_retraction {T A R : CommDGAlgCat.{u} k} {φ : T ⟶ A}
    {f : T.obj.carrier} {e : A.obj.carrier} (h : IsOddCell φ.hom f e) {π : T ⟶ R}
    (hπ : Function.Surjective π.hom.toAlgHom)
    (hker : ∀ a, π.hom.toAlgHom a = 0 → ∃ c, f * c = a) (hf : ∀ c, f * c = 0 → c = 0)
    {g : A ⟶ R} (hg : φ ≫ g = π) (he : g.hom.toAlgHom e = 0) : IsHomologyBijective g := by
  have hgφ (a : T.obj.carrier) : g.hom.toAlgHom (φ.hom.toAlgHom a) = π.hom.toAlgHom a :=
    congrArg (fun q : T ⟶ R => q.hom.toAlgHom a) hg
  refine isHomologyBijective_of_surjective g (fun y => ?_) fun u hu hdu => ?_
  · obtain ⟨a, ha⟩ := hπ y
    exact ⟨φ.hom.toAlgHom a, (hgφ a).trans ha⟩
  · have hu₀ : π.hom.toAlgHom (h.fst u) = 0 := by
      rw [← h.map_fst_add_gen_mul_snd u, map_add, map_mul, he, zero_mul, add_zero, hgφ] at hu
      exact hu
    obtain ⟨c, hc⟩ := hker _ hu₀
    refine ⟨e * φ.hom.toAlgHom c, by rw [map_mul, he, zero_mul], ?_⟩
    have hde := h.d_eq 0 c
    rw [map_zero, zero_add, map_zero, zero_add] at hde
    have hs : h.snd u = -T.obj.d c := by
      have h₀ : h.fst (A.obj.d u) = 0 := by rw [hdu, map_zero]
      rw [h.fst_d, ← hc, T.obj.d_mul c h.base_mem, h.d_base, zero_mul, zero_add,
        Int.negOnePow_zero, Units.val_one, one_smul, ← mul_add] at h₀
      exact eq_neg_of_add_eq_zero_right (hf _ h₀)
    rw [hde, hc, ← hs]
    exact h.map_fst_add_gen_mul_snd u

namespace LineKoszul

variable (R : CommDGAlgCat.{u} k) {C : Type u} [CommRing C] [Algebra k C] (τ : C)

/-- The coordinate in the tensor product. -/
def coordinate : zeroCycles (tensor R (ofAlgebra k C)) :=
  ⟨(tensorRight R (ofAlgebra k C)).hom.toAlgHom τ, mem_zeroCycles_of_hom _ τ⟩

/-- The difference of the coordinate and a cycle of the coefficients. -/
def difference (b : zeroCycles R) : zeroCycles (tensor R (ofAlgebra k C)) :=
  coordinate R τ - zeroCyclesMap (tensorLeft R (ofAlgebra k C)) b

/-- Elements of degree zero are central. -/
theorem commute_of_mem_deg_zero {T : CommDGAlgCat.{u} k} {x : T.obj.carrier}
    (hx : x ∈ T.obj.deg 0) (y : T.obj.carrier) : Commute y x := by
  induction y using DirectSum.Decomposition.inductionOn T.obj.deg with
  | zero => exact Commute.zero_left x
  | add a b ha hb => exact ha.add_left hb
  | @homogeneous m a =>
    have h := T.property a.2 hx
    simpa [Commute, SemiconjBy] using h

/-- The polynomials over the coefficients, sent to the tensor product by the coordinate. -/
def evalCoordinate : R.obj.carrier[X] →+* (tensor R (ofAlgebra k C)).obj.carrier :=
  eval₂RingHom' (tensorLeft R (ofAlgebra k C)).hom.toAlgHom.toRingHom (coordinate R τ).1
    fun _ => commute_of_mem_deg_zero (coordinate R τ).2.1 _

/-- The image of a monomial is a tensor. -/
theorem evalCoordinate_monomial (n : ℕ) (a : R.obj.carrier) :
    evalCoordinate R τ (monomial n a) =
      tm (A := R) (B := ofAlgebra k C) a (τ ^ n : C) := by
  refine (eval₂_monomial _ _).trans ?_
  refine (congrArg ((tensorLeft R (ofAlgebra k C)).hom.toAlgHom a * ·)
    ((map_pow (tensorRight R (ofAlgebra k C)).hom.toAlgHom τ n)).symm).trans ?_
  exact DerivedGeometry.tensorLeft_mul_tensorRight a _

variable {τ} (hτ : Function.Bijective (aeval τ : k[X] →ₐ[k] C))
include hτ

/-- **The tensor product is polynomial over the coefficients in the coordinate.** -/
theorem bijective_evalCoordinate : Function.Bijective (evalCoordinate R τ) := by
  let ψ : R.obj.carrier[X] → (tensor R (ofAlgebra k C)).obj.carrier := fun p =>
    GradedTensorProduct.of k R.obj.deg (ofAlgebra k C).obj.deg
      (TensorProduct.congr (LinearEquiv.refl k R.obj.carrier)
        (AlgEquiv.ofBijective _ hτ).toLinearEquiv (polyEquivTensor k R.obj.carrier p))
  have hψ : Function.Bijective ψ :=
    (LinearEquiv.bijective _).comp ((LinearEquiv.bijective _).comp (AlgEquiv.bijective _))
  suffices h : ⇑(evalCoordinate R τ) = ψ by rw [h]; exact hψ
  funext p
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [ψ, map_add] at *
    rw [hp, hq]
    rfl
  | monomial n a =>
    rw [evalCoordinate_monomial]
    simp only [ψ, polyEquivTensor_apply, eval₂_monomial, AlgHom.coe_toRingHom,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.tmul_pow, one_pow,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, TensorProduct.congr_tmul]
    refine congrArg (GradedTensorProduct.of k _ _) (congrArg (a ⊗ₜ[k] ·) ?_)
    exact ((map_pow (aeval τ) X n).trans (congrArg (· ^ n) (aeval_X τ))).symm

variable (b : zeroCycles R)

/-- The tensor product is polynomial over the coefficients in the difference. -/
theorem exists_bijective_evalDifference :
    ∃ Φ : R.obj.carrier[X] →+* (tensor R (ofAlgebra k C)).obj.carrier,
      Function.Bijective Φ ∧ Φ X = (difference R τ b).1 ∧
        ∀ a, Φ (Polynomial.C a) = (tensorLeft R (ofAlgebra k C)).hom.toAlgHom a := by
  have hb : ∀ a : R.obj.carrier, Commute a b.1 := commute_of_mem_deg_zero b.2.1
  have hc : ∀ (z : R.obj.carrier) (a : R.obj.carrier), Commute a z →
      Commute (Polynomial.C a) (X + Polynomial.C z) := fun z a h =>
    (commute_X (Polynomial.C a)).symm.add_right (h.map Polynomial.C)
  let σ : R.obj.carrier[X] →+* R.obj.carrier[X] :=
    eval₂RingHom' Polynomial.C (X + Polynomial.C (-b.1)) fun a => hc _ a (hb a).neg_right
  let σ' : R.obj.carrier[X] →+* R.obj.carrier[X] :=
    eval₂RingHom' Polynomial.C (X + Polynomial.C b.1) fun a => hc _ a (hb a)
  have hσC (a : R.obj.carrier) : σ (Polynomial.C a) = Polynomial.C a := eval₂_C _ _
  have hσ'C (a : R.obj.carrier) : σ' (Polynomial.C a) = Polynomial.C a := eval₂_C _ _
  have hσX : σ X = X + Polynomial.C (-b.1) := eval₂_X _ _
  have hσ'X : σ' X = X + Polynomial.C b.1 := eval₂_X _ _
  have h₁ : σ'.comp σ = RingHom.id _ := Polynomial.ringHom_ext (fun a => by simp [hσC, hσ'C])
    (by simp [hσX, hσ'X, hσ'C])
  have h₂ : σ.comp σ' = RingHom.id _ := Polynomial.ringHom_ext (fun a => by simp [hσC, hσ'C])
    (by simp [hσX, hσ'X, hσC])
  refine ⟨(evalCoordinate R τ).comp σ, (bijective_evalCoordinate R hτ).comp
    ⟨Function.LeftInverse.injective (g := σ') fun p => RingHom.congr_fun h₁ p,
      Function.RightInverse.surjective (g := σ') fun p => RingHom.congr_fun h₂ p⟩, ?_, fun a => ?_⟩
  · refine (congrArg (evalCoordinate R τ) hσX).trans ?_
    rw [map_add, map_neg, map_neg]
    refine Eq.trans ?_ (sub_eq_add_neg _ _).symm
    exact congrArg₂ (fun x y => x + -y) (eval₂_X _ _) (eval₂_C _ _)
  · exact (congrArg (evalCoordinate R τ) (hσC a)).trans (eval₂_C _ _)

/-- The map to the coefficients that sends the coordinate to the cycle, with its kernel. -/
theorem exists_retraction :
    ∃ π : tensor R (ofAlgebra k C) ⟶ R, tensorLeft R (ofAlgebra k C) ≫ π = 𝟙 R ∧
      π.hom.toAlgHom (difference R τ b).1 = 0 ∧
      (∀ a, π.hom.toAlgHom a = 0 → ∃ c, (difference R τ b).1 * c = a) ∧
      ∀ c, (difference R τ b).1 * c = 0 → c = 0 := by
  obtain ⟨Φ, hΦ, hΦX, hΦC⟩ := exists_bijective_evalDifference R hτ b
  let ev : C →ₐ[k] zeroCycles R := (aeval b).comp (AlgEquiv.ofBijective _ hτ).symm.toAlgHom
  let π := tensorDesc (𝟙 R) (ofZeroCyclesHom ev)
  have hπl (a : R.obj.carrier) :
      π.hom.toAlgHom ((tensorLeft R (ofAlgebra k C)).hom.toAlgHom a) = a :=
    congrArg (fun q : R ⟶ R => q.hom.toAlgHom a) (tensorLeft_tensorDesc _ _)
  have hev : ev τ = b := by
    refine (congrArg (aeval b) ?_).trans (aeval_X b)
    exact (AlgEquiv.symm_apply_eq (AlgEquiv.ofBijective _ hτ)).2 (aeval_X τ).symm
  have hπτ : π.hom.toAlgHom (coordinate R τ).1 = b.1 :=
    (congrArg (fun q : ofAlgebra k C ⟶ R => q.hom.toAlgHom τ)
      (tensorRight_tensorDesc _ _)).trans (congrArg Subtype.val hev)
  have hπf : π.hom.toAlgHom (difference R τ b).1 = 0 := by
    refine (map_sub π.hom.toAlgHom _ _).trans ?_
    exact sub_eq_zero.2 (hπτ.trans (hπl b.1).symm)
  have hπΦ (p : R.obj.carrier[X]) : π.hom.toAlgHom (Φ p) = p.coeff 0 := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq, coeff_add]
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, hΦC, hΦX, map_mul, map_pow, hπl, hπf,
        coeff_C_mul_X_pow]
      cases n <;> simp
  refine ⟨π, tensorLeft_tensorDesc _ _, hπf, fun a ha => ?_, fun c hc => ?_⟩
  · obtain ⟨p, rfl⟩ := hΦ.2 a
    rw [hπΦ] at ha
    refine ⟨Φ p.divX, ?_⟩
    rw [← hΦX, ← map_mul]
    refine congrArg Φ ?_
    conv_rhs => rw [← X_mul_divX_add p, ha, Polynomial.C_0, add_zero]
  · obtain ⟨q, rfl⟩ := hΦ.2 c
    have h : X * q = 0 := hΦ.1 (by rw [map_mul, hΦX, hc, map_zero])
    have hq : q = 0 := Polynomial.ext fun n => by
      have := congrArg (coeff · (n + 1)) h
      simpa [coeff_X_mul] using this
    rw [hq, map_zero]

end LineKoszul

open LineKoszul in
/-- **The graph over the line**: with `f = τ - b`, the map `R → (R ⊗ k[τ])[e]`, `d e = f`, is
bijective on homology. -/
theorem isHomologyBijective_tensorLeft_koszulIncl [Algebra ℚ k] {R : CommDGAlgCat.{u} k}
    {C : Type u} [CommRing C] [Algebra k C] {τ : C}
    (hτ : Function.Bijective (aeval τ : k[X] →ₐ[k] C)) (b : zeroCycles R) :
    IsHomologyBijective
      (tensorLeft R (ofAlgebra k C) ≫ koszulIncl ![difference R τ b]) := by
  obtain ⟨π, hπl, hπf, hker, hf⟩ := exists_retraction R hτ b
  let f' := zeroCyclesMap (koszulIncl (Fin.init ![difference R τ b]))
    (![difference R τ b] (Fin.last 0))
  let g : koszulAlgebra ![difference R τ b] ⟶ R :=
    CellExtension.liftCycles _ _ (fun _ => by simpa using f'.2.1) (fun _ => f'.2.2) π
      (y := fun _ => (0 : R.obj.carrier)) (fun _ => zero_mem _)
      fun _ => (map_zero R.obj.d).trans hπf.symm
  have hg : koszulIncl ![difference R τ b] ≫ g = π :=
    (Category.assoc _ _ _).trans ((Category.id_comp _).trans
      (CellExtension.incl_liftCycles _ _ _ _ π (y := fun _ => (0 : R.obj.carrier))
        (fun _ => zero_mem _) fun _ => (map_zero R.obj.d).trans hπf.symm))
  refine isHomologyBijective_of_section (g := g) ?_ ?_
  · refine IsOddCell.isHomologyBijective_of_retraction
      (φ := (koszulLastCell ![difference R τ b]).incl)
      (oneCell_isOddCell f'.2.1 f'.2.2) (fun y => ⟨_, congrArg
        (fun q : R ⟶ R => q.hom.toAlgHom y) hπl⟩) hker hf ?_ ?_
    · exact (Category.id_comp _).symm.trans ((Category.assoc _ _ _).symm.trans hg)
    · exact CellExtension.liftCycles_gen _ _ _ _ π (y := fun _ => (0 : R.obj.carrier))
        (fun _ => zero_mem _) (fun _ => (map_zero R.obj.d).trans hπf.symm) PUnit.unit
  · rw [Category.assoc, hg, hπl]

end DerivedGeometry

end
