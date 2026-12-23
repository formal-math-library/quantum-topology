import Canon.Lemmas.ComplementaryLemmas.CoaffineStack.NoUniversalArrow
import Canon.Lemmas.DerivedGeometry.SmoothDescent.CoveredDescent
import Canon.Lemmas.InfinityCat.PathPointInitial
import Canon.Lemmas.InfinityCat.UniversalArrowInitial

/-!
# Coaffine stacks that are not affine

A coaffine stack is affine when its functor of points is corepresented, that is, when its left
fibration has an initial object.  This fails as soon as the algebra has a tangent vector of nonzero
weight at the origin, for instance for an affine space with a coordinate of nonzero weight.

## Main results

* `ComplementaryLemmas.CoaffineStack.not_isStronglyInitial`: algebras with a map to the dual numbers that
  keeps weights.
* `ComplementaryLemmas.CoaffineStack.not_isStronglyInitial_affineSpace`: affine spaces with weights.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat DerivedGeometry

namespace ComplementaryLemmas.CoaffineStack

variable (k : Type u) [Field k] (n : ℕ)

/-- The complex `k` in the degree of weight `n`. -/
noncomputable abbrev line : SemifreeModule (groundAlgebra k).obj :=
  SemifreeModule.free _ fun _ : PUnit.{u + 1} => WeightedAlgebra.degree n

variable {k n}

/-- The differential of a line vanishes. -/
theorem d_line (x : (line k n).toDGModule.carrier) : (line k n).toDGModule.d x = 0 := by
  change SemifreeModule.extendD _ (fun _ => 0) x = 0
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single i c =>
    rw [SemifreeModule.extendD_single, smul_zero, add_zero]
    exact Finsupp.single_zero i

/-- The differential of the extension by a line vanishes. -/
theorem d_extension_line (x : (extension (line k n)).toDGModule.carrier) :
    (extension (line k n)).toDGModule.d x = 0 := by
  rw [← ofRing_toRing ((extension (line k n)).toDGModule.d x), toRing_d, ringD_apply]
  exact (congrArg (fun t => ofRing _ (TrivSqZeroExt.inr t)) (d_line _)).trans
    ((congrArg (ofRing _) (TrivSqZeroExt.inr_zero k)).trans (map_zero _))

variable {A : WeightedAlgebra k} {g : A.carrier →ₐ[k] TrivSqZeroExt k k}

/-- The dual numbers, as the extension by a line. -/
noncomputable def ofDualNumbers : TrivSqZeroExt k k →ₐ[k] TrivSqZeroExt k ((line k n).basis →₀ k) :=
  TrivSqZeroExt.map (show k →ₗ[k] PUnit.{u + 1} →₀ k from Finsupp.lsingle PUnit.unit)

/-- The scalar part is kept. -/
theorem fst_ofDualNumbers (t : TrivSqZeroExt k k) : (ofDualNumbers (n := n) t).fst = t.fst :=
  TrivSqZeroExt.fst_map _ _

/-- The linear part is the coordinate on the line. -/
theorem snd_ofDualNumbers (t : TrivSqZeroExt k k) :
    (ofDualNumbers (n := n) t).snd = Finsupp.single PUnit.unit t.snd :=
  TrivSqZeroExt.snd_map _ _

/-- A map to the dual numbers that keeps weights. -/
theorem isCycleMap_ofDualNumbers (hg : ∀ m, ∀ x ∈ A.weight m, m ≠ 0 → (g x).fst = 0)
    (hg' : ∀ m, ∀ x ∈ A.weight m, m ≠ n → (g x).snd = 0) :
    IsCycleMap ((ofDualNumbers (n := n)).comp g) where
  mem {m x} hx := by
    refine ofRing_mem_iff.2 ⟨?_, ?_⟩
    · rw [AlgHom.comp_apply, fst_ofDualNumbers]
      rcases eq_or_ne m 0 with rfl | hm
      · simp [groundDeg, WeightedAlgebra.degree]
      · rw [hg m x hx hm]
        exact zero_mem _
    · rw [AlgHom.comp_apply, snd_ofDualNumbers]
      rcases eq_or_ne m n with rfl | hm
      · exact (line k m).single_mem (m := 0) (show _ ∈ groundDeg k 0 by simp [groundDeg])
          (zero_add _)
      · rw [hg' m x hx hm, Finsupp.single_zero]
        exact zero_mem _
  d x := d_extension_line _

/-- The homology of a line is in its degree. -/
theorem homologyVanishes_line {i : ℤ} :
    (line k n).toDGModule.HomologyVanishes i ↔ i ≠ WeightedAlgebra.degree n := by
  refine ⟨?_, fun hi x hx => ?_⟩
  · rintro h rfl
    obtain ⟨y, -, hy⟩ := h (x := ((line k n).gen PUnit.unit).val)
      ⟨(line k n).gen_mem PUnit.unit, d_line _⟩
    have h := hy.symm.trans (d_line y)
    exact Finsupp.single_ne_zero.2 one_ne_zero h
  · have : x = 0 := Finsupp.ext fun j => eq_zero_of_mem_groundDeg k (sub_ne_zero.2 hi) (hx.1 j)
    rw [this]
    exact zero_mem _

/-- **A coaffine stack is not affine** if the algebra has a map to the dual numbers that keeps
weights, where the weight of the variable is not zero. -/
theorem not_isStronglyInitial [CharZero k]
    (hg : ∀ m, ∀ x ∈ A.weight m, m ≠ 0 → (g x).fst = 0)
    (hg' : ∀ m, ∀ x ∈ A.weight m, m ≠ n → (g x).snd = 0) (hn : n ≠ 0) {a : A.carrier}
    (ha : a ∈ A.weight n) (hga : (g a).snd = 1) (c : A.coaffineStack.obj.left _⦋0⦌) :
    ¬ IsStronglyInitial c := by
  intro hc
  let : Algebra ℚ k := DivisionRing.toRatAlgebra
  have := (isSymmetricMonoidal_modProj (groundSemifree k)).isCoCartesianFibration.1
  have : Quasicategory (commutativeAlgebras (vectProj k)) := quasicategory_commutativeAlgebras
  have := (isSymmetricMonoidal_connectiveVectProj k).isCoCartesianFibration.1
  have : Quasicategory (commutativeAlgebras (connectiveVectProj k)) :=
    quasicategory_commutativeAlgebras
  obtain ⟨e, he⟩ : ∃ e : Edge ((WeightedAlgebra.shear k).app (op ⦋0⦌) (nerveEquiv.symm A))
      ((LanglandsSpectral.connectiveAlgebrasMap k).app (op ⦋0⦌) c.1.1),
        IsUniversalArrow (LanglandsSpectral.connectiveAlgebrasMap k) e := by
    let e := (slicePointEdge c.1.2).ofEq rfl c.2.symm
    obtain ⟨v, hv, hvx, hve⟩ := underObjects.exists_pointFibreProduct e
    have hvq : v = c := Subtype.ext (Prod.ext hvx (eq_of_slicePointEdge_eq hve))
    exact ⟨e, underObjects.isUniversalArrow_of_isStronglyInitial (hv.1 (hvq ▸ hc))⟩
  let σ : (line k n).toDGModule ⟶ A.complex.toDGModule :=
    (line k n).lift (fun _ => A.toCoords a) (fun _ => A.toCoords_mem ha) fun _ =>
      (A.complex_d _).trans (map_zero _).symm
  refine not_isUniversalArrow (isCycleMap_ofDualNumbers hg hg') (σ := σ) ?_ (n := n)
    (fun i hi => homologyVanishes_line.2 hi.ne) (i := WeightedAlgebra.degree n) ?_
    (fun h => homologyVanishes_line.1 h rfl) e he
  · refine (line k n).hom_ext fun i => ?_
    have h₁ : σ.toLinearMap ((line k n).gen i).val = A.toCoords a :=
      SemifreeModule.lift_gen _ _ _ _ i
    have h₂ : (shearHom (isCycleMap_ofDualNumbers hg hg')).toLinearMap (A.toCoords a) =
        ofRing _ (ofDualNumbers (g a)) :=
      congrArg (fun t => ofRing _ (ofDualNumbers (g t))) (A.ofCoords_toCoords a)
    refine (congrArg (shearHom (isCycleMap_ofDualNumbers hg hg') ≫ projectionMap _).toLinearMap
      h₁).trans ((congrArg (projectionMap (line k n)).toLinearMap h₂).trans ?_)
    refine (congrArg TrivSqZeroExt.snd (toRing_ofRing _)).trans ((snd_ofDualNumbers _).trans ?_)
    rw [hga]
    rfl
  · have : WeightedAlgebra.degree n = -(n : ℤ) := rfl
    omega

section AffineSpace

variable {ι : Type*} [DecidableEq ι] (i : ι)

/-- The tangent vector in the direction of a coordinate, at the origin of an affine space. -/
noncomputable def tangentVector : MvPolynomial ι k →ₐ[k] TrivSqZeroExt k k :=
  MvPolynomial.aeval fun j => if j = i then TrivSqZeroExt.inr 1 else 0

/-- The tangent vector vanishes at the monomials other than the coordinate. -/
theorem tangentVector_monomial {d : ι →₀ ℕ} (hd : d ≠ Finsupp.single i 1) (c : k) :
    (tangentVector i (MvPolynomial.monomial d c)).snd = 0 := by
  rw [tangentVector, MvPolynomial.aeval_monomial]
  by_cases h : ∃ j, j ≠ i ∧ d j ≠ 0
  · obtain ⟨j, hj, hdj⟩ := h
    rw [Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hdj)
      (by rw [if_neg hj, zero_pow hdj]), mul_zero, TrivSqZeroExt.snd_zero]
  · push Not at h
    have hdi : d = Finsupp.single i (d i) := Finsupp.ext fun j => by
      rcases eq_or_ne j i with rfl | hj
      · rw [Finsupp.single_eq_same]
      · rw [h j hj, Finsupp.single_eq_of_ne hj]
    rw [hdi, Finsupp.prod_single_index
      (h := fun j n => (if j = i then (TrivSqZeroExt.inr 1 : TrivSqZeroExt k k) else 0) ^ n)
      (pow_zero _), if_pos rfl]
    obtain h' | h' | ⟨n, h'⟩ : d i = 0 ∨ d i = 1 ∨ ∃ n, d i = n + 2 := by
      rcases d i with _ | _ | n
      exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr ⟨n, rfl⟩)]
    · rw [h', pow_zero, mul_one]
      exact TrivSqZeroExt.snd_inl _ _
    · exact absurd (h' ▸ hdi) hd
    · rw [h', pow_add, sq, TrivSqZeroExt.inr_mul_inr, mul_zero, mul_zero, TrivSqZeroExt.snd_zero]

/-- The tangent vector is at the origin. -/
theorem fst_tangentVector (x : MvPolynomial ι k) :
    (tangentVector i x).fst = MvPolynomial.constantCoeff x := by
  have h : (TrivSqZeroExt.fstHom k k k).comp (tangentVector i) = MvPolynomial.aeval 0 :=
    MvPolynomial.algHom_ext fun j => by
      rw [AlgHom.comp_apply, tangentVector, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      split_ifs <;> rfl
  exact (DFunLike.congr_fun h x).trans (MvPolynomial.aeval_zero x)

/-- **An affine space with a coordinate of nonzero weight** has a coaffine stack that is not
affine. -/
theorem not_isStronglyInitial_affineSpace [CharZero k] {m : ℕ} (w : Fin m → ℕ) {i : Fin m}
    (hi : w i ≠ 0) (h) (c : ({
      carrier := MvPolynomial (Fin m) k
      weight := MvPolynomial.weightedHomogeneousSubmodule k w
      gradedAlgebra := MvPolynomial.weightedGradedAlgebra k w
      odd_mul_odd := h } : WeightedAlgebra k).coaffineStack.obj.left _⦋0⦌) :
    ¬ IsStronglyInitial c := by
  refine not_isStronglyInitial (g := tangentVector i) (n := w i) (fun p x hx hp => ?_)
    (fun p x hx hp => ?_) hi (a := MvPolynomial.X i) (MvPolynomial.isWeightedHomogeneous_X k w i)
    ?_ c
  · rw [fst_tangentVector]
    by_contra h'
    exact hp ((show MvPolynomial.IsWeightedHomogeneous w x p from hx) h' ▸ map_zero _)
  · have hx' : MvPolynomial.IsWeightedHomogeneous w x p := hx
    rw [← MvPolynomial.support_sum_monomial_coeff x, map_sum, TrivSqZeroExt.snd_sum]
    refine Finset.sum_eq_zero fun d hd => tangentVector_monomial i (fun h => hp ?_) _
    have := hx' (MvPolynomial.mem_support_iff.1 hd)
    rw [← this, h]
    simp [Finsupp.weight_apply]
  · rw [tangentVector, MvPolynomial.aeval_X, if_pos rfl, TrivSqZeroExt.snd_inr]

end AffineSpace

end ComplementaryLemmas.CoaffineStack
