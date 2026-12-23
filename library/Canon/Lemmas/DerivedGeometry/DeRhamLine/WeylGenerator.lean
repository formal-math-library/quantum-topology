import Canon.Lemmas.DerivedGeometry.DeRhamLine.ConnectionTransport

/-!
# The free connection on the line and its Taylor transport

The free module on `e 0, e 1, …` in degree zero with the connection `∇ e j = e (j + 1)` is the
Weyl algebra, as a module with connection.  Its Taylor transports are exponential series in the
generators, and `e 0` at a displaced point is the exponential series in the transported ones with
the opposite displacement.

## Main definitions and results

* `DerivedGeometry.DeRhamLine.weylGenerator k`: the module with connection.
* `DerivedGeometry.DeRhamLine.transportGen_weylGenerator`: the transport of a generator.
* `DerivedGeometry.DeRhamLine.sum_dividedPow_transportGen_weylGenerator`: the inverse series.
-/

noncomputable section

universe u

open CategoryTheory MvPolynomial Finset

namespace DerivedGeometry.DeRhamLine

variable (k : Type u) [CommRing k]

/-- The operator of the free connection, on combinations of generators. -/
def weylGeneratorDel : (ULift.{u} ℕ →₀ MvPolynomial (Fin 1) k) →+
    (ULift.{u} ℕ →₀ MvPolynomial (Fin 1) k) :=
  Finsupp.mapRange.addMonoidHom (pderiv (0 : Fin 1)).toLinearMap.toAddMonoidHom +
    Finsupp.mapDomain.addMonoidHom fun j => ULift.up (j.down + 1)

theorem weylGeneratorDel_single (j : ULift.{u} ℕ) (p : MvPolynomial (Fin 1) k) :
    weylGeneratorDel k (Finsupp.single j p) =
      Finsupp.single j (pderiv (0 : Fin 1) p) + Finsupp.single (ULift.up (j.down + 1)) p := by
  simp [weylGeneratorDel, Finsupp.mapDomain_single]

theorem weylGeneratorDel_smul (p : MvPolynomial (Fin 1) k)
    (u : ULift.{u} ℕ →₀ MvPolynomial (Fin 1) k) :
    weylGeneratorDel k (p • u) = pderiv (0 : Fin 1) p • u + p • weylGeneratorDel k u := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [smul_add, map_add, hx, hy]
    abel
  | single j c =>
    rw [Finsupp.smul_single, smul_eq_mul, weylGeneratorDel_single, weylGeneratorDel_single,
      smul_add, Finsupp.smul_single, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, pderiv_mul, Finsupp.single_add, add_assoc]

/-- The free module with connection on `e j = ∂^j`. -/
def weylGenerator : ConnectionModule (lineDerivation k) where
  toSemifree := SemifreeModule.free _ fun _ : ULift.{u} ℕ => (0 : ℤ)
  del := weylGeneratorDel k
  del_mem {n u} hu i := by
    show weylGeneratorDel k (show ULift.{u} ℕ →₀ MvPolynomial (Fin 1) k from u) i ∈
      CommDGAlgCat.degreeZeroDeg k (MvPolynomial (Fin 1) k) (n - 0)
    rcases eq_or_ne n 0 with rfl | hn
    · rw [sub_zero]
      exact CommDGAlgCat.mem_degreeZeroDeg_zero _
    · have h : (show ULift.{u} ℕ →₀ MvPolynomial (Fin 1) k from u) = 0 := Finsupp.ext fun j =>
        CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg (show n - 0 ≠ 0 by rwa [sub_zero]) (hu j)
      rw [h, map_zero]
      exact zero_mem _
  del_smul p u := weylGeneratorDel_smul k p u
  del_d u := by
    have hd : ∀ v : ULift.{u} ℕ →₀ MvPolynomial (Fin 1) k,
        SemifreeModule.extendD (polynomialDGAlgebra k 1).1.obj
          (fun _ : ULift.{u} ℕ => (0 : ULift.{u} ℕ →₀ MvPolynomial (Fin 1) k)) v = 0 := fun v => by
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add x y hx hy => rw [map_add, hx, hy, add_zero]
      | single i c =>
        rw [SemifreeModule.extendD_single, smul_zero, add_zero]
        exact Finsupp.single_zero i
    exact ((congrArg (weylGeneratorDel k) (hd u)).trans (map_zero _)).trans
      (hd (weylGeneratorDel k u)).symm

variable {k}

/-- The generator `e j`, in a base change. -/
abbrev weylGen (B : Type u) [CommRing B] [Algebra k B] (j : ℕ) :
    (weylGenerator k).toSemifree.basis →₀ B :=
  Finsupp.single (ULift.up j) 1

/-- The powers of the connection move the generators up. -/
theorem delLin_pow_weylGen (i j : ℕ) :
    (delLin (weylGenerator k) ^ i) (weylGen (MvPolynomial (Fin 1) k) j) =
      weylGen (MvPolynomial (Fin 1) k) (j + i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    refine (weylGeneratorDel_single k _ _).trans ?_
    rw [pderiv_one, Finsupp.single_zero, zero_add]
    rfl

/-- A generator of the polynomials goes to the generator of a base change. -/
theorem evalLin_weylGen {B : Type u} [CommRing B] [Algebra k B] (b : B) (j : ℕ) :
    evalLin (weylGenerator k) b (weylGen (MvPolynomial (Fin 1) k) j) = weylGen B j := by
  rw [evalLin, Finsupp.mapRange.linearMap_apply]
  refine Finsupp.mapRange_single.trans (congrArg (Finsupp.single _) ?_)
  rw [AlgHom.toLinearMap_apply, map_one]

variable {B : Type u} [CommRing B] [Algebra k B] [Algebra ℚ B] {b e : B} {n : ℕ}

/-- The transport of a generator is its exponential series. -/
theorem transportGen_weylGenerator (hn : e ^ n = 0) (j : ℕ) :
    transportGen (weylGenerator k) b e (weylGen (MvPolynomial (Fin 1) k) j) =
      ∑ i ∈ range n, dividedPow e i • weylGen B (j + i) := by
  rw [transportGen, taylor_apply _ hn]
  exact sum_congr rfl fun i _ => by rw [delLin_pow_weylGen, evalLin_weylGen]

/-- The first generator is the exponential series, for the opposite displacement, in the
transported generators. -/
theorem sum_dividedPow_transportGen_weylGenerator (hn : e ^ n = 0) :
    ∑ j ∈ range n, dividedPow (-e) j •
      transportGen (weylGenerator k) b e (weylGen (MvPolynomial (Fin 1) k) j) = weylGen B 0 := by
  have he : IsNilpotent e := ⟨n, hn⟩
  have hn' : (-e) ^ n = 0 := by rw [neg_pow, hn, mul_zero]
  have h := pushLin_transportGen (weylGenerator k) (g := AlgHom.id k B) (b := b + e) (e := -e)
    (c := b) (e' := e) he.neg he rfl (weylGen (MvPolynomial (Fin 1) k) 0)
  rw [AlgHom.id_apply, add_neg_cancel, transportGen_zero, evalLin_weylGen,
    transportGen_weylGenerator hn' 0, map_sum] at h
  refine Eq.trans (sum_congr rfl fun j _ => ?_) h
  rw [zero_add]
  refine (Eq.trans (congrArg (pushLin (weylGenerator k) (AlgHom.id k B) b e) ?_)
    (pushLin_single (weylGenerator k) (f := AlgHom.id k B) (ULift.up j) (dividedPow (-e) j))).symm
  exact (Finsupp.smul_single _ _ _).trans (congrArg (Finsupp.single _) (mul_one _))

end DerivedGeometry.DeRhamLine
