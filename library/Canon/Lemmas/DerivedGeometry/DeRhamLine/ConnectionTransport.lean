import Canon.DerivedGeometry.DG.LineConnection
import Canon.Lemmas.DerivedGeometry.DGModule.DegreeZero
import Canon.Lemmas.DerivedGeometry.DeRhamLine.Taylor

/-!
# Transport of connections on the line between base changes

A semifree module over `k[x]` with a connection along `d/dx` has the base changes at the elements
`b` of an algebra `B`. For nilpotent `e` the Taylor series of the connection carries the module to
its base change at `b`, semilinearly over evaluation at `b + e`; hence an algebra map `f : A → B`
and `a` with `f a - b` nilpotent carry the base change at `a` to that at `b`, as a chain map.

## Main definitions and results

* `DerivedGeometry.DeRhamLine.transportGen`: the Taylor series, with values in a base change.
* `DerivedGeometry.DeRhamLine.pushLin`: the map of base changes.
* `DerivedGeometry.DeRhamLine.pushLin_transportGen`: transports compose.
-/

noncomputable section

universe u

open CategoryTheory MvPolynomial

namespace DerivedGeometry.DeRhamLine

variable {k : Type u} [CommRing k]

/-- The value at an element, as a map of dg algebras from `k[x]`. -/
abbrev coordHom {B : Type u} [CommRing B] [Algebra k B] (b : B) :
    (polynomialDGAlgebra k 1).1.obj ⟶ (CommDGAlgCat.ofAlgebra k B).obj :=
  DGModule.degreeZeroHom (aeval fun _ : Fin 1 => b)

variable (M : ConnectionModule (lineDerivation k))

/-- The base change of a module with connection at an element. -/
abbrev fibreAt {B : Type u} [CommRing B] [Algebra k B] (b : B) :
    SemifreeModule (CommDGAlgCat.ofAlgebra k B).obj :=
  M.toSemifree.baseChange (coordHom b)

/-- The connection, on the combinations of generators. -/
def delHom : (M.toSemifree.basis →₀ MvPolynomial (Fin 1) k) →+
    (M.toSemifree.basis →₀ MvPolynomial (Fin 1) k) :=
  M.del

/-- The Leibniz rule of the connection, on the combinations of generators. -/
theorem delHom_smul (p : MvPolynomial (Fin 1) k)
    (u : M.toSemifree.basis →₀ MvPolynomial (Fin 1) k) :
    delHom M (p • u) = pderiv (0 : Fin 1) p • u + p • delHom M u :=
  M.del_smul p u

/-- The connection kills scalars, so it is linear over the ground ring. -/
def delLin : Module.End k (M.toSemifree.basis →₀ MvPolynomial (Fin 1) k) where
  toFun := delHom M
  map_add' := (delHom M).map_add
  map_smul' c u := by
    have h : ∀ v : M.toSemifree.basis →₀ MvPolynomial (Fin 1) k,
        c • v = (C c : MvPolynomial (Fin 1) k) • v := fun v => Finsupp.ext fun i => by
      rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_C_mul]
      rfl
    rw [RingHom.id_apply, h u, h (delHom M u), delHom_smul, pderiv_C, zero_smul, zero_add]

/-- The connection and the multiplication by the coordinate obey `[∂, x] = 1`. -/
theorem delLin_X_smul (u : M.toSemifree.basis →₀ MvPolynomial (Fin 1) k) :
    delLin M ((X 0 : MvPolynomial (Fin 1) k) • u) =
      (X 0 : MvPolynomial (Fin 1) k) • delLin M u + u := by
  show delHom M _ = (X 0 : MvPolynomial (Fin 1) k) • delHom M u + u
  rw [delHom_smul, pderiv_X_self, one_smul, add_comm]

/-- The differential, on the combinations of generators. -/
def diff : (M.toSemifree.basis →₀ MvPolynomial (Fin 1) k) →+
    (M.toSemifree.basis →₀ MvPolynomial (Fin 1) k) :=
  M.toSemifree.toDGModule.d

/-- The differential of a base change, on the combinations of generators. -/
def diffAt {B : Type u} [CommRing B] [Algebra k B] (b : B) :
    (M.toSemifree.basis →₀ B) →+ (M.toSemifree.basis →₀ B) :=
  (fibreAt M b).toDGModule.d

/-- The connection keeps the degree. -/
theorem delLin_pow_mem {n : ℤ} {u : M.toSemifree.basis →₀ MvPolynomial (Fin 1) k}
    (hu : u ∈ M.toSemifree.degSubgroup n) (i : ℕ) :
    (delLin M ^ i) u ∈ M.toSemifree.degSubgroup n := by
  induction i with
  | zero => exact hu
  | succ i ih => rw [pow_succ', Module.End.mul_apply]; exact M.del_mem ih

/-- The connection commutes with the differential. -/
theorem delLin_pow_d (u : M.toSemifree.basis →₀ MvPolynomial (Fin 1) k) (i : ℕ) :
    (delLin M ^ i) (diff M u) =
      diff M
        ((delLin M ^ i) u) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply]
    exact (congrArg (delLin M) ih).trans (M.del_d _)

/-- In degree zero the differential of a semifree module is linear over the algebra. -/
theorem extendD_smul_ofAlgebra {C : Type u} [CommRing C] [Algebra k C] {ι : Type u}
    (δ : ι → (ι →₀ C)) (r : C) (z : ι →₀ C) :
    SemifreeModule.extendD (CommDGAlgCat.ofAlgebra k C).obj δ (r • z) =
      r • SemifreeModule.extendD (CommDGAlgCat.ofAlgebra k C).obj δ z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]
  | single i c =>
    have ht : ∀ c : C, Twist.twist (CommDGAlgCat.ofAlgebra k C).obj c = c := fun c => by
      rw [Twist.twist_apply (CommDGAlgCat.mem_degreeZeroDeg_zero c), Int.negOnePow_zero,
        Units.val_one, one_smul]
    rw [Finsupp.smul_single, SemifreeModule.extendD_single, SemifreeModule.extendD_single]
    show Finsupp.single i (0:C) + _ • δ i = r • (Finsupp.single i (0:C) + _ • δ i)
    rw [ht, ht, Finsupp.single_zero, zero_add, zero_add, smul_smul, smul_eq_mul]

section

variable {B : Type u} [CommRing B] [Algebra k B]

/-- The map to the base change at an element. -/
def evalLin (b : B) :
    (M.toSemifree.basis →₀ MvPolynomial (Fin 1) k) →ₗ[k] (M.toSemifree.basis →₀ B) :=
  Finsupp.mapRange.linearMap (aeval fun _ : Fin 1 => b).toLinearMap

/-- It is the map `m ↦ 1 ⊗ m`. -/
theorem evalLin_eq (b : B) (u : M.toSemifree.basis →₀ MvPolynomial (Fin 1) k) :
    evalLin M b u = M.toSemifree.toBaseChange (coordHom b) u :=
  Finsupp.ext fun _ => rfl

/-- The differential of a base change is linear over the algebra. -/
theorem diffAt_smul (b r : B) (z : M.toSemifree.basis →₀ B) :
    diffAt M b (r • z) = r • diffAt M b z :=
  extendD_smul_ofAlgebra (fibreAt M b).differential r z

/-- The map to the base change is a chain map. -/
theorem diffAt_evalLin (b : B) (u : M.toSemifree.basis →₀ MvPolynomial (Fin 1) k) :
    diffAt M b (evalLin M b u) = evalLin M b (diff M u) := by
  rw [evalLin_eq, evalLin_eq]
  exact (M.toSemifree.toBaseChange_d (coordHom b) u).symm

variable [Algebra ℚ B]

/-- The Taylor series of the connection at `b`, displaced by `e`. -/
def transportGen (b e : B) :
    (M.toSemifree.basis →₀ MvPolynomial (Fin 1) k) →ₗ[k] (M.toSemifree.basis →₀ B) :=
  taylor (delLin M) e (evalLin M b)

variable {b e : B}

/-- The Taylor series is semilinear over the value at `b + e`. -/
theorem transportGen_smul (he : IsNilpotent e) (p : MvPolynomial (Fin 1) k)
    (u : M.toSemifree.basis →₀ MvPolynomial (Fin 1) k) :
    transportGen M b e (p • u) = aeval (fun _ : Fin 1 => b + e) p • transportGen M b e u := by
  let φ : Polynomial k →ₐ[k] MvPolynomial (Fin 1) k := Polynomial.aeval (X 0)
  let : Module (Polynomial k) (M.toSemifree.basis →₀ MvPolynomial (Fin 1) k) :=
    Module.compHom _ φ.toRingHom
  have : IsScalarTower k (Polynomial k) (M.toSemifree.basis →₀ MvPolynomial (Fin 1) k) :=
    ⟨fun c q v => by
      change φ (c • q) • v = c • (φ q • v)
      rw [map_smul, smul_assoc]⟩
  have hX : ∀ v : M.toSemifree.basis →₀ MvPolynomial (Fin 1) k,
      (Polynomial.X : Polynomial k) • v = (X 0 : MvPolynomial (Fin 1) k) • v := fun v => by
    change φ Polynomial.X • v = _
    rw [Polynomial.aeval_X]
  obtain ⟨q, rfl⟩ : ∃ q, φ q = p := by
    induction p using MvPolynomial.induction_on with
    | C c => exact ⟨Polynomial.C c, Polynomial.aeval_C _ _⟩
    | add p q hp hq =>
      obtain ⟨p', rfl⟩ := hp
      obtain ⟨q', rfl⟩ := hq
      exact ⟨p' + q', map_add φ p' q'⟩
    | mul_X p i hp =>
      obtain ⟨p', rfl⟩ := hp
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact ⟨p' * Polynomial.X, by rw [map_mul, Polynomial.aeval_X]⟩
  refine (taylor_smul (fun v => by rw [hX, hX]; exact delLin_X_smul M v) he (evalLin M b) b
    (fun v => ?_) q u).trans ?_
  · rw [hX, evalLin_eq, evalLin_eq]
    refine (M.toSemifree.toBaseChange_smul (coordHom b) (X 0) v).trans ?_
    rw [show (coordHom b).toAlgHom (X 0) = b from aeval_X _ _]
  · rw [← Polynomial.aeval_algHom_apply, aeval_X]
    rfl

/-- The Taylor series keeps the degree. -/
theorem transportGen_mem (he : IsNilpotent e) {n : ℤ}
    {u : M.toSemifree.basis →₀ MvPolynomial (Fin 1) k} (hu : u ∈ M.toSemifree.degSubgroup n) :
    transportGen M b e u ∈ (fibreAt M b).degSubgroup n := by
  obtain ⟨m, hm⟩ := he
  rw [transportGen, taylor_apply _ hm]
  refine sum_mem fun i _ => ?_
  rw [evalLin_eq, ← zero_add n]
  exact (fibreAt M b).toDGModule.smul_mem (CommDGAlgCat.mem_degreeZeroDeg_zero _)
    (M.toSemifree.toBaseChange_mem (coordHom b) (delLin_pow_mem M hu i))

/-- The Taylor series is a chain map. -/
theorem transportGen_d (he : IsNilpotent e)
    (u : M.toSemifree.basis →₀ MvPolynomial (Fin 1) k) :
    transportGen M b e (diff M u) =
      diffAt M b
        (transportGen M b e u) := by
  obtain ⟨m, hm⟩ := he
  rw [transportGen, taylor_apply _ hm, taylor_apply _ hm, _root_.map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [delLin_pow_d, diffAt_smul, diffAt_evalLin]

/-- No displacement gives the map to the base change. -/
theorem transportGen_zero : transportGen M b 0 = evalLin M b :=
  taylor_zero _ _

end

section

variable {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [Algebra ℚ B]

/-- The map of base changes along an algebra map, by the Taylor series on the generators. -/
def pushLin (f : A →ₐ[k] B) (b e : B) :
    (M.toSemifree.basis →₀ A) →ₗ[k] (M.toSemifree.basis →₀ B) :=
  Finsupp.lsum k fun i =>
    f.toLinearMap.smulRight (transportGen M b e (Finsupp.single i 1))

variable {f : A →ₐ[k] B} {b e : B}

theorem pushLin_single (i : M.toSemifree.basis) (c : A) :
    pushLin M f b e (Finsupp.single i c) = f c • transportGen M b e (Finsupp.single i 1) :=
  Finsupp.lsum_single _ _ _ _

/-- The map of base changes is semilinear. -/
theorem pushLin_smul (c : A) (x : M.toSemifree.basis →₀ A) :
    pushLin M f b e (c • x) = f c • pushLin M f b e x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  | single i a => rw [Finsupp.smul_single, smul_eq_mul, pushLin_single, pushLin_single, map_mul,
      mul_smul]

variable {a : A}

/-- On the module it is the Taylor series. -/
theorem pushLin_evalLin (he : IsNilpotent e) (hf : f a = b + e)
    (u : M.toSemifree.basis →₀ MvPolynomial (Fin 1) k) :
    pushLin M f b e (evalLin M a u) = transportGen M b e u := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single i p =>
    rw [← mul_one p, ← smul_eq_mul p, ← Finsupp.smul_single, transportGen_smul M he, evalLin,
      Finsupp.mapRange.linearMap_apply, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.mapRange_single, pushLin_single]
    refine congrArg (· • _) ?_
    show f (aeval (fun _ : Fin 1 => a) p) = _
    rw [← AlgHom.comp_apply, comp_aeval, hf]

/-- The map of base changes keeps the degree. -/
theorem pushLin_mem (he : IsNilpotent e) {n : ℤ} {x : M.toSemifree.basis →₀ A}
    (hx : x ∈ (fibreAt M a).degSubgroup n) :
    pushLin M f b e x ∈ (fibreAt M b).degSubgroup n := by
  rw [← x.sum_single, map_finsuppSum]
  refine sum_mem fun i hi => ?_
  show pushLin M f b e (Finsupp.single i (x i)) ∈ (fibreAt M b).degSubgroup n
  rw [pushLin_single]
  have hdeg : n - M.toSemifree.degree i = 0 := by
    by_contra h
    exact Finsupp.mem_support_iff.1 hi (CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg h (hx i))
  have hgen : Finsupp.single i (1 : MvPolynomial (Fin 1) k) ∈ M.toSemifree.degSubgroup n :=
    M.toSemifree.single_mem (CommDGAlgCat.mem_degreeZeroDeg_zero _) (by omega)
  rw [← zero_add n]
  exact (fibreAt M b).toDGModule.smul_mem (CommDGAlgCat.mem_degreeZeroDeg_zero _)
    (transportGen_mem M he hgen)

/-- The map of base changes is a chain map. -/
theorem pushLin_d (he : IsNilpotent e) (hf : f a = b + e) (x : M.toSemifree.basis →₀ A) :
    pushLin M f b e
        (diffAt M a x) =
      diffAt M b
        (pushLin M f b e x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp only [_root_.map_zero]
  | add x y hx hy => rw [_root_.map_add, map_add, map_add, hx, hy, _root_.map_add]
  | single i c =>
    have hgen : Finsupp.single i c = c • evalLin M a (Finsupp.single i 1) := by
      rw [evalLin, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single,
        Finsupp.smul_single, smul_eq_mul, AlgHom.toLinearMap_apply, map_one, mul_one]
    rw [hgen, diffAt_smul, pushLin_smul, pushLin_smul, pushLin_evalLin M he hf, diffAt_smul,
      ← transportGen_d M he, diffAt_evalLin, pushLin_evalLin M he hf]

/-- **Transports compose.** -/
theorem pushLin_transportGen {C : Type u} [CommRing C] [Algebra k C] [Algebra ℚ C]
    {g : B →ₐ[k] C} {c e' : C} (he : IsNilpotent e) (he' : IsNilpotent e') (hg : g b = c + e')
    (u : M.toSemifree.basis →₀ MvPolynomial (Fin 1) k) :
    pushLin M g c e' (transportGen M b e u) = transportGen M c (e' + g e) u := by
  obtain ⟨n, hn⟩ := he
  have hn' : g e ^ n = 0 := by rw [← map_pow, hn, map_zero]
  rw [transportGen, taylor_apply _ hn, map_sum]
  refine Eq.trans ?_ (LinearMap.congr_fun (taylor_taylor (delLin M) he'
    (⟨n, hn'⟩ : IsNilpotent (g e)) (evalLin M c)) u)
  rw [taylor_apply _ hn']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pushLin_smul, pushLin_evalLin M he' hg]
  exact congrArg (· • transportGen M c e' _) (map_dividedPow g.toRingHom e i)

end

end DerivedGeometry.DeRhamLine

end
