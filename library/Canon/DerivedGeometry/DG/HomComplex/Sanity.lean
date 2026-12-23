import Canon.DerivedGeometry.DG.GroundAlgebra
import Canon.DerivedGeometry.DG.HomComplex
import Canon.Lemmas.DerivedGeometry.DGExamples.OddGenerator

/-!
# Tests of the complex of maps of dg modules

* Maps of degree `n` out of the free module on one generator are the elements of degree `n` of the
  target, with the differential of maps becoming that of the target.  So their homology classes
  vanish exactly on boundaries, and composites are computed at one (`homClass_eq_homComp_iff`).
* In a commutative dg algebra multiplication by an element is a map of its degree whose
  differential is multiplication by the differential of the element, and the classes of two
  multiplications compose to that of the product (`homComp_mulClass`).
* A homotopy equivalence is bijective on classes of maps (`homComp_bijective`).  Over `ℚ[ε]` with
  `|ε| = 1` and `dε = 1` the identity of the free module is homotopic to zero (`homId_oddDual`).
-/

namespace DerivedGeometry.HomComplexSanity

open CategoryTheory DirectSum DGModule

variable {k : Type} [CommRing k] {A : DGAlgCat.{0} k} {N P Q : DGModule A}

/-- A map of degree `n` out of the free module is the value at one, up to the Koszul sign. -/
theorem apply_eq_smul_apply_one {n e : ℤ} {f : (DGModule.self A).carrier →+ N.carrier}
    (hf : f ∈ gradedHom (DGModule.self A) N n) {a : A.carrier} (ha : a ∈ A.deg e) :
    f a = ((n * e).negOnePow : ℤ) • (a • f (1 : A.carrier)) := by
  have h := hf.2 ha (1 : A.carrier)
  exact (congrArg f (show a = (a • (1 : A.carrier) : A.carrier) from (mul_one a).symm)).trans h

/-- The value at one of a map of degree `n` has degree `n`. -/
theorem apply_one_mem {n : ℤ} {f : (DGModule.self A).carrier →+ N.carrier}
    (hf : f ∈ gradedHom (DGModule.self A) N n) : f (1 : A.carrier) ∈ N.deg n := by
  simpa using hf.1 (x := (1 : A.carrier)) (show (1 : A.carrier) ∈ (DGModule.self A).deg 0 from
    SetLike.one_mem_graded A.deg)

/-- Maps out of the free module are determined by their value at one. -/
theorem hom_ext {n : ℤ} {f g : (DGModule.self A).carrier →+ N.carrier}
    (hf : f ∈ gradedHom (DGModule.self A) N n) (hg : g ∈ gradedHom (DGModule.self A) N n)
    (h : f (1 : A.carrier) = g (1 : A.carrier)) : f = g := by
  refine AddMonoidHom.ext fun (x : A.carrier) => ?_
  induction x using DirectSum.Decomposition.inductionOn A.deg with
  | zero => exact (map_zero f).trans (map_zero g).symm
  | add x y hx hy =>
    exact (map_add f x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add g x y).symm)
  | @homogeneous e x => rw [apply_eq_smul_apply_one hf x.2, apply_eq_smul_apply_one hg x.2, h]

/-- Multiplication of a component of degree `e` by `(-1)^(n e)`. -/
noncomputable def signTwist (n : ℤ) : A.carrier →ₗ[k] A.carrier :=
  (DirectSum.toModule k ℤ _ fun e => ((n * e).negOnePow : ℤ) • (A.deg e).subtype) ∘ₗ
    (decomposeLinearEquiv A.deg).toLinearMap

theorem signTwist_apply (n : ℤ) {e : ℤ} {a : A.carrier} (ha : a ∈ A.deg e) :
    signTwist n a = ((n * e).negOnePow : ℤ) • a := by
  have h : decomposeLinearEquiv A.deg a = lof k ℤ _ e ⟨a, ha⟩ :=
    decomposeLinearEquiv_apply_coe _ e ⟨a, ha⟩
  simp [signTwist, h]

/-- Every element of degree `n` is the value at one of a map of degree `n`. -/
theorem exists_gradedHom {n : ℤ} {y : N.carrier} (hy : y ∈ N.deg n) :
    ∃ f ∈ gradedHom (DGModule.self A) N n, f (1 : A.carrier) = y := by
  refine ⟨AddMonoidHom.mk' (fun a : A.carrier => signTwist n a • y) fun a b =>
    (congrArg (· • y) (map_add (signTwist n) a b)).trans (add_smul _ _ y),
    ⟨fun {m} {x : A.carrier} (hx : x ∈ A.deg m) => ?_, fun {e a} ha (x : A.carrier) => ?_⟩, ?_⟩
  · show signTwist n x • y ∈ _
    rw [signTwist_apply n hx, smul_assoc]
    exact zsmul_mem (N.smul_mem hx hy) _
  · change signTwist n (a * x) • y = _ • (a • signTwist n x • y)
    induction (x : A.carrier) using DirectSum.Decomposition.inductionOn A.deg with
    | zero => simp
    | add x z hx hz => simp [mul_add, add_smul, hx, hz, smul_add]
    | @homogeneous m x =>
      rw [signTwist_apply n (SetLike.GradedMul.mul_mem ha x.2), signTwist_apply n x.2, ← mul_smul,
        mul_smul_comm, mul_add, Int.negOnePow_add, Units.val_mul, mul_smul, ← smul_assoc]
      simp only [smul_assoc]
  · refine (congrArg (· • y) (signTwist_apply n (SetLike.one_mem_graded A.deg))).trans ?_
    simp

/-- The differential of a map out of the free module has, at one, the differential of the value
at one. -/
theorem homD_apply_one (n : ℤ) (f : (DGModule.self A).carrier →+ N.carrier) :
    homD (DGModule.self A) N n f (1 : A.carrier) = N.d (f (1 : A.carrier)) := by
  have h : A.d 1 = 0 := by
    have h := A.d_mul (1 : A.carrier) (SetLike.one_mem_graded A.deg)
    simpa using h
  show N.d (f (1 : A.carrier)) - (n.negOnePow : ℤ) • f (A.d 1 : A.carrier) = _
  rw [show f (A.d 1 : A.carrier) = 0 from (congrArg f h).trans (map_zero f), smul_zero, sub_zero]

/-- A class of maps out of the free module vanishes exactly when its value at one is a
boundary. -/
theorem homClass_eq_zero_iff_boundary {n : ℤ} (f : homCycles (DGModule.self A) N n) :
    homClass f = 0 ↔ ∃ z ∈ N.deg (n + 1), N.d z = f.1 (1 : A.carrier) := by
  rw [homClass_eq_zero_iff]
  refine ⟨fun ⟨g, hg, h⟩ => ⟨_, apply_one_mem hg, by rw [← h, homD_apply_one]⟩,
    fun ⟨z, hz, h⟩ => ?_⟩
  obtain ⟨g, hg, rfl⟩ := exists_gradedHom hz
  refine ⟨g, hg, hom_ext (n := n) ?_ f.2.1 (by rw [homD_apply_one, h])⟩
  simpa using homD_mem _ _ hg

/-- Two classes of maps out of the free module agree exactly when their values at one differ by
a boundary. -/
theorem homClass_eq_iff_boundary {n : ℤ} (f g : homCycles (DGModule.self A) N n) :
    homClass f = homClass g ↔
      ∃ z ∈ N.deg (n + 1), N.d z = f.1 (1 : A.carrier) - g.1 (1 : A.carrier) := by
  rw [← sub_eq_zero]
  exact homClass_eq_zero_iff_boundary (f - g)

/-- Every cycle of degree `n` is the value at one of a class of maps out of the free module. -/
theorem exists_homCycle {n : ℤ} {y : N.carrier} (hy : y ∈ N.deg n) (hd : N.d y = 0) :
    ∃ f : homCycles (DGModule.self A) N n, f.1 (1 : A.carrier) = y := by
  obtain ⟨f, hf, rfl⟩ := exists_gradedHom hy
  exact ⟨⟨f, hf, hom_ext (homD_mem _ _ hf) (zero_mem _) ((homD_apply_one n f).trans hd)⟩, rfl⟩

/-- In a commutative dg algebra multiplication by an element of degree `n` is a map of degree
`n`, with the sign `(-1)^(n e)` past an element of degree `e`. -/
theorem mulLeft_mem {R : CommDGAlgCat.{0} k} {n : ℤ} {c : R.obj.carrier} (hc : c ∈ R.obj.deg n) :
    AddMonoidHom.mulLeft c ∈ gradedHom (DGModule.self R.obj) (DGModule.self R.obj) n := by
  refine ⟨fun {m} {x : R.obj.carrier} hx => ?_, fun {e a} ha (x : R.obj.carrier) => ?_⟩
  · show c * x ∈ R.obj.deg (m + n)
    rw [add_comm]
    exact SetLike.GradedMul.mul_mem hc hx
  · show c * (a * x) = _ • (a * (c * x))
    rw [← mul_assoc, R.property hc ha, smul_mul_assoc, mul_assoc]
    rfl

/-- The differential of multiplication by `c` is multiplication by `dc`. -/
theorem homD_mulLeft {R : CommDGAlgCat.{0} k} {n : ℤ} {c : R.obj.carrier}
    (hc : c ∈ R.obj.deg n) :
    homD (DGModule.self R.obj) (DGModule.self R.obj) n (AddMonoidHom.mulLeft c) =
      AddMonoidHom.mulLeft (R.obj.d c) := by
  refine AddMonoidHom.ext fun (x : R.obj.carrier) => ?_
  show R.obj.d (c * x) - (n.negOnePow : ℤ) • (c * R.obj.d x) = R.obj.d c * x
  rw [R.obj.d_mul x hc, add_sub_cancel_right]

/-- The differential of a map is a cycle. -/
theorem homD_mem_homCycles {n : ℤ} {f : N.carrier →+ P.carrier} (hf : f ∈ gradedHom N P (n + 1)) :
    homD N P (n + 1) f ∈ homCycles N P n :=
  homBoundaries_le_homCycles n ⟨f, hf, rfl⟩

/-- A map out of the free module represents the composite of two classes exactly when its value at
one is the composite value, up to a boundary. -/
theorem homClass_eq_homComp_iff {m n : ℤ} (g : homCycles N P m)
    (f : homCycles (DGModule.self A) N n) (h : homCycles (DGModule.self A) P (n + m)) :
    homClass h = homComp rfl (homClass g) (homClass f) ↔
      ∃ z ∈ P.deg (n + m + 1), P.d z = h.1 (1 : A.carrier) - g.1 (f.1 (1 : A.carrier)) :=
  homClass_eq_iff_boundary h _

/-- The class of multiplication by a cycle of degree `n`. -/
def mulClass {R : CommDGAlgCat.{0} k} {n : ℤ} {c : R.obj.carrier} (hc : c ∈ R.obj.deg n)
    (hd : R.obj.d c = 0) : homHomology (DGModule.self R.obj) (DGModule.self R.obj) n :=
  homClass ⟨AddMonoidHom.mulLeft c, mulLeft_mem hc, (homD_mulLeft hc).trans
    (AddMonoidHom.ext fun x : R.obj.carrier => (congrArg (· * x) hd).trans (zero_mul x))⟩

/-- Multiplications by cycles compose to multiplication by the product. -/
theorem homComp_mulClass {R : CommDGAlgCat.{0} k} {m n : ℤ} {b c : R.obj.carrier}
    (hb : b ∈ R.obj.deg m) (hb0 : R.obj.d b = 0) (hc : c ∈ R.obj.deg n) (hc0 : R.obj.d c = 0) :
    homComp (add_comm n m) (mulClass hb hb0) (mulClass hc hc0) =
      mulClass (SetLike.GradedMul.mul_mem hb hc) (by
        rw [R.obj.d_mul c hb, hb0, hc0, zero_mul, mul_zero, smul_zero, add_zero]) :=
  congrArg homClass (Subtype.ext (AddMonoidHom.ext fun x : R.obj.carrier => (mul_assoc b c x).symm))

/-- The class of multiplication by a cycle vanishes exactly when the cycle is a boundary. -/
theorem mulClass_eq_zero_iff {R : CommDGAlgCat.{0} k} {n : ℤ} {c : R.obj.carrier}
    (hc : c ∈ R.obj.deg n) (hd : R.obj.d c = 0) :
    mulClass hc hd = 0 ↔ ∃ z ∈ R.obj.deg (n + 1), R.obj.d z = c :=
  (homClass_eq_zero_iff_boundary _).trans (exists_congr fun z => and_congr_right fun _ =>
    iff_of_eq (congrArg (R.obj.d z = ·) (mul_one c)))

/-- Composition on homology is associative. -/
theorem homComp_assoc {M : DGModule A} {l m n : ℤ} (h : homHomology P Q n)
    (g : homHomology N P m) (f : homHomology M N l) :
    homComp (show l + m + n = l + m + n from rfl) h (homComp rfl g f) =
      homComp (show l + (m + n) = l + m + n by ring) (homComp rfl h g) f := by
  induction h using QuotientAddGroup.induction_on with
  | H h => induction g using QuotientAddGroup.induction_on with
    | H g => induction f using QuotientAddGroup.induction_on with
      | H f => rfl

/-- The class of the identity is a unit for composition on both sides. -/
theorem homComp_homId {M : DGModule A} {n : ℤ} (f : homHomology M N n) :
    homComp (add_zero n) (homId N) f = f ∧ homComp (zero_add n) f (homId M) = f := by
  induction f using QuotientAddGroup.induction_on with
  | H f => exact ⟨rfl, rfl⟩

/-- A class followed by another class and then by its inverse is itself. -/
theorem homComp_cancel {M : DGModule A} {u : homHomology N P 0} {v : homHomology P N 0}
    (h : homComp (add_zero 0) v u = homId N) {n : ℤ} (f : homHomology M N n) :
    homComp (add_zero n) v (homComp (add_zero n) u f) = f := by
  refine Eq.trans ?_ ((congrArg (homComp (add_zero n) · f) h).trans (homComp_homId f).1)
  induction u using QuotientAddGroup.induction_on with
  | H u => induction v using QuotientAddGroup.induction_on with
    | H v => induction f using QuotientAddGroup.induction_on with
      | H f => rfl

/-- Composition with a homotopy equivalence is bijective on classes of maps. -/
theorem homComp_bijective {u : homHomology N P 0} {v : homHomology P N 0}
    (huv : homComp (add_zero 0) u v = homId P) (hvu : homComp (add_zero 0) v u = homId N)
    (M : DGModule A) (n : ℤ) :
    Function.Bijective (homComp (add_zero n) u : homHomology M N n → homHomology M P n) :=
  Function.bijective_iff_has_inverse.2
    ⟨homComp (add_zero n) v, homComp_cancel hvu, homComp_cancel huv⟩

/-- Over the dual numbers with `dε = 1` the identity of the free module is a boundary. -/
theorem homId_oddDual : homId (DGModule.self DGExamples.oddDual.obj) = 0 :=
  (homClass_eq_zero_iff_boundary _).2
    ⟨DGExamples.oddEps, DGExamples.oddEps_mem, DGExamples.d_oddEps⟩

/-- The endomorphism classes of the ground ring: the identity is not zero, and there is none
outside degree zero. -/
theorem homHomology_ground (k : Type) [CommRing k] [Nontrivial k] {n : ℤ} (hn : n ≠ 0)
    (f : homHomology (DGModule.self (groundAlgebra k).obj)
      (DGModule.self (groundAlgebra k).obj) n) :
    homId (DGModule.self (groundAlgebra k).obj) ≠ 0 ∧ f = 0 := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨z, -, hz⟩ := (homClass_eq_zero_iff_boundary _).1 h
    exact one_ne_zero (α := k) (hz.symm.trans rfl)
  · induction f using QuotientAddGroup.induction_on with
    | H f =>
      refine (homClass_eq_zero_iff_boundary f).2 ⟨(0 : k), zero_mem _, ?_⟩
      exact (eq_zero_of_mem_groundDeg k hn (apply_one_mem f.2.1)).symm

end DerivedGeometry.HomComplexSanity
