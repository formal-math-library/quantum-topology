import Canon.DerivedGeometry.DG.DegreeZeroAlgebra
import Canon.DerivedGeometry.DG.HomologyModule
import Canon.DerivedGeometry.DG.RestrictScalars
import Canon.Lemmas.DerivedGeometry.DGExamples.DoublePoint
import Canon.Lemmas.DerivedGeometry.DGExamples.OddGenerator
import Canon.Lemmas.DerivedGeometry.DGModule.Multiplication
import Canon.Lemmas.DerivedGeometry.DGModule.UnitMaps

/-!
# Tests of the action of homology in degree zero

* A class of degree zero multiplies representatives, `H₀(R)` is free on the class of one in its own
  homology and embeds in the classes of endomorphisms of the free module.
* The action of `H₀(R)` on the homology of all modules is the only natural one that multiplies the
  generators of free modules, and every other natural one is its restriction along an endomorphism
  of the ring.
* Maps of dg modules, evaluation at a cycle and composition are linear, and maps of degree `n` out
  of the free module are `Hₙ` of the target, as a module.
* Over the polynomials the variable kills the homology of the skyscraper and not that of the free
  module, and over an algebra in which one is a boundary every module is acyclic.
* The complex of multiplication by a cycle `a` has the homology `H₀(R)/a` in degree zero, and its
  self-maps of degree `-1` are `H₀(R)/a` too. In the semifree model of `ℚ[x]/(x²)`, where `x²` is a
  boundary, `x²` acts as zero and `x` does not.
-/

namespace DerivedGeometry.HomologyModuleSanity

universe u

open CategoryTheory DGModule

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} {M N P : DGModule R.obj}

/-- A cycle of degree zero times a cycle is a cycle. -/
theorem smul_mem_cycles (a : CommDGAlgCat.zeroCycles R) {n : ℤ} (x : N.cycles n) :
    a.1 • x.1 ∈ N.cycles n :=
  ⟨by simpa using N.smul_mem a.2.1 x.2.1, by
    show N.d (a.1 • x.1) = 0
    simp [N.d_smul x.1 a.2.1, a.2.2, show N.d x.1 = 0 from x.2.2]⟩

/-- Every class of degree zero has a cycle. -/
theorem exists_toZeroHomology (c : CommDGAlgCat.zeroHomology R) :
    ∃ a, CommDGAlgCat.toZeroHomology R a = c :=
  Ideal.Quotient.mk_surjective c

/-- A class of degree zero is zero exactly on boundaries. -/
theorem toZeroHomology_eq_zero_iff (a : CommDGAlgCat.zeroCycles R) :
    CommDGAlgCat.toZeroHomology R a = 0 ↔ ∃ y ∈ R.obj.deg 1, R.obj.d y = a.1 :=
  Ideal.Quotient.eq_zero_iff_mem

/-- A class acts on a class through representatives. -/
theorem toZeroHomology_smul_mk (a : CommDGAlgCat.zeroCycles R) {n : ℤ} (x : N.cycles n) :
    CommDGAlgCat.toZeroHomology R a • (QuotientAddGroup.mk x : N.homology n) =
      QuotientAddGroup.mk (⟨a.1 • x.1, smul_mem_cycles a x⟩ : N.cycles n) :=
  rfl

variable (R) in
/-- The class of one. -/
noncomputable def oneClass : (DGModule.self R.obj).homology 0 :=
  QuotientAddGroup.mk (⟨(1 : R.obj.carrier), SetLike.one_mem_graded R.obj.deg,
    DGAlgCat.d_unit R.obj⟩ : (DGModule.self R.obj).cycles 0)

/-- Only zero kills the class of one. -/
theorem eq_zero_of_smul_oneClass (c : CommDGAlgCat.zeroHomology R) (h : c • oneClass R = 0) :
    c = 0 := by
  obtain ⟨a, rfl⟩ := exists_toZeroHomology c
  rw [oneClass, toZeroHomology_smul_mk, QuotientAddGroup.eq_zero_iff,
    AddSubgroup.mem_addSubgroupOf] at h
  obtain ⟨(y : R.obj.carrier), hy, e⟩ := AddSubgroup.mem_map.1 h
  refine (toZeroHomology_eq_zero_iff a).2 ⟨y, ?_, ?_⟩
  · exact (show (0 : ℤ) + 1 = 1 from rfl) ▸ hy
  · exact (show R.obj.d y = a.1 * 1 from e).trans (mul_one _)

/-- The homology of the free module in degree zero is free over `H₀` on the class of one. -/
theorem smul_oneClass_bijective :
    Function.Bijective fun c : CommDGAlgCat.zeroHomology R => c • oneClass R := by
  refine ⟨fun c c' h => ?_, fun z => ?_⟩
  · refine sub_eq_zero.1 (eq_zero_of_smul_oneClass _ ?_)
    rw [sub_smul, sub_eq_zero]
    exact h
  · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    refine ⟨CommDGAlgCat.toZeroHomology R ⟨x.1, x.2.1, x.2.2⟩, ?_⟩
    exact (toZeroHomology_smul_mk (N := DGModule.self R.obj) _ _).trans
      (congrArg QuotientAddGroup.mk (Subtype.ext (mul_one (M := R.obj.carrier) x.1)))

variable (R) in
/-- The free module on one generator of degree `n`. -/
noncomputable abbrev freeOne (n : ℤ) : SemifreeModule R.obj :=
  SemifreeModule.free R.obj fun _ : PUnit.{u + 1} => n

variable (R) in
/-- The class of its generator. -/
noncomputable def genClass (n : ℤ) : (freeOne R n).toDGModule.homology n :=
  QuotientAddGroup.mk (⟨((freeOne R n).gen PUnit.unit).val, (freeOne R n).gen_mem PUnit.unit,
    (freeOne R n).d_gen PUnit.unit⟩ : (freeOne R n).toDGModule.cycles n)

/-- Every class is the image of the class of the generator. -/
theorem exists_map_genClass {n : ℤ} (z : N.homology n) :
    ∃ g : (freeOne R n).toDGModule ⟶ N, homologyMapDegree g n (genClass R n) = z := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  have hv : ∀ i, x.1 ∈ N.deg ((freeOne R n).degree i) := fun _ => x.2.1
  have hd : ∀ i, N.d x.1 = (freeOne R n).extend N (fun _ => x.1) ((freeOne R n).differential i) :=
    fun _ => x.2.2.trans (map_zero _).symm
  exact ⟨(freeOne R n).lift _ hv hd,
    congrArg QuotientAddGroup.mk (Subtype.ext ((freeOne R n).lift_gen _ hv hd PUnit.unit))⟩

/-- The differential of the free module on one generator is that of the coefficient. -/
theorem d_freeOne {n : ℤ} (b : R.obj.carrier) :
    (freeOne R n).toDGModule.d (Finsupp.single PUnit.unit b : PUnit.{u + 1} →₀ R.obj.carrier) =
      (Finsupp.single PUnit.unit (R.obj.d b) : PUnit.{u + 1} →₀ R.obj.carrier) := by
  change SemifreeModule.extendD R.obj (fun _ => 0) (Finsupp.single PUnit.unit b) = _
  rw [SemifreeModule.extendD_single, smul_zero, add_zero]

/-- The homology in degree `n` of the free module on a generator of that degree is free over
`H₀(R)` on the class of the generator. -/
theorem smul_genClass_bijective (n : ℤ) :
    Function.Bijective fun c : R.zeroHomology => c • genClass R n := by
  constructor
  · intro c c' h
    obtain ⟨a, ha⟩ := exists_toZeroHomology (c - c')
    have h0 : R.toZeroHomology a • genClass R n = 0 := by
      rw [ha, sub_smul, sub_eq_zero]
      exact h
    obtain ⟨(y : PUnit.{u + 1} →₀ R.obj.carrier), hy, e⟩ :=
      (mk_eq_zero_iff (M := (freeOne R n).toDGModule) _).1 h0
    have hy' : y PUnit.unit ∈ R.obj.deg (n + 1 - n) := hy PUnit.unit
    have e' : (Finsupp.single PUnit.unit (R.obj.d (y PUnit.unit)) :
        PUnit.{u + 1} →₀ R.obj.carrier) = a.1 • Finsupp.single PUnit.unit 1 := by
      rw [← d_freeOne (n := n), ← y.unique_single]
      exact e
    rw [Finsupp.smul_single, smul_eq_mul, mul_one] at e'
    refine sub_eq_zero.1 (ha.symm.trans ((toZeroHomology_eq_zero_iff a).2
      ⟨_, ?_, Finsupp.single_injective _ e'⟩))
    rwa [add_sub_cancel_left] at hy'
  · intro z
    obtain ⟨⟨(x : PUnit.{u + 1} →₀ R.obj.carrier), hx, hd⟩, rfl⟩ := QuotientAddGroup.mk_surjective z
    have hx' : x PUnit.unit ∈ R.obj.deg (n - n) := hx PUnit.unit
    rw [sub_self] at hx'
    have hd' : (Finsupp.single PUnit.unit (R.obj.d (x PUnit.unit)) :
        PUnit.{u + 1} →₀ R.obj.carrier) = 0 := by
      rw [← d_freeOne (n := n), ← x.unique_single]
      exact hd
    refine ⟨R.toZeroHomology ⟨_, hx', Finsupp.single_eq_zero.1 hd'⟩,
      congrArg QuotientAddGroup.mk (Subtype.ext ?_)⟩
    change x PUnit.unit • (Finsupp.single PUnit.unit 1 : PUnit.{u + 1} →₀ R.obj.carrier) = x
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    exact x.unique_single.symm

/-- The action is the only one that is natural in the module and multiplies the generators of the
free modules. -/
theorem eq_smul_of_natural {n : ℤ}
    (act : ∀ N : DGModule R.obj, R.zeroHomology → N.homology n → N.homology n)
    (hmap : ∀ {M N : DGModule R.obj} (g : M ⟶ N) (c : R.zeroHomology) (z : M.homology n),
      homologyMapDegree g n (act M c z) = act N c (homologyMapDegree g n z))
    (hgen : ∀ c : R.zeroHomology, act _ c (genClass R n) = c • genClass R n)
    (c : R.zeroHomology) (z : N.homology n) : act N c z = c • z := by
  obtain ⟨g, rfl⟩ := exists_map_genClass z
  rw [← hmap, hgen, map_smul]

/-- Every action of the ring `H₀(R)` on homology that is natural in the module is the given one
restricted along an endomorphism of the ring. -/
theorem exists_endomorphism_of_natural {n : ℤ}
    (act : ∀ N : DGModule R.obj, R.zeroHomology →+* AddMonoid.End (N.homology n))
    (hmap : ∀ {M N : DGModule R.obj} (g : M ⟶ N) (c : R.zeroHomology) (z : M.homology n),
      homologyMapDegree g n (act M c z) = act N c (homologyMapDegree g n z)) :
    ∃ σ : R.zeroHomology →+* R.zeroHomology,
      ∀ (N : DGModule R.obj) (c : R.zeroHomology) (z : N.homology n), act N c z = σ c • z := by
  let e := Equiv.ofBijective _ (smul_genClass_bijective (R := R) n)
  let σ (c : R.zeroHomology) : R.zeroHomology := e.symm (act _ c (genClass R n))
  have hσ (N : DGModule R.obj) (c : R.zeroHomology) (z : N.homology n) : act N c z = σ c • z := by
    obtain ⟨g, rfl⟩ := exists_map_genClass z
    rw [← hmap, ← map_smul]
    exact congrArg _ (e.apply_symm_apply _).symm
  have ext {c c' : R.zeroHomology} (h : c • genClass R n = c' • genClass R n) : c = c' :=
    (smul_genClass_bijective n).1 h
  exact ⟨{ toFun := σ
           map_one' := ext (by rw [← hσ, map_one, one_smul]; rfl)
           map_zero' := ext (by rw [← hσ, map_zero]; exact (zero_smul _ _).symm)
           map_mul' := fun c c' => ext (by rw [← hσ, map_mul, mul_smul, ← hσ, ← hσ]; rfl)
           map_add' := fun c c' => ext (by rw [← hσ, map_add, add_smul, ← hσ, ← hσ]; rfl) }, hσ⟩

/-- The value of a closed map at a cycle is a cycle. -/
theorem apply_mem_cycles {n m : ℤ} (f : homCycles M N n) (x : M.cycles m) :
    f.1 x.1 ∈ N.cycles (m + n) := by
  refine ⟨f.2.1.1 x.2.1, ?_⟩
  have h : homD M N n f.1 x.1 = 0 := by rw [show homD M N n f.1 = 0 from f.2.2]; rfl
  simpa [show M.d x.1 = 0 from x.2.2] using h

/-- Evaluation at a cycle carries the action on classes of maps to the action on homology: any
representative of `c • [f]` has at a cycle the value `c • [f x]`. -/
theorem smul_apply (c : CommDGAlgCat.zeroHomology R) {n m : ℤ} (f g : homCycles M N n)
    (h : homClass g = c • homClass f) (x : M.cycles m) :
    (QuotientAddGroup.mk (⟨g.1 x.1, apply_mem_cycles g x⟩ : N.cycles (m + n)) :
        N.homology (m + n)) =
      c • QuotientAddGroup.mk (⟨f.1 x.1, apply_mem_cycles f x⟩ : N.cycles (m + n)) := by
  obtain ⟨a, rfl⟩ := exists_toZeroHomology c
  rw [mk_smul_homClass, homClass, homClass, QuotientAddGroup.eq,
    AddSubgroup.mem_addSubgroupOf] at h
  obtain ⟨t, ht, e⟩ := AddSubgroup.mem_map.1 h
  refine QuotientAddGroup.eq.2 (AddSubgroup.mem_map.2 ⟨t x.1, ?_, ?_⟩)
  · rw [add_assoc]
    exact ht.1 x.2.1
  · have ex := DFunLike.congr_fun e x.1
    rw [homD_apply, show M.d x.1 = 0 from x.2.2, map_zero, smul_zero, sub_zero] at ex
    exact ex

/-- The map on homology induced by a map of dg modules is linear. -/
theorem homologyMapDegree_smul (c : R.zeroHomology) (g : M ⟶ N) (n : ℤ) (z : M.homology n) :
    homologyMapDegree g n (c • z) = c • homologyMapDegree g n z := by
  obtain ⟨a, rfl⟩ := exists_toZeroHomology c
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  exact congrArg QuotientAddGroup.mk (Subtype.ext (g.toLinearMap.map_smul a.1 x.1))

/-- Composition is linear in both arguments. -/
theorem homComp_smul (c : CommDGAlgCat.zeroHomology R) {l m n : ℤ} (h : n + m = l)
    (g : homHomology N P m) (f : homHomology M N n) :
    homComp h (c • g) f = c • homComp h g f ∧ homComp h g (c • f) = c • homComp h g f := by
  obtain ⟨a, rfl⟩ := exists_toZeroHomology c
  induction g using QuotientAddGroup.induction_on with
  | H g => induction f using QuotientAddGroup.induction_on with
    | H f =>
      refine ⟨rfl, congrArg homClass (Subtype.ext (AddMonoidHom.ext fun x => ?_))⟩
      show g.1 (a.1 • f.1 x) = a.1 • g.1 (f.1 x)
      rw [g.2.1.2 a.2.1, mul_zero, Int.negOnePow_zero, Units.val_one, one_smul]

/-- `H₀(R)` embeds in the classes of endomorphisms of the free module. -/
theorem smul_homId_eq_zero (c : CommDGAlgCat.zeroHomology R)
    (h : c • homId (DGModule.self R.obj) = 0) : c = 0 := by
  obtain ⟨a, rfl⟩ := exists_toZeroHomology c
  rw [homId, mk_smul_homClass, homClass_eq_zero_iff] at h
  obtain ⟨t, ht, e⟩ := h
  refine (toZeroHomology_eq_zero_iff a).2 ⟨t (1 : R.obj.carrier), ?_, ?_⟩
  · have h1 := ht.1 (x := (1 : R.obj.carrier)) (SetLike.one_mem_graded R.obj.deg)
    rwa [zero_add, zero_add] at h1
  · have e1 := DFunLike.congr_fun e (1 : R.obj.carrier)
    have e2 : R.obj.d (show R.obj.carrier from t (1 : R.obj.carrier)) -
        ((((0 : ℤ) + 1).negOnePow : ℤˣ) : ℤ) • (show R.obj.carrier from
          t (R.obj.d (1 : R.obj.carrier))) = a.1 * 1 := e1
    rw [DGAlgCat.d_unit, mul_one] at e2
    refine Eq.trans ?_ e2
    rw [show t (0 : R.obj.carrier) = (0 : R.obj.carrier) from map_zero t, smul_zero, sub_zero]

/-- The classes of maps of degree `n` from the free module on one generator to `N` are the homology
of `N` in degree `n`, as a module over `H₀(R)`. -/
theorem homHomology_unit (N : DGModule R.obj) (n : ℤ) :
    ∃ e : homHomology (SemifreeModule.unit R.obj).toDGModule N n ≃ₗ[R.zeroHomology] N.homology n,
      ∀ f x, x.1 = f.1 ((SemifreeModule.unit R.obj).gen PUnit.unit).val →
        e (homClass f) = QuotientAddGroup.mk x := by
  obtain ⟨e, he⟩ := exists_homHomology_unit_equiv N n
  refine ⟨e, fun f x hx => (he f).trans ?_⟩
  exact congrArg QuotientAddGroup.mk (Subtype.ext hx.symm)

/-- The complex of multiplication by a cycle `a` of degree zero of a connective algebra has the
quotient of `H₀(R)` by the class of `a` as its homology in degree zero. -/
theorem homology_multiplication (hR : ∀ n : ℤ, n < 0 → ∀ x ∈ R.obj.deg n, x = 0)
    (a : R.zeroCycles) :
    Nonempty ((Multiplication.complex a).toDGModule.homology 0 ≃ₗ[R.zeroHomology]
      R.zeroHomology ⧸ Ideal.span {R.toZeroHomology a}) :=
  let ⟨e, _⟩ := Multiplication.exists_homology_equiv hR (a := a)
  ⟨e⟩

/-- The classes of maps of degree `-1` from the complex of multiplication by `a` to itself, which
are the self-extensions of the quotient by `a`, are the quotient of `H₀(R)` by the class of `a`. -/
theorem homHomology_multiplication (hR : ∀ n : ℤ, n < 0 → ∀ x ∈ R.obj.deg n, x = 0)
    (a : R.zeroCycles) :
    Nonempty (homHomology (Multiplication.complex a).toDGModule
        (Multiplication.complex a).toDGModule (-1) ≃ₗ[R.zeroHomology]
      R.zeroHomology ⧸ Ideal.span {R.toZeroHomology a}) :=
  let ⟨e, _⟩ := Multiplication.exists_homHomology_equiv hR (a := a)
  ⟨e⟩

/-- In the semifree model of the double point `x²` is a boundary: it acts as zero on the homology of
every module, and `x` does not. -/
theorem smul_doublePoint :
    (∀ (N : DGModule (Koszul.algebra DGExamples.doublePoint).obj) (n : ℤ) (z : N.homology n),
      Presentation.classMap (Koszul.coordinate DGExamples.doublePoint) (MvPolynomial.X 0 ^ 2) • z =
        0) ∧
    Presentation.classMap (Koszul.coordinate DGExamples.doublePoint) (MvPolynomial.X 0) •
      oneClass (Koszul.algebra DGExamples.doublePoint) ≠ 0 := by
  have hker := DGExamples.classMap_doublePoint.2
  refine ⟨fun N n z => ?_, fun h => ?_⟩
  · have h : Presentation.classMap (Koszul.coordinate DGExamples.doublePoint)
        (MvPolynomial.X 0 ^ 2) = 0 :=
      RingHom.mem_ker.1 (hker ▸ Ideal.subset_span rfl)
    exact (congrArg (· • z) h).trans (zero_smul _ z)
  · have h1 : MvPolynomial.X 0 ∈ Ideal.span {(MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 1) ℚ)} :=
      hker ▸ RingHom.mem_ker.2 (eq_zero_of_smul_oneClass _ h)
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.1 h1
    simpa using congrArg (fun p => MvPolynomial.constantCoeff (MvPolynomial.pderiv 0 p)) hq

/-- If one is a boundary every dg module is acyclic. -/
theorem homology_eq_zero {y : R.obj.carrier} (hy : y ∈ R.obj.deg 1) (e : R.obj.d y = 1)
    {n : ℤ} (z : N.homology n) : z = 0 := by
  have h : (1 : CommDGAlgCat.zeroHomology R) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 ⟨y, hy, e⟩
  rw [← one_smul (CommDGAlgCat.zeroHomology R) z, h, zero_smul]

/-- Every dg module over the dual numbers with `dε = 1` is acyclic. -/
theorem oddDual_homology_eq_zero (N : DGModule DGExamples.oddDual.obj) {n : ℤ}
    (z : N.homology n) : z = 0 :=
  homology_eq_zero (R := DGExamples.oddDual) DGExamples.oddEps_mem DGExamples.d_oddEps z

/-- The polynomials in one variable. -/
noncomputable def polynomials : CommDGAlgCat.{0} ℚ :=
  CommDGAlgCat.ofAlgebra ℚ (MvPolynomial (Fin 1) ℚ)

/-- Evaluation at the origin. -/
noncomputable def atOrigin : polynomials.obj ⟶ CommDGAlgCat.degreeZeroDGAlgCat ℚ ℚ where
  toAlgHom := MvPolynomial.aeval (S₁ := ℚ) fun _ => (0 : ℚ)
  map_mem {n x} hx := by
    by_cases hn : n = 0
    · subst hn
      exact CommDGAlgCat.mem_degreeZeroDeg_zero _
    · rw [show x = 0 from CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg (k := ℚ)
        (A := MvPolynomial (Fin 1) ℚ) hn hx]
      show MvPolynomial.aeval (R := ℚ) (fun _ : Fin 1 => (0 : ℚ)) 0 ∈ _
      rw [map_zero]
      exact zero_mem _
  map_d _ := map_zero _

/-- The class of the variable. -/
noncomputable def varClass : CommDGAlgCat.zeroHomology polynomials :=
  CommDGAlgCat.toZeroHomology polynomials ⟨(MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ),
    CommDGAlgCat.mem_degreeZeroDeg_zero (k := ℚ) (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ), rfl⟩

/-- The skyscraper at the origin. -/
noncomputable def skyscraper : DGModule polynomials.obj :=
  restrictScalars atOrigin (DGModule.self (CommDGAlgCat.degreeZeroDGAlgCat ℚ ℚ))

/-- The variable kills the homology of the skyscraper. -/
theorem varClass_smul_skyscraper {n : ℤ} (z : skyscraper.homology n) : varClass • z = 0 := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  refine (toZeroHomology_smul_mk _ x).trans ((QuotientAddGroup.eq_zero_iff _).2 ?_)
  refine AddSubgroup.mem_map.2 ⟨0, zero_mem _, ?_⟩
  refine (map_zero _).trans ?_
  show (0 : ℚ) = MvPolynomial.aeval (fun _ => (0 : ℚ))
    (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) * (show ℚ from x.1)
  rw [MvPolynomial.aeval_X, zero_mul]

/-- The skyscraper has homology: the class of one. -/
theorem skyscraper_homology_ne_zero : ∃ z : skyscraper.homology 0, z ≠ 0 := by
  let one : skyscraper.cycles 0 :=
    ⟨(1 : ℚ), CommDGAlgCat.mem_degreeZeroDeg_zero (k := ℚ) (1 : ℚ), rfl⟩
  refine ⟨QuotientAddGroup.mk one, fun h => ?_⟩
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h
  obtain ⟨_, -, e⟩ := AddSubgroup.mem_map.1 h
  exact one_ne_zero (α := ℚ) (e.symm.trans rfl)

/-- The variable does not kill the class of one in the free module. -/
theorem varClass_smul_oneClass_ne_zero : varClass • oneClass polynomials ≠ 0 := fun h => by
  have h' : varClass = 0 := eq_zero_of_smul_oneClass _ h
  obtain ⟨_, -, e⟩ := (toZeroHomology_eq_zero_iff _).1 h'
  exact MvPolynomial.X_ne_zero (R := ℚ) (0 : Fin 1) (e.symm.trans rfl)

end DerivedGeometry.HomologyModuleSanity
