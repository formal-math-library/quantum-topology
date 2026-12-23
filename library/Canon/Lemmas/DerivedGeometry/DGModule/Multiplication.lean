import Canon.DerivedGeometry.DG.HomologyModule
import Canon.Lemmas.DerivedGeometry.DGHom.Derivation
import Canon.Lemmas.DerivedGeometry.DGHom.Lifting
import Canon.Lemmas.DerivedGeometry.DGModule.HomologyMap

/-!
# The complex of multiplication by a cycle of degree zero

For a cycle `a` of degree zero of a commutative dg algebra `R`, the semifree module on a generator
of degree zero and one of degree one whose differential is `a` times the first. Its homology is
killed by `a`; over a connective algebra its homology in degree zero and its classes of self-maps of
degree `-1` are the quotient of `H₀(R)` by `a`.

## Main definitions and results

* `DerivedGeometry.Multiplication.complex a`: the complex.
* `DerivedGeometry.Multiplication.exists_homology_equiv`: its homology in degree zero.
* `DerivedGeometry.Multiplication.exists_homHomology_equiv`: its self-extensions.
* `DerivedGeometry.Multiplication.homologyVanishes_of_isUnit`: it is acyclic if `a` is invertible.
-/

universe u

open CategoryTheory CommDGAlgCat DerivedGeometry.DGModule DerivedGeometry.SemifreeModule

noncomputable section

namespace DerivedGeometry.Multiplication

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} (a : R.zeroCycles)

/-- The differentials of the generators `false` and `true` of the complex of multiplication. -/
def differential (i : ULift.{u} Bool) : ULift.{u} Bool →₀ R.obj.carrier :=
  if i.down then Finsupp.single ⟨false⟩ a.1 else 0

theorem extendD_differential (x : ULift.{u} Bool →₀ R.obj.carrier) :
    extendD R.obj (differential a) x =
      x.mapRange R.obj.d (map_zero _) +
        Finsupp.single ⟨false⟩ (Twist.twist R.obj (x ⟨true⟩) * a.1) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, hx, hy, Finsupp.mapRange_add (map_add _), Finsupp.add_apply, map_add, add_mul,
      Finsupp.single_add]
    abel
  | single i c =>
    obtain ⟨i⟩ := i
    rw [extendD_single, Finsupp.mapRange_single]
    cases i <;> simp [differential]

/-- **The complex of multiplication** by a cycle `a` of degree zero: on generators `false` of degree
zero and `true` of degree one, with `a` times the first as the differential of the second. -/
def complex : SemifreeModule R.obj where
  basis := ULift.{u} Bool
  degree i := i.down.toNat
  rank i := i.down.toNat
  differential := differential a
  differential_mem := by
    rintro ⟨i⟩ ⟨j⟩
    cases i <;> cases j <;> simp [differential, a.2.1]
  rank_lt := by
    rintro ⟨i⟩ ⟨j⟩ h
    cases i <;> cases j <;> simp_all [differential]
  differential_sq := by
    rintro ⟨i⟩
    rw [extendD_differential]
    cases i <;> simp [differential, a.2.2]

/-- The coefficient of a generator. -/
def coefficient (i : Bool) : (complex a).toDGModule.carrier →+ R.obj.carrier :=
  Finsupp.applyAddHom (ULift.up i)

variable {a}

theorem coefficient_d_false (x : (complex a).toDGModule.carrier) :
    coefficient a false ((complex a).toDGModule.d x) =
      R.obj.d (coefficient a false x) + Twist.twist R.obj (coefficient a true x) * a.1 := by
  have h : ∀ x : ULift.{u} Bool →₀ R.obj.carrier, extendD R.obj (differential a) x ⟨false⟩ =
      R.obj.d (x ⟨false⟩) + Twist.twist R.obj (x ⟨true⟩) * a.1 := fun x => by
    rw [extendD_differential]
    simp
  exact h x

theorem coefficient_d_true (x : (complex a).toDGModule.carrier) :
    coefficient a true ((complex a).toDGModule.d x) = R.obj.d (coefficient a true x) := by
  have h : ∀ x : ULift.{u} Bool →₀ R.obj.carrier, extendD R.obj (differential a) x ⟨true⟩ =
      R.obj.d (x ⟨true⟩) := fun x => by
    rw [extendD_differential]
    simp
  exact h x

theorem coefficient_ext {x y : (complex a).toDGModule.carrier}
    (h₀ : coefficient a false x = coefficient a false y)
    (h₁ : coefficient a true x = coefficient a true y) : x = y :=
  Finsupp.ext fun ⟨i⟩ => by cases i; exacts [h₀, h₁]

theorem coefficient_smul (i : Bool) (r : R.obj.carrier) (x : (complex a).toDGModule.carrier) :
    coefficient a i (r • x) = r * coefficient a i x :=
  rfl

/-- The combination of the generators with given coefficients. -/
def combination (a : R.zeroCycles) (x y : R.obj.carrier) : (complex a).toDGModule.carrier :=
  (Finsupp.single ⟨false⟩ x + Finsupp.single ⟨true⟩ y : ULift.{u} Bool →₀ R.obj.carrier)

theorem coefficient_combination (x y : R.obj.carrier) :
    coefficient a false (combination a x y) = x ∧ coefficient a true (combination a x y) = y := by
  have h : ∀ i, coefficient a i (combination a x y) =
    (Finsupp.single ⟨false⟩ x + Finsupp.single ⟨true⟩ y : ULift.{u} Bool →₀ R.obj.carrier) ⟨i⟩ :=
    fun _ => rfl
  constructor <;> simp [h]

theorem mem_deg_iff {x : (complex a).toDGModule.carrier} {n : ℤ} :
    x ∈ (complex a).toDGModule.deg n ↔
      coefficient a false x ∈ R.obj.deg n ∧ coefficient a true x ∈ R.obj.deg (n - 1) := by
  have h : x ∈ (complex a).toDGModule.deg n ↔
      ∀ i : ULift.{u} Bool, coefficient a i.down x ∈ R.obj.deg (n - (i.down.toNat : ℤ)) := Iff.rfl
  rw [h]
  refine ⟨fun h => ⟨by simpa using h ⟨false⟩, by simpa using h ⟨true⟩⟩, ?_⟩
  rintro ⟨h₀, h₁⟩ ⟨i⟩
  cases i
  · simpa using h₀
  · simpa using h₁

theorem twist_of_mem_zero {c : R.obj.carrier} (hc : c ∈ R.obj.deg 0) :
    Twist.twist R.obj c = c := by
  rw [Twist.twist_apply hc, Int.negOnePow_zero, Units.val_one, one_smul]

/-- Elements of degree zero commute with all homogeneous elements. -/
theorem mul_comm_of_mem_zero {b c : R.obj.carrier} (hb : b ∈ R.obj.deg 0) {n : ℤ}
    (hc : c ∈ R.obj.deg n) : b * c = c * b := by
  rw [R.property hb hc, zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]

/-- The element `a` times a cycle is a boundary. -/
theorem smul_mem_boundaries {n : ℤ} (x : (complex a).toDGModule.cycles n) :
    ∃ y ∈ (complex a).toDGModule.deg (n + 1),
      (complex a).toDGModule.d y = a.1 • x.1 := by
  obtain ⟨hx₀, hx₁⟩ := mem_deg_iff.1 x.2.1
  have hd : (complex a).toDGModule.d x.1 = 0 := x.2.2
  obtain ⟨h₀, h₁⟩ :=
    coefficient_combination (a := a) 0 (Twist.twist R.obj (coefficient a false x.1))
  refine ⟨combination a 0 (Twist.twist R.obj (coefficient a false x.1)),
    mem_deg_iff.2 ?_, coefficient_ext ?_ ?_⟩
  · rw [h₀, h₁, add_sub_cancel_right]
    exact ⟨zero_mem _, Twist.twist_mem hx₀⟩
  · rw [coefficient_d_false, h₀, h₁, map_zero, zero_add, twist_twist, coefficient_smul,
      mul_comm_of_mem_zero a.2.1 hx₀]
  · have h := congrArg (fun z => Twist.twist R.obj (coefficient a false z)) hd
    simp only [coefficient_d_false, map_add, map_zero, Twist.twist_mul, twist_twist,
      twist_of_mem_zero a.2.1] at h
    rw [coefficient_d_true, h₁, Twist.d_twist, coefficient_smul, mul_comm_of_mem_zero a.2.1 hx₁]
    exact neg_eq_of_add_eq_zero_right h

/-- **The element `a` kills the homology** of the complex of multiplication by `a`. -/
theorem smul_homology {n : ℤ} (z : (complex a).toDGModule.homology n) :
    R.toZeroHomology a • z = 0 := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  exact (DGModule.mk_eq_zero_iff _).2 (smul_mem_boundaries x)

/-- If the class of `a` is invertible the complex of multiplication is acyclic. -/
theorem homologyVanishes_of_isUnit (ha : IsUnit (R.toZeroHomology a)) (n : ℤ) :
    (complex a).toDGModule.HomologyVanishes n := fun x hx =>
  AddSubgroup.mem_addSubgroupOf.1 ((QuotientAddGroup.eq_zero_iff (⟨x, hx⟩ :
    (complex a).toDGModule.cycles n)).1 (ha.smul_eq_zero.1 (smul_homology _)))

/-- Over an algebra in degree zero the complex of multiplication by an element that is no zero
divisor has homology in degree zero only. -/
theorem homologyVanishes_of_ne_zero (hR : ∀ n : ℤ, n ≠ 0 → ∀ x ∈ R.obj.deg n, x = 0)
    (ha : ∀ c ∈ R.obj.deg 0, c * a.1 = 0 → c = 0) {n : ℤ} (hn : n ≠ 0) :
    (complex a).toDGModule.HomologyVanishes n := by
  rintro x ⟨hx, hd⟩
  obtain ⟨hx₀, hx₁⟩ := mem_deg_iff.1 hx
  have h₀ := hR _ hn _ hx₀
  refine ⟨0, zero_mem _, (map_zero _).trans (coefficient_ext (h₀.trans (map_zero _).symm) ?_).symm⟩
  by_cases hn1 : n - 1 = 0
  · rw [hn1] at hx₁
    refine (ha _ hx₁ ?_).trans (map_zero _).symm
    have h : coefficient a false ((complex a).toDGModule.d x) = 0 :=
      (congrArg _ hd).trans (map_zero _)
    rwa [coefficient_d_false, h₀, map_zero, zero_add, twist_of_mem_zero hx₁] at h
  · exact (hR _ hn1 _ hx₁).trans (map_zero _).symm

section Connective

variable (hR : ∀ n : ℤ, n < 0 → ∀ x ∈ R.obj.deg n, x = 0)

include hR in
/-- Over a connective algebra every element of degree zero is a cycle. -/
theorem mem_zeroCycles_of_mem {x : R.obj.carrier} (hx : x ∈ R.obj.deg 0) : x ∈ R.zeroCycles :=
  ⟨hx, hR _ (by norm_num) _ (R.obj.d_mem hx)⟩

include hR in
/-- Over a connective algebra the complex has nothing in negative degrees. -/
theorem eq_zero_of_mem_deg {n : ℤ} (hn : n < 0)
    {x : (complex a).toDGModule.carrier} (hx : x ∈ (complex a).toDGModule.deg n) :
    x = 0 :=
  coefficient_ext ((hR _ hn _ (mem_deg_iff.1 hx).1).trans (map_zero _).symm)
    ((hR _ (by omega) _ (mem_deg_iff.1 hx).2).trans (map_zero _).symm)

theorem combination_mem {y c : R.obj.carrier} (hy : y ∈ R.obj.deg 1) (hc : c ∈ R.obj.deg 0) :
    combination a y c ∈ (complex a).toDGModule.deg 1 := by
  rw [mem_deg_iff, (coefficient_combination y c).1, (coefficient_combination y c).2]
  exact ⟨hy, hc⟩

include hR in
/-- An element of degree zero whose coefficient is a boundary up to a multiple of `a` is a
boundary. -/
theorem d_combination_eq {y c : R.obj.carrier} (hc : c ∈ R.obj.deg 0)
    {x : (complex a).toDGModule.carrier} (hx : x ∈ (complex a).toDGModule.deg 0)
    (h : R.obj.d y + c * a.1 = coefficient a false x) :
    (complex a).toDGModule.d (combination a y c) = x := by
  obtain ⟨h₀, h₁⟩ := coefficient_combination (a := a) y c
  refine coefficient_ext ?_ ?_
  · rw [coefficient_d_false, h₀, h₁, twist_of_mem_zero hc]
    exact h
  · rw [coefficient_d_true, h₁, (mem_zeroCycles_of_mem hR hc).2]
    exact (hR _ (by norm_num) _ (mem_deg_iff.1 hx).2).symm

variable (a) in
/-- The class modulo `a` of the coefficient of the generator of degree zero. -/
def residue : (complex a).toDGModule.deg 0 →+
    R.zeroHomology ⧸ Ideal.span {R.toZeroHomology a} :=
  AddMonoidHom.mk' (fun x => Ideal.Quotient.mk _ (R.toZeroHomology
    ⟨coefficient a false x.1, mem_zeroCycles_of_mem hR (mem_deg_iff.1 x.2).1⟩))
    fun _ _ => by rw [← map_add, ← map_add]; rfl

/-- The residue is surjective. -/
theorem residue_surjective : Function.Surjective (residue a hR) := fun c => by
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective c
  refine ⟨⟨combination a z.1 0, mem_deg_iff.2 ?_⟩, ?_⟩
  · rw [(coefficient_combination _ _).1, (coefficient_combination _ _).2]
    exact ⟨z.2.1, zero_mem _⟩
  · exact congrArg (fun c => Ideal.Quotient.mk _ (R.toZeroHomology c))
      (Subtype.ext (coefficient_combination _ _).1)

/-- The residue is zero on boundaries only. -/
theorem residue_eq_zero_iff (x : (complex a).toDGModule.deg 0) :
    residue a hR x = 0 ↔ ∃ y ∈ R.obj.deg 1, ∃ c ∈ R.obj.deg 0,
      R.obj.d y + c * a.1 = coefficient a false x.1 := by
  refine Ideal.Quotient.eq_zero_iff_mem.trans (Ideal.mem_span_singleton'.trans ?_)
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    obtain ⟨y, hy, h⟩ := Ideal.Quotient.eq.1 hc
    refine ⟨-y, neg_mem hy, c.1, c.2.1, ?_⟩
    rw [map_neg, h]
    change -(c.1 * a.1 - coefficient a false x.1) + c.1 * a.1 = _
    abel
  · rintro ⟨y, hy, c, hc, h⟩
    refine ⟨R.toZeroHomology ⟨c, mem_zeroCycles_of_mem hR hc⟩, ?_⟩
    rw [← map_mul]
    refine Ideal.Quotient.eq.2 ⟨-y, neg_mem hy, ?_⟩
    rw [map_neg, neg_eq_iff_add_eq_zero]
    change R.obj.d y + (c * a.1 - coefficient a false x.1) = 0
    rw [← h]
    abel

/-- **The homology in degree zero** of the complex of multiplication by `a` is the quotient of the
homology of the algebra by the class of `a`. -/
theorem exists_homology_equiv :
    ∃ e : (complex a).toDGModule.homology 0 ≃ₗ[R.zeroHomology]
        R.zeroHomology ⧸ Ideal.span {R.toZeroHomology a},
      ∀ x : (complex a).toDGModule.cycles 0,
        e (QuotientAddGroup.mk x) = residue a hR ⟨x.1, x.2.1⟩ := by
  let M := (complex a).toDGModule
  let φ : M.cycles 0 →+ R.zeroHomology ⧸ Ideal.span {R.toZeroHomology a} :=
    (residue a hR).comp (AddSubgroup.inclusion inf_le_left)
  have hφ : Function.Surjective φ := fun c => by
    obtain ⟨x, rfl⟩ := residue_surjective hR c
    exact ⟨⟨x.1, x.2, eq_zero_of_mem_deg hR (by norm_num) (M.d_mem x.2)⟩, rfl⟩
  have hker : (M.boundaries 0).addSubgroupOf (M.cycles 0) = φ.ker := by
    ext x
    rw [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_ker]
    refine Iff.trans ?_ (residue_eq_zero_iff hR ⟨x.1, x.2.1⟩).symm
    constructor
    · rintro ⟨y, hy, h⟩
      obtain ⟨h₀, h₁⟩ := mem_deg_iff.1 hy
      refine ⟨_, h₀, _, h₁, ?_⟩
      rw [← twist_of_mem_zero h₁, ← coefficient_d_false]
      exact congrArg _ h
    · rintro ⟨y, hy, c, hc, h⟩
      exact ⟨combination a y c, combination_mem hy hc, d_combination_eq hR hc x.2.1 h⟩
  refine ⟨{ (QuotientAddGroup.quotientAddEquivOfEq hker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ) with map_smul' := fun c x => ?_ },
      fun x => rfl⟩
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  rfl

/-- A map out of the complex is determined by its values at the generators. -/
theorem hom_ext {N : DGModule R.obj} {n : ℤ}
    {f g : (complex a).toDGModule.carrier →+ N.carrier}
    (hf : f ∈ gradedHom (complex a).toDGModule N n)
    (hg : g ∈ gradedHom (complex a).toDGModule N n)
    (h : ∀ i : Bool, f ((complex a).gen ⟨i⟩).val = g ((complex a).gen ⟨i⟩).val) :
    f = g :=
  AddMonoidHom.ext fun x => apply_congr hf hg x fun i _ => h i.down

/-- A map out of the complex has arbitrary values at the generators. -/
theorem exists_hom {N : DGModule R.obj} {n : ℤ} {x y : N.carrier}
    (hx : x ∈ N.deg n) (hy : y ∈ N.deg (n + 1)) :
    ∃ f ∈ gradedHom (complex a).toDGModule N n,
      f ((complex a).gen ⟨false⟩).val = x ∧ f ((complex a).gen ⟨true⟩).val = y := by
  refine ⟨(complex a).extendDeg n fun i : ULift.{u} Bool => if i.down then y else x,
    extendDeg_mem n ?_, extendDeg_gen _ _ _, extendDeg_gen _ _ _⟩
  rintro ⟨i⟩
  cases i
  · exact (zero_add n).symm ▸ hx
  · exact (add_comm n 1) ▸ hy

theorem d_gen_false : (complex a).toDGModule.d ((complex a).gen ⟨false⟩).val = 0 :=
  (complex a).d_gen _

theorem d_gen_true : (complex a).toDGModule.d ((complex a).gen ⟨true⟩).val =
    a.1 • ((complex a).gen ⟨false⟩).val := by
  exact ((complex a).d_gen _).trans (Finsupp.smul_single_one (ULift.up false) a.1).symm

/-- The differential of a map, at the generators. -/
theorem homD_gen_false {N : DGModule R.obj} {n : ℤ}
    (f : (complex a).toDGModule.carrier →+ N.carrier) :
    homD (complex a).toDGModule N n f ((complex a).gen ⟨false⟩).val =
      N.d (f ((complex a).gen ⟨false⟩).val) := by
  rw [homD_apply, d_gen_false, map_zero, smul_zero, sub_zero]

theorem homD_gen_true {N : DGModule R.obj} {n : ℤ}
    {f : (complex a).toDGModule.carrier →+ N.carrier}
    (hf : f ∈ gradedHom (complex a).toDGModule N n) :
    homD (complex a).toDGModule N n f ((complex a).gen ⟨true⟩).val =
      N.d (f ((complex a).gen ⟨true⟩).val) -
        (n.negOnePow : ℤ) • a.1 • f ((complex a).gen ⟨false⟩).val := by
  rw [homD_apply, d_gen_true, hf.2 a.2.1, mul_zero, Int.negOnePow_zero, Units.val_one, one_smul]

variable (a) in
/-- The value of a closed map of degree `-1` from the complex to itself at the generator of degree
one. -/
def topValue : homCycles (complex a).toDGModule (complex a).toDGModule (-1) →+
    (complex a).toDGModule.deg 0 :=
  AddMonoidHom.mk' (fun f => ⟨f.1 ((complex a).gen ⟨true⟩).val,
    f.2.1.1 ((complex a).gen_mem ⟨true⟩)⟩) fun _ _ => rfl

/-- **The self-extensions** of the quotient by `a`: classes of maps of degree `-1` from the complex
of multiplication by `a` to itself are the quotient by `a`, by the value at the generator of degree
one. -/
theorem exists_homHomology_equiv :
    ∃ e : homHomology (complex a).toDGModule (complex a).toDGModule (-1)
        ≃ₗ[R.zeroHomology] R.zeroHomology ⧸ Ideal.span {R.toZeroHomology a},
      ∀ f, e (homClass f) = residue a hR (topValue a f) := by
  let M := (complex a).toDGModule
  let φ : homCycles M M (-1) →+ R.zeroHomology ⧸ Ideal.span {R.toZeroHomology a} :=
    (residue a hR).comp (topValue a)
  have hφ : Function.Surjective φ := fun c => by
    obtain ⟨x, rfl⟩ := residue_surjective hR c
    obtain ⟨f, hf, h₀, h₁⟩ := exists_hom (a := a) (N := M) (n := -1) (zero_mem _) x.2
    refine ⟨⟨f, hf, hom_ext (homD_mem _ _ hf) (zero_mem _) fun i => ?_⟩,
      congrArg (residue a hR) (Subtype.ext h₁)⟩
    cases i
    · rw [homD_gen_false, h₀, map_zero]
      rfl
    · rw [homD_gen_true hf, h₀, h₁, smul_zero, smul_zero, sub_zero]
      exact eq_zero_of_mem_deg hR (by norm_num) (M.d_mem x.2)
  have hker : (homBoundaries M M (-1)).addSubgroupOf (homCycles M M (-1)) = φ.ker := by
    ext f
    rw [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_ker]
    refine Iff.trans ?_ (residue_eq_zero_iff hR _).symm
    constructor
    · rintro ⟨h, hh, e⟩
      have h₀ : h ((complex a).gen ⟨false⟩).val ∈ M.deg 0 :=
        (show (0 : ℤ) + (-1 + 1) = 0 by norm_num) ▸ hh.1 ((complex a).gen_mem ⟨false⟩)
      have h₁ : h ((complex a).gen ⟨true⟩).val ∈ M.deg 1 :=
        (show (1 : ℤ) + (-1 + 1) = 1 by norm_num) ▸ hh.1 ((complex a).gen_mem ⟨true⟩)
      have key := congrArg (coefficient a false)
        ((homD_gen_true hh).symm.trans (DFunLike.congr_fun e _))
      refine ⟨_, (mem_deg_iff.1 h₁).1, _, sub_mem (mem_deg_iff.1 h₁).2
        (mem_deg_iff.1 h₀).1, Eq.trans ?_ key⟩
      have hcomm := R.property a.2.1 (mem_deg_iff.1 h₀).1
      rw [mul_zero, Int.negOnePow_zero, Units.val_one, one_smul] at hcomm
      rw [map_sub, coefficient_d_false, twist_of_mem_zero (mem_deg_iff.1 h₁).2,
        neg_add_cancel, Int.negOnePow_zero, Units.val_one, one_smul, coefficient_smul, hcomm,
        sub_mul, add_sub_assoc]
    · rintro ⟨y, hy, c, hc, h⟩
      obtain ⟨g, hg, h₀, h₁⟩ := exists_hom (a := a) (N := M) (n := -1 + 1)
        (x := 0) (y := combination a y c) (zero_mem _)
        ((show (1 : ℤ) = -1 + 1 + 1 by norm_num) ▸ combination_mem hy hc)
      refine ⟨g, hg, hom_ext (n := -1)
        (add_sub_cancel_right (-1 : ℤ) 1 ▸ homD_mem _ _ hg) f.2.1 fun i => ?_⟩
      cases i
      · rw [homD_gen_false, h₀, map_zero]
        exact (eq_zero_of_mem_deg hR (show (0 : ℤ) + -1 < 0 by norm_num)
          (f.2.1.1 ((complex a).gen_mem ⟨false⟩))).symm
      · rw [homD_gen_true hg, h₀, h₁, smul_zero, smul_zero, sub_zero]
        exact d_combination_eq hR hc (topValue a f).2 h
  refine ⟨{ (QuotientAddGroup.quotientAddEquivOfEq hker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ) with map_smul' := fun c x => ?_ },
      fun x => rfl⟩
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  rfl

end Connective

end DerivedGeometry.Multiplication
