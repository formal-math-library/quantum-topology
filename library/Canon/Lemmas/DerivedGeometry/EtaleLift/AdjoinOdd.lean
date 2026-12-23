import Canon.DerivedGeometry.DG.DegreeZeroCycles
import Canon.Lemmas.DerivedGeometry.AnimatedDG.DegreeSign

/-!
# Adjoining a generator of degree one to a commutative dg algebra

For a cycle `F` of degree zero of a commutative dg algebra `B`, the algebra `B[y]` has the elements
`a + a' y` with `y² = 0`, the generator `y` in degree `1`, and `d y = F`.  It is the Koszul cone of
the multiplication by `F` on `B`.

## Main definitions

* `CommDGAlgCat.adjoinOdd B F`: the algebra `B[y]`.
* `CommDGAlgCat.toAdjoinOdd B F`: the inclusion of `B`.
-/

universe u v

open CategoryTheory DirectSum

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] {B : CommDGAlgCat.{v} k}

/-- The sign of the degree fixes one. -/
theorem degreeSign_one : degreeSign B (1 : B.obj.carrier) = 1 := by
  rw [degreeSign_apply (SetLike.one_mem_graded B.obj.deg), Int.negOnePow_zero, Units.val_one,
    one_smul]

/-- The sign of the degree is multiplicative. -/
theorem degreeSign_mul (a b : B.obj.carrier) :
    degreeSign B (a * b) = degreeSign B a * degreeSign B b := by
  induction a using DirectSum.Decomposition.inductionOn B.obj.deg with
  | zero => simp
  | add a a' ha ha' => rw [add_mul, map_add, ha, ha', map_add, add_mul]
  | @homogeneous i a =>
    induction b using DirectSum.Decomposition.inductionOn B.obj.deg with
    | zero => simp
    | add b b' hb hb' => rw [mul_add, map_add, hb, hb', map_add, mul_add]
    | @homogeneous j b =>
      rw [degreeSign_apply a.2, degreeSign_apply b.2,
        degreeSign_apply (SetLike.mul_mem_graded a.2 b.2), smul_mul_smul_comm, Int.negOnePow_add,
        Units.val_mul]

/-- An element of degree zero commutes with everything. -/
theorem mul_comm_of_deg_zero {F : B.obj.carrier} (hF : F ∈ B.obj.deg 0) (a : B.obj.carrier) :
    F * a = a * F := by
  induction a using DirectSum.Decomposition.inductionOn B.obj.deg with
  | zero => simp
  | add a a' ha ha' => rw [mul_add, add_mul, ha, ha']
  | @homogeneous i a => simpa using B.property hF a.2

variable (B)

/-- The elements `a + a' y` of `B[y]`. -/
@[ext]
structure OddExtension : Type v where
  /-- The part without `y`. -/
  fst : B.obj.carrier
  /-- The coefficient of `y`. -/
  snd : B.obj.carrier

namespace OddExtension

variable {B}

noncomputable instance : Zero (OddExtension B) := ⟨⟨0, 0⟩⟩

noncomputable instance : One (OddExtension B) := ⟨⟨1, 0⟩⟩

noncomputable instance : Add (OddExtension B) := ⟨fun x y => ⟨x.fst + y.fst, x.snd + y.snd⟩⟩

noncomputable instance : Neg (OddExtension B) := ⟨fun x => ⟨-x.fst, -x.snd⟩⟩

noncomputable instance : Mul (OddExtension B) :=
  ⟨fun x y => ⟨x.fst * y.fst, x.fst * y.snd + x.snd * degreeSign B y.fst⟩⟩

noncomputable instance : SMul k (OddExtension B) := ⟨fun c x => ⟨c • x.fst, c • x.snd⟩⟩

@[simp] theorem zero_fst : (0 : OddExtension B).fst = 0 := rfl
@[simp] theorem zero_snd : (0 : OddExtension B).snd = 0 := rfl
@[simp] theorem one_fst : (1 : OddExtension B).fst = 1 := rfl
@[simp] theorem one_snd : (1 : OddExtension B).snd = 0 := rfl
@[simp] theorem add_fst (x y : OddExtension B) : (x + y).fst = x.fst + y.fst := rfl
@[simp] theorem add_snd (x y : OddExtension B) : (x + y).snd = x.snd + y.snd := rfl
@[simp] theorem neg_fst (x : OddExtension B) : (-x).fst = -x.fst := rfl
@[simp] theorem neg_snd (x : OddExtension B) : (-x).snd = -x.snd := rfl
@[simp] theorem mul_fst (x y : OddExtension B) : (x * y).fst = x.fst * y.fst := rfl
@[simp] theorem mul_snd (x y : OddExtension B) :
    (x * y).snd = x.fst * y.snd + x.snd * degreeSign B y.fst := rfl
@[simp] theorem smul_fst (c : k) (x : OddExtension B) : (c • x).fst = c • x.fst := rfl
@[simp] theorem smul_snd (c : k) (x : OddExtension B) : (c • x).snd = c • x.snd := rfl

noncomputable instance : AddCommGroup (OddExtension B) where
  add_assoc x y z := by ext <;> simp [add_assoc]
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  add_comm x y := by ext <;> simp [add_comm]
  neg_add_cancel x := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec

noncomputable instance : Ring (OddExtension B) :=
  { (inferInstance : AddCommGroup (OddExtension B)) with
    mul := (· * ·)
    one := 1
    left_distrib := fun x y z => by
      ext <;> simp [mul_add, map_add]
      abel
    right_distrib := fun x y z => by
      ext <;> simp [add_mul]
      abel
    zero_mul := fun x => by ext <;> simp
    mul_zero := fun x => by ext <;> simp
    mul_assoc := fun x y z => by
      ext <;> simp [mul_assoc, mul_add, add_mul, degreeSign_mul, add_assoc]
    one_mul := fun x => by ext <;> simp
    mul_one := fun x => by ext <;> simp [degreeSign_one] }

noncomputable instance : Module k (OddExtension B) where
  one_smul x := by ext <;> simp
  mul_smul c c' x := by ext <;> simp [mul_smul]
  smul_zero c := by ext <;> simp
  smul_add c x y := by ext <;> simp [smul_add]
  add_smul c c' x := by ext <;> simp [add_smul]
  zero_smul x := by ext <;> simp

noncomputable instance : Algebra k (OddExtension B) :=
  Algebra.ofModule (fun c x y => by ext <;> simp [smul_add])
    (fun c x y => by ext <;> simp [smul_add, map_smul])

/-- The part without `y`, linearly. -/
noncomputable def fstHom : OddExtension B →ₗ[k] B.obj.carrier where
  toFun x := x.fst
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The coefficient of `y`, linearly. -/
noncomputable def sndHom : OddExtension B →ₗ[k] B.obj.carrier where
  toFun x := x.snd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem fstHom_apply (x : OddExtension B) : fstHom x = x.fst := rfl
@[simp] theorem sndHom_apply (x : OddExtension B) : sndHom x = x.snd := rfl

/-- Casts of integers act coordinatewise. -/
@[simp] theorem zsmul_fst (c : ℤ) (x : OddExtension B) : (c • x).fst = c • x.fst :=
  map_zsmul fstHom c x

@[simp] theorem zsmul_snd (c : ℤ) (x : OddExtension B) : (c • x).snd = c • x.snd :=
  map_zsmul sndHom c x

variable (B)

/-- The pieces of the grading: `y` has degree one. -/
noncomputable def deg (n : ℤ) : Submodule k (OddExtension B) :=
  (B.obj.deg n).comap fstHom ⊓ (B.obj.deg (n - 1)).comap sndHom

variable {B}

theorem mem_deg {n : ℤ} {x : OddExtension B} :
    x ∈ deg B n ↔ x.fst ∈ B.obj.deg n ∧ x.snd ∈ B.obj.deg (n - 1) :=
  Iff.rfl

/-- An element of `B` in a degree, as an element of `B[y]` of that degree. -/
noncomputable def inlPiece (n : ℤ) : B.obj.deg n →ₗ[k] deg B n where
  toFun a := ⟨⟨a.1, 0⟩, mem_deg.2 ⟨a.2, zero_mem _⟩⟩
  map_add' a b := by ext <;> simp
  map_smul' c a := by ext <;> simp

/-- An element of `B` in a degree, times `y`. -/
noncomputable def inrPiece (n : ℤ) : B.obj.deg n →ₗ[k] deg B (n + 1) where
  toFun a := ⟨⟨0, a.1⟩, mem_deg.2 ⟨zero_mem _, by simp⟩⟩
  map_add' a b := by ext <;> simp
  map_smul' c a := by ext <;> simp

/-- The splitting of an element into homogeneous parts. -/
noncomputable def split : OddExtension B →ₗ[k] ⨁ n, deg B n :=
  (DirectSum.toModule k ℤ _ fun n => (lof k ℤ (fun n => deg B n) n).comp (inlPiece n)) ∘ₗ
      (decomposeLinearEquiv B.obj.deg).toLinearMap ∘ₗ fstHom +
    (DirectSum.toModule k ℤ _ fun n => (lof k ℤ (fun n => deg B n) (n + 1)).comp (inrPiece n)) ∘ₗ
      (decomposeLinearEquiv B.obj.deg).toLinearMap ∘ₗ sndHom

/-- The splitting of a homogeneous element of `B`. -/
theorem split_inl {n : ℤ} (a : B.obj.deg n) :
    split (⟨a.1, 0⟩ : OddExtension B) = lof k ℤ (fun n => deg B n) n (inlPiece n a) := by
  simp only [split, LinearMap.add_apply, LinearMap.comp_apply, fstHom_apply, sndHom_apply,
    LinearEquiv.coe_toLinearMap, map_zero, add_zero, decomposeLinearEquiv_apply,
    DirectSum.decompose_coe, ← lof_eq_of k, DirectSum.toModule_lof]

/-- The splitting of a homogeneous element of `B` times `y`. -/
theorem split_inr {n : ℤ} (a : B.obj.deg n) :
    split (⟨0, a.1⟩ : OddExtension B) = lof k ℤ (fun n => deg B n) (n + 1) (inrPiece n a) := by
  simp only [split, LinearMap.add_apply, LinearMap.comp_apply, fstHom_apply, sndHom_apply,
    LinearEquiv.coe_toLinearMap, map_zero, zero_add, decomposeLinearEquiv_apply,
    DirectSum.decompose_coe, ← lof_eq_of k, DirectSum.toModule_lof]

/-- The homogeneous parts add up to the element. -/
theorem coe_split (x : OddExtension B) : DirectSum.coeAddMonoidHom (deg B) (split x) = x := by
  have key : ∀ a b : B.obj.carrier,
      DirectSum.coeAddMonoidHom (deg B) (split (⟨a, b⟩ : OddExtension B)) = ⟨a, b⟩ := by
    intro a b
    rw [show (⟨a, b⟩ : OddExtension B) = ⟨a, 0⟩ + ⟨0, b⟩ by ext <;> simp, map_add, map_add]
    congr 1
    · induction a using DirectSum.Decomposition.inductionOn B.obj.deg with
      | zero => exact (congrArg _ (map_zero split)).trans (map_zero _)
      | add a a' ha ha' =>
        rw [show (⟨a + a', 0⟩ : OddExtension B) = ⟨a, 0⟩ + ⟨a', 0⟩ by ext <;> simp, map_add,
          map_add, ha, ha']
      | @homogeneous i a => rw [split_inl, lof_eq_of, DirectSum.coeAddMonoidHom_of]; rfl
    · induction b using DirectSum.Decomposition.inductionOn B.obj.deg with
      | zero => exact (congrArg _ (map_zero split)).trans (map_zero _)
      | add b b' hb hb' =>
        rw [show (⟨0, b + b'⟩ : OddExtension B) = ⟨0, b⟩ + ⟨0, b'⟩ by ext <;> simp, map_add,
          map_add, hb, hb']
      | @homogeneous i b => rw [split_inr, lof_eq_of, DirectSum.coeAddMonoidHom_of]; rfl
  exact key x.fst x.snd

/-- A homogeneous element is its only part. -/
theorem split_coe {n : ℤ} (x : deg B n) :
    split x.1 = lof k ℤ (fun n => deg B n) n x := by
  obtain ⟨⟨a, b⟩, hx⟩ := x
  obtain ⟨ha, hb⟩ := mem_deg.1 hx
  have e : ∀ (m : ℤ) (_ : m = n) (p : deg B m) (q : deg B n), p.1 = q.1 →
      lof k ℤ (fun n => deg B n) m p = lof k ℤ (fun n => deg B n) n q := by
    rintro m rfl p q hpq
    rw [Subtype.ext hpq]
  refine (congrArg split
    (show (⟨a, b⟩ : OddExtension B) = ⟨a, 0⟩ + ⟨0, b⟩ by ext <;> simp)).trans ?_
  rw [map_add, split_inl ⟨a, ha⟩, split_inr ⟨b, hb⟩,
    e (n - 1 + 1) (by ring) (inrPiece (n - 1) ⟨b, hb⟩)
      ⟨⟨0, b⟩, mem_deg.2 ⟨zero_mem _, hb⟩⟩ rfl, ← map_add]
  exact congrArg _ (Subtype.ext (OddExtension.ext (add_zero a) (zero_add b)))

noncomputable instance gradedMonoid : SetLike.GradedMonoid (deg B) where
  one_mem := mem_deg.2 ⟨SetLike.one_mem_graded B.obj.deg, zero_mem _⟩
  mul_mem m n x y hx hy := mem_deg.2
    ⟨SetLike.mul_mem_graded (mem_deg.1 hx).1 (mem_deg.1 hy).1, by
      refine add_mem ?_ ?_
      · rw [show m + n - 1 = m + (n - 1) by ring]
        exact SetLike.mul_mem_graded (mem_deg.1 hx).1 (mem_deg.1 hy).2
      · rw [show m + n - 1 = m - 1 + n by ring, degreeSign_apply (mem_deg.1 hy).1]
        exact SetLike.mul_mem_graded (mem_deg.1 hx).2 (zsmul_mem (mem_deg.1 hy).1 _)⟩

noncomputable instance gradedAlgebra : GradedAlgebra (deg B) :=
  { gradedMonoid (B := B) with
    decompose' := split
    left_inv := coe_split
    right_inv := fun x => by
      induction x using DirectSum.induction_on with
      | zero => exact (congrArg _ (map_zero _)).trans (map_zero _)
      | add x y hx hy => rw [map_add, map_add, hx, hy]
      | of n x => rw [DirectSum.coeAddMonoidHom_of, split_coe, lof_eq_of] }

variable (F : zeroCycles B)

/-- The differential: `d (a + a' y) = d a + (d a') y ± a' F`. -/
noncomputable def d : OddExtension B →ₗ[k] OddExtension B where
  toFun x := ⟨B.obj.d x.fst + degreeSign B x.snd * F, B.obj.d x.snd⟩
  map_add' x y := by ext <;> simp [add_mul, add_add_add_comm]
  map_smul' c x := by ext <;> simp [smul_add]

@[simp] theorem d_fst (x : OddExtension B) :
    (d F x).fst = B.obj.d x.fst + degreeSign B x.snd * F := rfl

@[simp] theorem d_snd (x : OddExtension B) : (d F x).snd = B.obj.d x.snd := rfl

/-- The differential of a product with the cycle is the product with the differential. -/
theorem d_mul_cycle (a : B.obj.carrier) : B.obj.d (a * F) = B.obj.d a * F := by
  induction a using DirectSum.Decomposition.inductionOn B.obj.deg with
  | zero => simp
  | add a a' ha ha' => rw [add_mul, map_add, ha, ha', map_add, add_mul]
  | @homogeneous i a => rw [B.obj.d_mul _ a.2, F.2.2, mul_zero, smul_zero, add_zero]

end OddExtension

variable {B} (F : zeroCycles B)

namespace OddExtension

/-- The differential lowers the degree by one. -/
theorem d_mem_deg {n : ℤ} {x : OddExtension B} (hx : x ∈ deg B n) : d F x ∈ deg B (n - 1) := by
  obtain ⟨ha, ha'⟩ := mem_deg.1 hx
  refine mem_deg.2 ⟨add_mem (B.obj.d_mem ha) ?_, B.obj.d_mem ha'⟩
  rw [degreeSign_apply ha', ← add_zero (n - 1)]
  exact SetLike.mul_mem_graded (A := B.obj.deg) (zsmul_mem ha' _) F.2.1

/-- The differential squares to zero. -/
theorem d_d (x : OddExtension B) : d F (d F x) = 0 := by
  ext <;> simp [B.obj.d_d, d_mul_cycle, degreeSign_d]

/-- The Leibniz rule. -/
theorem d_mul {m : ℤ} {x : OddExtension B} (y : OddExtension B) (hx : x ∈ deg B m) :
    d F (x * y) = d F x * y + (m.negOnePow : ℤ) • (x * d F y) := by
  obtain ⟨ha, ha'⟩ := mem_deg.1 hx
  have hF := mul_comm_of_deg_zero F.2.1
  have hs : ((m - 1).negOnePow : ℤ) = -(m.negOnePow : ℤ) := by
    rw [Int.negOnePow_sub, Int.negOnePow_one, mul_neg_one, Units.val_neg]
  ext
  · simp only [d_fst, mul_fst, mul_snd, add_fst, zsmul_fst, B.obj.d_mul _ ha, map_add,
      degreeSign_mul, degreeSign_degreeSign, add_mul, mul_add, smul_add, degreeSign_apply ha,
      degreeSign_apply ha', smul_mul_assoc, mul_assoc, hF y.fst]
    abel
  · simp only [d_fst, d_snd, mul_snd, add_snd, zsmul_snd, B.obj.d_mul _ ha, B.obj.d_mul _ ha',
      map_add, degreeSign_mul, degreeSign_d, degreeSign_degreeSign, add_mul, mul_add, smul_add,
      degreeSign_apply ha', degreeSign_apply F.2.1, Int.negOnePow_zero, Units.val_one, one_smul,
      smul_mul_assoc, mul_assoc, hF y.snd, hs, neg_smul, mul_neg, smul_neg, neg_mul]
    abel

/-- Graded commutativity. -/
theorem mul_comm_deg {m n : ℤ} {x y : OddExtension B} (hx : x ∈ deg B m) (hy : y ∈ deg B n) :
    x * y = ((m * n).negOnePow : ℤ) • (y * x) := by
  obtain ⟨ha, ha'⟩ := mem_deg.1 hx
  obtain ⟨hb, hb'⟩ := mem_deg.1 hy
  ext
  · rw [mul_fst, zsmul_fst, mul_fst]
    exact B.property ha hb
  · simp only [mul_snd, zsmul_snd, degreeSign_apply ha, degreeSign_apply hb, mul_smul_comm,
      smul_add, B.property hb ha', B.property hb' ha, smul_smul, ← Units.val_mul,
      ← Int.negOnePow_add]
    rw [add_comm]
    congr 1
    · congr 2
      rw [Int.negOnePow_eq_iff]
      exact ⟨-(n * m - n), by ring⟩
    · conv_lhs => rw [← one_smul ℤ (x.fst * y.snd), ← Units.val_one (α := ℤ)]
      congr 2
      rw [eq_comm, Int.negOnePow_eq_one_iff]
      exact ⟨m * n, by ring⟩

end OddExtension

/-- The commutative dg algebra `B[y]` with `y` of degree one and `d y = F`. -/
noncomputable def adjoinOdd : CommDGAlgCat.{v} k where
  obj :=
    { carrier := OddExtension B
      deg := OddExtension.deg B
      d := OddExtension.d F
      d_mem := OddExtension.d_mem_deg F
      d_d := OddExtension.d_d F
      d_mul := OddExtension.d_mul F }
  property := OddExtension.mul_comm_deg

/-- The generator `y`. -/
noncomputable def oddGenerator : (adjoinOdd F).obj.carrier := (⟨0, 1⟩ : OddExtension B)

/-- The generator has degree one. -/
theorem oddGenerator_mem : oddGenerator F ∈ (adjoinOdd F).obj.deg 1 :=
  OddExtension.mem_deg.2 ⟨zero_mem _, by
    show (1 : B.obj.carrier) ∈ B.obj.deg (1 - 1)
    simpa using SetLike.one_mem_graded B.obj.deg⟩

/-- The inclusion of `B` into `B[y]`. -/
noncomputable def toAdjoinOdd : B ⟶ adjoinOdd F :=
  ObjectProperty.homMk
    { toAlgHom :=
        AlgHom.ofLinearMap
          { toFun := fun a => (⟨a, 0⟩ : OddExtension B)
            map_add' := fun a b => OddExtension.ext (B := B) rfl (add_zero (0 : B.obj.carrier)).symm
            map_smul' := fun c a =>
              OddExtension.ext (B := B) rfl (smul_zero (A := B.obj.carrier) c).symm }
          rfl (fun a b =>
          show (⟨a * b, 0⟩ : OddExtension B) = (⟨a, 0⟩ * ⟨b, 0⟩ : OddExtension B) from
            OddExtension.ext rfl (by simp))
      map_mem := fun ha => OddExtension.mem_deg.2 ⟨ha, zero_mem _⟩
      map_d := fun a => by
        show (⟨B.obj.d a, 0⟩ : OddExtension B) = OddExtension.d F ⟨a, 0⟩
        ext <;> simp }

theorem toAdjoinOdd_apply (a : B.obj.carrier) :
    (toAdjoinOdd F).hom.toAlgHom a = (⟨a, 0⟩ : OddExtension B) := rfl

/-- The differential of the generator is the cycle. -/
theorem d_oddGenerator :
    (adjoinOdd F).obj.d (oddGenerator F) = (toAdjoinOdd F).hom.toAlgHom F.1 := by
  show OddExtension.d F ⟨0, 1⟩ = ⟨F.1, 0⟩
  ext <;> simp [degreeSign_one, DGAlgCat.d_unit]

end CommDGAlgCat
