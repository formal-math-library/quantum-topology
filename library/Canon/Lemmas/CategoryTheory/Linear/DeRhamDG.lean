import Canon.CategoryTheory.Linear.DGSymmetricMonoidal
import Mathlib.Algebra.Polynomial.Derivative

/-!
# The polynomial forms on the line as a differential graded category

The polynomial differential forms `f + g dx` on the affine line over a commutative ring `R` are a
graded commutative differential graded algebra, with functions in degree `0`, forms in degree `-1`
and `d f = f' dx`.  It is written here as a differential graded symmetric monoidal category
`DeRhamDG R` with one object: a morphism is a pair `(f, g)`, composition and the tensor product of
morphisms are both the product of forms, and all structure isomorphisms are identities.  Unlike in
the Koszul category of a ring element, a morphism of degree zero need not be closed.
-/

noncomputable section

universe u

namespace CategoryTheory

open ChainDGCategory Polynomial

/-- The one object of the category of polynomial forms on the line. -/
inductive DeRhamDG (R : Type u) : Type
  | star

namespace DeRhamDG

variable {R : Type u} [CommRing R]

/-- The product `(f + g dx)(f' + g' dx) = ff' + (fg' + gf') dx` of forms. -/
def mul (x y : R[X] × R[X]) : R[X] × R[X] := (x.1 * y.1, x.1 * y.2 + x.2 * y.1)

variable (R) in
/-- The forms of degree `n`: functions in degree `0`, multiples of `dx` in degree `-1`. -/
def deg (n : ℤ) : Submodule R (R[X] × R[X]) where
  carrier := {x | (n ≠ 0 → x.1 = 0) ∧ (n ≠ -1 → x.2 = 0)}
  add_mem' := by
    rintro a b ⟨ha0, ha1⟩ ⟨hb0, hb1⟩
    exact ⟨fun h => by rw [Prod.fst_add, ha0 h, hb0 h, add_zero],
      fun h => by rw [Prod.snd_add, ha1 h, hb1 h, add_zero]⟩
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
  smul_mem' := by
    rintro r a ⟨h0, h1⟩
    exact ⟨fun h => by rw [Prod.smul_fst, h0 h, smul_zero],
      fun h => by rw [Prod.smul_snd, h1 h, smul_zero]⟩

/-- Membership in the part of degree `n`, spelled out. -/
theorem mem_deg {n : ℤ} {x : R[X] × R[X]} :
    x ∈ deg R n ↔ (n ≠ 0 → x.1 = 0) ∧ (n ≠ -1 → x.2 = 0) :=
  Iff.rfl

/-- A homogeneous form is a function in degree `0`, a multiple of `dx` in degree `-1`, or zero. -/
theorem deg_cases {n : ℤ} {x : R[X] × R[X]} (h : x ∈ deg R n) :
    (n = 0 ∧ x.2 = 0) ∨ (n = -1 ∧ x.1 = 0) ∨ x = 0 := by
  obtain ⟨h0, h1⟩ := mem_deg.1 h
  by_cases hn0 : n = 0
  · exact Or.inl ⟨hn0, h1 (by omega)⟩
  · by_cases hn1 : n = -1
    · exact Or.inr (Or.inl ⟨hn1, h0 hn0⟩)
    · exact Or.inr (Or.inr (Prod.ext (h0 hn0) (h1 hn1)))

/-- Functions have degree `0`. -/
theorem function_mem_deg (f : R[X]) : (f, (0 : R[X])) ∈ deg R 0 :=
  mem_deg.2 ⟨fun h => absurd rfl h, fun _ => rfl⟩

/-- Multiples of `dx` have degree `-1`. -/
theorem form_mem_deg (g : R[X]) : ((0 : R[X]), g) ∈ deg R (-1) :=
  mem_deg.2 ⟨fun _ => rfl, fun h => absurd rfl h⟩

variable (R) in
/-- The function part of a form. -/
def proj0 : R[X] × R[X] →ₗ[R] deg R 0 :=
  LinearMap.codRestrict (deg R 0) (LinearMap.inl R R[X] R[X] ∘ₗ LinearMap.fst R R[X] R[X])
    fun x => function_mem_deg x.1

variable (R) in
/-- The `dx` part of a form. -/
def proj1 : R[X] × R[X] →ₗ[R] deg R (-1) :=
  LinearMap.codRestrict (deg R (-1)) (LinearMap.inr R R[X] R[X] ∘ₗ LinearMap.snd R R[X] R[X])
    fun x => form_mem_deg x.2

variable (R) in
/-- The forms are the direct sum of their parts of degree `0` and `-1`. -/
@[instance_reducible]
def decomposition : DirectSum.Decomposition (deg R) :=
  DirectSum.Decomposition.ofAddHom _
    ((DirectSum.of (fun n => ↥(deg R n)) 0).comp (proj0 R).toAddMonoidHom +
      (DirectSum.of (fun n => ↥(deg R n)) (-1)).comp (proj1 R).toAddMonoidHom)
    (AddMonoidHom.ext fun x => by
      simp
      show ((x.1, 0) : R[X] × R[X]) + (0, x.2) = x
      simp)
    (DirectSum.addHom_ext fun i y => by
      obtain ⟨y, hy⟩ := y
      rcases deg_cases hy with ⟨rfl, h2⟩ | ⟨rfl, h1⟩ | rfl
      · have a : proj0 R y = ⟨y, hy⟩ := Subtype.ext (Prod.ext rfl h2.symm)
        have b : proj1 R y = 0 := Subtype.ext (Prod.ext rfl h2)
        simp [a, b]
      · have a : proj0 R y = 0 := Subtype.ext (Prod.ext h1 rfl)
        have b : proj1 R y = ⟨y, hy⟩ := Subtype.ext (Prod.ext h1.symm rfl)
        simp [a, b]
      · simp
        exact (map_zero (DirectSum.of (fun i => ↥(deg R i)) i)).symm)

variable (R) in
/-- The differential `f + g dx ↦ f' dx` of forms. -/
def diff : R[X] × R[X] →ₗ[R] R[X] × R[X] :=
  LinearMap.inr R R[X] R[X] ∘ₗ derivative ∘ₗ LinearMap.fst R R[X] R[X]

theorem diff_apply (x : R[X] × R[X]) : diff R x = (0, derivative x.1) := rfl

/-- The differential lowers the degree by one. -/
theorem diff_mem {n : ℤ} {x : R[X] × R[X]} (hx : x ∈ deg R n) : diff R x ∈ deg R (n - 1) :=
  mem_deg.2 ⟨fun _ => rfl, fun h => by
    rw [diff_apply, (mem_deg.1 hx).1 (by omega), derivative_zero]⟩

/-- The product of forms adds degrees. -/
theorem mul_mem {p q : ℤ} {x y : R[X] × R[X]} (hx : x ∈ deg R p) (hy : y ∈ deg R q) :
    mul x y ∈ deg R (p + q) := by
  rcases deg_cases hx with ⟨rfl, hx2⟩ | ⟨rfl, hx1⟩ | rfl <;>
  rcases deg_cases hy with ⟨rfl, hy2⟩ | ⟨rfl, hy1⟩ | rfl <;>
    exact mem_deg.2 ⟨fun h => by simp_all [mul], fun h => by simp_all [mul]⟩

/-- The Leibniz rule with the sign of the degree of the second factor. -/
theorem leibniz_right {q : ℤ} (x : R[X] × R[X]) {y : R[X] × R[X]} (hy : y ∈ deg R q) :
    diff R (mul x y) = mul x (diff R y) + q.negOnePow • mul (diff R x) y := by
  rcases deg_cases hy with ⟨rfl, h2⟩ | ⟨rfl, h1⟩ | rfl
  · exact Prod.ext (by simp [mul, diff_apply]) (by simp [mul, diff_apply, add_comm])
  · exact Prod.ext (by simp [mul, diff_apply, h1]) (by simp [mul, diff_apply, h1])
  · exact Prod.ext (by simp [mul, diff_apply]) (by simp [mul, diff_apply])

/-- The Leibniz rule with the sign of the degree of the first factor. -/
theorem leibniz_left {p : ℤ} {x : R[X] × R[X]} (y : R[X] × R[X]) (hx : x ∈ deg R p) :
    diff R (mul x y) = mul (diff R x) y + p.negOnePow • mul x (diff R y) := by
  rcases deg_cases hx with ⟨rfl, h2⟩ | ⟨rfl, h1⟩ | rfl <;>
    refine Prod.ext ?_ ?_ <;> simp [mul, diff_apply, *]

/-- The interchange law with its Koszul sign. -/
theorem interchange {p q : ℤ} {x : R[X] × R[X]} (x' y : R[X] × R[X]) {y' : R[X] × R[X]}
    (hx : x ∈ deg R p) (hy' : y' ∈ deg R q) :
    mul (mul x y) (mul x' y') = (p * q).negOnePow • mul (mul x x') (mul y y') := by
  rcases deg_cases hx with ⟨rfl, hx2⟩ | ⟨rfl, hx1⟩ | rfl <;>
  rcases deg_cases hy' with ⟨rfl, hy2⟩ | ⟨rfl, hy1⟩ | rfl <;>
    refine Prod.ext ?_ ?_ <;> simp [mul, *] <;> ring

/-- Graded commutativity. -/
theorem comm_sign {p q : ℤ} {x y : R[X] × R[X]} (hx : x ∈ deg R p) (hy : y ∈ deg R q) :
    mul (mul x y) (1, 0) = (p * q).negOnePow • mul (1, 0) (mul y x) := by
  rcases deg_cases hx with ⟨rfl, hx2⟩ | ⟨rfl, hx1⟩ | rfl <;>
  rcases deg_cases hy with ⟨rfl, hy2⟩ | ⟨rfl, hy1⟩ | rfl <;>
    refine Prod.ext ?_ ?_ <;> simp [mul, *] <;> ring

/-- The category with one object whose morphisms are the forms, composed by their product. -/
instance : Category.{u} (DeRhamDG R) where
  Hom _ _ := R[X] × R[X]
  id _ := (1, 0)
  comp f g := mul f g
  id_comp f := Prod.ext (by simp [mul]) (by simp [mul])
  comp_id f := Prod.ext (by simp [mul]) (by simp [mul])
  assoc f g h := Prod.ext (by simp only [mul]; ring) (by simp only [mul]; ring)

/-- Forms are added as pairs. -/
instance : Preadditive (DeRhamDG R) where
  homGroup _ _ := inferInstanceAs (AddCommGroup (R[X] × R[X]))
  add_comp _ _ _ f f' g := Prod.ext (add_mul f.1 f'.1 g.1) (by
    show (f.1 + f'.1) * g.2 + (f.2 + f'.2) * g.1 = f.1 * g.2 + f.2 * g.1 + (f'.1 * g.2 + f'.2 * g.1)
    ring)
  comp_add _ _ _ f g g' := Prod.ext (mul_add f.1 g.1 g'.1) (by
    show f.1 * (g.2 + g'.2) + f.2 * (g.1 + g'.1) = f.1 * g.2 + f.2 * g.1 + (f.1 * g'.2 + f.2 * g'.1)
    ring)

/-- Scalars act on forms as on pairs. -/
instance : Linear R (DeRhamDG R) where
  homModule _ _ := inferInstanceAs (Module R (R[X] × R[X]))
  smul_comp _ _ _ r f g := Prod.ext (smul_mul_assoc r f.1 g.1) (by
    show r • f.1 * g.2 + r • f.2 * g.1 = r • (f.1 * g.2 + f.2 * g.1)
    rw [smul_mul_assoc, smul_mul_assoc, smul_add])
  comp_smul _ _ _ f r g := Prod.ext (mul_smul_comm r f.1 g.1) (by
    show f.1 * r • g.2 + f.2 * r • g.1 = r • (f.1 * g.2 + f.2 * g.1)
    rw [mul_smul_comm, mul_smul_comm, smul_add])

/-- The forms as a differential graded category: functions in degree `0`, multiples of `dx` in
degree `-1`, and the differential of forms. -/
instance : ChainDGCategory R (DeRhamDG R) where
  homDeg _ _ := deg R
  decomposition _ _ := decomposition R
  d _ _ := diff R
  d_mem hx := diff_mem hx
  d_d _ := Prod.ext rfl derivative_zero
  id_mem _ := function_mem_deg 1
  comp_mem hf hg := mul_mem hf hg
  d_comp f _ hg := leibniz_right f hg

/-- The forms as a differential graded symmetric monoidal category: the tensor product of
morphisms is the product of forms, and the associator and the braiding are identities. -/
instance : DGSymmetricMonoidalCategory R (DeRhamDG R) where
  tensorObj _ _ := .star
  tensorHom := Linear.comp (S := R) (DeRhamDG.star : DeRhamDG R) .star .star
  tensorHom_mem hf hg := mul_mem hf hg
  d_tensorHom g hf := leibniz_left g hf
  tensorHom_id _ _ := Prod.ext (mul_one (1 : R[X])) (by
    show (1 : R[X]) * 0 + 0 * 1 = 0
    ring)
  tensorHom_comp f' g := fun hf hg' => interchange f' g hf hg'
  associator _ _ _ := Iso.refl _
  associator_mem _ _ _ := (closedDegZero (DeRhamDG R)).id_mem _
  associator_naturality f g h :=
    (Category.comp_id _).trans ((Category.assoc f g h).trans (Category.id_comp _).symm)
  braiding _ _ := Iso.refl _
  braiding_mem _ _ := (closedDegZero (DeRhamDG R)).id_mem _
  braiding_naturality hf hg := comm_sign hf hg
  pentagon _ _ _ _ := by
    show mul (mul (1, 0) (1, 0)) (mul (1, 0) (mul (1, 0) (1, 0))) = mul (1, 0) (1, (0 : R[X]))
    simp [mul]
  hexagon _ _ _ := by
    show mul (1, 0) (mul (1, 0) (1, 0)) =
      mul (mul (1, 0) (1, 0)) (mul (1, 0) (mul (1, 0) (1, (0 : R[X]))))
    simp [mul]
  symmetry _ _ := Category.comp_id _

/-- A morphism is closed of degree zero exactly when it is a function with derivative zero. -/
theorem closedDegZero_iff {X Y : DeRhamDG R} (f : X ⟶ Y) :
    closedDegZero (DeRhamDG R) f ↔ derivative f.1 = 0 ∧ f.2 = 0 :=
  ⟨fun h => ⟨congrArg (fun x : R[X] × R[X] => x.2) h.2, (mem_deg.1 h.1).2 (by decide)⟩,
    fun h => ⟨mem_deg.2 ⟨fun h0 => absurd rfl h0, fun _ => h.2⟩, Prod.ext rfl h.1⟩⟩

end DeRhamDG

end CategoryTheory

end
