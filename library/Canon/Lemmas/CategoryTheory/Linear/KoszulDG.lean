import Canon.CategoryTheory.Linear.DGSymmetricMonoidal

/-!
# The Koszul differential graded category of a ring element

For an element `c` of a commutative ring `R`, the Koszul algebra `R[ε]/(ε²)` with `ε` in degree one
and `dε = c` is a graded commutative differential graded algebra.  It is written here as a
differential graded symmetric monoidal category `KoszulDG c` with one object: a morphism is a pair
`(a, b)`, read as `a + bε`; composition and the tensor product of morphisms are both the product of
the algebra, and all structure isomorphisms are identities.  Its homology in degree zero is
`R ⧸ (c)`, which makes it a convenient source of small examples and non-examples.
-/

universe u

namespace CategoryTheory

open ChainDGCategory

/-- The one object of the Koszul differential graded category of `c`. -/
inductive KoszulDG {R : Type u} (c : R) : Type
  | star

namespace KoszulDG

variable {R : Type u} [CommRing R]

/-- The product `(a + bε)(a' + b'ε) = aa' + (ab' + ba')ε` of the Koszul algebra. -/
def mul (x y : R × R) : R × R := (x.1 * y.1, x.1 * y.2 + x.2 * y.1)

/-- The pairs `(a, b)` with `a = 0` unless `n = 0` and `b = 0` unless `n = 1`: the part of degree
`n` of the Koszul algebra. -/
def deg (R : Type u) [CommRing R] (n : ℤ) : Submodule R (R × R) where
  carrier := {x | (n ≠ 0 → x.1 = 0) ∧ (n ≠ 1 → x.2 = 0)}
  add_mem' := by
    rintro a b ⟨ha0, ha1⟩ ⟨hb0, hb1⟩
    exact ⟨fun h => by rw [Prod.fst_add, ha0 h, hb0 h, add_zero],
      fun h => by rw [Prod.snd_add, ha1 h, hb1 h, add_zero]⟩
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
  smul_mem' := by
    rintro r a ⟨h0, h1⟩
    exact ⟨fun h => by rw [Prod.smul_fst, h0 h, smul_zero],
      fun h => by rw [Prod.smul_snd, h1 h, smul_zero]⟩

/-- Membership in the degree `n` part of the Koszul algebra, spelled out. -/
theorem mem_deg {n : ℤ} {x : R × R} :
    x ∈ deg R n ↔ (n ≠ 0 → x.1 = 0) ∧ (n ≠ 1 → x.2 = 0) :=
  Iff.rfl

/-- A homogeneous element is a scalar in degree zero, a multiple of `ε` in degree one, or zero. -/
theorem deg_cases {n : ℤ} {x : R × R} (h : x ∈ deg R n) :
    (n = 0 ∧ x.2 = 0) ∨ (n = 1 ∧ x.1 = 0) ∨ x = 0 := by
  obtain ⟨h0, h1⟩ := mem_deg.1 h
  by_cases hn0 : n = 0
  · exact Or.inl ⟨hn0, h1 (by omega)⟩
  · by_cases hn1 : n = 1
    · exact Or.inr (Or.inl ⟨hn1, h0 hn0⟩)
    · exact Or.inr (Or.inr (Prod.ext (h0 hn0) (h1 hn1)))

/-- Scalars have degree zero. -/
theorem scalar_mem_deg (a : R) : (a, (0 : R)) ∈ deg R 0 :=
  mem_deg.2 ⟨fun h => absurd rfl h, fun _ => rfl⟩

/-- Multiples of `ε` have degree one. -/
theorem eps_mem_deg (b : R) : ((0 : R), b) ∈ deg R 1 :=
  mem_deg.2 ⟨fun _ => rfl, fun h => absurd rfl h⟩

/-- The scalar part, as a linear map onto the part of degree zero. -/
def proj0 (R : Type u) [CommRing R] : R × R →ₗ[R] deg R 0 :=
  LinearMap.codRestrict (deg R 0) (LinearMap.inl R R R ∘ₗ LinearMap.fst R R R)
    fun x => scalar_mem_deg x.1

/-- The `ε` part, as a linear map onto the part of degree one. -/
def proj1 (R : Type u) [CommRing R] : R × R →ₗ[R] deg R 1 :=
  LinearMap.codRestrict (deg R 1) (LinearMap.inr R R R ∘ₗ LinearMap.snd R R R)
    fun x => eps_mem_deg x.2

/-- The splitting of an element of the Koszul algebra into its scalar part and its `ε` part. -/
def decomposeHom (R : Type u) [CommRing R] : R × R →+ DirectSum ℤ (fun n => ↥(deg R n)) :=
  (DirectSum.of (fun n => ↥(deg R n)) 0).comp (proj0 R).toAddMonoidHom +
    (DirectSum.of (fun n => ↥(deg R n)) 1).comp (proj1 R).toAddMonoidHom

/-- The Koszul algebra is the direct sum of its parts of degree zero and one. -/
@[instance_reducible]
def decomposition (R : Type u) [CommRing R] : DirectSum.Decomposition (deg R) :=
  DirectSum.Decomposition.ofAddHom _ (decomposeHom R)
    (AddMonoidHom.ext fun x => by
      simp [decomposeHom]
      show ((x.1, 0) : R × R) + (0, x.2) = x
      simp)
    (DirectSum.addHom_ext fun i y => by
      obtain ⟨y, hy⟩ := y
      rcases deg_cases hy with ⟨rfl, h2⟩ | ⟨rfl, h1⟩ | rfl
      · have a : proj0 R y = ⟨y, hy⟩ := Subtype.ext (Prod.ext rfl h2.symm)
        have b : proj1 R y = 0 := Subtype.ext (Prod.ext rfl h2)
        simp [decomposeHom, a, b]
      · have a : proj0 R y = 0 := Subtype.ext (Prod.ext h1 rfl)
        have b : proj1 R y = ⟨y, hy⟩ := Subtype.ext (Prod.ext h1.symm rfl)
        simp [decomposeHom, a, b]
      · simp
        exact (map_zero (DirectSum.of (fun i => ↥(deg R i)) i)).symm)

/-- The Koszul differential `a + bε ↦ cb`. -/
def diff (c : R) : R × R →ₗ[R] R × R where
  toFun x := (c * x.2, 0)
  map_add' a b := Prod.ext (by simp [mul_add]) (by simp)
  map_smul' r a := Prod.ext (by simp; ring) (by simp)

/-- The Koszul differential sends `a + bε` to the scalar `cb`. -/
@[simp] theorem diff_apply (c : R) (x : R × R) : diff c x = (c * x.2, 0) := rfl

/-- The scalar `1` is a left unit for the product of the Koszul algebra. -/
theorem one_mul (x : R × R) : mul (1, 0) x = x :=
  Prod.ext (by simp [mul]) (by simp [mul])

/-- The scalar `1` is a right unit for the product of the Koszul algebra. -/
theorem mul_one (x : R × R) : mul x (1, 0) = x :=
  Prod.ext (by simp [mul]) (by simp [mul])

/-- The product of the Koszul algebra is associative. -/
theorem mul_assoc (x y z : R × R) : mul (mul x y) z = mul x (mul y z) :=
  Prod.ext (by simp only [mul]; ring) (by simp only [mul]; ring)

/-- The product of the Koszul algebra is commutative. -/
theorem mul_comm (x y : R × R) : mul x y = mul y x :=
  Prod.ext (by simp only [mul]; ring) (by simp only [mul]; ring)

/-- The product of the Koszul algebra is additive in its first argument. -/
theorem add_mul (x x' y : R × R) : mul (x + x') y = mul x y + mul x' y :=
  Prod.ext (by simp only [mul, Prod.fst_add, Prod.snd_add]; ring)
    (by simp only [mul, Prod.fst_add, Prod.snd_add]; ring)

/-- The product of the Koszul algebra is additive in its second argument. -/
theorem mul_add (x y y' : R × R) : mul x (y + y') = mul x y + mul x y' :=
  Prod.ext (by simp only [mul, Prod.fst_add, Prod.snd_add]; ring)
    (by simp only [mul, Prod.fst_add, Prod.snd_add]; ring)

/-- The product of the Koszul algebra commutes with scalar multiplication in its first argument. -/
theorem smul_mul (r : R) (x y : R × R) : mul (r • x) y = r • mul x y :=
  Prod.ext (by simp only [mul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (by simp only [mul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

/-- The product of the Koszul algebra commutes with scalar multiplication in its second argument. -/
theorem mul_smul (r : R) (x y : R × R) : mul x (r • y) = r • mul x y :=
  Prod.ext (by simp only [mul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (by simp only [mul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

/-- The Koszul differential squares to zero. -/
theorem diff_diff (c : R) (x : R × R) : diff c (diff c x) = 0 := Prod.ext (by simp) (by simp)

/-- The Koszul differential lowers the degree by one. -/
theorem diff_mem (c : R) {n : ℤ} {x : R × R} (hx : x ∈ deg R n) : diff c x ∈ deg R (n - 1) :=
  mem_deg.2 ⟨fun h => by simp [(mem_deg.1 hx).2 (by omega)], fun _ => rfl⟩

/-- The product of the Koszul algebra adds degrees. -/
theorem mul_mem {p q : ℤ} {x y : R × R} (hx : x ∈ deg R p) (hy : y ∈ deg R q) :
    mul x y ∈ deg R (p + q) := by
  obtain ⟨hx1, hx2⟩ := mem_deg.1 hx
  obtain ⟨hy1, hy2⟩ := mem_deg.1 hy
  refine mem_deg.2 ⟨fun h => ?_, fun h => ?_⟩ <;> simp only [mul]
  · by_cases hp : p = 0
    · rw [hy1 (by omega), mul_zero]
    · rw [hx1 hp, zero_mul]
  · by_cases hp : p = 0
    · rw [hx2 (by omega), hy2 (by omega)]; ring
    · rw [hx1 hp]
      by_cases hp1 : p = 1
      · rw [hy1 (by omega)]; ring
      · rw [hx2 hp1]; ring

/-- The Leibniz rule of the Koszul algebra, with the sign on the second factor's degree. -/
theorem leibniz_right (c : R) {q : ℤ} (x : R × R) {y : R × R} (hy : y ∈ deg R q) :
    diff c (mul x y) = mul x (diff c y) + q.negOnePow • mul (diff c x) y := by
  rcases deg_cases hy with ⟨rfl, h2⟩ | ⟨rfl, h1⟩ | rfl <;>
    refine Prod.ext ?_ ?_ <;> simp [mul, *] <;> ring

/-- The Leibniz rule of the Koszul algebra, with the sign on the first factor's degree. -/
theorem leibniz_left (c : R) {p : ℤ} {x : R × R} (y : R × R) (hx : x ∈ deg R p) :
    diff c (mul x y) = mul (diff c x) y + p.negOnePow • mul x (diff c y) := by
  rcases deg_cases hx with ⟨rfl, h2⟩ | ⟨rfl, h1⟩ | rfl <;>
    refine Prod.ext ?_ ?_ <;> simp [mul, *] <;> ring

/-- The interchange law of the Koszul algebra with its Koszul sign. -/
theorem interchange {p q : ℤ} {x : R × R} (x' y : R × R) {y' : R × R} (hx : x ∈ deg R p)
    (hy' : y' ∈ deg R q) :
    mul (mul x y) (mul x' y') = (p * q).negOnePow • mul (mul x x') (mul y y') := by
  rcases deg_cases hx with ⟨rfl, hx2⟩ | ⟨rfl, hx1⟩ | rfl <;>
  rcases deg_cases hy' with ⟨rfl, hy2⟩ | ⟨rfl, hy1⟩ | rfl <;>
    refine Prod.ext ?_ ?_ <;> simp [mul, *] <;> ring

/-- Graded commutativity of the Koszul algebra. -/
theorem comm_sign {p q : ℤ} {x y : R × R} (hx : x ∈ deg R p) (hy : y ∈ deg R q) :
    mul (mul x y) (1, 0) = (p * q).negOnePow • mul (1, 0) (mul y x) := by
  rcases deg_cases hx with ⟨rfl, hx2⟩ | ⟨rfl, hx1⟩ | rfl <;>
  rcases deg_cases hy with ⟨rfl, hy2⟩ | ⟨rfl, hy1⟩ | rfl <;>
    refine Prod.ext ?_ ?_ <;> simp [mul, *] <;> ring

variable (c : R)

/-- The category with one object whose morphisms are the elements of the Koszul algebra, composed by
its product. -/
instance : Category.{u} (KoszulDG c) where
  Hom _ _ := R × R
  id _ := (1, 0)
  comp f g := mul f g
  id_comp f := one_mul f
  comp_id f := mul_one f
  assoc f g h := mul_assoc f g h

/-- Composition in the Koszul category is the product of the Koszul algebra. -/
@[simp] theorem comp_def {X Y Z : KoszulDG c} (f : X ⟶ Y) (g : Y ⟶ Z) : f ≫ g = mul f g := rfl

/-- The identity of the Koszul category is the scalar `1`. -/
@[simp] theorem id_def (X : KoszulDG c) : 𝟙 X = ((1 : R), (0 : R)) := rfl

/-- The Koszul category is preadditive: morphisms are added as pairs. -/
instance : Preadditive (KoszulDG c) where
  homGroup _ _ := inferInstanceAs (AddCommGroup (R × R))
  add_comp _ _ _ f f' g := add_mul f f' g
  comp_add _ _ _ f g g' := mul_add f g g'

/-- The Koszul category is linear over `R`: scalars act on morphisms as on pairs. -/
instance : Linear R (KoszulDG c) where
  homModule _ _ := inferInstanceAs (Module R (R × R))
  smul_comp _ _ _ r f g := smul_mul r f g
  comp_smul _ _ _ f r g := mul_smul r f g

/-- The Koszul category as a differential graded category: scalars in degree zero, multiples of `ε`
in degree one, and the Koszul differential. -/
instance : ChainDGCategory R (KoszulDG c) where
  homDeg _ _ := deg R
  decomposition _ _ := decomposition R
  d _ _ := diff c
  d_mem hx := diff_mem c hx
  d_d x := diff_diff c x
  id_mem _ := scalar_mem_deg 1
  comp_mem hf hg := mul_mem hf hg
  d_comp f _ hg := leibniz_right c f hg

/-- The differential of the Koszul category sends `a + bε` to the scalar `cb`. -/
@[simp] theorem d_eq (X Y : KoszulDG c) (x : X ⟶ Y) : d X Y x = (c * x.2, 0) := rfl

/-- The morphisms of degree `n` of the Koszul category form the part of degree `n` of the Koszul
algebra. -/
theorem homDeg_eq (X Y : KoszulDG c) (n : ℤ) : homDeg X Y n = deg R n := rfl

/-- The Koszul category as a differential graded symmetric monoidal category: the tensor product of
morphisms is the product of the algebra, and the associator and the braiding are identities. -/
instance : DGSymmetricMonoidalCategory R (KoszulDG c) where
  tensorObj _ _ := .star
  tensorHom := Linear.comp (S := R) (KoszulDG.star : KoszulDG c) .star .star
  tensorHom_mem hf hg := mul_mem hf hg
  d_tensorHom g hf := leibniz_left c g hf
  tensorHom_id _ _ := Prod.ext (by simp [mul]) (by simp [mul])
  tensorHom_comp f' g := fun hf hg' => interchange f' g hf hg'
  associator _ _ _ := Iso.refl _
  associator_mem _ _ _ := (closedDegZero (KoszulDG c)).id_mem _
  associator_naturality f g h := Prod.ext (by simp [mul]; ring) (by simp [mul]; ring)
  braiding _ _ := Iso.refl _
  braiding_mem _ _ := (closedDegZero (KoszulDG c)).id_mem _
  braiding_naturality hf hg := comm_sign hf hg
  pentagon _ _ _ _ := Prod.ext (by simp [mul]) (by simp [mul])
  hexagon _ _ _ := Prod.ext (by simp [mul]) (by simp [mul])
  symmetry _ _ := Prod.ext (by simp [mul]) (by simp [mul])

open DGSymmetricMonoidalCategory

/-- The tensor product of two morphisms of the Koszul category is their product in the Koszul
algebra. -/
@[simp] theorem tensorHom_eq {X X' Y Y' : KoszulDG c} (f : X ⟶ X') (g : Y ⟶ Y') :
    tensorHom f g = mul f g := rfl

/-- A morphism of the Koszul category is closed of degree zero exactly when it is a scalar. -/
theorem closedDegZero_iff {X Y : KoszulDG c} (f : X ⟶ Y) :
    closedDegZero (KoszulDG c) f ↔ f.2 = 0 := by
  constructor
  · rintro ⟨h, -⟩
    exact (mem_deg.1 h).2 (by decide)
  · intro h
    exact ⟨mem_deg.2 ⟨fun h0 => absurd rfl h0, fun _ => h⟩, Prod.ext (by simp [h]) rfl⟩

/-- Two scalars of the Koszul category of `c` are homologous exactly when they differ by a
multiple of `c`: the homology in degree zero is `R ⧸ (c)`. -/
theorem zeroBoundaryRel_iff {X Y : ZeroCycleCategory (KoszulDG c)} (f g : X ⟶ Y) :
    zeroBoundaryRel (KoszulDG c) f g ↔ ∃ b : R, c * b = f.hom.1 - g.hom.1 := by
  constructor
  · rintro ⟨h, -, e⟩
    exact ⟨h.2, congrArg (fun p : R × R => p.1) e⟩
  · rintro ⟨b, hb⟩
    refine ⟨((0 : R), b), eps_mem_deg b, Prod.ext hb ?_⟩
    have hf := (closedDegZero_iff c f.hom).1 f.property
    have hg := (closedDegZero_iff c g.hom).1 g.property
    show (0 : R) = f.hom.2 - g.hom.2
    rw [hf, hg, sub_zero]

end KoszulDG

end CategoryTheory
