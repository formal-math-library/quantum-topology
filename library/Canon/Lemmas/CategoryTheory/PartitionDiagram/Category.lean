import Canon.Lemmas.CategoryTheory.PartitionDiagram.Assoc
import Mathlib.CategoryTheory.Linear.Basic

/-!
# The partition category

The linear combinations of partition diagrams `[n] → [m]` over a commutative ring, composed by
stacking, each closed component of a stack counting as the scalar `t`, are the morphisms of a
linear category with the natural numbers as objects: the partition category with parameter `t`,
whose additive and idempotent completion is Deligne's category of representations of the
symmetric group `S_t`.

## Main definitions and results

* `CategoryTheory.WeightedPartitionCategory.categoryOfWeight`: the category laws for a family
  of weights that does not depend on the bracketing of a triple composite and is one on the
  identity diagrams.
* `CategoryTheory.DeligneCategory.Pre.category`, `preadditive`, `linear`: the partition
  category with parameter `t` is a linear category.
* `CategoryTheory.DeligneCategory.Pre.single_comp_single`: the composite of two diagrams.
-/

universe u

namespace CategoryTheory

namespace PartitionDiagram

variable {n m l : ℕ} {R : Type*} [CommRing R]

/-- The weighted composite of two diagrams with coefficients. -/
theorem linComp_single_single (w : PartitionDiagram n m → PartitionDiagram m l → R)
    (p : PartitionDiagram n m) (q : PartitionDiagram m l) (a b : R) :
    linComp w (Finsupp.single p a) (Finsupp.single q b) =
      Finsupp.single (p.comp q) (w p q * a * b) := by
  unfold linComp
  rw [Finsupp.sum_single_index, Finsupp.sum_single_index]
  · simp
  · simp

/-- The weighted composition vanishes when its first argument does. -/
theorem linComp_zero_left (w : PartitionDiagram n m → PartitionDiagram m l → R)
    (g : PartitionDiagram m l →₀ R) : linComp w 0 g = 0 := by
  simp [linComp]

/-- The weighted composition vanishes when its second argument does. -/
theorem linComp_zero_right (w : PartitionDiagram n m → PartitionDiagram m l → R)
    (f : PartitionDiagram n m →₀ R) : linComp w f 0 = 0 := by
  simp [linComp]

/-- The weighted composition is additive in its first argument. -/
theorem linComp_add_left (w : PartitionDiagram n m → PartitionDiagram m l → R)
    (f f' : PartitionDiagram n m →₀ R) (g : PartitionDiagram m l →₀ R) :
    linComp w (f + f') g = linComp w f g + linComp w f' g := by
  unfold linComp
  rw [Finsupp.sum_add_index']
  · intro p
    simp
  · intro p a a'
    simp only [mul_add, add_mul, Finsupp.single_add, Finsupp.sum_add]

/-- The weighted composition is additive in its second argument. -/
theorem linComp_add_right (w : PartitionDiagram n m → PartitionDiagram m l → R)
    (f : PartitionDiagram n m →₀ R) (g g' : PartitionDiagram m l →₀ R) :
    linComp w f (g + g') = linComp w f g + linComp w f g' := by
  unfold linComp
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun p _ => ?_
  rw [Finsupp.sum_add_index']
  · intro q
    simp
  · intro q b b'
    simp only [mul_add, Finsupp.single_add]

/-- The weighted composition is homogeneous in its first argument. -/
theorem linComp_smul_left (w : PartitionDiagram n m → PartitionDiagram m l → R) (c : R)
    (f : PartitionDiagram n m →₀ R) (g : PartitionDiagram m l →₀ R) :
    linComp w (c • f) g = c • linComp w f g := by
  induction f using Finsupp.induction_linear with
  | zero => simp [linComp_zero_left]
  | add f f' hf hf' => rw [smul_add, linComp_add_left, linComp_add_left, hf, hf', smul_add]
  | single p a =>
    induction g using Finsupp.induction_linear with
    | zero => simp [linComp_zero_right]
    | add g g' hg hg' => rw [linComp_add_right, linComp_add_right, hg, hg', smul_add]
    | single q b =>
      rw [Finsupp.smul_single, linComp_single_single, linComp_single_single, Finsupp.smul_single]
      congr 1
      simp only [smul_eq_mul]
      ring

/-- The weighted composition is homogeneous in its second argument. -/
theorem linComp_smul_right (w : PartitionDiagram n m → PartitionDiagram m l → R) (c : R)
    (f : PartitionDiagram n m →₀ R) (g : PartitionDiagram m l →₀ R) :
    linComp w f (c • g) = c • linComp w f g := by
  induction f using Finsupp.induction_linear with
  | zero => simp [linComp_zero_left]
  | add f f' hf hf' => rw [linComp_add_left, linComp_add_left, hf, hf', smul_add]
  | single p a =>
    induction g using Finsupp.induction_linear with
    | zero => simp [linComp_zero_right]
    | add g g' hg hg' => rw [smul_add, linComp_add_right, linComp_add_right, hg, hg', smul_add]
    | single q b =>
      rw [Finsupp.smul_single, linComp_single_single, linComp_single_single, Finsupp.smul_single]
      congr 1
      simp only [smul_eq_mul]
      ring

end PartitionDiagram

namespace WeightedPartitionCategory

variable {R : Type u} [CommRing R]
  {w : ∀ n m l : ℕ, PartitionDiagram n m → PartitionDiagram m l → R}

open PartitionDiagram

/-- The linear combinations of partition diagrams, composed with the weights `w`, are the
morphisms of a category when the weights of a triple composite do not depend on the
bracketing and the identity diagrams have weight one. -/
@[reducible]
noncomputable def categoryOfWeight
    (hw : ∀ {n m l j : ℕ} (p : PartitionDiagram n m) (q : PartitionDiagram m l)
      (r : PartitionDiagram l j),
      w n m l p q * w n l j (p.comp q) r = w m l j q r * w n m j p (q.comp r))
    (hl : ∀ {n m : ℕ} (p : PartitionDiagram n m), w n n m (identity n) p = 1)
    (hr : ∀ {n m : ℕ} (p : PartitionDiagram n m), w n m m p (identity m) = 1) :
    Category.{u} (WeightedPartitionCategory R w) where
  id_comp {X Y} f := by
    change linComp (w _ _ _) (Finsupp.single (identity X.n) 1) f = f
    induction f using Finsupp.induction_linear with
    | zero => exact linComp_zero_right _ _
    | add f f' hf hf' => rw [linComp_add_right, hf, hf']
    | single q b => rw [linComp_single_single, identity_comp, hl, one_mul, one_mul]
  comp_id {X Y} f := by
    change linComp (w _ _ _) f (Finsupp.single (identity Y.n) 1) = f
    induction f using Finsupp.induction_linear with
    | zero => exact linComp_zero_left _ _
    | add f f' hf hf' => rw [linComp_add_left, hf, hf']
    | single p a => rw [linComp_single_single, comp_identity, hr, one_mul, mul_one]
  assoc {X Y Z W} f g h := by
    change linComp (w _ _ _) (linComp (w _ _ _) f g) h =
      linComp (w _ _ _) f (linComp (w _ _ _) g h)
    induction f using Finsupp.induction_linear with
    | zero => simp only [linComp_zero_left]
    | add f f' hf hf' => simp only [linComp_add_left, hf, hf']
    | single p a =>
      induction g using Finsupp.induction_linear with
      | zero => simp only [linComp_zero_left, linComp_zero_right]
      | add g g' hg hg' => simp only [linComp_add_left, linComp_add_right, hg, hg']
      | single q b =>
        induction h using Finsupp.induction_linear with
        | zero => simp only [linComp_zero_right]
        | add h h' hh hh' => simp only [linComp_add_right, hh, hh']
        | single r c =>
          rw [linComp_single_single, linComp_single_single, linComp_single_single,
            linComp_single_single, comp_assoc]
          congr 1
          calc w _ _ _ (p.comp q) r * (w _ _ _ p q * a * b) * c
              = (w _ _ _ p q * w _ _ _ (p.comp q) r) * (a * b * c) := by ring
            _ = (w _ _ _ q r * w _ _ _ p (q.comp r)) * (a * b * c) := by rw [hw]
            _ = w _ _ _ p (q.comp r) * a * (w _ _ _ q r * b * c) := by ring

end WeightedPartitionCategory

namespace DeligneCategory.Pre

variable {k : Type u} [CommRing k] {t : k}

open PartitionDiagram

/-- The partition category with parameter `t`: the linear combinations of partition diagrams,
a closed component of a composite counting as the scalar `t`. -/
noncomputable instance category : Category.{u} (DeligneCategory.Pre k t) :=
  WeightedPartitionCategory.categoryOfWeight
    (fun p q r => by rw [← pow_add, ← pow_add, loops_add_loops_comp])
    (fun p => by rw [identity_loops, pow_zero])
    (fun p => by rw [loops_identity, pow_zero])

/-- The composite of two diagrams in the partition category. -/
theorem single_comp_single {X Y Z : DeligneCategory.Pre k t}
    (p : PartitionDiagram X.n Y.n) (q : PartitionDiagram Y.n Z.n) (a b : k) :
    @CategoryStruct.comp (DeligneCategory.Pre k t) _ X Y Z (Finsupp.single p a)
      (Finsupp.single q b) = Finsupp.single (p.comp q) (t ^ p.loops q * a * b) :=
  linComp_single_single _ p q a b

/-- The partition category is preadditive: composition is additive in each argument. -/
noncomputable instance preadditive : Preadditive (DeligneCategory.Pre k t) where
  homGroup X Y := inferInstanceAs (AddCommGroup (PartitionDiagram X.n Y.n →₀ k))
  add_comp X Y Z f f' g :=
    linComp_add_left (fun p q => t ^ p.loops q) (n := X.n) (m := Y.n) (l := Z.n) f f' g
  comp_add X Y Z f g g' :=
    linComp_add_right (fun p q => t ^ p.loops q) (n := X.n) (m := Y.n) (l := Z.n) f g g'

/-- The partition category is linear over the ring of coefficients. -/
noncomputable instance linear : Linear k (DeligneCategory.Pre k t) where
  homModule X Y := inferInstanceAs (Module k (PartitionDiagram X.n Y.n →₀ k))
  smul_comp X Y Z c f g :=
    linComp_smul_left (fun p q => t ^ p.loops q) (n := X.n) (m := Y.n) (l := Z.n) c f g
  comp_smul X Y Z f c g :=
    linComp_smul_right (fun p q => t ^ p.loops q) (n := X.n) (m := Y.n) (l := Z.n) c f g

end DeligneCategory.Pre

end CategoryTheory
