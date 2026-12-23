import Canon.BMW.MinusForm
import Canon.BMW.MinusRelations
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-!
# The relations and the universal property of the algebra `BWMAlgebra`

The Birman–Wenzl–Murakami algebra `BWMAlgebra R lam δ z n` is presented by the relations (1) to
(7) of Goodman and Hauschild (`BWMAlgebra.Relations`).  This file records them for the generators `BWMAlgebra.g i` and
`BWMAlgebra.e i`, and the universal property of the presentation.

## Main results

* `BWMAlgebra.relations`: the generators `g i`, `e i` satisfy them.
* `BWMAlgebra.lift`: a family with the relations defines an algebra map out of the algebra;
  `BWMAlgebra.algHom_ext`: such a map is determined by its values on the generators;
  `BWMAlgebra.induction`: the generators generate the algebra.
* `BWMAlgebra.heckeChar`: the character `g i ↦ q`, `e i ↦ 0`, for a unit `q` with
  `q - q⁻¹ = -z`; `BWMAlgebra.loopChar`: on two strands, the character `g ↦ λ⁻¹`, `e ↦ δ`, when
  `λ⁻¹ - λ = z (δ - 1)`.
* `BWMAlgebra.smul_e_eq_zero`: the element `λ⁻¹ - λ - z (δ - 1)` of `R` kills every `e i`.
-/

namespace BWMAlgebra

variable {R : Type*} [CommRing R] (lam : Rˣ) (δ z : R) {n : ℕ}

/-- The class of the letter `g i` is the generator `g i`. -/
theorem mk_freeG (i : Fin (n - 1)) :
    mk lam δ z (freeG R n i) = (g lam δ z i : BWMAlgebra R lam δ z n) :=
  rfl

/-- The class of the letter for the inverse of `g i` is the inverse of the generator `g i`. -/
theorem mk_freeGInv (i : Fin (n - 1)) :
    mk lam δ z (freeGInv R n i) = (((g lam δ z i)⁻¹ : (BWMAlgebra R lam δ z n)ˣ) :
      BWMAlgebra R lam δ z n) :=
  rfl

/-- The class of the letter `e i` is the generator `e i`. -/
theorem mk_freeE (i : Fin (n - 1)) : mk lam δ z (freeE R n i) = e lam δ z i :=
  rfl

/-- Two related elements of the free algebra have the same class. -/
theorem mk_eq_of_rel {x y : FreeAlgebra R (Letter n)} (h : Rel R lam δ z n x y) :
    mk lam δ z x = mk lam δ z y :=
  RingQuot.mkAlgHom_rel R h

/-- The generators of the Birman–Wenzl–Murakami algebra satisfy its defining relations. -/
theorem relations : Relations lam δ z (g lam δ z (n := n)) (e lam δ z) where
  e_mul_e i := by
    simpa only [map_mul, map_smul, mk_freeE] using mk_eq_of_rel lam δ z (Rel.e_mul_e i)
  braid i j h := by
    simpa only [map_mul, mk_freeG] using mk_eq_of_rel lam δ z (Rel.braid i j h)
  g_comm i j h := by
    have hd : 2 ≤ Nat.dist i.val j.val := by rw [Nat.dist_eq_sub_of_le (by omega)]; omega
    simpa only [map_mul, mk_freeG] using mk_eq_of_rel lam δ z (Rel.g_comm i j hd)
  g_e_comm i j h := by
    simpa only [map_mul, mk_freeG, mk_freeE] using mk_eq_of_rel lam δ z (Rel.g_e_comm i j h)
  e_comm i j h := by
    have hd : 2 ≤ Nat.dist i.val j.val := by rw [Nat.dist_eq_sub_of_le (by omega)]; omega
    simpa only [map_mul, mk_freeE] using mk_eq_of_rel lam δ z (Rel.e_comm i j hd)
  e_e_e i j h := by
    simpa only [map_mul, mk_freeE] using mk_eq_of_rel lam δ z (Rel.e_e_e i j h)
  g_g_e i j h := by
    simpa only [map_mul, mk_freeG, mk_freeE] using mk_eq_of_rel lam δ z (Rel.g_g_e i j h)
  e_g_g i j h := by
    simpa only [map_mul, mk_freeG, mk_freeE] using mk_eq_of_rel lam δ z (Rel.e_g_g i j h)
  skein i := by
    simpa only [map_sub, map_smul, map_one, mk_freeG, mk_freeGInv, mk_freeE] using
      mk_eq_of_rel lam δ z (Rel.skein i)
  g_mul_e i := by
    simpa only [map_mul, map_smul, mk_freeG, mk_freeE] using
      mk_eq_of_rel lam δ z (Rel.g_mul_e i)
  e_mul_g i := by
    simpa only [map_mul, map_smul, mk_freeG, mk_freeE] using
      mk_eq_of_rel lam δ z (Rel.e_mul_g i)
  e_g_e i j h := by
    simpa only [map_mul, map_smul, mk_freeG, mk_freeE] using
      mk_eq_of_rel lam δ z (Rel.e_g_e i j h)

/-- The inverse of a crossing generator, by the skein relation: `g⁻¹ = g - z (e - 1)`. -/
theorem g_inv_eq (i : Fin (n - 1)) :
    (((g lam δ z i)⁻¹ : (BWMAlgebra R lam δ z n)ˣ) : BWMAlgebra R lam δ z n) =
      (g lam δ z i : BWMAlgebra R lam δ z n) - z • (e lam δ z i - 1) := by
  rw [← (relations lam δ z).skein i, sub_sub_cancel]

/-- The element `λ⁻¹ - λ - z (δ - 1)` of `R` kills every generator `e i`: the condition
`λ⁻¹ - λ = z (δ - 1)` of the source is what allows the `e i` to be torsion free. -/
theorem smul_e_eq_zero (i : Fin (n - 1)) :
    (((lam⁻¹ : Rˣ) : R) - lam - z * (δ - 1)) • e lam δ z i = 0 := by
  have hr := relations lam δ z (n := n)
  have h1 : ((g lam δ z i : BWMAlgebra R lam δ z n) -
      ((g lam δ z i)⁻¹ : (BWMAlgebra R lam δ z n)ˣ)) * e lam δ z i =
      (z * (δ - 1)) • e lam δ z i := by
    rw [hr.skein i, smul_mul_assoc, sub_mul, one_mul, hr.e_mul_e i]
    module
  have h2 : (((g lam δ z i)⁻¹ : (BWMAlgebra R lam δ z n)ˣ) : BWMAlgebra R lam δ z n) *
      e lam δ z i = (lam : R) • e lam δ z i := by
    have h3 := congrArg (fun x => (((g lam δ z i)⁻¹ : (BWMAlgebra R lam δ z n)ˣ) :
      BWMAlgebra R lam δ z n) * x) (hr.g_mul_e i)
    simp only [← mul_assoc, Units.inv_mul, one_mul, mul_smul_comm] at h3
    conv_rhs => rw [h3, smul_smul, Units.mul_inv, one_smul]
  rw [sub_mul, hr.g_mul_e i, h2] at h1
  rw [sub_smul, sub_smul, h1, sub_self]

/-- Induction on the Birman–Wenzl–Murakami algebra: a property that holds for the scalars, for
the generators `g i`, their inverses and the `e i`, and is preserved by sums and products,
holds for every element. -/
theorem induction {C : BWMAlgebra R lam δ z n → Prop}
    (halg : ∀ r : R, C (algebraMap R (BWMAlgebra R lam δ z n) r))
    (hg : ∀ i : Fin (n - 1), C (g lam δ z i : BWMAlgebra R lam δ z n))
    (hginv : ∀ i : Fin (n - 1),
      C (((g lam δ z i)⁻¹ : (BWMAlgebra R lam δ z n)ˣ) : BWMAlgebra R lam δ z n))
    (he : ∀ i : Fin (n - 1), C (e lam δ z i))
    (hadd : ∀ x y, C x → C y → C (x + y)) (hmul : ∀ x y, C x → C y → C (x * y))
    (x : BWMAlgebra R lam δ z n) : C x := by
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective R (Rel R lam δ z n) x
  show C (mk lam δ z y)
  induction y using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact halg r
  | grade1 l =>
    rcases l with i | i | i
    · exact hg i
    · exact hginv i
    · exact he i
  | mul a b ha hb => rw [map_mul]; exact hmul _ _ ha hb
  | add a b ha hb => rw [map_add]; exact hadd _ _ ha hb

/-- The square of a crossing generator, from the skein relation and untwisting:
`g² = 1 - z g + z λ⁻¹ e`. -/
theorem g_mul_g (i : Fin (n - 1)) :
    (g lam δ z i : BWMAlgebra R lam δ z n) * g lam δ z i =
      1 - z • (g lam δ z i : BWMAlgebra R lam δ z n) +
        (z * ((lam⁻¹ : Rˣ) : R)) • e lam δ z i := by
  have h := congrArg (fun x => (g lam δ z i : BWMAlgebra R lam δ z n) * x) (g_inv_eq lam δ z i)
  simp only [Units.mul_inv, mul_sub, mul_smul_comm, mul_one, (relations lam δ z).g_mul_e i] at h
  rw [eq_sub_iff_add_eq] at h
  rw [← h]
  module

/-- With at most one strand there is no generator: every element of the algebra is a scalar. -/
theorem algebraMap_surjective_of_le_one (hn : n ≤ 1) :
    Function.Surjective (algebraMap R (BWMAlgebra R lam δ z n)) := by
  have hempty : ∀ i : Fin (n - 1), False := fun i => by have := i.isLt; omega
  intro x
  induction x using induction with
  | halg r => exact ⟨r, rfl⟩
  | hg i => exact (hempty i).elim
  | hginv i => exact (hempty i).elim
  | he i => exact (hempty i).elim
  | hadd x y hx hy =>
    obtain ⟨r, rfl⟩ := hx
    obtain ⟨s, rfl⟩ := hy
    exact ⟨r + s, map_add _ r s⟩
  | hmul x y hx hy =>
    obtain ⟨r, rfl⟩ := hx
    obtain ⟨s, rfl⟩ := hy
    exact ⟨r * s, map_mul _ r s⟩

/-- On two strands every element of the algebra is a combination of `1`, `g` and `e`. -/
theorem exists_eq_of_two (i : Fin (2 - 1)) (x : BWMAlgebra R lam δ z 2) :
    ∃ a b c : R, x = a • (1 : BWMAlgebra R lam δ z 2) +
      b • (g lam δ z i : BWMAlgebra R lam δ z 2) + c • e lam δ z i := by
  have hi : ∀ k : Fin (2 - 1), k = i := fun k =>
    Fin.ext (by have := k.isLt; have := i.isLt; omega)
  have hge := (relations lam δ z).g_mul_e i
  have heg := (relations lam δ z).e_mul_g i
  have hee := (relations lam δ z).e_mul_e i
  have hgg := g_mul_g lam δ z i
  induction x using induction with
  | halg r =>
    exact ⟨r, 0, 0, by
      rw [zero_smul, zero_smul, add_zero, add_zero, Algebra.algebraMap_eq_smul_one]⟩
  | hg k =>
    rw [hi k]
    exact ⟨0, 1, 0, by rw [zero_smul, zero_smul, one_smul, zero_add, add_zero]⟩
  | hginv k =>
    rw [hi k]
    refine ⟨z, 1, -z, ?_⟩
    rw [g_inv_eq]
    module
  | he k =>
    rw [hi k]
    exact ⟨0, 0, 1, by rw [zero_smul, zero_smul, one_smul, zero_add, zero_add]⟩
  | hmul x y hx hy =>
    obtain ⟨a, b, c, rfl⟩ := hx
    obtain ⟨a', b', c', rfl⟩ := hy
    refine ⟨a * a' + b * b', a * b' + b * a' - b * b' * z,
      a * c' + c * a' + b * b' * (z * ((lam⁻¹ : Rˣ) : R)) +
        (b * c' + c * b') * ((lam⁻¹ : Rˣ) : R) + c * c' * δ, ?_⟩
    simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, hge, heg, hee, hgg]
    module
  | hadd x y hx hy =>
    obtain ⟨a, b, c, rfl⟩ := hx
    obtain ⟨a', b', c', rfl⟩ := hy
    exact ⟨a + a', b + b', c + c', by module⟩

section lift

variable {A : Type*} [Ring A] [Algebra R A] (G : Fin (n - 1) → Aˣ) (E : Fin (n - 1) → A)

/-- The algebra map of the free algebra on the letters which sends the letter `g i` to `G i`,
the letter for the inverse of `g i` to the inverse of `G i` and the letter `e i` to `E i`. -/
def liftFree : FreeAlgebra R (Letter n) →ₐ[R] A :=
  FreeAlgebra.lift R
    (Sum.elim (fun i => (G i : A)) (Sum.elim (fun i => (((G i)⁻¹ : Aˣ) : A)) E) : Letter n → A)

@[simp]
theorem liftFree_freeG (i : Fin (n - 1)) : liftFree G E (freeG R n i) = G i :=
  FreeAlgebra.lift_ι_apply _ _

@[simp]
theorem liftFree_freeGInv (i : Fin (n - 1)) :
    liftFree G E (freeGInv R n i) = (((G i)⁻¹ : Aˣ) : A) :=
  FreeAlgebra.lift_ι_apply _ _

@[simp]
theorem liftFree_freeE (i : Fin (n - 1)) : liftFree G E (freeE R n i) = E i :=
  FreeAlgebra.lift_ι_apply _ _

variable {lam δ z G E}

/-- Distant elements `G i`, `G j` of a family with the relations commute, in either order. -/
theorem Relations.g_comm_of_dist (h : Relations lam δ z G E) (i j : Fin (n - 1))
    (hd : 2 ≤ Nat.dist i.val j.val) : (G i : A) * G j = G j * G i := by
  rcases le_total i.val j.val with hij | hij
  · exact h.g_comm i j (by rw [Nat.dist_eq_sub_of_le hij] at hd; omega)
  · exact (h.g_comm j i (by rw [Nat.dist_eq_sub_of_le_right hij] at hd; omega)).symm

/-- Distant elements `E i`, `E j` of a family with the relations commute, in either order. -/
theorem Relations.e_comm_of_dist (h : Relations lam δ z G E) (i j : Fin (n - 1))
    (hd : 2 ≤ Nat.dist i.val j.val) : E i * E j = E j * E i := by
  rcases le_total i.val j.val with hij | hij
  · exact h.e_comm i j (by rw [Nat.dist_eq_sub_of_le hij] at hd; omega)
  · exact (h.e_comm j i (by rw [Nat.dist_eq_sub_of_le_right hij] at hd; omega)).symm

/-- The universal property of the presentation: units `G i` and elements `E i` of an
`R`-algebra that satisfy the relations define an algebra map from the Birman–Wenzl–Murakami
algebra, which sends `g i` to `G i` and `e i` to `E i`. -/
def lift (h : Relations lam δ z G E) : BWMAlgebra R lam δ z n →ₐ[R] A :=
  RingQuot.liftAlgHom R ⟨liftFree G E, by
    rintro x y (⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩ |
      ⟨i, j, hij, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩ |
      ⟨i, j, hij, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ |
      ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩)
    · simp
    · simp
    · simpa using h.e_mul_e i
    · simpa using h.braid i j hij
    · simpa using h.g_comm_of_dist i j hij
    · simpa using h.g_e_comm i j hij
    · simpa using h.e_comm_of_dist i j hij
    · simpa using h.e_e_e i j hij
    · simpa using h.g_g_e i j hij
    · simpa using h.e_g_g i j hij
    · simpa using h.skein i
    · simpa using h.g_mul_e i
    · simpa using h.e_mul_g i
    · simpa using h.e_g_e i j hij⟩

@[simp]
theorem lift_g (h : Relations lam δ z G E) (i : Fin (n - 1)) :
    lift h (g lam δ z i : BWMAlgebra R lam δ z n) = G i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (liftFree_freeG G E i)

@[simp]
theorem lift_g_inv (h : Relations lam δ z G E) (i : Fin (n - 1)) :
    lift h (((g lam δ z i)⁻¹ : (BWMAlgebra R lam δ z n)ˣ) : BWMAlgebra R lam δ z n) =
      (((G i)⁻¹ : Aˣ) : A) :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (liftFree_freeGInv G E i)

@[simp]
theorem lift_e (h : Relations lam δ z G E) (i : Fin (n - 1)) :
    lift h (e lam δ z i) = E i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (liftFree_freeE G E i)

/-- An algebra map out of the Birman–Wenzl–Murakami algebra is determined by its values on the
generators `g i` and `e i`. -/
theorem algHom_ext {f f' : BWMAlgebra R lam δ z n →ₐ[R] A}
    (hg : ∀ i : Fin (n - 1), f (g lam δ z i : BWMAlgebra R lam δ z n) =
      f' (g lam δ z i : BWMAlgebra R lam δ z n))
    (he : ∀ i : Fin (n - 1), f (e lam δ z i) = f' (e lam δ z i)) : f = f' := by
  refine RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun l => ?_))
  rcases l with i | i | i
  · exact hg i
  · have hu : Units.map (f : BWMAlgebra R lam δ z n →* A) (g lam δ z i) =
        Units.map (f' : BWMAlgebra R lam δ z n →* A) (g lam δ z i) := Units.ext (hg i)
    exact congrArg (fun u : Aˣ => ((u⁻¹ : Aˣ) : A)) hu
  · exact he i

end lift

/-- The character of the Birman–Wenzl–Murakami algebra which sends every `g i` to a unit `q`
with `q - q⁻¹ = -z`, and every `e i` to `0`: it factors through the Hecke algebra quotient. -/
def heckeChar (q : Rˣ) (hq : (q : R) - ((q⁻¹ : Rˣ) : R) = -z) (n : ℕ) :
    BWMAlgebra R lam δ z n →ₐ[R] R :=
  lift (G := fun _ => q) (E := fun _ => 0)
    { e_mul_e := fun _ => by simp
      braid := fun _ _ _ => rfl
      g_comm := fun _ _ _ => rfl
      g_e_comm := fun _ _ _ => by simp
      e_comm := fun _ _ _ => rfl
      e_e_e := fun _ _ _ => by simp
      g_g_e := fun _ _ _ => by simp
      e_g_g := fun _ _ _ => by simp
      skein := fun _ => by rw [hq]; simp
      g_mul_e := fun _ => by simp
      e_mul_g := fun _ => by simp
      e_g_e := fun _ _ _ => by simp }

@[simp]
theorem heckeChar_g (q : Rˣ) (hq : (q : R) - ((q⁻¹ : Rˣ) : R) = -z) (i : Fin (n - 1)) :
    heckeChar lam δ z q hq n (g lam δ z i : BWMAlgebra R lam δ z n) = q :=
  lift_g _ i

@[simp]
theorem heckeChar_e (q : Rˣ) (hq : (q : R) - ((q⁻¹ : Rˣ) : R) = -z) (i : Fin (n - 1)) :
    heckeChar lam δ z q hq n (e lam δ z i) = 0 :=
  lift_e _ i

/-- Two indices of generators on two strands are equal. -/
theorem dist_eq_zero_of_two (i j : Fin (2 - 1)) : Nat.dist i.val j.val = 0 := by
  have hi := i.isLt
  have hj := j.isLt
  rw [Nat.dist_eq_zero (by omega)]

/-- On two strands, when `λ⁻¹ - λ = z (δ - 1)`, the character of the Birman–Wenzl–Murakami
algebra which sends `g` to `λ⁻¹` and `e` to `δ`: the value of the closed-up diagrams. -/
def loopChar (h : ((lam⁻¹ : Rˣ) : R) - lam = z * (δ - 1)) : BWMAlgebra R lam δ z 2 →ₐ[R] R :=
  lift (G := fun _ => lam⁻¹) (E := fun _ => δ)
    { e_mul_e := fun _ => rfl
      braid := fun i j hij => by have := i.isLt; have := j.isLt; omega
      g_comm := fun i j hij => by have := i.isLt; have := j.isLt; omega
      g_e_comm := fun i j hij => by rw [dist_eq_zero_of_two] at hij; omega
      e_comm := fun i j hij => by have := i.isLt; have := j.isLt; omega
      e_e_e := fun i j hij => by rw [dist_eq_zero_of_two] at hij; omega
      g_g_e := fun i j hij => by rw [dist_eq_zero_of_two] at hij; omega
      e_g_g := fun i j hij => by rw [dist_eq_zero_of_two] at hij; omega
      skein := fun _ => by rw [inv_inv, h]; rfl
      g_mul_e := fun _ => rfl
      e_mul_g := fun _ => mul_comm _ _
      e_g_e := fun i j hij => by rw [dist_eq_zero_of_two] at hij; omega }

@[simp]
theorem loopChar_g (h : ((lam⁻¹ : Rˣ) : R) - lam = z * (δ - 1)) (i : Fin (2 - 1)) :
    loopChar lam δ z h (g lam δ z i : BWMAlgebra R lam δ z 2) = ((lam⁻¹ : Rˣ) : R) :=
  lift_g _ i

@[simp]
theorem loopChar_e (h : ((lam⁻¹ : Rˣ) : R) - lam = z * (δ - 1)) (i : Fin (2 - 1)) :
    loopChar lam δ z h (e lam δ z i) = δ :=
  lift_e _ i

end BWMAlgebra
