/-
Matrix units in the image of a representation by matrices over a commutative ring.
-/
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.FiniteType
import Mathlib.Logic.Relation

/-!
# Matrix units in the image of a matrix representation

Let `ρ : A → Matrix B B R` be a map of algebras over a commutative ring `R`, with `B` finite.

* `MatrixRep.single_self_mem_range`: if some elements of `A` act by diagonal matrices whose
  diagonals separate the indices up to units (for `b ≠ b'` one of them has entries at `b` and
  `b'` with an invertible difference), the image of `ρ` contains every diagonal matrix unit.
* `MatrixRep.Link`, `MatrixRep.single_mem_range_of_reflTransGen`: call `b`, `b'` linked when some
  matrix of the image has an invertible entry in row `b'` and column `b`. Then the image contains
  the matrix unit with row `b'` and column `b` whenever a chain of links leads from `b` to `b'`.
* `MatrixRep.mem_range_iff`: if moreover the indices are labelled so that the image consists of
  matrices that vanish between indices with different labels, and indices with the same label are
  joined by chains of links, then the image consists of all such matrices.
* `MatrixRep.injective_of_finrank_eq`: if `A` is a free module whose rank is the number of pairs
  of indices with the same label, `ρ` is injective.
-/

namespace MatrixRep

variable {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A]
  {B : Type*} [Fintype B] [DecidableEq B] (ρ : A →ₐ[R] Matrix B B R)

/-- If elements `L j` of an algebra act by the diagonal matrices with entries `κ j`, and for any
two distinct indices `b`, `b'` some difference `κ j b - κ j b'` is invertible, then every
diagonal matrix unit lies in the image of the algebra. -/
theorem single_self_mem_range {J : Type*} (L : J → A) (κ : J → B → R)
    (hL : ∀ j, ρ (L j) = Matrix.diagonal (κ j))
    (hκ : ∀ b b', b ≠ b' → ∃ j, IsUnit (κ j b - κ j b')) (b : B) :
    Matrix.single b b (1 : R) ∈ ρ.range := by
  classical
  have key : ∀ s : Finset B, b ∉ s →
      ∃ d : B → R, Matrix.diagonal d ∈ ρ.range ∧ d b = 1 ∧ ∀ c ∈ s, d c = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨fun _ => 1, by rw [Matrix.diagonal_one]; exact one_mem _, rfl, by simp⟩
    | insert b' s hb' ih =>
      intro hb
      rw [Finset.mem_insert, not_or] at hb
      obtain ⟨d, hd, hdb, hds⟩ := ih hb.2
      obtain ⟨j, hj⟩ := hκ b b' hb.1
      obtain ⟨u, hu⟩ := hj
      have hmem : Matrix.diagonal (fun c => (↑u⁻¹ : R) * (κ j c - κ j b')) ∈ ρ.range := by
        refine (AlgHom.mem_range ρ).2 ⟨(↑u⁻¹ : R) • (L j - algebraMap R A (κ j b')), ?_⟩
        rw [map_smul, map_sub, hL, AlgHom.commutes]
        ext x y
        by_cases hxy : x = y
        · subst hxy
          simp [Matrix.algebraMap_matrix_apply]
        · simp [Matrix.algebraMap_matrix_apply, hxy]
      refine ⟨fun c => d c * ((↑u⁻¹ : R) * (κ j c - κ j b')), ?_, ?_, ?_⟩
      · have := mul_mem hd hmem
        rwa [Matrix.diagonal_mul_diagonal] at this
      · simp only [hdb, one_mul, ← hu, Units.inv_mul]
      · intro c hc
        rcases Finset.mem_insert.1 hc with rfl | hc
        · simp
        · simp [hds c hc]
  obtain ⟨d, hd, hdb, hds⟩ := key (Finset.univ.erase b) (Finset.notMem_erase b _)
  have hd' : d = Pi.single b 1 := by
    funext c
    by_cases hc : c = b
    · subst hc
      simp [hdb]
    · rw [Pi.single_eq_of_ne hc]
      exact hds c (Finset.mem_erase.2 ⟨hc, Finset.mem_univ c⟩)
  rwa [hd', Matrix.diagonal_single] at hd

/-- Two indices `b`, `b'` are linked by a matrix representation when the matrix of some element
of the algebra has an invertible entry in row `b'` and column `b`. -/
def Link (b b' : B) : Prop :=
  ∃ a, IsUnit (ρ a b' b)

variable {ρ}

/-- If the image of an algebra contains the diagonal matrix units, it contains the matrix unit
with row `b'` and column `b` for every link from `b` to `b'`. -/
theorem single_mem_range_of_link (h : ∀ b, Matrix.single b b (1 : R) ∈ ρ.range) {b b' : B}
    (hl : Link ρ b b') : Matrix.single b' b (1 : R) ∈ ρ.range := by
  obtain ⟨a, u, hu⟩ := hl
  have h1 : Matrix.single b' b' (1 : R) * ρ a * Matrix.single b b (1 : R) ∈ ρ.range :=
    mul_mem (mul_mem (h b') (AlgHom.mem_range_self ρ a)) (h b)
  have h2 := Subalgebra.smul_mem _ h1 (↑u⁻¹ : R)
  rwa [Matrix.single_mul_mul_single, one_mul, mul_one, Matrix.smul_single, smul_eq_mul, ← hu,
    Units.inv_mul] at h2

/-- If the image of an algebra contains the diagonal matrix units, it contains the matrix unit
with row `b'` and column `b` whenever a chain of links leads from `b` to `b'`. -/
theorem single_mem_range_of_reflTransGen (h : ∀ b, Matrix.single b b (1 : R) ∈ ρ.range)
    {b b' : B} (hl : Relation.ReflTransGen (Link ρ) b b') :
    Matrix.single b' b (1 : R) ∈ ρ.range := by
  induction hl with
  | refl => exact h b
  | tail _ hcb' ih =>
    have := mul_mem (single_mem_range_of_link h hcb') ih
    rwa [Matrix.single_mul_single_same, one_mul] at this

/-- **The image of a matrix representation with enough matrix units.** Suppose the image of an
algebra contains the diagonal matrix units, its matrices vanish between indices with different
labels, and indices with the same label are joined by chains of links. Then the image consists
of all matrices that vanish between indices with different labels. -/
theorem mem_range_iff {σ : Type*} (sh : B → σ) (h : ∀ b, Matrix.single b b (1 : R) ∈ ρ.range)
    (hblock : ∀ a b b', sh b ≠ sh b' → ρ a b b' = 0)
    (hconn : ∀ b b', sh b = sh b' → Relation.ReflTransGen (Link ρ) b b') (x : Matrix B B R) :
    x ∈ ρ.range ↔ ∀ b b', sh b ≠ sh b' → x b b' = 0 := by
  classical
  constructor
  · intro hx b b' hbb'
    obtain ⟨a, rfl⟩ := (AlgHom.mem_range ρ).1 hx
    exact hblock a b b' hbb'
  · intro hx
    rw [Matrix.matrix_eq_sum_single x]
    refine sum_mem fun b _ => sum_mem fun b' _ => ?_
    by_cases hbb' : sh b = sh b'
    · have := Subalgebra.smul_mem _
        (single_mem_range_of_reflTransGen h (hconn b' b hbb'.symm)) (x b b')
      rwa [Matrix.smul_single, smul_eq_mul, mul_one] at this
    · rw [hx b b' hbb', Matrix.single_zero]
      exact zero_mem _

/-- **Injectivity by counting.** If the image of a free algebra of finite rank contains the
matrix units between all pairs of indices with the same label, and the rank of the algebra is
the number of these pairs, then the representation is injective. -/
theorem injective_of_finrank_eq [Module.Free R A] [Module.Finite R A] {σ : Type*} (sh : B → σ)
    (hrange : ∀ b b', sh b = sh b' → Matrix.single b b' (1 : R) ∈ ρ.range)
    (hcard : Module.finrank R A = Nat.card {p : B × B // sh p.1 = sh p.2}) :
    Function.Injective ρ := by
  classical
  rcases subsingleton_or_nontrivial R with hR | hR
  · have := Module.subsingleton R A
    exact Function.injective_of_subsingleton _
  rw [Nat.card_eq_fintype_card] at hcard
  let π : Matrix B B R →ₗ[R] ({p : B × B // sh p.1 = sh p.2} → R) :=
    { toFun := fun x p => x p.1.1 p.1.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hsurj : Function.Surjective (π ∘ₗ ρ.toLinearMap) := by
    intro g
    have hmem : ∑ p : {p : B × B // sh p.1 = sh p.2}, g p • Matrix.single p.1.1 p.1.2 (1 : R) ∈
        ρ.range :=
      sum_mem fun p _ => Subalgebra.smul_mem _ (hrange _ _ p.2) _
    obtain ⟨a, ha⟩ := (AlgHom.mem_range ρ).1 hmem
    refine ⟨a, ?_⟩
    funext p'
    change ρ a p'.1.1 p'.1.2 = g p'
    rw [ha, Matrix.sum_apply, Finset.sum_eq_single p']
    · simp
    · intro p _ hp
      have : ¬ (p.1.1 = p'.1.1 ∧ p.1.2 = p'.1.2) := fun h => hp (Subtype.ext (Prod.ext h.1 h.2))
      simp [this]
    · intro hp'
      exact (hp' (Finset.mem_univ p')).elim
  have hinj := (OrzechProperty.bijective_of_surjective_of_finrank_le _ hsurj
    (by rw [hcard, Module.finrank_fintype_fun_eq_card])).1
  exact Function.Injective.of_comp (f := π) hinj

end MatrixRep
