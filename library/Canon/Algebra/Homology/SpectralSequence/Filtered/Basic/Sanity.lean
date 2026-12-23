import Canon.Algebra.Homology.SpectralSequence.Filtered.Basic
import Mathlib.Data.Matrix.Basic

/-!
# Tests for filtered chain complexes

Examples: the filtration by degree and the one-step filtration of any chain complex over any
ring, and their associated graded complexes; a complex of abelian groups with a nonzero
differential on which families that decrease, or that `d` does not preserve, are shown to be no
filtrations.
-/

namespace ChainComplex.Filtration.Sanity

universe v u

open CategoryTheory

/-- The filtration by degree of any chain complex: `F_pA` is `A` in degrees `≤ p` and `0` above
(the brutal truncations of `A`). -/
def byDegree {R : Type u} [Ring R] (A : ChainComplex (ModuleCat.{v} R) ℤ) : A.Filtration where
  piece p n := if n ≤ p then ⊤ else ⊥
  mono p q h n := by
    dsimp only
    split_ifs with h1 h2
    · exact le_rfl
    · omega
    · exact bot_le
    · exact le_rfl
  map_d p i j x hx := by
    by_cases hij : j + 1 = i
    · by_cases hi : i ≤ p
      · rw [if_pos (by omega : j ≤ p)]; exact Submodule.mem_top
      · rw [if_neg hi] at hx
        rw [(Submodule.mem_bot R).1 hx, map_zero]
        exact zero_mem _
    · rw [A.shape i j hij]
      exact zero_mem _

/-- The one-step filtration of any chain complex: `F_pA = A` for `p ≥ 0` and `F_pA = 0` for
`p < 0`. -/
def oneStep {R : Type u} [Ring R] (A : ChainComplex (ModuleCat.{v} R) ℤ) : A.Filtration where
  piece p _ := if 0 ≤ p then ⊤ else ⊥
  mono p q h n := by
    dsimp only
    split_ifs with h1 h2
    · exact le_rfl
    · omega
    · exact bot_le
    · exact le_rfl
  map_d p i j x hx := by
    by_cases hp : 0 ≤ p
    · rw [if_pos hp]; exact Submodule.mem_top
    · rw [if_neg hp] at hx
      rw [(Submodule.mem_bot R).1 hx, map_zero]
      exact zero_mem _

/-- The complex of abelian groups with `ℤ` in every degree, multiplication by `2` from degree
`1` to degree `0`, and all other differentials zero. -/
def twoComplex : ChainComplex (ModuleCat.{0} ℤ) ℤ where
  X _ := ModuleCat.of ℤ ℤ
  d i j := if i = 1 ∧ j = 0 then ModuleCat.ofHom (2 • LinearMap.id) else 0
  shape i j h := by
    rw [if_neg]
    rintro ⟨rfl, rfl⟩
    exact h (by simp)
  d_comp_d' i j k _ _ := by
    split_ifs with h1 h2
    · omega
    · exact Limits.comp_zero
    · exact Limits.zero_comp
    · exact Limits.zero_comp

/-- The coordinate of `twoComplex` in degree `n`: its identification with `ℤ`. -/
def coord (n : ℤ) : twoComplex.X n ≃ₗ[ℤ] ℤ :=
  LinearEquiv.refl ℤ ℤ

theorem coord_d_one_zero (x : twoComplex.X 1) :
    coord 0 ((twoComplex.d 1 0).hom x) = 2 * coord 1 x := by
  obtain ⟨x, rfl⟩ : ∃ z : ℤ, (coord 1).symm z = x := ⟨coord 1 x, (coord 1).symm_apply_apply x⟩
  show (if (1 : ℤ) = 1 ∧ (0 : ℤ) = 0 then ModuleCat.ofHom (2 • LinearMap.id) else 0 :
    ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ).hom x = 2 * x
  rw [if_pos ⟨rfl, rfl⟩]
  simp

section General

variable {R : Type u} [Ring R] {A : ChainComplex (ModuleCat.{v} R) ℤ} (F : A.Filtration)

/-- The source's form of the inclusions: `F_{p-1}A ⊆ F_pA` in every degree. -/
theorem piece_pred_le (p n : ℤ) : F.piece (p - 1) n ≤ F.piece p n :=
  F.mono (by omega) n

/-- Every family of graded submodules with `F_{p-1}A ⊆ F_pA` for all `p` that is closed under
`d` is a filtration: the source's conditions suffice. -/
theorem exists_of_pred_le (P : ℤ → ∀ n, Submodule R (A.X n))
    (hP : ∀ p n, P (p - 1) n ≤ P p n)
    (hd : ∀ p i j, ∀ x ∈ P p i, (A.d i j).hom x ∈ P p j) :
    ∃ G : A.Filtration, G.piece = P :=
  ⟨⟨P, monotone_int_of_le_succ fun p n => by
    have := hP (p + 1) n
    rwa [add_sub_cancel_right] at this, hd⟩, rfl⟩

/-- The differential of `A` carries `F_pA` into itself. -/
theorem d_mem (p i j : ℤ) {x : A.X i} (hx : x ∈ F.piece p i) :
    (A.d i j).hom x ∈ F.piece p j :=
  F.map_d p i j x hx

/-- The differential of the subcomplex `F_pA` is that of `A`: the inclusions `(F_pA)_n ⊆ A_n`
commute with the differentials. -/
theorem subtype_comp_subcomplex_d (p i j : ℤ) :
    (F.piece p j).subtype ∘ₗ ((F.subcomplex p).d i j).hom =
      (A.d i j).hom ∘ₗ (F.piece p i).subtype :=
  rfl

/-- `d⁰` is induced by `d`: the class of `x ∈ (F_pA)_i` goes to the class of `d x`. -/
theorem gr_d_mk (p i j : ℤ) (x : F.piece p i) :
    ((F.gr p).d i j).hom (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (((F.subcomplex p).d i j).hom x) :=
  rfl

/-- Every element of `E⁰_pA` in degree `n` is the class of an element of `(F_pA)_n`. -/
theorem gr_mk_surjective (p n : ℤ) (y : (F.gr p).X n) :
    ∃ x : F.piece p n, (Submodule.Quotient.mk x : (F.gr p).X n) = y :=
  Submodule.Quotient.mk_surjective _ y

/-- The class of `x ∈ (F_pA)_n` in `E⁰_pA` vanishes exactly when `x ∈ (F_{p-1}A)_n`: the
quotient is by `F_{p-1}A`. -/
theorem gr_mk_eq_zero_iff (p n : ℤ) (x : F.piece p n) :
    (Submodule.Quotient.mk x : (F.gr p).X n) = 0 ↔ (x : A.X n) ∈ F.piece (p - 1) n :=
  Submodule.Quotient.mk_eq_zero _

/-- Where `(F_pA)_n = A_n` and `(F_{p-1}A)_n = 0`, the degree `n` part of `E⁰_pA` is `A_n`: the
class of `x` corresponds to `x`. -/
def grEquivOfTopBot (p n : ℤ) (h₁ : F.piece p n = ⊤) (h₀ : F.piece (p - 1) n = ⊥) :
    (F.gr p).X n ≃ₗ[R] A.X n :=
  (Submodule.quotEquivOfEqBot _ (by
    rw [h₀, Submodule.comap_bot, Submodule.ker_subtype])).trans (LinearEquiv.ofTop _ h₁)

theorem grEquivOfTopBot_mk (p n : ℤ) (h₁ : F.piece p n = ⊤) (h₀ : F.piece (p - 1) n = ⊥)
    (x : F.piece p n) :
    grEquivOfTopBot F p n h₁ h₀ (Submodule.Quotient.mk x) = (x : A.X n) :=
  rfl

/-- Where `(F_{p-1}A)_n = (F_pA)_n`, the degree `n` part of `E⁰_pA` vanishes. -/
theorem gr_subsingleton_of_eq (p n : ℤ) (h : F.piece (p - 1) n = F.piece p n) :
    Subsingleton ((F.gr p).X n) := by
  refine Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 fun x _ => ?_)
  rw [Submodule.mem_comap, h]
  exact x.2

end General

section Examples

variable {R : Type u} [Ring R] (A : ChainComplex (ModuleCat.{v} R) ℤ)

/-- The filtration by degree has `(F_pA)_n = A_n` for `n ≤ p`. -/
theorem byDegree_piece_of_le {p n : ℤ} (h : n ≤ p) : (byDegree A).piece p n = ⊤ :=
  if_pos h

/-- The filtration by degree has `(F_pA)_n = 0` for `n > p`. -/
theorem byDegree_piece_of_lt {p n : ℤ} (h : p < n) : (byDegree A).piece p n = ⊥ :=
  if_neg (by omega)

/-- For the filtration by degree, the subcomplex `F_pA` is `A_p` in degree `p`. -/
theorem byDegree_subcomplex_self (p : ℤ) :
    Nonempty (((byDegree A).subcomplex p).X p ≃ₗ[R] A.X p) :=
  ⟨LinearEquiv.ofTop _ (byDegree_piece_of_le A le_rfl)⟩

/-- For the filtration by degree, the subcomplex `F_pA` vanishes in the degrees above `p`. -/
theorem byDegree_subcomplex_of_lt {p n : ℤ} (h : p < n) :
    Subsingleton (((byDegree A).subcomplex p).X n) := by
  have h0 : (byDegree A).piece p n = ⊥ := byDegree_piece_of_lt A h
  have key : ∀ x : (byDegree A).piece p n, x = 0 := fun x =>
    Subtype.ext ((Submodule.mem_bot R).1 (h0 ▸ x.2))
  exact ⟨fun x y => (key x).trans (key y).symm⟩

/-- For the filtration by degree, `E⁰_{p,0}A = A_p`: the degree `p` part of `F_pA/F_{p-1}A` is
`A_p`. -/
theorem byDegree_gr_self (p : ℤ) : Nonempty (((byDegree A).gr p).X p ≃ₗ[R] A.X p) :=
  ⟨grEquivOfTopBot (byDegree A) p p (byDegree_piece_of_le A le_rfl)
    (byDegree_piece_of_lt A (by omega))⟩

/-- For the filtration by degree, `E⁰_{p,q}A = 0` for `q ≠ 0`: `F_pA/F_{p-1}A` vanishes in
every degree `n ≠ p`. -/
theorem byDegree_gr_of_ne {p n : ℤ} (h : n ≠ p) : Subsingleton (((byDegree A).gr p).X n) := by
  refine gr_subsingleton_of_eq (byDegree A) p n ?_
  by_cases hn : n ≤ p
  · rw [byDegree_piece_of_le A hn, byDegree_piece_of_le A (by omega : n ≤ p - 1)]
  · rw [byDegree_piece_of_lt A (by omega : p < n), byDegree_piece_of_lt A (by omega : p - 1 < n)]

/-- For the filtration by degree, the differential `d⁰` of `E⁰A` vanishes. -/
theorem byDegree_gr_d (p i j : ℤ) : ((byDegree A).gr p).d i j = 0 := by
  by_cases hij : j + 1 = i
  · by_cases hi : i = p
    · have := byDegree_gr_of_ne A (by omega : j ≠ p)
      exact ModuleCat.hom_ext (LinearMap.ext fun y => Subsingleton.elim _ _)
    · have := byDegree_gr_of_ne A hi
      exact ModuleCat.hom_ext (LinearMap.ext fun y => by
        rw [Subsingleton.elim y 0, map_zero, map_zero])
  · exact HomologicalComplex.shape _ i j hij

/-- The one-step filtration has `F_pA = A` for `p ≥ 0`. -/
theorem oneStep_piece_of_nonneg {p : ℤ} (h : 0 ≤ p) (n : ℤ) : (oneStep A).piece p n = ⊤ :=
  if_pos h

/-- The one-step filtration has `F_pA = 0` for `p < 0`. -/
theorem oneStep_piece_of_neg {p : ℤ} (h : p < 0) (n : ℤ) : (oneStep A).piece p n = ⊥ :=
  if_neg (by omega)

/-- For the one-step filtration, `E⁰_pA = 0` for `p ≠ 0`. -/
theorem oneStep_gr_of_ne {p : ℤ} (hp : p ≠ 0) (n : ℤ) :
    Subsingleton (((oneStep A).gr p).X n) := by
  refine gr_subsingleton_of_eq (oneStep A) p n ?_
  by_cases h : 0 ≤ p
  · rw [oneStep_piece_of_nonneg A h, oneStep_piece_of_nonneg A (by omega : 0 ≤ p - 1)]
  · rw [oneStep_piece_of_neg A (by omega : p < 0), oneStep_piece_of_neg A (by omega : p - 1 < 0)]

/-- For the one-step filtration, `E⁰_0A` is `A` with its own differential: there are
isomorphisms `E⁰_{0,n}A ≅ A_n` that carry `d⁰` to `d`. -/
theorem oneStep_gr_zero :
    ∃ e : ∀ n, ((oneStep A).gr 0).X n ≃ₗ[R] A.X n,
      ∀ i j (y : ((oneStep A).gr 0).X i),
        e j ((((oneStep A).gr 0).d i j).hom y) = (A.d i j).hom (e i y) := by
  refine ⟨fun n => grEquivOfTopBot (oneStep A) 0 n (oneStep_piece_of_nonneg A le_rfl n)
    (oneStep_piece_of_neg A (by omega) n),
    fun i j y => ?_⟩
  obtain ⟨x, rfl⟩ := gr_mk_surjective (oneStep A) 0 i y
  rfl

/-- The notion is used over a noncommutative ring: for a complex of modules over the ring of
`2 × 2` integer matrices, filtered by degree, `E⁰_{p,0}A = A_p`. -/
theorem byDegree_gr_self_matrix
    (B : ChainComplex (ModuleCat.{0} (Matrix (Fin 2) (Fin 2) ℤ)) ℤ) (p : ℤ) :
    Nonempty (((byDegree B).gr p).X p ≃ₗ[Matrix (Fin 2) (Fin 2) ℤ] B.X p) :=
  byDegree_gr_self B p

/-- In `twoComplex` filtered by degree, `F_0A` has nothing in degree `1`. -/
theorem twoComplex_byDegree_subcomplex_zero_one :
    Subsingleton (((byDegree twoComplex).subcomplex 0).X 1) := by
  have h : (byDegree twoComplex).piece 0 1 = ⊥ := byDegree_piece_of_lt twoComplex (by omega)
  have key : ∀ x : (byDegree twoComplex).piece 0 1, x = 0 := fun x =>
    Subtype.ext ((Submodule.mem_bot ℤ).1 (h ▸ x.2))
  exact ⟨fun x y => (key x).trans (key y).symm⟩

/-- In `twoComplex` filtered by degree, `F_1A` keeps the differential `2 : ℤ → ℤ` from degree
`1` to degree `0`: it is not zero. -/
theorem twoComplex_byDegree_subcomplex_one_d :
    ((byDegree twoComplex).subcomplex 1).d 1 0 ≠ 0 := by
  intro h
  have h1 := subtype_comp_subcomplex_d (byDegree twoComplex) 1 1 0
  rw [h] at h1
  have h2 := LinearMap.congr_fun h1 ⟨(coord 1).symm 1, by
    rw [byDegree_piece_of_le twoComplex (le_refl 1)]; exact Submodule.mem_top⟩
  have h3 : (twoComplex.d 1 0).hom ((coord 1).symm 1) = 0 := h2.symm
  have h4 := coord_d_one_zero ((coord 1).symm 1)
  rw [h3, map_zero, LinearEquiv.apply_symm_apply] at h4
  omega

/-- In `twoComplex` with the one-step filtration, `d⁰` is not zero on `E⁰_0A`: it is induced
by `d`, which is multiplication by `2` from degree `1` to degree `0`. -/
theorem twoComplex_oneStep_gr_d_ne : ((oneStep twoComplex).gr 0).d 1 0 ≠ 0 := by
  intro h
  obtain ⟨e, he⟩ := oneStep_gr_zero twoComplex
  have h1 := he 1 0 ((e 1).symm ((coord 1).symm 1))
  rw [h, LinearEquiv.apply_symm_apply, ModuleCat.hom_zero, LinearMap.zero_apply, map_zero] at h1
  have h4 := coord_d_one_zero ((coord 1).symm 1)
  rw [← h1, map_zero, LinearEquiv.apply_symm_apply] at h4
  omega

/-- A decreasing family of graded submodules is no filtration: on `twoComplex` there is none
with `F_pA = A` for `p ≤ 0` and `F_pA = 0` for `p > 0`. -/
theorem not_exists_decreasing :
    ¬ ∃ F : twoComplex.Filtration, ∀ p n, F.piece p n = if p ≤ 0 then ⊤ else ⊥ := by
  rintro ⟨F, hF⟩
  have h := F.mono (by omega : (0 : ℤ) ≤ 1) 0
  rw [hF 0 0, hF 1 0, if_pos le_rfl, if_neg (by omega)] at h
  have h1 : (coord 0).symm 1 ∈ (⊥ : Submodule ℤ (twoComplex.X 0)) := h Submodule.mem_top
  rw [Submodule.mem_bot, LinearEquiv.map_eq_zero_iff] at h1
  exact one_ne_zero h1

/-- Graded submodules that `d` does not preserve form no filtration: on `twoComplex` there is
none with `(F_0A)_1 = A_1` and `(F_0A)_0 = 0`, since `d 1 = 2 ≠ 0`. -/
theorem not_exists_not_closed :
    ¬ ∃ F : twoComplex.Filtration, F.piece 0 1 = ⊤ ∧ F.piece 0 0 = ⊥ := by
  rintro ⟨F, h1, h0⟩
  have h := F.map_d 0 1 0 ((coord 1).symm 1) (by rw [h1]; exact Submodule.mem_top)
  rw [h0, Submodule.mem_bot] at h
  have h4 := coord_d_one_zero ((coord 1).symm 1)
  rw [h, map_zero, LinearEquiv.apply_symm_apply] at h4
  omega

end Examples

end ChainComplex.Filtration.Sanity
