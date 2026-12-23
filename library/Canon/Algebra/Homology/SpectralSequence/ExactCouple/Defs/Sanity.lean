/-
Tests for exact couples.
-/
import Canon.Algebra.Homology.SpectralSequence.ExactCouple.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Tests for `ExactCouple`

* the three exactness laws in the source's form, `Ker j = Im i`, `Ker k = Im j`, `Ker i = Im k`;
  the three composites `j ∘ i`, `k ∘ j`, `i ∘ k` vanish, and so does `d ∘ d` for `d = j ∘ k`;
* if `i` is injective then `k = 0` and `j` is onto; if `i` is bijective then `E = 0`;
* examples: the Bockstein couple `D = ℤ`, `E = ℤ/2`, `i = 2`, `j` the reduction, `k = 0`;
  over any ring, also a noncommutative one, the couple `D = M`, `E = M × M`, `i = 0`,
  `j x = (x, 0)`, `k (x, y) = y`; the couple with `D = M`, `E = 0` and `i` the identity;
* non-examples: with `D = E = ℤ`, each of the triples `(i, j, k) = (0, 0, 1)`, `(1, 0, 0)`,
  `(0, 1, 0)` fails exactly one of the three laws, and `(1, 1, 1)` fails all three.
-/

namespace ExactCoupleSanity

open CategoryTheory

universe u v

section Laws

variable {R : Type u} [Ring R] (C : ExactCouple.{u, v} R)

/-- `Ker j = Im i`. -/
theorem ker_j_eq_range_i : LinearMap.ker C.j.hom = LinearMap.range C.i.hom :=
  LinearMap.exact_iff.mp C.exact_ij

/-- `Ker k = Im j`. -/
theorem ker_k_eq_range_j : LinearMap.ker C.k.hom = LinearMap.range C.j.hom :=
  LinearMap.exact_iff.mp C.exact_jk

/-- `Ker i = Im k`. -/
theorem ker_i_eq_range_k : LinearMap.ker C.i.hom = LinearMap.range C.k.hom :=
  LinearMap.exact_iff.mp C.exact_ki

/-- The composites `j ∘ i`, `k ∘ j` and `i ∘ k` vanish. -/
theorem comp_eq_zero : C.i ≫ C.j = 0 ∧ C.j ≫ C.k = 0 ∧ C.k ≫ C.i = 0 :=
  ⟨ModuleCat.hom_ext (LinearMap.ext C.exact_ij.apply_apply_eq_zero),
    ModuleCat.hom_ext (LinearMap.ext C.exact_jk.apply_apply_eq_zero),
    ModuleCat.hom_ext (LinearMap.ext C.exact_ki.apply_apply_eq_zero)⟩

/-- The map `d = j ∘ k : E ⟶ E` squares to zero. -/
theorem differential_comp_differential : (C.k ≫ C.j) ≫ C.k ≫ C.j = 0 := by
  rw [Category.assoc, ← Category.assoc C.j, (comp_eq_zero C).2.1, Limits.zero_comp,
    Limits.comp_zero]

/-- If `i` is injective then `k = 0` and `j` is onto. -/
theorem k_eq_zero_of_injective_i (h : Function.Injective C.i.hom) :
    C.k = 0 ∧ Function.Surjective C.j.hom := by
  have hk : C.k = 0 := by
    ext e
    exact h ((C.exact_ki.apply_apply_eq_zero e).trans (map_zero _).symm)
  refine ⟨hk, fun e => ?_⟩
  have he : C.k.hom e = 0 := by rw [hk]; rfl
  exact (C.exact_jk e).mp he

/-- If `i` is bijective then `E = 0`. -/
theorem subsingleton_E_of_bijective_i (h : Function.Bijective C.i.hom) : Subsingleton C.E := by
  refine ⟨fun e e' => ?_⟩
  have hk : C.k = 0 := (k_eq_zero_of_injective_i C h.1).1
  have hj : ∀ x, C.j.hom x = 0 := fun x => by
    obtain ⟨y, rfl⟩ := h.2 x
    exact C.exact_ij.apply_apply_eq_zero y
  have h0 : ∀ e : C.E, e = 0 := fun e => by
    have he : C.k.hom e = 0 := by rw [hk]; rfl
    obtain ⟨x, rfl⟩ := (C.exact_jk e).mp he
    exact hj x
  rw [h0 e, h0 e']

end Laws

/-! ### Examples -/

/-- The Bockstein couple of `0 ⟶ ℤ ⟶ ℤ ⟶ ℤ/2 ⟶ 0`: `D = ℤ`, `E = ℤ/2`, `i` is multiplication
by `2`, `j` is the reduction modulo `2` and `k = 0`. -/
def bockstein : ExactCouple.{0, 0} ℤ where
  D := ModuleCat.of ℤ ℤ
  E := ModuleCat.of ℤ (ZMod 2)
  i := ModuleCat.ofHom (LinearMap.lsmul ℤ ℤ 2)
  j := ModuleCat.ofHom (Int.castAddHom (ZMod 2)).toIntLinearMap
  k := 0
  exact_ij := by
    intro x
    change ((x : ℤ) : ZMod 2) = 0 ↔ ∃ y : ℤ, 2 * y = x
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨fun ⟨y, hy⟩ => ⟨y, hy.symm⟩, fun ⟨y, hy⟩ => ⟨y, hy.symm⟩⟩
  exact_jk := by
    intro (e : ZMod 2)
    change (0 : ℤ) = 0 ↔ ∃ x : ℤ, ((x : ℤ) : ZMod 2) = e
    exact ⟨fun _ => ZMod.intCast_surjective e, fun _ => rfl⟩
  exact_ki := by
    intro (x : ℤ)
    change 2 * x = 0 ↔ ∃ _ : ZMod 2, (0 : ℤ) = x
    constructor
    · intro h
      exact ⟨0, by omega⟩
    · rintro ⟨-, rfl⟩
      rfl

/-- In the Bockstein couple the differential `d = j ∘ k` is zero, `i` is not onto and `j` is not
zero. -/
theorem bockstein_facts :
    bockstein.k ≫ bockstein.j = 0 ∧ ¬ Function.Surjective bockstein.i.hom ∧
      bockstein.j ≠ 0 := by
  refine ⟨Limits.zero_comp, fun h => ?_, fun h => ?_⟩
  · obtain ⟨y, hy⟩ := h (show bockstein.D from (1 : ℤ))
    have hy' : (2 : ℤ) * (show ℤ from y) = 1 := hy
    omega
  · have h1 := congrArg (fun f : bockstein.D ⟶ bockstein.E => f.hom (1 : ℤ)) h
    have h2 : ((1 : ℤ) : ZMod 2) = 0 := h1
    exact absurd h2 (by decide)

/-- Over any ring, commutative or not, and for any module `M`: the couple with `D = M`,
`E = M × M`, `i = 0`, `j x = (x, 0)` and `k (x, y) = y`. -/
def split (R : Type u) [Ring R] (M : Type v) [AddCommGroup M] [Module R M] :
    ExactCouple.{u, v} R where
  D := ModuleCat.of R M
  E := ModuleCat.of R (M × M)
  i := 0
  j := ModuleCat.ofHom (LinearMap.inl R M M)
  k := ModuleCat.ofHom (LinearMap.snd R M M)
  exact_ij := by
    intro x
    change (x, (0 : M)) = 0 ↔ ∃ _ : M, (0 : M) = x
    rw [Prod.mk_eq_zero]
    exact ⟨fun h => ⟨0, h.1.symm⟩, fun ⟨_, h⟩ => ⟨h.symm, rfl⟩⟩
  exact_jk := by
    rintro ⟨x, y⟩
    change y = 0 ↔ ∃ z : M, (z, (0 : M)) = (x, y)
    exact ⟨fun h => ⟨x, by rw [h]⟩, fun ⟨_, h⟩ => (congrArg Prod.snd h).symm⟩
  exact_ki := by
    intro x
    change (0 : M) = 0 ↔ ∃ e : M × M, e.2 = x
    exact ⟨fun _ => ⟨(0, x), rfl⟩, fun _ => rfl⟩

/-- The couple `split` exists over the noncommutative ring of `2 × 2` integer matrices, with a
module `E` that is not zero. -/
theorem split_matrix_nontrivial :
    Nontrivial (split (Matrix (Fin 2) (Fin 2) ℤ) (Matrix (Fin 2) (Fin 2) ℤ)).E := by
  change Nontrivial (Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ)
  infer_instance

/-- Over any ring and for any module `M`: the couple with `D = M`, `E = 0` and `i` the
identity. -/
def trivialE (R : Type u) [Ring R] (M : Type v) [AddCommGroup M] [Module R M] :
    ExactCouple.{u, v} R where
  D := ModuleCat.of R M
  E := ModuleCat.of R PUnit
  i := 𝟙 _
  j := 0
  k := 0
  exact_ij := fun x => ⟨fun _ => ⟨x, rfl⟩, fun _ => rfl⟩
  exact_jk := fun _ => ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
  exact_ki := fun _ => ⟨fun h => ⟨0, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩

/-! ### Non-examples -/

/-- No exact couple has `D = E = ℤ` and `(i, j, k) = (0, 0, 1)`: then `Ker j = ℤ` is not
`Im i = 0`. -/
theorem not_exists_zero_zero_one :
    ¬ ∃ C : ExactCouple.{0, 0} ℤ, ∃ (hD : C.D = ModuleCat.of ℤ ℤ) (hE : C.E = ModuleCat.of ℤ ℤ),
      eqToHom hD.symm ≫ C.i ≫ eqToHom hD = 0 ∧ eqToHom hD.symm ≫ C.j ≫ eqToHom hE = 0 ∧
      eqToHom hE.symm ≫ C.k ≫ eqToHom hD = 𝟙 _ := by
  rintro ⟨⟨D, E, i, j, k, hij, hjk, hki⟩, hD, hE, hi, hj, hk⟩
  dsimp only at hD hE
  subst hD hE
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hi hj hk
  subst hi hj
  obtain ⟨y, hy⟩ := (hij (1 : ℤ)).mp rfl
  have hy' : (0 : ℤ) = 1 := hy
  omega

/-- No exact couple has `D = E = ℤ` and `(i, j, k) = (1, 0, 0)`: then `Ker k = ℤ` is not
`Im j = 0`. -/
theorem not_exists_one_zero_zero :
    ¬ ∃ C : ExactCouple.{0, 0} ℤ, ∃ (hD : C.D = ModuleCat.of ℤ ℤ) (hE : C.E = ModuleCat.of ℤ ℤ),
      eqToHom hD.symm ≫ C.i ≫ eqToHom hD = 𝟙 _ ∧ eqToHom hD.symm ≫ C.j ≫ eqToHom hE = 0 ∧
      eqToHom hE.symm ≫ C.k ≫ eqToHom hD = 0 := by
  rintro ⟨⟨D, E, i, j, k, hij, hjk, hki⟩, hD, hE, hi, hj, hk⟩
  dsimp only at hD hE
  subst hD hE
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hi hj hk
  subst hj hk
  obtain ⟨y, hy⟩ := (hjk (1 : ℤ)).mp rfl
  have hy' : (0 : ℤ) = 1 := hy
  omega

/-- No exact couple has `D = E = ℤ` and `(i, j, k) = (0, 1, 0)`: then `Ker i = ℤ` is not
`Im k = 0`. -/
theorem not_exists_zero_one_zero :
    ¬ ∃ C : ExactCouple.{0, 0} ℤ, ∃ (hD : C.D = ModuleCat.of ℤ ℤ) (hE : C.E = ModuleCat.of ℤ ℤ),
      eqToHom hD.symm ≫ C.i ≫ eqToHom hD = 0 ∧ eqToHom hD.symm ≫ C.j ≫ eqToHom hE = 𝟙 _ ∧
      eqToHom hE.symm ≫ C.k ≫ eqToHom hD = 0 := by
  rintro ⟨⟨D, E, i, j, k, hij, hjk, hki⟩, hD, hE, hi, hj, hk⟩
  dsimp only at hD hE
  subst hD hE
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hi hj hk
  subst hi hk
  obtain ⟨y, hy⟩ := (hki (1 : ℤ)).mp rfl
  have hy' : (0 : ℤ) = 1 := hy
  omega

/-- No exact couple has `D = E = ℤ` and `i = j = k = 1`. -/
theorem not_exists_one_one_one :
    ¬ ∃ C : ExactCouple.{0, 0} ℤ, ∃ (hD : C.D = ModuleCat.of ℤ ℤ) (hE : C.E = ModuleCat.of ℤ ℤ),
      eqToHom hD.symm ≫ C.i ≫ eqToHom hD = 𝟙 _ ∧ eqToHom hD.symm ≫ C.j ≫ eqToHom hE = 𝟙 _ ∧
      eqToHom hE.symm ≫ C.k ≫ eqToHom hD = 𝟙 _ := by
  rintro ⟨⟨D, E, i, j, k, hij, hjk, hki⟩, hD, hE, hi, hj, hk⟩
  dsimp only at hD hE
  subst hD hE
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hi hj hk
  subst hi hj
  have h : (1 : ℤ) = 0 := (hij (1 : ℤ)).mpr ⟨1, rfl⟩
  omega

end ExactCoupleSanity
