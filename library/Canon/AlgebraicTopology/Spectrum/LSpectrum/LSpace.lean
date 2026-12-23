import Canon.AlgebraicTopology.Operad.Basic
import Canon.Lemmas.LSpace.ContinuousSMul
import Canon.Lemmas.Topology.CompactlyGeneratedMapping
import Canon.Lemmas.LSpace.IsometryFamilies
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.CategoryTheory.Monad.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Category.TopCat.Basic

universe u v

open CategoryTheory WithLp unitInterval Topology AdditionalLemmas

noncomputable section

namespace CoordinateFree

/-- An object of the category `𝒥`: a universe `U`, a real inner-product space of countably
infinite dimension (`IsUniverse`), with the colimit topology of its finite-dimensional subspaces in
the sources.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §2.
See more: May, Operadic tensor products and smash products, §7, opening; Mandell, May, Equivariant
orthogonal spectra and S-modules, Definition 1.1; Nikolaus, Scholze, On topological cyclic homology,
arXiv:1707.01799, Definition II.2.9.
Catalogue: ht-def-space-of-linear-isometries-l-u-u. -/
structure UniverseCat where
  /-- The underlying inner-product space. -/
  carrier : Type u
  [normedAddCommGroup : NormedAddCommGroup carrier]
  [innerProductSpace : InnerProductSpace ℝ carrier]
  [isUniverse : IsUniverse carrier]

attribute [instance] UniverseCat.normedAddCommGroup UniverseCat.innerProductSpace
  UniverseCat.isUniverse

/-- A universe as its underlying space.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §2.
See more: May, Operadic tensor products and smash products, §7, opening; Mandell, May, Equivariant
orthogonal spectra and S-modules, Definition 1.1; Nikolaus, Scholze, On topological cyclic homology,
arXiv:1707.01799, Definition II.2.9.
Catalogue: ht-def-space-of-linear-isometries-l-u-u. -/
instance : CoeSort UniverseCat.{u} (Type u) := ⟨UniverseCat.carrier⟩

variable (U : Type u) [NormedAddCommGroup U] [InnerProductSpace ℝ U]

set_option hygiene false in
/-- `ℒ(n)`. -/
local notation "ℒ(" n ")" => (linearIsometriesOperad U).ops n

namespace LSpace

variable {U} {𝒯 : SpaceSetting}

/-- The inclusion `U → U²`, `u ↦ (0, u)`, of the second summand.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra, §3.1, prose.
Catalogue: ht-def-module-abghr-rigid-space. -/
def inr : U →ₗᵢ[ℝ] PiLp 2 fun _ : Fin 2 => U where
  toFun x := toLp 2 ![0, x]
  map_add' x y := PiLp.ext fun i => by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, PiLp.add_apply, add_zero]
  map_smul' c x := PiLp.ext fun i => by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, RingHom.id_apply, PiLp.smul_apply, smul_zero]
  norm_map' x := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, PiLp.norm_eq_of_L2, Fin.sum_univ_two,
      Fin.isValue, Matrix.cons_val_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_add,
      norm_nonneg, Real.sqrt_sq]

/-- Lexicographic positions are associative: `(i, l, j)` has the same position in
`⊔ᵢ ⊔ₗ Fin (ls (i, l))` as in `⊔_{(i, l)} Fin (ls (i, l))`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra, §3.1, prose.
Catalogue: ht-con-the-free-algebra-monad-t-on-t-l. -/
private theorem finSigmaFinEquiv_assoc_val {k : ℕ} (ms : Fin k → ℕ) (ls : Fin (∑ i, ms i) → ℕ)
    (i : Fin k) (l : Fin (ms i)) (j : Fin (ls (finSigmaFinEquiv ⟨i, l⟩))) :
    (finSigmaFinEquiv (n := ls) ⟨finSigmaFinEquiv ⟨i, l⟩, j⟩ : ℕ) =
      finSigmaFinEquiv (n := fun i => ∑ l, ls (finSigmaFinEquiv ⟨i, l⟩))
        ⟨i, finSigmaFinEquiv (n := fun l => ls (finSigmaFinEquiv ⟨i, l⟩)) ⟨l, j⟩⟩ := by
  let F : ℕ → ℕ := fun r => if h : r < ∑ i, ms i then ls ⟨r, h⟩ else 0
  let M : ℕ → ℕ := fun r => if h : r < k then ms ⟨r, h⟩ else 0
  have hP (i : Fin k) (l : Fin (ms i)) :
      (finSigmaFinEquiv ⟨i, l⟩ : ℕ) = ∑ r ∈ Finset.range i, M r + l := by
    rw [finSigmaFinEquiv_apply, ← Fin.sum_univ_eq_sum_range]
    refine congrArg (· + _) (Finset.sum_congr rfl fun r _ => ?_)
    simp only [M, dif_pos (r.2.trans i.2)]
    rfl
  have hF (r : Fin (∑ i, ms i)) : ls r = F r := by simp only [F, dif_pos r.2]
  have hsplit (a : ℕ) : ∑ r ∈ Finset.range (∑ r ∈ Finset.range a, M r), F r =
      ∑ i' ∈ Finset.range a, ∑ l' ∈ Finset.range (M i'),
        F (∑ r ∈ Finset.range i', M r + l') := by
    induction a with
    | zero => simp only [Finset.range_zero, Finset.sum_empty]
    | succ a ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
  rw [finSigmaFinEquiv_apply (n := fun i => ∑ l, ls (finSigmaFinEquiv ⟨i, l⟩)),
    finSigmaFinEquiv_apply (n := fun l => ls (finSigmaFinEquiv ⟨i, l⟩)), ← add_assoc]
  refine (finSigmaFinEquiv_apply (n := ls) _).trans (congrArg (· + (j : ℕ)) ?_)
  have e1 : ∑ t : Fin (finSigmaFinEquiv ⟨i, l⟩ : ℕ), ls (Fin.castLE (Fin.is_lt _).le t) =
      ∑ r ∈ Finset.range (∑ r ∈ Finset.range i, M r + l), F r := by
    rw [← hP i l, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun t _ => hF _
  refine e1.trans ?_
  rw [Finset.sum_range_add, hsplit]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hM : M t = ms (Fin.castLE i.2.le t) := dif_pos _
    rw [hM, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [hF, hP]
    rfl
  · rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hF, hP]
    rfl

end LSpace

end CoordinateFree
