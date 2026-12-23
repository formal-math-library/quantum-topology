/-
The sign character of GL(2) over a finite field, and its extension to the stabiliser of a lattice up
to scaling.
-/
import Canon.Lemmas.ComplementaryLemmas.DepthZero.CartanDecomposition
import Mathlib.Algebra.Group.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# The sign character of `GL(2)` over a finite field

The group `GL(2, k)` permutes the points of the projective line over `k`. For a finite field `k` the
sign of these permutations is a character of `GL(2, k)`, trivial on scalars. If `k` has two
elements, `GL(2, k)` is the symmetric group on three letters, and the character is `-1` on the
unipotent elements other than the identity.

For a field `F` with a valuation, finite residue field and ring of integers `𝒪_F`, it gives a
character of the group `F^× GL(2, 𝒪_F)`.

## Main definitions

* `ComplementaryLemmas.DepthZero.sgn k`: the character of `GL(2, k)`.
* `ComplementaryLemmas.DepthZero.latticeGroup F`: the group `F^× GL(2, 𝒪_F)`.
* `ComplementaryLemmas.DepthZero.sgnChar F`: the character of this group.

## Main results

* `ComplementaryLemmas.DepthZero.sgn_upperRightHom_one`
* `ComplementaryLemmas.DepthZero.sgnChar_mk`
-/

noncomputable section

open Matrix ValuativeRel GeneralLinearGroup

namespace ComplementaryLemmas.DepthZero

section Field

variable (k : Type*) [Field k] [Finite k]

open Classical in
/-- The sign of the permutation of the projective line by an element of `GL(2, k)`. -/
def sgn : GL (Fin 2) k →* ℂˣ :=
  letI := Fintype.ofFinite k
  (Units.map (Int.castRingHom ℂ).toMonoidHom).comp
    (Equiv.Perm.sign.comp (MulAction.toPermHom (GL (Fin 2) k) (OnePoint k)))

variable {k}

theorem sgn_eq_one_or (g : GL (Fin 2) k) : sgn k g = 1 ∨ sgn k g = -1 := by
  have h (u : ℤˣ) : Units.map (Int.castRingHom ℂ).toMonoidHom u = 1 ∨
      Units.map (Int.castRingHom ℂ).toMonoidHom u = -1 := by
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact Or.inl (map_one _)
    · exact Or.inr (Units.ext (by simp))
  exact h _

theorem sgn_scalar (a : kˣ) : sgn k (GeneralLinearGroup.scalar (Fin 2) a) = 1 := by
  classical
  let := Fintype.ofFinite k
  have h : MulAction.toPermHom (GL (Fin 2) k) (OnePoint k)
      (GeneralLinearGroup.scalar (Fin 2) a) = 1 := by
    ext p
    cases p with
    | infty => simp [OnePoint.smul_infty_eq_ite]
    | coe x => simp [OnePoint.smul_some_eq_ite]
  change Units.map _ (Equiv.Perm.sign (MulAction.toPermHom _ _ _)) = 1
  rw [h, map_one, map_one]

theorem eq_zero_or_one (hk : Nat.card k = 2) (x : k) : x = 0 ∨ x = 1 := by
  classical
  let := Fintype.ofFinite k
  rw [Nat.card_eq_fintype_card] at hk
  by_contra! h
  have := Finset.card_le_univ ({x, 0, 1} : Finset k)
  rw [hk, Finset.card_insert_of_notMem (by simp [h.1, h.2]),
    Finset.card_insert_of_notMem (by simp)] at this
  simp at this

theorem one_add_one (hk : Nat.card k = 2) : (1 + 1 : k) = 0 := by
  rcases eq_zero_or_one hk (1 + 1) with h | h
  · exact h
  · exact absurd (left_eq_add.1 h.symm) one_ne_zero

/-- Over the field with two elements, the sign of a unipotent element other than the identity is
`-1`. -/
theorem sgn_upperRightHom_one (hk : Nat.card k = 2) : sgn k (upperRightHom 1) = -1 := by
  classical
  let := Fintype.ofFinite k
  have h : MulAction.toPermHom (GL (Fin 2) k) (OnePoint k) (upperRightHom 1) =
      Equiv.swap ((0 : k) : OnePoint k) ((1 : k) : OnePoint k) := by
    ext p
    cases p with
    | infty => simp [OnePoint.smul_infty_eq_ite, Equiv.swap_apply_of_ne_of_ne]
    | coe x =>
      rcases eq_zero_or_one hk x with rfl | rfl
      · simp [OnePoint.smul_some_eq_ite]
      · simp [OnePoint.smul_some_eq_ite, one_add_one hk]
  change Units.map _ (Equiv.Perm.sign (MulAction.toPermHom _ _ _)) = -1
  rw [h, Equiv.Perm.sign_swap (by simp)]
  exact Units.ext (by simp)

end Field

variable (F : Type*) [Field F]

theorem commute_scalar (g : GL (Fin 2) F) (a : Fˣ) :
    Commute g (GeneralLinearGroup.scalar (Fin 2) a) :=
  Subgroup.mem_center_iff.1 (center_eq_range_scalar (n := Fin 2) (R := F) ▸ ⟨a, rfl⟩) g

variable [ValuativeRel F]

/-- An integral matrix with integral inverse, times a scalar. -/
def prodHom : GL (Fin 2) 𝒪[F] × Fˣ →* GL (Fin 2) F :=
  MonoidHom.noncommCoprod incl (GeneralLinearGroup.scalar (Fin 2)) fun k a =>
    commute_scalar F (incl k) a

theorem prodHom_apply (k : GL (Fin 2) 𝒪[F]) (a : Fˣ) :
    prodHom F (k, a) = incl k * GeneralLinearGroup.scalar (Fin 2) a := rfl

/-- The group `F^× GL(2, 𝒪_F)`, which stabilises the lattice `𝒪_F²` up to scaling. -/
def latticeGroup : Subgroup (GL (Fin 2) F) := (prodHom F).range

/-- The reduction of integral matrices. -/
abbrev red : GL (Fin 2) 𝒪[F] →* GL (Fin 2) 𝓀[F] :=
  GeneralLinearGroup.map (IsLocalRing.residue 𝒪[F])

variable {F} in
theorem incl_injective : Function.Injective (incl (F := F)) :=
  Units.map_injective fun _ _ h => Matrix.map_injective Subtype.val_injective h

theorem sgn_red_of_prodHom [Finite 𝓀[F]] {p : GL (Fin 2) 𝒪[F] × Fˣ} (hp : prodHom F p = 1) :
    sgn 𝓀[F] (red F p.1) = 1 := by
  obtain ⟨k, a⟩ := p
  have h : incl k = (GeneralLinearGroup.scalar (Fin 2) a)⁻¹ := eq_inv_of_mul_eq_one_left hp
  have hk : k ∈ Subgroup.center (GL (Fin 2) 𝒪[F]) := Subgroup.mem_center_iff.2 fun g =>
    incl_injective (by rw [map_mul, map_mul, h]; exact (commute_scalar F (incl g) a).inv_right)
  rw [center_eq_range_scalar] at hk
  obtain ⟨u, rfl⟩ := hk
  have hu : red F (GeneralLinearGroup.scalar (Fin 2) u) =
      GeneralLinearGroup.scalar (Fin 2) (Units.map (IsLocalRing.residue 𝒪[F]).toMonoidHom u) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hu, sgn_scalar]

/-- The sign character of `GL(2)` over the residue field, on `F^× GL(2, 𝒪_F)`. -/
def sgnChar [Finite 𝓀[F]] : latticeGroup F →* ℂˣ :=
  (prodHom F).rangeRestrict.liftOfSurjective (prodHom F).rangeRestrict_surjective
    ⟨((sgn 𝓀[F]).comp (red F)).comp (MonoidHom.fst _ _), fun _ hp =>
      sgn_red_of_prodHom F (congrArg Subtype.val hp)⟩

theorem sgnChar_mk [Finite 𝓀[F]] (k : GL (Fin 2) 𝒪[F]) (a : Fˣ) {g : latticeGroup F}
    (hg : (g : GL (Fin 2) F) = incl k * GeneralLinearGroup.scalar (Fin 2) a) :
    sgnChar F g = sgn 𝓀[F] (red F k) := by
  obtain rfl : (prodHom F).rangeRestrict (k, a) = g := Subtype.ext hg.symm
  exact MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _

end ComplementaryLemmas.DepthZero
