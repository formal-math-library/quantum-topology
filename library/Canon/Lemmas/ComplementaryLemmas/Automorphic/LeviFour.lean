import Canon.NumberTheory.Automorphic.TraceFormula.RootDatum
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The Levi subgroups of `GL(4, ℂ)` and the permutation matrices

The Weyl group of `GL(4)` permutes the coordinates of `ℂ⁴`; each standard Levi subgroup acts on
`ℂ⁴`, and this action restricts to characters on its blocks of size one.
-/

noncomputable section

namespace ComplementaryLemmas.LeviFour

open Matrix.GeneralLinearGroup RootPairing

/-- The space `ℂ⁴` on which `GL(4, ℂ)` acts. -/
abbrev Space : Type := Fin 4 → ℂ

/-- A coreflection of `GL(4)` exchanges two coordinates of `𝔞₀ = ℝ⁴`. -/
theorem coreflection_apply (i : {p : Fin 4 × Fin 4 // p.1 ≠ p.2}) (H : Fin 4 → ℝ) (j : Fin 4) :
    (rootPairing 4).coreflection i H j = H (Equiv.swap i.1.1 i.1.2 j) := by
  change H j - (H i.1.1 - H i.1.2) *
    (Pi.single i.1.1 (1 : ℝ) - Pi.single i.1.2 1 : Fin 4 → ℝ) j = _
  rw [Equiv.swap_apply_def, Pi.sub_apply, Pi.single_apply, Pi.single_apply]
  split_ifs <;> simp_all

/-- An element of the Weyl group of `GL(4)` permutes the coordinates of `𝔞₀ = ℝ⁴`. -/
theorem exists_perm (t : (rootPairing 4).weylGroup) : ∃ σ : Equiv.Perm (Fin 4), ∀ H j,
    Equiv.coweightEquiv (rootPairing 4) (rootPairing 4) t.1 H j = H (σ j) := by
  refine weylGroup.induction (rootPairing 4) (pred := fun t _ => ∃ σ : Equiv.Perm (Fin 4),
    ∀ H j, Equiv.coweightEquiv (rootPairing 4) (rootPairing 4) t H j = H (σ j))
    (fun i => ⟨_, coreflection_apply i⟩) ⟨1, fun _ _ => rfl⟩ ?_ t.2
  rintro s t - - ⟨σ, hσ⟩ ⟨τ, hτ⟩
  exact ⟨σ * τ, fun H j => (hτ _ j).trans (hσ H (τ j))⟩

/-- The permutation `σ` of the coordinates that belongs to an element `t` of the Weyl group of
`GL(4)`: `t` sends the `j`-th basis vector of `𝔞₀ = ℝ⁴` to the `σ(j)`-th. -/
def perm (t : (rootPairing 4).weylGroup) : Equiv.Perm (Fin 4) :=
  (exists_perm t).choose

/-- Mathlib's coweight map of `t` is the inverse of the action of `t` on `𝔞₀`. -/
theorem coweightEquiv_apply (t : (rootPairing 4).weylGroup) (H : Fin 4 → ℝ) :
    Equiv.coweightEquiv (rootPairing 4) (rootPairing 4) t.1 H = fun j => H (perm t j) :=
  funext ((exists_perm t).choose_spec H)

theorem perm_eq {t : (rootPairing 4).weylGroup} {σ : Equiv.Perm (Fin 4)}
    (h : ∀ H j, Equiv.coweightEquiv (rootPairing 4) (rootPairing 4) t.1 H j = H (σ j)) :
    perm t = σ := by
  ext1 j
  have h1 := (congrFun (coweightEquiv_apply t (Pi.single (σ j) 1)) j).symm.trans (h _ j)
  by_contra hne
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h1
  exact zero_ne_one h1

/-- Every permutation of the coordinates comes from the Weyl group. -/
theorem exists_perm_eq (σ : Equiv.Perm (Fin 4)) : ∃ t, perm t = σ := by
  refine Equiv.Perm.swap_induction_on σ ⟨1, perm_eq fun _ _ => rfl⟩ fun σ i j hij ⟨t, ht⟩ => ?_
  refine ⟨weylGroup.ofIdx _ ⟨(i, j), hij⟩ * t, perm_eq fun H k => ?_⟩
  change Equiv.coweightEquiv _ _ t.1 ((rootPairing 4).coreflection ⟨(i, j), hij⟩ H) k = _
  rw [coweightEquiv_apply, ht]
  exact coreflection_apply _ H (σ k)

/-- The permutation matrix `w_t ∈ GL(4, ℂ)` of an element `t` of the Weyl group: it sends the
`j`-th basis vector of `ℂ⁴` to the `σ(j)`-th. -/
def matrix (t : (rootPairing 4).weylGroup) : Space ≃L[ℂ] Space :=
  (LinearEquiv.funCongrLeft ℂ ℂ (perm t).symm).toContinuousLinearEquiv

theorem matrix_apply (t : (rootPairing 4).weylGroup) (v : Space) (j : Fin 4) :
    matrix t v j = v ((perm t).symm j) := rfl

theorem matrix_inv_apply (t : (rootPairing 4).weylGroup) (v : Space) (j : Fin 4) :
    (matrix t)⁻¹ v j = v (perm t j) := by
  have h : matrix t (fun j => v (perm t j)) = v := funext fun j => by
    rw [matrix_apply, Equiv.apply_symm_apply]
  have h2 : (matrix t)⁻¹ v = fun j => v (perm t j) :=
    (ContinuousLinearEquiv.symm_apply_eq (matrix t)).2 h.symm
  rw [h2]

/-- The Levi subgroup `M_P ≤ GL(4, ℂ)` of the standard parabolic subgroup of `Θ`: the centraliser
of `𝔞_P`, which acts on `ℂ⁴` by diagonal matrices. -/
def levi (Θ : Set (standardBase 4).support) : Subgroup (Space ≃L[ℂ] Space) where
  carrier := {g | ∀ H ∈ (rootPairing 4).rootVanishingSubspace (Subtype.val '' Θ), ∀ v : Space,
    g (fun i => (H i : ℂ) * v i) = fun i => (H i : ℂ) * g v i}
  one_mem' _ _ _ := rfl
  mul_mem' {a b} ha hb H hH v := by
    change a (b _) = fun i => (H i : ℂ) * a (b v) i
    rw [hb H hH v, ha H hH (b v)]
  inv_mem' {a} ha H hH v := by
    refine (ContinuousLinearEquiv.symm_apply_eq a).2 ?_
    rw [ha H hH]
    exact funext fun i => congrArg ((H i : ℂ) * ·)
      (congrFun (ContinuousLinearEquiv.apply_symm_apply a v).symm i)

/-- The action of `M_P` on `ℂ⁴`. -/
def rep (Θ : Set (standardBase 4).support) : Representation ℂ (levi Θ) Space where
  toFun g := (g : Space ≃L[ℂ] Space).toLinearEquiv.toLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The diagonal matrix with entries `a` in `GL(4, ℂ)`. -/
def diagonal (a : Fin 4 → ℂˣ) : Space ≃L[ℂ] Space :=
  (LinearEquiv.piCongrRight fun i => LinearEquiv.smulOfUnit (a i)).toContinuousLinearEquiv

theorem diagonal_apply (a : Fin 4 → ℂˣ) (v : Space) (i : Fin 4) :
    diagonal a v i = (a i : ℂ) * v i := rfl

/-- Diagonal matrices lie in every standard Levi subgroup. -/
theorem diagonal_mem_levi (a : Fin 4 → ℂˣ) (Θ : Set (standardBase 4).support) :
    diagonal a ∈ levi Θ := fun H _ v => funext fun i => by
  rw [diagonal_apply, diagonal_apply]
  ring

/-- Conjugation by `w_t` permutes the entries of a diagonal matrix. -/
theorem matrix_mul_diagonal (t : (rootPairing 4).weylGroup) (a : Fin 4 → ℂˣ) :
    matrix t * diagonal a * (matrix t)⁻¹ = diagonal (a ∘ (perm t).symm) := by
  refine ContinuousLinearEquiv.ext (funext fun v => funext fun j => ?_)
  change matrix t (diagonal a ((matrix t)⁻¹ v)) j = _
  rw [matrix_apply, diagonal_apply, matrix_inv_apply, Equiv.apply_symm_apply, diagonal_apply]
  rfl

/-- The simple root `e₂ − e₃`. -/
def β₂ : (standardBase 4).support := ⟨⟨(1, 2), by decide⟩, by simp [standardBase]⟩

/-- The simple root `e₃ − e₄`. -/
def β₃ : (standardBase 4).support := ⟨⟨(2, 3), by decide⟩, by simp [standardBase]⟩

theorem mem_vanishing_iff (i : (standardBase 4).support) (H : Fin 4 → ℝ) :
    H ∈ (rootPairing 4).rootVanishingSubspace (Subtype.val '' {i}) ↔ H i.1.1.1 = H i.1.1.2 := by
  simp only [RootPairing.rootVanishingSubspace, Set.image_singleton, Submodule.mem_iInf,
    Set.mem_singleton_iff, forall_eq, LinearMap.mem_ker]
  exact sub_eq_zero

/-- The Weyl element `(a, b, c, c) ↦ (b, c, c, a)` maps `𝔞_P`, `P` of type `(1, 1, 2)`, onto
`𝔞_{P'}`, `P'` of type `(1, 2, 1)`. -/
theorem map_vanishing {t : (rootPairing 4).weylGroup} (ht : perm t = (finRotate 4)⁻¹) :
    ((rootPairing 4).rootVanishingSubspace (Subtype.val '' {β₂})).map
      (Equiv.coweightEquiv (rootPairing 4) (rootPairing 4) t.1).toLinearMap =
        (rootPairing 4).rootVanishingSubspace (Subtype.val '' {β₃}) := by
  have hσ : ∀ j : Fin 4, perm t j = j - 1 := fun j => by rw [ht]; fin_cases j <;> rfl
  refine Submodule.ext fun H => ?_
  rw [Submodule.mem_map, mem_vanishing_iff]
  constructor
  · rintro ⟨H', hH', rfl⟩
    rw [mem_vanishing_iff] at hH'
    change Equiv.coweightEquiv _ _ t.1 H' 2 = Equiv.coweightEquiv _ _ t.1 H' 3
    rw [coweightEquiv_apply]
    change H' (perm t 2) = H' (perm t 3)
    rw [hσ, hσ]
    exact hH'
  · intro hH
    refine ⟨fun j => H (j + 1), (mem_vanishing_iff _ _).2 hH, ?_⟩
    change Equiv.coweightEquiv _ _ t.1 _ = H
    rw [coweightEquiv_apply]
    funext j
    rw [hσ, sub_add_cancel]

end ComplementaryLemmas.LeviFour
