/-
Central extensions of surface groups by the integers are residually finite.
-/
import Canon.Surface.ConjugacyProblem.Proofs.ResidualFinite
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Central extensions of surface groups

Let `h` be central of infinite order and generate the kernel of a surjection of `G` onto the group
of a closed orientable surface of positive genus.  The relator of the surface lifts to some `h ^ e`.
In the upper unitriangular matrices modulo `n` the commutator of two elementary matrices is a
given power of the central one, so `G` maps to this finite group with `h` going to the central
generator.  With the residual finiteness of surface groups this makes `G` residually finite.

## Main results

* `Group.residuallyFinite_of_finiteIndex`: residual finiteness ascends along finite index.
* `Group.residuallyFinite_of_surjective_orientableWord`: the central extensions.
-/

open Function Subgroup
open Canon.SurfaceWord (orientableWord)
open scoped commutatorElement

namespace Group

/-- A group with a residually finite subgroup of finite index is residually finite. -/
theorem residuallyFinite_of_finiteIndex {G : Type*} [Group G] (H : Subgroup G) [H.FiniteIndex]
    [ResiduallyFinite H] : ResiduallyFinite G := by
  refine residuallyFinite_iff_exists_finiteIndex.2 fun g hg => ?_
  by_cases hgH : g ∈ H
  · obtain ⟨K, hK⟩ := exists_finiteIndexNormalSubgroup_notMem (⟨g, hgH⟩ : H)
      fun h => hg (congrArg Subtype.val h)
    refine ⟨K.toSubgroup.map H.subtype, ⟨?_⟩, fun h => ?_⟩
    · rw [index_map_subtype]
      exact mul_ne_zero FiniteIndex.index_ne_zero FiniteIndex.index_ne_zero
    · obtain ⟨k, hk, hkg⟩ := h
      exact hK ((Subtype.ext hkg : k = ⟨g, hgH⟩) ▸ hk)
  · exact ⟨H, inferInstance, hgH⟩

variable {n : ℕ}

/-- The upper unitriangular matrix with the entries `a`, `b` and `c`. -/
private def unitriangular (a b c : ZMod n) : Matrix.SpecialLinearGroup (Fin 3) (ZMod n) :=
  ⟨!![1, a, c; 0, 1, b; 0, 0, 1], by simp [Matrix.det_fin_three]⟩

/-- Products of upper unitriangular matrices. -/
private theorem unitriangular_mul (a b c a' b' c' : ZMod n) :
    unitriangular a b c * unitriangular a' b' c' =
      unitriangular (a + a') (b + b') (c + c' + a * b') := by
  refine Subtype.ext ?_
  change !![1, a, c; 0, 1, b; 0, 0, 1] * !![1, a', c'; 0, 1, b'; 0, 0, 1] = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unitriangular, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- The central one-parameter subgroup. -/
private def centralHom (n : ℕ) : Multiplicative (ZMod n) →* Matrix.SpecialLinearGroup (Fin 3) (ZMod n) where
  toFun t := unitriangular 0 0 t.toAdd
  map_one' := Subtype.ext (by simp [unitriangular, Matrix.one_fin_three])
  map_mul' s t := by simp [unitriangular_mul]

/-- The values of the central one-parameter subgroup. -/
private theorem centralHom_apply (t : Multiplicative (ZMod n)) :
    centralHom n t = unitriangular 0 0 t.toAdd := rfl

/-- **Central extensions of surface groups.**  A group with an infinite cyclic central subgroup
whose quotient is the group of a closed orientable surface of positive genus is residually
finite. -/
theorem residuallyFinite_of_surjective_orientableWord {G : Type*} [Group G] {g : ℕ} (hg : g ≠ 0)
    (p : G →* PresentedGroup {orientableWord g}) (hp : Surjective p) (h : G)
    (hker : p.ker = zpowers h) (hcent : ∀ x, Commute h x) (hinf : ¬ IsOfFinOrder h) :
    ResiduallyFinite G := by
  classical
  refine NormalSurfaces.Conjugacy.residuallyFinite_of_separated fun w hw => ?_
  by_cases hpw : p w = 1
  swap
  · have := NormalSurfaces.Conjugacy.residuallyFinite_orientableWord g
    obtain ⟨K, hK⟩ := exists_finiteIndexNormalSubgroup_notMem (p w) hpw
    refine ⟨_ ⧸ K.toSubgroup, inferInstance, inferInstance, (QuotientGroup.mk' K.toSubgroup).comp p,
      fun h => hK ?_⟩
    simpa [FiniteIndexNormalSubgroup.mem_toSubgroup_iff] using h
  obtain ⟨m, rfl⟩ := mem_zpowers_iff.1 (hker ▸ hpw : w ∈ zpowers h)
  choose s hs using fun a => hp (PresentedGroup.of a)
  have hsh : ∀ W, p (FreeGroup.lift s W) = PresentedGroup.mk {orientableWord g} W := fun W =>
    DFunLike.congr_fun (FreeGroup.ext_hom (p.comp (FreeGroup.lift s)) (PresentedGroup.mk _)
      fun a => by simp [hs, PresentedGroup.of]) W
  obtain ⟨e, he⟩ : ∃ e : ℤ, h ^ e = FreeGroup.lift s (orientableWord g) := by
    refine mem_zpowers_iff.1 (hker ▸ ?_)
    rw [MonoidHom.mem_ker, hsh]
    exact PresentedGroup.one_of_mem rfl
  set n := m.natAbs + 1 with hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hg
  let φ : FreeGroup (Fin (k + 1) × Fin 2) →* Matrix.SpecialLinearGroup (Fin 3) (ZMod n) :=
    FreeGroup.lift fun a => if a.1 = 0 then
      (if a.2 = 0 then unitriangular (e : ZMod n) 0 0 else unitriangular 0 1 0) else 1
  let c : Multiplicative ℤ →* Matrix.SpecialLinearGroup (Fin 3) (ZMod n) :=
    (centralHom n).comp (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod n)))
  have hc : ∀ W t, Commute (φ W) (c t) := fun W t => by
    induction W using FreeGroup.induction_on with
    | C1 => simp
    | of a =>
      simp only [φ, c, FreeGroup.lift_apply_of, MonoidHom.comp_apply]
      split_ifs <;>
        first
        | exact Commute.one_left _
        | (simp [Commute, SemiconjBy, centralHom_apply, unitriangular_mul, add_comm])
    | inv_of a ha => simpa using ha.inv_left
    | mul u v hu hv => simpa using hu.mul_left hv
  have hφR : φ (orientableWord (k + 1)) = c (Multiplicative.ofAdd e) := by
    have hX : unitriangular (e : ZMod n) 0 0 * unitriangular 0 1 0 =
        unitriangular 0 0 (e : ZMod n) * (unitriangular 0 1 0 * unitriangular (e : ZMod n) 0 0) := by
      simp [unitriangular_mul]
    rw [orientableWord, map_list_prod, List.map_ofFn, List.ofFn_succ, List.prod_cons,
      List.prod_eq_one fun y hy => ?_, mul_one]
    · simp only [comp_apply, map_commutatorElement, φ, c, FreeGroup.lift_apply_of,
        MonoidHom.comp_apply]
      rw [commutatorElement_def]
      simp [centralHom_apply, hX, mul_assoc]
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
      simp [φ, map_commutatorElement, Fin.succ_ne_zero]
  let Ψ : FreeGroup (Fin (k + 1) × Fin 2) × Multiplicative ℤ →* G :=
    MonoidHom.noncommCoprod (FreeGroup.lift s) (zpowersHom G h) fun W t => by
      simpa using (hcent _).symm.zpow_right _
  let f₀ : FreeGroup (Fin (k + 1) × Fin 2) × Multiplicative ℤ →* _ :=
    MonoidHom.noncommCoprod φ c hc
  -- the words on which the two lifts of the relator agree
  let K : Subgroup (FreeGroup (Fin (k + 1) × Fin 2)) :=
    { carrier := {W | ∃ t, FreeGroup.lift s W = zpowersHom G h t ∧ φ W = c t}
      one_mem' := ⟨1, by simp⟩
      mul_mem' := fun {U V} ⟨t, h₁, h₂⟩ ⟨t', h₁', h₂'⟩ =>
        ⟨t * t', by simp [h₁, h₁', zpow_add], by simp [h₂, h₂']⟩
      inv_mem' := fun {U} ⟨t, h₁, h₂⟩ => ⟨t⁻¹, by simp [h₁], by simp [h₂]⟩ }
  have hK : K.Normal := by
    refine ⟨fun W hW U => ?_⟩
    obtain ⟨t, h₁, h₂⟩ := hW
    refine ⟨t, ?_, ?_⟩
    · rw [map_mul, map_mul, map_inv, h₁, zpowersHom_apply,
        ← ((hcent (FreeGroup.lift s U)).zpow_left t.toAdd).eq, mul_inv_cancel_right]
    · rw [map_mul, map_mul, map_inv, h₂, (hc U t).eq, mul_inv_cancel_right]
  have hN : Subgroup.normalClosure {orientableWord (k + 1)} ≤ K :=
    normalClosure_le_normal (Set.singleton_subset_iff.2 ⟨Multiplicative.ofAdd e, he.symm, hφR⟩)
  have hΨ : Surjective Ψ := fun x => by
    obtain ⟨W, hW⟩ := PresentedGroup.mk_surjective {orientableWord (k + 1)} (p x)
    have : (FreeGroup.lift s W)⁻¹ * x ∈ p.ker := by simp [hsh, hW]
    rw [hker, mem_zpowers_iff] at this
    obtain ⟨t, ht⟩ := this
    exact ⟨(W, Multiplicative.ofAdd t), by simp [Ψ, ht]⟩
  have hle : Ψ.ker ≤ f₀.ker := by
    rintro ⟨W, t⟩ hW
    replace hW : FreeGroup.lift s W * h ^ t.toAdd = 1 := by simpa [Ψ] using hW
    have hWN : W ∈ Subgroup.normalClosure {orientableWord (k + 1)} := by
      refine PresentedGroup.mk_eq_one_iff.1 ?_
      rw [← hsh, eq_inv_of_mul_eq_one_left hW, map_inv, map_zpow,
        show p h = 1 from MonoidHom.mem_ker.1 (hker.symm ▸ mem_zpowers h), one_zpow, inv_one]
    obtain ⟨t', h₁, h₂⟩ := hN hWN
    have : t' * t = 1 := Multiplicative.toAdd.injective
      (injective_zpow_iff_not_isOfFinOrder.2 hinf (by simpa [h₁, zpow_add] using hW))
    simp [f₀, h₂, ← map_mul, this]
  refine ⟨_, inferInstance, inferInstance, Ψ.liftOfSurjective hΨ ⟨f₀, hle⟩, ?_⟩
  have hm : m ≠ 0 := fun h0 => hw (by simp [h0])
  rw [show h ^ m = Ψ (1, Multiplicative.ofAdd m) by simp [Ψ],
    MonoidHom.liftOfRightInverse_comp_apply]
  intro h1
  have h1' : ((m : ℤ) : ZMod n) = 0 := by
    simp only [f₀, MonoidHom.noncommCoprod_apply, map_one, one_mul, c, MonoidHom.comp_apply] at h1
    simpa [centralHom_apply, unitriangular] using
      congrFun (congrFun (congrArg Subtype.val h1) 0) 2
  have := Int.natAbs_le_of_dvd_ne_zero ((ZMod.intCast_zmod_eq_zero_iff_dvd _ n).1 h1') hm
  omega

end Group
