import Canon.AlgebraicTopology.StableHomotopy.AndersonDual
import Canon.AlgebraicTopology.StableHomotopy.SignTwist
import Canon.Lemmas.StableHomotopy.EulerSign
import Canon.Lemmas.StableHomotopy.FiberVanishing
import Canon.Lemmas.StableHomotopy.HomotopyGroupCommGrp
import Canon.Lemmas.StableHomotopy.PositiveStemCharacter
import Canon.Lemmas.StableHomotopy.SignTwistPeriod
import Canon.Lemmas.StableHomotopy.SuspensionActMap

/-!
# The homotopy groups of the target of theories with reflection structure

The spectrum `Iℤ(1)` has no homotopy in positive degrees, and its `π_0` is the group of periods of
the exponential, by the long exact sequence of `Iℤ(1) → Hℂ → Iℂˣ`. So the spectrum `Σʲ (J^γ)`,
for `J` the spectrum `Iℤ(1)` with the trivial involution, has no homotopy groups above degree `j`,
its group `π_j` is the group of periods, and the generator of `ℤ/2` acts on all its homotopy
groups by the inversion, so that only the trivial class of `π_j` is fixed.
-/

open CategoryTheory

namespace SequentialSpectrum

variable {K : SequentialSpectrum.{0}}

/-- The spectrum `Iℤ(1)` has no homotopy in positive degrees. -/
theorem IsAndersonDual.subsingleton_homotopyGroup_of_pos (h : IsAndersonDual 0 K) (k : ℤ)
    (hk : 0 < k) : Subsingleton (K.homotopyGroup k) := by
  obtain ⟨H, I, θ, ε, f, hH, -, hI, -, ⟨i⟩⟩ := h
  have : Subsingleton ((SequentialSpectrum.suspension^[(0 : ℤ).toNat]
      (SequentialSpectrum.loop^[(-(0 : ℤ)).toNat] (fiber f))).homotopyGroup k) :=
    subsingleton_homotopyGroup_fiber f k (hH.2 k hk.ne')
      (subsingleton_homotopyGroup_of_pos_of_character I ε (fun B => (hI B).1.1) (k + 1) (by omega))
  exact (homotopyGroupMulEquivOfIso i k).toEquiv.subsingleton

/-- The group `π_0 Iℤ(1)` is the group of periods of the exponential. -/
theorem IsAndersonDual.exists_periods (h : IsAndersonDual 0 K) :
    ∃ κ : K.homotopyGroup 0 →* Multiplicative ℂ, Function.Injective κ ∧
      Set.range κ = {ζ | Complex.exp (Multiplicative.toAdd ζ) = 1} := by
  obtain ⟨H, I, θ, ε, f, hH, -, hI, hf, ⟨i⟩⟩ := h
  have hε := injective_character_of_sphereUnit I ε (hI sphereSpectrum).1.1
  let e := homotopyGroupMulEquivOfIso i 0
  refine ⟨(θ.comp (Hom.homotopyGroupMap (fiberProj f) 0)).comp e.toMonoidHom,
    (hH.1.1.comp (injective_homotopyGroupMap_fiberProj f 0
      (subsingleton_homotopyGroup_of_pos_of_character I ε (fun B => (hI B).1.1) (0 + 1)
        (by omega)))).comp e.injective, Set.ext fun ζ => ⟨?_, fun hζ => ?_⟩⟩
  · rintro ⟨z, rfl⟩
    exact (hf _).symm.trans ((congrArg (fun w => ((ε w : ℂˣ) : ℂ))
      (homotopyGroupMap_fiberProj_comp f 0 (e z))).trans (by simp))
  · obtain ⟨x, hx⟩ := hH.1.2 ζ
    have h1 : Hom.homotopyGroupMap f 0 x = 1 := by
      refine hε (Units.ext ?_)
      rw [hf, hx, hζ, map_one, Units.val_one]
    obtain ⟨z, rfl⟩ := exists_homotopyGroupMap_fiberProj_eq f 0 x h1
    exact ⟨e.symm z, (congrArg (fun y => θ (Hom.homotopyGroupMap (fiberProj f) 0 y))
      (e.apply_symm_apply z)).trans hx⟩

end SequentialSpectrum

namespace GSpectrum

variable {J : SequentialSpectrum.{0}}

/-- On every homotopy group of `Σʲ (J^γ)`, for `J` with the trivial involution, the generator of
`ℤ/2` acts by the inversion. -/
theorem homotopyGroupMap_actMap_andersonTarget (J : SequentialSpectrum.{0}) (j : ℕ) (k : ℤ)
    (z : (suspension^[j]
      (gammaTwist ((trivial ℤˣ).obj J))).toSequentialSpectrum.homotopyGroup k) :
    SequentialSpectrum.Hom.homotopyGroupMap
      ((suspension^[j] (gammaTwist ((trivial ℤˣ).obj J))).actMap (-1)) k z = z⁻¹ := by
  induction j generalizing k with
  | zero =>
    obtain ⟨w, rfl⟩ := (SequentialSpectrum.weakEquivalences_loopUnit J k).2 z
    have ha : J.loopUnit ≫ (gammaTwist ((trivial ℤˣ).obj J)).actMap (-1) =
        J.loopUnit ≫ SequentialSpectrum.loopInv J.suspension := rfl
    refine (SequentialSpectrum.Hom.homotopyGroupMap_comp _ _ k w).symm.trans ?_
    refine ((congrArg (fun φ => SequentialSpectrum.Hom.homotopyGroupMap φ k w) ha).trans
      (SequentialSpectrum.Hom.homotopyGroupMap_comp _ _ k w)).trans ?_
    exact SequentialSpectrum.homotopyGroupMap_loopInv _ k _
  | succ j ih =>
    revert z
    rw [Function.iterate_succ_apply', suspension_actMap]
    exact SequentialSpectrum.homotopyGroupMap_suspensionMap_eq_inv _ _ ih k

/-- The target has no homotopy groups above the degree of the suspension. -/
theorem subsingleton_homotopyGroup_andersonTarget (hJ : J.IsAndersonDual 0) (j : ℕ) (k : ℤ)
    (hk : (j : ℤ) < k) :
    Subsingleton ((suspension^[j]
      (gammaTwist ((trivial ℤˣ).obj J))).toSequentialSpectrum.homotopyGroup k) := by
  induction j generalizing k with
  | zero =>
    have := hJ.subsingleton_homotopyGroup_of_pos k (by simpa using hk)
    exact (J.weakEquivalences_loopUnit k).2.subsingleton
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨i, rfl⟩ : ∃ i : ℤ, k = i + 1 := ⟨k - 1, by ring⟩
    have := ih i (by push_cast at hk; omega)
    exact ((suspension^[j] (gammaTwist ((trivial ℤˣ).obj J))).toSequentialSpectrum
      |>.suspensionHomotopyGroupEquiv i).toEquiv.symm.subsingleton

/-- The group of the target in the degree of the suspension is `ℤ(1)`. -/
theorem exists_injective_range_eq_andersonTarget (hJ : J.IsAndersonDual 0) (j : ℕ) :
    ∃ κ : (suspension^[j]
        (gammaTwist ((trivial ℤˣ).obj J))).toSequentialSpectrum.homotopyGroup j →*
          Multiplicative ℂ, Function.Injective κ ∧
      Set.range κ = {ζ | Complex.exp (Multiplicative.toAdd ζ) = 1} :=
  exists_injective_range_eq_iterate_suspension_gammaTwist_trivial hJ.exists_periods j

/-- In the degree of the suspension only the trivial class of the target is fixed by the
involution. -/
theorem eq_one_of_homotopyGroupMap_actMap_eq_andersonTarget (hJ : J.IsAndersonDual 0) (j : ℕ)
    (z : (suspension^[j]
      (gammaTwist ((trivial ℤˣ).obj J))).toSequentialSpectrum.homotopyGroup j)
    (hz : SequentialSpectrum.Hom.homotopyGroupMap
      ((suspension^[j] (gammaTwist ((trivial ℤˣ).obj J))).actMap (-1)) j z = z) : z = 1 := by
  rw [homotopyGroupMap_actMap_andersonTarget, inv_eq_iff_mul_eq_one] at hz
  obtain ⟨κ, hκ, -⟩ := exists_injective_range_eq_andersonTarget hJ j
  exact Complex.eq_one_of_mul_self_eq_one_of_injective κ hκ z hz

end GSpectrum
