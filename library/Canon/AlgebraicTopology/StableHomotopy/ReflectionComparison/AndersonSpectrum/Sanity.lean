import Canon.AlgebraicTopology.StableHomotopy.AndersonDual.Sanity
import Canon.Lemmas.FurtherNotions.CharacterDual.ExtPeriods
import Canon.Lemmas.FurtherNotions.CharacterDual.FibreHomotopy
import Canon.Lemmas.FurtherNotions.CharacterDual.FibreHopf
import Canon.Lemmas.FurtherNotions.TheorySpaces.AndersonSpectrum

/-!
# Tests for the Anderson dual of the sphere spectrum

* The choice does not matter: all homotopy fibres of exponential maps are isomorphic, and so is
  every spectrum that is `Iℤ(1)` by its description as a property.
* The group `π_0` is the infinite cyclic group `ℤ(1)` of the periods of the exponential. The other
  groups in degrees above `-2` are trivial, and in lower degrees there are the characters of the
  stable stems.
* In degree `-2` there is such a character, so `Iℤ(1)` is not an Eilenberg–MacLane spectrum. The
  sphere spectrum is not `Iℤ(1)`.
* The universal property (5.17), the exact sequence
  `0 → Ext¹ (π_n B, ℤ(1)) → [B, Σ^{n+1} Iℤ(1)] → Hom (π_{n+1} B, ℤ(1)) → 0`, and its torsion (5.18).
  Both rest on Serre's theorem that the positive stable stems are torsion groups.
-/

namespace FurtherNotions.AndersonSpectrumSanity

open CategoryTheory SequentialSpectrum FurtherNotions.TheorySpaces
open FurtherNotions.CharacterDual (Periods)

/-- The spectra that are `Iℤ(1)` by its description as a property are the spectrum `Iℤ(1)`. -/
theorem nonempty_iso_of_isAndersonDual {J : SequentialSpectrum.{0}} (hJ : J.IsAndersonDual 0) :
    Nonempty (toHomotopyCategory.obj J ≅ toHomotopyCategory.obj andersonDual) :=
  nonempty_iso_andersonDual hJ

/-- The choice does not matter: every homotopy fibre of an exponential map is isomorphic to `Iℤ(1)`.
Its group `π_0` is the group `ℤ(1)` of the periods of the exponential. -/
theorem nonempty_iso_and_exists_periods {J : SequentialSpectrum.{0}} (hJ : IsExponentialFiber J) :
    Nonempty (toHomotopyCategory.obj J ≅ toHomotopyCategory.obj andersonDual) ∧
      ∃ φ : J.homotopyGroup 0 →* Multiplicative ℂ, Function.Injective φ ∧
        Set.range φ = {z | Complex.exp (Multiplicative.toAdd z) = 1} := by
  refine ⟨hJ.nonempty_iso isExponentialFiber_andersonDual, ?_⟩
  obtain ⟨H, I, θ, ε, f, hH, hI, hf, rfl⟩ := hJ
  exact ⟨_, CharacterDual.injective_fiberProj hH.1 hI, CharacterDual.range_fiberProj hH.1 hI hf⟩

/-- The group `π_0` of `Iℤ(1)` is `2πi ℤ`. -/
theorem exists_periods_andersonDual :
    ∃ φ : andersonDual.homotopyGroup 0 →* Multiplicative ℂ, Function.Injective φ ∧
      Set.range φ = {z | ∃ n : ℤ, Multiplicative.toAdd z = n * (2 * Real.pi * Complex.I)} := by
  obtain ⟨-, φ, h1, h2⟩ := nonempty_iso_and_exists_periods isExponentialFiber_andersonDual
  exact ⟨φ, h1, h2.trans (Set.ext fun z => Complex.exp_eq_one_iff)⟩

/-- There are no other homotopy groups in degrees above `-2`. -/
theorem subsingleton_andersonDual {k : ℤ} (hk : -2 < k) (h0 : k ≠ 0) :
    Subsingleton (andersonDual.homotopyGroup k) := by
  obtain ⟨H, I, θ, ε, f, hH, hI, hf, e⟩ := isExponentialFiber_andersonDual
  rw [← e]
  rcases lt_or_gt_of_ne h0 with h | h
  · obtain rfl : k = -1 := by omega
    exact CharacterDual.subsingleton_fiber_neg_one hH.1 hI hf
  · exact CharacterDual.subsingleton_fiber_of_pos hH.1 hI h

/-- In degrees below `-1` the homotopy groups are the characters of the stable stems. -/
theorem nonempty_mulEquiv_andersonDual {j : ℕ} (hj : 1 ≤ j) :
    Nonempty (andersonDual.homotopyGroup (-(j : ℤ) - 1) ≃*
      (sphereSpectrum.{0}.homotopyGroup j →* ℂˣ)) := by
  obtain ⟨H, I, θ, ε, f, hH, hI, hf, e⟩ := isExponentialFiber_andersonDual
  rw [← e]
  exact CharacterDual.nonempty_mulEquiv_fiber f hH.1 hI hj

/-- The spectrum `Iℤ(1)` is not an Eilenberg–MacLane spectrum. -/
theorem nontrivial_andersonDual : Nontrivial (andersonDual.homotopyGroup (-2)) := by
  obtain ⟨H, I, θ, ε, f, hH, hI, hf, e⟩ := isExponentialFiber_andersonDual
  rw [← e]
  exact CharacterDual.nontrivial_fiber_neg_two f hH.1 hI

/-- The sphere spectrum is not `Iℤ(1)`. -/
theorem isEmpty_iso_sphereSpectrum :
    IsEmpty (toHomotopyCategory.obj sphereSpectrum.{0} ≅ toHomotopyCategory.obj andersonDual) := by
  refine ⟨fun i => ?_⟩
  have := subsingleton_andersonDual (k := 1) (by omega) (by omega)
  have := CharacterDual.nontrivial_homotopyGroup_one_sphereSpectrum
  exact not_subsingleton (sphereSpectrum.{0}.homotopyGroup 1)
    (homotopyGroupMulEquivOfIso i 1).toEquiv.subsingleton

/-- **The property that describes `Iℤ(1)`**: the spectra with that property are those isomorphic to
`Iℤ(1)`. -/
theorem _root_.Supplements.isAndersonDual_iff (J : SequentialSpectrum.{0}) :
    J.IsAndersonDual 0 ↔
      Nonempty (toHomotopyCategory.obj J ≅ toHomotopyCategory.obj andersonDual) :=
  ⟨nonempty_iso_andersonDual, fun ⟨e⟩ =>
    isExponentialFiber_andersonDual.isAndersonDual.of_iso e.symm⟩

/-- The suspensions of `Iℤ(1)` have the property that describes them. That the positive stable stems
are torsion groups is Serre's theorem. -/
theorem isAndersonDual_suspension
    (_ : ∀ j : ℕ, 0 < j → IsMulTorsion (sphereSpectrum.{0}.homotopyGroup j)) (m : ℕ) :
    (suspension^[m] andersonDual).IsAndersonDual m := by
  have h := isExponentialFiber_andersonDual.isAndersonDual.iterate_suspension m
  rwa [zero_add] at h

/-- **The universal property (5.17)** of `Σ^m Iℤ(1)`, for `m = n + 1`. The group
`π_m (Σ^m Iℤ(1))` is `ℤ(1)`, and for every spectrum `B` the map
`[B, Σ^m Iℤ(1)] → Hom (π_m B, ℤ(1))` is onto. Its kernel is the group `Ext¹ (π_{m-1} B, ℤ(1))`. -/
theorem exists_exact_ext (m : ℕ) :
    ∃ κ : (suspension^[m] andersonDual).homotopyGroup m ≃* Multiplicative Periods,
      ∀ B : SequentialSpectrum.{0},
        (∀ χ : B.homotopyGroup m →* Multiplicative Periods,
          ∃ g : HomotopyClasses B (suspension^[m] andersonDual),
            κ.toMonoidHom.comp ((hoHomotopyGroupCommGrp m).map g).hom = χ) ∧
        ∃ i : Abelian.Ext (ModuleCat.of ℤ (Additive (B.homotopyGroup (m - 1))))
              (ModuleCat.of ℤ Periods) 1 →+ HomotopyClasses B (suspension^[m] andersonDual),
          Function.Injective i ∧
            ∀ g, (∃ e, i e = g) ↔ ((hoHomotopyGroupCommGrp m).map g).hom = 1 := by
  have h := isAndersonDual_suspension (fun _ => CharacterDual.isMulTorsion_stem) m
  obtain ⟨κ, hinj, hrange, honto⟩ := h.exists_homotopyClasses_eq
  obtain ⟨Φ, hΦ₁, hΦ₂, -⟩ := h.exists_exact
  have hmem (x) : (κ x).toAdd ∈ Periods :=
    CharacterDual.mem_periods_iff.2 (show κ x ∈ {a | Complex.exp (Multiplicative.toAdd a) = 1} from
      hrange ▸ Set.mem_range_self x)
  let κ' : (suspension^[m] andersonDual).homotopyGroup m →* Multiplicative Periods :=
    MonoidHom.mk' (fun x => Multiplicative.ofAdd ⟨(κ x).toAdd, hmem x⟩) fun x y =>
      Subtype.ext (map_mul κ x y)
  have hκ' : Function.Bijective κ' := ⟨fun x y h => hinj (congrArg Subtype.val h), fun p => by
    obtain ⟨x, hx⟩ : Multiplicative.ofAdd p.toAdd.1 ∈ Set.range κ :=
      hrange ▸ CharacterDual.mem_periods_iff.1 p.toAdd.2
    exact ⟨x, Subtype.ext hx⟩⟩
  refine ⟨MulEquiv.ofBijective κ' hκ', fun B => ⟨fun χ => ?_, ?_⟩⟩
  · obtain ⟨g, hg⟩ := honto B ((AddMonoidHom.toMultiplicative Periods.subtype).comp χ)
      fun b => CharacterDual.mem_periods_iff.1 (χ b).toAdd.2
    exact ⟨g, MonoidHom.ext fun b => Subtype.ext (DFunLike.congr_fun hg b)⟩
  · obtain ⟨i, hi, hr⟩ := CharacterDual.exists_injective_ext (Φ B) (hΦ₁ B)
    exact ⟨i, hi, fun g => (hr g).trans (hΦ₂ B g).symm⟩

/-- **The torsion (5.18)**: when `π_{m-1} B` is finitely generated, the classes of finite order in
`[B, Σ^m Iℤ(1)]` are the kernel in the universal property. -/
theorem isOfFinAddOrder_iff (m : ℕ)
    (B : SequentialSpectrum.{0}) [Group.FG (B.homotopyGroup (m - 1))]
    (g : HomotopyClasses B (suspension^[m] andersonDual)) :
    IsOfFinAddOrder g ↔ ((hoHomotopyGroupCommGrp m).map g).hom = 1 :=
  (isAndersonDual_suspension (fun _ => CharacterDual.isMulTorsion_stem) m).isOfFinAddOrder_iff B g

end FurtherNotions.AndersonSpectrumSanity
