import Canon.AlgebraicTopology.StableHomotopy.AndersonDual
import Canon.AlgebraicTopology.StableHomotopy.TypeP
import Canon.Lemmas.StableHomotopy.FiberSequence
import Canon.Lemmas.StableHomotopy.StemCharacter
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The torsor that a theory assigns to one manifold

One closed manifold of dimension `m` gives a map from the suspension `Σᵐ S` of the sphere spectrum,
and a theory assigns to it the classes of the homotopy fibre over the unit class.  When there is an
Anderson dual, `π_{m+1} (Σᵐ S)` is a torsion group, so there is no monodromy, and these classes are
a torsor under `ℤ(1)`: the fibre of the exponential over any complex number that is not zero.

## Main results

* `Checks.OneManifold.isOfFinOrder_sphere`: the elements of `π_j S` have finite order for `j > 0`.
* `Checks.OneManifold.loopMap_eq_one`: a theory has no monodromy on one manifold.
* `Checks.OneManifold.exists_bijOn_exp_fiber`: the classes over the unit class are the torsor of a
  complex number.
-/

open CategoryTheory SequentialSpectrum

namespace Checks.OneManifold

/-- An element of a commutative group without characters in `ℂ` has finite order. -/
theorem isOfFinOrder_of_subsingleton {K : Type*} [CommGroup K]
    (h : Subsingleton (K →* Multiplicative ℂ)) (x : K) : IsOfFinOrder x := by
  by_contra hx
  have hinj := injective_zpow_iff_not_isOfFinOrder.2 hx
  obtain ⟨χ, hχ⟩ := (Module.Baer.of_divisible ℂ).extension_property_addMonoidHom
    (zmultiplesHom (Additive K) (Additive.ofMul x)) hinj (Int.castAddHom ℂ)
  have h1 : χ (Additive.ofMul x) = 1 := by
    have h2 := DFunLike.congr_fun hχ 1
    simpa using h2
  have h3 : (AddMonoidHom.toMultiplicativeRight χ : K →* Multiplicative ℂ) = 1 :=
    Subsingleton.elim _ _
  have h4 := DFunLike.congr_fun h3 x
  exact one_ne_zero (h1.symm.trans (congrArg Multiplicative.toAdd h4))

/-- When there is an Anderson dual, every element of a homotopy group of the sphere spectrum in a
positive degree has finite order. -/
theorem isOfFinOrder_sphere {i : ℤ} {J : SequentialSpectrum.{0}} (hJ : J.IsAndersonDual i) {j : ℕ}
    (hj : 0 < j) (x : sphereSpectrum.{0}.homotopyGroup j) : IsOfFinOrder x := by
  obtain ⟨H, -, θ, -, -, hH, hR, -⟩ := hJ
  obtain ⟨e⟩ := nonempty_mulEquiv_homotopyGroup_neg_character H θ hR j
  have := hH.2 (-(j : ℤ)) (by omega)
  exact isOfFinOrder_of_subsingleton e.symm.injective.subsingleton x

variable {m : ℕ} {A Y : GSpectrum.{0} ℤˣ}

/-- When there is an Anderson dual and the spectrum that underlies `A` is the suspension `Σᵐ S` of
the sphere spectrum, every element of `π_m (ΩA)`, that is, of `π_{m+1} A`, has finite order. -/
theorem isOfFinOrder_loop {i : ℤ} {J : SequentialSpectrum.{0}} (hJ : J.IsAndersonDual i)
    (eA : toHomotopyCategory.obj A.toSequentialSpectrum ≅
      toHomotopyCategory.obj (suspension^[m] sphereSpectrum.{0}))
    (v : A.toSequentialSpectrum.loop.homotopyGroup m) : IsOfFinOrder v := by
  obtain ⟨e⟩ := nonempty_mulEquiv_homotopyGroup_iterate_suspension sphereSpectrum.{0} m (1 : ℕ)
  obtain ⟨c⟩ := nonempty_mulEquiv_homotopyGroup_of_eq (suspension^[m] sphereSpectrum.{0})
    (show (m : ℤ) + 1 = ((1 : ℕ) : ℤ) + m by push_cast; ring)
  let f := ((A.toSequentialSpectrum.loopHomotopyGroupEquiv m).trans
    (((hoHomotopyGroupCommGrp (m + 1)).mapIso eA).commGroupIsoToMulEquiv.trans (c.trans e)))
  exact f.symm_apply_apply v ▸
    f.symm.toMonoidHom.isOfFinOrder (isOfFinOrder_sphere hJ one_pos (f v))

/-- There is no monodromy on one manifold: when there is an Anderson dual, the spectrum that
underlies `A` is `Σᵐ S`, and `π_m (ΩY)` is the group `ℤ(1)` of periods of the exponential, a map
from `A` to `Y` is trivial on `π_m (ΩA)`. -/
theorem loopMap_eq_one {i : ℤ} {J : SequentialSpectrum.{0}} (hJ : J.IsAndersonDual i)
    (eA : toHomotopyCategory.obj A.toSequentialSpectrum ≅
      toHomotopyCategory.obj (suspension^[m] sphereSpectrum.{0})) (p : A ⟶ Y)
    {κ : Y.toSequentialSpectrum.loop.homotopyGroup m →* Multiplicative ℂ}
    (hκ : Function.Injective κ) (v : A.toSequentialSpectrum.loop.homotopyGroup m) :
    (loopMap p.hom).homotopyGroupMap m v = 1 := by
  obtain ⟨k, hk, hv⟩ := isOfFinOrder_iff_pow_eq_one.1
    ((κ.comp ((loopMap p.hom).homotopyGroupMap m)).isOfFinOrder (isOfFinOrder_loop hJ eA v))
  refine hκ ((Multiplicative.toAdd.injective ?_).trans (map_one κ).symm)
  have h := congrArg Multiplicative.toAdd hv
  rw [toAdd_pow, toAdd_one, nsmul_eq_mul] at h
  exact (mul_eq_zero.1 h).resolve_left (Nat.cast_ne_zero.2 hk.ne')

/-- The torsor of one manifold: when there is an Anderson dual, the spectrum that underlies `A` is
`Σᵐ S`, and `π_m (ΩY)` is the group `ℤ(1)` of periods of the exponential, the classes of the
homotopy fibre of `p : A → Y` over a class `s`, if there are any, are isomorphic to the fibre of
the exponential over any complex number `z ≠ 0`, as sets with an action of `ℤ(1)`. -/
theorem exists_bijOn_exp_fiber {i : ℤ} {J : SequentialSpectrum.{0}} (hJ : J.IsAndersonDual i)
    (eA : toHomotopyCategory.obj A.toSequentialSpectrum ≅
      toHomotopyCategory.obj (suspension^[m] sphereSpectrum.{0})) (p : A ⟶ Y)
    {κ : Y.toSequentialSpectrum.loop.homotopyGroup m →* Multiplicative ℂ}
    (hκ : Function.Injective κ)
    (hκr : Set.range κ = {ζ | Complex.exp (Multiplicative.toAdd ζ) = 1})
    {s : A.toSequentialSpectrum.homotopyGroup m} (x₀ : (fiber p.hom).homotopyGroup m)
    (hx₀ : (fiberProj p.hom).homotopyGroupMap m x₀ = s) {z : ℂ} (hz : z ≠ 0) :
    ∃ e : (fiber p.hom).homotopyGroup m → ℂ,
      Set.BijOn e {x | (fiberProj p.hom).homotopyGroupMap m x = s} {w | Complex.exp w = z} ∧
        ∀ x, (fiberProj p.hom).homotopyGroupMap m x = s → ∀ a,
          e ((fiberIncl p.hom).homotopyGroupMap m a * x) = Multiplicative.toAdd (κ a) + e x := by
  set d := (fiberIncl p.hom).homotopyGroupMap m
  have hd : Function.Injective d := (injective_iff_map_eq_one _).2 fun w hw => by
    obtain ⟨v, rfl⟩ := exists_homotopyGroupMap_loopMap_eq p.hom m w hw
    exact loopMap_eq_one hJ eA p hκ v
  have hL (x) : (fiberProj p.hom).homotopyGroupMap m x = s ↔ ∃ a, d a * x₀ = x := by
    refine ⟨fun hx => ?_, ?_⟩
    · obtain ⟨a, ha⟩ := exists_homotopyGroupMap_fiberIncl_eq p.hom m (x * x₀⁻¹)
        (by rw [map_mul, map_inv, hx, hx₀, mul_inv_cancel])
      exact ⟨a, by rw [ha, inv_mul_cancel_right]⟩
    · rintro ⟨a, rfl⟩
      rw [map_mul, homotopyGroupMap_fiberIncl_comp, one_mul, hx₀]
  have hper (a) : Complex.exp (Multiplicative.toAdd (κ a)) = 1 := by
    have : κ a ∈ Set.range κ := ⟨a, rfl⟩
    rwa [hκr] at this
  let e := fun x => Multiplicative.toAdd (κ (Function.invFun (fun a => d a * x₀) x)) + Complex.log z
  have he (a) : e (d a * x₀) = Multiplicative.toAdd (κ a) + Complex.log z := by
    have h := Function.leftInverse_invFun (f := fun a => d a * x₀)
      (fun a b hab => hd (mul_right_cancel hab)) a
    exact congrArg (fun b => Multiplicative.toAdd (κ b) + Complex.log z) h
  refine ⟨e, ⟨fun x hx => ?_, fun x hx y hy hxy => ?_, fun w hw => ?_⟩, fun x hx b => ?_⟩
  · obtain ⟨a, rfl⟩ := (hL x).1 hx
    change Complex.exp (e (d a * x₀)) = z
    rw [he, Complex.exp_add, hper, one_mul, Complex.exp_log hz]
  · obtain ⟨a, rfl⟩ := (hL x).1 hx
    obtain ⟨b, rfl⟩ := (hL y).1 hy
    rw [he, he, add_left_inj] at hxy
    rw [hκ (Multiplicative.toAdd.injective hxy)]
  · obtain ⟨a, ha⟩ : Multiplicative.ofAdd (w - Complex.log z) ∈ Set.range κ := by
      rw [hκr]
      change Complex.exp (w - Complex.log z) = 1
      rw [Complex.exp_sub, Complex.exp_log hz, show Complex.exp w = z from hw, div_self hz]
    exact ⟨d a * x₀, (hL _).2 ⟨a, rfl⟩, by rw [he, ha, toAdd_ofAdd, sub_add_cancel]⟩
  · obtain ⟨a, rfl⟩ := (hL x).1 hx
    rw [← mul_assoc, ← map_mul, he, he, map_mul, toAdd_mul, add_assoc]

end Checks.OneManifold
