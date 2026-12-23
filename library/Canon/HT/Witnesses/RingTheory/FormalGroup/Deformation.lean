import Canon.RingTheory.FormalGroup.Deformation
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

noncomputable section

open CategoryTheory IsLocalRing

namespace HT.Witnesses.RingTheory.FormalGroup.Deformation

open _root_.FormalGroup

/-- The multiplicative formal group law `x + y + xy` over a commutative ring `R`. -/
def gm (R : Type*) [CommRing R] : FGL R := { toFormalGroup := 𝔾ₘ }

/-- Base change carries the multiplicative formal group law to the multiplicative one. -/
theorem baseChange_gm {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    (FGL.baseChange φ).obj (gm R) = gm S := by
  have h : ((FGL.baseChange φ).obj (gm R)).toFormalGroup = 𝔾ₘ := by
    change (𝔾ₘ : FormalGroup R).map φ = 𝔾ₘ
    ext1
    simp [MvPowerSeries.map_X]
  generalize (FGL.baseChange φ).obj (gm R) = A at h
  obtain ⟨A, _⟩ := A
  subst h
  rfl

/-- An isomorphism of formal group laws whose series is `x` is an equality. -/
theorem eq_of_hom_eq_X {R : Type*} [CommRing R] {A A' : FGL R} (e : A ⟶ A')
    (h : FormalGroup.Iso.hom e = PowerSeries.X) : A = A' := by
  have hm := FormalGroup.Iso.map_hom e
  rw [h, PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero
    A.toFormalGroup.zero_constantCoeff)] at hm
  have hX : (fun i : Fin 2 ↦
      (PowerSeries.X : PowerSeries R).subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) R)) =
      MvPowerSeries.X := by
    funext i
    have hi : PowerSeries.HasSubst (MvPowerSeries.X i : MvPowerSeries (Fin 2) R) :=
      PowerSeries.HasSubst.X i
    exact PowerSeries.subst_X hi
  rw [hX, MvPowerSeries.subst_self] at hm
  obtain ⟨A, _⟩ := A
  obtain ⟨A', _⟩ := A'
  obtain rfl : A = A' := FormalGroup.ext hm
  rfl

section FG

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]

/-- The `p`-series of `𝔾ₘ` over a field of characteristic `p` is `x ^ p`. -/
theorem nSeries_gm_eq (m : ℕ) :
    (𝔾ₘ : FormalGroup k).nSeries m = (1 + PowerSeries.X) ^ m - 1 := by
  induction m with
  | zero => simp [FormalGroup.nSeries]
  | succ m ih =>
    have hc : PowerSeries.constantCoeff ((𝔾ₘ : FormalGroup k).nSeries m) = 0 := by
      rw [ih]; simp
    have ha : MvPowerSeries.HasSubst ![(𝔾ₘ : FormalGroup k).nSeries m, PowerSeries.X] :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ by
        fin_cases s
        · exact hc
        · exact PowerSeries.constantCoeff_X
    show MvPowerSeries.subst _ (MvPowerSeries.X 0 + MvPowerSeries.X 1 +
      MvPowerSeries.X 0 * MvPowerSeries.X 1) = _
    rw [MvPowerSeries.subst_add ha, MvPowerSeries.subst_add ha, MvPowerSeries.subst_mul ha,
      MvPowerSeries.subst_X ha, MvPowerSeries.subst_X ha]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [ih]
    ring

/-- `𝔾ₘ` over a field of characteristic `p` has height `1`: `[p](x) = x ^ p`. -/
theorem gm_hasHeight : (gm k).toFormalGroup.HasHeight p 1 := by
  have : ExpChar (PowerSeries k) p :=
    expChar_of_injective_ringHom (f := PowerSeries.C (R := k)) PowerSeries.C_injective p
  have hp : (𝔾ₘ : FormalGroup k).nSeries p = PowerSeries.X ^ p := by
    rw [nSeries_gm_eq, add_pow_expChar, one_pow, add_sub_cancel_left]
  refine ⟨fun m hm ↦ ?_, ?_⟩
  · change PowerSeries.coeff m ((𝔾ₘ : FormalGroup k).nSeries p) = 0
    rw [hp, PowerSeries.coeff_X_pow, if_neg (by simp at hm; omega)]
  · change IsUnit (PowerSeries.coeff _ ((𝔾ₘ : FormalGroup k).nSeries p))
    rw [hp, PowerSeries.coeff_X_pow, pow_one, if_pos rfl]
    exact isUnit_one

/-- The object `(k, 𝔾ₘ)` of `FG p 1`, for a perfect field `k` of characteristic `p`. -/
def fgGmOf [PerfectField k] : FG.{0} p 1 where
  k := k
  Γ := gm k
  hasHeight := gm_hasHeight p k

end FG

/-- Witness (Rezk §2): the object `(𝔽₂, 𝔾ₘ)` of `FG` at `p = 2`, height `1`. -/
def fgGm : FG.{0} 2 1 := fgGmOf 2 (ZMod 2)

/-- The object `(𝔽₄, 𝔾ₘ)` of `FG` at `p = 2`, height `1`. -/
def fgGmFour : FG.{0} 2 1 := fgGmOf 2 (GaloisField 2 2)

/-- Witness (Rezk §2): the Frobenius `x ↦ x²` of `𝔽₄` with the identity `𝔾ₘ = Frob^*𝔾ₘ`, a
morphism `(𝔽₄, 𝔾ₘ) ⟶ (𝔽₄, 𝔾ₘ)` of `FG`. -/
def fgFrobenius : FG.Hom fgGmFour fgGmFour where
  ringHom := frobenius (GaloisField 2 2) 2
  iso := eqToHom (baseChange_gm (frobenius (GaloisField 2 2) 2)).symm

/-- The ring map of `fgFrobenius` is not the identity of `𝔽₄` (which has `4 > 2` elements, so
some `x` has `x² ≠ x`). -/
theorem fgFrobenius_ringHom_ne_id :
    fgFrobenius.ringHom ≠ RingHom.id (GaloisField 2 2) := by
  intro h
  have hx : ∀ x : GaloisField 2 2, x ^ 2 = x := fun x ↦ by
    have := congrArg (· x) h
    change frobenius (GaloisField 2 2) 2 x = x at this
    rwa [frobenius_def] at this
  have hcard : Nat.card (GaloisField 2 2) = 4 := by
    rw [GaloisField.card 2 2 two_ne_zero]; norm_num
  have hsurj : Function.Surjective fun b : Bool ↦ if b then (1 : GaloisField 2 2) else 0 := by
    intro x
    have hx0 : x * (x - 1) = 0 := by rw [mul_sub, mul_one, ← pow_two, hx x, sub_self]
    rcases mul_eq_zero.1 hx0 with h0 | h1
    · exact ⟨false, by simp [h0]⟩
    · exact ⟨true, by simp [sub_eq_zero.1 h1]⟩
  have hle := Nat.card_le_card_of_surjective _ hsurj
  rw [hcard, Nat.card_eq_fintype_card, Fintype.card_bool] at hle
  omega

section Def

variable (p : ℕ) [Fact p.Prime]

/-- The ring map `i : 𝔽_p ≅ ℤ_p / p`. -/
def residueIso : ZMod p →+* ResidueField ℤ_[p] := PadicInt.residueField.symm.toRingHom

/-- The deformation `(𝔾ₘ, i)` of `(𝔽_p, 𝔾ₘ)` to `ℤ_p`. -/
def defGmOf : Def (gm (ZMod p)) ℤ_[p] where
  G := gm ℤ_[p]
  i := residueIso p
  reduction := (baseChange_gm _).trans (baseChange_gm _).symm

/-- `p = 0` in the residue field of `ℤ_p`. -/
theorem residue_p : residue ℤ_[p] (p : ℤ_[p]) = 0 :=
  (residue_eq_zero_iff _).2 (by
    rw [PadicInt.maximalIdeal_eq_span_p]; exact Ideal.subset_span rfl)

/-- `1 + p` is a unit of `ℤ_p`. -/
theorem isUnit_one_add_p : IsUnit (1 + (p : ℤ_[p])) :=
  isUnit_of_map_unit (residue ℤ_[p]) _ (by
    rw [map_add, map_one, residue_p, _root_.add_zero]; exact isUnit_one)

/-- The coordinate change `f(x) = (1 + p) x` has no constant term. -/
theorem scale_constantCoeff :
    (PowerSeries.C (1 + (p : ℤ_[p])) * PowerSeries.X).constantCoeff = 0 := by
  simp

/-- `f'(0) = 1 + p` is a unit. -/
theorem scale_isUnit :
    IsUnit (PowerSeries.coeff 1 (PowerSeries.C (1 + (p : ℤ_[p])) * PowerSeries.X)) := by
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_one_X, mul_one]
  exact isUnit_one_add_p p

/-- `f(x) = (1 + p) x ≡ x mod p`. -/
theorem scale_map_residue :
    PowerSeries.map (residue ℤ_[p]) (PowerSeries.C (1 + (p : ℤ_[p])) * PowerSeries.X) =
      PowerSeries.X := by
  rw [map_mul, PowerSeries.map_C, PowerSeries.map_X, map_add, map_one, residue_p, _root_.add_zero,
    map_one, one_mul]

/-- The transport of `𝔾ₘ` over `ℤ_p` along `f(x) = (1 + p) x`: `x + y + xy/(1 + p)`. -/
def gmScaled : FGL ℤ_[p] :=
  (gm ℤ_[p]).transport _ (scale_constantCoeff p) (scale_isUnit p)

/-- The deformation `(x + y + xy/(1 + p), i)` of `(𝔽_p, 𝔾ₘ)` to `ℤ_p`. -/
def defGmScaledOf : Def (gm (ZMod p)) ℤ_[p] where
  G := gmScaled p
  i := residueIso p
  reduction := (defGmOf p).reduction.trans <| eq_of_hom_eq_X
    ((FGL.baseChange (residue ℤ_[p])).map
      ((gm ℤ_[p]).transportIso _ (scale_constantCoeff p) (scale_isUnit p)))
    (scale_map_residue p)

/-- The `⋆`-isomorphism `f(x) = (1 + p) x` from `(𝔾ₘ, i)` to `(x + y + xy/(1 + p), i)`. -/
def starIsoScOf : Def.StarIso (defGmOf p) (defGmScaledOf p) where
  iso := (gm ℤ_[p]).transportIso _ (scale_constantCoeff p) (scale_isUnit p)
  i_eq := rfl
  map_residue := scale_map_residue p

end Def

/-- Witness (Rezk §4.1–4.2): the deformation `(𝔾ₘ, i : 𝔽₂ ≅ ℤ₂/2)` of `(𝔽₂, 𝔾ₘ)` to `ℤ₂`. -/
def defGm : Def (gm (ZMod 2)) ℤ_[2] := defGmOf 2

/-- Witness (Rezk §4.1): the `⋆`-isomorphism `f(x) = 3x` over `ℤ₂` from the deformation
`(𝔾ₘ, i)` to the deformation `(x + y + xy/3, i)` of `(𝔽₂, 𝔾ₘ)`. -/
def starIsoSc : Def.StarIso (defGmOf 2) (defGmScaledOf 2) := starIsoScOf 2

/-- The series of `starIsoSc` is `3x`, not `x`. -/
theorem starIsoSc_hom_ne_X : FormalGroup.Iso.hom starIsoSc.iso ≠ PowerSeries.X := by
  intro h
  have h1 := congrArg (PowerSeries.coeff 1) h
  change PowerSeries.coeff 1 (PowerSeries.C (1 + ((2 : ℕ) : ℤ_[2])) * PowerSeries.X) = _ at h1
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_one_X, mul_one] at h1
  norm_num at h1

end HT.Witnesses.RingTheory.FormalGroup.Deformation

