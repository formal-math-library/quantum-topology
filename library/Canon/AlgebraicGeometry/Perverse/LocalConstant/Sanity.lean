import Canon.AlgebraicGeometry.Perverse.LocalConstant
import Canon.Lemmas.ComplementaryLemmas.LocalTrait.ContinuousRepresentation
import Canon.Lemmas.GeometricCanonicalBasis.CurveLine.Norm
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse

open CategoryTheory Module LocalGaloisGroup MeasureTheory

noncomputable section

namespace LocalConstantSanity

open ComplementaryLemmas.LocalTrait

/-- `{±1}` with the discrete topology. -/
def C₂ : Type := ℤˣ

instance : CommGroup C₂ := inferInstanceAs (CommGroup ℤˣ)
instance : TopologicalSpace C₂ := ⊥
instance : DiscreteTopology C₂ := ⟨rfl⟩
instance : Finite C₂ := inferInstanceAs (Finite ℤˣ)

/-- The generator `-1` of `C₂`. -/
def g₀ : C₂ := (-1 : ℤˣ)

theorem C₂_sq (g : C₂) : g ^ 2 = 1 := Int.units_sq g

/-- `G = C₂` with one jump of the upper-numbering filtration, at `b`; `p = 2`. -/
abbrev toy (b : ℝ) : LocalGaloisGroup.{0} where
  G := C₂
  p := 2
  prime := Nat.prime_two
  ramification v := if v ≤ b then ⊤ else ⊥
  antitone v w hvw := by
    dsimp only
    split_ifs with h₁ h₂ <;>
      first | exact le_rfl | exact le_top | exact bot_le | exact absurd (hvw.trans h₁) h₂
  isClosed _ := isClosed_discrete _
  normal _ := ⟨fun n hn g => by rwa [mul_comm g n, mul_inv_cancel_right]⟩
  leftContinuous v hv := by
    by_cases h : v ≤ b
    · rw [if_pos h]
      exact (eq_top_iff.2 (le_iInf fun w => by
        simp only [show (w : ℝ) ≤ b from (Set.mem_Iio.1 w.2).le.trans h, ↓reduceIte,
          Std.le_refl])).symm
    · rw [if_neg h]
      replace h := not_le.1 h
      refine (eq_bot_iff.2 (iInf_le_of_le ⟨(b + v) / 2, Set.mem_Iio.2 (by linarith)⟩ ?_)).symm
      simp only [show ¬ (b + v) / 2 ≤ b by linarith, ↓reduceIte, Std.le_refl]
  separated := eq_bot_iff.2 (iInf_le_of_le (b + 1)
    (by simp only [show ¬ b + 1 ≤ b by linarith, ↓reduceIte, Std.le_refl]))
  isProP g _ U _ hU := ⟨1, by rw [pow_one, C₂_sq]; exact hU⟩

theorem toy_ramification_of_le {b v : ℝ} (h : v ≤ b) : (toy b).ramification v = ⊤ := if_pos h

theorem toy_ramification_of_lt {b v : ℝ} (h : b < v) : (toy b).ramification v = ⊥ :=
  if_neg (not_le.2 h)

/-- The unramified `G = C₂ = Gal(𝔽₄/𝔽₂)`: `G^{(v)} = 1` for all `v`, so `I = 1`; `p = 2`. -/
abbrev unram : LocalGaloisGroup.{0} where
  G := C₂
  p := 2
  prime := Nat.prime_two
  ramification _ := ⊥
  antitone _ _ _ := le_rfl
  isClosed _ := isClosed_discrete _
  normal _ := Subgroup.normal_bot
  leftContinuous v hv := by
    have : Nonempty (Set.Iio v) := ⟨⟨0, hv⟩⟩
    exact iInf_const.symm
  separated := iInf_const
  isProP g _ U _ hU := ⟨1, by rw [pow_one, C₂_sq]; exact hU⟩

/-- `C₂ → ℚˣ`, `±1 ↦ ±1`. -/
def sgnUnits : C₂ →* ℚˣ := Units.map (Int.castRingHom ℚ).toMonoidHom

/-- `C₂ → ℚ`, `±1 ↦ ±1`. -/
def sgn : C₂ →* ℚ := (Units.coeHom ℚ).comp sgnUnits

theorem sgn_g₀ : sgn g₀ = -1 := by
  show (((-1 : ℤˣ) : ℤ) : ℚ) = -1
  simp only [Units.val_neg, Units.val_one, Int.reduceNeg, Int.cast_neg, Int.cast_one]

/-- The sign character of `C₂` on `ℚ`. -/
def sign : Representation ℚ C₂ ℚ := (Algebra.lmul ℚ ℚ).toRingHom.toMonoidHom.comp sgn

theorem sign_apply (g : C₂) (w : ℚ) : sign g w = sgn g * w := rfl

/-- `triv ⊕ sign` on `ℚ²`. -/
def trivSign : Representation ℚ C₂ (ℚ × ℚ) := (Representation.trivial ℚ C₂ ℚ).prod sign

theorem toy_p_ne_zero : ((toy 1).p : ℚ) ≠ 0 := by
  show ((2 : ℕ) : ℚ) ≠ 0
  norm_num

/-- Over a discrete `G`, `P` acts on every module through a finite quotient. -/
theorem isSmooth_of_discrete (𝒢 : LocalGaloisGroup.{0}) [DiscreteTopology 𝒢.G] {E V : Type}
    [Field E] [AddCommGroup V] [Module E V] (ρ : Representation E 𝒢.G V) :
    𝒢.IsSmoothOnWildInertia (MonoidHom.id _) ρ :=
  ⟨⊥, isOpen_discrete _, fun h _ hh => by
    rw [show h = 1 from Subgroup.mem_bot.1 hh, map_one]⟩

/-- Pure slope `1`. -/
theorem slopePart_of_neg (𝒢 : LocalGaloisGroup.{0}) {V : Type} [AddCommGroup V] [Module ℚ V]
    (ρ : Representation ℚ 𝒢.G V) (g : 𝒢.G) (hg : ∀ v ≤ 1, g ∈ 𝒢.ramification v)
    (hbot : ∀ v, 1 < v → 𝒢.ramification v = ⊥) (hneg : ∀ w, ρ g w = -w) {hE hρ} (v : ℝ) :
    𝒢.slopePart (MonoidHom.id _) ρ hE hρ v = if v = 1 then ⊤ else ⊥ := by
  have zero_of : ∀ w : V, ρ g w = w → w = 0 := fun w hw => by
    have h2 : (2 : ℚ) • w = 0 := by
      rw [two_smul]
      nth_rewrite 2 [← hw]
      rw [hneg, add_neg_cancel]
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  split_ifs with hv
  · subst hv
    refine eq_top_iff.2 (le_sSup ⟨zero_le_one, fun _ _ _ _ => Submodule.mem_top, ?_, ?_⟩)
    · intro h hh w _
      have hP : 𝒢.ramificationPlus 1 = ⊥ := iSup_eq_bot.2 fun w => hbot w (Set.mem_Ioi.1 w.2)
      rw [hP] at hh
      obtain rfl : h = 1 := Subgroup.mem_bot.1 hh
      simp only [map_one, End.one_apply]
    · intro _ w _ hw
      exact zero_of w (hw g (hg 1 le_rfl))
  · refine sSup_eq_bot.2 fun W hW => eq_bot_iff.2 fun w hw => (Submodule.mem_bot ℚ).2 ?_
    obtain ⟨h0, -, hfix, hinv⟩ := hW
    rcases lt_or_gt_of_ne hv with hlt | hgt
    · exact zero_of w (hfix g (Subgroup.mem_iSup_of_mem ⟨1, hlt⟩ (hg 1 le_rfl)) w hw)
    · refine hinv (by linarith) w hw fun h hh => ?_
      rw [hbot v hgt] at hh
      obtain rfl : h = 1 := Subgroup.mem_bot.1 hh
      simp only [map_one, End.one_apply]

/-- A module pure of slope `1` has Swan conductor its rank. -/
theorem swanConductor_of_neg (𝒢 : LocalGaloisGroup.{0}) {V : Type} [AddCommGroup V]
    [Module ℚ V] (ρ : Representation ℚ 𝒢.G V) (g : 𝒢.G) (hg : ∀ v ≤ 1, g ∈ 𝒢.ramification v)
    (hbot : ∀ v, 1 < v → 𝒢.ramification v = ⊥) (hneg : ∀ w, ρ g w = -w) {hE hρ} :
    𝒢.swanConductor (MonoidHom.id _) ρ hE hρ = finrank ℚ V := by
  rw [LocalGaloisGroup.swanConductor, finsum_eq_single _ (1 : ℝ)]
  · rw [slopePart_of_neg 𝒢 ρ g hg hbot hneg, if_pos rfl, finrank_top, one_mul]
  · intro v hv
    rw [slopePart_of_neg 𝒢 ρ g hg hbot hneg, if_neg hv]
    simp only [finrank_bot, CharP.cast_eq_zero, mul_zero]

/-- A module with trivial action has Swan conductor `0`. -/
theorem swanConductor_of_trivial (𝒢 : LocalGaloisGroup.{0}) {V : Type} [AddCommGroup V]
    [Module ℚ V] (ρ : Representation ℚ 𝒢.G V) (htriv : ∀ g w, ρ g w = w) {hE hρ} :
    𝒢.swanConductor (MonoidHom.id _) ρ hE hρ = 0 := by
  rw [LocalGaloisGroup.swanConductor]
  refine (finsum_congr fun v => ?_).trans finsum_zero
  rcases eq_or_ne v 0 with rfl | hv
  · simp only [zero_mul]
  · have : 𝒢.slopePart (MonoidHom.id _) ρ hE hρ v = ⊥ :=
      sSup_eq_bot.2 fun W hW => eq_bot_iff.2 fun w hw => (Submodule.mem_bot ℚ).2
        (hW.2.2.2 (lt_of_le_of_ne hW.1 (Ne.symm hv)) w hw fun g _ => htriv g w)
    rw [this]
    simp only [finrank_bot, CharP.cast_eq_zero, mul_zero]

/-- The trivial `C₂`-module `ℚ`. -/
abbrev triv : FDRep ℚ C₂ := FDRep.of (Representation.trivial ℚ C₂ ℚ)

/-- The sign `C₂`-module `ℚ`. -/
abbrev signRep : FDRep ℚ C₂ := FDRep.of sign

/-- `j_! ℚ` on `toy 1`. -/
abbrev jShriekTriv : (toy 1).TraitSheaf ℚ :=
  TraitSheaf.jShriek triv toy_p_ne_zero (isSmooth_of_discrete _ _)
    (isContinuousLinear_of_discrete _)

/-- `j_* ℚ` on `toy 1`. -/
abbrev jStarTriv : (toy 1).TraitSheaf ℚ :=
  TraitSheaf.jStar triv toy_p_ne_zero (isSmooth_of_discrete _ _)
    (isContinuousLinear_of_discrete _)

/-- `j_! sign` on `toy 1`. -/
abbrev jShriekSign : (toy 1).TraitSheaf ℚ :=
  TraitSheaf.jShriek signRep toy_p_ne_zero (isSmooth_of_discrete _ _)
    (isContinuousLinear_of_discrete _)

/-- `j_* sign` on `toy 1`. -/
abbrev jStarSign : (toy 1).TraitSheaf ℚ :=
  TraitSheaf.jStar signRep toy_p_ne_zero (isSmooth_of_discrete _ _)
    (isContinuousLinear_of_discrete _)

/-- The punctual sheaf `δ`: `F_η̄ = 0`, stalk `ℚ` at `t`. -/
def delta : (toy 1).TraitSheaf ℚ where
  localMonodromy := FDRep.of (Representation.trivial ℚ C₂ (Fin 0 → ℚ))
  special := triv
  special_inertia g _ := LinearMap.ext fun x => Representation.trivial_apply ℚ g x
  sp := 0
  sp_comm _ := by
    simp only [FGModuleCat.of_carrier, FDRep.of_ρ', Representation.isTrivial_def,
      LinearMap.comp_id, LinearMap.identityMapOfZeroModuleIsZero, LinearMap.comp_zero]
  p_ne_zero := toy_p_ne_zero
  isSmooth := isSmooth_of_discrete _ _
  continuous_localMonodromy := isContinuousLinear_of_discrete _
  continuous_special := isContinuousLinear_of_discrete _

theorem finrank_zeroRep : finrank ℚ (FDRep.of (Representation.trivial ℚ C₂ (Fin 0 → ℚ))) = 0 := by
  show finrank ℚ (Fin 0 → ℚ) = 0
  simp only [finrank_fintype_fun_eq_card, Fintype.card_eq_zero]

theorem g₀_mem_inertia : g₀ ∈ (toy 1).inertia := by
  show g₀ ∈ (toy 1).ramification 0
  rw [toy_ramification_of_le zero_le_one]
  exact Subgroup.mem_top _

theorem swan_sign {hE hρ} : (toy 1).swanConductor (MonoidHom.id _) sign hE hρ = 1 := by
  rw [swanConductor_of_neg (toy 1) sign g₀
    (fun v hv => by rw [toy_ramification_of_le hv]; exact Subgroup.mem_top _)
    (fun v hv => toy_ramification_of_lt hv)
    (fun w => by rw [sign_apply, sgn_g₀, neg_one_mul]), Module.finrank_self, Nat.cast_one]

theorem invariants_sign : Representation.invariants (sign.comp (toy 1).inertia.subtype) = ⊥ := by
  refine eq_bot_iff.2 fun x hx => (Submodule.mem_bot ℚ).2 ?_
  have h : sgn g₀ * x = x := (Representation.mem_invariants _ x).1 hx ⟨g₀, g₀_mem_inertia⟩
  rw [sgn_g₀] at h
  linarith

theorem jShriekTriv_inv : jShriekTriv.totalDropInRank = 1 ∧ jShriekTriv.rank = 1 ∧
    jShriekTriv.rankAt = 0 := by
  have hs : jShriekTriv.swanConductorAt = 0 := swanConductor_of_trivial _ _ fun _ _ => rfl
  have hr : jShriekTriv.rank = 1 := Module.finrank_self ℚ
  have hx : jShriekTriv.rankAt = 0 := finrank_zeroRep
  refine ⟨?_, hr, hx⟩
  rw [TraitSheaf.totalDropInRank, hs, hr, hx]
  norm_num

theorem jStarTriv_inv : jStarTriv.totalDropInRank = 0 ∧ jStarTriv.rank = 1 ∧
    jStarTriv.rankAt = 1 := by
  have hs : jStarTriv.swanConductorAt = 0 := swanConductor_of_trivial _ _ fun _ _ => rfl
  have hr : jStarTriv.rank = 1 := Module.finrank_self ℚ
  have hx : jStarTriv.rankAt = 1 := by
    show finrank ℚ (Representation.invariants
      ((Representation.trivial ℚ C₂ ℚ).comp (toy 1).inertia.subtype)) = 1
    rw [Submodule.eq_top_iff'.2 fun x => (Representation.mem_invariants _ x).2 fun _ => rfl,
      finrank_top, Module.finrank_self]
  refine ⟨?_, hr, hx⟩
  rw [TraitSheaf.totalDropInRank, hs, hr, hx]
  norm_num

theorem jShriekSign_inv : jShriekSign.totalDropInRank = 2 ∧ jShriekSign.rank = 1 := by
  have hs : jShriekSign.swanConductorAt = 1 := swan_sign
  have hr : jShriekSign.rank = 1 := Module.finrank_self ℚ
  have hx : jShriekSign.rankAt = 0 := finrank_zeroRep
  refine ⟨?_, hr⟩
  rw [TraitSheaf.totalDropInRank, hs, hr, hx]
  norm_num

theorem jStarSign_rankAt : jStarSign.rankAt = 0 := by
  show finrank ℚ (Representation.invariants (sign.comp (toy 1).inertia.subtype)) = 0
  rw [invariants_sign, finrank_bot]

theorem delta_inv : delta.totalDropInRank = -1 ∧ delta.rank = 0 := by
  have hs : delta.swanConductorAt = 0 := swanConductor_of_trivial _ _ fun _ _ => rfl
  have hr : delta.rank = 0 := finrank_zeroRep
  have hx : delta.rankAt = 1 := Module.finrank_self ℚ
  refine ⟨?_, hr⟩
  rw [TraitSheaf.totalDropInRank, hs, hr, hx]
  norm_num

theorem zero_inv {𝒢 : LocalGaloisGroup.{0}} (hE : (𝒢.p : ℚ) ≠ 0) :
    (TraitSheaf.zero hE).totalDropInRank = 0 ∧ (TraitSheaf.zero hE).rank = 0 := by
  have hs : (TraitSheaf.zero hE).swanConductorAt = 0 :=
    swanConductor_of_trivial _ _ fun _ _ => rfl
  have hr : (TraitSheaf.zero hE).rank = 0 := finrank_fin_fun ℚ
  have hx : (TraitSheaf.zero hE).rankAt = 0 := finrank_fin_fun ℚ
  refine ⟨?_, hr⟩
  rw [TraitSheaf.totalDropInRank, hs, hr, hx]
  norm_num

theorem single_X_of_ne {𝒢 : LocalGaloisGroup.{0}} (F : 𝒢.TraitSheaf ℚ) {n i : ℤ} (h : i ≠ n) :
    (TraitComplex.single F n).X i = TraitSheaf.zero F.p_ne_zero := if_neg h

/-- `F[-n]` has `F` in degree `n` and nothing else: the placement convention of `single`.
Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
theorem single_X {𝒢 : LocalGaloisGroup.{0}} (F : 𝒢.TraitSheaf ℚ) (n : ℤ) :
    (TraitComplex.single F n).X n = F ∧ ∀ i ≠ n, ((TraitComplex.single F n).X i).rank = 0 ∧
      ((TraitComplex.single F n).X i).rankAt = 0 :=
  ⟨if_pos rfl, fun i hi => by
    rw [single_X_of_ne F hi]
    exact ⟨finrank_fin_fun ℚ, finrank_fin_fun ℚ⟩⟩

theorem conductor_single {𝒢 : LocalGaloisGroup.{0}} (F : 𝒢.TraitSheaf ℚ) (n : ℤ) :
    (TraitComplex.single F n).conductor = ((n.negOnePow : ℤ) : ℝ) * F.totalDropInRank := by
  rw [TraitComplex.conductor, finsum_eq_single (fun i : ℤ => ((i.negOnePow : ℤ) : ℝ) *
    ((TraitComplex.single F n).X i).totalDropInRank) n, (single_X F n).1]
  intro i hi
  rw [single_X_of_ne F hi, (zero_inv _).1, mul_zero]

theorem genericRank_single {𝒢 : LocalGaloisGroup.{0}} (F : 𝒢.TraitSheaf ℚ) (n : ℤ) :
    (TraitComplex.single F n).genericRank = (n.negOnePow : ℤ) * F.rank := by
  rw [TraitComplex.genericRank, finsum_eq_single (fun i : ℤ => (i.negOnePow : ℤ) *
    (((TraitComplex.single F n).X i).rank : ℤ)) n, (single_X F n).1]
  intro i hi
  rw [single_X_of_ne F hi, (zero_inv _).2, Nat.cast_zero, mul_zero]

/-- Non-instance: a complex with `j_! ℚ` in every degree is not bounded, so not a `TraitComplex`.
Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
theorem not_exists_unbounded : ¬ ∃ K : (toy 1).TraitComplex ℚ, ∀ i, K.X i = jShriekTriv := by
  rintro ⟨K, hK⟩
  obtain ⟨N, hN⟩ := K.bounded
  have h := (hN ((N : ℤ) + 1) (by rw [abs_of_nonneg (by positivity)]; exact lt_add_one _)).1
  rw [hK, jShriekTriv_inv.2.1] at h
  exact one_ne_zero h

section Triplet

variable {R Kt : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [HenselianLocalRing R] [Finite (IsLocalRing.ResidueField R)] [CharP R (toy 1).p] [Field Kt]
  [Algebra R Kt] [IsFractionRing R Kt] (ω : Ω[Kt⁄ℤ]) (hω : ω ≠ 0)
  (hω' : ∃ π : R, Irreducible π ∧
    ω ∈ Submodule.span Kt {KaehlerDifferential.D ℤ Kt (algebraMap R Kt π)})

/-- `a(T, j_! ℚ, ω) = r + s - r_t + r·v_t(ω) = 1 + v_t(ω)`.
Catalogue: rt-def-local-conductor-triplet. -/
theorem localConductor_jShriekTriv :
    (⟨.single jShriekTriv 0, ω, hω, hω'⟩ : (toy 1).Triplet R Kt ℚ).localConductor =
      1 + IsDiscreteValuationRing.differentialOrder R Kt ω := by
  rw [Triplet.localConductor]
  simp only [conductor_single, genericRank_single, jShriekTriv_inv.1, jShriekTriv_inv.2.1,
    Int.negOnePow_zero, Units.val_one]
  push_cast
  ring

/-- Test (wild): `a(T, j_! sign, ω) = 1 + 1 - 0 + v_t(ω)`, the Swan conductor counted.
Catalogue: rt-def-local-conductor-triplet. -/
theorem localConductor_jShriekSign :
    (⟨.single jShriekSign 0, ω, hω, hω'⟩ : (toy 1).Triplet R Kt ℚ).localConductor =
      2 + IsDiscreteValuationRing.differentialOrder R Kt ω := by
  rw [Triplet.localConductor]
  simp only [conductor_single, genericRank_single, jShriekSign_inv.1, jShriekSign_inv.2,
    Int.negOnePow_zero, Units.val_one]
  push_cast
  ring

/-- The alternating sign: `j_! ℚ` in degree `1` has `a = -(1 + v_t(ω))`.
Catalogue: rt-def-local-conductor-triplet. -/
theorem localConductor_jShriekTriv_one :
    (⟨.single jShriekTriv 1, ω, hω, hω'⟩ : (toy 1).Triplet R Kt ℚ).localConductor =
      -1 - IsDiscreteValuationRing.differentialOrder R Kt ω := by
  rw [Triplet.localConductor]
  simp only [conductor_single, genericRank_single, jShriekTriv_inv.1, jShriekTriv_inv.2.1,
    Int.negOnePow_one, Units.val_neg, Units.val_one]
  push_cast
  ring

/-- Degenerate (punctual `K`, `K_η̄ = 0`): `a(T, δ, ω) = -r(K_t) = -1`, whatever `ω`.
Catalogue: rt-def-local-conductor-triplet. -/
theorem localConductor_delta :
    (⟨.single delta 0, ω, hω, hω'⟩ : (toy 1).Triplet R Kt ℚ).localConductor = -1 := by
  rw [Triplet.localConductor]
  simp only [conductor_single, genericRank_single, delta_inv.1, delta_inv.2,
    Int.negOnePow_zero, Units.val_one]
  push_cast
  ring

/-- `a(T, ℚ, ω) = v_t(ω)` (through `j_*`, stalk `ℚ^I = ℚ`: the conductor of an unramified
module is `0` for `ω` of order `0`), `a₀(T, ℚ, ω) = 1 + v_t(ω)` (through `j_!`, stalk `0`).
Catalogue: rt-def-local-constant-conductor-g-module-via-generic-point-inclusio. -/
theorem localConductor_triv :
    localConductor (𝒢 := toy 1) R Kt triv toy_p_ne_zero (isSmooth_of_discrete _ _)
      (isContinuousLinear_of_discrete _) ω hω hω' =
      IsDiscreteValuationRing.differentialOrder R Kt ω ∧
    localConductorZero (𝒢 := toy 1) R Kt triv toy_p_ne_zero (isSmooth_of_discrete _ _)
      (isContinuousLinear_of_discrete _) ω hω hω' =
      1 + IsDiscreteValuationRing.differentialOrder R Kt ω := by
  refine ⟨?_, localConductor_jShriekTriv ω hω hω'⟩
  show (⟨.single jStarTriv 0, ω, hω, hω'⟩ : (toy 1).Triplet R Kt ℚ).localConductor = _
  rw [Triplet.localConductor]
  simp only [conductor_single, genericRank_single, jStarTriv_inv.1, jStarTriv_inv.2.1,
    Int.negOnePow_zero, Units.val_one]
  push_cast
  ring

/-- `sign^I = 0` (`I = G` acts by `-1`), so `a(T, sign, ω) = a₀(T, sign, ω) = 2 + v_t(ω)`.
Catalogue: rt-def-local-constant-conductor-g-module-via-generic-point-inclusio. -/
theorem localConductor_sign :
    localConductor (𝒢 := toy 1) R Kt signRep toy_p_ne_zero (isSmooth_of_discrete _ _)
      (isContinuousLinear_of_discrete _) ω hω hω' =
      2 + IsDiscreteValuationRing.differentialOrder R Kt ω ∧
    localConductorZero (𝒢 := toy 1) R Kt signRep toy_p_ne_zero (isSmooth_of_discrete _ _)
      (isContinuousLinear_of_discrete _) ω hω hω' =
      2 + IsDiscreteValuationRing.differentialOrder R Kt ω := by
  refine ⟨?_, localConductor_jShriekSign ω hω hω'⟩
  show (⟨.single jStarSign 0, ω, hω, hω'⟩ : (toy 1).Triplet R Kt ℚ).localConductor = _
  have hs : jStarSign.swanConductorAt = 1 := swan_sign
  have hr : jStarSign.rank = 1 := Module.finrank_self ℚ
  have hd : jStarSign.totalDropInRank = 2 := by
    rw [TraitSheaf.totalDropInRank, hs, hr, jStarSign_rankAt]
    norm_num
  rw [Triplet.localConductor]
  simp only [conductor_single, genericRank_single, hd, hr, Int.negOnePow_zero, Units.val_one]
  push_cast
  ring

end Triplet

section Trait

open PowerSeries

/-- `R = 𝔽₂[[t]]`. -/
abbrev R₂ : Type := PowerSeries (ZMod 2)

/-- `K_t = 𝔽₂((t))`. -/
abbrev K₂ : Type := LaurentSeries (ZMod 2)

instance : IsAdicComplete (IsLocalRing.maximalIdeal R₂) R₂ := by
  rw [maximalIdeal_eq_span_X]
  infer_instance

instance : HenselianLocalRing R₂ where
  is_henselian f hf a₀ h₁ h₂ :=
    HenselianRing.is_henselian (I := IsLocalRing.maximalIdeal R₂) f hf a₀ h₁ (h₂.map _)

instance : Finite (IsLocalRing.ResidueField R₂) := by
  have e := RingHom.quotientKerEquivOfSurjective (f := constantCoeff (R := ZMod 2))
    fun a => ⟨C a, by simp only [constantCoeff_C]⟩
  exact Finite.of_equiv _ (e.symm.trans (Ideal.quotEquivOfEq ker_coeff_eq_max_ideal)).toEquiv

instance : CharP R₂ (toy 1).p := by
  show CharP (PowerSeries (ZMod 2)) 2
  exact charP_of_injective_ringHom (f := C) C_injective 2

instance : Algebra.FormallyEtale R₂ K₂ :=
  Algebra.FormallyEtale.of_isLocalization (Rₘ := K₂) (nonZeroDivisors R₂)

attribute [local instance high] Ring.toIntAlgebra

/-- `d/dt : 𝔽₂[[t]] → 𝔽₂((t))`, a `ℤ`-derivation. -/
def dT : Derivation ℤ R₂ K₂ :=
  (Algebra.linearMap R₂ K₂).compDer ((derivative (ZMod 2)).restrictScalars ℤ)

/-- The differential `dt ∈ Ω¹_{K_t}`. -/
def dt : Ω[K₂⁄ℤ] := KaehlerDifferential.D ℤ K₂ (algebraMap R₂ K₂ X)

/-- `d/dt` on `Ω[K₂⁄ℤ]`: the `K₂`-linear lift of `dT` through `Ω_{K_t} = K_t ⊗ Ω_R`. -/
def ddt : Ω[K₂⁄ℤ] →ₗ[K₂] K₂ :=
  LinearMap.liftBaseChange K₂ dT.liftKaehlerDifferential ∘ₗ
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℤ R₂ K₂).symm.toLinearMap

theorem ddt_D (f : R₂) : ddt (KaehlerDifferential.D ℤ K₂ (algebraMap R₂ K₂ f)) =
    algebraMap R₂ K₂ (derivative (ZMod 2) f) := by
  simp only [ddt, LinearMap.comp_apply, LinearEquiv.coe_coe,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearMap.liftBaseChange_tmul, Derivation.liftKaehlerDifferential_comp_D, one_smul]
  rfl

theorem ddt_dt : ddt dt = 1 := by
  rw [dt, ddt_D, derivative_X, map_one]

theorem dt_ne_zero : dt ≠ 0 := fun h => one_ne_zero (ddt_dt.symm.trans (by rw [h, map_zero]))

theorem dt_mem : ∃ π : R₂, Irreducible π ∧
    dt ∈ Submodule.span K₂ {KaehlerDifferential.D ℤ K₂ (algebraMap R₂ K₂ π)} :=
  ⟨X, X_irreducible, Submodule.mem_span_singleton_self _⟩

/-- `d/dt` of `u π^n dπ` is `u π^n π'`. -/
theorem ddt_eq {ω : Ω[K₂⁄ℤ]} {π u : R₂} {n : ℤ}
    (h : ω = (algebraMap R₂ K₂ u * algebraMap R₂ K₂ π ^ n) •
      KaehlerDifferential.D ℤ K₂ (algebraMap R₂ K₂ π)) :
    ddt ω = algebraMap R₂ K₂ u * algebraMap R₂ K₂ π ^ n *
      algebraMap R₂ K₂ (derivative (ZMod 2) π) := by
  rw [h, map_smul, ddt_D, smul_eq_mul]

/-- `v_t(dt) = 0` on `𝔽₂[[t]]` (`dt = 1 · t^0 · dt`, and `dt = u π^n dπ` with `n > 0`
would make `d/dt` give `1 = u π^n π'`, so `π` a unit).
Catalogue: rt-def-local-conductor-triplet. -/
theorem differentialOrder_dt : IsDiscreteValuationRing.differentialOrder R₂ K₂ dt = 0 := by
  refine IsGreatest.csSup_eq ⟨⟨X, X_irreducible, 1, by
    simp only [dt, LaurentSeries.coe_algebraMap, HahnSeries.ofPowerSeries_X, map_one, zpow_ofNat,
      pow_zero, mul_one, one_smul]⟩, ?_⟩
  rintro n ⟨π, hπ, u, h⟩
  by_contra hn
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k := ⟨n.toNat, by omega⟩
  have h1 := ddt_eq h
  rw [ddt_dt, zpow_natCast, ← map_pow, ← map_mul, ← map_mul, ← map_one (algebraMap R₂ K₂)] at h1
  have h2 := IsFractionRing.injective R₂ K₂ h1
  have hk : k ≠ 0 := by omega
  exact hπ.not_isUnit (isUnit_of_dvd_one (h2 ▸ ((dvd_pow_self π hk).mul_left u).mul_right _))

/-- `v_t(t⁻¹ dt) = -1` (an unbounded-below set of orders: the supremum, not the
infimum, is taken).
Catalogue: rt-def-local-conductor-triplet. -/
theorem differentialOrder_inv_smul_dt :
    IsDiscreteValuationRing.differentialOrder R₂ K₂ ((algebraMap R₂ K₂ X)⁻¹ • dt) = -1 := by
  refine IsGreatest.csSup_eq ⟨⟨X, X_irreducible, 1, by
    simp only [LaurentSeries.coe_algebraMap, HahnSeries.ofPowerSeries_X, HahnSeries.inv_single,
      Int.reduceNeg, inv_one, dt, map_one, zpow_neg, zpow_ofNat, pow_one, one_mul]⟩, ?_⟩
  rintro n ⟨π, hπ, u, h⟩
  by_contra hn
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k := ⟨n.toNat, by omega⟩
  have h1 := ddt_eq h
  rw [map_smul, ddt_dt, smul_eq_mul, mul_one, zpow_natCast, ← map_pow, ← map_mul,
    ← map_mul] at h1
  have hX : algebraMap R₂ K₂ X ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R₂ K₂)).2 X_ne_zero
  have h2 : algebraMap R₂ K₂ (X * (u * π ^ k * derivative (ZMod 2) π)) = algebraMap R₂ K₂ 1 := by
    rw [map_mul, ← h1, mul_inv_cancel₀ hX, map_one]
  exact X_irreducible.not_isUnit (isUnit_of_dvd_one ⟨_, (IsFractionRing.injective R₂ K₂ h2).symm⟩)

/-- `a(Spec 𝔽₂[[t]], j_! sign, dt) = 1 + 1 - 0 + 1 · v_t(dt) = 2`.
Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
theorem localConductor_jShriekSign_dt :
    (⟨.single jShriekSign 0, dt, dt_ne_zero, dt_mem⟩ :
      (toy 1).Triplet R₂ K₂ ℚ).localConductor = 2 := by
  rw [localConductor_jShriekSign, differentialOrder_dt]
  norm_num

end Trait

/-- The Borel `σ`-algebra on `ℚ₂`, for the tests below alone. -/
local instance : MeasurableSpace ℚ_[2] := borel _

local instance : BorelSpace ℚ_[2] := ⟨rfl⟩

theorem range_padicInt : Set.range (algebraMap ℤ_[2] ℚ_[2]) = Metric.closedBall 0 1 := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    rw [PadicInt.algebraMap_apply, mem_closedBall_zero_iff]
    exact y.2
  · intro hx
    exact ⟨⟨x, mem_closedBall_zero_iff.1 hx⟩, rfl⟩

theorem isCompact_padicInt : IsCompact (Set.range (algebraMap ℤ_[2] ℚ_[2])) := by
  rw [range_padicInt]
  exact isCompact_closedBall 0 1

theorem interior_padicInt : (interior (Set.range (algebraMap ℤ_[2] ℚ_[2]))).Nonempty := by
  rw [range_padicInt]
  exact ⟨0, mem_interior_iff_mem_nhds.2 (Metric.closedBall_mem_nhds 0 one_pos)⟩

/-- In `ℚ₂`, `2^n ℤ₂` is the closed ball of radius `2^{-n}`, open (ultrametric). -/
theorem isOpen_padicInt (n : ℕ) : IsOpen (algebraMap ℤ_[2] ℚ_[2] ''
    ((IsLocalRing.maximalIdeal ℤ_[2] ^ n : Ideal ℤ_[2]) : Set ℤ_[2])) := by
  have h : algebraMap ℤ_[2] ℚ_[2] ''
      ((IsLocalRing.maximalIdeal ℤ_[2] ^ n : Ideal ℤ_[2]) : Set ℤ_[2]) =
      Metric.closedBall 0 (((2 : ℕ) : ℝ) ^ (-n : ℤ)) := by
    ext x
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [PadicInt.algebraMap_apply, mem_closedBall_zero_iff]
      exact (PadicInt.norm_le_pow_iff_mem_span_pow y n).2 hy
    · intro hx
      have hx' := mem_closedBall_zero_iff.1 hx
      have h1 : ‖x‖ ≤ 1 := hx'.trans (zpow_le_one_of_nonpos₀ (by norm_num)
        (by simp only [Left.neg_nonpos_iff, Nat.cast_nonneg]))
      refine ⟨⟨x, h1⟩, ?_, rfl⟩
      exact (PadicInt.norm_le_pow_iff_mem_span_pow (⟨x, h1⟩ : ℤ_[2]) n).1 hx'
  rw [h]
  exact IsUltrametricDist.isOpen_closedBall _ (by positivity)

/-- On `ℚ₂` (`O_t = ℤ₂` compact open) the standard measure exists and `∫_{ℤ₂} dx = 1`.
Catalogue: rt-not-standard-normalization-haar-measure-implicit-local-constant. -/
theorem standardHaarMeasure_padicInt :
    IsDiscreteValuationRing.standardHaarMeasure ℤ_[2] ℚ_[2] isCompact_padicInt interior_padicInt
      isOpen_padicInt (Set.range (algebraMap ℤ_[2] ℚ_[2])) = 1 :=
  Measure.addHaarMeasure_self

/-- `dx(2ℤ₂) = 1/2 = q⁻¹` on `ℚ₂` (`ℤ₂ = 2ℤ₂ ⊔ (1 + 2ℤ₂)`, both of the same measure).
Catalogue: rt-not-standard-normalization-haar-measure-implicit-local-constant. -/
theorem standardHaarMeasure_two_mul :
    IsDiscreteValuationRing.standardHaarMeasure ℤ_[2] ℚ_[2] isCompact_padicInt interior_padicInt
      isOpen_padicInt ((fun x => (2 : ℚ_[2]) * x) '' Set.range (algebraMap ℤ_[2] ℚ_[2])) =
      1 / 2 := by
  have : (IsDiscreteValuationRing.standardHaarMeasure ℤ_[2] ℚ_[2] isCompact_padicInt
      interior_padicInt isOpen_padicInt).IsAddLeftInvariant :=
    Measure.isAddLeftInvariant_addHaarMeasure _
  have hS : IsClosed ((fun x => (2 : ℚ_[2]) * x) '' Set.range (algebraMap ℤ_[2] ℚ_[2])) :=
    (isCompact_padicInt.image (continuous_const.mul continuous_id)).isClosed
  have hU : Set.range (algebraMap ℤ_[2] ℚ_[2]) =
      (fun x => (2 : ℚ_[2]) * x) '' Set.range (algebraMap ℤ_[2] ℚ_[2]) ∪
        (fun y => -1 + y) ⁻¹'
          ((fun x => (2 : ℚ_[2]) * x) '' Set.range (algebraMap ℤ_[2] ℚ_[2])) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨k, hk, hmem⟩ := PadicInt.exists_mem_range y
      rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hmem
      obtain ⟨z, hz⟩ := hmem
      have hz' := congrArg (algebraMap ℤ_[2] ℚ_[2]) hz
      simp only [map_sub, map_mul, map_natCast] at hz'
      interval_cases k
      · left
        exact ⟨_, ⟨z, rfl⟩, by push_cast at hz'; linear_combination -hz'⟩
      · right
        exact ⟨_, ⟨z, rfl⟩, by push_cast at hz'; linear_combination -hz'⟩
    · rintro (⟨_, ⟨z, rfl⟩, rfl⟩ | ⟨_, ⟨z, rfl⟩, hx⟩)
      · exact ⟨2 * z, by simp only [map_mul, map_ofNat]⟩
      · refine ⟨1 + 2 * z, ?_⟩
        simp only at hx
        simp only [map_add, map_mul, map_one, map_ofNat]
        linear_combination hx
  have hD : Disjoint ((fun x => (2 : ℚ_[2]) * x) '' Set.range (algebraMap ℤ_[2] ℚ_[2]))
      ((fun y => -1 + y) ⁻¹'
        ((fun x => (2 : ℚ_[2]) * x) '' Set.range (algebraMap ℤ_[2] ℚ_[2]))) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩ ⟨_, ⟨b, rfl⟩, hb⟩
    simp only at hb
    have h : (1 : ℚ_[2]) = 2 * algebraMap ℤ_[2] ℚ_[2] (a - b) := by
      rw [map_sub]
      linear_combination hb
    have h2 := congrArg norm h
    have h3 : ‖algebraMap ℤ_[2] ℚ_[2] (a - b)‖ ≤ 1 := PadicInt.norm_le_one (a - b)
    have h4 : ‖(2 : ℚ_[2])‖ = 1 / 2 := by
      have := Padic.norm_p (p := 2)
      push_cast at this
      rw [this]
      norm_num
    rw [norm_one, norm_mul, h4] at h2
    linarith
  have h1 := standardHaarMeasure_padicInt
  rw [hU, measure_union hD (hS.preimage (continuous_const.add continuous_id)).measurableSet,
    measure_preimage_add] at h1
  rw [ENNReal.eq_div_iff (by norm_num) (by norm_num), two_mul, h1]

/-- Every translate `x + O_t` has measure `1`: `dx` is translation invariant and normalised.
Catalogue: rt-not-standard-normalization-haar-measure-implicit-local-constant. -/
theorem standardHaarMeasure_translate {R Kt : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field Kt] [Algebra R Kt] [TopologicalSpace Kt]
    [IsTopologicalAddGroup Kt] [MeasurableSpace Kt] [BorelSpace Kt]
    (hc : IsCompact (Set.range (algebraMap R Kt)))
    (hi : (interior (Set.range (algebraMap R Kt))).Nonempty)
    (ho : ∀ n : ℕ,
      IsOpen (algebraMap R Kt '' ((IsLocalRing.maximalIdeal R ^ n : Ideal R) : Set R)))
    (x : Kt) :
    IsDiscreteValuationRing.standardHaarMeasure R Kt hc hi ho
      ((fun y => x + y) ⁻¹' Set.range (algebraMap R Kt)) = 1 := by
  have : (IsDiscreteValuationRing.standardHaarMeasure R Kt hc hi ho).IsAddLeftInvariant :=
    Measure.isAddLeftInvariant_addHaarMeasure _
  rw [measure_preimage_add]
  exact Measure.addHaarMeasure_self

/-- The Frobenius section `σ = id` of the unramified `C₂` (`I = 1`). -/
def idSection : unram.FrobeniusSection where
  toHom := MonoidHom.id _
  continuous_toHom := continuous_of_discreteTopology
  map_inertia _ hg := Subgroup.mem_bot.1 hg
  inv_mul_mem g := by
    rw [MonoidHom.id_apply, inv_mul_cancel]
    exact one_mem _

/-- The fibre is a `G/I = Gal(k̄/k)`-module: `I` acts trivially on `det(V)_r`, for every `V`
with tame `det V`.
Catalogue: rt-not-fibre-canonical-tame-prolongation-det. -/
theorem detFibre_inertia {𝒢 : LocalGaloisGroup.{0}} (σ : 𝒢.FrobeniusSection) (V : FDRep ℚ 𝒢.G)
    (hdet : ∀ g ∈ 𝒢.wildInertia, LinearMap.det (V.ρ g) = 1) (g : 𝒢.G) (hg : g ∈ 𝒢.inertia) :
    (σ.detFibre V hdet).ρ g = LinearMap.id := by
  show (Algebra.lmul ℚ ℚ).toRingHom.toMonoidHom (LinearMap.det (V.ρ (σ.toHom g))) = LinearMap.id
  rw [σ.map_inertia g hg, map_one, map_one, map_one]
  rfl

/-- The unramified `C₂` has `P = 1` (so every `det V` is tame). -/
theorem eq_one_of_mem_wildInertia_unram (g : unram.G) (hg : g ∈ unram.wildInertia) : g = 1 := by
  have hP : unram.ramificationPlus 0 = ⊥ := iSup_eq_bot.2 fun _ => rfl
  have h : g ∈ ((unram.ramificationPlus 0).topologicalClosure : Set unram.G) := hg
  rw [hP, Subgroup.topologicalClosure_coe, Subgroup.coe_bot, closure_discrete] at h
  exact h

theorem trivSign_g₀ :
    trivSign g₀ = LinearMap.prodMap LinearMap.id ((-1 : ℚ) • LinearMap.id) :=
  LinearMap.ext fun x => Prod.ext rfl (by
    show sgn g₀ * x.2 = (-1 : ℚ) * x.2
    rw [sgn_g₀])

/-- Frobenius acts on `det(1 ⊕ sign)_r` by `det = -1` (the trace would give `0`).
Catalogue: rt-not-fibre-canonical-tame-prolongation-det. -/
theorem detFibre_trivSign :
    (idSection.detFibre (FDRep.of trivSign : FDRep ℚ unram.G) fun g hg => by
      rw [eq_one_of_mem_wildInertia_unram g hg, map_one, map_one]).ρ g₀ (1 : ℚ) =
      (-1 : ℚ) := by
  show LinearMap.det (trivSign g₀) * 1 = -1
  rw [trivSign_g₀, LinearMap.det_prodMap, LinearMap.det_id, LinearMap.det_smul, LinearMap.det_id,
    Module.finrank_self]
  norm_num

/-- Degenerate (dimension zero): `det` of the zero module is `1`, so the fibre is trivial.
Catalogue: rt-not-fibre-canonical-tame-prolongation-det. -/
theorem detFibre_zero {𝒢 : LocalGaloisGroup.{0}} (σ : 𝒢.FrobeniusSection) (g : 𝒢.G) :
    (σ.detFibre (FDRep.of (Representation.trivial ℚ 𝒢.G (Fin 0 → ℚ)))
      (fun _ _ => LinearMap.det_id)).ρ g = LinearMap.id := by
  show (Algebra.lmul ℚ ℚ).toRingHom.toMonoidHom (LinearMap.det (Representation.trivial ℚ
    𝒢.G (Fin 0 → ℚ) (σ.toHom g))) = LinearMap.id
  rw [LinearMap.det_eq_one_of_subsingleton, map_one]
  rfl

/-- The adjunction map `j_! ℚ → j_* ℚ`: the identity on `F_η̄`, zero on stalks (`0 → ℚ^I`). -/
def jShriekToStar : jShriekTriv ⟶ jStarTriv :=
  ⟨𝟙 _, 0, by
    rw [show jShriekTriv.sp = 0 from rfl, LinearMap.comp_zero]
    ext x
    simp⟩

/-- The terms: `j_! ℚ` in degree `0`, `j_* ℚ` in degree `1`, `0` elsewhere. -/
def coneX (i : ℤ) : (toy 1).TraitSheaf ℚ :=
  if i = 0 then jShriekTriv else if i = 1 then jStarTriv else TraitSheaf.zero toy_p_ne_zero

/-- The term of `coneX` in degree `0` is `j_! ℚ`. -/
theorem coneX_zero : coneX 0 = jShriekTriv := if_pos rfl

/-- The term of `coneX` in degree `1` is `j_* ℚ`. -/
theorem coneX_one : coneX 1 = jStarTriv := by simp [coneX]

/-- The term of `coneX` in a degree other than `0` and `1` is the zero sheaf. -/
theorem coneX_of_ne {i : ℤ} (h0 : i ≠ 0) (h1 : i ≠ 1) :
    coneX i = TraitSheaf.zero toy_p_ne_zero := by
  simp only [coneX, if_neg h0, if_neg h1]

/-- The differentials: the adjunction map `K^0 → K^1`, zero elsewhere. -/
def coneD (i j : ℤ) : coneX i ⟶ coneX j :=
  if h : i = 0 ∧ j = 1 then
    eqToHom (by rw [h.1, coneX_zero]) ≫ jShriekToStar ≫ eqToHom (by rw [h.2, coneX_one])
  else 0

/-- Outside the pair of degrees `(0, 1)`, `coneD` is zero. -/
theorem coneD_of_not {i j : ℤ} (h : ¬ (i = 0 ∧ j = 1)) : coneD i j = 0 := dif_neg h

/-- The two-term complex `[j_! ℚ → j_* ℚ]` on the wild trait `toy 1`, in degrees `0` and `1`,
with differential the adjunction map (the identity on `F_η̄`); its rank and conductor are those
of `δ` in degree `1` (`coneComplex_conductor_delta`); quasi-isomorphisms are not modelled here
(not proved here: it is quasi-isomorphic to `δ` placed in degree `1`, so punctual in `D^b_c`). This is
the complex `K` entering a triplet in the sense of Laumon, Transformation de Fourier
(Publ. Math. IHÉS 65, 1987), (3.1.5), printed page 185, pdf page 56, where such triplets are
defined.
Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
def coneComplex : (toy 1).TraitComplex ℚ where
  X := coneX
  d := coneD
  shape i j hij := coneD_of_not fun h => hij (by simp [h.1, h.2])
  d_comp_d' i j k _ _ := by
    by_cases h : i = 0 ∧ j = 1
    · rw [coneD_of_not (j := k) (by omega), Limits.comp_zero]
    · rw [coneD_of_not h, Limits.zero_comp]
  bounded := ⟨1, fun i hi => by
    have h0 : i ≠ 0 := by rintro rfl; simp at hi
    have h1 : i ≠ 1 := by rintro rfl; simp at hi
    simp only [coneX, if_neg h0, if_neg h1]
    exact ⟨finrank_fin_fun ℚ, finrank_fin_fun ℚ⟩⟩

/-- The terms of `coneComplex` are not zero: `K^0_η̄ = ℚ` and `K^1_t̄ = ℚ^I = ℚ`. -/
theorem coneComplex_ranks : (coneComplex.X 0).rank = 1 ∧ (coneComplex.X 1).rankAt = 1 := by
  refine ⟨?_, ?_⟩
  · show (coneX 0).rank = 1
    rw [coneX_zero]
    exact jShriekTriv_inv.2.1
  · show (coneX 1).rankAt = 1
    rw [coneX_one]
    exact jStarTriv_inv.2.2

/-- Identification: `coneComplex` has `j_! ℚ` in degree `0`, `j_* ℚ` in degree `1`, the zero
sheaf elsewhere, and its differential `K^0 → K^1` is the adjunction map.
Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
theorem coneComplex_identification :
    coneComplex.X 0 = jShriekTriv ∧ coneComplex.X 1 = jStarTriv ∧
      (∀ i, i ≠ 0 → i ≠ 1 → coneComplex.X i = TraitSheaf.zero toy_p_ne_zero) ∧
      coneComplex.d 0 1 =
        eqToHom coneX_zero ≫ jShriekToStar ≫ eqToHom coneX_one.symm :=
  ⟨coneX_zero, coneX_one, fun _ h0 h1 => coneX_of_ne h0 h1,
    show coneD 0 1 = _ from dif_pos ⟨rfl, rfl⟩⟩

/-- The differential `K^0 → K^1` of `coneComplex` is not zero: on `F_η̄` it is the identity of
`ℚ`, so the complex is not its terms with zero differential.
Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
theorem coneComplex_d_ne_zero : coneComplex.d 0 1 ≠ 0 := fun h => by
  have h1 := congrArg (fun f : coneX 0 ⟶ coneX 1 =>
    (TraitSheaf.Hom.localMonodromy f).hom.hom.hom (1 : ℚ)) h
  change (1 : ℚ) = 0 at h1
  exact one_ne_zero h1

/-- The source's definition (3.1.5.2) evaluated at the term,
`a(T, K) = r(K_η̄) + s(K_η̄) - r(K_t̄)` taken with signs over the terms: for this complex
`a(T, K) = a(j_! ℚ) - a(j_* ℚ) = 1 - 0 = 1` and `r(K_η̄) = 1 - 1 = 0`, the values that
the same formula gives for `δ` in degree `1`, by the display (the comparison is not in this
statement; it is `coneComplex_conductor_delta`).
Catalogue: rt-def-local-conductor-triplet. -/
theorem coneComplex_conductor :
    coneComplex.conductor = 1 ∧ coneComplex.genericRank = 0 := by
  have hsupp : ∀ i : ℤ, i ≠ 0 → i ≠ 1 → coneComplex.X i = TraitSheaf.zero toy_p_ne_zero :=
    fun _ h0 h1 => coneX_of_ne h0 h1
  constructor
  · rw [TraitComplex.conductor, finsum_eq_sum_of_support_subset (s := {0, 1})]
    · rw [Finset.sum_pair (by decide)]
      show ((Int.negOnePow 0 : ℤ) : ℝ) * (coneX 0).totalDropInRank +
        ((Int.negOnePow 1 : ℤ) : ℝ) * (coneX 1).totalDropInRank = 1
      rw [coneX_zero, coneX_one, jShriekTriv_inv.1, jStarTriv_inv.1]
      simp
    · intro i hi
      by_contra hn
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or] at hn
      exact hi (by dsimp only; rw [hsupp i hn.1 hn.2, (zero_inv _).1, mul_zero])
  · rw [TraitComplex.genericRank, finsum_eq_sum_of_support_subset (s := {0, 1})]
    · rw [Finset.sum_pair (by decide)]
      show (Int.negOnePow 0 : ℤ) * ((coneX 0).rank : ℤ) +
        (Int.negOnePow 1 : ℤ) * ((coneX 1).rank : ℤ) = 0
      rw [coneX_zero, coneX_one, jShriekTriv_inv.2.1, jStarTriv_inv.2.1]
      simp
    · intro i hi
      by_contra hn
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or] at hn
      exact hi (by dsimp only; rw [hsupp i hn.1 hn.2, (zero_inv _).2, Nat.cast_zero, mul_zero])

/-- The conductor and the generic rank of `coneComplex` are those of `δ` placed in degree `1`
(`a(T, δ[-1]) = -(-1) = 1`, `r(δ[-1]) = 0`); only these two numbers are compared.
Catalogue: rt-def-local-conductor-triplet. -/
theorem coneComplex_conductor_delta :
    coneComplex.conductor = (TraitComplex.single delta 1).conductor ∧
      coneComplex.genericRank = (TraitComplex.single delta 1).genericRank := by
  rw [coneComplex_conductor.1, coneComplex_conductor.2, conductor_single, genericRank_single,
    delta_inv.1, delta_inv.2, Int.negOnePow_one, Units.val_neg, Units.val_one]
  norm_num

/-- Separation from the one-term complexes `F[-n]` (among them `0` and `δ`), by counting non-zero
degrees; the differential is not used: `coneComplex` is none of them.
Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
theorem coneComplex_ne_single (F : (toy 1).TraitSheaf ℚ) (n : ℤ) :
    coneComplex ≠ TraitComplex.single F n := by
  intro h
  by_cases hn : n = 0
  · subst hn
    have h1 := ((single_X F 0).2 1 (by decide)).2
    rw [← h, coneComplex_ranks.2] at h1
    exact one_ne_zero h1
  · have h0 := ((single_X F n).2 0 (Ne.symm hn)).1
    rw [← h, coneComplex_ranks.1] at h0
    exact one_ne_zero h0

/-- The triplet `(Spec 𝔽₂[[t]], j_! sign, dt)`: the henselian trait `𝔽₂[[t]]` of equal
characteristic `2` with finite residue field `𝔽₂`, the sign character of the abstract group
`toy 1` (`C₂`, one break at `1`, Swan conductor `1`: the shape of `Gal` of `y² + y = t⁻¹`;
`Triplet` does not tie `𝒢` to `R`) extended by zero, and the non-zero form `dt`; `form_mem`
holds with `π = t` and is automatic for complete `K_t` (argued informally, not formalized).
Triplets are defined in Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987),
(3.1.5), printed page 185, pdf page 56.
Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
def tripletModel : (toy 1).Triplet R₂ K₂ ℚ := ⟨.single jShriekSign 0, dt, dt_ne_zero, dt_mem⟩

/-- Identification: the complex of `tripletModel` is `j_! sign` in degree `0` and its form is
`dt`, a form with `d/dt (dt) = 1`.
Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
theorem tripletModel_identification :
    tripletModel.complex = TraitComplex.single jShriekSign 0 ∧ tripletModel.form = dt ∧
      ddt tripletModel.form = 1 :=
  ⟨rfl, rfl, ddt_dt⟩

/-- The source's definition (3.1.5.1)-(3.1.5.2) evaluated at the term (as `v_t(dt) = 0`, the
form adds nothing to `a(T, K)`): ⸢<T,K,(O) ==<T,K) +r(K,).^(œ),⸣ with
`a(T, j_! sign) = 1 + 1 - 0` and `v_t(dt) = 0`, so the local conductor of `tripletModel` is `2`.
Catalogue: rt-def-local-conductor-triplet. -/
theorem tripletModel_localConductor : tripletModel.localConductor = 2 :=
  localConductor_jShriekSign_dt

/-- Separation from the punctual triplet of `localConductor_delta` (`K = δ`, `r(K_η̄) = 0`, where
the form does not enter the conductor): here `r(K_η̄) = 1`; that `a(T, K, ω)` moves with
`v_t(ω)` is `localConductor_jShriekSign`, not this statement; at `ω = dt` the term
`r · v_t(ω)` is `0`; `tripletModel_twist` shows it at `t⁻¹ dt`.
Catalogue: rt-def-local-conductor-triplet. -/
theorem tripletModel_genericRank : tripletModel.complex.genericRank = 1 := by
  show (TraitComplex.single jShriekSign 0).genericRank = 1
  rw [genericRank_single, jShriekSign_inv.2]
  simp

/-- The uniformiser `t` is non-zero in `𝔽₂((t))`. -/
theorem algebraMap_X_ne_zero : algebraMap R₂ K₂ PowerSeries.X ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective R₂ K₂)).2 PowerSeries.X_ne_zero

/-- The triplet `(Spec 𝔽₂[[t]], j_! sign, t⁻¹ dt)`: the complex of `tripletModel`, the form
twisted by `t⁻¹`, of order `v_t(t⁻¹ dt) = -1`. -/
def tripletTwist : (toy 1).Triplet R₂ K₂ ℚ :=
  ⟨.single jShriekSign 0, (algebraMap R₂ K₂ PowerSeries.X)⁻¹ • dt,
    smul_ne_zero (inv_ne_zero algebraMap_X_ne_zero) dt_ne_zero,
    ⟨PowerSeries.X, PowerSeries.X_irreducible,
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩⟩

/-- The form enters the conductor: with the same complex as `tripletModel`, the form `t⁻¹ dt`
gives `a(T, j_! sign, t⁻¹ dt) = 2 + 1 · (-1) = 1`, that is
`a(T, K, t⁻¹ ω) = a(T, K, ω) + r(K_η̄) · v_t(t⁻¹)` at `ω = dt`.
Catalogue: rt-def-local-conductor-triplet. -/
theorem tripletModel_twist :
    tripletTwist.complex = tripletModel.complex ∧ tripletTwist.localConductor = 1 ∧
      tripletTwist.localConductor = tripletModel.localConductor - 1 := by
  have h : tripletTwist.localConductor = 1 := by
    show (⟨.single jShriekSign 0, (algebraMap R₂ K₂ PowerSeries.X)⁻¹ • dt, _, _⟩ :
      (toy 1).Triplet R₂ K₂ ℚ).localConductor = 1
    rw [localConductor_jShriekSign, differentialOrder_inv_smul_dt]
    norm_num
  refine ⟨rfl, h, ?_⟩
  rw [h, tripletModel_localConductor]
  norm_num

/-- The tame `G = μ₂ × Gal(𝔽₉/𝔽₃)` of `𝔽₉((t^{1/2}))/𝔽₃((t))`, `p = 3`: `G^{(v)} = I = μ₂ × 1`
for `v ≤ 0` and `1` for `v > 0` (tame: `P = 1`). -/
abbrev tame : LocalGaloisGroup.{0} where
  G := C₂ × C₂
  p := 3
  prime := Nat.prime_three
  ramification v := if v ≤ 0 then (⊤ : Subgroup C₂).prod ⊥ else ⊥
  antitone v w hvw := by
    dsimp only
    split_ifs with h₁ h₂ <;>
      first | exact le_rfl | exact bot_le | exact absurd (hvw.trans h₁) h₂
  isClosed _ := isClosed_discrete _
  normal _ := Subgroup.normal_of_isMulCommutative _
  leftContinuous v hv := by
    rw [if_neg (not_le.2 hv)]
    refine (eq_bot_iff.2 (iInf_le_of_le ⟨v / 2, Set.mem_Iio.2 (by linarith)⟩ ?_)).symm
    simp [show ¬ v / 2 ≤ 0 by linarith]
  separated := eq_bot_iff.2 (iInf_le_of_le 1 (by simp))
  isProP g hg _ _ h1 := ⟨0, by
    have hP : (⨆ v : Set.Ioi (0 : ℝ), (if (v : ℝ) ≤ 0 then (⊤ : Subgroup C₂).prod ⊥ else ⊥ :
        Subgroup (C₂ × C₂))) = ⊥ :=
      iSup_eq_bot.2 fun v => if_neg (not_le.2 v.2)
    rw [hP] at hg
    have hc : ((⊥ : Subgroup (C₂ × C₂)).topologicalClosure : Set (C₂ × C₂)) = {1} := by
      rw [Subgroup.topologicalClosure_coe, Subgroup.coe_bot, closure_discrete]
    have : g = 1 := by
      have := (Set.ext_iff.1 hc g).1 hg
      exact this
    rw [this, one_pow]
    exact h1⟩

/-- The inertia group of `tame` is `μ₂ × 1`. -/
theorem mem_inertia_tame (g : tame.G) : g ∈ tame.inertia ↔ g.2 = 1 := by
  show g ∈ (if (0 : ℝ) ≤ 0 then (⊤ : Subgroup C₂).prod ⊥ else ⊥) ↔ _
  rw [if_pos le_rfl, Subgroup.mem_prod]
  simp

/-- The wild inertia group of `tame` is trivial (`tame` is tamely ramified). -/
theorem eq_one_of_mem_wildInertia_tame (g : tame.G) (hg : g ∈ tame.wildInertia) : g = 1 := by
  have hP : tame.ramificationPlus 0 = ⊥ := iSup_eq_bot.2 fun v => if_neg (not_le.2 v.2)
  have h : g ∈ ((tame.ramificationPlus 0).topologicalClosure : Set tame.G) := hg
  rw [hP, Subgroup.topologicalClosure_coe, Subgroup.coe_bot, closure_discrete] at h
  exact h

/-- The tame Frobenius section `σ(i, f) = (1, f)` of `G = μ₂ × Gal(𝔽₉/𝔽₃)`: it kills the
inertia `I = μ₂ × 1` and lifts `G/I`. No `σ_r` is printed on the page cited: the section is
data chosen in this library to stand for the corresponding choice in Laumon, Transformation de
Fourier, Publ. Math. IHÉS 65, 1987, §3.4.1, printed page 194, pdf page 65; this `σ` is
attached to no point.
Catalogue: rt-not-fibre-canonical-tame-prolongation-det. -/
def tameFrobenius : tame.FrobeniusSection where
  toHom := (MonoidHom.inr C₂ C₂).comp (MonoidHom.snd C₂ C₂)
  continuous_toHom := continuous_of_discreteTopology
  map_inertia g hg := by
    rw [mem_inertia_tame] at hg
    show ((1 : C₂), g.2) = 1
    rw [hg]
    rfl
  inv_mul_mem g := by
    rw [mem_inertia_tame]
    show g.2⁻¹ * g.2 = 1
    exact inv_mul_cancel _

/-- `tameFrobenius` is not the identity: it kills the generator `(g₀, 1)` of `I`. -/
theorem tameFrobenius_ne_id : tameFrobenius.toHom ≠ MonoidHom.id _ := fun h => by
  have := DFunLike.congr_fun h ((g₀, 1) : C₂ × C₂)
  have h2 : ((1 : C₂), (1 : C₂)) = (g₀, 1) := this
  have h3 := congrArg (fun x : C₂ × C₂ => sgn x.1) h2
  simp only [map_one, sgn_g₀] at h3
  norm_num at h3

/-- Identification: `tameFrobenius (i, f) = (1, f)` on `G = μ₂ × Gal(𝔽₉/𝔽₃)`.
Catalogue: rt-not-fibre-canonical-tame-prolongation-det. -/
theorem tameFrobenius_apply (g : tame.G) : tameFrobenius.toHom g = ((1 : C₂), g.2) := rfl

/-- Separation from the degenerate section (`idSection` of the unramified `C₂`, where
`I = 1` makes `map_inertia` empty): here `I = μ₂ × 1` holds the element `(g₀, 1) ≠ 1`, which
`tameFrobenius` sends to `1`.
Catalogue: rt-not-fibre-canonical-tame-prolongation-det. -/
theorem tameFrobenius_kills_inertia :
    ((g₀, 1) : tame.G) ∈ tame.inertia ∧ ((g₀, 1) : tame.G) ≠ 1 ∧
      tameFrobenius.toHom (g₀, 1) = 1 := by
  refine ⟨(mem_inertia_tame _).2 rfl, fun h => ?_, rfl⟩
  have h3 := congrArg (fun x : C₂ × C₂ => sgn x.1) h
  simp only [sgn_g₀] at h3
  norm_num at h3

/-- The tame character `χ(i, f) = sgn i` of `tame` on `ℚ`, non-trivial on `I`. -/
def tameChar : Representation ℚ tame.G ℚ := sign.comp (MonoidHom.fst C₂ C₂)

/-- `det χ` is tame: the wild inertia of `tame` is trivial. -/
theorem tameChar_det_tame :
    ∀ g ∈ tame.wildInertia, LinearMap.det ((FDRep.of tameChar).ρ g) = 1 := fun g hg => by
  rw [eq_one_of_mem_wildInertia_tame g hg, map_one, map_one]

/-- The notation (3.4.1.3) checked at the term: "le Gai (À/A)-module de rang 1", read as `I`
acting trivially; an instance of `detFibre_inertia`, true of every section of `tame`: for the
tame character `χ`, on which `(g₀, 1) ∈ I` acts by `-1`, the fibre `χ ∘ σ` is fixed by `(g₀, 1)`.
Catalogue: rt-not-fibre-canonical-tame-prolongation-det. -/
theorem tameFrobenius_detFibre :
    (tameFrobenius.detFibre (FDRep.of tameChar) tameChar_det_tame).ρ (g₀, 1) = LinearMap.id ∧
      tameChar (g₀, 1) 1 = -1 := by
  refine ⟨detFibre_inertia _ _ _ _ ((mem_inertia_tame _).2 rfl), ?_⟩
  show sgn g₀ * 1 = -1
  rw [sgn_g₀, mul_one]

/-- A second Frobenius section of `tame`, `σ'(i, f) = (f, f)`: it kills `I = μ₂ × 1` and
lifts `G/I`. -/
def diagFrobenius : tame.FrobeniusSection where
  toHom := (MonoidHom.snd C₂ C₂).prod (MonoidHom.snd C₂ C₂)
  continuous_toHom := continuous_of_discreteTopology
  map_inertia g hg := by
    rw [mem_inertia_tame] at hg
    show (g.2, g.2) = 1
    rw [hg]
    rfl
  inv_mul_mem g := by
    rw [mem_inertia_tame]
    show g.2⁻¹ * g.2 = 1
    exact inv_mul_cancel _

/-- A multiplication map `c • id` of `ℚ` has determinant `c`. -/
theorem det_smul_id_rat (c : ℚ) : LinearMap.det (c • LinearMap.id : ℚ →ₗ[ℚ] ℚ) = c := by
  rw [LinearMap.det_smul, LinearMap.det_id, Module.finrank_self, pow_one, mul_one]

/-- `χ(g)` is multiplication by `sgn g.1`. -/
theorem tameChar_eq (g : tame.G) : tameChar g = sgn g.1 • LinearMap.id :=
  LinearMap.ext fun _ => rfl

/-- The section is data: at the Frobenius lift `(1, g₀)` the fibre `χ ∘ σ` of `tameFrobenius`
is the identity, while that of the second section `diagFrobenius` is `-1`.
Catalogue: rt-not-fibre-canonical-tame-prolongation-det. -/
theorem tameFrobenius_detFibre_frob :
    (tameFrobenius.detFibre (FDRep.of tameChar) tameChar_det_tame).ρ ((1 : C₂), g₀) =
      LinearMap.id ∧
    (diagFrobenius.detFibre (FDRep.of tameChar) tameChar_det_tame).ρ ((1 : C₂), g₀) (1 : ℚ) =
      (-1 : ℚ) := by
  constructor
  · show (Algebra.lmul ℚ ℚ).toRingHom.toMonoidHom (LinearMap.det (tameChar ((1 : C₂), g₀))) =
      LinearMap.id
    rw [tameChar_eq, show sgn (1 : C₂) = 1 from map_one sgn, one_smul, LinearMap.det_id, map_one]
    rfl
  · show LinearMap.det (tameChar (g₀, g₀)) * 1 = -1
    rw [tameChar_eq, det_smul_id_rat, sgn_g₀, mul_one]

/-- The tame character `χ'(i, f) = sgn i · sgn f` of `tame` on `ℚ`: `-1` on `I` and on the
Frobenius lift `(1, g₀)`. -/
def tameCharProd : Representation ℚ tame.G ℚ :=
  sign.comp ((MonoidHom.fst C₂ C₂) * (MonoidHom.snd C₂ C₂))

/-- `χ'(g)` is multiplication by `sgn (g.1 g.2)`. -/
theorem tameCharProd_eq (g : tame.G) : tameCharProd g = sgn (g.1 * g.2) • LinearMap.id :=
  LinearMap.ext fun _ => rfl

/-- `det χ'` is tame: the wild inertia of `tame` is trivial. -/
theorem tameCharProd_det_tame :
    ∀ g ∈ tame.wildInertia, LinearMap.det ((FDRep.of tameCharProd).ρ g) = 1 := fun g hg => by
  rw [eq_one_of_mem_wildInertia_tame g hg, map_one, map_one]

/-- For `χ'`, non-trivial on `I` and on Frobenius, the fibre `χ' ∘ σ` of `tameFrobenius` is
fixed by `(g₀, 1) ∈ I` and Frobenius `(1, g₀)` acts on it by `-1`.
Catalogue: rt-not-fibre-canonical-tame-prolongation-det. -/
theorem tameFrobenius_detFibre_prod :
    (tameFrobenius.detFibre (FDRep.of tameCharProd) tameCharProd_det_tame).ρ (g₀, 1) =
      LinearMap.id ∧
    (tameFrobenius.detFibre (FDRep.of tameCharProd) tameCharProd_det_tame).ρ ((1 : C₂), g₀)
      (1 : ℚ) = (-1 : ℚ) ∧
    tameCharProd (g₀, 1) 1 = -1 := by
  refine ⟨detFibre_inertia _ _ _ _ ((mem_inertia_tame _).2 rfl), ?_, ?_⟩
  · show LinearMap.det (tameCharProd ((1 : C₂), g₀)) * 1 = -1
    rw [tameCharProd_eq, det_smul_id_rat, show ((1 : C₂), g₀).1 * ((1 : C₂), g₀).2 = g₀ from
      one_mul g₀, sgn_g₀, mul_one]
  · show sgn (g₀ * 1) * 1 = -1
    rw [mul_one, mul_one, sgn_g₀]

section Invariants

variable {𝒢 : LocalGaloisGroup.{0}} {R Kt : Type} [CommRing R] [IsDomain R]
  [IsDiscreteValuationRing R] [HenselianLocalRing R] [Finite (IsLocalRing.ResidueField R)]
  [CharP R 𝒢.p] [Field Kt] [Algebra R Kt] [IsFractionRing R Kt] (V : FDRep ℚ 𝒢.G)
  (hE : (𝒢.p : ℚ) ≠ 0) (hV : 𝒢.IsSmoothOnWildInertia (MonoidHom.id _) V.ρ)
  (hc : Representation.IsContinuousLinear V.ρ) (ω : Ω[Kt⁄ℤ]) (hω : ω ≠ 0)
  (hω' : ∃ π : R, Irreducible π ∧
    ω ∈ Submodule.span Kt {KaehlerDifferential.D ℤ Kt (algebraMap R Kt π)})

/-- `a₀(T, V, ω) = a(T, V, ω) + dim V^I`: the two conductors differ by the rank of the stalk of
`j_* V` at `t`.
Catalogue: rt-def-local-constant-conductor-g-module-via-generic-point-inclusio. -/
theorem localConductorZero_eq_add :
    localConductorZero R Kt V hE hV hc ω hω hω' = localConductor R Kt V hE hV hc ω hω hω' +
      finrank ℚ (Representation.invariants (V.ρ.comp 𝒢.inertia.subtype)) := by
  have h0 : (TraitSheaf.jShriek V hE hV hc).rankAt = 0 := finrank_fin_fun ℚ
  have h1 : (TraitSheaf.jStar V hE hV hc).rankAt =
      finrank ℚ (Representation.invariants (V.ρ.comp 𝒢.inertia.subtype)) := rfl
  have h2 : (TraitSheaf.jShriek V hE hV hc).rank = (TraitSheaf.jStar V hE hV hc).rank := rfl
  have h3 : (TraitSheaf.jShriek V hE hV hc).swanConductorAt =
      (TraitSheaf.jStar V hE hV hc).swanConductorAt := rfl
  simp only [localConductorZero, localConductor, Triplet.localConductor, conductor_single,
    genericRank_single, TraitSheaf.totalDropInRank, h0, h1, h2, h3, Int.negOnePow_zero,
    Units.val_one]
  push_cast
  ring

/-- `ε(T, V, ω)` sees the stalk `V^I` of `j_* V` and `ε₀(T, V, ω)` the stalk `0` of `j_! V`: with
`ε(T, K, ω) = 2^{r(K⁰_t̄)}` (no local constant) they are `2^{dim V^I}` and `1`.
Catalogue: rt-def-local-constant-conductor-g-module-via-generic-point-inclusio. -/
theorem localConstant_stalk :
    localConstant (fun τ : 𝒢.Triplet R Kt ℚ => Units.mk0 2 two_ne_zero ^ (τ.complex.X 0).rankAt)
        V hE hV hc ω hω hω' = Units.mk0 2 two_ne_zero ^
          finrank ℚ (Representation.invariants (V.ρ.comp 𝒢.inertia.subtype)) ∧
      localConstantZero (fun τ : 𝒢.Triplet R Kt ℚ =>
        Units.mk0 2 two_ne_zero ^ (τ.complex.X 0).rankAt) V hE hV hc ω hω hω' = 1 := by
  have h0 : (TraitSheaf.jShriek V hE hV hc).rankAt = 0 := finrank_fin_fun ℚ
  refine ⟨?_, ?_⟩
  · change _ ^ ((TraitComplex.single (TraitSheaf.jStar V hE hV hc) 0).X 0).rankAt = _
    rw [(single_X _ _).1]
    rfl
  · change _ ^ ((TraitComplex.single (TraitSheaf.jShriek V hE hV hc) 0).X 0).rankAt = _
    rw [(single_X _ _).1, h0, pow_zero]

end Invariants

section Relation

universe u

variable {𝒢 : LocalGaloisGroup.{u}} {E : Type u} [Field E]

/-- `det(c g; V) ∈ E^×` for `c ∈ E^×`. -/
def detRep (c : Eˣ) (V : FDRep E 𝒢.G) (g : 𝒢.G) : Eˣ :=
  Units.map (LinearMap.det : Module.End E V →* E)
    (Units.map (algebraMap E (Module.End E V)).toMonoidHom c * V.ρ.toHomUnits g)

/-- `det(c g; V)` is multiplicative in short exact sequences of `G`-modules. -/
theorem detRep_eq_mul (c : Eˣ) (g : 𝒢.G) {V' V V'' : FDRep E 𝒢.G} (j : V' ⟶ V) (p : V ⟶ V'')
    (hj : Function.Injective j.hom.hom.hom) (hex : Function.Exact j.hom.hom.hom p.hom.hom.hom)
    (hp : Function.Surjective p.hom.hom.hom) :
    detRep c V g = detRep c V' g * detRep c V'' g := by
  refine Units.ext (ComparisonTheorems.GeometricCanonicalBasis.CurveLine.det_eq_mul_of_exact hj hp hex
    (fun x => ?_) (fun x => ?_))
  · change (c : E) • V.ρ g (j.hom.hom.hom x) = j.hom.hom.hom ((c : E) • V'.ρ g x)
    rw [map_smul]
    exact congrArg _ (ConcreteCategory.congr_hom (congrArg (·.hom) (j.comm g)) x).symm
  · change p.hom.hom.hom ((c : E) • V.ρ g x) = (c : E) • V''.ρ g (p.hom.hom.hom x)
    rw [map_smul]
    exact congrArg _ (ConcreteCategory.congr_hom (congrArg (·.hom) (p.comm g)) x)

/-- `det(c g; 0) = 1`. -/
theorem detRep_eq_one (c : Eˣ) (g : 𝒢.G) (V : FDRep E 𝒢.G) (hV : finrank E V = 0) :
    detRep c V g = 1 := by
  have : Subsingleton V := finrank_zero_iff.1 hV
  exact Units.ext (LinearMap.det_eq_one_of_subsingleton _)

variable [TopologicalSpace E]

/-- `0 → F' → F → F'' → 0` is exact: the sequences of the `F_η̄` and of the `F_t̄` are. -/
structure IsShortExact {F' F F'' : 𝒢.TraitSheaf E} (f : F' ⟶ F) (g : F ⟶ F'') : Prop where
  generic_injective : Function.Injective f.localMonodromy.hom.hom.hom
  generic_exact : Function.Exact f.localMonodromy.hom.hom.hom g.localMonodromy.hom.hom.hom
  generic_surjective : Function.Surjective g.localMonodromy.hom.hom.hom
  special_injective : Function.Injective f.special.hom.hom.hom
  special_exact : Function.Exact f.special.hom.hom.hom g.special.hom.hom.hom
  special_surjective : Function.Surjective g.special.hom.hom.hom

variable (V : FDRep E 𝒢.G) (hE : (𝒢.p : E) ≠ 0)
  (hV : 𝒢.IsSmoothOnWildInertia (MonoidHom.id _) V.ρ)
  (hc : Representation.IsContinuousLinear V.ρ)

/-- `i_* V^I`: `F_η̄ = 0`, stalk `V^I` at `t`. -/
def punctual : 𝒢.TraitSheaf E where
  localMonodromy := FDRep.of (Representation.trivial E 𝒢.G (Fin 0 → E))
  special := (TraitSheaf.jStar V hE hV hc).special
  special_inertia := (TraitSheaf.jStar V hE hV hc).special_inertia
  sp := 0
  sp_comm _ := by rw [LinearMap.zero_comp, LinearMap.comp_zero]
  p_ne_zero := hE
  isSmooth := ⟨⊤, isOpen_univ, fun _ _ _ => LinearMap.ext fun _ =>
    Subsingleton.elim (α := Fin 0 → E) _ _⟩
  continuous_localMonodromy := isContinuousLinear_trivial _ _ _
  continuous_special := (TraitSheaf.jStar V hE hV hc).continuous_special

/-- The adjunction map `j_! V → j_* V`: the identity of `V`, and `0 → V^I` on the stalks. -/
def shriekToStar : TraitSheaf.jShriek V hE hV hc ⟶ TraitSheaf.jStar V hE hV hc :=
  ⟨𝟙 _, 0, LinearMap.ext fun (x : Fin 0 → E) => by
    rw [Subsingleton.elim x 0]
    exact (map_zero _).trans (map_zero _).symm⟩

/-- The restriction `j_* V → i_* V^I` to the closed point. -/
def starToPunctual : TraitSheaf.jStar V hE hV hc ⟶ punctual V hE hV hc :=
  ⟨0, 𝟙 _, LinearMap.ext fun _ => rfl⟩

/-- The sequence `0 → j_! V → j_* V → i_* V^I → 0` is exact. -/
theorem isShortExact_shriekToStar :
    IsShortExact (shriekToStar V hE hV hc) (starToPunctual V hE hV hc) where
  generic_injective := fun _ _ h => h
  generic_exact := fun x => ⟨fun _ => ⟨x, rfl⟩, fun _ => Subsingleton.elim (α := Fin 0 → E) _ _⟩
  generic_surjective := fun _ => ⟨0, Subsingleton.elim (α := Fin 0 → E) _ _⟩
  special_injective := fun x y _ => Subsingleton.elim (α := Fin 0 → E) x y
  special_exact := fun _ => ⟨fun h => ⟨0, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
  special_surjective := fun x => ⟨x, rfl⟩

variable {R Kt : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [HenselianLocalRing R] [Finite (IsLocalRing.ResidueField R)] [CharP R 𝒢.p] [Field Kt]
  [Algebra R Kt] [IsFractionRing R Kt]

/-- Deligne's relation `ε₀(T, V, ω) = ε(T, V, ω) · det(-φ; V^I)`, `φ` a geometric Frobenius, for
every `ε` that is multiplicative in short exact sequences of sheaves and is `det(-φ; F_t̄)⁻¹` on
punctual ones, as the local constant is.
Catalogue: rt-def-local-constant-conductor-g-module-via-generic-point-inclusio. -/
theorem localConstantZero_eq_mul_detRep (ε : 𝒢.Triplet R Kt E → Eˣ) (φ : 𝒢.G) (ω : Ω[Kt⁄ℤ])
    (hω : ω ≠ 0) (hω' : ∃ π : R, Irreducible π ∧
      ω ∈ Submodule.span Kt {KaehlerDifferential.D ℤ Kt (algebraMap R Kt π)})
    (hmul : ∀ (F' F F'' : 𝒢.TraitSheaf E) (f : F' ⟶ F) (g : F ⟶ F''), IsShortExact f g →
      ε ⟨.single F 0, ω, hω, hω'⟩ =
        ε ⟨.single F' 0, ω, hω, hω'⟩ * ε ⟨.single F'' 0, ω, hω, hω'⟩)
    (hpunct : ∀ F : 𝒢.TraitSheaf E, F.rank = 0 →
      ε ⟨.single F 0, ω, hω, hω'⟩ = (detRep (-1) F.special φ)⁻¹) :
    localConstantZero ε V hE hV hc ω hω hω' = localConstant ε V hE hV hc ω hω hω' *
      detRep (-1) (FDRep.of (Representation.toInvariants V.ρ 𝒢.inertia)) φ := by
  rw [localConstant, hmul _ _ _ _ _ (isShortExact_shriekToStar V hE hV hc),
    hpunct (punctual V hE hV hc) (finrank_fin_fun E), mul_assoc]
  exact (mul_one _).symm.trans (congrArg _ (inv_mul_cancel _).symm)

end Relation

section Unramified

instance : CharP R₂ unram.p := inferInstanceAs (CharP R₂ (toy 1).p)

/-- The local constant of a sheaf `F` on `Spec 𝔽₂[[t]]` with `F_η̄` unramified, for a form of order
`v`: `det(2φ; F_η̄)^v det(-φ; F_η̄) / det(-φ; F_t̄)`, `φ = g₀` the Frobenius of `𝔽₄/𝔽₂`. -/
def sheafConstant (v : ℤ) (F : unram.TraitSheaf ℚ) : ℚˣ :=
  detRep (Units.mk0 2 two_ne_zero) F.localMonodromy g₀ ^ v *
    (detRep (-1) F.localMonodromy g₀ * (detRep (-1) F.special g₀)⁻¹)

/-- The local constant of a complex of such sheaves, the alternating product over its terms. -/
def unramConstant (τ : unram.Triplet R₂ K₂ ℚ) : ℚˣ :=
  ∏ᶠ i : ℤ, sheafConstant (IsDiscreteValuationRing.differentialOrder R₂ K₂ τ.form)
    (τ.complex.X i) ^ (i.negOnePow : ℤ)

theorem unramConstant_single (F : unram.TraitSheaf ℚ) (ω hω hω') :
    unramConstant ⟨.single F 0, ω, hω, hω'⟩ =
      sheafConstant (IsDiscreteValuationRing.differentialOrder R₂ K₂ ω) F := by
  rw [unramConstant, finprod_eq_single _ (0 : ℤ)]
  · dsimp only
    rw [(single_X F 0).1, Int.negOnePow_zero, Units.val_one, zpow_one]
  · intro i hi
    dsimp only
    rw [single_X_of_ne F hi, sheafConstant, detRep_eq_one _ _ _ (finrank_fin_fun ℚ),
      detRep_eq_one _ _ _ (finrank_fin_fun ℚ), detRep_eq_one _ _ _ (finrank_fin_fun ℚ), one_zpow,
      inv_one, mul_one, mul_one, one_zpow]

/-- `unramConstant` is multiplicative in short exact sequences. -/
theorem unramConstant_mul (F' F F'' : unram.TraitSheaf ℚ) (f : F' ⟶ F) (g : F ⟶ F'')
    (h : IsShortExact f g) (ω hω hω') :
    unramConstant ⟨.single F 0, ω, hω, hω'⟩ =
      unramConstant ⟨.single F' 0, ω, hω, hω'⟩ * unramConstant ⟨.single F'' 0, ω, hω, hω'⟩ := by
  simp only [unramConstant_single, sheafConstant]
  rw [detRep_eq_mul (-1) g₀ f.special g.special h.special_injective h.special_exact
      h.special_surjective, detRep_eq_mul (-1) g₀ f.localMonodromy g.localMonodromy
      h.generic_injective h.generic_exact h.generic_surjective,
    detRep_eq_mul (Units.mk0 2 two_ne_zero) g₀ f.localMonodromy g.localMonodromy
      h.generic_injective h.generic_exact h.generic_surjective, mul_zpow, mul_inv]
  simp only [mul_comm, mul_left_comm, mul_assoc]

/-- `unramConstant` of a punctual sheaf is `det(-φ; F_t̄)⁻¹`. -/
theorem unramConstant_punctual (F : unram.TraitSheaf ℚ) (hF : F.rank = 0) (ω hω hω') :
    unramConstant ⟨.single F 0, ω, hω, hω'⟩ = (detRep (-1) F.special g₀)⁻¹ := by
  rw [unramConstant_single, sheafConstant, detRep_eq_one _ _ _ hF, detRep_eq_one _ _ _ hF,
    one_zpow, one_mul, one_mul]

/-- The inertia group of `unram` is trivial, so `V^I = V`. -/
theorem detRep_invariants (c : ℚˣ) (V : FDRep ℚ unram.G) :
    detRep c (FDRep.of (Representation.toInvariants V.ρ unram.inertia) : FDRep ℚ unram.G) g₀ =
      detRep c V g₀ := by
  refine Units.ext (LinearMap.det_conj _ (LinearEquiv.ofTop _ (eq_top_iff.2 fun x _ =>
    (Representation.mem_invariants _ x).2 fun g => ?_))).symm
  obtain ⟨g, hg⟩ := g
  obtain rfl : g = 1 := Subgroup.mem_bot.1 hg
  exact LinearMap.congr_fun (map_one V.ρ) x

theorem unram_p_ne_zero : (unram.p : ℚ) ≠ 0 := toy_p_ne_zero

/-- Test, the local constants of unramified modules: `ε(T, V, ω) = det(2φ; V)^{v_t(ω)}`, which is
`1` for `ω` of order `0`, and `ε₀(T, V, ω) = ε(T, V, ω) det(-φ; V)`.
Catalogue: rt-def-local-constant-conductor-g-module-via-generic-point-inclusio. -/
theorem localConstant_unramConstant (V : FDRep ℚ unram.G) (ω hω hω') :
    localConstant unramConstant V unram_p_ne_zero (isSmooth_of_discrete _ _)
      (isContinuousLinear_of_discrete _) ω hω hω' =
      detRep (Units.mk0 2 two_ne_zero) V g₀ ^ IsDiscreteValuationRing.differentialOrder R₂ K₂ ω ∧
    localConstantZero unramConstant V unram_p_ne_zero (isSmooth_of_discrete _ _)
      (isContinuousLinear_of_discrete _) ω hω hω' =
      detRep (Units.mk0 2 two_ne_zero) V g₀ ^ IsDiscreteValuationRing.differentialOrder R₂ K₂ ω *
        detRep (-1) V g₀ := by
  have h : localConstant unramConstant V unram_p_ne_zero (isSmooth_of_discrete _ _)
      (isContinuousLinear_of_discrete _) ω hω hω' = detRep (Units.mk0 2 two_ne_zero) V g₀ ^
        IsDiscreteValuationRing.differentialOrder R₂ K₂ ω := by
    rw [localConstant, unramConstant_single, sheafConstant]
    exact (congrArg _ ((congrArg _ (congrArg _ (detRep_invariants (-1) V))).trans
      (mul_inv_cancel _))).trans (mul_one _)
  refine ⟨h, ?_⟩
  rw [localConstantZero_eq_mul_detRep V _ _ _ _ g₀ ω hω hω'
    (fun F' F F'' f g hfg => unramConstant_mul F' F F'' f g hfg ω hω hω')
    (fun F hF => unramConstant_punctual F hF ω hω hω'), h, detRep_invariants]

/-- For the trivial line and `ω = dt`, `ε = 1` and `ε₀ = -1`.
Catalogue: rt-def-local-constant-conductor-g-module-via-generic-point-inclusio. -/
theorem localConstant_triv :
    localConstant unramConstant (triv : FDRep ℚ unram.G) unram_p_ne_zero (isSmooth_of_discrete _ _)
      (isContinuousLinear_of_discrete _) dt dt_ne_zero dt_mem = 1 ∧
    localConstantZero unramConstant (triv : FDRep ℚ unram.G) unram_p_ne_zero
      (isSmooth_of_discrete _ _) (isContinuousLinear_of_discrete _) dt dt_ne_zero dt_mem = -1 := by
  have h := localConstant_unramConstant (triv : FDRep ℚ unram.G) dt dt_ne_zero dt_mem
  rw [differentialOrder_dt, zpow_zero, one_mul] at h
  refine ⟨h.1, h.2.trans (Units.ext ?_)⟩
  change LinearMap.det ((-1 : ℚ) • LinearMap.id : ℚ →ₗ[ℚ] ℚ) = -1
  rw [det_smul_id_rat]

end Unramified

end LocalConstantSanity
