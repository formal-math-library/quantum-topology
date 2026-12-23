import Canon.AlgebraicGeometry.Perverse.LocalMonodromy
import Canon.Lemmas.ComplementaryLemmas.LocalGalois.ArtinSchreierStalk
import Canon.Lemmas.ComplementaryLemmas.LocalTrait.ContinuousRepresentation
import Canon.Lemmas.ComplementaryLemmas.LocalTrait.UnipotentRepresentation
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

open CategoryTheory Module LocalGaloisGroup AlgebraicGeometry

noncomputable section

namespace LocalMonodromySanity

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
        simp [show (w : ℝ) ≤ b from (Set.mem_Iio.1 w.2).le.trans h])).symm
    · rw [if_neg h]
      replace h := not_le.1 h
      refine (eq_bot_iff.2 (iInf_le_of_le ⟨(b + v) / 2, Set.mem_Iio.2 (by linarith)⟩ ?_)).symm
      simp [show ¬ (b + v) / 2 ≤ b by linarith]
  separated := eq_bot_iff.2 (iInf_le_of_le (b + 1) (by simp [show ¬ b + 1 ≤ b by linarith]))
  isProP g _ U _ hU := ⟨1, by rw [pow_one, C₂_sq]; exact hU⟩

theorem toy_ramification_of_le {b v : ℝ} (h : v ≤ b) : (toy b).ramification v = ⊤ := if_pos h

theorem toy_ramification_of_lt {b v : ℝ} (h : b < v) : (toy b).ramification v = ⊥ :=
  if_neg (not_le.2 h)

theorem toy_ramificationPlus_of_lt {b v : ℝ} (h : v < b) : (toy b).ramificationPlus v = ⊤ :=
  eq_top_iff.2 (le_iSup_of_le ⟨b, h⟩ (toy_ramification_of_le le_rfl).ge)

theorem toy_ramificationPlus_of_le {b v : ℝ} (h : b ≤ v) : (toy b).ramificationPlus v = ⊥ :=
  iSup_eq_bot.2 fun w => toy_ramification_of_lt (h.trans_lt (Set.mem_Ioi.1 w.2))

theorem toy_wildInertia_of_pos {b : ℝ} (hb : 0 < b) : (toy b).wildInertia = ⊤ :=
  eq_top_iff.2 ((toy_ramificationPlus_of_lt hb).ge.trans (Subgroup.le_topologicalClosure _))

/-- `toy 1`, concretely: `G = C₂`, `p = 2`, `G^{(v)} = G` for `v ≤ 1`, `1` for `v > 1` — the
upper-numbering filtration of `Gal(L/K)`, `K = 𝔽₂((t))`, `L = K(y)`, `y² + y = t⁻¹` (Artin–Schreier,
break at `1`), a finite quotient of the source's `G_x` (Laumon (2.2.1)); nondegenerate, wild.
Catalogue: rt-def-local-monodromy-representation. -/
def artinSchreierGroup : LocalGaloisGroup.{0} := toy 1

/-- `C₂ → ℚˣ`, `±1 ↦ ±1`. -/
def sgnUnits : C₂ →* ℚˣ := Units.map (Int.castRingHom ℚ).toMonoidHom

/-- `C₂ → ℚ`, `±1 ↦ ±1`. -/
def sgn : C₂ →* ℚ := (Units.coeHom ℚ).comp sgnUnits

theorem sgn_g₀ : sgn g₀ = -1 := by
  show (((-1 : ℤˣ) : ℤ) : ℚ) = -1
  simp

/-- The sign character of `C₂` on `ℚ`. -/
def sign : Representation ℚ C₂ ℚ := (Algebra.lmul ℚ ℚ).toRingHom.toMonoidHom.comp sgn

theorem sign_apply (g : C₂) (w : ℚ) : sign g w = sgn g * w := rfl

/-- `triv ⊕ sign` on `ℚ²`. -/
def trivSign : Representation ℚ C₂ (ℚ × ℚ) := (Representation.trivial ℚ C₂ ℚ).prod sign

theorem trivSign_apply (g : C₂) (w : ℚ × ℚ) : trivSign g w = (w.1, sgn g * w.2) := rfl

/-- `ℓ ≠ p` for `ℚ` and `p = 2`. -/
theorem toy_p_ne_zero (b : ℝ) : ((toy b).p : ℚ) ≠ 0 := by
  show ((2 : ℕ) : ℚ) ≠ 0
  norm_num

/-- Over a discrete `G`, `P` acts on every module through a finite quotient. -/
theorem isSmooth_of_discrete (𝒢 : LocalGaloisGroup.{0}) [DiscreteTopology 𝒢.G] {E V : Type}
    [Field E] [AddCommGroup V] [Module E V] (ρ : Representation E 𝒢.G V) :
    𝒢.IsSmoothOnWildInertia (MonoidHom.id _) ρ :=
  ⟨⊥, isOpen_discrete _, fun h _ hh => by
    rw [show h = 1 from Subgroup.mem_bot.1 hh, map_one]⟩

/-- `P ⊆ I`, in every local Galois group.
Catalogue: rt-def-local-monodromy-representation. -/
theorem wildInertia_le_inertia (𝒢 : LocalGaloisGroup.{0}) : 𝒢.wildInertia ≤ 𝒢.inertia :=
  Subgroup.topologicalClosure_minimal _
    (iSup_le fun w => 𝒢.antitone (Set.mem_Ioi.1 w.2).le) (𝒢.isClosed 0)

/-- For a tamely ramified `G` (`G^{(v)} = 1` for `v > 0`): `I = G` but `P = 1`.
Catalogue: rt-def-local-monodromy-representation. -/
theorem tame_inertia_wildInertia : (toy 0).inertia = ⊤ ∧ (toy 0).wildInertia = ⊥ := by
  refine ⟨toy_ramification_of_le le_rfl, ?_⟩
  rw [LocalGaloisGroup.wildInertia, toy_ramificationPlus_of_le le_rfl, eq_bot_iff]
  have h := (toy 0).isClosed 1
  rw [toy_ramification_of_lt one_pos] at h
  exact Subgroup.topologicalClosure_minimal _ le_rfl h

/-- Deligne's `sp` lands in the inertia invariants `F_η̄^I`.
Catalogue: rt-def-local-monodromy-representation. -/
theorem TraitSheaf.sp_mem_invariants {𝒢 : LocalGaloisGroup.{0}} (F : 𝒢.TraitSheaf ℚ)
    (g : 𝒢.G) (hg : g ∈ 𝒢.inertia) (x : F.special) :
    F.localMonodromy.ρ g (F.sp x) = F.sp x := by
  have h := LinearMap.congr_fun (F.sp_comm g) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, F.special_inertia g hg,
    LinearMap.id_apply] at h
  exact h.symm

theorem slopePart_sign_one {hE hρ} : (toy 1).slopePart (MonoidHom.id _) sign hE hρ 1 = ⊤ := by
  refine eq_top_iff.2 (le_sSup ⟨zero_le_one, fun _ _ _ _ => Submodule.mem_top, ?_, ?_⟩)
  · intro h hh w _
    rw [toy_ramificationPlus_of_le le_rfl] at hh
    have : h = 1 := Subgroup.mem_bot.1 hh
    subst this
    simp
  · intro _ w _ hw
    have := hw g₀ (by rw [toy_ramification_of_le le_rfl]; exact Subgroup.mem_top _)
    rw [sign_apply, sgn_g₀] at this
    linarith

theorem slopePart_sign_ne {v : ℝ} (hv : v ≠ 1) {hE hρ} :
    (toy 1).slopePart (MonoidHom.id _) sign hE hρ v = ⊥ := by
  refine sSup_eq_bot.2 fun W hW => eq_bot_iff.2 fun w hw => (Submodule.mem_bot ℚ).2 ?_
  obtain ⟨h0, -, hfix, hinv⟩ := hW
  rcases lt_or_gt_of_ne hv with hlt | hgt
  · have := hfix g₀ (by rw [toy_ramificationPlus_of_lt hlt]; exact Subgroup.mem_top _) w hw
    rw [sign_apply, sgn_g₀] at this
    linarith
  · refine hinv (by linarith) w hw fun g hg => ?_
    rw [toy_ramification_of_lt hgt] at hg
    have : g = 1 := Subgroup.mem_bot.1 hg
    subst this
    simp

theorem slopePart_trivial_ne {v : ℝ} (hv : v ≠ 0) {hE hρ} :
    (toy 1).slopePart (MonoidHom.id _) (Representation.trivial ℚ C₂ ℚ) hE hρ v = ⊥ := by
  refine sSup_eq_bot.2 fun W hW => eq_bot_iff.2 fun w hw => (Submodule.mem_bot ℚ).2 ?_
  obtain ⟨h0, -, -, hinv⟩ := hW
  exact hinv (lt_of_le_of_ne h0 (Ne.symm hv)) w hw fun g _ => Representation.trivial_apply ℚ g w

/-- The sign character (wild, jump at `1`, the shape of `L_ψ`) has Swan conductor `1`.
Catalogue: rt-con-slope-truncated-subcategories-g-i-p-modules-slope-projectors. -/
theorem swanConductor_sign :
    (toy 1).swanConductor (MonoidHom.id _) sign (toy_p_ne_zero 1) (isSmooth_of_discrete _ _) =
      1 := by
  rw [LocalGaloisGroup.swanConductor, finsum_eq_single _ (1 : ℝ)]
  · rw [slopePart_sign_one]; simp
  · intro v hv; rw [slopePart_sign_ne hv]; simp

/-- The trivial character is tame: Swan conductor `0`.
Catalogue: rt-con-slope-truncated-subcategories-g-i-p-modules-slope-projectors. -/
theorem swanConductor_trivial : (toy 1).swanConductor (MonoidHom.id _)
    (Representation.trivial ℚ C₂ ℚ) (toy_p_ne_zero 1) (isSmooth_of_discrete _ _) = 0 := by
  rw [LocalGaloisGroup.swanConductor, finsum_eq_single _ (0 : ℝ)]
  · simp
  · intro v hv; rw [slopePart_trivial_ne hv]; simp

theorem slopes_sign {hE hρ} : (toy 1).slopes (MonoidHom.id _) sign hE hρ = {1} := by
  ext v
  simp only [LocalGaloisGroup.slopes, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro h; by_contra hv; exact h (slopePart_sign_ne hv)
  · rintro rfl; rw [slopePart_sign_one]; exact top_ne_bot

/-- `V_{{1}} = V` and `V_{{0}} = 0` for the sign character (pure of slope `1`).
Catalogue: rt-con-slope-truncated-subcategories-g-i-p-modules-slope-projectors. -/
theorem slopeProjection_sign :
    (toy 1).slopeProjection (MonoidHom.id _) sign (toy_p_ne_zero 1) (isSmooth_of_discrete _ _)
      {1} = ⊤ ∧
    (toy 1).slopeProjection (MonoidHom.id _) sign (toy_p_ne_zero 1) (isSmooth_of_discrete _ _)
      {0} = ⊥ := by
  simp only [LocalGaloisGroup.slopeProjection, iSup_singleton]
  exact ⟨slopePart_sign_one, slopePart_sign_ne zero_ne_one⟩

/-- `sign ∈ Rep^{[0,2]}` and `sign ∉ Rep^{{0}}`.
Catalogue: rt-con-slope-truncated-subcategories-g-i-p-modules-slope-projectors. -/
theorem slopeSubcategory_sign :
    (toy 1).slopeSubcategory (MonoidHom.id _) (toy_p_ne_zero 1) (Set.Icc 0 2) (FDRep.of sign) ∧
    ¬ (toy 1).slopeSubcategory (MonoidHom.id _) (toy_p_ne_zero 1) {0} (FDRep.of sign) := by
  have key : ∀ hV, (toy 1).slopes (MonoidHom.id _) (FDRep.of sign).ρ (toy_p_ne_zero 1) hV = {1} :=
    fun _ => slopes_sign
  refine ⟨⟨isSmooth_of_discrete _ _, ?_⟩, fun ⟨hV, h⟩ => ?_⟩
  · rw [key]
    norm_num
  · rw [key] at h
    norm_num at h

/-- Non-instance: in `triv ⊕ sign`, `(1, 1)` (a line of no invariants, not `P`-stable) is not
in `V_1`; `V_1` is the sign line.
Catalogue: rt-con-slope-truncated-subcategories-g-i-p-modules-slope-projectors. -/
theorem not_mem_slopePart_trivSign :
    ((1 : ℚ), (1 : ℚ)) ∉ (toy 1).slopePart (MonoidHom.id _) trivSign (toy_p_ne_zero 1)
      (isSmooth_of_discrete _ _) 1 := by
  suffices h : (toy 1).slopePart (MonoidHom.id _) trivSign (toy_p_ne_zero 1)
      (isSmooth_of_discrete _ _) 1 ≤
      LinearMap.ker (LinearMap.fst ℚ ℚ ℚ) by
    intro hm; simpa using h hm
  refine sSup_le fun W hW w hw => ?_
  obtain ⟨-, hstab, -, hinv⟩ := hW
  have hg : w + trivSign g₀ w ∈ W := W.add_mem hw
    (hstab g₀ (by rw [toy_wildInertia_of_pos one_pos]; exact Subgroup.mem_top _) w hw)
  have key : w + trivSign g₀ w = (w.1 + w.1, 0) := by
    rw [trivSign_apply, sgn_g₀]; ext <;> simp
  rw [key] at hg
  have h0 := hinv one_pos _ hg fun g _ => by rw [trivSign_apply]; simp
  have h1 := congrArg Prod.fst h0
  simp only [Prod.fst_zero] at h1
  simp only [LinearMap.mem_ker, LinearMap.fst_apply]
  linarith

/-- The zero `C₂`-module. -/
abbrev zeroRep : FDRep ℚ C₂ := FDRep.of (Representation.trivial ℚ C₂ (Fin 0 → ℚ))

theorem finrank_zeroRep : finrank ℚ zeroRep = 0 := by
  show finrank ℚ (Fin 0 → ℚ) = 0
  simp

/-- `j_* sign`: local monodromy the sign character, stalk `0` — Deligne's triple of `j_* L_ψ`,
`L_ψ` the Artin–Schreier character of `y² + y = t⁻¹` (rank `1`, Swan conductor `1`).
Catalogue: rt-def-local-monodromy-representation. -/
def asSheaf : (toy 1).TraitSheaf ℚ where
  localMonodromy := FDRep.of sign
  special := zeroRep
  special_inertia _ _ := LinearMap.ext fun _ => Subsingleton.elim (α := Fin 0 → ℚ) _ _
  sp := 0
  sp_comm _ := by simp
  p_ne_zero := toy_p_ne_zero 1
  isSmooth := isSmooth_of_discrete _ _
  continuous_localMonodromy := isContinuousLinear_of_discrete _
  continuous_special := isContinuousLinear_of_discrete _

/-- The constant sheaf `ℚ`. -/
def constSheaf : (toy 1).TraitSheaf ℚ where
  localMonodromy := FDRep.of (Representation.trivial ℚ C₂ ℚ)
  special := FDRep.of (Representation.trivial ℚ C₂ ℚ)
  special_inertia g _ := LinearMap.ext fun x => Representation.trivial_apply ℚ g x
  sp := LinearMap.id
  sp_comm _ := LinearMap.ext fun _ => rfl
  p_ne_zero := toy_p_ne_zero 1
  isSmooth := isSmooth_of_discrete _ _
  continuous_localMonodromy := isContinuousLinear_of_discrete _
  continuous_special := isContinuousLinear_of_discrete _

/-- `j_*(1 ⊕ sign)`: local monodromy `1 ⊕ sign` (`L_ψ` the sign character, wild, Swan conductor
`1`), stalk `F_x̄ = F_η̄^I = ℚ` (the trivial summand), `sp` its inclusion `inl`.
Catalogue: rt-def-local-monodromy-representation. -/
def trivSignSheaf : (toy 1).TraitSheaf ℚ where
  localMonodromy := FDRep.of trivSign
  special := FDRep.of (Representation.trivial ℚ C₂ ℚ)
  special_inertia g _ := LinearMap.ext fun x => Representation.trivial_apply ℚ g x
  sp := LinearMap.inl ℚ ℚ ℚ
  sp_comm g := LinearMap.ext fun x => by
    show ((x, 0) : ℚ × ℚ) = (x, sgn g * 0)
    rw [mul_zero]
  p_ne_zero := toy_p_ne_zero 1
  isSmooth := isSmooth_of_discrete _ _
  continuous_localMonodromy := isContinuousLinear_of_discrete _
  continuous_special := isContinuousLinear_of_discrete _

/-- In `j_*(1 ⊕ sign)`, `sp` is injective and lands in the `g₀`-fixed line, while `g₀` acts
nontrivially on `F_η̄` (by `-1` on the sign line).
Catalogue: rt-def-local-monodromy-representation. -/
theorem trivSignSheaf_sp :
    Function.Injective trivSignSheaf.sp ∧
    (∀ x, trivSignSheaf.localMonodromy.ρ g₀ (trivSignSheaf.sp x) = trivSignSheaf.sp x) ∧
    trivSignSheaf.localMonodromy.ρ g₀ ≠ LinearMap.id := by
  refine ⟨fun x y h => congrArg (fun z : ℚ × ℚ => z.1) h, fun x => ?_, fun h => ?_⟩
  · show ((x, sgn g₀ * 0) : ℚ × ℚ) = (x, 0)
    exact Prod.ext rfl (mul_zero _)
  · have := LinearMap.congr_fun h (show trivSignSheaf.localMonodromy from ((0, 1) : ℚ × ℚ))
    change ((0, sgn g₀ * 1) : ℚ × ℚ) = (0, 1) at this
    rw [sgn_g₀] at this
    norm_num at this

/-- `j_! ℚ`: local monodromy trivial, stalk `0`. -/
def jShriekConst : (toy 1).TraitSheaf ℚ where
  localMonodromy := FDRep.of (Representation.trivial ℚ C₂ ℚ)
  special := zeroRep
  special_inertia _ _ := LinearMap.ext fun _ => Subsingleton.elim (α := Fin 0 → ℚ) _ _
  sp := 0
  sp_comm _ := by simp
  p_ne_zero := toy_p_ne_zero 1
  isSmooth := isSmooth_of_discrete _ _
  continuous_localMonodromy := isContinuousLinear_of_discrete _
  continuous_special := isContinuousLinear_of_discrete _

/-- The zero sheaf. -/
def zeroSheaf : (toy 1).TraitSheaf ℚ where
  localMonodromy := zeroRep
  special := zeroRep
  special_inertia _ _ := LinearMap.ext fun _ => Subsingleton.elim (α := Fin 0 → ℚ) _ _
  sp := 0
  sp_comm _ := by simp
  p_ne_zero := toy_p_ne_zero 1
  isSmooth := isSmooth_of_discrete _ _
  continuous_localMonodromy := isContinuousLinear_of_discrete _
  continuous_special := isContinuousLinear_of_discrete _

theorem swanConductor_zeroRep {hE hρ} :
    (toy 1).swanConductor (MonoidHom.id _) zeroRep.ρ hE hρ = 0 := by
  rw [LocalGaloisGroup.swanConductor]
  refine (finsum_congr fun v => ?_).trans finsum_zero
  rw [Nat.eq_zero_of_le_zero ((Submodule.finrank_le _).trans finrank_zeroRep.le)]
  simp

/-- `j_* L` for `L` of Swan conductor `1` has `a_x = r + s_x - r_x = 1 + 1 - 0 = 2`.
Catalogue: rt-def-swan-conductor-artin-conductor-sheaf-point. -/
theorem asSheaf_totalDropInRank : asSheaf.totalDropInRank = 2 := by
  have hs : asSheaf.swanConductorAt = 1 := swanConductor_sign
  have hr : asSheaf.rank = 1 := Module.finrank_self ℚ
  have hx : asSheaf.rankAt = 0 := finrank_zeroRep
  rw [TraitSheaf.totalDropInRank, hs, hr, hx]
  norm_num

/-- Degenerate: the constant sheaf has no drop in rank, `a_x = 1 + 0 - 1 = 0`.
Catalogue: rt-def-swan-conductor-artin-conductor-sheaf-point. -/
theorem constSheaf_totalDropInRank : constSheaf.totalDropInRank = 0 := by
  have hs : constSheaf.swanConductorAt = 0 := swanConductor_trivial
  have hr : constSheaf.rank = 1 := Module.finrank_self ℚ
  have hx : constSheaf.rankAt = 1 := Module.finrank_self ℚ
  rw [TraitSheaf.totalDropInRank, hs, hr, hx]
  norm_num

/-- `j_! ℚ` drops rank by one at `x`: `a_x = 1 + 0 - 0 = 1`.
Catalogue: rt-def-swan-conductor-artin-conductor-sheaf-point. -/
theorem jShriekConst_totalDropInRank : jShriekConst.totalDropInRank = 1 := by
  have hs : jShriekConst.swanConductorAt = 0 := swanConductor_trivial
  have hr : jShriekConst.rank = 1 := Module.finrank_self ℚ
  have hx : jShriekConst.rankAt = 0 := finrank_zeroRep
  rw [TraitSheaf.totalDropInRank, hs, hr, hx]
  norm_num

/-- Morphisms of trait sheaves commute with `sp`: the map `j_! ℚ → ℚ` (identity on `F_η̄`) is one,
and every morphism `ℚ → j_! ℚ` is zero on `F_η̄`.
Catalogue: rt-def-local-monodromy-representation. -/
theorem hom_jShriekConst_constSheaf :
    (∃ f : jShriekConst ⟶ constSheaf, f.localMonodromy = 𝟙 _) ∧
    ∀ f : constSheaf ⟶ jShriekConst, f.localMonodromy.hom.hom.hom = 0 := by
  refine ⟨⟨⟨𝟙 _, 0, LinearMap.ext fun x => ?_⟩, rfl⟩, fun f => LinearMap.ext fun x => ?_⟩
  · rw [show x = (0 : jShriekConst.special) from Subsingleton.elim (α := Fin 0 → ℚ) x 0,
      map_zero, map_zero]
  · exact (LinearMap.congr_fun f.comm x).symm

/-- The counit `j_! j^* ℚ → ℚ` as a morphism of Deligne's triples: the identity on
`F_η̄ = ℚ`, the zero map on the stalk `0 → ℚ`, compatible with `sp`. Not the zero morphism.
Catalogue: rt-def-local-monodromy-representation. -/
def jShriekConstToConst : TraitSheaf.Hom jShriekConst constSheaf where
  localMonodromy := 𝟙 _
  special := 0
  comm := LinearMap.ext fun x => by
    rw [show x = (0 : jShriekConst.special) from Subsingleton.elim (α := Fin 0 → ℚ) x 0,
      map_zero, map_zero]

/-- `jShriekConstToConst` is nonzero: it is the identity on `F_η̄ = ℚ`.
Catalogue: rt-def-local-monodromy-representation. -/
theorem jShriekConstToConst_ne_zero : jShriekConstToConst.localMonodromy = 𝟙 _ ∧
    jShriekConstToConst.localMonodromy.hom.hom.hom ≠ 0 := by
  refine ⟨rfl, fun h => ?_⟩
  have := LinearMap.congr_fun h (show jShriekConst.localMonodromy from (1 : ℚ))
  change (1 : ℚ) = 0 at this
  exact one_ne_zero this

/-- The unit `ℚ → j_*(1 ⊕ sign)` as a morphism of Deligne's triples: the `G`-map
`inl : 1 → 1 ⊕ sign` on `F_η̄`, the identity on the stalk `F_x̄ = ℚ`, compatible with `sp`
(`inl ∘ id = inl ∘ id` on a nonzero stalk).
Catalogue: rt-def-local-monodromy-representation. -/
def constToTrivSign : TraitSheaf.Hom constSheaf trivSignSheaf where
  localMonodromy := ⟨FGModuleCat.ofHom (LinearMap.inl ℚ ℚ ℚ), fun g => by
    ext
    show ((1, 0) : ℚ × ℚ) = (1, sgn g * 0)
    rw [mul_zero]⟩
  special := 𝟙 _
  comm := LinearMap.ext fun _ => rfl

section Sum

variable {𝒢 : LocalGaloisGroup.{0}} {E : Type} [Field E]

/-- Isomorphic modules have the same parts of slope `v`. -/
theorem map_slopePart_le {H V W : Type} [Group H] (ι : H →* 𝒢.G) [AddCommGroup V] [Module E V]
    [AddCommGroup W] [Module E W] {ρ : Representation E H V} {σ : Representation E H W}
    (e : V ≃ₗ[E] W) (he : ∀ h v, e (ρ h v) = σ h (e v)) {hE hρ hσ} (v : ℝ) :
    (𝒢.slopePart ι ρ hE hρ v).map e.toLinearMap ≤ 𝒢.slopePart ι σ hE hσ v := by
  refine Submodule.map_le_iff_le_comap.2 (sSup_le fun U hU => Submodule.map_le_iff_le_comap.1
    (le_sSup ⟨hU.1, ?_, ?_, ?_⟩))
  · rintro h hh _ ⟨u, hu, rfl⟩
    exact ⟨ρ h u, hU.2.1 h hh u hu, he h u⟩
  · rintro h hh _ ⟨u, hu, rfl⟩
    exact (he h u).symm.trans (congrArg e (hU.2.2.1 h hh u hu))
  · rintro hv _ ⟨u, hu, rfl⟩ hw
    exact (congrArg e (hU.2.2.2 hv u hu fun h hh => e.injective ((he h u).trans (hw h hh)))).trans
      (map_zero e)

/-- Isomorphic modules have the same Swan conductor. -/
theorem swanConductor_congr {H V W : Type} [Group H] (ι : H →* 𝒢.G) [AddCommGroup V] [Module E V]
    [AddCommGroup W] [Module E W] {ρ : Representation E H V} {σ : Representation E H W}
    (e : V ≃ₗ[E] W) (he : ∀ h v, e (ρ h v) = σ h (e v)) {hE hρ hσ} :
    𝒢.swanConductor ι ρ hE hρ = 𝒢.swanConductor ι σ hE hσ := by
  refine finsum_congr fun v => ?_
  have h : 𝒢.slopePart ι σ hE hσ v = (𝒢.slopePart ι ρ hE hρ v).map e.toLinearMap :=
    le_antisymm (fun w hw => ⟨e.symm w, map_slopePart_le ι e.symm (fun h w => by
      rw [LinearEquiv.symm_apply_eq, he, LinearEquiv.apply_symm_apply]) v ⟨w, hw, rfl⟩,
      e.apply_symm_apply w⟩) (map_slopePart_le ι e he v)
  rw [h, LinearEquiv.finrank_map_eq]

variable [TopologicalSpace E]

/-- The perverse sheaf `F[1] ⊕ i_* W`, for a sheaf `F` without sections supported at `x` and a
`G`-module `W` on which `I` acts trivially: the complex `0 : F → i_* W`.
Catalogue: rt-def-local-monodromy-point-perverse-sheaf-curve. -/
def shiftAdd (F : 𝒢.TraitSheaf E) (hF : Function.Injective F.sp) (W : FDRep E 𝒢.G)
    (hW : ∀ g ∈ 𝒢.inertia, W.ρ g = LinearMap.id) (hc : Representation.IsContinuousLinear W.ρ) :
    𝒢.PerverseTraitSheaf E where
  termNegOne := F
  termZero :=
    { localMonodromy := FDRep.of (Representation.trivial E 𝒢.G PUnit)
      special := W
      special_inertia := hW
      sp := 0
      sp_comm := fun _ => by rw [LinearMap.zero_comp, LinearMap.comp_zero]
      p_ne_zero := F.p_ne_zero
      isSmooth := ⟨⊤, isOpen_univ, fun _ _ _ => rfl⟩
      continuous_localMonodromy := isContinuousLinear_trivial _ _ _
      continuous_special := hc }
  d := ⟨0, 0, LinearMap.ext fun _ => rfl⟩
  surjective_d _ := ⟨0, rfl⟩
  injective_sp _ _ h := Subtype.ext (hF (congrArg Subtype.val h))

variable (F : 𝒢.TraitSheaf E) (hF : Function.Injective F.sp) (W : FDRep E 𝒢.G)
    (hW : ∀ g ∈ 𝒢.inertia, W.ρ g = LinearMap.id) (hc : Representation.IsContinuousLinear W.ρ)

/-- The map `ℋ⁻¹(F[1] ⊕ i_* W)_η̄ ≃ F_η̄`. -/
def shiftAddEquiv :
    (shiftAdd F hF W hW hc).cohomologyNegOne.localMonodromy ≃ₗ[E] F.localMonodromy :=
  LinearEquiv.ofTop _ LinearMap.ker_zero

/-- The map `ℋ⁻¹(F[1] ⊕ i_* W)_x̄ ≃ F_x̄`. -/
def shiftAddEquivAt : (shiftAdd F hF W hW hc).cohomologyNegOne.special ≃ₗ[E] F.special :=
  LinearEquiv.ofTop _ LinearMap.ker_zero

/-- `ℋ⁻¹(F[1] ⊕ i_* W)` has the generic rank of `F`. -/
theorem rank_shiftAdd : (shiftAdd F hF W hW hc).cohomologyNegOne.rank = F.rank :=
  (shiftAddEquiv F hF W hW hc).finrank_eq

/-- `ℋ⁻¹(F[1] ⊕ i_* W)` has the rank of `F` at `x`. -/
theorem rankAt_shiftAdd : (shiftAdd F hF W hW hc).cohomologyNegOne.rankAt = F.rankAt :=
  (shiftAddEquivAt F hF W hW hc).finrank_eq

/-- `ℋ⁻¹(F[1] ⊕ i_* W)` has the Swan conductor of `F`. -/
theorem swanConductorAt_shiftAdd :
    (shiftAdd F hF W hW hc).cohomologyNegOne.swanConductorAt = F.swanConductorAt :=
  swanConductor_congr _ (shiftAddEquiv F hF W hW hc) fun _ _ => rfl

/-- `ℋ⁰(F[1] ⊕ i_* W)_x̄` has the rank of `W`. -/
theorem finrank_cohomologyZero_shiftAdd :
    finrank E (shiftAdd F hF W hW hc).cohomologyZero = finrank E W :=
  (Submodule.quotEquivOfEqBot _ LinearMap.range_zero).finrank_eq

/-- `F[1] ⊕ i_* W` is lisse at `x` if and only if `F` is and `W = 0`.
Catalogue: rt-def-open-locus-smoothness-perverse-sheaf-curve. -/
theorem isLisse_shiftAdd :
    (shiftAdd F hF W hW hc).IsLisse ↔ Function.Bijective F.sp ∧ finrank E W = 0 := by
  rw [PerverseTraitSheaf.IsLisse, finrank_cohomologyZero_shiftAdd]
  refine and_congr_left fun _ => ?_
  have h : F.sp ∘ shiftAddEquivAt F hF W hW hc =
      shiftAddEquiv F hF W hW hc ∘ (shiftAdd F hF W hW hc).cohomologyNegOne.sp := rfl
  rw [← (shiftAddEquiv F hF W hW hc).bijective.of_comp_iff', ← h,
    Function.Bijective.of_comp_iff _ (shiftAddEquivAt F hF W hW hc).bijective]

end Sum

/-- `(j_* sign)[1]`: `ℋ⁻¹ = j_* L_ψ`, `ℋ⁰ = 0`; its local monodromy is `L_ψ`.
Catalogue: rt-def-local-monodromy-point-perverse-sheaf-curve. -/
def asPerverse : (toy 1).PerverseTraitSheaf ℚ :=
  shiftAdd asSheaf (fun x y _ => Subsingleton.elim (α := Fin 0 → ℚ) x y) zeroRep
    (fun _ _ => LinearMap.ext fun _ => Subsingleton.elim (α := Fin 0 → ℚ) _ _)
    (isContinuousLinear_of_discrete _)

/-- `ℚ[1]`. -/
def constPerverse : (toy 1).PerverseTraitSheaf ℚ :=
  shiftAdd constSheaf Function.injective_id zeroRep
    (fun _ _ => LinearMap.ext fun _ => Subsingleton.elim (α := Fin 0 → ℚ) _ _)
    (isContinuousLinear_of_discrete _)

/-- `(j_! ℚ)[1]`. -/
def jShriekPerverse : (toy 1).PerverseTraitSheaf ℚ :=
  shiftAdd jShriekConst (fun x y _ => Subsingleton.elim (α := Fin 0 → ℚ) x y) zeroRep
    (fun _ _ => LinearMap.ext fun _ => Subsingleton.elim (α := Fin 0 → ℚ) _ _)
    (isContinuousLinear_of_discrete _)

/-- The skyscraper `δ_x`: `ℋ⁻¹ = 0`, `ℋ⁰ = ℚ` at `x`. -/
def delta : (toy 1).PerverseTraitSheaf ℚ :=
  shiftAdd zeroSheaf (fun x y _ => Subsingleton.elim (α := Fin 0 → ℚ) x y)
    (FDRep.of (Representation.trivial ℚ C₂ ℚ))
    (fun g _ => LinearMap.ext fun x => Representation.trivial_apply ℚ g x)
    (isContinuousLinear_of_discrete _)

/-- `I` acts trivially on `ℋ⁰(K)_x̄`.
Catalogue: rt-def-local-monodromy-point-perverse-sheaf-curve. -/
theorem cohomologyZero_inertia {𝒢 : LocalGaloisGroup.{0}} {E : Type} [Field E] [TopologicalSpace E]
    (K : 𝒢.PerverseTraitSheaf E) (g : 𝒢.G) (hg : g ∈ 𝒢.inertia) :
    K.cohomologyZero.ρ g = LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact congrArg Submodule.Quotient.mk (LinearMap.congr_fun (K.termZero.special_inertia g hg) w)

/-- `G` acts continuously on `ℋ⁰(K)_x̄`.
Catalogue: rt-def-local-monodromy-point-perverse-sheaf-curve. -/
theorem continuous_cohomologyZero {𝒢 : LocalGaloisGroup.{0}} {E : Type} [Field E]
    [TopologicalSpace E] (K : 𝒢.PerverseTraitSheaf E) :
    Representation.IsContinuousLinear K.cohomologyZero.ρ := by
  obtain ⟨i, hi⟩ := (LinearMap.range K.d.special.hom.hom.hom).mkQ.exists_rightInverse_of_surjective
    (Submodule.range_mkQ _)
  exact isContinuousLinear_of_comp i (LinearMap.range K.d.special.hom.hom.hom).mkQ
    (fun g w => congrArg (K.cohomologyZero.ρ g) (LinearMap.congr_fun hi w))
    K.termZero.continuous_special

/-- `ℋ⁰(K)` is a sheaf supported at `x`: with generic stalk `0` it is one of Deligne's triples. -/
theorem PerverseTraitSheaf.exists_special_eq_cohomologyZero {𝒢 : LocalGaloisGroup.{0}}
    (K : 𝒢.PerverseTraitSheaf ℚ) :
    ∃ F : 𝒢.TraitSheaf ℚ, F.special = K.cohomologyZero ∧ F.rank = 0 :=
  ⟨{ localMonodromy := FDRep.of (Representation.trivial ℚ 𝒢.G PUnit)
     special := K.cohomologyZero
     special_inertia := cohomologyZero_inertia K
     sp := 0
     sp_comm := fun _ => by rw [LinearMap.zero_comp, LinearMap.comp_zero]
     p_ne_zero := K.termZero.p_ne_zero
     isSmooth := ⟨⊤, isOpen_univ, fun _ _ _ => rfl⟩
     continuous_localMonodromy := isContinuousLinear_trivial _ _ _
     continuous_special := continuous_cohomologyZero K }, rfl, finrank_zero_of_subsingleton⟩

/-- The local monodromy of `(j_* sign)[1]` is the sign character: rank `1`, Swan conductor `1`
(not the stalk `ℋ⁻¹(K)_x̄ = 0`, nor `ℋ⁰`).
Catalogue: rt-def-local-monodromy-point-perverse-sheaf-curve. -/
theorem asPerverse_localMonodromy : finrank ℚ asPerverse.localMonodromy = 1 ∧
    (toy 1).swanConductor (MonoidHom.id _) asPerverse.localMonodromy.ρ (toy_p_ne_zero 1)
      (isSmooth_of_discrete _ _) = 1 :=
  ⟨(rank_shiftAdd _ _ _ _ _).trans (Module.finrank_self ℚ),
    (swanConductorAt_shiftAdd _ _ _ _ _).trans swanConductor_sign⟩

/-- The local monodromy of the constant `ℚ[1]` is trivial (`I` acts trivially).
Catalogue: rt-def-local-monodromy-point-perverse-sheaf-curve. -/
theorem constPerverse_localMonodromy (g : C₂) (w : constPerverse.localMonodromy) :
    constPerverse.localMonodromy.ρ g w = w :=
  Subtype.ext (Representation.trivial_apply ℚ g (show ℚ from w.1))

/-- The local monodromy of `(j_! ℚ)[1]` is `ℚ`, of rank `1`, although the stalk `ℋ⁻¹(K)_x̄` and
`ℋ⁰(K)_x̄` are `0`: it is the generic stalk `ℋ⁻¹(K)_η̄`.
Catalogue: rt-def-local-monodromy-point-perverse-sheaf-curve. -/
theorem jShriekPerverse_localMonodromy : finrank ℚ jShriekPerverse.localMonodromy = 1 ∧
    finrank ℚ jShriekPerverse.cohomologyNegOne.special = 0 ∧
    finrank ℚ jShriekPerverse.cohomologyZero = 0 :=
  ⟨(rank_shiftAdd _ _ _ _ _).trans (Module.finrank_self ℚ),
    (rankAt_shiftAdd _ _ _ _ _).trans finrank_zeroRep,
    (finrank_cohomologyZero_shiftAdd _ _ _ _ _).trans finrank_zeroRep⟩

/-- `ℚ[1]` is lisse at `x`.
Catalogue: rt-def-open-locus-smoothness-perverse-sheaf-curve. -/
theorem mem_openLocus_const : constPerverse.IsLisse :=
  (isLisse_shiftAdd _ _ _ _ _).2 ⟨Function.bijective_id, finrank_zeroRep⟩

/-- `(j_! ℚ)[1]` is not lisse at `x` (`sp` injective, not surjective).
Catalogue: rt-def-open-locus-smoothness-perverse-sheaf-curve. -/
theorem not_mem_openLocus_jShriek : ¬ jShriekPerverse.IsLisse := by
  intro h
  have hs : Function.Surjective jShriekConst.sp := ((isLisse_shiftAdd _ _ _ _ _).1 h).1.2
  obtain ⟨y, hy⟩ := hs (1 : ℚ)
  exact zero_ne_one (α := ℚ) hy

/-- `δ_x` is not lisse at `x` (`ℋ⁰(K)_x ≠ 0`), although `ℋ⁻¹ = 0` is.
Catalogue: rt-def-open-locus-smoothness-perverse-sheaf-curve. -/
theorem not_mem_openLocus_delta : ¬ delta.IsLisse := by
  intro h
  have h0 : finrank ℚ delta.cohomologyZero = 0 := h.2
  rw [show finrank ℚ delta.cohomologyZero = 1 from
    (finrank_cohomologyZero_shiftAdd _ _ _ _ _).trans (Module.finrank_self ℚ)] at h0
  exact one_ne_zero h0

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

section Continuity

/-- A profinite group with the trivial filtration, `I = 1`: the Galois group of an unramified
extension. -/
abbrev unramified (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] : LocalGaloisGroup.{0} where
  G := G
  p := 2
  prime := Nat.prime_two
  ramification _ := ⊥
  antitone _ _ _ := le_rfl
  isClosed _ := isClosed_singleton
  normal _ := Subgroup.normal_bot
  leftContinuous v hv := by
    have : Nonempty (Set.Iio v) := ⟨⟨0, hv⟩⟩
    exact iInf_const.symm
  separated := iInf_const
  isProP g hg _ _ h1 := ⟨0, by
    have h := Subgroup.topologicalClosure_minimal (⨆ _ : Set.Ioi (0 : ℝ), (⊥ : Subgroup G))
      (iSup_le fun _ => le_rfl) (isClosed_singleton (x := (1 : G))) hg
    rwa [pow_zero, pow_one, Subgroup.mem_bot.1 h]⟩

theorem isSmooth_unramified {G E V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [Field E] [AddCommGroup V] [Module E V]
    (ρ : Representation E G V) : (unramified G).IsSmoothOnWildInertia (MonoidHom.id _) ρ :=
  ⟨⊤, isOpen_univ, fun g hg _ => by
    have h := Subgroup.topologicalClosure_minimal (⨆ _ : Set.Ioi (0 : ℝ), (⊥ : Subgroup G))
      (iSup_le fun _ => le_rfl) (isClosed_singleton (x := (1 : G))) hg
    rw [show g = 1 from Subgroup.mem_bot.1 h, map_one]⟩

local instance : TotallyDisconnectedSpace ℤ_[3]ˣ :=
  ⟨isTotallyDisconnected_of_image Units.continuous_val.continuousOn Units.val_injective
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩

/-- The character of `ℤ_3^×` on `ℚ_3` by multiplication. -/
def cyclotomicRep : Representation ℚ_[3] ℤ_[3]ˣ ℚ_[3] :=
  (Algebra.lmul ℚ_[3] ℚ_[3]).toRingHom.toMonoidHom.comp
    ((algebraMap ℤ_[3] ℚ_[3]).toMonoidHom.comp (Units.coeHom ℤ_[3]))

theorem isContinuousLinear_cyclotomicRep : cyclotomicRep.IsContinuousLinear := by
  have h : Continuous fun x : ℤ_[3] => (x : ℚ_[3]) := continuous_subtype_val
  rw [Representation.IsContinuousLinear, ← eq_moduleTopology ℚ_[3] ℚ_[3]]
  exact ((h.comp Units.continuous_val).comp continuous_fst).mul continuous_snd

/-- The Tate twist `ℚ_3(1)` on the trait `Spec 𝔽₂[[t]]`: `ℤ_3^×` is the Galois group of the field
`𝔽₂(μ_{3^∞})` over `𝔽₂` (as `2` generates it topologically), and acts on `ℚ_3` by multiplication. A
sheaf on which `G` acts continuously, but not through a finite quotient.
Catalogue: rt-def-local-monodromy-representation. -/
def tateTwist : (unramified ℤ_[3]ˣ).TraitSheaf ℚ_[3] where
  localMonodromy := FDRep.of cyclotomicRep
  special := FDRep.of cyclotomicRep
  special_inertia g hg := by
    rw [show g = 1 from Subgroup.mem_bot.1 hg]
    exact map_one cyclotomicRep
  sp := LinearMap.id
  sp_comm _ := rfl
  p_ne_zero := Nat.cast_ne_zero.2 two_ne_zero
  isSmooth := isSmooth_unramified _
  continuous_localMonodromy := isContinuousLinear_cyclotomicRep
  continuous_special := isContinuousLinear_cyclotomicRep

/-- Only `1` acts trivially on `ℚ_3(1)`.
Catalogue: rt-def-local-monodromy-representation. -/
theorem tateTwist_faithful (g : ℤ_[3]ˣ) (h : tateTwist.localMonodromy.ρ g = LinearMap.id) :
    g = 1 := by
  have h1 : ((g : ℤ_[3]) : ℚ_[3]) * 1 = 1 := LinearMap.congr_fun h (1 : ℚ_[3])
  rw [mul_one] at h1
  exact Units.ext (Subtype.ext h1)

/-- A discontinuous action is none of a sheaf, though `I` acts trivially and so `P` through a finite
quotient: for `G = ℤ_2`, the Galois group of an unramified extension, and a non-zero additive map
`f : ℤ_2 → ℚ_3`, the action `x (a, b) = (a + f(x) b, b)` is neither that on the `F_η̄` nor that on
the `F_x̄` of a sheaf, nor that on the `ℋ⁰(K)_x̄` of a perverse one.
Catalogue: rt-def-local-monodromy-representation. -/
theorem isEmpty_iso_unipotentRep (f : ℤ_[2] →+ ℚ_[3]) (hf : f ≠ 0) :
    (∀ F : (unramified (Multiplicative ℤ_[2])).TraitSheaf ℚ_[3],
      IsEmpty (F.localMonodromy ≅ FDRep.of (unipotentRep f)) ∧
        IsEmpty (F.special ≅ FDRep.of (unipotentRep f))) ∧
    ∀ K : (unramified (Multiplicative ℤ_[2])).PerverseTraitSheaf ℚ_[3],
      IsEmpty (K.cohomologyZero ≅ FDRep.of (unipotentRep f)) :=
  have h {V : FDRep ℚ_[3] (Multiplicative ℤ_[2])} (hV : Representation.IsContinuousLinear V.ρ) :
      IsEmpty (V ≅ FDRep.of (unipotentRep f)) :=
    ⟨fun e => hf (eq_zero_of_isContinuousLinear f (isContinuousLinear_of_iso e hV))⟩
  ⟨fun F => ⟨h F.continuous_localMonodromy, h F.continuous_special⟩,
    fun K => h (continuous_cohomologyZero K)⟩

end Continuity

section Gluing

/-- The Galois group `ℤ_3` of the union of the fields `k((π^{1/3ⁿ}))` over `k((π))`, for `k`
algebraically closed of characteristic `2`: `I = G` and `P = 1`. -/
abbrev tame : LocalGaloisGroup.{0} where
  G := Multiplicative ℤ_[3]
  p := 2
  prime := Nat.prime_two
  ramification v := if v ≤ 0 then ⊤ else ⊥
  antitone v w hvw := by
    dsimp only
    split_ifs with h₁ h₂
    exacts [le_rfl, absurd (hvw.trans h₁) h₂, bot_le, le_rfl]
  isClosed v := by
    split_ifs
    exacts [isClosed_univ, isClosed_singleton]
  normal v := by
    split_ifs
    exacts [Subgroup.normal_of_characteristic _, Subgroup.normal_bot]
  leftContinuous v hv := by
    rw [if_neg (not_le.2 hv)]
    exact (eq_bot_iff.2 (iInf_le_of_le ⟨v / 2, half_lt_self hv⟩
      (by rw [if_neg (not_le.2 (half_pos hv))]))).symm
  separated := eq_bot_iff.2 (iInf_le_of_le 1 (by rw [if_neg (not_le.2 one_pos)]))
  isProP g hg _ _ h1 := ⟨0, by
    have h := Subgroup.topologicalClosure_minimal _ (iSup_le fun v : Set.Ioi (0 : ℝ) =>
      (if_neg (not_le.2 v.2)).le) (isClosed_singleton (x := (1 : Multiplicative ℤ_[3]))) hg
    rwa [pow_zero, pow_one, Subgroup.mem_bot.1 h]⟩

theorem mem_inertia_tame (g : tame.G) : g ∈ tame.inertia := by
  show g ∈ (if (0 : ℝ) ≤ 0 then (⊤ : Subgroup (Multiplicative ℤ_[3])) else ⊥)
  rw [if_pos le_rfl]
  exact Subgroup.mem_top _

theorem isSmooth_tame {E V : Type} [Field E] [AddCommGroup V] [Module E V]
    (ρ : Representation E tame.G V) : tame.IsSmoothOnWildInertia (MonoidHom.id _) ρ :=
  ⟨⊤, isOpen_univ, fun g hg _ => by
    have h := Subgroup.topologicalClosure_minimal _ (iSup_le fun v : Set.Ioi (0 : ℝ) =>
      (if_neg (not_le.2 v.2)).le) (isClosed_singleton (x := (1 : Multiplicative ℤ_[3]))) hg
    rw [show g = 1 from Subgroup.mem_bot.1 h, map_one]⟩

/-- The action `x (a, b) = (a + x b, b)` of `ℤ_3` on `ℚ_3²`. -/
def jordanRep : Representation ℚ_[3] (Multiplicative ℤ_[3]) (ℚ_[3] × ℚ_[3]) where
  toFun x := (LinearMap.fst _ _ _ + (x.toAdd : ℚ_[3]) • LinearMap.snd _ _ _).prod
    (LinearMap.snd _ _ _)
  map_one' := LinearMap.ext fun v => Prod.ext (by simp) rfl
  map_mul' x y := LinearMap.ext fun v => Prod.ext (by simp [add_mul]; ring) rfl

theorem isContinuousLinear_jordanRep : jordanRep.IsContinuousLinear := by
  have h : Continuous fun x : ℤ_[3] => (x : ℚ_[3]) := continuous_subtype_val
  rw [Representation.IsContinuousLinear, ← eq_moduleTopology ℚ_[3] (ℚ_[3] × ℚ_[3])]
  exact ((continuous_fst.comp continuous_snd).add (((h.comp continuous_toAdd).comp
    continuous_fst).mul (continuous_snd.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd)

/-- The constant sheaf `ℚ_3` on the trait of `tame`. -/
def constTame : tame.TraitSheaf ℚ_[3] where
  localMonodromy := FDRep.of (Representation.trivial ℚ_[3] _ ℚ_[3])
  special := FDRep.of (Representation.trivial ℚ_[3] _ ℚ_[3])
  special_inertia _ _ := rfl
  sp := LinearMap.id
  sp_comm _ := rfl
  p_ne_zero := Nat.cast_ne_zero.2 two_ne_zero
  isSmooth := isSmooth_tame _
  continuous_localMonodromy := isContinuousLinear_trivial _ _ _
  continuous_special := isContinuousLinear_trivial _ _ _

/-- `Rj_* ℚ_3[1]`, as the complex `j_* V → ℚ_3` for the module `V` of `jordanRep` and its quotient
`ℚ_3`: `ℋ⁻¹ = ℚ_3`, and `ℋ⁰` is `H¹(I, ℚ_3) = ℚ_3` at `x`.
Catalogue: rt-def-local-monodromy-point-perverse-sheaf-curve. -/
def rjConstPerverse : tame.PerverseTraitSheaf ℚ_[3] where
  termNegOne :=
    { localMonodromy := FDRep.of jordanRep
      special := FDRep.of (Representation.trivial ℚ_[3] _ ℚ_[3])
      special_inertia := fun _ _ => rfl
      sp := LinearMap.inl _ _ _
      sp_comm := fun g => LinearMap.ext fun a => Prod.ext (by
        show a = a + (((show Multiplicative ℤ_[3] from g).toAdd : ℤ_[3]) : ℚ_[3]) * 0
        rw [mul_zero, add_zero]) rfl
      p_ne_zero := Nat.cast_ne_zero.2 two_ne_zero
      isSmooth := isSmooth_tame _
      continuous_localMonodromy := isContinuousLinear_jordanRep
      continuous_special := isContinuousLinear_trivial _ _ _ }
  termZero := constTame
  d :=
    { localMonodromy := ⟨FGModuleCat.ofHom (LinearMap.snd _ _ _), fun _ => rfl⟩
      special := 0
      comm := LinearMap.ext fun _ => rfl }
  surjective_d b := ⟨(0, b), rfl⟩
  injective_sp _ _ h := Subtype.ext (congrArg (fun t => (t.1 : ℚ_[3] × ℚ_[3]).1) h)

/-- `ℚ_3[1] ⊕ i_* ℚ_3`, with the same cohomology sheaves as `Rj_* ℚ_3[1]`.
Catalogue: rt-def-local-monodromy-point-perverse-sheaf-curve. -/
def constAddPerverse : tame.PerverseTraitSheaf ℚ_[3] :=
  shiftAdd constTame Function.injective_id (FDRep.of (Representation.trivial ℚ_[3] _ ℚ_[3]))
    (fun _ _ => rfl) (isContinuousLinear_trivial _ _ _)

/-- `Rj_* ℚ_3[1]` and `ℚ_3[1] ⊕ i_* ℚ_3` have the same `ℋ⁻¹` and the same `ℋ⁰`.
Catalogue: rt-def-local-monodromy-point-perverse-sheaf-curve. -/
theorem cohomology_rjConstPerverse :
    (∃ (e : rjConstPerverse.cohomologyNegOne.localMonodromy ≃ₗ[ℚ_[3]]
        constAddPerverse.cohomologyNegOne.localMonodromy)
      (e' : rjConstPerverse.cohomologyNegOne.special ≃ₗ[ℚ_[3]]
        constAddPerverse.cohomologyNegOne.special),
      (∀ g v, e (rjConstPerverse.cohomologyNegOne.localMonodromy.ρ g v) =
        constAddPerverse.cohomologyNegOne.localMonodromy.ρ g (e v)) ∧
      ∀ s, e (rjConstPerverse.cohomologyNegOne.sp s) =
        constAddPerverse.cohomologyNegOne.sp (e' s)) ∧
    finrank ℚ_[3] rjConstPerverse.cohomologyZero =
      finrank ℚ_[3] constAddPerverse.cohomologyZero := by
  let e : LinearMap.ker (LinearMap.snd ℚ_[3] ℚ_[3] ℚ_[3]) ≃ₗ[ℚ_[3]]
      LinearMap.ker (0 : ℚ_[3] →ₗ[ℚ_[3]] PUnit) :=
    { toFun v := ⟨v.1.1, rfl⟩
      invFun a := ⟨(a.1, 0), rfl⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv v := Subtype.ext (Prod.ext rfl v.2.symm)
      right_inv _ := rfl }
  refine ⟨⟨e, LinearEquiv.refl _ _, fun g v => Subtype.ext ?_, fun _ => rfl⟩, rfl⟩
  have hv : (show ℚ_[3] × ℚ_[3] from v.1).2 = 0 := v.2
  show (show ℚ_[3] × ℚ_[3] from v.1).1 +
    (((show Multiplicative ℤ_[3] from g).toAdd : ℤ_[3]) : ℚ_[3]) *
      (show ℚ_[3] × ℚ_[3] from v.1).2 = (show ℚ_[3] × ℚ_[3] from v.1).1
  rw [hv, mul_zero, add_zero]

end Gluing

section Isomorphic

open ComplementaryLemmas.PerverseTraitSheaf

variable {𝒢 : LocalGaloisGroup.{0}} {E : Type} [Field E] [TopologicalSpace E]
  {K K' : 𝒢.PerverseTraitSheaf E}

omit [TopologicalSpace E] in
theorem map_repρ {V W : FDRep E 𝒢.G} (f : V ⟶ W) (g : 𝒢.G) (v : V) :
    f.hom.hom.hom (V.ρ g v) = W.ρ g (f.hom.hom.hom v) :=
  LinearMap.congr_fun (congrArg (fun t => t.hom.hom) (f.comm g)) v

theorem Hom.comm_generic (f : Hom K K') (v : K.termNegOne.localMonodromy) :
    K'.d.localMonodromy.hom.hom.hom (f.negOne.localMonodromy.hom.hom.hom v) =
      f.zero.localMonodromy.hom.hom.hom (K.d.localMonodromy.hom.hom.hom v) :=
  (LinearMap.congr_fun (congrArg (fun t => t.localMonodromy.hom.hom.hom) f.comm) v).symm

/-- The stalks of `ℋ⁻¹(K)` at `η̄` and at `x̄` and that of `ℋ⁰(K)` at `x̄` depend only on the
perverse sheaf.
Catalogue: rt-def-local-monodromy-point-perverse-sheaf-curve. -/
theorem exists_equiv_of_isQuasiIso (f : Hom K K') (hf : f.IsQuasiIso) :
    (∃ e : K.localMonodromy ≃ₗ[E] K'.localMonodromy,
      ∀ g v, e (K.localMonodromy.ρ g v) = K'.localMonodromy.ρ g (e v)) ∧
    K.cohomologyNegOne.rankAt = K'.cohomologyNegOne.rankAt ∧
    finrank E K.cohomologyZero = finrank E K'.cohomologyZero := by
  refine ⟨⟨LinearEquiv.ofBijective (f.negOne.localMonodromy.hom.hom.hom.restrict hf.1.mapsTo)
    ⟨fun v w h => Subtype.ext (hf.1.injOn v.2 w.2 (congrArg Subtype.val h)), fun w => ?_⟩,
      fun g v => Subtype.ext (map_repρ f.negOne.localMonodromy g v.1)⟩,
    (LinearEquiv.ofBijective (f.negOne.special.hom.hom.hom.restrict hf.2.1.mapsTo)
      ⟨fun v w h => Subtype.ext (hf.2.1.injOn v.2 w.2 (congrArg Subtype.val h)),
        fun w => ?_⟩).finrank_eq,
    (LinearEquiv.ofBijective _ hf.2.2).finrank_eq⟩
  · obtain ⟨v, hv, h⟩ := hf.1.surjOn w.2
    exact ⟨⟨v, hv⟩, Subtype.ext h⟩
  · obtain ⟨v, hv, h⟩ := hf.2.1.surjOn w.2
    exact ⟨⟨v, hv⟩, Subtype.ext h⟩

/-- Isomorphic complexes have the same rank and the same total drop in rank at `x`.
Catalogue: rt-def-swan-conductor-artin-conductor-sheaf-point. -/
theorem rankAt_totalDropInRank_of_isomorphic (h : Isomorphic K K') :
    K.rankAt = K'.rankAt ∧ K.totalDropInRank = K'.totalDropInRank := by
  induction h with
  | refl => exact ⟨rfl, rfl⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans _ _ _ _ _ ih ih' => exact ⟨ih.1.trans ih'.1, ih.2.trans ih'.2⟩
  | rel K K' h =>
    obtain ⟨f, hf⟩ := h
    obtain ⟨⟨e, he⟩, h1, h0⟩ := exists_equiv_of_isQuasiIso f hf
    have hr : K.rankAt = K'.rankAt := by
      rw [PerverseTraitSheaf.rankAt, PerverseTraitSheaf.rankAt, h1, h0]
    have hs : K.cohomologyNegOne.swanConductorAt = K'.cohomologyNegOne.swanConductorAt :=
      swanConductor_congr _ e he
    have hg : K.cohomologyNegOne.rank = K'.cohomologyNegOne.rank := e.finrank_eq
    refine ⟨hr, ?_⟩
    rw [PerverseTraitSheaf.totalDropInRank, PerverseTraitSheaf.totalDropInRank, hr, hs, hg]

/-- On the generic stalk, every vector of `K⁰` that comes from the stalk at `x` is the image of an
`I`-invariant vector of `K⁻¹`: the map `ℋ⁰(K)_x̄ → H¹(I, ℋ⁻¹(K)_η̄)` that `K` gives is zero. -/
def HasInvariantLifts (K : 𝒢.PerverseTraitSheaf E) : Prop :=
  ∀ w : K.termZero.special, ∃ v : K.termNegOne.localMonodromy,
    K.d.localMonodromy.hom.hom.hom v = K.termZero.sp w ∧
      ∀ g ∈ 𝒢.inertia, K.termNegOne.localMonodromy.ρ g v = v

theorem hasInvariantLifts_iff (h : Isomorphic K K') :
    HasInvariantLifts K ↔ HasInvariantLifts K' := by
  induction h with
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  | rel K K' h =>
    obtain ⟨f, hf⟩ := h
    have hsp (F F' : 𝒢.TraitSheaf E) (q : F ⟶ F') (s : F.special) :
        F'.sp (q.special.hom.hom.hom s) = q.localMonodromy.hom.hom.hom (F.sp s) :=
      LinearMap.congr_fun q.comm s
    refine ⟨fun hK w' => ?_, fun hK' w => ?_⟩
    · obtain ⟨x, hx⟩ := hf.2.2.2 (Submodule.Quotient.mk w')
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨s, hs⟩ := (Submodule.Quotient.eq _).1 hx.symm
      obtain ⟨v, hv, hI⟩ := hK w
      refine ⟨f.negOne.localMonodromy.hom.hom.hom v + K'.termNegOne.sp s, ?_, fun g hg => ?_⟩
      · rw [map_add, Hom.comm_generic, hv, ← hsp, ← hsp, ← map_add, hs, add_sub_cancel]
      · rw [map_add, ← map_repρ, hI g hg]
        exact congrArg _ ((LinearMap.congr_fun (K'.termNegOne.sp_comm g) s).symm.trans (congrArg _
          (LinearMap.congr_fun (K'.termNegOne.special_inertia g hg) s)))
    · obtain ⟨v', hv', hI⟩ := hK' (f.zero.special.hom.hom.hom w)
      obtain ⟨v, hv⟩ := K.surjective_d (K.termZero.sp w)
      obtain ⟨u, hu, hu'⟩ := hf.1.surjOn (a := v' - f.negOne.localMonodromy.hom.hom.hom v) (by
        show K'.d.localMonodromy.hom.hom.hom _ = 0
        rw [map_sub, hv', Hom.comm_generic, hv, hsp, sub_self])
      have hd : K.d.localMonodromy.hom.hom.hom (v + u) = K.termZero.sp w := by
        rw [map_add, hv, show K.d.localMonodromy.hom.hom.hom u = 0 from hu, add_zero]
      refine ⟨v + u, hd, fun g hg => sub_eq_zero.1 (hf.1.injOn (x₂ := 0) ?_ (map_zero _) ?_)⟩
      · show K.d.localMonodromy.hom.hom.hom _ = 0
        rw [map_sub, map_repρ, hd, sub_eq_zero]
        exact (LinearMap.congr_fun (K.termZero.sp_comm g) w).symm.trans (congrArg _
          (LinearMap.congr_fun (K.termZero.special_inertia g hg) w))
      · rw [map_sub, map_repρ, map_add, hu', add_sub_cancel, hI g hg, sub_self, map_zero]

/-- `Rj_* ℚ_3[1]` and `ℚ_3[1] ⊕ i_* ℚ_3` are different perverse sheaves, though `ℋ⁻¹` and `ℋ⁰` are
the same for both (`cohomology_rjConstPerverse`). Catches a perverse sheaf given by its two
cohomology sheaves alone.
Catalogue: rt-def-local-monodromy-point-perverse-sheaf-curve. -/
theorem not_isomorphic_rjConstPerverse :
    ¬ Isomorphic rjConstPerverse constAddPerverse := fun h => by
  obtain ⟨v, hv, hI⟩ := (hasInvariantLifts_iff h).2 (fun _ => ⟨0, rfl, fun _ _ => map_zero _⟩)
    (show ℚ_[3] from 1)
  have h1 := congrArg (fun t : ℚ_[3] × ℚ_[3] => t.1)
    (hI (Multiplicative.ofAdd (1 : ℤ_[3])) (mem_inertia_tame _))
  have h2 : (show ℚ_[3] × ℚ_[3] from v).2 = 1 := hv
  change (show ℚ_[3] × ℚ_[3] from v).1 + ((1 : ℤ_[3]) : ℚ_[3]) * (show ℚ_[3] × ℚ_[3] from v).2 =
    (show ℚ_[3] × ℚ_[3] from v).1 at h1
  rw [h2, PadicInt.coe_one, one_mul, add_eq_left] at h1
  exact one_ne_zero h1

end Isomorphic

/-- Pure slope `1`: if `g ∈ G^{(v)}` for `v ≤ 1`, `G^{(v)} = 1` for `v > 1` and `g` acts by
`-1`, then `V_1 = V` and `V_v = 0` for `v ≠ 1`. -/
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
      simp
    · intro _ w _ hw
      exact zero_of w (hw g (hg 1 le_rfl))
  · refine sSup_eq_bot.2 fun W hW => eq_bot_iff.2 fun w hw => (Submodule.mem_bot ℚ).2 ?_
    obtain ⟨h0, -, hfix, hinv⟩ := hW
    rcases lt_or_gt_of_ne hv with hlt | hgt
    · exact zero_of w (hfix g (Subgroup.mem_iSup_of_mem ⟨1, hlt⟩ (hg 1 le_rfl)) w hw)
    · refine hinv (by linarith) w hw fun h hh => ?_
      rw [hbot v hgt] at hh
      obtain rfl : h = 1 := Subgroup.mem_bot.1 hh
      simp

/-- A module pure of slope `1` (as in `slopePart_of_neg`) has Swan conductor its rank. -/
theorem swanConductor_of_neg (𝒢 : LocalGaloisGroup.{0}) {V : Type} [AddCommGroup V]
    [Module ℚ V] (ρ : Representation ℚ 𝒢.G V) (g : 𝒢.G) (hg : ∀ v ≤ 1, g ∈ 𝒢.ramification v)
    (hbot : ∀ v, 1 < v → 𝒢.ramification v = ⊥) (hneg : ∀ w, ρ g w = -w) {hE hρ} :
    𝒢.swanConductor (MonoidHom.id _) ρ hE hρ = finrank ℚ V := by
  rw [LocalGaloisGroup.swanConductor, finsum_eq_single _ (1 : ℝ)]
  · rw [slopePart_of_neg 𝒢 ρ g hg hbot hneg, if_pos rfl, finrank_top, one_mul]
  · intro v hv
    rw [slopePart_of_neg 𝒢 ρ g hg hbot hneg, if_neg hv]
    simp

/-- A module with trivial action has Swan conductor `0`. -/
theorem swanConductor_of_trivial (𝒢 : LocalGaloisGroup.{0}) {E V : Type} [Field E] [AddCommGroup V]
    [Module E V] (ρ : Representation E 𝒢.G V) (htriv : ∀ g w, ρ g w = w) {hE hρ} :
    𝒢.swanConductor (MonoidHom.id _) ρ hE hρ = 0 := by
  rw [LocalGaloisGroup.swanConductor]
  refine (finsum_congr fun v => ?_).trans finsum_zero
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · have : 𝒢.slopePart (MonoidHom.id _) ρ hE hρ v = ⊥ :=
      sSup_eq_bot.2 fun W hW => eq_bot_iff.2 fun w hw => (Submodule.mem_bot E).2
        (hW.2.2.2 (lt_of_le_of_ne hW.1 (Ne.symm hv)) w hw fun g _ => htriv g w)
    rw [this]
    simp

/-- `S₃ = D₃`, discrete. -/
def S₃ : Type := DihedralGroup 3

instance : Group S₃ := inferInstanceAs (Group (DihedralGroup 3))
instance : DecidableEq S₃ := inferInstanceAs (DecidableEq (DihedralGroup 3))
instance : Fintype S₃ := inferInstanceAs (Fintype (DihedralGroup 3))
instance : TopologicalSpace S₃ := ⊥
instance : DiscreteTopology S₃ := ⟨rfl⟩

/-- The rotation `ρ^i`. -/
def rot (i : ZMod 3) : S₃ := DihedralGroup.r i

/-- The reflection `s ρ^i`. -/
def refl (i : ZMod 3) : S₃ := DihedralGroup.sr i

theorem rot_mul_rot (i j : ZMod 3) : rot i * rot j = rot (i + j) := DihedralGroup.r_mul_r i j
theorem rot_mul_refl (i j : ZMod 3) : rot i * refl j = refl (j - i) := DihedralGroup.r_mul_sr i j
theorem refl_mul_rot (i j : ZMod 3) : refl i * rot j = refl (i + j) := DihedralGroup.sr_mul_r i j
theorem refl_mul_refl (i j : ZMod 3) : refl i * refl j = rot (j - i) := DihedralGroup.sr_mul_sr i j
theorem rot_zero : rot 0 = 1 := rfl

/-- `P = C₃`, the rotations. -/
def C₃S : Subgroup S₃ where
  carrier := {g | ∃ i, g = rot i}
  mul_mem' := by
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    exact ⟨i + j, rot_mul_rot i j⟩
  one_mem' := ⟨0, rfl⟩
  inv_mem' := by
    rintro _ ⟨i, rfl⟩
    exact ⟨-i, DihedralGroup.inv_r i⟩

theorem rot_mem (i : ZMod 3) : rot i ∈ C₃S := ⟨i, rfl⟩

theorem normal_C₃S : C₃S.Normal := ⟨by
  rintro _ ⟨i, rfl⟩ g
  rcases g with j | j
  · exact ⟨i, by
      show DihedralGroup.r j * DihedralGroup.r i * (DihedralGroup.r j)⁻¹ = DihedralGroup.r i
      simp⟩
  · exact ⟨-i, by
      show DihedralGroup.sr j * DihedralGroup.r i * (DihedralGroup.sr j)⁻¹ = DihedralGroup.r (-i)
      simp⟩⟩

/-- The filtration: `G` for `v ≤ 0`, `P` for `0 < v ≤ 1/2`, `1` for `v > 1/2`. -/
def ramS₃ (v : ℝ) : Subgroup S₃ := if v ≤ 0 then ⊤ else if v ≤ 1 / 2 then C₃S else ⊥

theorem ramS₃_of_nonpos {v : ℝ} (h : v ≤ 0) : ramS₃ v = ⊤ := if_pos h

theorem ramS₃_of_pos_of_le {v : ℝ} (h₀ : 0 < v) (h₁ : v ≤ 1 / 2) : ramS₃ v = C₃S := by
  rw [ramS₃, if_neg (not_le.2 h₀), if_pos h₁]

theorem ramS₃_of_half_lt {v : ℝ} (h : 1 / 2 < v) : ramS₃ v = ⊥ := by
  rw [ramS₃, if_neg (by linarith), if_neg (not_le.2 h)]

theorem ramS₃_antitone : Antitone ramS₃ := by
  intro v w hvw
  by_cases hw : w ≤ 0
  · rw [ramS₃_of_nonpos hw, ramS₃_of_nonpos (hvw.trans hw)]
  by_cases hw1 : w ≤ 1 / 2
  · rw [ramS₃_of_pos_of_le (not_le.1 hw) hw1]
    by_cases hv : v ≤ 0
    · rw [ramS₃_of_nonpos hv]
      exact le_top
    · rw [ramS₃_of_pos_of_le (not_le.1 hv) (hvw.trans hw1)]
  · rw [ramS₃_of_half_lt (not_le.1 hw1)]
    exact bot_le

theorem closure_iSup_ramS₃_le :
    (⨆ v : Set.Ioi (0 : ℝ), ramS₃ v).topologicalClosure ≤ C₃S := by
  refine Subgroup.topologicalClosure_minimal _ (iSup_le fun v => ?_) (isClosed_discrete _)
  rcases le_or_gt (v : ℝ) (1 / 2) with h₁ | h₁
  · rw [ramS₃_of_pos_of_le v.2 h₁]
  · rw [ramS₃_of_half_lt h₁]
    exact bot_le

theorem rot_pow_three (i : ZMod 3) : rot i ^ 3 = 1 := by
  revert i
  decide

/-- `G = S₃` with `G^{(v)} = G, C₃, 1` for `v ≤ 0`, `0 < v ≤ 1/2`, `v > 1/2`; `p = 3`: the
Galois group of `K(π₁, y)/K`, `π₁² = π`, `y³ - y = π₁⁻¹` (`K = k((π))`, `p = 3`), the
Artin–Schreier break `1` of `G₁ = C₃` read at `1/2` on `G`. -/
abbrev toyS₃ : LocalGaloisGroup.{0} where
  G := S₃
  p := 3
  prime := Nat.prime_three
  ramification := ramS₃
  antitone := ramS₃_antitone
  isClosed _ := isClosed_discrete _
  normal v := by
    unfold ramS₃
    split_ifs
    · exact Subgroup.normal_of_characteristic _
    · exact normal_C₃S
    · exact Subgroup.normal_of_characteristic _
  leftContinuous v hv := by
    refine le_antisymm (le_iInf fun w => ramS₃_antitone (Set.mem_Iio.1 w.2).le) ?_
    rcases le_or_gt v (1 / 2) with h₁ | h₁
    · refine iInf_le_of_le ⟨v / 2, Set.mem_Iio.2 (by linarith)⟩ ?_
      rw [ramS₃_of_pos_of_le (by linarith) (by linarith), ramS₃_of_pos_of_le hv h₁]
    · refine iInf_le_of_le ⟨(1 / 2 + v) / 2, Set.mem_Iio.2 (by linarith)⟩ ?_
      rw [ramS₃_of_half_lt (by linarith)]
      exact bot_le
  separated := eq_bot_iff.2 (iInf_le_of_le 1 (by rw [ramS₃_of_half_lt (by norm_num)]))
  isProP g hg U _ hU := ⟨1, by
    obtain ⟨i, rfl⟩ := closure_iSup_ramS₃_le hg
    rw [pow_one, rot_pow_three]
    exact hU⟩

instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- `2 ∈ 𝔽₇ˣ`, of order `3`. -/
def two₇ : (ZMod 7)ˣ := ⟨2, 4, by decide, by decide⟩

/-- The index of a rotation or reflection. -/
def rotIndex : S₃ → ZMod 3
  | DihedralGroup.r i => i
  | DihedralGroup.sr i => i

/-- `ψ(ρ^i) = 2^i`, a nontrivial character of `C₃` with values in `𝔽₇ˣ`. -/
def psi : C₃S →* (ZMod 7)ˣ where
  toFun g := two₇ ^ (rotIndex g.1).val
  map_one' := rfl
  map_mul' := by
    rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩
    show two₇ ^ (i + j).val = two₇ ^ i.val * two₇ ^ j.val
    revert i j
    decide

/-- `ψ` on `ℤ/3`. -/
def psiVal (i : ZMod 3) : ZMod 7 := ((two₇ ^ i.val : (ZMod 7)ˣ) : ZMod 7)

theorem psi_rot (i : ZMod 3) : (psi ⟨rot i, rot_mem i⟩ : ZMod 7) = psiVal i := rfl

theorem psiVal_add (i j : ZMod 3) : psiVal (i + j) = psiVal i * psiVal j := by
  revert i j
  decide

theorem psiVal_zero : psiVal 0 = 1 := rfl

/-- `L_1 = ψ` on `𝔽₇`. -/
abbrev psiRankOne : Representation (ZMod 7) C₃S (ZMod 7) :=
  (Algebra.lmul (ZMod 7) (ZMod 7)).toRingHom.toMonoidHom.comp ((Units.coeHom (ZMod 7)).comp psi)

/-- `f_* ψ = Ind_{C₃}^{S₃} ψ`. -/
abbrev coindPsi : Representation (ZMod 7) S₃ (Representation.coindV C₃S.subtype psiRankOne) :=
  Representation.coind C₃S.subtype psiRankOne

theorem coindPsi_rot (f : Representation.coindV C₃S.subtype psiRankOne) (i : ZMod 3) :
    f.1 (rot i) = psiVal i * f.1 1 := by
  have := f.2 ⟨rot i, rot_mem i⟩ 1
  rwa [mul_one] at this

theorem coindPsi_refl (f : Representation.coindV C₃S.subtype psiRankOne) (j : ZMod 3) :
    f.1 (refl j) = psiVal (-j) * f.1 (refl 0) := by
  have := f.2 ⟨rot (-j), rot_mem (-j)⟩ (refl 0)
  change f.1 (rot (-j) * refl 0) = psiVal (-j) * f.1 (refl 0) at this
  rwa [rot_mul_refl, zero_sub, neg_neg] at this

/-- Values at `1` and `s`: `Ind_{C₃}^{S₃} ψ ≃ 𝔽₇²`. -/
def coindPsiEquiv : Representation.coindV C₃S.subtype psiRankOne ≃ₗ[ZMod 7] ZMod 7 × ZMod 7 where
  toFun f := (f.1 1, f.1 (refl 0))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun u := ⟨fun g => match g with
      | DihedralGroup.r i => psiVal i * u.1
      | DihedralGroup.sr j => psiVal (-j) * u.2, by
    rintro ⟨_, i, rfl⟩ g
    rcases g with j | j
    · show psiVal (i + j) * u.1 = psiVal i * (psiVal j * u.1)
      rw [psiVal_add, mul_assoc]
    · show psiVal (-(j - i)) * u.2 = psiVal i * (psiVal (-j) * u.2)
      rw [neg_sub, sub_eq_add_neg, psiVal_add, mul_assoc]⟩
  left_inv f := Subtype.ext (funext fun g => by
    rcases g with i | j
    · exact (coindPsi_rot f i).symm
    · exact (coindPsi_refl f j).symm)
  right_inv u := by
    show (psiVal 0 * u.1, psiVal (-0) * u.2) = u
    rw [neg_zero, psiVal_zero, one_mul, one_mul]

theorem coindPsiEquiv_rot_one (f : Representation.coindV C₃S.subtype psiRankOne) :
    coindPsiEquiv (coindPsi (rot 1) f) =
      (2 * (coindPsiEquiv f).1, 4 * (coindPsiEquiv f).2) := by
  show (f.1 (1 * rot 1), f.1 (refl 0 * rot 1)) = (2 * f.1 1, 4 * f.1 (refl 0))
  rw [one_mul, refl_mul_rot, coindPsi_rot, coindPsi_refl]
  rfl

theorem coindPsiEquiv_refl_zero (f : Representation.coindV C₃S.subtype psiRankOne) :
    coindPsiEquiv (coindPsi (refl 0) f) = ((coindPsiEquiv f).2, (coindPsiEquiv f).1) := by
  show (f.1 (1 * refl 0), f.1 (refl 0 * refl 0)) = (f.1 (refl 0), f.1 1)
  rw [one_mul, refl_mul_refl, sub_self, rot_zero]

theorem finrank_coindPsi : finrank (ZMod 7) (Representation.coindV C₃S.subtype psiRankOne) = 2 := by
  rw [coindPsiEquiv.finrank_eq, Module.finrank_prod, Module.finrank_self]

/-- `Ind_{C₃}^{S₃} ψ` has no nonzero `C₃`-fixed vector. -/
theorem eq_zero_of_rot_fixed (f : Representation.coindV C₃S.subtype psiRankOne)
    (hf : coindPsi (rot 1) f = f) : f = 0 := by
  have h := coindPsiEquiv_rot_one f
  rw [hf] at h
  have h1 := (Prod.ext_iff.1 h).1
  have h2 := (Prod.ext_iff.1 h).2
  refine coindPsiEquiv.injective (Prod.ext ?_ ?_)
  · rw [map_zero]
    exact (by decide : ∀ a : ZMod 7, a = 2 * a → a = 0) _ h1
  · rw [map_zero]
    exact (by decide : ∀ a : ZMod 7, a = 4 * a → a = 0) _ h2

/-- `Ind_{C₃}^{S₃} ψ` is irreducible (`ψ ≠ ψ⁻¹ = ψ^s`). -/
theorem isIrreducible_coindPsi : coindPsi.IsIrreducible := by
  have hne : coindPsiEquiv.symm (1, 0) ≠ 0 := by simp
  refine { exists_pair_ne := ⟨⊥, ⊤, fun h => hne ?_⟩, eq_bot_or_eq_top := fun W => ?_ }
  · have h' := congrArg Subrepresentation.toSubmodule h
    exact (Submodule.eq_bot_iff _).1 h'.symm _ Submodule.mem_top
  by_cases hW : ∀ v ∈ W.toSubmodule, v = 0
  · exact Or.inl (Subrepresentation.ext ((Submodule.eq_bot_iff _).2 hW))
  obtain ⟨f, hf, hf0⟩ : ∃ f ∈ W.toSubmodule, f ≠ 0 := by simpa using hW
  have mem_act : ∀ g v, v ∈ W.toSubmodule → coindPsi g v ∈ W.toSubmodule :=
    fun g v hv => W.apply_mem_toSubmodule g hv
  have swap : ∀ a b : ZMod 7, coindPsiEquiv.symm (a, b) ∈ W.toSubmodule →
      coindPsiEquiv.symm (b, a) ∈ W.toSubmodule := fun a b h => by
    have hs : coindPsi (refl 0) (coindPsiEquiv.symm (a, b)) = coindPsiEquiv.symm (b, a) :=
      coindPsiEquiv.injective (by rw [coindPsiEquiv_refl_zero]; simp)
    exact hs ▸ mem_act (refl 0) _ h
  have fst : ∀ v ∈ W.toSubmodule, (coindPsiEquiv v).1 ≠ 0 →
      coindPsiEquiv.symm (1, 0) ∈ W.toSubmodule := fun v hv h => by
    have hmem : (coindPsiEquiv v).1⁻¹ • (3 : ZMod 7) •
        (coindPsi (rot 1) v - (4 : ZMod 7) • v) ∈ W.toSubmodule :=
      W.toSubmodule.smul_mem _ (W.toSubmodule.smul_mem _
        (W.toSubmodule.sub_mem (mem_act _ _ hv) (W.toSubmodule.smul_mem _ hv)))
    convert hmem using 1
    refine coindPsiEquiv.injective ?_
    rw [LinearEquiv.apply_symm_apply, map_smul, map_smul, map_sub, map_smul,
      coindPsiEquiv_rot_one]
    rcases hcv : coindPsiEquiv v with ⟨a, b⟩
    rw [hcv] at h
    refine Prod.ext ?_ ?_
    · show (1 : ZMod 7) = a⁻¹ * (3 * (2 * a - 4 * a))
      rw [(by decide : ∀ a : ZMod 7, 3 * (2 * a - 4 * a) = a), inv_mul_cancel₀ h]
    · show (0 : ZMod 7) = a⁻¹ * (3 * (4 * b - 4 * b))
      rw [sub_self, mul_zero, mul_zero]
  have snd : ∀ v ∈ W.toSubmodule, (coindPsiEquiv v).2 ≠ 0 →
      coindPsiEquiv.symm (0, 1) ∈ W.toSubmodule := fun v hv h => by
    have hmem : (coindPsiEquiv v).2⁻¹ • (4 : ZMod 7) •
        (coindPsi (rot 1) v - (2 : ZMod 7) • v) ∈ W.toSubmodule :=
      W.toSubmodule.smul_mem _ (W.toSubmodule.smul_mem _
        (W.toSubmodule.sub_mem (mem_act _ _ hv) (W.toSubmodule.smul_mem _ hv)))
    convert hmem using 1
    refine coindPsiEquiv.injective ?_
    rw [LinearEquiv.apply_symm_apply, map_smul, map_smul, map_sub, map_smul,
      coindPsiEquiv_rot_one]
    rcases hcv : coindPsiEquiv v with ⟨a, b⟩
    rw [hcv] at h
    refine Prod.ext ?_ ?_
    · show (0 : ZMod 7) = b⁻¹ * (4 * (2 * a - 2 * a))
      rw [sub_self, mul_zero, mul_zero]
    · show (1 : ZMod 7) = b⁻¹ * (4 * (4 * b - 2 * b))
      rw [(by decide : ∀ a : ZMod 7, 4 * (4 * a - 2 * a) = a), inv_mul_cancel₀ h]
  have h10 : coindPsiEquiv.symm (1, 0) ∈ W.toSubmodule ∧
      coindPsiEquiv.symm (0, 1) ∈ W.toSubmodule := by
    by_cases ha : (coindPsiEquiv f).1 = 0
    · have hb : (coindPsiEquiv f).2 ≠ 0 := fun hb => hf0 (coindPsiEquiv.injective (by
        rw [map_zero]; exact Prod.ext ha hb))
      exact ⟨swap _ _ (snd f hf hb), snd f hf hb⟩
    · exact ⟨fst f hf ha, swap _ _ (fst f hf ha)⟩
  refine Or.inr (Subrepresentation.ext (eq_top_iff.2 fun w _ => ?_))
  have hw : w = (coindPsiEquiv w).1 • coindPsiEquiv.symm (1, 0) +
      (coindPsiEquiv w).2 • coindPsiEquiv.symm (0, 1) := coindPsiEquiv.injective (by
    rw [map_add, map_smul, map_smul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    ext <;> simp)
  rw [hw]
  exact W.toSubmodule.add_mem (W.toSubmodule.smul_mem _ h10.1) (W.toSubmodule.smul_mem _ h10.2)

/-- A module whose `G^{(b)}`-invariants vanish (`b > 0`), with `G^{(v)} = 1` for `v > b`, is pure
of slope `b`: `V_b = V` and `V_v = 0` for `v ≠ b`. -/
theorem slopePart_of_pure (𝒢 : LocalGaloisGroup.{0}) {E V : Type} [Field E] [AddCommGroup V]
    [Module E V] (ρ : Representation E 𝒢.G V) {b : ℝ} (hb : 0 < b)
    (hfix : ∀ w : V, (∀ g ∈ 𝒢.ramification b, ρ g w = w) → w = 0)
    (hbot : ∀ v, b < v → 𝒢.ramification v = ⊥) {hE hρ} (v : ℝ) :
    𝒢.slopePart (MonoidHom.id _) ρ hE hρ v = if v = b then ⊤ else ⊥ := by
  split_ifs with hv
  · subst hv
    refine eq_top_iff.2 (le_sSup ⟨hb.le, fun _ _ _ _ => Submodule.mem_top, ?_, ?_⟩)
    · intro h hh w _
      have hP : 𝒢.ramificationPlus v = ⊥ := iSup_eq_bot.2 fun w => hbot w (Set.mem_Ioi.1 w.2)
      rw [hP] at hh
      obtain rfl : h = 1 := Subgroup.mem_bot.1 hh
      simp
    · intro _ w _ hw
      exact hfix w hw
  · refine sSup_eq_bot.2 fun W hW => eq_bot_iff.2 fun w hw => (Submodule.mem_bot E).2 ?_
    obtain ⟨h0, -, hfix', hinv⟩ := hW
    rcases lt_or_gt_of_ne hv with hlt | hgt
    · exact hfix w fun g hg => hfix' g (Subgroup.mem_iSup_of_mem ⟨b, hlt⟩ hg) w hw
    · refine hinv (by linarith) w hw fun h hh => ?_
      rw [hbot v hgt] at hh
      obtain rfl : h = 1 := Subgroup.mem_bot.1 hh
      simp

theorem ramS₃_half : ramS₃ (1 / 2) = C₃S := ramS₃_of_pos_of_le (by norm_num) le_rfl

theorem slopePart_coindPsi {hE hρ} (v : ℝ) :
    toyS₃.slopePart (MonoidHom.id _) coindPsi hE hρ v = if v = 1 / 2 then ⊤ else ⊥ :=
  slopePart_of_pure toyS₃ coindPsi (by norm_num)
    (fun w hw => eq_zero_of_rot_fixed w (hw (rot 1) (by
      show rot 1 ∈ ramS₃ (1 / 2)
      rw [ramS₃_half]
      exact rot_mem 1)))
    (fun _ hv => ramS₃_of_half_lt hv) v

/-- `ℓ = 7 ≠ 3`. -/
theorem toyS₃_p_ne_zero : (toyS₃.p : ZMod 7) ≠ 0 := by decide

/-- `Ind_{C₃}^{S₃} ψ` has the single slope `1/2`: over `K = k((π))`, `p = 3`, this is the module
`L_2(π⁻¹)`, seen on the quotient `Gal(K(π₁, y)/K) = S₃` (`π₁² = π`, `y³ - y = π₁⁻¹`).
Catalogue: rt-con-slope-truncated-subcategories-g-i-p-modules-slope-projectors. -/
theorem slopes_coindPsi : toyS₃.slopes (MonoidHom.id _) coindPsi toyS₃_p_ne_zero
    (isSmooth_of_discrete _ _) = {1 / 2} := by
  have : Nontrivial (Representation.coindV C₃S.subtype psiRankOne) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_coindPsi]; exact two_pos)
  ext v
  simp only [LocalGaloisGroup.slopes, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  rw [slopePart_coindPsi]
  split_ifs with h
  · exact iff_of_true top_ne_bot h
  · exact iff_of_false (fun h' => h' rfl) h

/-- `Ind_{C₃}^{S₃} ψ` has Swan conductor `2 · 1/2 = 1`.
Catalogue: rt-con-slope-truncated-subcategories-g-i-p-modules-slope-projectors. -/
theorem swanConductor_coindPsi : toyS₃.swanConductor (MonoidHom.id _) coindPsi toyS₃_p_ne_zero
    (isSmooth_of_discrete _ _) = 1 := by
  rw [LocalGaloisGroup.swanConductor, finsum_eq_single _ (1 / 2 : ℝ)]
  · rw [slopePart_coindPsi, if_pos rfl, finrank_top, finrank_coindPsi]
    norm_num
  · intro v hv
    rw [slopePart_coindPsi, if_neg hv, finrank_bot, Nat.cast_zero, mul_zero]

/-- Unproved: for a henselian trait `Spec R` with perfect residue field, the
inertia `G^{(0)}` of `ofHenselianTrait` (upper numbering at `0`) is
`HenselianLocalRing.inertiaGroup R K Ks`.
Catalogue: rt-def-local-monodromy-representation. -/
def OfHenselianTraitInertia : Prop :=
  ∀ (R K Ks : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [HenselianLocalRing R]
    [PerfectField (IsLocalRing.ResidueField R)] [Field K] [Algebra R K] [IsFractionRing R K]
    [Field Ks] [Algebra K Ks] [Algebra R Ks] [IsScalarTower R K Ks] [IsSepClosure K Ks] (p : ℕ)
    hp hc h₁ h₂ h₃ h₄ h₅ h₆,
    (LocalGaloisGroup.ofHenselianTrait R K Ks p hp hc h₁ h₂ h₃ h₄ h₅ h₆).inertia =
      HenselianLocalRing.inertiaGroup R K Ks

/-- Tame ramification (`G^{(v)} = 1` for `v > 0`) gives `P = 1`. Catches `P := I` and
`G^{(0+)} := G^{(0)}` (both give `P = I = G` on a tame `G`).
Catalogue: rt-def-local-monodromy-representation. -/
theorem wildInertia_eq_bot_of_tame (𝒢 : LocalGaloisGroup.{0})
    (h : ∀ v, 0 < v → 𝒢.ramification v = ⊥) : 𝒢.wildInertia = ⊥ := by
  have hc := 𝒢.isClosed 1
  rw [h 1 one_pos] at hc
  rw [LocalGaloisGroup.wildInertia, LocalGaloisGroup.ramificationPlus,
    iSup_eq_bot.2 fun w : Set.Ioi (0 : ℝ) => h w (Set.mem_Ioi.1 w.2), eq_bot_iff]
  exact Subgroup.topologicalClosure_minimal _ le_rfl hc

/-- If `g ∈ P` swaps the sign of the second coordinate of `ℚ²` and `G` fixes the first axis, then
`(1, 1) ∉ V_1`: the line it spans has no `G^{(1)}`-invariants but is not `P`-stable. Catches
`V_v` built from all subspaces, `P`-stable or not.
Catalogue: rt-con-slope-truncated-subcategories-g-i-p-modules-slope-projectors. -/
theorem not_mem_slopePart_of_prod (𝒢 : LocalGaloisGroup.{0})
    (ρ : Representation ℚ 𝒢.G (ℚ × ℚ)) (g : 𝒢.G) (hgP : g ∈ 𝒢.wildInertia)
    (hρg : ∀ w, ρ g w = (w.1, -w.2)) (hfst : ∀ h (c : ℚ), ρ h (c, 0) = (c, 0)) {hE hρ} :
    ((1 : ℚ), (1 : ℚ)) ∉ 𝒢.slopePart (MonoidHom.id _) ρ hE hρ 1 := by
  suffices h : 𝒢.slopePart (MonoidHom.id _) ρ hE hρ 1 ≤ LinearMap.ker (LinearMap.fst ℚ ℚ ℚ) by
    intro hm; simpa using h hm
  refine sSup_le fun W hW w hw => ?_
  obtain ⟨-, hstab, -, hinv⟩ := hW
  have hg : w + ρ g w ∈ W := W.add_mem hw (hstab g hgP w hw)
  have key : w + ρ g w = (w.1 + w.1, 0) := by rw [hρg]; ext <;> simp
  rw [key] at hg
  have h1 := congrArg Prod.fst (hinv one_pos _ hg fun h _ => hfst h _)
  simp only [Prod.fst_zero] at h1
  simp only [LinearMap.mem_ker, LinearMap.fst_apply]
  linarith

/-- Slopes are `≥ 0`: `Λ(V) ⊆ ℝ_{≥0}`. Catches `Λ(V) := {v | V_v ≠ V}`.
Catalogue: rt-con-slope-truncated-subcategories-g-i-p-modules-slope-projectors. -/
theorem slopes_subset_Ici (𝒢 : LocalGaloisGroup.{0}) {E H V : Type} [Field E] [Group H]
    (ι : H →* 𝒢.G) [AddCommGroup V] [Module E V] (ρ : Representation E H V)
    (hE : (𝒢.p : E) ≠ 0) (hρ : 𝒢.IsSmoothOnWildInertia ι ρ) :
    𝒢.slopes ι ρ hE hρ ⊆ Set.Ici 0 := fun v hv => by
  by_contra h
  exact hv (sSup_eq_bot.2 fun W hW => absurd hW.1 h)

/-- Degenerate: `V_∅ = 0`. Catches `V_A` summed over the complement of `A`.
Catalogue: rt-con-slope-truncated-subcategories-g-i-p-modules-slope-projectors. -/
theorem slopeProjection_empty_eq_bot (𝒢 : LocalGaloisGroup.{0}) {E H V : Type} [Field E]
    [Group H] (ι : H →* 𝒢.G) [AddCommGroup V] [Module E V] (ρ : Representation E H V)
    (hE : (𝒢.p : E) ≠ 0) (hρ : 𝒢.IsSmoothOnWildInertia ι ρ) :
    𝒢.slopeProjection ι ρ hE hρ ∅ = ⊥ := by
  simp [LocalGaloisGroup.slopeProjection]

/-- Degenerate: `Rep^ℝ` holds every `V` on which `P` acts through a finite quotient. Catches the
inclusion `A ⊆ Λ(V)` in place of `Λ(V) ⊆ A`.
Catalogue: rt-con-slope-truncated-subcategories-g-i-p-modules-slope-projectors. -/
theorem slopeSubcategory_univ (𝒢 : LocalGaloisGroup.{0}) {E H : Type} [Field E] [Group H]
    (ι : H →* 𝒢.G) (hE : (𝒢.p : E) ≠ 0) (V : FDRep E H)
    (hV : 𝒢.IsSmoothOnWildInertia ι V.ρ) : 𝒢.slopeSubcategory ι hE Set.univ V :=
  ⟨hV, Set.subset_univ _⟩

/-- A sheaf with stalk `F_x̄ = 0` (as `j_! L`) has `r_x = 0`. Catches `r_x := dim F_η̄`.
Catalogue: rt-def-swan-conductor-artin-conductor-sheaf-point. -/
theorem rankAt_eq_zero_of_forall_eq_zero {𝒢 : LocalGaloisGroup.{0}} {E : Type} [Field E]
    [TopologicalSpace E] (F : 𝒢.TraitSheaf E) (h : ∀ x : F.special, x = 0) : F.rankAt = 0 := by
  have : Subsingleton F.special := ⟨fun x y => (h x).trans (h y).symm⟩
  exact Module.finrank_zero_of_subsingleton

/-- If `F_η̄` is pure of slope `1` (`g ∈ G^{(1)}` acts by `-1`, `G^{(v)} = 1` for `v > 1`), then
`s_x(F) = r(F)`. Catches `s_x` read on the stalk `F_x̄`, where `I` acts trivially.
Catalogue: rt-def-swan-conductor-artin-conductor-sheaf-point. -/
theorem swanConductorAt_of_neg {𝒢 : LocalGaloisGroup.{0}} (F : 𝒢.TraitSheaf ℚ) (g : 𝒢.G)
    (hg : ∀ v ≤ 1, g ∈ 𝒢.ramification v) (hbot : ∀ v, 1 < v → 𝒢.ramification v = ⊥)
    (hneg : ∀ w, F.localMonodromy.ρ g w = -w) :
    F.swanConductorAt = finrank ℚ F.localMonodromy :=
  swanConductor_of_neg 𝒢 F.localMonodromy.ρ g hg hbot hneg

/-- For `F_η̄` pure of slope `1`, `a_x(F) = 2 r(F) - r_x(F)`. Catches `a_x := r - r_x`.
Catalogue: rt-def-swan-conductor-artin-conductor-sheaf-point. -/
theorem totalDropInRank_of_neg {𝒢 : LocalGaloisGroup.{0}} (F : 𝒢.TraitSheaf ℚ) (g : 𝒢.G)
    (hg : ∀ v ≤ 1, g ∈ 𝒢.ramification v) (hbot : ∀ v, 1 < v → 𝒢.ramification v = ⊥)
    (hneg : ∀ w, F.localMonodromy.ρ g w = -w) :
    F.totalDropInRank = 2 * (finrank ℚ F.localMonodromy : ℝ) - F.rankAt := by
  rw [TraitSheaf.totalDropInRank, swanConductorAt_of_neg F g hg hbot hneg, TraitSheaf.rank]
  ring

/-- The local monodromy of `K` has the generic rank of `ℋ⁻¹(K)`. Catches the stalk `ℋ⁻¹(K)_x̄`.
Catalogue: rt-def-local-monodromy-point-perverse-sheaf-curve. -/
theorem finrank_localMonodromy_eq_rank {𝒢 : LocalGaloisGroup.{0}} {E : Type} [Field E]
    [TopologicalSpace E] (K : 𝒢.PerverseTraitSheaf E) :
    finrank E K.localMonodromy = K.cohomologyNegOne.rank :=
  rfl

/-- Lisse at `x` forces `sp` onto `F_η̄`. Catches `sp` only injective (true of every perverse `K`).
Catalogue: rt-def-open-locus-smoothness-perverse-sheaf-curve. -/
theorem surjective_sp_of_isLisse {𝒢 : LocalGaloisGroup.{0}} {E : Type} [Field E]
    [TopologicalSpace E] (K : 𝒢.PerverseTraitSheaf E) (h : K.IsLisse) :
    Function.Surjective K.cohomologyNegOne.sp :=
  h.1.2

/-- Lisse at `x` forces `ℋ⁰(K)_x̄ = 0`. Catches the condition on `ℋ⁰` dropped.
Catalogue: rt-def-open-locus-smoothness-perverse-sheaf-curve. -/
theorem finrank_cohomologyZero_of_isLisse {𝒢 : LocalGaloisGroup.{0}} {E : Type} [Field E]
    [TopologicalSpace E] (K : 𝒢.PerverseTraitSheaf E) (h : K.IsLisse) :
    finrank E K.cohomologyZero = 0 :=
  h.2

/-- The Swan conductor at `x` is `≥ 0`: only slopes `v ≥ 0` carry a nonzero `V_v`. -/
theorem swanConductorAt_nonneg {𝒢 : LocalGaloisGroup.{0}} {E : Type} [Field E]
    [TopologicalSpace E] (F : 𝒢.TraitSheaf E) : 0 ≤ F.swanConductorAt := by
  rw [TraitSheaf.swanConductorAt, LocalGaloisGroup.swanConductor]
  refine finsum_nonneg fun v => ?_
  rcases le_or_gt 0 v with hv | hv
  · exact mul_nonneg hv (Nat.cast_nonneg _)
  · rw [show 𝒢.slopePart (MonoidHom.id _) F.localMonodromy.ρ F.p_ne_zero F.isSmooth v = ⊥ from
      sSup_eq_bot.2 fun W hW => absurd hW.1 (not_le.2 hv), finrank_bot]
    simp

/-- An injective `sp` bounds the rank at `x` by the generic rank: `r_x(F) ≤ r(F)`. -/
theorem rankAt_le_rank_of_injective {𝒢 : LocalGaloisGroup.{0}} {E : Type} [Field E]
    [TopologicalSpace E] (F : 𝒢.TraitSheaf E) (h : Function.Injective F.sp) : F.rankAt ≤ F.rank :=
  LinearMap.finrank_le_finrank_of_injective h

/-- The skyscraper `δ_x` (`ℋ⁰ = ℚ` at `x`, `ℋ⁻¹ = 0`) has rank `+1` at `x`, as the sheaf `ℚ` at
`x` in degree `0` does.
Catalogue: rt-def-swan-conductor-artin-conductor-sheaf-point. -/
theorem delta_rankAt_eq_one : delta.rankAt = 1 := by
  have ha : delta.cohomologyNegOne.rankAt = 0 :=
      (rankAt_shiftAdd _ _ _ _ _).trans finrank_zeroRep
  have hb : finrank ℚ delta.cohomologyZero = 1 :=
      (finrank_cohomologyZero_shiftAdd _ _ _ _ _).trans (Module.finrank_self ℚ)
  rw [PerverseTraitSheaf.rankAt, ha, hb]
  norm_num

/-- The skyscraper `δ_x` has total drop in rank `-1`: `r = s_x = 0` and `r_x = 1`.
Catalogue: rt-def-swan-conductor-artin-conductor-sheaf-point. -/
theorem delta_totalDropInRank_eq_neg_one : delta.totalDropInRank = -1 := by
  have h1 : delta.cohomologyNegOne.rank = 0 :=
      (rank_shiftAdd _ _ _ _ _).trans finrank_zeroRep
  have h2 : delta.cohomologyNegOne.swanConductorAt = 0 :=
      (swanConductorAt_shiftAdd _ _ _ _ _).trans swanConductor_zeroRep
  rw [PerverseTraitSheaf.totalDropInRank, h1, h2, delta_rankAt_eq_one]
  norm_num

/-- Additivity of `r_x`: `r_x(K) + r_x(ℋ⁻¹K) = r_x(ℋ⁰K) = dim ℋ⁰(K)_x̄`, `ℋ⁰` with the sign `+1`.
Catches the opposite sign, `r_x(ℋ⁻¹K) - dim ℋ⁰(K)_x̄`.
Catalogue: rt-def-swan-conductor-artin-conductor-sheaf-point. -/
theorem rankAt_add_cohomologyNegOne {𝒢 : LocalGaloisGroup.{0}} {E : Type} [Field E]
    [TopologicalSpace E] (K : 𝒢.PerverseTraitSheaf E) :
    K.rankAt + K.cohomologyNegOne.rankAt = finrank E K.cohomologyZero := by
  rw [PerverseTraitSheaf.rankAt]
  ring

/-- Additivity of `a_x`: `a_x(K) + a_x(ℋ⁻¹K) = a_x(ℋ⁰K) = -dim ℋ⁰(K)_x̄` (`ℋ⁰` punctual).
Catches `a_x(K) := r + s_x - r_x` read on `ℋ⁻¹` with the generic terms unsigned.
Catalogue: rt-def-swan-conductor-artin-conductor-sheaf-point. -/
theorem totalDropInRank_add_cohomologyNegOne {𝒢 : LocalGaloisGroup.{0}} {E : Type} [Field E]
    [TopologicalSpace E] (K : 𝒢.PerverseTraitSheaf E) :
    K.totalDropInRank + K.cohomologyNegOne.totalDropInRank =
      -(finrank E K.cohomologyZero : ℝ) := by
  rw [PerverseTraitSheaf.totalDropInRank, TraitSheaf.totalDropInRank, PerverseTraitSheaf.rankAt]
  push_cast
  ring

/-- `(j_* L_ψ)[1]` (`ℋ⁻¹` of generic rank `1`, Swan conductor `1`, stalk `0`; `ℋ⁰ = 0`):
`r_x = 0` and `a_x = -(1 + 1 - 0) = -2`.
Catalogue: rt-def-swan-conductor-artin-conductor-sheaf-point. -/
theorem asPerverse_totalDropInRank :
    asPerverse.rankAt = 0 ∧ asPerverse.totalDropInRank = -2 := by
  have h1 : asPerverse.cohomologyNegOne.rank = 1 :=
      (rank_shiftAdd _ _ _ _ _).trans (Module.finrank_self ℚ)
  have h2 : asPerverse.cohomologyNegOne.swanConductorAt = 1 :=
      (swanConductorAt_shiftAdd _ _ _ _ _).trans swanConductor_sign
  have h3 : asPerverse.rankAt = 0 := by
    have ha : asPerverse.cohomologyNegOne.rankAt = 0 :=
      (rankAt_shiftAdd _ _ _ _ _).trans finrank_zeroRep
    have hb : finrank ℚ asPerverse.cohomologyZero = 0 :=
      (finrank_cohomologyZero_shiftAdd _ _ _ _ _).trans finrank_zeroRep
    rw [PerverseTraitSheaf.rankAt, ha, hb]
    norm_num
  refine ⟨h3, ?_⟩
  rw [PerverseTraitSheaf.totalDropInRank, h1, h2, h3]
  norm_num

/-- Laumon (2.2.1.1), the inequalities: `a_x(K) ≤ r(K) - r_x(K) ≤ 0`, with `r(K) = -r(ℋ⁻¹K)`
by additivity (`s_x ≥ 0`; `sp` injective gives `r_x(ℋ⁻¹K) ≤ r(ℋ⁻¹K)`).
Catalogue: rt-def-swan-conductor-artin-conductor-sheaf-point. -/
theorem totalDropInRank_le_neg_rank_sub_rankAt {𝒢 : LocalGaloisGroup.{0}} {E : Type} [Field E]
    [TopologicalSpace E] (K : 𝒢.PerverseTraitSheaf E) :
    K.totalDropInRank ≤ -(K.cohomologyNegOne.rank : ℝ) - K.rankAt ∧
      -(K.cohomologyNegOne.rank : ℝ) - K.rankAt ≤ 0 := by
  have hs := swanConductorAt_nonneg K.cohomologyNegOne
  have hr : (K.cohomologyNegOne.rankAt : ℝ) ≤ K.cohomologyNegOne.rank := by
    exact_mod_cast rankAt_le_rank_of_injective K.cohomologyNegOne K.injective_sp
  have h0 : (0 : ℝ) ≤ finrank E K.cohomologyZero := Nat.cast_nonneg _
  rw [PerverseTraitSheaf.totalDropInRank, PerverseTraitSheaf.rankAt]
  push_cast
  constructor <;> linarith

/-- `(j_! ℚ)[1]` has `r(K) - r_x(K) = -1 - 0 = -1 < 0`: in (2.2.1.1) the middle term is `≤ 0`;
the reverse bound `r(K) - r_x(K) ≥ 0` fails for this perverse `K`.
Catalogue: rt-def-swan-conductor-artin-conductor-sheaf-point. -/
theorem jShriekPerverse_neg_rank_sub_rankAt :
    -(jShriekPerverse.cohomologyNegOne.rank : ℝ) - jShriekPerverse.rankAt = -1 := by
  have h1 : jShriekPerverse.cohomologyNegOne.rank = 1 :=
      (rank_shiftAdd _ _ _ _ _).trans (Module.finrank_self ℚ)
  have h3 : jShriekPerverse.rankAt = 0 := by
    have ha : jShriekPerverse.cohomologyNegOne.rankAt = 0 :=
      (rankAt_shiftAdd _ _ _ _ _).trans finrank_zeroRep
    have hb : finrank ℚ jShriekPerverse.cohomologyZero = 0 :=
      (finrank_cohomologyZero_shiftAdd _ _ _ _ _).trans finrank_zeroRep
    rw [PerverseTraitSheaf.rankAt, ha, hb]
    norm_num
  rw [h1, h3]
  norm_num

/-- The total drop in rank of the skyscraper `δ_x`, computed from
`PerverseTraitSheaf.rankAt` and `PerverseTraitSheaf.totalDropInRank`: these count `ℋ⁻¹` with
the sign `-1` and `ℋ⁰` with `+1`, so `δ_x` has `r = s_x = 0`, `r_x = 1` and `a_x = -1`.
Catalogue: rt-def-swan-conductor-artin-conductor-sheaf-point. -/
theorem delta_totalDropInRank_of_additivity : delta.totalDropInRank = -1 := by
  have h1 : delta.cohomologyNegOne.rank = 0 :=
      (rank_shiftAdd _ _ _ _ _).trans finrank_zeroRep
  have h2 : delta.cohomologyNegOne.swanConductorAt = 0 :=
      (swanConductorAt_shiftAdd _ _ _ _ _).trans swanConductor_zeroRep
  have h3 : delta.rankAt = 1 := by
    have ha : delta.cohomologyNegOne.rankAt = 0 :=
      (rankAt_shiftAdd _ _ _ _ _).trans finrank_zeroRep
    have hb : finrank ℚ delta.cohomologyZero = 1 :=
      (finrank_cohomologyZero_shiftAdd _ _ _ _ _).trans (Module.finrank_self ℚ)
    rw [PerverseTraitSheaf.rankAt, ha, hb]
    norm_num
  rw [PerverseTraitSheaf.totalDropInRank, h1, h2, h3]
  norm_num

/-- `Rj_* ℚ_3[1]` has `r_x = 1 - 1 = 0` and `a_x = -1 - 0 - 0 = -1`.
Catalogue: rt-def-swan-conductor-artin-conductor-sheaf-point. -/
theorem rjConstPerverse_totalDropInRank_of_additivity :
    rjConstPerverse.rankAt = 0 ∧ rjConstPerverse.totalDropInRank = -1 := by
  obtain ⟨⟨e, e', he, -⟩, h0⟩ := cohomology_rjConstPerverse
  have h1 : rjConstPerverse.cohomologyNegOne.rank = 1 := e.finrank_eq.trans
    ((rank_shiftAdd _ _ _ _ _).trans (Module.finrank_self _))
  have h2 : rjConstPerverse.cohomologyNegOne.swanConductorAt = 0 :=
    (swanConductor_congr _ e he).trans ((swanConductorAt_shiftAdd _ _ _ _ _).trans
      (swanConductor_of_trivial _ _ fun _ _ => rfl))
  have h3 : rjConstPerverse.rankAt = 0 := by
    have ha : rjConstPerverse.cohomologyNegOne.rankAt = 1 := e'.finrank_eq.trans
      ((rankAt_shiftAdd _ _ _ _ _).trans (Module.finrank_self _))
    have hb : finrank ℚ_[3] rjConstPerverse.cohomologyZero = 1 := h0.trans
      ((finrank_cohomologyZero_shiftAdd _ _ _ _ _).trans (Module.finrank_self _))
    rw [PerverseTraitSheaf.rankAt, ha, hb]
    norm_num
  refine ⟨h3, ?_⟩
  rw [PerverseTraitSheaf.totalDropInRank, h1, h2, h3]
  norm_num

/-- For `PerverseTraitSheaf.rankAt`, `r_x(K)` is
`dim ℋ⁰(K)_x̄ - r_x(ℋ⁻¹K)`, so it is `-r_x(K)` that adds to `dim ℋ⁰(K)_x̄` to give
`r_x(ℋ⁻¹K)`. Catches `r_x(K) := r_x(ℋ⁻¹K) + dim ℋ⁰(K)_x̄`.
Catalogue: rt-def-swan-conductor-artin-conductor-sheaf-point. -/
theorem neg_rankAt_add_finrank_cohomologyZero {𝒢 : LocalGaloisGroup.{0}} {E : Type} [Field E]
    [TopologicalSpace E] (K : 𝒢.PerverseTraitSheaf E) :
    -K.rankAt + finrank E K.cohomologyZero = K.cohomologyNegOne.rankAt := by
  rw [PerverseTraitSheaf.rankAt]
  ring

section Laurent

open ComplementaryLemmas

/-- `π = π₁^r`: the inclusion `k((π)) → k((π₁))` sends `∑ cₙ πⁿ` to `∑ cₙ π₁^{rn}`.
Catalogue: rt-con-irreducible-g-module-l-r-rank-r-swan-conductor-s-attached-la. -/
theorem laurentPower_coeff {k : Type} [Field k] (r : ℕ+) (f : LaurentSeries k) (n : ℤ) :
    (laurentPower k r f).coeff (r * n) = f.coeff n :=
  HahnSeries.embDomain_coeff

/-- A series in `π` has no terms `π₁^m` with `m` prime to `r > 1`.
Catalogue: rt-con-irreducible-g-module-l-r-rank-r-swan-conductor-s-attached-la. -/
theorem laurentPower_coeff_of_not_dvd {k : Type} [Field k] (r : ℕ+) (f : LaurentSeries k) (m : ℤ)
    (hm : ¬ (r : ℤ) ∣ m) : (laurentPower k r f).coeff m = 0 :=
  HahnSeries.embDomain_of_notMem_range fun ⟨n, hn⟩ => hm ⟨n, hn.symm⟩

variable {E k Ks : Type} [Field E] [Field k] [Field Ks] [Algebra (LaurentSeries k) Ks] {p : ℕ}
  [CharP k p]

include k in
variable (k Ks p) in
theorem charP_sepClosure : CharP Ks p :=
  have := charP_of_injective_algebraMap (algebraMap k (LaurentSeries k)).injective p
  charP_of_injective_algebraMap (algebraMap (LaurentSeries k) Ks).injective p

variable [IsSepClosure (LaurentSeries k) Ks] [Fact p.Prime] (D : LaurentDatum E k Ks p)

/-- `L_1(a(π₁))` has rank one.
Catalogue: rt-con-irreducible-g-module-l-r-rank-r-swan-conductor-s-attached-la. -/
theorem finrank_rankOne : finrank E (ArtinSchreier.stalk D.ψ (D.embedding D.a)) = 1 :=
  have := charP_sepClosure k Ks p
  have := IsSepClosure.sep_closed (LaurentSeries k) (K := Ks)
  ArtinSchreier.finrank_stalk D.ψ _

/-- `L_1(a(π₁))` is built from `a`: if `y^p - y = a(π₁)` and `σ y = y - i`, then `σ` acts by `ψ(i)`.
Catches a character chosen freely.
Catalogue: rt-con-irreducible-g-module-l-r-rank-r-swan-conductor-s-attached-la. -/
theorem rankOne_apply (y : Ks) (hy : y ^ p - y = D.embedding D.a) (σ : D.G₁) (i : ℕ)
    (h : (σ : Gal(Ks/LaurentSeries k)) y = y - i)
    (φ : ArtinSchreier.stalk D.ψ (D.embedding D.a)) : D.rankOne σ φ = D.ψ i • φ :=
  have := charP_sepClosure k Ks p
  ArtinSchreier.representation_apply D.ψ _ ⟨y, hy⟩ h φ

/-- `L_1(π^{-s})` over an algebraic closure `k` of `𝔽_p`, for `s` prime to `p`, with the character
`ψ(i) = exp(2πi/p)`.
Catalogue: rt-con-irreducible-g-module-l-r-rank-r-swan-conductor-s-attached-la. -/
def poleDatum (p : ℕ) [Fact p.Prime] (s : ℕ+) (hs : (s : ℕ).Coprime p) :
    LaurentDatum ℂ (AlgebraicClosure (ZMod p))
      (SeparableClosure (LaurentSeries (AlgebraicClosure (ZMod p)))) p where
  r := 1
  s := s
  coprime := ⟨Nat.coprime_one_left p, hs⟩
  a := HahnSeries.single (-(s : ℤ)) 1
  order_a := HahnSeries.order_single one_ne_zero
  embedding := algebraMap _ _
  embedding_laurentPower f := by
    congr 1
    ext n
    simpa using laurentPower_coeff 1 f n
  ψ := ZMod.stdAddChar
  ψ_ne_one h := one_ne_zero (α := ZMod p)
    (ZMod.injective_stdAddChar ((DFunLike.congr_fun h 1).trans (AddChar.map_zero_eq_one _).symm))

/-- The sign of `ψ`: at a point where `a` takes the value `n ∈ 𝔽_p`, the geometric Frobenius acts on
the stalk of the Artin–Schreier sheaf by `ψ(n)`. Catches a character that does not depend on `a`, and
the sheaf of `ψ⁻¹`.
Catalogue: rt-con-irreducible-g-module-l-r-rank-r-swan-conductor-s-attached-la. -/
theorem representation_geometricFrobenius (p : ℕ) [Fact p.Prime] (ψ : AddChar (ZMod p) ℂ) (n : ℕ)
    (φ : ArtinSchreier.stalk ψ (n : AlgebraicClosure (ZMod p))) :
    ArtinSchreier.representation ψ (H := AlgebraicClosure (ZMod p) ≃+* AlgebraicClosure (ZMod p))
      (fun σ => map_natCast σ n) (frobeniusEquiv (AlgebraicClosure (ZMod p)) p)⁻¹ φ = ψ n • φ := by
  obtain ⟨y⟩ := ArtinSchreier.nonempty_root (p := p) (n : AlgebraicClosure (ZMod p))
  refine ArtinSchreier.representation_apply ψ _ y ?_ φ
  rw [inv_smul_eq_iff]
  show (y : AlgebraicClosure (ZMod p)) = (y - n) ^ p
  have hn : (n : AlgebraicClosure (ZMod p)) ^ p = n := map_natCast (frobenius _ p) n
  rw [sub_pow_char, hn]
  linear_combination -y.2

end Laurent
end LocalMonodromySanity
