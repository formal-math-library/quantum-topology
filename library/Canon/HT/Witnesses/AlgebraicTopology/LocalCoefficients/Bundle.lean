import Canon.AlgebraicTopology.LocalCoefficients.Bundle
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.FiberBundle.Basic

open Bundle Topology Set Filter Function

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.LocalCoefficients.Bundle

variable {F : Type*}

/-- The chart domains: `S¹ ∖ {-1}` for `false`, `S¹ ∖ {1}` for `true`. -/
def chartSet (i : Bool) : Set Circle := {z | (z : ℂ) ≠ if i then 1 else -1}

theorem isOpen_chartSet (i : Bool) : IsOpen (chartSet i) :=
  isOpen_ne_fun continuous_subtype_val continuous_const

/-- A point of the circle other than `±1` is off the real axis. -/
theorem im_ne_zero_of_mem {z : Circle} (h : z ∈ chartSet false ∩ chartSet true) :
    (z : ℂ).im ≠ 0 := by
  intro him
  have hn := Circle.normSq_coe z
  rw [Complex.normSq_apply, him, mul_zero, add_zero] at hn
  rcases mul_self_eq_one_iff.1 hn with h1 | h1
  · exact h.2 (Complex.ext (by simpa using h1) (by simpa using him))
  · exact h.1 (Complex.ext (by simpa using h1) (by simpa using him))

/-- The transition from chart `i` to chart `j`: the identity on the upper arc, `σ` below. -/
def twist (σ : F → F) (i j : Bool) (z : Circle) (v : F) : F :=
  if i = j ∨ 0 < (z : ℂ).im then v else σ v

theorem twist_map₂ (σ : F → F) (op : F → F → F) (hσ : ∀ a b, σ (op a b) = op (σ a) (σ b))
    (i j : Bool) (z : Circle) (a b : F) :
    twist σ i j z (op a b) = op (twist σ i j z a) (twist σ i j z b) := by
  unfold twist; split_ifs <;> simp [hσ]

theorem twist_comm (σ τ : F → F) (h : ∀ a, σ (τ a) = τ (σ a)) (i j : Bool) (z : Circle)
    (a : F) : twist σ i j z (τ a) = τ (twist σ i j z a) := by
  unfold twist; split_ifs <;> simp [h]

variable [TopologicalSpace F]

/-- A discrete space is homeomorphic to its copy `WithDiscreteTopology F`. -/
def discreteHomeomorph (F : Type*) [TopologicalSpace F] [DiscreteTopology F] :
    F ≃ₜ WithDiscreteTopology F where
  toEquiv := (WithTopology.equiv F ⊥).symm
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

/-- A chart read into `WithDiscreteTopology F`. -/
abbrev toDiscrete {B Z : Type*} [TopologicalSpace B] [TopologicalSpace Z]
    {proj : Z → B} [DiscreteTopology F] (e : Trivialization F proj) :
    Trivialization (WithDiscreteTopology F) proj :=
  e.transFiberHomeomorph (discreteHomeomorph F)

/-- The twisted bundle over `S¹` with fibre `F` and monodromy the involution `σ`. -/
def twistedCore (σ : F → F) (hσ : Involutive σ) (hσc : Continuous σ) :
    FiberBundleCore Bool Circle F where
  baseSet := chartSet
  isOpen_baseSet := isOpen_chartSet
  indexAt z := decide ((z : ℂ) ≠ 1)
  mem_baseSet_at z := by
    by_cases h : (z : ℂ) = 1
    · have hd : decide ((z : ℂ) ≠ 1) = false := by simp [h]
      change (z : ℂ) ≠ if decide ((z : ℂ) ≠ 1) then 1 else -1
      rw [hd, h]; norm_num
    · simp [chartSet, h]
  coordChange := twist σ
  coordChange_self i z _ v := by simp [twist]
  continuousOn_coordChange i j := by
    by_cases hij : i = j
    · simpa [twist, hij] using continuous_snd.continuousOn
    intro p hp
    have hov : p.1 ∈ chartSet false ∩ chartSet true := by
      obtain ⟨⟨h1, h2⟩, -⟩ := hp
      cases i <;> cases j <;> simp_all
    have hc : Continuous fun q : Circle × F => ((q.1 : ℂ)).im :=
      Complex.continuous_im.comp (continuous_subtype_val.comp continuous_fst)
    refine ContinuousAt.continuousWithinAt ?_
    rcases (im_ne_zero_of_mem hov).lt_or_gt with hneg | hpos
    · refine (hσc.comp continuous_snd).continuousAt.congr ?_
      filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hneg)] with q hq
      simp [twist, hij, not_lt.2 hq.le]
    · refine continuous_snd.continuousAt.congr ?_
      filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hpos)] with q hq
      simp [twist, hq]
  coordChange_comp i j k z _ v := by
    unfold twist
    cases i <;> cases j <;> cases k <;> split_ifs <;> simp_all [hσ v]

variable {σ : F → F} {hσ : Involutive σ} {hσc : Continuous σ}

theorem twistedCore_localTriv_snd (i : Bool) (y : Circle) (a : F) :
    ((twistedCore σ hσ hσc).localTriv i ⟨y, a⟩).2 =
      twist σ ((twistedCore σ hσ hσc).indexAt y) i y a :=
  rfl

/-- The transition of two charts of the twisted bundle is `twist σ i j`. -/
theorem twistedCore_coordChange (i j : Bool) {y : Circle} (hy : y ∈ chartSet i ∩ chartSet j)
    (a : F) :
    ((twistedCore σ hσ hσc).localTriv i).coordChange ((twistedCore σ hσ hσc).localTriv j) y a =
      twist σ i j y a := by
  set Z := twistedCore σ hσ hσc
  change (Z.localTriv j (Z.localTriv i |>.toOpenPartialHomeomorph.symm (y, a))).2 = _
  rw [FiberBundleCore.localTriv_symm_apply, FiberBundleCore.localTriv_apply]
  exact Z.coordChange_comp i (Z.indexAt y) j y ⟨⟨hy.1, Z.mem_baseSet_at y⟩, hy.2⟩ a

/-- A fibrewise map `τ` commuting with the monodromy is continuous on the total space. -/
theorem twistedCore_continuous_map {τ : F → F} (hτ : Continuous τ) (h : ∀ a, σ (τ a) = τ (σ a)) :
    Continuous fun v : (twistedCore σ hσ hσc).TotalSpace =>
      (⟨v.proj, τ v.2⟩ : (twistedCore σ hσ hσc).TotalSpace) := by
  set Z := twistedCore σ hσ hσc
  refine continuous_iff_continuousAt.2 fun p => ?_
  set e := Z.localTrivAt p.proj
  have hp : p ∈ e.source := Z.mk_mem_localTrivAt_source p.proj p.2
  refine (e.toOpenPartialHomeomorph.continuousAt_iff_continuousAt_comp_left ?_).2 ?_
  · exact e.open_source.mem_nhds hp
  · have heq : (e ∘ fun v : Z.TotalSpace => (⟨v.proj, τ v.2⟩ : Z.TotalSpace)) =
        Prod.map id τ ∘ e := by
      funext v
      exact Prod.ext rfl (twist_comm σ τ h _ _ _ _)
    change ContinuousAt (e ∘ _) p
    rw [heq]
    exact (continuous_id.prodMap hτ).continuousAt.comp (e.continuousAt hp)

/-- The twisted `ℤ`-bundle over `S¹` (monodromy `-1`). -/
abbrev negCore : FiberBundleCore Bool Circle ℤ :=
  twistedCore Neg.neg neg_involutive continuous_neg

instance (z : Circle) : AddCommGroup (negCore.Fiber z) := inferInstanceAs (AddCommGroup ℤ)

/-- The Möbius-twisted `ℤ`-bundle over the circle (fibre `ℤ`, monodromy `-1`) is a bundle of
additive groups. -/
theorem negCore_isBundleOfAddGroups : Bundle.IsBundleOfAddGroups ℤ negCore.Fiber :=
  ⟨fun x => ⟨toDiscrete (negCore.localTriv (negCore.indexAt x)), negCore.mem_baseSet_at x,
    fun y _ a b => twist_map₂ _ (· + ·) neg_add _ _ y a b⟩⟩

/-- The Möbius-twisted `ℤ`-bundle over the circle with its two charts is a local coefficient
system with fibre `ℤ` and structure group `Aut ℤ = {±1}`; the transitions are `1` on the upper
arc and `-1` on the lower arc. -/
def negCore_localCoefficientSystem : Bundle.LocalCoefficientSystem ℤ ⊤ negCore.Fiber where
  atlas := range fun i => toDiscrete (negCore.localTriv i)
  exists_mem_atlas x := ⟨_, mem_range_self (negCore.indexAt x), negCore.mem_baseSet_at x⟩
  map_add e he y _ a b := by
    obtain ⟨i, rfl⟩ := he
    exact twist_map₂ _ (· + ·) neg_add _ _ y a b
  coordChange_mem e e' he he' x hx := by
    obtain ⟨i, rfl⟩ := he
    obtain ⟨j, rfl⟩ := he'
    simp only
    change ∃ g ∈ (⊤ : AddSubgroup (AddAut ℤ)), ∀ᶠ y in 𝓝 x, ∀ a : ℤ,
      (negCore.localTriv i).coordChange (negCore.localTriv j) y a = g a
    replace hx : x ∈ chartSet i ∩ chartSet j := hx
    have hU : ∀ᶠ y in 𝓝 x, y ∈ chartSet i ∩ chartSet j :=
      ((isOpen_chartSet i).inter (isOpen_chartSet j)).mem_nhds hx
    have hc : Continuous fun z : Circle => (z : ℂ).im :=
      Complex.continuous_im.comp continuous_subtype_val
    by_cases hij : i = j
    · refine ⟨AddEquiv.refl ℤ, AddSubgroup.mem_top _, ?_⟩
      filter_upwards [hU] with y hy a
      rw [twistedCore_coordChange i j hy]
      simp [twist, hij]
    have hov : x ∈ chartSet false ∩ chartSet true := by
      obtain ⟨h1, h2⟩ := hx
      cases i <;> cases j <;> simp_all
    rcases (im_ne_zero_of_mem hov).lt_or_gt with hneg | hpos
    · refine ⟨AddEquiv.neg ℤ, AddSubgroup.mem_top _, ?_⟩
      filter_upwards [hU, hc.continuousAt.eventually (gt_mem_nhds hneg)] with y hy hy' a
      rw [twistedCore_coordChange i j hy]
      simp [twist, hij, not_lt.2 hy'.le]
    · refine ⟨AddEquiv.refl ℤ, AddSubgroup.mem_top _, ?_⟩
      filter_upwards [hU, hc.continuousAt.eventually (lt_mem_nhds hpos)] with y hy hy' a
      rw [twistedCore_coordChange i j hy]
      simp [twist, hy']

/-- The twisted bundle of infinite cyclic groups over `S¹` (monodromy `g ↦ g⁻¹`). -/
abbrev invCore : FiberBundleCore Bool Circle (Multiplicative ℤ) :=
  twistedCore Inv.inv inv_involutive continuous_of_discreteTopology

instance (z : Circle) : CommGroup (invCore.Fiber z) :=
  inferInstanceAs (CommGroup (Multiplicative ℤ))

/-- The twisted bundle over the circle with fibre the infinite cyclic group and monodromy
inversion is a bundle of groups. -/
theorem invCore_isBundleOfGroups : Bundle.IsBundleOfGroups (Multiplicative ℤ) invCore.Fiber :=
  ⟨fun x => ⟨toDiscrete (invCore.localTriv (invCore.indexAt x)), invCore.mem_baseSet_at x,
    fun y _ a b => twist_map₂ _ (· * ·) mul_inv _ _ y a b⟩⟩

/-- Fibrewise inversion of the twisted infinite cyclic bundle over the circle, covering the
identity: a bundle map of bundles of groups (it commutes with the monodromy). -/
def invCore_inv : Bundle.BundleOfGroupsMap id (Multiplicative ℤ) (Multiplicative ℤ)
    invCore.Fiber invCore.Fiber where
  toFun _ a := a⁻¹
  map_mul' _ a b := mul_inv a b
  bijective' _ := inv_involutive.bijective
  continuous_totalMap :=
    twistedCore_continuous_map (F := Multiplicative ℤ) continuous_of_discreteTopology
      (fun _ => rfl)

/-- The discrete topology on the Gaussian integers. -/
instance gaussianIntTopology : TopologicalSpace GaussianInt := ⊥

instance : DiscreteTopology GaussianInt := ⟨rfl⟩

/-- The bundle of rings over `S¹` with fibre `ℤ[i]` and monodromy complex conjugation. -/
abbrev conjCore : FiberBundleCore Bool Circle GaussianInt :=
  twistedCore star star_involutive continuous_of_discreteTopology

instance (z : Circle) : CommRing (conjCore.Fiber z) := inferInstanceAs (CommRing GaussianInt)

/-- The bundle over the circle with fibre the Gaussian integers `ℤ[i]` and monodromy complex
conjugation (Hatcher's Gaussian twist, p. 336) is a bundle of rings. -/
theorem conjCore_isBundleOfRings : Bundle.IsBundleOfRings GaussianInt conjCore.Fiber :=
  ⟨fun x => ⟨toDiscrete (conjCore.localTriv (conjCore.indexAt x)), conjCore.mem_baseSet_at x,
    fun y _ => by
      refine ⟨?_, fun a b => ⟨?_, ?_⟩⟩
      · change twist (F := GaussianInt) star _ _ y 1 = 1
        unfold twist; split_ifs <;> simp
      · exact twist_map₂ (F := GaussianInt) star (· + ·) star_add _ _ y a b
      · exact twist_map₂ (F := GaussianInt) star (· * ·) star_mul' _ _ y a b⟩⟩

end HT.Witnesses.AlgebraicTopology.LocalCoefficients.Bundle
