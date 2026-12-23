import Canon.CobordismSingularities.Proofs.Excision.BandedClass
import Canon.CobordismSingularities.Proofs.Excision.ConfigRestrict

/-!
# Configurations are glued over horns

Apart from the collars, an encoded configuration of strata is a condition on each member of a
family, and a collar is a band at each time and parameter.  So the configurations form a banded
class: they are kept by pullbacks along all maps of parameters, are decided near each parameter
and are glued over horns, so their levels are Kan complexes.

## Main definitions

* `CobordismSingularities.Excision.IsMemberConfigPart y β`: the conditions on a member.
* `CobordismSingularities.Excision.collarBand i`: the collar of a codimension, as a band.

## Main results

* `CobordismSingularities.Excision.isBandedClass_configSub`.
* `CobordismSingularities.Excision.isLocalInParameter_configSub`, `mem_pull_configSub_of_horn`,
  `isExcisionClass_configSub`.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism HigherCat
open CobordismLow (Opens.fieldBord Opens.value)
open CobordismLow.Generic (atParam)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Excision

open CobordismLow

variable {n k : ℕ} {X : SingularityShape n k} {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}

variable (X) in
/-- A point of the graphs of the strata over one parameter, at a time: coordinates and value. -/
def memberPoint (t : Fin n → ℝ) (w : (ℕ → ℝ) × ConfigValue X) : Point n 0 × ConfigValue X :=
  (((w.1, t), stdSimplex.vertex 0), w.2)

/-- The collar in the radial coordinate of a codimension, as a band: over the time, below the
width, the strata of each part of a member are the product with the cones on the links. -/
def collarBand (i : Fin k) : BandCondition (configType X) := fun m _ y t c ↦
  ∀ β : Fin m, ∀ w : (ℕ → ℝ) × ConfigValue X, codim w.2 ≤ i → w.1 (radialCoord k i) < c →
    (memberPoint X t w ∈ strata y β ↔ memberPoint X t w ∈ coneSet i (strata y β))

/-- The conditions on a part of an encoded configuration other than the collars. -/
structure IsMemberConfigPart (σ : StructuredFamily (fieldStructure (configType X)) m K a)
    (β : Fin m) (s : TopologicalSimplex a.len) : Prop where
  standIn : ∀ p : σ.family.total, p.1.2 = s → p.1 ∈ σ.family.part β →
    IsStandIn n (codim (Opens.value σ p)) p.1.1.1
  invariant : ∀ p : σ.family.total, p.1.2 = s → p.1 ∈ σ.family.part β → ∀ y : ℕ → ℝ,
    IsStandIn n (codim (Opens.value σ p)) y →
      foldedCoord y (Opens.value σ p) = foldedCoord p.1.1.1 (Opens.value σ p) →
      ∃ h : ((y, p.1.1.2), p.1.2) ∈ σ.family.part β,
        Opens.value σ ⟨_, σ.family.mem_total_of_mem_part h⟩ = Opens.value σ p
  support : ∀ p : σ.family.total, p.1.2 = s → p.1 ∈ σ.family.part β →
    ∀ q ∉ stratumCoords k (codim (Opens.value σ p)), coordPart n p.1.1.1 q = 0
  frame : ∀ p : σ.family.total, p.1.2 = s → p.1 ∈ σ.family.part β →
    (∀ q < k - codim (Opens.value σ p), 0 ≤ coordPart n p.1.1.1 q) →
      LinearIndependent ℝ (fun d : Fin (n - codim (Opens.value σ p)) ↦
        (Opens.value σ p).2 (d.castLE (Nat.sub_le _ _))) ∧
      ∀ d : Fin n, liftVector ((Opens.value σ p).2 d) ∈ verticalTangent σ.family.total p.1 ∧
        (n - codim (Opens.value σ p) ≤ d → (Opens.value σ p).2 d = 0)

/-- The strata of the member at a parameter are the strata over that parameter. -/
theorem mem_strata_atParam (σ : StructuredFamily (fieldStructure (configType X)) m K a)
    (s : TopologicalSimplex a.len) (β : Fin m) (t : Fin n → ℝ) (w : (ℕ → ℝ) × ConfigValue X) :
    memberPoint X t w ∈ strata (atParam σ s) β ↔ (((w.1, t), s), w.2) ∈ strata σ β := by
  constructor
  · rintro ⟨p, hp, hz⟩
    exact ⟨(p.1, s), hp, congrArg
      (fun z : Point n 0 × ConfigValue X ↦ (((z.1.1, s) : Point n a.len), z.2)) hz⟩
  · rintro ⟨⟨e, s'⟩, hp, hz⟩
    obtain rfl : s = s' := congrArg (fun z ↦ z.1.2) hz
    exact ⟨(e, stdSimplex.vertex 0), hp, congrArg
      (fun z : Point n a.len × ConfigValue X ↦ (((z.1.1, stdSimplex.vertex 0) : Point n 0), z.2))
      hz⟩

/-- The product with the cones over the member at a parameter is the product over that
parameter. -/
theorem mem_coneSet_atParam (σ : StructuredFamily (fieldStructure (configType X)) m K a)
    (s : TopologicalSimplex a.len) (β : Fin m) (i : Fin k) (t : Fin n → ℝ)
    (w : (ℕ → ℝ) × ConfigValue X) :
    memberPoint X t w ∈ coneSet i (strata (atParam σ s) β) ↔
      (((w.1, t), s), w.2) ∈ coneSet i (strata σ β) := by
  constructor
  · rintro ⟨⟨⟨⟨y, t'⟩, s₀⟩, v⟩, hS, x, hx, j, zE, hE, r, hr, h₁, h₂, h₃⟩
    obtain rfl : s₀ = stdSimplex.vertex 0 := (congrArg Prod.snd h₁).symm
    exact ⟨(((y, t'), s), v), (mem_strata_atParam σ s β t' (y, v)).1 hS, x, hx, j, zE, hE, r, hr,
      Prod.ext (congrArg (·.1) h₁ :) rfl, h₂, h₃⟩
  · rintro ⟨⟨⟨⟨y, t'⟩, s'⟩, v⟩, hS, x, hx, j, zE, hE, r, hr, h₁, h₂, h₃⟩
    obtain rfl : s = s' := congrArg Prod.snd h₁
    exact ⟨memberPoint X t' (y, v), (mem_strata_atParam σ s β t' (y, v)).2 hS, x, hx, j, zE, hE,
      r, hr, Prod.ext (congrArg (·.1) h₁ :) rfl, h₂, h₃⟩

/-- The member at a parameter has the conditions exactly when the family has them there. -/
theorem isMemberConfigPart_atParam_iff
    (σ : StructuredFamily (fieldStructure (configType X)) m K a) (β : Fin m)
    (s : TopologicalSimplex a.len) :
    IsMemberConfigPart (atParam σ s) β (stdSimplex.vertex 0) ↔ IsMemberConfigPart σ β s := by
  let u : C(TopologicalSimplex 0, TopologicalSimplex a.len) := ContinuousMap.const _ s
  have htan : ∀ e : Bordism.Ambient n,
      verticalTangent (atParam σ s).family.total ((e, stdSimplex.vertex 0) : Point n 0) =
        verticalTangent σ.family.total (e, s) := fun e ↦ by
    simp only [verticalTangent]
    rw [show fibre (atParam σ s).family.total (stdSimplex.vertex 0) = fibre σ.family.total (u _)
      from DimensionOne.fibre_total_pullFamily u σ.family (stdSimplex.vertex 0)]
    rfl
  have up : ∀ e : Bordism.Ambient n, ((e, s) : Point n a.len) ∈ σ.family.part β →
      ((e, stdSimplex.vertex 0) : Point n 0) ∈ (atParam σ s).family.part β := fun _ h ↦ h
  constructor <;> intro h
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨⟨e, _⟩, ht⟩ rfl hp
      exact h.standIn ⟨_, BordismFamily.mem_total_of_mem_part _ (up e hp)⟩ rfl (up e hp)
    · rintro ⟨⟨e, _⟩, ht⟩ rfl hp
      exact h.invariant ⟨_, BordismFamily.mem_total_of_mem_part _ (up e hp)⟩ rfl (up e hp)
    · rintro ⟨⟨e, _⟩, ht⟩ rfl hp
      exact h.support ⟨_, BordismFamily.mem_total_of_mem_part _ (up e hp)⟩ rfl (up e hp)
    · rintro ⟨⟨e, _⟩, ht⟩ rfl hp hpos
      obtain ⟨hli, hd⟩ := h.frame ⟨_, BordismFamily.mem_total_of_mem_part _ (up e hp)⟩ rfl
        (up e hp) hpos
      exact ⟨hli, fun d ↦ ⟨htan e ▸ (hd d).1, (hd d).2⟩⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨⟨e, s₀⟩, ht⟩ rfl hp
      exact h.standIn ⟨(e, s), BordismFamily.mem_total_of_mem_part _ hp⟩ rfl hp
    · rintro ⟨⟨e, s₀⟩, ht⟩ rfl hp
      exact h.invariant ⟨(e, s), BordismFamily.mem_total_of_mem_part _ hp⟩ rfl hp
    · rintro ⟨⟨e, s₀⟩, ht⟩ rfl hp
      exact h.support ⟨(e, s), BordismFamily.mem_total_of_mem_part _ hp⟩ rfl hp
    · rintro ⟨⟨e, s₀⟩, ht⟩ rfl hp hpos
      obtain ⟨hli, hd⟩ := h.frame ⟨(e, s), BordismFamily.mem_total_of_mem_part _ hp⟩ rfl hp hpos
      exact ⟨hli, fun d ↦ ⟨(htan e).symm ▸ (hd d).1, (hd d).2⟩⟩

/-- A family is a configuration exactly when its members have the conditions and it has the
collars as bands. -/
theorem isConfig_iff (σ : StructuredFamily (fieldStructure (configType X)) m K a) :
    IsConfig σ ↔ (∀ s β, IsMemberConfigPart (atParam σ s) β (stdSimplex.vertex 0)) ∧
      ∀ i : Fin k, HasBands (collarBand i) σ := by
  refine ⟨fun h ↦ ⟨fun s β ↦ (isMemberConfigPart_atParam_iff σ β s).2
    ⟨fun p _ ↦ (h β).standIn p, fun p _ ↦ (h β).invariant p, fun p _ ↦ (h β).support p,
      fun p _ ↦ (h β).frame p⟩, fun i q hq ↦ ?_⟩, fun ⟨hm, hb⟩ β ↦ ?_⟩
  · choose O hO hmem c hc hiff using fun β ↦ (h β).collar i q hq
    refine ⟨Finset.univ.inf' Finset.univ_nonempty (fun o : Option (Fin m) ↦ o.elim 1 c),
      (Finset.lt_inf'_iff _).2 fun o _ ↦ ?_, ?_⟩
    · cases o with
      | none => exact one_pos
      | some β => exact hc β
    filter_upwards [eventually_all.2 fun β ↦ (hO β).eventually_mem (hmem β)] with z hz β w hw hwc
    rw [mem_strata_atParam, mem_coneSet_atParam]
    exact hiff β (((w.1, z.1), z.2), w.2) (hz β) hw (hwc.trans_le
      (Finset.inf'_le (fun o : Option (Fin m) ↦ o.elim 1 c) (Finset.mem_univ (some β))))
  · have hs := fun s ↦ (isMemberConfigPart_atParam_iff σ β s).1 (hm s β)
    refine ⟨⟨fun p ↦ (hs p.1.2).standIn p rfl, fun p ↦ (hs p.1.2).invariant p rfl,
      fun p ↦ (hs p.1.2).support p rfl⟩, fun p ↦ (hs p.1.2).frame p rfl, fun i q hq ↦ ?_⟩
    obtain ⟨c, hc, hev⟩ := hb i q hq
    obtain ⟨O, hOsub, hO, hmem⟩ := _root_.mem_nhds_iff.1 hev
    refine ⟨O, hO, hmem, c, hc, fun z hz hzi hzc ↦ ?_⟩
    have hz' := hOsub hz β (z.1.1.1, z.2) hzi hzc
    rw [mem_strata_atParam, mem_coneSet_atParam] at hz'
    exact hz'

variable (X) in
/-- **The configurations form a banded class.** -/
theorem isBandedClass_configSub : IsBandedClass (configSub X) :=
  ⟨fun _ _ y ↦ ∀ β, IsMemberConfigPart y β (stdSimplex.vertex 0), Fin k, collarBand,
    fun _ _ _ _ _ _ _ hle h β w hw hwc ↦ h β w hw (hwc.trans_le hle),
    fun {_ _} x ↦ isConfig_iff (x : StructuredFamily (fieldStructure (configType X)) _ _ _)⟩

variable (X) in
/-- Being a configuration is decided near each parameter. -/
theorem isLocalInParameter_configSub : Tower.IsLocalInParameter (configSub X) :=
  (isBandedClass_configSub X).localParameter

/-- **Configurations are glued over horns.** -/
theorem mem_pull_configSub_of_horn {d : Local.Index n} {l : ℕ}
    (ρ : C(TopologicalSimplex (l + 1), TopologicalSimplex (l + 1)))
    (x : ((Opens.fieldBord (configType X)).obj d) _⦋l + 1⦌)
    (h : ∀ s, ∃ j,
      (configSub X).Mem (((Opens.fieldBord (configType X)).obj d).map (SimplexCategory.δ j).op x) ∧
      ∃ t, ρ s = TopologicalSimplex.map (SimplexCategory.δ j) t) :
    (configSub X).Mem ((Stage.fieldPullbacks (configType X)).pull ρ x) :=
  (isBandedClass_configSub X).horn ρ x h

variable (X) in
/-- **The configurations form a class for excision**: in particular their levels are Kan complexes,
also those of robust families in them. -/
theorem isExcisionClass_configSub : IsExcisionClass (configSub X) where
  pull u _ hx := mem_pull_configSub u hx
  trim := isTrimClosed_configSub X
  insert h hσ := mem_insertFam_configSub h hσ
  local_parameter := isLocalInParameter_configSub X
  horn ρ x h := mem_pull_configSub_of_horn ρ x h

end CobordismSingularities.Excision
