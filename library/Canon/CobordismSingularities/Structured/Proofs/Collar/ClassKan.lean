import Canon.CobordismSingularities.Proofs.Excision.ConfigKan
import Canon.CobordismSingularities.Proofs.Excision.Memberwise
import Canon.CobordismSingularities.Structured.Proofs.Collar.ClassConfig

/-!
# Class configurations form a class for excision

Apart from the collars, a class configuration is a condition on each member, and a collar is a
band at each time and parameter.  So the class configurations form a banded class kept by
restrictions: they are kept by pullbacks and trimmings, are decided near each parameter and are
glued over horns.

## Main definitions

* `CobordismSingularities.Collar.IsMemberClassPart σ β s`: the clauses on a member.
* `CobordismSingularities.Collar.classCollarBand i`: the collar of a codimension, as a band.

## Main results

* `CobordismSingularities.Collar.isBandedClass_classConfigSub`,
  `isRestrictionClosed_classConfigSub`, `isExcisionClass_classConfigSub`.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism HigherCat
open CobordismLow (Opens.fieldBord Opens.value)
open CobordismLow.Generic (atParam)
open CobordismSingularities.Excision
open scoped Topology

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k : ℕ} {X : SingularityShape n (k + 1)} {P : Type}
  [TopologicalSpace P]
  [MulAction (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) P]
  {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}

/-- A point over one parameter, at a time, with a representative of its class. -/
def classPoint (t : Fin n → ℝ) (w : (ℕ → ℝ) × (ConfigValue X × P)) :
    Point n 0 × (ConfigValue X × P) :=
  (((w.1, t), stdSimplex.vertex 0), w.2)

variable (X P) in
/-- The collar in the radial coordinate of a codimension, as a band. -/
def classCollarBand (i : Fin (k + 1)) : BandCondition (classType X P) := fun m _ y t c ↦
  ∀ β : Fin m, ∀ w : (ℕ → ℝ) × (ConfigValue X × P),
    codim w.2.1 ≤ i → w.1 (radialCoord (k + 1) i) < c →
      (classPoint t w ∈ liftStrata y β ↔
        ((classPoint t w).1, w.2.1) ∈ coneSet i (classSlice y β w.2.2))

/-- The conditions on a part of a class configuration other than the collars. -/
structure IsMemberClassPart (σ : StructuredFamily (fieldStructure (classType X P)) m K a)
    (β : Fin m) (s : TopologicalSimplex a.len) : Prop where
  standIn : ∀ p : σ.family.total, p.1.2 = s → p.1 ∈ σ.family.part β →
    IsStandIn n (classCodim (Opens.value σ p)) p.1.1.1
  invariant : ∀ p : σ.family.total, p.1.2 = s → p.1 ∈ σ.family.part β →
    ∀ (v : ConfigValue X) (u : P), Opens.value σ p = classMk v u →
      ∀ y : ℕ → ℝ, IsStandIn n (codim v) y → foldedCoord y v = foldedCoord p.1.1.1 v →
      ∃ h : ((y, p.1.1.2), p.1.2) ∈ σ.family.part β,
        Opens.value σ ⟨_, σ.family.mem_total_of_mem_part h⟩ = Opens.value σ p
  support : ∀ p : σ.family.total, p.1.2 = s → p.1 ∈ σ.family.part β →
    ∀ q ∉ stratumCoords (k + 1) (classCodim (Opens.value σ p)), coordPart n p.1.1.1 q = 0
  frame : ∀ p : σ.family.total, p.1.2 = s → p.1 ∈ σ.family.part β →
    ∀ (v : ConfigValue X) (u : P), Opens.value σ p = classMk v u →
    (∀ q < k + 1 - codim v, 0 ≤ coordPart n p.1.1.1 q) →
      LinearIndependent ℝ (fun d : Fin (n - codim v) ↦ v.2 (d.castLE (Nat.sub_le _ _))) ∧
      ∀ d : Fin n, liftVector (v.2 d) ∈ verticalTangent σ.family.total p.1 ∧
        (n - codim v ≤ d → v.2 d = 0)

/-- The lifts of the member at a parameter are the lifts over that parameter. -/
theorem mem_liftStrata_atParam (σ : StructuredFamily (fieldStructure (classType X P)) m K a)
    (s : TopologicalSimplex a.len) (β : Fin m) (t : Fin n → ℝ)
    (w : (ℕ → ℝ) × (ConfigValue X × P)) :
    classPoint t w ∈ liftStrata (atParam σ s) β ↔ (((w.1, t), s), w.2) ∈ liftStrata σ β := by
  constructor
  · rintro ⟨p, hp, hv, hz⟩
    exact ⟨(p.1, s), hp, hv, congrArg
      (fun z : Point n 0 ↦ ((z.1, s) : Point n a.len)) hz⟩
  · rintro ⟨⟨e, s'⟩, hp, hv, hz⟩
    obtain rfl : s = s' := congrArg (fun z : Point n a.len ↦ z.2) hz
    exact ⟨(e, stdSimplex.vertex 0), hp, hv, congrArg
      (fun z : Point n a.len ↦ ((z.1, stdSimplex.vertex 0) : Point n 0)) hz⟩

/-- The cones over the slice of a member are the cones over that parameter. -/
theorem mem_coneSet_classSlice_atParam
    (σ : StructuredFamily (fieldStructure (classType X P)) m K a)
    (s : TopologicalSimplex a.len) (β : Fin m) (i : Fin (k + 1)) (t : Fin n → ℝ)
    (w : (ℕ → ℝ) × (ConfigValue X × P)) :
    ((classPoint t w).1, w.2.1) ∈ coneSet i (classSlice (atParam σ s) β w.2.2) ↔
      (((w.1, t), s), w.2.1) ∈ coneSet i (classSlice σ β w.2.2) := by
  constructor
  · rintro ⟨⟨⟨⟨y, t'⟩, s₀⟩, v⟩, hS, x, hx, j, zE, hE, r, hr, h₁, h₂, h₃⟩
    obtain rfl : s₀ = stdSimplex.vertex 0 := (congrArg Prod.snd h₁).symm
    exact ⟨(((y, t'), s), v), (mem_liftStrata_atParam σ s β t' (y, v, w.2.2)).1 hS, x, hx, j, zE,
      hE, r, hr, Prod.ext (congrArg (·.1) h₁ :) rfl, h₂, h₃⟩
  · rintro ⟨⟨⟨⟨y, t'⟩, s'⟩, v⟩, hS, x, hx, j, zE, hE, r, hr, h₁, h₂, h₃⟩
    obtain rfl : s = s' := congrArg Prod.snd h₁
    exact ⟨(((y, t'), stdSimplex.vertex 0), v),
      (mem_liftStrata_atParam σ s β t' (y, v, w.2.2)).2 hS, x, hx, j, zE, hE,
      r, hr, Prod.ext (congrArg (·.1) h₁ :) rfl, h₂, h₃⟩

/-- The member at a parameter has the conditions exactly when the family has them there. -/
theorem isMemberClassPart_atParam_iff
    (σ : StructuredFamily (fieldStructure (classType X P)) m K a) (β : Fin m)
    (s : TopologicalSimplex a.len) :
    IsMemberClassPart (atParam σ s) β (stdSimplex.vertex 0) ↔ IsMemberClassPart σ β s := by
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
    · rintro ⟨⟨e, _⟩, ht⟩ rfl hp v w he hpos
      obtain ⟨hli, hd⟩ := h.frame ⟨_, BordismFamily.mem_total_of_mem_part _ (up e hp)⟩ rfl
        (up e hp) v w he hpos
      exact ⟨hli, fun d ↦ ⟨htan e ▸ (hd d).1, (hd d).2⟩⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨⟨e, s₀⟩, ht⟩ rfl hp
      exact h.standIn ⟨(e, s), BordismFamily.mem_total_of_mem_part _ hp⟩ rfl hp
    · rintro ⟨⟨e, s₀⟩, ht⟩ rfl hp
      exact h.invariant ⟨(e, s), BordismFamily.mem_total_of_mem_part _ hp⟩ rfl hp
    · rintro ⟨⟨e, s₀⟩, ht⟩ rfl hp
      exact h.support ⟨(e, s), BordismFamily.mem_total_of_mem_part _ hp⟩ rfl hp
    · rintro ⟨⟨e, s₀⟩, ht⟩ rfl hp v w he hpos
      obtain ⟨hli, hd⟩ :=
        h.frame ⟨(e, s), BordismFamily.mem_total_of_mem_part _ hp⟩ rfl hp v w he hpos
      exact ⟨hli, fun d ↦ ⟨(htan e).symm ▸ (hd d).1, (hd d).2⟩⟩

/-- A family is a class configuration exactly when its members have the conditions and it has
the collars as bands. -/
theorem isClassConfig_iff (σ : StructuredFamily (fieldStructure (classType X P)) m K a) :
    IsClassConfig σ ↔ (∀ s β, IsMemberClassPart (atParam σ s) β (stdSimplex.vertex 0)) ∧
      ∀ i : Fin (k + 1), HasBands (classCollarBand X P i) σ := by
  refine ⟨fun h ↦ ⟨fun s β ↦ (isMemberClassPart_atParam_iff σ β s).2
    ⟨fun p _ ↦ (h β).standIn p, fun p _ ↦ (h β).invariant p, fun p _ ↦ (h β).support p,
      fun p _ ↦ (h β).frame p⟩, fun i q hq ↦ ?_⟩, fun ⟨hm, hb⟩ β ↦ ?_⟩
  · choose O hO hmem c hc hiff using fun β ↦ (h β).collar i q hq
    refine ⟨Finset.univ.inf' Finset.univ_nonempty (fun o : Option (Fin m) ↦ o.elim 1 c),
      (Finset.lt_inf'_iff _).2 fun o _ ↦ ?_, ?_⟩
    · cases o with
      | none => exact one_pos
      | some β => exact hc β
    filter_upwards [eventually_all.2 fun β ↦ (hO β).eventually_mem (hmem β)] with z hz β w hw hwc
    rw [mem_liftStrata_atParam, mem_coneSet_classSlice_atParam]
    exact hiff β (((w.1, z.1), z.2), w.2) (hz β) hw (hwc.trans_le
      (Finset.inf'_le (fun o : Option (Fin m) ↦ o.elim 1 c) (Finset.mem_univ (some β))))
  · have hs := fun s ↦ (isMemberClassPart_atParam_iff σ β s).1 (hm s β)
    refine ⟨fun p ↦ (hs p.1.2).standIn p rfl, fun p ↦ (hs p.1.2).invariant p rfl,
      fun p ↦ (hs p.1.2).support p rfl, fun p ↦ (hs p.1.2).frame p rfl, fun i q hq ↦ ?_⟩
    obtain ⟨c, hc, hev⟩ := hb i q hq
    obtain ⟨O, hOsub, hO, hmem⟩ := _root_.mem_nhds_iff.1 hev
    refine ⟨O, hO, hmem, c, hc, fun z hz hzi hzc ↦ ?_⟩
    have hz' := hOsub hz β (z.1.1.1, z.2) hzi hzc
    rw [mem_liftStrata_atParam, mem_coneSet_classSlice_atParam] at hz'
    exact hz'

variable (X P)

/-- **The class configurations form a banded class.** -/
theorem isBandedClass_classConfigSub : IsBandedClass (classConfigSub X P) :=
  ⟨fun _ _ y ↦ ∀ β, IsMemberClassPart y β (stdSimplex.vertex 0), Fin (k + 1), classCollarBand X P,
    fun _ _ _ _ _ _ _ hle h β w hw hwc ↦ h β w hw (hwc.trans_le hle),
    fun {_ _} x ↦
      isClassConfig_iff (x : StructuredFamily (fieldStructure (classType X P)) _ _ _)⟩

/-- The class configurations are kept by restrictions part by part. -/
theorem isRestrictionClosed_classConfigSub : IsRestrictionClosed (classConfigSub X P) := by
  classical
  exact fun _ τ c φ h hσ ↦ IsClassConfig.of_pullback hσ (τ : StructuredFamily _ _ _ _) c
    (fun γ ↦ Finset.univ.filter fun β ↦ φ β = some γ) h.box
    (fun γ p ↦ (h.part γ p).trans ⟨fun ⟨hb, β, hφ, hp⟩ ↦
      ⟨hb, β, Finset.mem_filter.2 ⟨Finset.mem_univ _, hφ⟩, hp⟩,
      fun ⟨hb, β, hβ, hp⟩ ↦ ⟨hb, β, (Finset.mem_filter.1 hβ).2, hp⟩⟩)
    fun p hp ↦ h.value_eq p.1 p.2 hp

/-- **The class configurations form a class for excision.** -/
theorem isExcisionClass_classConfigSub : IsExcisionClass (classConfigSub X P) :=
  .of_banded (isBandedClass_classConfigSub X P) (isRestrictionClosed_classConfigSub X P)

/-- The class configurations without wall form a banded class. -/
theorem isBandedClass_classLowerSub : IsBandedClass (classLowerSub X P) :=
  (isBandedClass_classConfigSub X P).inter (isMemberwise_valueSub _).isBandedClass

/-- The class configurations without wall are kept by restrictions. -/
theorem isRestrictionClosed_classLowerSub : IsRestrictionClosed (classLowerSub X P) :=
  IsRestrictionClosed.inter (isRestrictionClosed_classConfigSub X P)
    (isMemberwise_valueSub _).isRestrictionClosed

/-- The class configurations without wall form a class for excision. -/
theorem isExcisionClass_classLowerSub : IsExcisionClass (classLowerSub X P) :=
  .of_banded (isBandedClass_classLowerSub X P) (isRestrictionClosed_classLowerSub X P)

end CobordismSingularities.Collar
