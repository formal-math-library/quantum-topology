import Canon.CobordismSingularities.Structured.Proofs.Excision.ConfigRestrict
import Canon.CobordismSingularities.Structured.Proofs.Excision.Glued

/-!
# Structured configurations form classes for excision

Apart from the collars, the translations near corners of links and the regularity of the walls,
an encoded configuration is a condition on each member of a family; collars and translations are
bands at each time and parameter, and the continuity of a choice is seen on the pieces of a
locally finite closed cover.  So, when the walls can be smoothed along links over such covers, the
configurations, and those without deepest stratum, are glued over closed covers of parameters and
form classes for excision.

## Main definitions

* `CobordismSingularities.Structured.Excision.collarBand i`, `translatedBand i i'`: the collar
  and the translations as bands.
* `CobordismSingularities.Structured.Excision.HasGluedSmoothWalls X`: walls smoothed over covers.

## Main results

* `isConfig_of_members`: a family is a configuration by members, bands and continuous walls.
* `isGlued_configSub`, `isExcisionClass_configSub`, `isExcisionClass_lowerSub`.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism HigherCat
open CobordismLow (Opens.fieldBord Opens.value)
open CobordismLow.Generic (atParam)
open CobordismLow.DimensionOne (pullField)
open CobordismSingularities.Excision (isPartRestriction_pullField BandCondition HasBands
  IsExcisionClass isMemberwise_valueSub)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Structured.Excision

open CobordismLow

variable {n k : ℕ} {X : ConfigShape n k} {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}

variable (X) in
/-- A point of the graphs of the strata over one parameter, at a time. -/
def memberPoint (t : Fin n → ℝ) (w : (ℕ → ℝ) × ConfigValue X) : Point n 0 × ConfigValue X :=
  (((w.1, t), stdSimplex.vertex 0), w.2)

/-- The collar in the radial coordinate of a codimension, as a band: over the time, below the
width, the strata of each part of a member are the product with the cones on the links. -/
def collarBand (i : Fin k) : BandCondition (configType X) := fun m _ y t c ↦
  ∀ β : Fin m, ∀ w : (ℕ → ℝ) × ConfigValue X, codim w.2 ≤ i → w.1 (radialCoord k i) < c →
    (memberPoint X t w ∈ strata y β ↔ memberPoint X t w ∈ coneSet i (strata y β))

/-- The translations of the walls near a corner of the links, as a band. -/
def translatedBand (i : Fin k) (i' : Fin (i : ℕ)) : BandCondition (configType X) := fun m _ y t c ↦
  ∀ β : Fin m, ∀ p : y.family.total, p.1 ∈ y.family.part β → p.1.1.2 = t →
    ∀ r, Opens.value y p = mkValue i.succ r → IsTranslated i i' c r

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
  · rintro ⟨_, ⟨⟨⟨⟨y, t'⟩, s₀⟩, v⟩, hS, r, hr, r₀, h₀, rfl⟩, j, e, rE, hE, pt, r', ho, h₁, h₂⟩
    obtain rfl : s₀ = stdSimplex.vertex 0 := (congrArg Prod.snd h₁).symm
    exact ⟨_, ⟨(((y, t'), s), v), (mem_strata_atParam σ s β t' (y, v)).1 hS, r, hr, r₀, h₀, rfl⟩,
      j, e, rE, hE, pt, r', ho, Prod.ext (congrArg (·.1) h₁ :) rfl, h₂⟩
  · rintro ⟨_, ⟨⟨⟨⟨y, t'⟩, s'⟩, v⟩, hS, r, hr, r₀, h₀, rfl⟩, j, e, rE, hE, pt, r', ho, h₁, h₂⟩
    obtain rfl : s = s' := congrArg Prod.snd h₁
    exact ⟨_, ⟨memberPoint X t' (y, v), (mem_strata_atParam σ s β t' (y, v)).2 hS, r, hr, r₀, h₀,
      rfl⟩, j, e, rE, hE, pt, r', ho, Prod.ext (congrArg (·.1) h₁ :) rfl, h₂⟩

/-- The collars of a configuration are bands. -/
theorem IsConfig.hasBands {σ : StructuredFamily (fieldStructure (configType X)) m K a}
    (h : IsConfig σ) (i : Fin k) : HasBands (collarBand i) σ := by
  intro q hq
  choose O hO hmem c hc hiff using fun β ↦ (h β).collar i q hq
  refine ⟨Finset.univ.inf' Finset.univ_nonempty (fun o : Option (Fin m) ↦ o.elim 1 c),
    (Finset.lt_inf'_iff _).2 fun o _ ↦ ?_, ?_⟩
  · cases o with
    | none => exact one_pos
    | some β => exact hc β
  filter_upwards [eventually_all.2 fun β ↦ (hO β).eventually_mem (hmem β)] with z hz β w hw hwc
  rw [mem_strata_atParam, mem_coneSet_atParam]
  exact hiff β (((w.1, z.1), z.2), w.2) (hz β) hw (hwc.trans_le
    (Finset.inf'_le (fun o : Option (Fin m) ↦ o.elim 1 c) (Finset.mem_univ (some β))))

/-- The translations of a configuration are bands. -/
theorem IsConfig.hasBands_translated {σ : StructuredFamily (fieldStructure (configType X)) m K a}
    (h : IsConfig σ) (i : Fin k) (i' : Fin (i : ℕ)) : HasBands (translatedBand i i') σ := by
  intro q hq
  choose O hO hmem c hc htr using fun β ↦ (h β).translated i i' q hq
  refine ⟨Finset.univ.inf' Finset.univ_nonempty (fun o : Option (Fin m) ↦ o.elim 1 c),
    (Finset.lt_inf'_iff _).2 fun o _ ↦ ?_, ?_⟩
  · cases o with
    | none => exact one_pos
    | some β => exact hc β
  filter_upwards [eventually_all.2 fun β ↦ (hO β).eventually_mem (hmem β)] with z hz β p hp ht r hr
  intro j hj e U pt V hw he d b hd hdc
  refine htr β (DimensionOne.pullPoint _ σ.family p) hp ?_ r hr j hj e U pt V hw he d b hd
    (hdc.trans_le (Finset.inf'_le (fun o : Option (Fin m) ↦ o.elim 1 c) (Finset.mem_univ (some β))))
  show (p.1.1.2, z.2) ∈ O β
  rw [ht]
  exact hz β

/-- The members of a configuration are configurations. -/
theorem IsConfig.atParam {σ : StructuredFamily (fieldStructure (configType X)) m K a}
    (h : IsConfig σ) (s : TopologicalSimplex a.len) : IsConfig (atParam σ s) :=
  h.of_restriction (isPartRestriction_pullField σ (b := ⦋0⦌) (ContinuousMap.const _ s))

/-- **Configurations by members.** A family is a configuration when its members are, it has the
collars and translations as bands and its walls are regular. -/
theorem isConfig_of_members {σ : StructuredFamily (fieldStructure (configType X)) m K a}
    (hm : ∀ s, IsConfig (atParam σ s)) (hb : ∀ i, HasBands (collarBand i) σ)
    (ht : ∀ i i', HasBands (translatedBand i i') σ)
    (hw : ∀ β i j, IsRegularWalls (wallGraph σ β i j)) : IsConfig σ := by
  intro β
  have htan : ∀ (e : Bordism.Ambient n) (s : TopologicalSimplex a.len),
      verticalTangent (Generic.atParam σ s).family.total ((e, stdSimplex.vertex 0) : Point n 0) =
        verticalTangent σ.family.total (e, s) := fun e s ↦ by
    simp only [verticalTangent]
    rw [show fibre (Generic.atParam σ s).family.total (stdSimplex.vertex 0) =
        fibre σ.family.total ((ContinuousMap.const _ s : C(TopologicalSimplex 0, _)) _)
      from DimensionOne.fibre_total_pullFamily _ σ.family (stdSimplex.vertex 0)]
    rfl
  have up : ∀ (e : Bordism.Ambient n) (s : TopologicalSimplex a.len),
      ((e, s) : Point n a.len) ∈ σ.family.part β →
        ((e, stdSimplex.vertex 0) : Point n 0) ∈ (Generic.atParam σ s).family.part β :=
    fun _ _ h ↦ h
  refine ⟨?_, ?_, ?_, ?_, ?_, hw β, fun i i' q hq ↦ ?_, fun i q hq ↦ ?_⟩
  · rintro ⟨⟨e, s⟩, ht⟩ hp
    exact (hm s β).standIn ⟨_, BordismFamily.mem_total_of_mem_part _ (up e s hp)⟩ (up e s hp)
  · rintro ⟨⟨e, s⟩, ht⟩ hp
    exact (hm s β).invariant ⟨_, BordismFamily.mem_total_of_mem_part _ (up e s hp)⟩ (up e s hp)
  · rintro ⟨⟨e, s⟩, ht⟩ hp
    exact (hm s β).support ⟨_, BordismFamily.mem_total_of_mem_part _ (up e s hp)⟩ (up e s hp)
  · rintro ⟨⟨e, s⟩, ht⟩ hp hpos j r hr
    obtain ⟨hli, hd, hwall⟩ := (hm s β).frame
      ⟨_, BordismFamily.mem_total_of_mem_part _ (up e s hp)⟩ (up e s hp) hpos j r hr
    exact ⟨hli, fun d ↦ ⟨htan e s ▸ (hd d).1, (hd d).2⟩, hwall⟩
  · rintro ⟨⟨e, s⟩, ht⟩ hp
    exact (hm s β).walls ⟨_, BordismFamily.mem_total_of_mem_part _ (up e s hp)⟩ (up e s hp)
  · obtain ⟨c, hc, hev⟩ := ht i i' q hq
    obtain ⟨O, hOsub, hO, hmem⟩ := _root_.mem_nhds_iff.1 hev
    refine ⟨O, hO, hmem, c, hc, ?_⟩
    rintro ⟨⟨e, s⟩, hp'⟩ hp hpO r hr
    exact hOsub hpO β ⟨_, BordismFamily.mem_total_of_mem_part _ (up e s hp)⟩ (up e s hp) rfl r hr
  · obtain ⟨c, hc, hev⟩ := hb i q hq
    obtain ⟨O, hOsub, hO, hmem⟩ := _root_.mem_nhds_iff.1 hev
    refine ⟨O, hO, hmem, c, hc, fun z hz hzi hzc ↦ ?_⟩
    have hz' := hOsub hz β (z.1.1.1, z.2) hzi hzc
    rw [mem_strata_atParam, mem_coneSet_atParam] at hz'
    exact hz'

variable (X) in
/-- The walls can be smoothed along links over closed covers: walls which are continuous and are,
over finitely many embedded closed parts of the parameters near each, regular, are regular. -/
def HasGluedSmoothWalls : Prop :=
  ∀ {m : ℕ} {K : Fin n → ℕ} {l l' : ℕ} (u : C(TopologicalSimplex l', TopologicalSimplex l))
    (σ : StructuredFamily (fieldStructure (configType X)) m K ⦋l⦌) {ι : Type} {e : ι → ℕ}
    (v : ∀ p, C(TopologicalSimplex (e p), TopologicalSimplex l)),
    (∀ p, Function.Injective (v p)) →
    (∀ p, IsConfig (pullField (a := ⦋e p⦌) (b := ⦋l⦌) (v p) σ)) →
    (∀ s, ∃ J : Finset ι, ∀ᶠ t in 𝓝 (u s), t ∈ range u → ∃ p ∈ J, t ∈ range (v p)) →
    ∀ β i j, (∃ g, ContinuousOn g
        (Prod.fst '' wallGraph (pullField (a := ⦋l'⦌) (b := ⦋l⦌) u σ) β i j) ∧
        ∀ w ∈ wallGraph (pullField (a := ⦋l'⦌) (b := ⦋l⦌) u σ) β i j, w.2 = g w.1) →
      IsRegularWalls (wallGraph (pullField (a := ⦋l'⦌) (b := ⦋l⦌) u σ) β i j)

variable (X) in
/-- **Configurations are glued over closed covers of parameters.** -/
theorem isGlued_configSub (hX : HasGluedSmoothWalls X) : IsGlued (configSub X) := by
  intro d l l' u x ι e v hv hmem hcov
  let σ : StructuredFamily (fieldStructure (configType X)) _ _ ⦋l⦌ := x
  let τ : StructuredFamily (fieldStructure (configType X)) _ _ ⦋l'⦌ :=
    pullField (a := ⦋l'⦌) (b := ⦋l⦌) u σ
  have hmem' : ∀ j, IsConfig (pullField (a := ⦋e j⦌) (b := ⦋l⦌) (v j) σ) := hmem
  show IsConfig τ
  refine isConfig_of_members (fun s ↦ ?_) (fun i ↦ ?_) (fun i i' ↦ ?_) fun β i j ↦
    hX u σ v hv hmem' hcov β i j ?_
  · obtain ⟨p, t, ht⟩ := exists_eq_of_cover hcov s
    have h' := (hmem' p).atParam t
    show IsConfig (Generic.atParam σ (u s))
    rw [← ht]
    exact h'
  · exact HasBands.of_cover (fun _ _ _ _ hle h β w hw hwc ↦ h β w hw (hwc.trans_le hle)) u
      (e := fun p ↦ ⦋e p⦌) v hv (fun p ↦ (hmem' p).hasBands i) hcov
  · exact HasBands.of_cover (fun _ _ _ _ hle h β p hp ht r hr j hj e U pt V hw he d b hd hdc ↦
      h β p hp ht r hr j hj e U pt V hw he d b hd (hdc.trans_le hle)) u
      (e := fun p ↦ ⦋e p⦌) v hv (fun p ↦ (hmem' p).hasBands_translated i i') hcov
  · let map (c : ℕ) (f : C(TopologicalSimplex c, TopologicalSimplex l))
        (z : (Point n c × X.Frame i.succ) × ((ℕ → ℝ) × Bordism.Ambient n)) :
        (Point n l × X.Frame i.succ) × ((ℕ → ℝ) × Bordism.Ambient n) :=
      (((z.1.1.1, f z.1.1.2), z.1.2), z.2)
    refine exists_continuousOn_graph_of_cover (S := wallGraph σ β i j) (L := map l' u)
      (by fun_prop) (V := fun p ↦ map (e p) (v p))
      (fun p ↦ ((Topology.IsClosedEmbedding.id.prodMap ((v p).continuous.isClosedEmbedding
        (hv p))).prodMap Topology.IsClosedEmbedding.id).prodMap Topology.IsClosedEmbedding.id)
      (fun p ↦ ((hmem' p β).regular_walls i j).1) fun z ↦ ?_
    obtain ⟨J, hJ⟩ := hcov z.1.1.2
    refine ⟨J, ?_⟩
    filter_upwards [((continuous_snd.comp (continuous_fst.comp continuous_fst)).tendsto
      (map l' u z)).eventually hJ] with y hy hyr
    obtain ⟨p, hp, t, ht⟩ := hy (by obtain ⟨y, rfl⟩ := hyr; exact ⟨_, rfl⟩)
    exact ⟨p, hp, (((y.1.1.1, t), y.1.2), y.2),
      Prod.ext (Prod.ext (Prod.ext rfl ht) rfl) rfl⟩

variable (X) in
/-- **The configurations form a class for excision**: in particular their levels are Kan complexes,
also those of robust families in them. -/
theorem isExcisionClass_configSub (hX : HasGluedSmoothWalls X) :
    IsExcisionClass (configSub X) :=
  IsExcisionClass.of_glued (isGlued_configSub X hX) (isRestrictionClosed_configSub X)

/-- The configurations without deepest stratum are glued over closed covers of parameters. -/
theorem isGlued_lowerSub {k : ℕ} (X : ConfigShape n (k + 1)) (hX : HasGluedSmoothWalls X) :
    IsGlued (lowerSub X) :=
  IsGlued.inter (isGlued_configSub X hX)
    (IsBandedClass.isGlued (isMemberwise_valueSub _).isBandedClass)

/-- **The configurations without deepest stratum form a class for excision.** -/
theorem isExcisionClass_lowerSub {k : ℕ} (X : ConfigShape n (k + 1)) (hX : HasGluedSmoothWalls X) :
    IsExcisionClass (lowerSub X) :=
  IsExcisionClass.of_glued (isGlued_lowerSub X hX) (isRestrictionClosed_lowerSub X)

end CobordismSingularities.Structured.Excision
