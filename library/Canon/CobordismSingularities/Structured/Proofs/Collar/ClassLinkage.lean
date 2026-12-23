import Canon.CobordismSingularities.Structured.Proofs.Collar.BaseExcision
import Canon.CobordismSingularities.Structured.Proofs.Collar.ClassKan
import Canon.CobordismSingularities.Structured.Proofs.Collar.PositionLinkage

/-!
# Linked class configurations and their splittings

In a class configuration a point of a part on the wall lies over a point of the wall in the part,
with the same point of the space of frames, so over the same point of the base.  Hence labels
respect the linkage of positions and a family split along a colouring which respects it is again
a class configuration; so the classes over two open sets of the base include locally in those
over their union as soon as members have features to deform them by.

## Main results

* `CobordismSingularities.Collar.IsClassConfigPart.isTaggedPart`, `.liesBelow`.
* `CobordismSingularities.Collar.hasLinkedLabels_classConfigSub`,
  `isSplitClosed_classConfigSub`, and the same without wall.
* `CobordismSingularities.Collar.isLocal_classConfigSub_cover`,
  `isLocal_classLowerSub_cover`.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism HigherCat
open CobordismLow.Opens (fieldBord value)
open CobordismSingularities.Excision
open scoped Topology

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k : ℕ} {X : SingularityShape n (k + 1)} {P : Type}
  [TopologicalSpace P]
  [MulAction (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) P]
  {m m' : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}
  {σ : StructuredFamily (fieldStructure (classType X P)) m K a} {β : Fin m}

/-- The parts of a class configuration stand in for strata. -/
theorem IsClassConfigPart.isTaggedPart (h : IsClassConfigPart σ β) :
    IsTaggedPart (k + 1) classCodim σ β where
  standIn := h.standIn
  support := h.support
  invariant p hp y hy hfold := by
    obtain ⟨v, u, hvu⟩ := exists_classMk_eq (value σ p)
    refine h.invariant p hp v u hvu.symm y ?_ ?_
    · rwa [← classCodim_classMk v u, hvu]
    · simp only [foldedCoord]
      rwa [← classCodim_classMk v u, hvu]

/-- A point of a collar over a point of the wall, seen from a representative. -/
theorem exists_below_of_mem_coneSet {i : Fin (k + 1)}
    {v : ConfigValue X} {u : P} {y : ℕ → ℝ} {t : Fin n → ℝ}
    {s : Canon.TopologicalSimplex a.len}
    (hcone : ((((foldedCoord y v, t), s) : Point n a.len), v) ∈ coneSet i (classSlice σ β u)) :
    ∃ (pS : σ.family.total) (r : ℝ) (w : ℕ → ℝ) (vS : ConfigValue X),
      pS.1 ∈ σ.family.part β ∧ value σ pS = classMk vS u ∧
        classCodim (value σ pS) = (i : ℕ) + 1 ∧ pS.1.2 = s ∧ pS.1.1.2 = t ∧
        fold (k + 1 - codim v) (coordPart n y) = Pi.single (radialCoord (k + 1) i) r +
          linkEmb (k + 1) i w +
            fold (k + 1 - ((i : ℕ) + 1)) (coordPart n pS.1.1.1) := by
  obtain ⟨⟨zS, vS⟩, ⟨pS, hpS, hvS, hzS⟩, x, hx, j, zE, -, r, -, h₁, -, -⟩ := hcone
  have hcS : codim vS = (i : ℕ) + 1 := by
    change (vS.1.ofTopology.1 : ℕ) = _
    rw [show vS.1.ofTopology = ⟨i.succ, x⟩ from hx]
    simp
  simp only at h₁ hzS
  subst hzS
  simp only [Prod.ext_iff] at h₁
  refine ⟨⟨pS, σ.family.mem_total_of_mem_part hpS⟩, r, zE.1.1.1, vS, hpS, hvS,
    (congrArg classCodim hvS).trans hcS, h₁.2.symm, h₁.1.2.symm, ?_⟩
  simp only [foldedCoord, hcS] at h₁
  exact h₁.1.1

/-- **A point on a wall has a point of the stratum below it.** -/
theorem IsClassConfigPart.liesBelow (h : IsClassConfigPart σ β) :
    LiesBelow (k + 1) classCodim σ β := by
  intro p hp i hji h0
  obtain ⟨v, u, hvu⟩ := exists_classMk_eq (value σ p)
  rw [← hvu, classCodim_classMk] at hji
  obtain ⟨O, -, hO, c, hc, hiff⟩ := h.collar i (timeParam p.1)
    ((σ.family.isBordismFamily β).mem_box _ hp)
  have hcone := (hiff (((foldedCoord p.1.1.1 v, p.1.1.2), p.1.2), (v, u)) hO hji (by
    show fold (k + 1 - codim v) _ _ < c
    simp only [fold, h0, abs_zero, ite_self]
    exact hc)).1 ⟨p.1, hp, hvu.symm, rfl⟩
  obtain ⟨pS, r, w, vS, hpS, -, hcS, hs, ht, hfold⟩ := exists_below_of_mem_coneSet hcone
  exact ⟨pS, hpS, hcS, hs, ht, fun q hq ↦ (fold_eq_of_cone i hji hfold hq).symm⟩

/-- Being in one part respects the linkage. -/
theorem IsClassConfig.isLinkedConst_part (hσ : IsClassConfig σ) :
    IsLinkedConst (positionLinkage (classType X P) (k + 1)) σ (Tower.labelAt σ.family) :=
  IsTaggedPart.isLinkedConst_labelAt (fun γ ↦ (hσ γ).isTaggedPart) fun γ ↦ (hσ γ).liesBelow

/-- **The colour along a cone.** In a collar a colouring respecting the linkage gives a point the
colour of the point of the wall below it. -/
theorem IsClassConfigPart.colour_eq_of_cone (hk : k + 1 ≤ n) (h : IsClassConfigPart σ β)
    {ι : Type*} {χ : σ.family.total → ι} (hχ : IsLocallyConstant χ)
    (hlink : IsLinkedConst (positionLinkage (classType X P) (k + 1)) σ χ) {i : Fin (k + 1)}
    {O : Set ((Fin n → ℝ) × Canon.TopologicalSimplex a.len)} {c : ℝ}
    (hiff : ∀ z : Point n a.len × (ConfigValue X × P),
      timeParam z.1 ∈ O → codim z.2.1 ≤ i → z.1.1.1 (radialCoord (k + 1) i) < c →
        (z ∈ liftStrata σ β ↔ (z.1, z.2.1) ∈ coneSet i (classSlice σ β z.2.2)))
    {v vS : ConfigValue X} {u : P} {p pS : σ.family.total}
    (hp : p.1 ∈ σ.family.part β) (hpS : pS.1 ∈ σ.family.part β)
    (hv : value σ p = classMk v u) (hvS : value σ pS = classMk vS u)
    (hO : timeParam p.1 ∈ O) (hji : codim v ≤ i)
    (hc : foldedCoord p.1.1.1 v (radialCoord (k + 1) i) < c)
    (hcone : ((((foldedCoord p.1.1.1 v, p.1.1.2), p.1.2) : Point n a.len), v) ∈
      coneSet i {((((foldedCoord pS.1.1.1 vS, pS.1.1.2), pS.1.2) : Point n a.len), vS)}) :
    χ p = χ pS := by
  obtain ⟨zS, rfl, x, hx, j, zE, hE, r, hr, h₁, h₂, h₃⟩ := hcone
  have hcS : codim vS = (i : ℕ) + 1 := by
    change (vS.1.ofTopology.1 : ℕ) = _
    rw [show vS.1.ofTopology = ⟨i.succ, x⟩ from hx]
    simp
  simp only [Prod.ext_iff] at h₁
  obtain ⟨⟨hfold, ht⟩, hs⟩ := h₁
  have htag : classCodim (value σ p) = codim v := congrArg classCodim hv
  have hfold' : fold (k + 1 - codim v) (coordPart n p.1.1.1) =
      Pi.single (radialCoord (k + 1) i) r + linkEmb (k + 1) i zE.1.1.1 +
        fold (k + 1 - ((i : ℕ) + 1)) (coordPart n pS.1.1.1) := by
    simp only [foldedCoord, hcS] at hfold
    exact hfold
  refine h.isTaggedPart.colour_eq_of_segment hk hχ hlink hp hpS (htag.trans_le hji)
    ((congrArg classCodim hvS).trans hcS) hs ht (r := r) (v := zE.1.1.1)
    (by rwa [htag]) fun t ↦ ?_
  let e : ℕ → ℝ := Pi.single (radialCoord (k + 1) i) ((t : ℝ) * r) +
    linkEmb (k + 1) i zE.1.1.1 + foldedCoord pS.1.1.1 vS
  have hsupp : foldedCoord pS.1.1.1 vS (radialCoord (k + 1) i) = 0 := by
    have h' := h.support pS hpS (radialCoord (k + 1) i)
      (by rw [congrArg classCodim hvS, classCodim_classMk, hcS]; exact radialCoord_notMem i)
    simp only [foldedCoord, fold, h', abs_zero, ite_self]
  obtain ⟨q, hq, hqv, hqz⟩ := (hiff (((e, p.1.1.2), p.1.2), (v, u)) hO hji (by
    show e (radialCoord (k + 1) i) < c
    simp only [e, Pi.add_apply, linkEmb_radialCoord, hsupp, Pi.single_eq_same, add_zero]
    refine lt_of_le_of_lt (mul_le_of_le_one_left hr t.2.2) (lt_of_eq_of_lt ?_ hc)
    rw [hfold]
    simp [linkEmb_radialCoord, hsupp])).2
      ⟨_, ⟨pS.1, hpS, hvS, rfl⟩, x, hx, j, zE, hE, (t : ℝ) * r, mul_nonneg t.2.1 hr,
        Prod.ext (Prod.ext rfl ht) hs, h₂, h₃⟩
  simp only [Prod.ext_iff] at hqz
  refine ⟨⟨q, σ.family.mem_total_of_mem_part hq⟩, hq, hqz.2.symm, hqz.1.2.symm,
    hqv.trans hv.symm, ?_⟩
  simp only [e, foldedCoord, hcS] at hqz
  rw [htag]
  exact hqz.1.1.symm

/-- **Saturated selections are class configurations.** A family over the parameters of a class
configuration, with its box, whose parts are selected by locally constant properties respecting
the linkage, with the values of the configuration, is a class configuration. -/
theorem IsClassConfig.of_selection (hk : k + 1 ≤ n) {K' : Fin n → ℕ} (hσ : IsClassConfig σ)
    (τ : StructuredFamily (fieldStructure (classType X P)) m' K' a)
    (hI : τ.family.intervals.box ⊆ σ.family.intervals.box)
    (χ : Fin m' → σ.family.total → Prop) (hχ : ∀ γ, IsLocallyConstant (χ γ))
    (hlink : ∀ γ, IsLinkedConst (positionLinkage (classType X P) (k + 1)) σ (χ γ))
    (hpart : ∀ γ p, p ∈ τ.family.part γ ↔
      timeParam p ∈ τ.family.intervals.box ∧ ∃ h : p ∈ σ.family.total, χ γ ⟨p, h⟩)
    (hvalue : ∀ (p : τ.family.total) (h : p.1 ∈ σ.family.total),
      value τ p = value σ ⟨p.1, h⟩) : IsClassConfig τ := by
  intro γ
  have hbase : ∀ p : τ.family.total, p.1 ∈ τ.family.part γ →
      timeParam p.1 ∈ τ.family.intervals.box ∧ ∃ h : p.1 ∈ σ.family.total, χ γ ⟨p.1, h⟩ ∧
        value τ p = value σ ⟨p.1, h⟩ ∧ ∃ β, p.1 ∈ σ.family.part β := fun p hp ↦
    let ⟨hb, h, hχp⟩ := (hpart γ p.1).1 hp
    ⟨hb, h, hχp, hvalue p h, mem_iUnion.1 h⟩
  refine ⟨fun p hp ↦ ?_, fun p hp v u he y hy hfold ↦ ?_, fun p hp ↦ ?_,
    fun p hp v u he hpos ↦ ?_, fun i q₀ hq₀ ↦ ?_⟩
  · obtain ⟨-, h, -, hv, β, hβ⟩ := hbase p hp
    rw [hv]
    exact (hσ β).standIn ⟨_, h⟩ hβ
  · obtain ⟨hb, h, hχp, hv, β, hβ⟩ := hbase p hp
    have he' : value σ ⟨p.1, h⟩ = classMk v u := hv.symm.trans he
    obtain ⟨h', hv'⟩ := (hσ β).invariant ⟨_, h⟩ hβ v u he' y hy hfold
    let q : σ.family.total := ⟨_, σ.family.mem_total_of_mem_part h'⟩
    have hlt : codim v < k + 1 + 1 := Fin.isLt _
    have htag : ((p.1.1.1 0 : ℝ)) = codim v := by
      rw [((hσ β).standIn ⟨_, h⟩ hβ).tag, he', classCodim_classMk]
    have hq : χ γ q = χ γ ⟨p.1, h⟩ := hlink γ q ⟨p.1, h⟩ rfl rfl
      ⟨⟨_, hlt⟩, ⟨_, hlt⟩, le_rfl, hy.tag, htag,
        fun hlt' ↦ absurd hlt' (lt_irrefl _), fun r _ ↦ congrFun hfold r⟩
    have hp' : ((y, p.1.1.2), p.1.2) ∈ τ.family.part γ :=
      (hpart γ _).2 ⟨hb, σ.family.mem_total_of_mem_part h', by rwa [hq]⟩
    exact ⟨hp', ((hvalue ⟨_, τ.family.mem_total_of_mem_part hp'⟩ _).trans hv').trans hv.symm⟩
  · obtain ⟨-, h, -, hv, β, hβ⟩ := hbase p hp
    rw [hv]
    exact (hσ β).support ⟨_, h⟩ hβ
  · obtain ⟨hb, h, hχp, hv, β, hβ⟩ := hbase p hp
    have hev : ∀ᶠ q in 𝓝 p.1, q ∈ τ.family.total ↔ q ∈ σ.family.total := by
      obtain ⟨U, hU, hUe⟩ := isOpen_induced_iff.1 ((hχ γ).isOpen_fiber (χ γ ⟨p.1, h⟩))
      have hpU : p.1 ∈ U := by
        have : (⟨p.1, h⟩ : σ.family.total) ∈ Subtype.val ⁻¹' U := by
          rw [hUe]
          exact rfl
        exact this
      filter_upwards [hU.mem_nhds hpU,
        (τ.family.intervals.isOpen_box.preimage continuous_timeParam).mem_nhds hb] with q hq hqb
      refine ⟨fun hqt ↦ ?_, fun hqs ↦ τ.family.mem_total_of_mem_part
        ((hpart γ q).2 ⟨hqb, hqs, ?_⟩)⟩
      · obtain ⟨δ, hδ⟩ := mem_iUnion.1 hqt
        exact ((hpart δ q).1 hδ).2.1
      · have : (⟨q, hqs⟩ : σ.family.total) ∈ Subtype.val ⁻¹' U := hq
        rw [hUe] at this
        have e : χ γ ⟨q, hqs⟩ = χ γ ⟨p.1, h⟩ := this
        rwa [e]
    rw [show verticalTangent τ.family.total p.1 = verticalTangent σ.family.total p.1 from
      verticalTangent_eq_of_eventually (c := id) hev]
    exact (hσ β).frame ⟨_, h⟩ hβ v u (hv.symm.trans he) hpos
  · choose O hO hmem ε hε hiff using fun β ↦ (hσ β).collar i q₀ (hI hq₀)
    refine ⟨⋂ β, O β, isOpen_iInter_of_finite hO, mem_iInter.2 hmem,
      Finset.univ.inf' Finset.univ_nonempty (fun o : Option (Fin m) ↦ o.elim 1 ε),
      (Finset.lt_inf'_iff _).2 fun o _ ↦ o.rec one_pos hε, fun z hzO hzi hzc ↦ ?_⟩
    have hc : ∀ β, z.1.1.1 (radialCoord (k + 1) i) < ε β := fun β ↦ hzc.trans_le
      (Finset.inf'_le (fun o : Option (Fin m) ↦ o.elim 1 ε) (Finset.mem_univ (some β)))
    obtain ⟨z₁, v, u⟩ := z
    constructor
    · rintro ⟨p, hp, he, hz⟩
      simp only at hz
      subst hz
      obtain ⟨hb, h, hχp, hv, β, hβ⟩ := hbase ⟨p, τ.family.mem_total_of_mem_part hp⟩ hp
      have he' : value σ ⟨p, h⟩ = classMk v u := hv.symm.trans he
      obtain ⟨⟨zS, vS⟩, ⟨pS, hpS, hvS, hzS⟩, hrest⟩ :=
        (hiff β _ (mem_iInter.1 hzO β) hzi (hc β)).1 ⟨p, hβ, he', rfl⟩
      simp only at hvS hzS
      subst hzS
      have e := (hσ β).colour_eq_of_cone hk (hχ γ) (hlink γ) (hiff β) (p := ⟨p, h⟩)
        (pS := ⟨pS, σ.family.mem_total_of_mem_part hpS⟩) hβ hpS he' hvS (mem_iInter.1 hzO β) hzi
        (hc β) ⟨_, rfl, hrest⟩
      have hkeep := hrest
      obtain ⟨x, -, j, zE, -, r, -, h₁, -⟩ := hkeep
      have h₁' : ((p.1.2, p.2) : (Fin n → ℝ) × _) = (pS.1.2, pS.2) :=
        Prod.ext (congrArg (fun q : Point n a.len ↦ q.1.2) h₁ :) (congrArg Prod.snd h₁ :)
      have hpS' : pS ∈ τ.family.part γ := (hpart γ _).2
        ⟨(show timeParam pS = timeParam p from h₁'.symm) ▸ hb,
          σ.family.mem_total_of_mem_part hpS, by rwa [← e]⟩
      exact ⟨_, ⟨pS, hpS', (hvalue ⟨pS, τ.family.mem_total_of_mem_part hpS'⟩
        (σ.family.mem_total_of_mem_part hpS)).trans hvS, rfl⟩, hrest⟩
    · rintro ⟨⟨zS, vS⟩, ⟨pS, hpS, hvS, hzS⟩, hrest⟩
      simp only at hvS hzS
      subst hzS
      obtain ⟨hb, h, hχp, hv, β, hβ⟩ := hbase ⟨pS, τ.family.mem_total_of_mem_part hpS⟩ hpS
      have hvS' : value σ ⟨pS, h⟩ = classMk vS u := hv.symm.trans hvS
      obtain ⟨p, hp, he, hz⟩ := (hiff β (z₁, (v, u)) (mem_iInter.1 hzO β) hzi (hc β)).2
        ⟨_, ⟨pS, hβ, hvS', rfl⟩, hrest⟩
      simp only at he hz
      subst hz
      have hpσ := σ.family.mem_total_of_mem_part hp
      have e := (hσ β).colour_eq_of_cone hk (hχ γ) (hlink γ) (hiff β) (p := ⟨p, hpσ⟩)
        (pS := ⟨pS, h⟩) hp hβ he hvS' (mem_iInter.1 hzO β) hzi (hc β) ⟨_, rfl, hrest⟩
      have hkeep := hrest
      obtain ⟨x, -, j, zE, -, r, -, h₁, -⟩ := hkeep
      have h₁' : ((p.1.2, p.2) : (Fin n → ℝ) × _) = (pS.1.2, pS.2) :=
        Prod.ext (congrArg (fun q : Point n a.len ↦ q.1.2) h₁ :) (congrArg Prod.snd h₁ :)
      have hp' : p ∈ τ.family.part γ := (hpart γ _).2
        ⟨(show timeParam p = timeParam pS from h₁') ▸ hb, hpσ, by rwa [e]⟩
      exact ⟨p, hp', (hvalue ⟨p, τ.family.mem_total_of_mem_part hp'⟩ hpσ).trans he, rfl⟩

/-- **Splitting class configurations.** A class configuration split by a locally constant
colouring which respects the linkage is a class configuration. -/
theorem IsClassConfig.splitField (hk : k + 1 ≤ n) (hσ : IsClassConfig σ) {N : ℕ}
    {c : σ.family.total → Fin N} (hc : IsLocallyConstant c)
    (hlink : IsLinkedConst (positionLinkage (classType X P) (k + 1)) σ c) :
    IsClassConfig (Tower.splitField σ c hc) := by
  refine hσ.of_selection hk _ (fun _ h ↦ h) (fun t p ↦ c p = t) (fun t ↦ hc.comp (· = t))
    (fun t p q hs ht hR ↦ by simp only [hlink p q hs ht hR]) (fun t p ↦ ?_)
    fun p _ ↦ (Tower.isPiece_splitField σ c hc).value_eq p.1 p.2
  exact ⟨fun h ↦ ⟨((Tower.splitField σ c hc).family.isBordismFamily t).mem_box p h,
    (Tower.mem_part_splitField σ c hc).1 h⟩, fun h ↦ (Tower.mem_part_splitField σ c hc).2 h.2⟩

variable (X P)

/-- The labels of class configurations respect the linkage. -/
theorem hasLinkedLabels_classConfigSub :
    HasLinkedLabels (positionLinkage (classType X P) (k + 1)) (classConfigSub X P) :=
  fun _ hσ ↦ IsClassConfig.isLinkedConst_part hσ

/-- Class configurations split along linked colourings are class configurations. -/
theorem isSplitClosed_classConfigSub (hk : k + 1 ≤ n) :
    IsSplitClosed (positionLinkage (classType X P) (k + 1)) (classConfigSub X P) :=
  fun _ hσ _ _ hc hlink ↦ IsClassConfig.splitField hk hσ hc hlink

/-- The labels of class configurations without wall respect the linkage. -/
theorem hasLinkedLabels_classLowerSub :
    HasLinkedLabels (positionLinkage (classType X P) (k + 1)) (classLowerSub X P) :=
  HasLinkedLabels.anti (hasLinkedLabels_classConfigSub X P)
    fun _ _ _ (h : (classLowerSub X P).Mem _) ↦ h.1

/-- Class configurations without wall split along linked colourings have no wall. -/
theorem isSplitClosed_classLowerSub (hk : k + 1 ≤ n) :
    IsSplitClosed (positionLinkage (classType X P) (k + 1)) (classLowerSub X P) := by
  refine fun {L d} σ hσ N c hc hlink ↦
    ⟨isSplitClosed_classConfigSub X P hk σ hσ.1 c hc hlink, fun p ↦ ?_⟩
  have hp := Tower.isPiece_splitField
    (σ : StructuredFamily (fieldStructure (classType X P)) _ _ _) c hc
  exact (congrArg (fun v ↦ classCodim v ≤ k) (hp.value_eq p.1 p.2)).mpr (hσ.2 _)

variable {X P} {B : Type} [TopologicalSpace B] (π : C(P, B))
  (hπ : ∀ (g : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) u, π (g • u) = π u)

/-- **Excision over the base.** When the classes over `T` have features to deform them by for the
colours over two open sets, those over the two traces include locally in those over `T`. -/
theorem isLocal_classConfigSub_cover (hk : k + 1 ≤ n) {U V T : Set B} (hU : IsOpen U)
    (hV : IsOpen V)
    (hfeature : ∀ {d : Local.Index n} {l : ℕ} (x : ((fieldBord (classType X P)).obj d) _⦋l⦌),
      (overBase (classPointBase (X := X) π hπ) (classConfigSub X P) T).Mem x →
        HasThinningFeature (baseParts (classPointBase (X := X) π hπ) U V)
          (positionLinkage (classType X P) (k + 1))
          (overBase (classPointBase (X := X) π hπ) (classConfigSub X P) T) x) :
    Local.IsLocal (Local.Sub.homOfLE
      (overBase_cover_le (classPointBase (X := X) π hπ) (classConfigSub X P) U V T)) :=
  isLocal_overBase_cover _ (isClosed_positionLinkage _ _) (isBandedClass_classConfigSub X P)
    (isRestrictionClosed_classConfigSub X P) (hasLinkedLabels_classConfigSub X P)
    (isSplitClosed_classConfigSub X P hk) hU hV hfeature

/-- **Excision over the base without wall.** -/
theorem isLocal_classLowerSub_cover (hk : k + 1 ≤ n) {U V T : Set B} (hU : IsOpen U)
    (hV : IsOpen V)
    (hfeature : ∀ {d : Local.Index n} {l : ℕ} (x : ((fieldBord (classType X P)).obj d) _⦋l⦌),
      (overBase (classPointBase (X := X) π hπ) (classLowerSub X P) T).Mem x →
        HasThinningFeature (baseParts (classPointBase (X := X) π hπ) U V)
          (positionLinkage (classType X P) (k + 1))
          (overBase (classPointBase (X := X) π hπ) (classLowerSub X P) T) x) :
    Local.IsLocal (Local.Sub.homOfLE
      (overBase_cover_le (classPointBase (X := X) π hπ) (classLowerSub X P) U V T)) :=
  isLocal_overBase_cover _ (isClosed_positionLinkage _ _) (isBandedClass_classLowerSub X P)
    (isRestrictionClosed_classLowerSub X P) (hasLinkedLabels_classLowerSub X P)
    (isSplitClosed_classLowerSub X P hk) hU hV hfeature

end CobordismSingularities.Collar
