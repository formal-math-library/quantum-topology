import Canon.CobordismSingularities.Structured.Proofs.Collar.LinkedSplit
import Canon.CobordismSingularities.Structured.Proofs.Excision.AllowedClasses
import Canon.CobordismSingularities.Structured.Proofs.Excision.BandKan
import Canon.CobordismSingularities.Structured.Proofs.Excision.BandSplit

/-!
# Splitting collar families over the empty and the non-empty links

Let the links over the frames of a clopen part `B₁` of the base contain all non-empty ones.  Then
the points below the deepest stratum lie over `B₁`, so whether a point of the deepest stratum lies
over it decides the side of a collar family: its points linked by a cone or over one point of the
collar are on one side, and the collar families are locally the disjoint union of the two sides.

## Main definitions

* `CobordismSingularities.Collar.collarLinkage X`: the linkage of collar families.
* `CobordismSingularities.Collar.topSide π B₁`: the values on the side of `B₁`.

## Main results

* `CobordismSingularities.Collar.isLocal_sigmaDesc_collarSub`, `isLocal_sigmaDesc_collarLowerSub`:
  the splitting.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow.Opens (fieldBord value valueSub)
open CobordismSingularities.Excision (coordPart fold collarPoint_eq_of_coords pointValue Linkage
  linkagePreimage IsLinkedConst HasLinkedLabels IsSplitClosed IsExcisionClass anyWeight)
open CobordismSingularities.Structured.Excision (ConfigShape ConfigValue StratumRep mkValue codim
  coneLinkage collarType collarSub collarLowerSub recordedSub configSub lowerSub TopDatum
  forgetCollar IsConfig IsCollarFamily mem_collarSub_iff)

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k : ℕ}

/-- Points at one time over one point of the collar, or linked by a cone. -/
def collarLinkage (X : ConfigShape n (k + 1)) : Linkage (collarType X) :=
  linkagePreimage Prod.fst (coneLinkage X) ∪
    {w | w.1.1.2 = w.2.1.2 ∧ |coordPart n w.1.1.1 0| = |coordPart n w.2.1.1 0| ∧
      ∀ p, Generic.InLevel (k + 1) (k + 1) p → coordPart n w.1.1.1 p = coordPart n w.2.1.1 p}

variable {X : ConfigShape n (k + 1)} {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}
  {σ : StructuredFamily (fieldStructure (collarType X)) m K a}

/-- The parts of a collar family respect its linkage. -/
theorem isLinkedConst_part_collar (hr : IsCollarFamily σ) (hc : IsConfig (forgetCollar σ)) :
    IsLinkedConst (collarLinkage X) σ (Tower.labelAt σ.family) := by
  refine fun p q hs ht hR ↦ (Tower.labelAt_eq ?_).symm
  have hp := Tower.mem_part_labelAt σ.family p
  rcases hR with hR | ⟨-, h₀, hb⟩
  · exact hc.mem_part_of_linked (p := p) (q := q) hs ht hR hp
  · exact Structured.Excision.IsCollared.mem_part_of_coords hr hc (p := p) (q := q) hs ht h₀
      (mem_univ _) hb hp

/-- A collar family split along a colouring which respects its linkage is a collar family. -/
theorem isCollarFamily_splitField (hr : IsCollarFamily σ) {N : ℕ} {c : σ.family.total → Fin N}
    (hc : IsLocallyConstant c) (hlink : IsLinkedConst (collarLinkage X) σ c) :
    IsCollarFamily (Tower.splitField σ c hc) := by
  have hv : ∀ p, value (Tower.splitField σ c hc) p =
      value σ ⟨p.1, (Tower.mem_total_splitField σ c hc).1 p.2⟩ :=
    fun p ↦ (Tower.isPiece_splitField σ c hc).value_eq p.1 p.2
  have h := Structured.Excision.IsCollared.splitField hr (c := c)
    (fun p q hp hq _ e ↦ hlink p q (congrArg Prod.snd e).symm
      (congrArg (fun z : Point n _ ↦ z.1.2) e).symm (Or.inr ⟨
        (congrArg (fun z : Point n _ ↦ z.1.2) e).symm,
        (Excision.coords_eq_of_collarPoint_eq e.symm).1,
        (Excision.coords_eq_of_collarPoint_eq e.symm).2⟩))
    (τ := forgetCollar (Tower.splitField σ c hc)) (fun _ h ↦ h)
    (fun _ ↦ Tower.mem_total_splitField σ c hc) (fun t p ↦ Tower.mem_part_splitField σ c hc)
    fun p ↦ congrArg Prod.fst (hv p)
  refine (congrArg (Structured.Excision.IsCollared _ _ _) (funext fun p ↦ ?_)).mp h
  exact (congrArg (fun v : (collarType X).Value ↦ v.2.get) (hv p)).symm

variable (X)

/-- The labels of collar families respect their linkage. -/
theorem hasLinkedLabels_collarSub : HasLinkedLabels (collarLinkage X) (collarSub X) :=
  fun σ hσ ↦ isLinkedConst_part_collar ((mem_collarSub_iff σ).1 hσ).1 ((mem_collarSub_iff σ).1 hσ).2

/-- Collar families split along linked colourings are collar families. -/
theorem isSplitClosed_collarSub (hk : k + 1 ≤ n) :
    IsSplitClosed (collarLinkage X) (collarSub X) :=
  fun σ hσ _ c hc hlink ↦
    ⟨isCollarFamily_splitField ((mem_collarSub_iff σ).1 hσ).1 hc hlink,
      IsSplitClosed.mono (Z := anyWeight (TopDatum X) (configSub X))
        (IsSplitClosed.valuePreimage (Structured.Excision.isSplitClosed_configSub X hk))
        subset_union_left σ hσ.2 c hc hlink⟩

/-- Split collar families without deepest stratum have none. -/
theorem isSplitClosed_collarLowerSub (hk : k + 1 ≤ n) :
    IsSplitClosed (collarLinkage X) (collarLowerSub X) := by
  intro L d σ hσ N c hc hlink
  obtain ⟨h₁, h₂⟩ := isSplitClosed_collarSub X hk σ
    (Structured.Excision.collarLowerSub_le_collarSub X σ hσ) c hc hlink
  refine ⟨h₁, h₂, fun p ↦ ?_⟩
  let σ' : StructuredFamily (fieldStructure (collarType X)) _ _ _ := σ
  exact (congrArg (fun v : (collarType X).Value ↦ codim v.1)
    ((Tower.isPiece_splitField σ' c hc).value_eq p.1 p.2)).trans_le (hσ.2.2 _)

/-- A family without points is a configuration. -/
theorem isConfig_of_isEmpty {σ : StructuredFamily (fieldStructure
    (Structured.Excision.configType X)) m K a} (h : IsEmpty σ.family.total) : IsConfig σ :=
  fun β ↦
  { standIn := fun p ↦ h.elim p
    invariant := fun p ↦ h.elim p
    support := fun p ↦ h.elim p
    frame := fun p ↦ h.elim p
    walls := fun p ↦ h.elim p
    regular_walls := fun i j ↦ by
      have e : Structured.Excision.wallGraph σ β i j = ∅ := eq_empty_of_forall_notMem
        fun w ⟨hp, _⟩ ↦ h.elim ⟨_, σ.family.mem_total_of_mem_part hp⟩
      rw [e]
      exact ⟨⟨fun _ ↦ (0, 0), continuousOn_const, fun _ h ↦ h.elim⟩, fun _ h ↦ h.elim⟩
    translated := fun i i' q₀ _ ↦
      ⟨univ, isOpen_univ, trivial, 1, one_pos, fun p ↦ h.elim p⟩
    collar := fun i q₀ _ ↦ by
      refine ⟨univ, isOpen_univ, trivial, 1, one_pos, fun z _ _ _ ↦ ?_⟩
      constructor
      · rintro ⟨p, hp, -⟩
        exact (h.false ⟨p, σ.family.mem_total_of_mem_part hp⟩).elim
      · rintro ⟨w, ⟨zS, ⟨p, hp, -⟩, -⟩, -⟩
        exact (h.false ⟨p, σ.family.mem_total_of_mem_part hp⟩).elim }

/-- Families without points are collar families without deepest stratum. -/
theorem valueSub_false_le_collarLowerSub :
    (valueSub (collarType X) fun _ ↦ False) ≤ collarLowerSub X := by
  intro d L z hz
  let z' : StructuredFamily (fieldStructure (collarType X)) _ _ _ := z
  have h : IsEmpty z'.family.total := ⟨fun p ↦ hz p⟩
  refine ⟨⟨fun p ↦ h.elim p, fun p ↦ h.elim p,
    fun q₀ _ ↦ ⟨univ, isOpen_univ, trivial, 1, one_pos, fun p ↦ h.elim p⟩, fun p ↦ h.elim p,
    continuous_iff_continuousAt.2 fun p ↦ h.elim p.1, fun j ↦ ?_,
    fun i' q₀ _ ↦ ⟨univ, isOpen_univ, trivial, 1, one_pos, fun p ↦ h.elim p⟩⟩,
    isConfig_of_isEmpty X ⟨fun p ↦ hz p⟩, fun p ↦ (hz p).elim⟩
  exact ⟨⟨fun _ ↦ (0, 0), continuousOn_const, fun _ ⟨hp, _⟩ ↦ (hz ⟨_, hp⟩).elim⟩,
    fun _ ⟨hp, _⟩ ↦ (hz ⟨_, hp⟩).elim⟩

variable {X} {B : Type} (π : X.Frame (Fin.last k).succ → B) (B₁ : Set B)

/-- The values on the side of `B₁`: all those below the deepest stratum, and those on it over
`B₁`. -/
def topSide : Set (collarType X).Value :=
  {v | ∀ r : StratumRep X (Fin.last k).succ, v.1 = mkValue (Fin.last k).succ r → π r.frame ∈ B₁}

variable {π B₁} [TopologicalSpace B]
  (hπ : ∀ (g : Matrix.orthogonalGroup (Fin (n - (Fin.last k).succ)) ℝ) f, π (g • f) = π f)

include hπ in
/-- The sides are clopen. -/
theorem isClopen_topSide (hc : Continuous π) (hB : IsClopen B₁) : IsClopen (topSide π B₁) := by
  let A : Set (ConfigValue X) :=
    {v | ∀ r : StratumRep X (Fin.last k).succ, v = mkValue (Fin.last k).succ r → π r.frame ∈ B₁}
  suffices hA : IsClopen A from hA.preimage continuous_fst
  have h : ∀ i, IsClopen
      ((Sigma.mk i : Structured.Excision.StratumValue X i → ConfigValue X) ⁻¹' A) := by
    intro i
    by_cases hi : i = (Fin.last k).succ
    · subst hi
      have e : mkValue (X := X) (Fin.last k).succ ⁻¹' A =
          (fun r : StratumRep X (Fin.last k).succ ↦ π r.frame) ⁻¹' B₁ := Set.ext fun r ↦
        ⟨fun h ↦ h r rfl, fun h r' e ↦ by
          obtain ⟨g, hg⟩ := Structured.Excision.mkValue_eq_iff.1 e
          have h' : π r.frame ∈ B₁ := h
          rw [← hg, Structured.Excision.Rep.smul_frame, hπ] at h'
          exact h'⟩
      have hcl : IsClopen ((fun r : StratumRep X (Fin.last k).succ ↦ π r.frame) ⁻¹' B₁) :=
        hB.preimage (hc.comp (Structured.Excision.Rep.continuous_iff.1
          (continuous_id (X := StratumRep X (Fin.last k).succ))).1)
      exact isQuotientMap_quotient_mk'.isClopen_preimage.1 ((congrArg IsClopen e).mpr hcl)
    · have e : Sigma.mk i ⁻¹' A = univ := eq_univ_of_forall fun q r h ↦
        absurd (congrArg Sigma.fst h) hi
      rw [e]
      exact isClopen_univ
  exact ⟨isClosed_sigma_iff.2 fun i ↦ (h i).1, isOpen_sigma_iff.2 fun i ↦ (h i).2⟩

omit [TopologicalSpace B] in
/-- A value below the deepest stratum is on the side of `B₁`. -/
theorem mem_topSide_of_codim_le {v : (collarType X).Value} (h : codim v.1 ≤ k) :
    v ∈ topSide π B₁ := fun r e ↦ by
  rw [e] at h
  exact absurd (show k + 1 ≤ k from h) (Nat.not_succ_le_self k)

variable (hne : ∀ f, (∃ j, (X.link (Fin.last k) f j).Nonempty) → π f ∈ B₁)

include hπ hne in
omit [TopologicalSpace B] in
/-- A point of the deepest stratum over a point of a wall lies over a non-empty link. -/
theorem mem_topSide_of_wall (hc : IsConfig (forgetCollar σ)) {p q : σ.family.total}
    (hs : p.1.2 = q.1.2) (ht : p.1.1.2 = q.1.1.2) (hp : codim (value σ p).1 ≤ k)
    (hq : k < codim (value σ q).1) (h₀ : coordPart n p.1.1.1 0 = 0)
    (hb : ∀ r, Generic.InLevel (k + 1) (k + 1) r → coordPart n p.1.1.1 r = coordPart n q.1.1.1 r) :
    value σ q ∈ topSide π B₁ := by
  obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
  obtain ⟨γ, hγ⟩ := mem_iUnion.1 q.2
  obtain ⟨p', R, hp', hR, hlink, hs', ht', hfold⟩ := (hc β).exists_below (p := p) hβ
    (i := Fin.last k) (by rw [Fin.val_last]; exact hp)
    (by rw [show radialCoord (k + 1) (Fin.last k : Fin (k + 1)) = 0 by simp [radialCoord]]
        exact h₀)
  have hcq : codim (value σ q).1 = k + 1 :=
    le_antisymm (Structured.Excision.codim_le _) hq
  have hcp' : codim (value (forgetCollar σ) p') = k + 1 := by
    rw [hR]
    rfl
  have hfold' : Structured.Excision.foldedCoord q.1.1.1 (value (forgetCollar σ) p') =
      Structured.Excision.foldedCoord p'.1.1.1 (value (forgetCollar σ) p') := by
    funext r
    simp only [Structured.Excision.foldedCoord, hcp']
    by_cases hr : r ∈ stratumCoords (k + 1) (k + 1)
    · have e := hfold r (by simpa using hr)
      rw [Fin.val_last] at e
      refine (Eq.trans ?_ e.symm)
      have hr' : Generic.InLevel (k + 1) (k + 1) r := by
        rcases hr with hr | hr
        · omega
        · exact Or.inr hr
      simp [fold, hb r hr']
    · have h₁ := (hc β).support p' hp' r (by rwa [hcp'])
      have h₂ := (hc γ).support q hγ r (by rwa [show codim (value (forgetCollar σ) q) = k + 1
        from hcq])
      simp [fold, h₁, h₂]
  obtain ⟨hmem, hv⟩ := (hc β).invariant p' hp' q.1.1.1
    (by
      exact ((show codim (value (forgetCollar σ) q) = codim (value (forgetCollar σ) p') from
        Eq.trans hcq hcp'.symm) ▸ (hc γ).standIn q hγ)) hfold'
  have e : ((q.1.1.1, p'.1.1.2), p'.1.2) = q.1 :=
    Prod.ext (Prod.ext rfl (ht'.trans ht)) (hs'.trans hs)
  have hvq : (value σ q).1 = mkValue (Fin.last k).succ R :=
    ((congrArg (value (forgetCollar σ)) (Subtype.ext e.symm)).trans hv).trans hR
  intro r hr
  obtain ⟨g, hg⟩ := Structured.Excision.mkValue_eq_iff.1 (hr.symm.trans hvq)
  rw [← hg, Structured.Excision.Rep.smul_frame, hπ]
  exact hne _ hlink

include hπ hne in
omit [TopologicalSpace B] in
/-- **Linked points are on one side.** -/
theorem topSide_iff_of_linked (hc : IsConfig (forgetCollar σ)) {p q : σ.family.total}
    (hs : p.1.2 = q.1.2) (ht : p.1.1.2 = q.1.1.2)
    (hR : (pointValue σ p, pointValue σ q) ∈ collarLinkage X) :
    value σ p ∈ topSide π B₁ ↔ value σ q ∈ topSide π B₁ := by
  have hrad : ∀ (u : σ.family.total), k < codim (value σ u).1 → coordPart n u.1.1.1 0 = 0 := by
    intro u hu
    obtain ⟨δ, hδ⟩ := mem_iUnion.1 u.2
    refine (hc δ).support u hδ 0 fun hmem ↦ ?_
    have : codim (value (forgetCollar σ) u) = codim (value σ u).1 := rfl
    rcases hmem with h | ⟨h, -⟩ <;> omega
  -- the radial and the coordinates of the deepest stratum, unless both points are below it
  have key : (codim (value σ p).1 ≤ k ∧ codim (value σ q).1 ≤ k) ∨
      |coordPart n p.1.1.1 0| = |coordPart n q.1.1.1 0| ∧
        ∀ r, Generic.InLevel (k + 1) (k + 1) r →
          coordPart n p.1.1.1 r = coordPart n q.1.1.1 r := by
    rcases hR with hR | ⟨-, h₀, hb⟩
    · obtain ⟨j, i, hji, hpj, hqi, hwall, hcoord⟩ := hR
      obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
      obtain ⟨γ, hγ⟩ := mem_iUnion.1 q.2
      have hcp : codim (value σ p).1 = j := (hc β).tag (p := p) hβ hpj
      have hcq : codim (value σ q).1 = i := (hc γ).tag (p := q) hγ hqi
      have hji' : (j : ℕ) ≤ i := hji
      rcases lt_or_ge k (i : ℕ) with hi | hi
      · refine Or.inr ⟨?_, fun r hr ↦ ?_⟩
        · have hi' : (i : ℕ) = k + 1 := by have := i.isLt; omega
          rcases hji'.eq_or_lt with e | hlt
          · rw [hrad p (by omega), hrad q (by omega)]
          · have h := hwall hlt
            rw [hi', Nat.sub_self] at h
            rw [hrad q (by omega)]
            exact congrArg _ h
        · have hi' : (i : ℕ) = k + 1 := by have := i.isLt; omega
          have hr' : r ∈ stratumCoords (k + 1) (i : ℕ) := by
            rw [hi']
            rcases hr with hr | hr
            · omega
            · exact Or.inr hr
          simpa [fold, hi', pointValue] using hcoord r hr'
      · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr ⟨h₀, hb⟩
  rcases key with ⟨hp, hq⟩ | ⟨h₀, hb⟩
  · exact iff_of_true (mem_topSide_of_codim_le hp) (mem_topSide_of_codim_le hq)
  rcases le_or_gt (codim (value σ p).1) k with hp | hp <;>
    rcases le_or_gt (codim (value σ q).1) k with hq | hq
  · exact iff_of_true (mem_topSide_of_codim_le hp) (mem_topSide_of_codim_le hq)
  · exact iff_of_true (mem_topSide_of_codim_le hp) (mem_topSide_of_wall hπ hne hc hs ht hp hq
      (abs_eq_zero.1 (by rw [h₀, hrad q hq, abs_zero])) hb)
  · exact iff_of_true (mem_topSide_of_wall hπ hne hc hs.symm ht.symm hq hp
      (abs_eq_zero.1 (by rw [← h₀, hrad p hp, abs_zero])) fun r hr ↦ (hb r hr).symm)
      (mem_topSide_of_codim_le hq)
  · obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
    obtain ⟨γ, hγ⟩ := mem_iUnion.1 q.2
    have hcp : codim (value (forgetCollar σ) p) = k + 1 :=
      le_antisymm (Structured.Excision.codim_le _) hp
    have hcq : codim (value (forgetCollar σ) q) = k + 1 :=
      le_antisymm (Structured.Excision.codim_le _) hq
    obtain ⟨hmem, hv⟩ := (hc β).invariant p hβ q.1.1.1
      (by
        exact (hcq.trans hcp.symm) ▸ (hc γ).standIn q hγ)
      (by
        funext r
        simp only [Structured.Excision.foldedCoord, hcp]
        by_cases hr : r ∈ stratumCoords (k + 1) (k + 1)
        · have hr' : Generic.InLevel (k + 1) (k + 1) r := by
            rcases hr with hr | hr
            · omega
            · exact Or.inr hr
          simp [fold, hb r hr']
        · simp [fold, (hc β).support p hβ r (by rwa [hcp]),
            (hc γ).support q hγ r (by rwa [hcq])])
    have e : ((q.1.1.1, p.1.1.2), p.1.2) = q.1 := Prod.ext (Prod.ext rfl ht) hs
    have hvq : (value σ q).1 = (value σ p).1 :=
      (congrArg (value (forgetCollar σ)) (Subtype.ext e.symm)).trans hv
    simp only [topSide, Set.mem_ofPred_eq, hvq]

variable (hc : Continuous π) (hB : IsClopen B₁)

include hπ hne hc hB in
/-- **Splitting.** The collar families are locally the disjoint union of the two sides. -/
theorem isLocal_sigmaDesc_collarSub (hk : k + 1 ≤ n) (hZ : IsExcisionClass (collarSub X)) :
    Local.IsLocal (Local.sigmaDesc fun b ↦
      Local.Sub.homOfLE (clopenPart_le (collarSub X) (topSide π B₁) b)) :=
  isLocal_sigmaDesc_clopenPart
    (fun _ _ z h ↦ Structured.Excision.collarLowerSub_le_collarSub X z
      (valueSub_false_le_collarLowerSub X z h))
    (isClopen_topSide hπ hc hB) (hasLinkedLabels_collarSub X)
    (fun σ hσ _ _ hs ht hR ↦ topSide_iff_of_linked hπ hne ((mem_collarSub_iff σ).1 hσ).2 hs ht hR)
    (fun _ _ _ x hx h ↦ isSplitClosed_collarSub X hk x.fam hx x.colour x.isColouring.1 h)
    hZ.pull hZ.local_parameter

include hπ hne hc hB in
/-- **Splitting** of the collar families without deepest stratum. -/
theorem isLocal_sigmaDesc_collarLowerSub (hk : k + 1 ≤ n)
    (hZ : IsExcisionClass (collarLowerSub X)) :
    Local.IsLocal (Local.sigmaDesc fun b ↦
      Local.Sub.homOfLE (clopenPart_le (collarLowerSub X) (topSide π B₁) b)) :=
  isLocal_sigmaDesc_clopenPart (valueSub_false_le_collarLowerSub X)
    (isClopen_topSide hπ hc hB)
    (HasLinkedLabels.anti (hasLinkedLabels_collarSub X)
      (Structured.Excision.collarLowerSub_le_collarSub X))
    (fun σ hσ _ _ hs ht hR ↦ topSide_iff_of_linked hπ hne ((mem_collarSub_iff σ).1
      (Structured.Excision.collarLowerSub_le_collarSub X σ hσ)).2 hs ht hR)
    (fun _ _ _ x hx h ↦ isSplitClosed_collarLowerSub X hk x.fam hx x.colour x.isColouring.1 h)
    hZ.pull hZ.local_parameter

end CobordismSingularities.Collar

end
