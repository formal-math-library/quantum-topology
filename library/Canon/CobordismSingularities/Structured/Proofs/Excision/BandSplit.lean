import Canon.CobordismSingularities.Proofs.Excision.BandSplit
import Canon.CobordismSingularities.Structured.Proofs.Excision.BandSub
import Canon.CobordismSingularities.Structured.Proofs.Excision.LinkedClasses

/-!
# Splittings of structured configurations with a band

The linkage of structured configurations with a band joins the cone linkage with the linkage of
the band.  It joins no two parts, and a colouring which respects it gives the points over one
point of the collar one colour.  So it splits recorded products into recorded products, and a
configuration with a band into configurations with bands.

## Main definitions

* `CobordismSingularities.Structured.Excision.bandedLinkage X`: the linkage.

## Main results

* `CobordismSingularities.Structured.Excision.isClosed_bandedLinkage`.
* `CobordismSingularities.Structured.Excision.IsCollared.splitField`: splittings keep recorded
  products.
* `CobordismSingularities.Structured.Excision.hasLinkedLabels_bandSub`, `isSplitClosed_bandSub`.
-/

open CategoryTheory Set Canon Canon.Bordism
open CobordismLow.Opens (fieldBord value)
open CobordismSingularities.Excision (coordPart fold collarPoint collarPoint_eq_of_coords
  Linkage IsLinkedConst pointValue bandLinkage isClosed_bandLinkage linkagePreimage
  isClosed_linkagePreimage mem_bandLinkage_of_collarPoint_eq HasLinkedLabels IsSplitClosed
  anyWeight)

noncomputable section

namespace CobordismSingularities.Structured.Excision

open CobordismLow

variable {n k : ℕ} (X : ConfigShape n (k + 1))

/-- The linkage of configurations with a band. -/
def bandedLinkage : Linkage (bandType X) :=
  linkagePreimage Prod.fst (coneLinkage X) ∪ bandLinkage (bandType X) k

/-- The linkage of configurations with a band is closed. -/
theorem isClosed_bandedLinkage : IsClosed (bandedLinkage X) :=
  (isClosed_linkagePreimage (D := bandType X) ⟨Prod.fst, continuous_fst⟩
    (isClosed_coneLinkage X)).union (isClosed_bandLinkage _ _)

variable {X} {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}

/-- **Splittings keep recorded products.** A family split along a colouring which is constant on
the points over one point of the collar keeps its recorded products. -/
theorem IsCollared.splitField {σ : StructuredFamily (fieldStructure (configType X)) m K a}
    {D E : Set ℝ} {δ : σ.family.total → Option (StratumValue X (Fin.last k).succ)}
    (hσ : IsCollared σ D E δ) {N : ℕ} {c : σ.family.total → Fin N}
    (hlink : ∀ p q : σ.family.total, codim (value σ p) ≤ k → codim (value σ q) ≤ k →
      |coordPart n p.1.1.1 0| ∈ D → collarPoint k q.1 = collarPoint k p.1 → c p = c q)
    {τ : StructuredFamily (fieldStructure (configType X)) N K a}
    (hI : τ.family.intervals.box ⊆ σ.family.intervals.box)
    (htot : ∀ p, p ∈ τ.family.total ↔ p ∈ σ.family.total)
    (hpart : ∀ t p, p ∈ τ.family.part t ↔ ∃ h : p ∈ σ.family.total, c ⟨p, h⟩ = t)
    (hvalue : ∀ p : τ.family.total, value τ p = value σ ⟨p.1, (htot p.1).1 p.2⟩) :
    IsCollared τ D E fun p ↦ δ ⟨p.1, (htot p.1).1 p.2⟩ := by
  let π : τ.family.total → σ.family.total := fun p ↦ ⟨p.1, (htot p.1).1 p.2⟩
  have hπ : Continuous π := continuous_subtype_val.subtype_mk _
  have hv : ∀ p, value τ p = value σ (π p) := hvalue
  refine
    { product := fun p hp hr ↦ ?_
      part := fun p q hp hq hr e t ht ↦ ?_
      wall := fun q₀ hq₀ ↦ ?_
      off := fun p hp ↦ ?_
      continuous_class := ?_
      regular_walls := fun j ↦ ?_
      translated := fun i' q₀ hq₀ ↦ ?_ }
  · rw [hv] at hp
    obtain ⟨β, hf, hw, hall, hex⟩ := hσ.product (π p) hp hr
    refine ⟨β, hf, hw, fun q e hq ↦ ?_, fun z hz ↦ ?_⟩
    · rw [hv] at hq ⊢
      exact hall (π q) e hq
    · obtain ⟨q, hq, hqz⟩ := hex z hz
      refine ⟨⟨q.1, (htot _).2 q.2⟩, hq, ?_⟩
      rw [hv]
      exact hqz
  · rw [hv] at hp hq
    obtain ⟨h, rfl⟩ := (hpart t p.1).1 ht
    exact (hpart _ q.1).2 ⟨(π q).2, (hlink (π p) (π q) hp hq hr e).symm⟩
  · obtain ⟨O, hO, hq, ε, hε, h⟩ := hσ.wall q₀ (hI hq₀)
    refine ⟨O, hO, hq, ε, hε, fun p q hpO hp hr e r hx ↦ ?_⟩
    rw [hv] at hp hx
    exact h (π p) (π q) hpO hp hr e r hx
  · rw [hv] at hp
    exact hσ.off (π p) hp
  · let π' : {p // δ (π p) ≠ none} → {p // δ p ≠ none} := fun p ↦ ⟨π p.1, p.2⟩
    have hπ' : Continuous π' := (hπ.comp continuous_subtype_val).subtype_mk _
    exact hσ.continuous_class.comp hπ'
  · refine (congrArg IsRegularWalls (Set.ext fun w ↦ ?_)).mpr (hσ.regular_walls j)
    exact ⟨fun ⟨h, r, hr⟩ ↦ ⟨(htot _).1 h, r, hr⟩, fun ⟨h, r, hr⟩ ↦ ⟨(htot _).2 h, r, hr⟩⟩
  · obtain ⟨O, hO, hq, ε, hε, h⟩ := hσ.translated i' q₀ (hI hq₀)
    exact ⟨O, hO, hq, ε, hε, fun p hp r hr ↦ h (π p) hp r hr⟩

/-- Colourings which respect the linkage of the band split families with bands into such
families. -/
theorem IsBand.splitField {σ : StructuredFamily (fieldStructure (bandType X)) m K a}
    (hσ : IsBand σ) {N : ℕ} {c : σ.family.total → Fin N} (hc : IsLocallyConstant c)
    (hlink : IsLinkedConst (bandLinkage (bandType X) k) σ c) :
    IsBand (Tower.splitField σ c hc) := by
  have hv : ∀ p, value (Tower.splitField σ c hc) p =
      value σ ⟨p.1, (Tower.mem_total_splitField σ c hc).1 p.2⟩ :=
    fun p ↦ (Tower.isPiece_splitField σ c hc).value_eq p.1 p.2
  refine ⟨?_, fun p ↦ ?_⟩
  · have h := hσ.collared.splitField (c := c)
      (fun p q _ _ hr e ↦ hlink p q (congrArg Prod.snd e).symm
        (congrArg (fun z : Point n _ ↦ z.1.2) e).symm
        (mem_bandLinkage_of_collarPoint_eq (p := p.1) (q := q.1) hr e))
      (τ := forgetBand (Tower.splitField σ c hc)) (fun _ h ↦ h)
      (fun _ ↦ Tower.mem_total_splitField σ c hc) (fun t p ↦ Tower.mem_part_splitField σ c hc)
      fun p ↦ congrArg Prod.fst (hv p)
    refine (congrArg (IsCollared _ _ _) (funext fun p ↦ ?_)).mp h
    exact (congrArg (fun v : (bandType X).Value ↦ v.2.2.get) (hv p)).symm
  · rw [hv p]
    exact hσ.weight _

/-- **Parts respect recorded products.** Points with equal absolute top radial in `D` and equal
coordinates of the deepest stratum lie in the same part. -/
theorem IsCollared.mem_part_of_coords {σ : StructuredFamily (fieldStructure (configType X)) m K a}
    {D E : Set ℝ} {δ : σ.family.total → Option (StratumValue X (Fin.last k).succ)}
    (hσ : IsCollared σ D E δ) (hc : IsConfig σ) {p q : σ.family.total} (hs : p.1.2 = q.1.2)
    (ht : p.1.1.2 = q.1.1.2) (h₀ : |coordPart n p.1.1.1 0| = |coordPart n q.1.1.1 0|)
    (hD : |coordPart n p.1.1.1 0| ∈ D)
    (hbody : ∀ r, Generic.InLevel (k + 1) (k + 1) r →
      coordPart n p.1.1.1 r = coordPart n q.1.1.1 r)
    {β : Fin m} (hp : p.1 ∈ σ.family.part β) : q.1 ∈ σ.family.part β := by
  obtain ⟨γ, hγ⟩ := mem_iUnion.1 q.2
  -- the top radial vanishes on the deepest stratum
  have htop : ∀ (u : σ.family.total) (δ : Fin m), u.1 ∈ σ.family.part δ →
      k < codim (value σ u) → coordPart n u.1.1.1 0 = 0 := fun u δ hu hk ↦
    (hc δ).support u hu 0 fun hmem ↦ by
      rcases hmem with h | ⟨h, -⟩ <;> omega
  -- a point with vanishing top radial is linked with the point of the deepest stratum below it
  have hcone : ∀ (u v : σ.family.total) (δ ε : Fin m), u.1 ∈ σ.family.part δ →
      v.1 ∈ σ.family.part ε → k < codim (value σ v) → coordPart n u.1.1.1 0 = 0 →
      (∀ r, Generic.InLevel (k + 1) (k + 1) r → coordPart n u.1.1.1 r = coordPart n v.1.1.1 r) →
      (pointValue σ u, pointValue σ v) ∈ coneLinkage X :=
    fun u v δ ε hu hv hk h0 hb ↦ by
      refine ⟨(value σ u).1, Fin.last (k + 1), Fin.le_last _,
        ((hc δ).standIn u hu).tag, ?_, fun _ ↦ ?_, fun r hmem ↦ ?_⟩
      · refine ((hc ε).standIn v hv).tag.trans ?_
        have hle : codim (value σ v) ≤ k + 1 := Nat.lt_succ_iff.1 (Fin.isLt _)
        show ((codim (value σ v) : ℕ) : ℝ) = ((Fin.last (k + 1) : ℕ) : ℝ)
        rw [show codim (value σ v) = k + 1 by omega, Fin.val_last]
      · show coordPart n u.1.1.1 (k + 1 - (Fin.last (k + 1) : ℕ)) = 0
        rwa [Fin.val_last, Nat.sub_self]
      · simp only [Fin.val_last, Nat.sub_self] at hmem ⊢
        rcases hmem with h | h
        · omega
        · simpa [fold, pointValue] using hb r (Or.inr h)
  rcases lt_or_ge k (codim (value σ q)) with hkq | hkq
  · exact hc.mem_part_of_linked hs ht (hcone p q β γ hp hγ hkq
      (abs_eq_zero.1 (by rw [h₀, htop q γ hγ hkq, abs_zero])) hbody) hp
  rcases lt_or_ge k (codim (value σ p)) with hkp | hkp
  · have hpγ : p.1 ∈ σ.family.part γ := hc.mem_part_of_linked hs.symm ht.symm
      (hcone q p γ β hγ hp hkp (abs_eq_zero.1 (by rw [← h₀, htop p β hp hkp, abs_zero]))
        fun r hr ↦ (hbody r hr).symm) hγ
    obtain rfl : β = γ := by
      by_contra hne
      exact Set.disjoint_left.1 (σ.family.disjoint hne) hp hpγ
    exact hγ
  exact hσ.part p q hkp hkq hD (collarPoint_eq_of_coords (Prod.ext ht hs) h₀ hbody).symm β hp

/-- **Parts respect the linkage.** Two linked points of a configuration with the band lie in the
same part. -/
theorem IsBand.mem_part_of_linked {σ : StructuredFamily (fieldStructure (bandType X)) m K a}
    (hσ : IsBand σ) (hc : IsConfig (forgetBand σ)) {p q : σ.family.total} (hs : p.1.2 = q.1.2)
    (hR : (pointValue σ p, pointValue σ q) ∈ bandLinkage (bandType X) k) {β : Fin m}
    (hp : p.1 ∈ σ.family.part β) : q.1 ∈ σ.family.part β := by
  obtain ⟨ht, h₀, hle, hbody⟩ := hR
  exact hσ.collared.mem_part_of_coords hc hs ht ((sq_eq_sq_iff_abs_eq_abs _ _).1 h₀)
    ((sq_le_one_iff_abs_le_one _).1 hle) hbody hp

/-- The labels of a configuration with the band respect the linkage. -/
theorem IsBand.isLinkedConst_part {σ : StructuredFamily (fieldStructure (bandType X)) m K a}
    (hσ : IsBand σ) (hc : IsConfig (forgetBand σ)) :
    IsLinkedConst (bandLinkage (bandType X) k) σ (Tower.labelAt σ.family) := fun p _ hs _ hR ↦
  (Tower.labelAt_eq (hσ.mem_part_of_linked hc hs hR (Tower.mem_part_labelAt σ.family p))).symm

variable (X)

/-- The parts of configurations with a band respect their linkage. -/
theorem hasLinkedLabels_bandSub : HasLinkedLabels (bandedLinkage X) (bandSub X) :=
  HasLinkedLabels.union
    (HasLinkedLabels.anti (Z := anyWeight (ℝ × TopDatum X) (configSub X)) (Z' := bandSub X)
      (HasLinkedLabels.valuePreimage (hasLinkedLabels_configSub X)) fun {_ _ _} h ↦ h.2)
    fun σ hσ ↦ ((mem_bandSub_iff σ).1 hσ).1.isLinkedConst_part ((mem_bandSub_iff σ).1 hσ).2

/-- Configurations with a band split along linked colourings are configurations with a band. -/
theorem isSplitClosed_bandSub (hk : k + 1 ≤ n) :
    IsSplitClosed (bandedLinkage X) (bandSub X) :=
  fun σ hσ _ c hc hlink ↦
    ⟨((mem_bandSub_iff σ).1 hσ).1.splitField hc (hlink.mono subset_union_right),
      IsSplitClosed.mono (Z := anyWeight (ℝ × TopDatum X) (configSub X))
        (IsSplitClosed.valuePreimage (isSplitClosed_configSub X hk)) subset_union_left σ hσ.2 c hc
        hlink⟩

end CobordismSingularities.Structured.Excision
