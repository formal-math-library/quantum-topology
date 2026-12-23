import Canon.CobordismSingularities.Proofs.Excision.BandForget
import Canon.CobordismSingularities.Proofs.Excision.Memberwise
import Canon.CobordismSingularities.Structured.Proofs.Excision.Band

/-!
# The subdiagrams of configurations with bands and of collar families

The recorded products of a band and of a collar family, with their continuity, survive
restrictions of families part by part.  So configurations with a band and configurations with
products recorded at every radial, the latter also without deepest stratum, are subdiagrams.

## Main definitions

* `CobordismSingularities.Structured.Excision.bandedSub X`, `recordedSub X`: the conditions.
* `CobordismSingularities.Structured.Excision.bandSub X`: the configurations with a band.
* `CobordismSingularities.Structured.Excision.collarSub X`, `collarLowerSub X`: collar families.
* `CobordismSingularities.Structured.Excision.collarToConfig X`, `collarToConfigLower X`: the
  forgetting maps.

## Main results

* `CobordismSingularities.Structured.Excision.IsCollared.of_restriction`.
-/

open CategoryTheory Set Canon Canon.Bordism
open CobordismLow.Opens (fieldBord value mapValue fieldBord_map_apply)
open CobordismSingularities.Excision (anyWeight forgetWeight collarPoint coordPart IsPartRestriction
  isPartRestriction_reindex IsRestrictionClosed)

noncomputable section

namespace CobordismSingularities.Structured.Excision

open CobordismLow

variable {n k : ℕ} {X : ConfigShape n (k + 1)} {m m' : ℕ} {K K' : Fin n → ℕ}
  {a b : SimplexCategory} {c : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)}
  {φ : Fin m → Option (Fin m')}

/-- Restrictions keep recorded products. -/
theorem IsCollared.of_restriction {σ : StructuredFamily (fieldStructure (configType X)) m K a}
    {τ : StructuredFamily (fieldStructure (configType X)) m' K' b} {D E : Set ℝ}
    {δ : σ.family.total → Option (StratumValue X (Fin.last k).succ)}
    {δ' : τ.family.total → Option (StratumValue X (Fin.last k).succ)}
    (h : IsPartRestriction σ τ c φ) (hσ : IsCollared σ D E δ)
    (hδ : ∀ p, δ' p = δ ⟨(p.1.1, c p.1.2), h.mem_total p.2⟩) : IsCollared τ D E δ' := by
  let π : τ.family.total → σ.family.total := fun p ↦ ⟨(p.1.1, c p.1.2), h.mem_total p.2⟩
  have hπ : Continuous π :=
    ((continuous_fst.comp continuous_subtype_val).prodMk
      (c.continuous.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
  have hv : ∀ p, value τ p = value σ (π p) := fun p ↦ h.value_eq p.1 p.2 _
  have hcol : ∀ p q : τ.family.total, collarPoint k q.1 = collarPoint k p.1 →
      collarPoint k (π q).1 = collarPoint k (π p).1 := fun p q e ↦
    congrArg (fun w : Point n b.len ↦ ((w.1, c w.2) : Point n a.len)) e
  refine ⟨fun p hp hr ↦ ?_, fun p q hp hq hr e β' hβ' ↦ ?_, fun q₀ hq₀ ↦ ?_,
    fun p hp ↦ ?_, ?_, fun j ↦ ?_, ?_⟩
  · rw [hv] at hp
    obtain ⟨β, hf, hw, hall, hex⟩ := hσ.product (π p) hp hr
    refine ⟨β, hf, hw, fun q e hq ↦ ?_, fun z hz ↦ ?_⟩
    · rw [hv] at hq ⊢
      obtain ⟨⟨w, hw', j, e', r, hE, pt, r', hover, h₁, h₂⟩, hrec⟩ := hall (π q) (hcol p q e) hq
      obtain rfl := hw'
      refine ⟨⟨_, rfl, j, e', r, hE, pt, r', hover, ?_, h₂⟩, fun hE' ↦ (hδ q).trans (hrec hE')⟩
      exact Prod.ext (Prod.ext (congrArg (fun z : Point n a.len ↦ z.1.1) h₁)
        (congrArg (fun z : Point n b.len ↦ z.1.2) e :))
          (congrArg (fun z : Point n b.len ↦ z.2) e :)
    · obtain ⟨w, rfl, j, e', r, hE, pt, r', hover, h₁, h₂⟩ := hz
      obtain ⟨⟨⟨⟨y, t⟩, s⟩, hmem⟩, hq, hqz⟩ := hex ((z.1.1, c z.1.2), z.2)
        ⟨_, rfl, j, e', r, hE, pt, r', hover,
          Prod.ext (congrArg (fun z : Point n b.len ↦ z.1) h₁ :)
            (congrArg (fun z : Point n b.len ↦ c z.2) h₁ :), h₂⟩
      obtain rfl : t = p.1.1.2 := (congrArg (fun w : Point n a.len ↦ w.1.2) hq :)
      obtain rfl : s = c p.1.2 := (congrArg Prod.snd hq :)
      obtain ⟨β', hβ'⟩ := mem_iUnion.1 p.2
      obtain ⟨hb, β₀, hφ, hβ₀⟩ := (h.part β' p.1).1 hβ'
      have hle : codim (value σ ⟨_, hmem⟩) ≤ k := by
        rw [show value σ ⟨_, hmem⟩ = z.2 from congrArg Prod.snd hqz]
        exact codim_le_of_mem_productSet ⟨_, rfl, j, e', r, hE, pt, r', hover, h₁, h₂⟩
      have hy : ((y, p.1.1.2), p.1.2) ∈ τ.family.part β' := (h.part β' _).2
        ⟨hb, β₀, hφ, hσ.part (π p) ⟨_, hmem⟩ hp hle hr hq β₀ hβ₀⟩
      have hv' := hv ⟨_, τ.family.mem_total_of_mem_part hy⟩
      refine ⟨⟨_, τ.family.mem_total_of_mem_part hy⟩, Prod.ext
        (congrArg (fun w : Point n a.len ↦ w.1) hq :) rfl, Prod.ext (Prod.ext ?_ ?_) ?_⟩
      · refine Eq.trans ?_ (congrArg (fun w : Point n a.len × ConfigValue X ↦ w.1.1) hqz)
        rw [hv']
        rfl
      · exact (congrArg (fun z : Point n b.len ↦ z.2) h₁).symm
      · exact hv'.trans (congrArg Prod.snd hqz)
  · rw [hv] at hp hq
    obtain ⟨hb, β, hφ, hβ⟩ := (h.part β' p.1).1 hβ'
    have et : timeParam q.1 = timeParam p.1 := Prod.ext
      (congrArg (fun w : Point n b.len ↦ w.1.2) e :)
      (congrArg (fun w : Point n b.len ↦ w.2) e :)
    exact (h.part β' q.1).2
      ⟨et.symm ▸ hb, β, hφ, hσ.part (π p) (π q) hp hq hr (hcol p q e) β hβ⟩
  · obtain ⟨O, hO, hqO, ε, hε, hwall⟩ := hσ.wall (q₀.1, c q₀.2) (h.box q₀ hq₀)
    refine ⟨(fun q : (Fin n → ℝ) × Canon.TopologicalSimplex b.len ↦ (q.1, c q.2)) ⁻¹' O,
      hO.preimage (continuous_fst.prodMk (c.continuous.comp continuous_snd)), hqO, ε, hε,
      fun p q hpO hp hr e r hx ↦ ?_⟩
    rw [hv] at hp hx
    exact (hδ p).trans (hwall (π p) (π q) hpO hp hr
      (congrArg (fun w : Point n b.len ↦ ((w.1, c w.2) : Point n a.len)) e) r hx)
  · rw [hv] at hp
    exact (hδ p).trans (hσ.off (π p) hp)
  · let π' : {p // δ' p ≠ none} → {p // δ p ≠ none} := fun p ↦ ⟨π p.1, hδ p.1 ▸ p.2⟩
    have hπ' : Continuous π' := (hπ.comp continuous_subtype_val).subtype_mk _
    refine (hσ.continuous_class.comp hπ').congr fun p ↦ ?_
    simp only [Function.comp_apply, π', hδ]
    rfl
  · exact (hσ.regular_walls j).comap
      (φ := fun x : Point n b.len ↦ ((x.1, c x.2) : Point n a.len))
      (continuous_fst.prodMk (c.continuous.comp continuous_snd))
      fun w ⟨hp, r, hr, hw⟩ ↦ ⟨h.mem_total hp, r, (hδ _).symm.trans hr, hw⟩
  · intro i' q₀ hq₀
    obtain ⟨O, hO, hqO, ε, hε, htr⟩ := hσ.translated i' (q₀.1, c q₀.2) (h.box q₀ hq₀)
    exact ⟨(fun q : (Fin n → ℝ) × Canon.TopologicalSimplex b.len ↦ (q.1, c q.2)) ⁻¹' O,
      hO.preimage (continuous_fst.prodMk (c.continuous.comp continuous_snd)), hqO, ε, hε,
      fun p hp r hr ↦ htr (π p) hp r ((hδ p).symm.trans hr)⟩

/-- Restrictions keep bands. -/
theorem IsBand.of_restriction {σ : StructuredFamily (fieldStructure (bandType X)) m K a}
    {τ : StructuredFamily (fieldStructure (bandType X)) m' K' b}
    (h : IsPartRestriction σ τ c φ) (hσ : IsBand σ) : IsBand τ := by
  have h' : IsPartRestriction (forgetBand σ) (forgetBand τ) c φ :=
    ⟨h.box, h.part, fun p hp hp' ↦ congrArg Prod.fst (h.value_eq p hp hp')⟩
  have hv : ∀ p, value τ p = value σ ⟨(p.1.1, c p.1.2), h.mem_total p.2⟩ :=
    fun p ↦ h.value_eq p.1 p.2 _
  refine ⟨hσ.collared.of_restriction h' fun p ↦ ?_, fun p ↦ ?_⟩
  · exact congrArg (fun v : (bandType X).Value ↦ v.2.2.get) (hv p)
  · rw [hv p]
    exact hσ.weight _

/-- Restrictions keep collar families. -/
theorem IsCollarFamily.of_restriction {σ : StructuredFamily (fieldStructure (collarType X)) m K a}
    {τ : StructuredFamily (fieldStructure (collarType X)) m' K' b}
    (h : IsPartRestriction σ τ c φ) (hσ : IsCollarFamily σ) : IsCollarFamily τ := by
  have h' : IsPartRestriction (forgetCollar σ) (forgetCollar τ) c φ :=
    ⟨h.box, h.part, fun p hp hp' ↦ congrArg Prod.fst (h.value_eq p hp hp')⟩
  exact IsCollared.of_restriction h' hσ fun p ↦
    congrArg (fun v : (collarType X).Value ↦ v.2.get) (h.value_eq p.1 p.2 _)

variable (X)

/-- The families with the fixed band. -/
def bandedSub : Local.Sub (fieldBord (bandType X)) :=
  Local.Sub.ofMem (fun {_ _} σ ↦ IsBand (σ : StructuredFamily (fieldStructure (bandType X)) _ _ _))
    (fun f _ h ↦ h.of_restriction (isPartRestriction_reindex _ _ _ f.unop))
    (fun {_ _} f {L} σ h ↦ (fieldBord_map_apply f (L := L) σ).symm ▸
      h.of_restriction (isPartRestriction_reindex _ _ _ (𝟙 _)))

/-- The families with products recorded at every radial. -/
def recordedSub : Local.Sub (fieldBord (collarType X)) :=
  Local.Sub.ofMem
    (fun {_ _} σ ↦ IsCollarFamily (σ : StructuredFamily (fieldStructure (collarType X)) _ _ _))
    (fun f _ h ↦ h.of_restriction (isPartRestriction_reindex _ _ _ f.unop))
    (fun {_ _} f {L} σ h ↦ (fieldBord_map_apply f (L := L) σ).symm ▸
      h.of_restriction (isPartRestriction_reindex _ _ _ (𝟙 _)))

/-- The configurations with the fixed band. -/
def bandSub : Local.Sub (fieldBord (bandType X)) :=
  Local.Sub.inter (bandedSub X) (anyWeight (ℝ × TopDatum X) (configSub X))

/-- The configurations with products recorded at every radial. -/
def collarSub : Local.Sub (fieldBord (collarType X)) :=
  Local.Sub.inter (recordedSub X) (anyWeight (TopDatum X) (configSub X))

/-- The collar families without deepest stratum. -/
def collarLowerSub : Local.Sub (fieldBord (collarType X)) :=
  Local.Sub.inter (recordedSub X) (anyWeight (TopDatum X) (lowerSub X))

/-- The collar families without deepest stratum are collar families. -/
theorem collarLowerSub_le_collarSub : collarLowerSub X ≤ collarSub X :=
  fun _ _ _ h ↦ ⟨h.1, h.2.1⟩

/-- The band is kept by restrictions part by part. -/
theorem isRestrictionClosed_bandedSub : IsRestrictionClosed (bandedSub X) :=
  fun _ _ _ _ h hσ ↦ IsBand.of_restriction h hσ

/-- Recorded products are kept by restrictions part by part. -/
theorem isRestrictionClosed_recordedSub : IsRestrictionClosed (recordedSub X) :=
  fun _ _ _ _ h hσ ↦ IsCollarFamily.of_restriction h hσ

/-- The map forgetting what a collar family records. -/
def collarToConfig : (collarSub X).toDiagram ⟶ (configSub X).toDiagram :=
  Local.Sub.lift ((collarSub X).ι ≫ forgetWeight (configType X) (TopDatum X)) _ fun z ↦ z.2.2

/-- The map forgetting what a collar family without deepest stratum records. -/
def collarToConfigLower : (collarLowerSub X).toDiagram ⟶ (lowerSub X).toDiagram :=
  Local.Sub.lift ((collarLowerSub X).ι ≫ forgetWeight (configType X) (TopDatum X)) _
    fun z ↦ z.2.2

/-- Forgetting commutes with the inclusions. -/
theorem collarToConfigLower_homOfLE :
    collarToConfigLower X ≫ Local.Sub.homOfLE (lowerSub_le_configSub X) =
      Local.Sub.homOfLE (collarLowerSub_le_collarSub X) ≫ collarToConfig X :=
  rfl

variable {X}

/-- Members have a band and a configuration under them. -/
theorem mem_bandSub_iff {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    (σ : ((fieldBord (bandType X)).obj d).obj L) : (bandSub X).Mem σ ↔
      IsBand (σ : StructuredFamily (fieldStructure (bandType X)) _ _ _) ∧
        IsConfig (forgetBand (σ : StructuredFamily (fieldStructure (bandType X)) _ _ _)) :=
  Iff.rfl

/-- Members have recorded products and a configuration under them. -/
theorem mem_collarSub_iff {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    (σ : ((fieldBord (collarType X)).obj d).obj L) : (collarSub X).Mem σ ↔
      IsCollarFamily (σ : StructuredFamily (fieldStructure (collarType X)) _ _ _) ∧
        IsConfig (forgetCollar (σ : StructuredFamily (fieldStructure (collarType X)) _ _ _)) :=
  Iff.rfl

end CobordismSingularities.Structured.Excision
