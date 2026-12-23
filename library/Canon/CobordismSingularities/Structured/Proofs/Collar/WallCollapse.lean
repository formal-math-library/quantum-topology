import Canon.CobordismLow.Structured.Proofs.Coproduct.ColourLocal
import Canon.CobordismSingularities.Proofs.Excision.Theorem
import Canon.CobordismSingularities.Structured.Proofs.Collar.TopStratum

/-!
# Forgetting the strata below the greatest codimension of configurations

The stratum of greatest codimension of a configuration is a configuration for empty links, all
whose points are on this stratum: keeping the points of this codimension is a map of diagrams.  It
takes the configurations without top stratum to those without points.

## Main definitions

* `CobordismSingularities.Collar.configWallSub X`, `configEmptySub X`: only top stratum, none.
* `CobordismSingularities.Collar.configCollapse X`, `configCollapseLower X`: keeping it.

## Main results

* `CobordismSingularities.Collar.mem_part_keepTop`, `value_keepTop`: what is kept.
* `CobordismSingularities.Collar.configCollapse_lower`: the square commutes.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon.Bordism
open CobordismLow.Opens (fieldBord value valueSub)
open CobordismSingularities.Excision
open scoped Topology

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k : ℕ} {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}

/-- The points of one colour that are kept. -/
theorem mem_part_keep {D : FieldType n} {c : ℕ} (χ : Coproduct.Colouring D c) (t : Fin c)
    (σ : StructuredFamily (fieldStructure D) m K a) (γ : Fin m) (p : Point n a.len) :
    p ∈ (χ.relabel σ (Coproduct.Colouring.keepLabel t m) (fun _ ↦ OrderHom.id)
        (𝟙 a)).family.part γ ↔
      ∃ h : p ∈ σ.family.part γ, χ.colourAt σ ⟨p, σ.family.mem_total_of_mem_part h⟩ = t := by
  have hmap : ((p.1, Canon.TopologicalSimplex.map (𝟙 a) p.2) : Point n a.len) = p := by simp
  rw [χ.mem_part_relabel]
  simp only [hmap, IntervalGrid.reindex_id, Coproduct.Colouring.keepLabel,
    Option.ite_none_right_eq_some, Option.some.injEq]
  exact ⟨fun ⟨_, β, h, hk, e⟩ ↦ e ▸ ⟨h, hk⟩,
    fun ⟨h, hk⟩ ↦ ⟨(σ.family.isBordismFamily γ).mem_box _ h, γ, h, hk, rfl⟩⟩

variable (X : SingularityShape n (k + 1))

/-- Values coloured by whether they are on the top stratum. -/
def configTopColouring : Coproduct.Colouring (configType X) 2 where
  colour v := if codim v ≤ k then 0 else 1
  continuous_colour :=
    show Continuous fun v : ConfigValue X ↦ if codim v ≤ k then (0 : Fin 2) else 1 from
      (continuous_of_discreteTopology (f := fun j : ℕ ↦ if j ≤ k then (0 : Fin 2) else 1)).comp
        ((continuous_of_discreteTopology
          (f := fun y : WithDiscreteTopology (Σ j, X.Label j) ↦
            ((y.ofTopology.1 : Fin _) : ℕ))).comp
            continuous_fst)

/-- The configurations with empty links that have only the top stratum. -/
def configWallSub : Local.Sub (fieldBord (configType (unlinkedShape X))) :=
  Local.Sub.inter (configSub (unlinkedShape X))
    (valueSub (configType (unlinkedShape X)) fun v ↦ k < codim v)

/-- The families of values without points. -/
def configEmptySub : Local.Sub (fieldBord (configType (unlinkedShape X))) :=
  valueSub (configType (unlinkedShape X)) fun _ ↦ False

variable {X}

/-- A value is kept exactly on the top stratum. -/
theorem colourAt_configTopColouring_iff (σ : StructuredFamily (fieldStructure (configType X)) m K a)
    (p : σ.family.total) :
    (configTopColouring X).colourAt σ p = 1 ↔ k < codim (value σ p) := by
  show (if codim (value σ p) ≤ k then (0 : Fin 2) else 1) = 1 ↔ _
  split_ifs with h <;> simp <;> omega

/-- The kept points of the top stratum. -/
theorem mem_part_keepTop (σ : StructuredFamily (fieldStructure (configType X)) m K a) (γ : Fin m)
    (p : Point n a.len) :
    p ∈ ((configTopColouring X).relabel σ (Coproduct.Colouring.keepLabel (1 : Fin 2) m)
        (fun _ ↦ OrderHom.id) (𝟙 a)).family.part γ ↔
      ∃ h : p ∈ σ.family.part γ, k < codim (value σ ⟨p, σ.family.mem_total_of_mem_part h⟩) := by
  rw [mem_part_keep]
  exact exists_congr fun h ↦ colourAt_configTopColouring_iff σ _

/-- Their values are kept. -/
theorem value_keepTop (σ : StructuredFamily (fieldStructure (configType X)) m K a)
    (p : ((configTopColouring X).relabel σ (Coproduct.Colouring.keepLabel (1 : Fin 2) m)
      (fun _ ↦ OrderHom.id) (𝟙 a)).family.total) (h : p.1 ∈ σ.family.total) :
    value ((configTopColouring X).relabel σ (Coproduct.Colouring.keepLabel (1 : Fin 2) m)
      (fun _ ↦ OrderHom.id) (𝟙 a)) p = value σ ⟨p.1, h⟩ :=
  congrArg (value σ) (Subtype.ext (show ((p.1.1, Canon.TopologicalSimplex.map (𝟙 a) p.1.2) :
    Point n a.len) = p.1 by simp))

/-- **The top stratum of a configuration** is a configuration for empty links. -/
theorem IsConfig.of_top {σ τ : StructuredFamily (fieldStructure (configType X)) m K a}
    (hσ : IsConfig σ)
    (hpart : ∀ γ p, p ∈ τ.family.part γ ↔ ∃ h : p ∈ σ.family.part γ,
      k < codim (value σ ⟨p, σ.family.mem_total_of_mem_part h⟩))
    (hvalue : ∀ (p : τ.family.total) (h : p.1 ∈ σ.family.total), value τ p = value σ ⟨p.1, h⟩) :
    IsConfig (X := unlinkedShape X) τ := by
  intro γ
  have hbase : ∀ p : τ.family.total, p.1 ∈ τ.family.part γ → ∃ h : p.1 ∈ σ.family.part γ,
      value τ p = value σ ⟨p.1, σ.family.mem_total_of_mem_part h⟩ ∧ k < codim (value τ p) :=
    fun p hp ↦ let ⟨h, hk⟩ := (hpart γ p.1).1 hp
      ⟨h, hvalue p _, (hvalue p (σ.family.mem_total_of_mem_part h)) ▸ hk⟩
  refine ⟨⟨fun p hp ↦ ?_, fun p hp y hy hfold ↦ ?_, fun p hp ↦ ?_⟩, fun p hp hpos ↦ ?_,
    fun i q₀ _ ↦ ⟨univ, isOpen_univ, trivial, 1, one_pos, fun z _ hzi _ ↦ iff_of_false ?_ ?_⟩⟩
  · obtain ⟨h, hv, -⟩ := hbase p hp
    rw [hv]
    exact (hσ γ).standIn ⟨p.1, σ.family.mem_total_of_mem_part h⟩ h
  · obtain ⟨h, hv, hk⟩ := hbase p hp
    obtain ⟨h', hv'⟩ := (hσ γ).invariant ⟨p.1, σ.family.mem_total_of_mem_part h⟩ h y
      (hv ▸ hy) (hv ▸ hfold)
    have hp' : ((y, p.1.1.2), p.1.2) ∈ τ.family.part γ :=
      (hpart γ _).2 ⟨h', by rw [hv', ← hv]; exact hk⟩
    exact ⟨hp', ((hvalue ⟨_, τ.family.mem_total_of_mem_part hp'⟩
      (σ.family.mem_total_of_mem_part h')).trans hv').trans hv.symm⟩
  · obtain ⟨h, hv, -⟩ := hbase p hp
    rw [hv]
    exact (hσ γ).support ⟨p.1, σ.family.mem_total_of_mem_part h⟩ h
  · obtain ⟨h, hv, hk⟩ := hbase p hp
    rw [hv] at hpos hk ⊢
    obtain ⟨hli, hd⟩ := (hσ γ).frame ⟨p.1, σ.family.mem_total_of_mem_part h⟩ h hpos
    obtain ⟨U, hU, eU⟩ := isOpen_induced_iff.1 ((isOpen_discrete ({1} : Set (Fin 2))).preimage
      ((configTopColouring X).continuous_colour.comp
        (σ.str : TangentField (configType X) σ.family.total).continuous_value))
    have hmem : ∀ q (hq : q ∈ σ.family.total), q ∈ U ↔ k < codim (value σ ⟨q, hq⟩) :=
      fun q hq ↦ (Set.ext_iff.1 eU ⟨q, hq⟩).trans
        (colourAt_configTopColouring_iff σ ⟨q, hq⟩)
    have hev : ∀ᶠ q in 𝓝 p.1, q ∈ τ.family.total ↔ q ∈ σ.family.total := by
      filter_upwards [hU.mem_nhds ((hmem _ (σ.family.mem_total_of_mem_part h)).2 hk)] with q hq
      refine ⟨fun hqt ↦ ?_, fun hqs ↦ ?_⟩
      · obtain ⟨δ, hδ⟩ := mem_iUnion.1 hqt
        exact σ.family.mem_total_of_mem_part ((hpart δ q).1 hδ).1
      · obtain ⟨δ, hδ⟩ := mem_iUnion.1 hqs
        exact τ.family.mem_total_of_mem_part ((hpart δ q).2 ⟨hδ, (hmem q _).1 hq⟩)
    rw [show verticalTangent τ.family.total p.1 = verticalTangent σ.family.total p.1 from
      verticalTangent_eq_of_eventually (c := ContinuousMap.id _) (p := p.1) hev]
    exact ⟨hli, hd⟩
  · rintro ⟨p, hp, e⟩
    obtain ⟨-, -, hk⟩ := hbase ⟨p, τ.family.mem_total_of_mem_part hp⟩ hp
    have hk' : k < codim z.2 := lt_of_lt_of_eq hk (congrArg (fun w ↦ codim w.2) e).symm
    have := i.isLt
    omega
  · rw [coneSet_unlinkedShape]
    exact notMem_empty _

/-- What is kept of a configuration is one with empty links and only a top stratum. -/
theorem mem_configWallSub_keep {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    (σ : ((fieldBord (configType X)).obj d).obj L) (hσ : (configSub X).Mem σ) :
    (configWallSub X).Mem ((((configTopColouring X).keepDiagram 1).app d).app L σ) := by
  let σ' : StructuredFamily (fieldStructure (configType X)) _ _ _ := σ
  refine ⟨IsConfig.of_top (σ := σ') hσ (mem_part_keepTop σ') (value_keepTop σ'), fun p ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := mem_iUnion.1 p.2
  obtain ⟨h, hk⟩ := (mem_part_keepTop σ' γ p.1).1 hγ
  exact (congrArg codim (value_keepTop σ' p (σ'.family.mem_total_of_mem_part h))).symm ▸ hk

/-- Without top stratum nothing is kept. -/
theorem mem_configEmptySub_keep {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    (σ : ((fieldBord (configType X)).obj d).obj L) (hσ : (lowerSub X).Mem σ) :
    (configEmptySub X).Mem ((((configTopColouring X).keepDiagram 1).app d).app L σ) := fun p ↦ by
  obtain ⟨γ, hγ⟩ := mem_iUnion.1 p.2
  obtain ⟨h, hk⟩ := (mem_part_keepTop
    (σ : StructuredFamily (fieldStructure (configType X)) _ _ _) γ p.1).1 hγ
  exact absurd (hσ.2 _) (not_le.2 hk)

variable (X)

/-- **Keeping the top stratum**, as a map of diagrams. -/
def configCollapse : (configSub X).toDiagram ⟶ (configWallSub X).toDiagram :=
  Local.Sub.lift ((configSub X).ι ≫ (configTopColouring X).keepDiagram 1) (configWallSub X)
    fun z ↦ mem_configWallSub_keep z.1 z.2

/-- Without top stratum nothing is left. -/
def configCollapseLower : (lowerSub X).toDiagram ⟶ (configEmptySub X).toDiagram :=
  Local.Sub.lift ((lowerSub X).ι ≫ (configTopColouring X).keepDiagram 1) (configEmptySub X)
    fun z ↦ mem_configEmptySub_keep z.1 z.2

/-- The families without points are walls. -/
theorem configEmptySub_le : configEmptySub X ≤ configWallSub X := fun _ _ σ h ↦
  let σ' : StructuredFamily (fieldStructure (configType (unlinkedShape X))) _ _ _ := σ
  have hnot : ∀ p ∈ σ'.family.total, False := fun p hp ↦ h ⟨p, hp⟩
  ⟨fun γ ↦ ⟨⟨fun p _ ↦ (hnot _ p.2).elim, fun p _ _ _ _ ↦ (hnot _ p.2).elim,
    fun p _ ↦ (hnot _ p.2).elim⟩, fun p _ _ ↦ (hnot _ p.2).elim,
    fun i _ _ ↦ ⟨univ, isOpen_univ, trivial, 1, one_pos, fun _ _ _ _ ↦ iff_of_false
      (fun ⟨_, hp, _⟩ ↦ hnot _ (σ'.family.mem_total_of_mem_part hp))
      (by rw [coneSet_unlinkedShape]; exact notMem_empty _)⟩⟩,
  fun p ↦ (hnot _ p.2).elim⟩

/-- **The collapsed square** of configurations commutes. -/
theorem configCollapse_lower :
    Local.Sub.homOfLE (lowerSub_le_configSub X) ≫ configCollapse X =
      configCollapseLower X ≫ Local.Sub.homOfLE (configEmptySub_le X) :=
  (cancel_mono (configWallSub X).ι).1 rfl

end CobordismSingularities.Collar
