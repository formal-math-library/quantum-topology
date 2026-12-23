import Canon.CobordismLow.Structured.Proofs.Coproduct.ColourLocal
import Canon.CobordismSingularities.Structured.Proofs.Collar.ClassConfig

/-!
# The stratum of greatest codimension of class configurations

Where the links are empty only the stratum of greatest codimension is left of a class
configuration.  Forgetting the others is keeping one colour, the colour of a class being whether
its codimension is the greatest, and it maps the class configurations of a shape of length `k + 1`
to those of the shape with the same labels and empty links all of whose points are on the top
stratum; configurations without top stratum go to those without points.

## Main definitions

* `CobordismSingularities.Collar.unlinkedShape X`: the labels of `X` with empty links.
* `CobordismSingularities.Collar.classWallSub X P`, `classEmptySub X P`: only top stratum, none.
* `CobordismSingularities.Collar.classCollapse X P`: forgetting the lower strata.
* `CobordismSingularities.Collar.classCollapseLower X P`: without top stratum nothing is left.

## Main results

* `CobordismSingularities.Collar.isRotationStable_unlinkedShape`.
* `CobordismSingularities.Collar.IsClassConfig.of_top`: the top stratum is a class configuration.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon.Bordism
open CobordismLow.Opens (fieldBord value valueSub)
open CobordismSingularities.Excision
open scoped Topology

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k l : ℕ}

/-- The shape with the labels of `X` and empty links. -/
abbrev unlinkedShape {k : ℕ} (X : SingularityShape n k) : SingularityShape n k :=
  ⟨X.Label, fun _ _ _ ↦ ∅⟩

/-- Cones on empty links are empty. -/
theorem coneSet_unlinkedShape {k : ℕ} (X : SingularityShape n k) (i : Fin k)
    (S : Set (Point n l × ConfigValue (unlinkedShape X))) : coneSet i S = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨_, _, _, _, _, _, hE, _⟩ ↦ hE

/-- Empty links are stable under rotations. -/
theorem isRotationStable_unlinkedShape (X : SingularityShape n (k + 1)) :
    IsRotationStable (unlinkedShape X) := fun _ g i S ↦ by
  simp [coneSet_unlinkedShape, rotateSlice]

variable (X : SingularityShape n (k + 1)) (P : Type) [TopologicalSpace P]
  [MulAction (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) P]

/-- The codimension of a class is continuous. -/
theorem continuous_classCodim : Continuous (classCodim (X := X) (P := P)) := by
  refine Continuous.quotient_lift ?_ _
  exact (continuous_of_discreteTopology
    (f := fun y : WithDiscreteTopology (Σ j, X.Label j) ↦ ((y.ofTopology.1 : Fin _) : ℕ))).comp
      (continuous_fst.comp continuous_fst)

/-- Classes coloured by whether they are on the top stratum. -/
def topColouring : Coproduct.Colouring (classType X P) 2 where
  colour c := if classCodim c ≤ k then 0 else 1
  continuous_colour :=
    (continuous_of_discreteTopology (f := fun j : ℕ ↦ if j ≤ k then (0 : Fin 2) else 1)).comp
      (continuous_classCodim X P)

/-- The class configurations with empty links that have only the top stratum. -/
def classWallSub : Local.Sub (fieldBord (classType (unlinkedShape X) P)) :=
  Local.Sub.inter (classConfigSub (unlinkedShape X) P)
    (valueSub (classType (unlinkedShape X) P) fun c ↦ k < classCodim c)

/-- The families of classes without points. -/
def classEmptySub : Local.Sub (fieldBord (classType (unlinkedShape X) P)) :=
  valueSub (classType (unlinkedShape X) P) fun _ ↦ False

variable {X P} {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}

/-- **The top stratum of a class configuration** is one for empty links. -/
theorem IsClassConfig.of_top {σ τ : StructuredFamily (fieldStructure (classType X P)) m K a}
    (hσ : IsClassConfig σ)
    (hpart : ∀ γ p, p ∈ τ.family.part γ ↔ ∃ h : p ∈ σ.family.part γ,
      k < classCodim (value σ ⟨p, σ.family.mem_total_of_mem_part h⟩))
    (hvalue : ∀ (p : τ.family.total) (h : p.1 ∈ σ.family.total), value τ p = value σ ⟨p.1, h⟩) :
    IsClassConfig (X := unlinkedShape X) τ := by
  intro γ
  have hbase : ∀ p : τ.family.total, p.1 ∈ τ.family.part γ → ∃ h : p.1 ∈ σ.family.part γ,
      value τ p = value σ ⟨p.1, σ.family.mem_total_of_mem_part h⟩ ∧ k < classCodim (value τ p) :=
    fun p hp ↦ let ⟨h, hk⟩ := (hpart γ p.1).1 hp
      ⟨h, hvalue p _, (hvalue p (σ.family.mem_total_of_mem_part h)) ▸ hk⟩
  refine ⟨fun p hp ↦ ?_, fun p hp v u he y hy hfold ↦ ?_, fun p hp ↦ ?_,
    fun p hp v u he hpos ↦ ?_, fun i q₀ hq₀ ↦ ⟨univ, isOpen_univ, trivial, 1, one_pos,
      fun z _ hzi _ ↦ iff_of_false ?_ ?_⟩⟩
  · obtain ⟨h, hv, -⟩ := hbase p hp
    rw [hv]
    exact (hσ γ).standIn ⟨p.1, σ.family.mem_total_of_mem_part h⟩ h
  · obtain ⟨h, hv, hk⟩ := hbase p hp
    obtain ⟨h', hv'⟩ := (hσ γ).invariant ⟨p.1, σ.family.mem_total_of_mem_part h⟩ h v u
      (hv.symm.trans he) y hy hfold
    have hp' : ((y, p.1.1.2), p.1.2) ∈ τ.family.part γ :=
      (hpart γ _).2 ⟨h', by rw [hv', ← hv]; exact hk⟩
    exact ⟨hp', ((hvalue ⟨_, τ.family.mem_total_of_mem_part hp'⟩
      (σ.family.mem_total_of_mem_part h')).trans hv').trans hv.symm⟩
  · obtain ⟨h, hv, -⟩ := hbase p hp
    rw [hv]
    exact (hσ γ).support ⟨p.1, σ.family.mem_total_of_mem_part h⟩ h
  · obtain ⟨h, hv, hk⟩ := hbase p hp
    obtain ⟨hli, hd⟩ :=
      (hσ γ).frame ⟨p.1, σ.family.mem_total_of_mem_part h⟩ h v u (hv.symm.trans he) hpos
    obtain ⟨U, hU, eU⟩ := isOpen_induced_iff.1 ((isOpen_discrete (Set.Ioi k)).preimage
      ((continuous_classCodim X P).comp
        (σ.str : TangentField (classType X P) σ.family.total).continuous_value))
    have hmem : ∀ q (hq : q ∈ σ.family.total), q ∈ U ↔ k < classCodim (value σ ⟨q, hq⟩) :=
      fun q hq ↦ Set.ext_iff.1 eU ⟨q, hq⟩
    have hev : ∀ᶠ q in 𝓝 p.1, q ∈ τ.family.total ↔ q ∈ σ.family.total := by
      filter_upwards [hU.mem_nhds ((hmem _ (σ.family.mem_total_of_mem_part h)).2
        (by rw [← hv]; exact hk))] with q hq
      refine ⟨fun hqt ↦ ?_, fun hqs ↦ ?_⟩
      · obtain ⟨δ, hδ⟩ := mem_iUnion.1 hqt
        exact σ.family.mem_total_of_mem_part ((hpart δ q).1 hδ).1
      · obtain ⟨δ, hδ⟩ := mem_iUnion.1 hqs
        exact τ.family.mem_total_of_mem_part ((hpart δ q).2 ⟨hδ, (hmem q _).1 hq⟩)
    rw [show verticalTangent τ.family.total p.1 = verticalTangent σ.family.total p.1 from
      verticalTangent_eq_of_eventually (c := ContinuousMap.id _) (p := p.1) hev]
    exact ⟨hli, hd⟩
  · rintro ⟨p, hp, hv, -⟩
    obtain ⟨-, -, hk⟩ := hbase ⟨p, τ.family.mem_total_of_mem_part hp⟩ hp
    have hk' : k < codim z.2.1 :=
      lt_of_lt_of_eq hk (congrArg (classCodim (X := X) (P := P)) hv)
    have := i.isLt
    omega
  · rw [coneSet_unlinkedShape]
    exact notMem_empty _

/-- What is kept on the top stratum of a class configuration is one with empty links and only a
top stratum. -/
theorem mem_classWallSub_keep {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    (σ : ((fieldBord (classType X P)).obj d).obj L) (hσ : (classConfigSub X P).Mem σ) :
    (classWallSub X P).Mem
      ((((topColouring X P).keepDiagram 1).app d).app L σ) := by
  let χ := topColouring X P
  let σ' : StructuredFamily (fieldStructure (classType X P)) _ _ _ := σ
  let τ := χ.relabel σ' (Coproduct.Colouring.keepLabel (1 : Fin 2) _) (fun _ ↦ OrderHom.id)
    (𝟙 L.unop)
  have hc : ∀ p, χ.colourAt σ' p = 1 ↔ k < classCodim (value σ' p) := fun p ↦ by
    show (if classCodim (value σ' p) ≤ k then (0 : Fin 2) else 1) = 1 ↔ _
    split_ifs with h <;> simp <;> omega
  have hmap : ∀ p : Point n L.unop.len,
      ((p.1, Canon.TopologicalSimplex.map (𝟙 L.unop) p.2) : Point n L.unop.len) = p := fun p ↦ by
    simp
  have hpart : ∀ γ p, p ∈ τ.family.part γ ↔ ∃ h : p ∈ σ'.family.part γ,
      k < classCodim (value σ' ⟨p, σ'.family.mem_total_of_mem_part h⟩) := by
    intro γ p
    rw [χ.mem_part_relabel]
    simp only [hmap, IntervalGrid.reindex_id, Coproduct.Colouring.keepLabel,
      Option.ite_none_right_eq_some, Option.some.injEq, hc]
    exact ⟨fun ⟨_, β, h, hk, e⟩ ↦ e ▸ ⟨h, hk⟩,
      fun ⟨h, hk⟩ ↦ ⟨(σ'.family.isBordismFamily γ).mem_box _ h, γ, h, hk, rfl⟩⟩
  have hvalue : ∀ (p : τ.family.total) (h : p.1 ∈ σ'.family.total),
      value τ p = value σ' ⟨p.1, h⟩ := fun p h ↦
    congrArg (value σ') (Subtype.ext (hmap p.1))
  refine ⟨IsClassConfig.of_top (σ := σ') (τ := τ) hσ hpart hvalue,
    fun p ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := mem_iUnion.1 p.2
  obtain ⟨h, hk⟩ := (hpart γ p.1).1 hγ
  exact (congrArg classCodim (hvalue p (σ'.family.mem_total_of_mem_part h))).symm ▸ hk

variable (X P)

/-- **Forgetting the lower strata**, as a map of diagrams. -/
def classCollapse : (classConfigSub X P).toDiagram ⟶ (classWallSub X P).toDiagram :=
  Local.Sub.lift ((classConfigSub X P).ι ≫ (topColouring X P).keepDiagram 1) (classWallSub X P)
    fun z ↦ mem_classWallSub_keep z.1 z.2

/-- The families without points are configurations with empty links. -/
theorem classEmptySub_le : classEmptySub X P ≤ classWallSub X P := fun _ _ σ h ↦
  let σ' : StructuredFamily (fieldStructure (classType (unlinkedShape X) P)) _ _ _ := σ
  have hnot : ∀ p ∈ σ'.family.total, False := fun p hp ↦ h ⟨p, hp⟩
  ⟨fun γ ↦ ⟨fun p _ ↦ (hnot _ p.2).elim, fun p _ _ _ _ _ _ _ ↦ (hnot _ p.2).elim,
    fun p _ ↦ (hnot _ p.2).elim, fun p _ _ _ _ _ ↦ (hnot _ p.2).elim,
    fun i _ _ ↦ ⟨univ, isOpen_univ, trivial, 1, one_pos, fun _ _ _ _ ↦ iff_of_false
      (fun ⟨_, hp, _⟩ ↦ hnot _ (σ'.family.mem_total_of_mem_part hp))
      (by rw [coneSet_unlinkedShape]; exact notMem_empty _)⟩⟩,
  fun p ↦ (hnot _ p.2).elim⟩

/-- Without top stratum nothing is left. -/
def classCollapseLower : (classLowerSub X P).toDiagram ⟶ (classEmptySub X P).toDiagram :=
  Local.Sub.lift ((classLowerSub X P).ι ≫ (topColouring X P).keepDiagram 1) (classEmptySub X P)
    fun z p ↦ by
      have h := (topColouring X P).hasColour_keep 1 _ p
      obtain ⟨γ, hγ⟩ := mem_iUnion.1 p.2
      obtain ⟨hb, β, hp, hβ⟩ := ((topColouring X P).mem_part_relabel _ _ _ _).1 hγ
      rw [Coproduct.Colouring.keepLabel, Option.ite_none_right_eq_some] at hβ
      refine absurd hβ.1 ?_
      show (if _ then (0 : Fin 2) else 1) ≠ 1
      rw [if_pos]
      · exact zero_ne_one
      · exact z.2.2 _

end CobordismSingularities.Collar
