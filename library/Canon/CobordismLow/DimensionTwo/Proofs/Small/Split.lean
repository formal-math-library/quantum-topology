import Canon.CobordismLow.Structured.Proofs.Opens.Relabel
import Canon.CobordismLow.Structured.Proofs.Semiadditive.Wedge
import Canon.CobordismLow.Structured.Proofs.Stage.Piece

/-!
# Splitting the parts of a family by a colouring

A locally constant colouring of the points of a family splits the family into the parts of one
colour each, labelled by the colours.  The images of a family under maps of indices are described
by their parts, and two pieces of a family over the same parameters with the same intervals and
parts are equal.

## Main definitions

* `CobordismLow.Tower.labelAt σ p`: the label of a point of a family.
* `CobordismLow.Tower.splitField σ c hc`: the family labelled by the colours.

## Main results

* `CobordismLow.Tower.eq_of_isPiece`: pieces are determined by their intervals and parts.
* `CobordismLow.Tower.mem_part_map`: the parts of an image.
-/

open CategoryTheory Opposite Set Filter Canon Canon.Bordism
open scoped Topology

noncomputable section

namespace CobordismLow.Tower

open Opens (fieldBord value fieldBord_map_apply)

variable {n m m' : ℕ} {k k' : Fin n → ℕ} {a : SimplexCategory} {D : FieldType n}

/-- Pieces of one family over its parameters with the same intervals and parts are equal. -/
theorem eq_of_isPiece {σ : StructuredFamily (fieldStructure D) m k a}
    {τ τ' : StructuredFamily (fieldStructure D) m' k' a}
    (h : Stage.IsPiece 0 σ τ (ContinuousMap.id _))
    (h' : Stage.IsPiece 0 σ τ' (ContinuousMap.id _))
    (hI : τ.family.intervals = τ'.family.intervals)
    (hp : ∀ γ p, p ∈ τ.family.part γ ↔ p ∈ τ'.family.part γ) : τ = τ' :=
  StructuredFamily.eq_of_value_eq
    (BordismFamily.ext hI (funext fun γ ↦ Set.ext fun p ↦ hp γ p))
    fun p q q' ↦ (h.value_eq p q).trans (h'.value_eq p q').symm

/-- The label of a point of a family. -/
def labelAt (σ : BordismFamily n m k a.len) (p : σ.total) : Fin m :=
  (mem_iUnion.1 p.2).choose

/-- A point lies in the part of its label. -/
theorem mem_part_labelAt (σ : BordismFamily n m k a.len) (p : σ.total) :
    p.1 ∈ σ.part (labelAt σ p) :=
  (mem_iUnion.1 p.2).choose_spec

/-- The label of a point of a part is that of the part. -/
theorem labelAt_eq {σ : BordismFamily n m k a.len} {p : σ.total} {γ : Fin m}
    (h : p.1 ∈ σ.part γ) : labelAt σ p = γ :=
  by_contra fun hne ↦ disjoint_left.1 (σ.disjoint hne) (mem_part_labelAt σ p) h

/-- The label is locally constant. -/
theorem isLocallyConstant_labelAt (σ : BordismFamily n m k a.len) :
    IsLocallyConstant (labelAt σ) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun p ↦ ?_
  have hp := mem_part_labelAt σ p
  have hall := IsBordismFamily.eventually_eq_or_notMem σ.isBordismFamily σ.disjoint (𝟙 a)
    (β := labelAt σ p) (p := p.1) (by simpa using hp)
    (by simpa using (σ.isBordismFamily _).mem_box _ hp)
  filter_upwards [continuous_subtype_val.continuousAt.eventually hall] with q hq
  exact (hq (labelAt σ q)).resolve_right fun h ↦ h (by simpa using mem_part_labelAt σ q)

variable (σ : StructuredFamily (fieldStructure D) m k a) {N : ℕ} (c : σ.family.total → Fin N)
  (hc : IsLocallyConstant c)

/-- The family with the points of each colour as one part. -/
def splitField : StructuredFamily (fieldStructure D) N k a :=
  ⟨Opens.relabelFamily σ.family c (fun _ t ↦ some t) hc,
    (fieldStructure D).pull (Opens.isOpenPullback_relabelFamily hc) σ.str⟩

/-- The parts of a split family are the colours. -/
theorem mem_part_splitField {t : Fin N} {p : Point n a.len} :
    p ∈ (splitField σ c hc).family.part t ↔ ∃ h : p ∈ σ.family.total, c ⟨p, h⟩ = t := by
  constructor
  · rintro ⟨β, h, e⟩
    exact ⟨σ.family.mem_total_of_mem_part h, Option.some_injective _ e⟩
  · rintro ⟨h, e⟩
    obtain ⟨β, hβ⟩ := mem_iUnion.1 h
    exact ⟨β, hβ, congrArg some e⟩

/-- A split family has the points of the family. -/
theorem mem_total_splitField {p : Point n a.len} :
    p ∈ (splitField σ c hc).family.total ↔ p ∈ σ.family.total :=
  ⟨fun h ↦ Opens.mem_total_of_mem_relabelFamily hc h,
    fun h ↦ mem_iUnion.2 ⟨c ⟨p, h⟩, (mem_part_splitField σ c hc).2 ⟨h, rfl⟩⟩⟩

/-- A split family is a piece of the family. -/
theorem isPiece_splitField : Stage.IsPiece 0 σ (splitField σ c hc) (ContinuousMap.id _) where
  mem_total _ hp := (mem_total_splitField σ c hc).1 hp
  eventually _ _ := Eventually.of_forall fun _ hq ↦ (mem_total_splitField σ c hc).2 hq
  value_eq p hp := congrArg (σ.str : TangentField D σ.family.total).value (Subtype.ext
    (show ((p.1, TopologicalSimplex.map (𝟙 a) p.2) : Point n a.len) = p by simp))
  pullback _ hj := absurd hj (Nat.not_lt_zero _)
  span _ _ := ⟨le_rfl, le_rfl⟩

variable {d d' : Local.Index n} {L : SimplexCategoryᵒᵖ}

/-- The intervals of an image. -/
theorem intervals_map (f : d ⟶ d') (τ : ((fieldBord D).obj d).obj L) :
    (StructuredFamily.family (((fieldBord D).map f).app L τ :
      StructuredFamily (fieldStructure D) _ _ _)).intervals =
      (StructuredFamily.family (τ : StructuredFamily (fieldStructure D) _ _ _)).intervals.reindex
        (fun i ↦ (f.2.unop i).toOrderHom) (𝟙 L.unop) :=
  congrArg (fun ρ : StructuredFamily (fieldStructure D) _ _ _ ↦ ρ.family.intervals)
    (fieldBord_map_apply f τ)

/-- The parts of an image: the points in its box of the parts whose labels are sent there. -/
theorem mem_part_map {f : d ⟶ d'} {τ : ((fieldBord D).obj d).obj L}
    {γ : Fin (Semiadditive.rank d'.1)} {p : Point n L.unop.len} :
    p ∈ (StructuredFamily.family (((fieldBord D).map f).app L τ :
        StructuredFamily (fieldStructure D) _ _ _)).part γ ↔
      timeParam p ∈ (StructuredFamily.family (((fieldBord D).map f).app L τ :
          StructuredFamily (fieldStructure D) _ _ _)).intervals.box ∧
        ∃ β : Fin (Semiadditive.rank d.1), Semiadditive.valuesEquiv _ _ f.1 β = γ.succ ∧
          p ∈ (StructuredFamily.family (τ : StructuredFamily (fieldStructure D) _ _ _)).part β := by
  rw [fieldBord_map_apply]
  refine and_congr_right fun _ ↦ exists_congr fun β ↦ and_congr ?_ (iff_of_eq (congrArg
    (· ∈ _) (show ((p.1, TopologicalSimplex.map (𝟙 L.unop) p.2) : Point n L.unop.len) = p by
      simp)))
  show finSuccEquiv _ (f.1.hom.toFun β.succ) = some γ ↔ f.1.hom.toFun β.succ = γ.succ
  rw [← finSuccEquiv_succ γ]
  exact (finSuccEquiv _).injective.eq_iff

end CobordismLow.Tower
