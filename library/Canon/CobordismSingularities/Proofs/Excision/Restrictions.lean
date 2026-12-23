import Canon.CobordismLow.Structured.Proofs.Stage.Fields
import Canon.CobordismLow.Structured.Proofs.Tower.Grid

/-!
# Restrictions of families part by part

Pullbacks along maps of parameters, trimmings, reindexings and insertions of cuts are all of one
form: over a map of parameters the box becomes smaller, and each new part is the union, inside the
new box, of the old parts with a given label, with the same values.  So a condition on parts and
boxes which survives this operation is kept by all of them.

## Main definitions

* `CobordismSingularities.Excision.IsPartRestriction σ τ c φ`: the relation.

## Main results

* `isPartRestriction_pullField`, `isPartRestriction_trim`, `isPartRestriction_reindex`,
  `isPartRestriction_insertFam`: the four operations.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism
open CobordismLow.Opens (fieldBord value)

noncomputable section

namespace CobordismSingularities.Excision

open CobordismLow

variable {n m m' : ℕ} {k k' : Fin n → ℕ} {a b : SimplexCategory} {D : FieldType n}

/-- The family `τ` is the restriction of `σ` along a map of parameters and a map of labels: its
box lies over the box of `σ`, each part is the union in the box of the parts with that label, and
the values are the same. -/
structure IsPartRestriction (σ : StructuredFamily (fieldStructure D) m k a)
    (τ : StructuredFamily (fieldStructure D) m' k' b)
    (c : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len))
    (φ : Fin m → Option (Fin m')) : Prop where
  /-- The box lies over the box. -/
  box : ∀ q ∈ τ.family.intervals.box, (q.1, c q.2) ∈ σ.family.intervals.box
  /-- The parts are unions of parts inside the box. -/
  part : ∀ (β' : Fin m') (p : Point n b.len), p ∈ τ.family.part β' ↔
    timeParam p ∈ τ.family.intervals.box ∧ ∃ β, φ β = some β' ∧ (p.1, c p.2) ∈ σ.family.part β
  /-- The values are kept. -/
  value_eq : ∀ (p : Point n b.len) hp hp', value τ ⟨p, hp⟩ = value σ ⟨(p.1, c p.2), hp'⟩

/-- A point of a part of a restriction lies over a point of the family. -/
theorem IsPartRestriction.mem_total {σ : StructuredFamily (fieldStructure D) m k a}
    {τ : StructuredFamily (fieldStructure D) m' k' b}
    {c : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)}
    {φ : Fin m → Option (Fin m')} (h : IsPartRestriction σ τ c φ) {p : Point n b.len}
    (hp : p ∈ τ.family.total) : (p.1, c p.2) ∈ σ.family.total := by
  obtain ⟨β', hβ'⟩ := mem_iUnion.1 hp
  obtain ⟨-, β, -, hβ⟩ := (h.part β' p).1 hβ'
  exact mem_iUnion.2 ⟨β, hβ⟩

/-- A pullback along a map of parameters is a restriction. -/
theorem isPartRestriction_pullField (σ : StructuredFamily (fieldStructure D) m k a)
    (u : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)) :
    IsPartRestriction σ (DimensionOne.pullField u σ) u some where
  box _ hq := hq
  part β' p := by
    refine ⟨fun hp ↦ ⟨((DimensionOne.pullField u σ).family.isBordismFamily β').mem_box p hp,
      β', rfl, hp⟩, fun ⟨_, β, hβ, hp⟩ ↦ ?_⟩
    obtain rfl := Option.some.inj hβ
    exact hp
  value_eq _ _ _ := rfl

/-- A trimming is a restriction. -/
theorem isPartRestriction_trim (r : Tower.Scale a.len)
    (σ : StructuredFamily (fieldStructure D) m k a) :
    IsPartRestriction σ (Tower.trim r σ) (ContinuousMap.id _) some where
  box q hq := (Tower.trimGrid_refines r σ.family.intervals).mapsTo_box hq
  part β' p := by
    refine Tower.mem_trim_part_iff.trans
      ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, β', rfl, h₂⟩, fun ⟨h₁, β, hβ, h₂⟩ ↦ ⟨h₁, ?_⟩⟩
    obtain rfl := Option.some.inj hβ
    exact h₂
  value_eq _ _ _ := rfl

/-- Reindexing labels, intervals and parameters is a restriction. -/
theorem isPartRestriction_reindex (σ : StructuredFamily (fieldStructure D) m k a)
    (φ : Fin m → Option (Fin m')) (g : ∀ j, Fin (k' j + 1) →o Fin (k j + 1)) (f : b ⟶ a) :
    IsPartRestriction σ (σ.reindex φ g f) (Canon.TopologicalSimplex.map f) φ where
  box _ hq := σ.family.intervals.mapsTo_box_reindex g f hq
  part _ _ := Iff.rfl
  value_eq _ _ _ := rfl

/-- The maps of the diagram restrict. -/
theorem exists_isPartRestriction_app {d d' : Local.Index n} (u : d ⟶ d') {L : SimplexCategoryᵒᵖ}
    (σ : ((fieldBord D).obj d).obj L) :
    ∃ c φ, IsPartRestriction (σ : StructuredFamily (fieldStructure D) _ _ _)
      (((fieldBord D).map u).app L σ : StructuredFamily (fieldStructure D) _ _ _) c φ := by
  rw [Opens.fieldBord_map_apply]
  exact ⟨_, _, isPartRestriction_reindex _ _ _ _⟩

/-- The simplicial maps restrict. -/
theorem isPartRestriction_simplicial {d : Local.Index n} {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (σ : ((fieldBord D).obj d).obj L) :
    IsPartRestriction (σ : StructuredFamily (fieldStructure D) _ _ _)
      (((fieldBord D).obj d).map f σ : StructuredFamily (fieldStructure D) _ _ _)
      (Canon.TopologicalSimplex.map f.unop) some := by
  have e : ((fieldBord D).obj d).map f σ = (Stage.fieldPullbacks D).pull
      (Canon.TopologicalSimplex.map (a := L'.unop) (b := L.unop) f.unop) σ :=
    ((Stage.fieldPullbacks D).pull_map (a := L'.unop.len) (b := L.unop.len) f.unop σ).symm
  exact e.symm ▸ isPartRestriction_pullField _ _

/-- Inserting a valid chain of cuts is a restriction. -/
theorem isPartRestriction_insertFam {Y : Local.Sub (fieldBord D)} {i : Fin n}
    {d : Local.Index n} {L : SimplexCategoryᵒᵖ} {σ : ((fieldBord D).obj d).obj L}
    {T : Cuts.CutChain} (h : (Stage.validMarking Y i).Holds σ T) :
    IsPartRestriction (σ : StructuredFamily (fieldStructure D) _ _ _)
      (Stage.insertFam h : StructuredFamily (fieldStructure D) _ _ _) (ContinuousMap.id _)
        some where
  box q hq := (Cuts.box_insertGrid _ h.isInsertable).le hq
  part β' p := by
    refine ⟨fun hp ↦ ⟨((StructuredFamily.family
      (Stage.insertFam h : StructuredFamily (fieldStructure D) _ _ _)).isBordismFamily
        β').mem_box p hp, β', rfl, hp⟩, fun ⟨_, β, hβ, hp⟩ ↦ ?_⟩
    obtain rfl := Option.some.inj hβ
    exact hp
  value_eq _ _ _ := rfl

end CobordismSingularities.Excision
