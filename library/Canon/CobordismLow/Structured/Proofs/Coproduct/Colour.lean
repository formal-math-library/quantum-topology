import Canon.CobordismLow.Structured.Proofs.Opens.Relabel

/-!
# Bordisms with fields whose values have colours

A colouring of a kind of field assigns to every value one of finitely many colours, continuously
and unchanged by the linear maps that move the values.  The colour is then locally constant on a
family with fields, so the points of one colour form a family again, and the parts of a family can
be relabelled by their colours as well as their labels.  These operations contain the structure
maps and compose like them.

## Main definitions

* `CobordismLow.Coproduct.Colouring D c`: a colouring of `D` with `c` colours.
* `CobordismLow.Coproduct.Colouring.relabel`: the relabelling by labels and colours, together with
  the restriction of intervals and parameters.

## Main results

* `CobordismLow.Coproduct.Colouring.relabel_relabel`: relabellings compose.
* `CobordismLow.Coproduct.Colouring.relabel_eq_reindex`: relabellings that ignore the colour are
  the structure maps.
-/

open CategoryTheory Set Canon Canon.Bordism
open scoped Topology

namespace CobordismLow.Coproduct

variable {n m m' m'' c : ℕ} {k k' k'' : Fin n → ℕ} {a b e : SimplexCategory} {D : FieldType n}

/-- A colouring of a kind of field: a continuous function from the values to finitely many
colours. -/
structure Colouring (D : FieldType n) (c : ℕ) where
  /-- The colour of a value. -/
  colour : D.Value → Fin c
  continuous_colour : Continuous colour

namespace Colouring

variable (χ : Colouring D c) (σ : StructuredFamily (fieldStructure D) m k a)

/-- The colour of the value of a family at one of its points. -/
noncomputable def colourAt (p : σ.family.total) : Fin c :=
  χ.colour ((σ.str : TangentField D σ.family.total).value p)

/-- The colour is locally constant on a family. -/
theorem isLocallyConstant_colourAt : IsLocallyConstant (χ.colourAt σ) :=
  (IsLocallyConstant.iff_continuous _).2
    (χ.continuous_colour.comp (σ.str : TangentField D σ.family.total).continuous_value)

/-- A family with its parts split by colour, labelled by the pairs of a label and a colour. -/
noncomputable def colourFamily : BordismFamily n (m * c) k a.len :=
  Opens.relabelFamily σ.family (χ.colourAt σ) (fun β t ↦ some (finProdFinEquiv (β, t)))
    (χ.isLocallyConstant_colourAt σ)

/-- The coloured pieces of a family cover it. -/
theorem total_colourFamily : (χ.colourFamily σ).total = σ.family.total := by
  ext p
  refine ⟨Opens.mem_total_of_mem_relabelFamily _, fun hp ↦ ?_⟩
  obtain ⟨β, hβ⟩ := mem_iUnion.1 hp
  exact mem_iUnion.2 ⟨_, β, hβ, rfl⟩

variable (σ : StructuredFamily (fieldStructure D) m k b) (φ : Fin m → Fin c → Option (Fin m'))
  (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b)

/-- The family under a relabelling by labels and colours. -/
noncomputable def relabelFamily : BordismFamily n m' k' a.len :=
  (χ.colourFamily σ).reindex
    (fun j ↦ φ (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2) g f

/-- A relabelled family is an open pullback of the family. -/
theorem isOpenPullback_relabelFamily :
    IsOpenPullback f (χ.relabelFamily σ φ g f).total σ.family.total :=
  χ.total_colourFamily σ ▸ (χ.colourFamily σ).isOpenPullback_reindex _ g f

/-- The relabelling of a family with fields by labels and colours: the points of label `β` and
colour `t` get the label `φ β t`, or are dropped, the intervals are selected by `g` and the
parameter is pulled back along `f`. -/
noncomputable def relabel : StructuredFamily (fieldStructure D) m' k' a :=
  ⟨χ.relabelFamily σ φ g f,
    (σ.str : TangentField D σ.family.total).pull (χ.isOpenPullback_relabelFamily σ φ g f)⟩

/-- The intervals of a relabelled family. -/
theorem intervals_relabel :
    (χ.relabel σ φ g f).family.intervals = σ.family.intervals.reindex g f := rfl

/-- The points of a relabelled family. -/
theorem mem_part_relabel {γ : Fin m'} {p : Point n a.len} :
    p ∈ (χ.relabel σ φ g f).family.part γ ↔
      timeParam p ∈ (σ.family.intervals.reindex g f).box ∧
        ∃ β, ∃ hp : (p.1, TopologicalSimplex.map f p.2) ∈ σ.family.part β,
          φ β (χ.colourAt σ ⟨_, σ.family.mem_total_of_mem_part hp⟩) = some γ := by
  constructor
  · rintro ⟨hbox, j, hj, β, hp, ht⟩
    obtain rfl := Option.some_injective _ ht
    exact ⟨hbox, β, hp, by simpa using hj⟩
  · rintro ⟨hbox, β, hp, hβ⟩
    refine ⟨hbox, finProdFinEquiv (β, χ.colourAt σ ⟨_, σ.family.mem_total_of_mem_part hp⟩), ?_,
      β, hp, rfl⟩
    simpa using hβ

/-- The values of a relabelled family are those of the family. -/
theorem value_relabel {p : Point n a.len} (hp : p ∈ (χ.relabel σ φ g f).family.total) :
    ((χ.relabel σ φ g f).str : TangentField D _).value ⟨p, hp⟩ =
      (σ.str : TangentField D σ.family.total).value
        ⟨_, (χ.isOpenPullback_relabelFamily σ φ g f p hp).1⟩ := rfl

/-- The colours of a relabelled family are those of the family. -/
theorem colourAt_relabel {p : Point n a.len} (hp : p ∈ (χ.relabel σ φ g f).family.total) :
    χ.colourAt (χ.relabel σ φ g f) ⟨p, hp⟩ =
      χ.colourAt σ ⟨_, (χ.isOpenPullback_relabelFamily σ φ g f p hp).1⟩ := rfl

/-- Families with fields that have the same intervals, parts and values are equal. -/
theorem eq_of_mem_iff {σ τ : StructuredFamily (fieldStructure D) m k a}
    (hI : σ.family.intervals = τ.family.intervals)
    (hp : ∀ β p, p ∈ σ.family.part β ↔ p ∈ τ.family.part β)
    (hv : ∀ p (h : p ∈ σ.family.total) (h' : p ∈ τ.family.total),
      (σ.str : TangentField D σ.family.total).value ⟨p, h⟩ =
        (τ.str : TangentField D τ.family.total).value ⟨p, h'⟩) : σ = τ :=
  StructuredFamily.eq_of_value_eq
    (BordismFamily.ext hI (funext fun β ↦ Set.ext fun p ↦ hp β p)) hv

/-- A relabelling that does not depend on the colour is a structure map. -/
theorem relabel_eq_reindex (ψ : Fin m → Option (Fin m')) :
    χ.relabel σ (fun β _ ↦ ψ β) g f = σ.reindex ψ g f := by
  refine eq_of_mem_iff rfl (fun γ p ↦ ?_) fun p h h' ↦ rfl
  rw [mem_part_relabel]
  exact ⟨fun ⟨hb, β, hp, hβ⟩ ↦ ⟨hb, β, hβ, hp⟩, fun ⟨hb, β, hβ, hp⟩ ↦ ⟨hb, β, hp, hβ⟩⟩

/-- Relabellings compose. -/
theorem relabel_relabel (φ' : Fin m' → Fin c → Option (Fin m''))
    (g' : ∀ i, Fin (k'' i + 1) →o Fin (k' i + 1)) (f' : e ⟶ a) :
    χ.relabel (χ.relabel σ φ g f) φ' g' f' =
      χ.relabel σ (fun β t ↦ (φ β t).bind (φ' · t)) (fun i ↦ (g i).comp (g' i)) (f' ≫ f) := by
  refine eq_of_mem_iff (σ.family.intervals.reindex_reindex g f g' f') (fun γ p ↦ ?_)
    fun p h h' ↦ ?_
  · simp only [mem_part_relabel, intervals_relabel, IntervalGrid.reindex_reindex,
      colourAt_relabel, Option.bind_eq_some_iff, TopologicalSimplex.map_comp]
    constructor
    · rintro ⟨hb, γ', ⟨_, β, hp, hβ⟩, hγ⟩
      exact ⟨hb, β, hp, γ', hβ, hγ⟩
    · rintro ⟨hb, β, hp, γ', hβ, hγ⟩
      have hb' : timeParam p ∈ ((σ.family.intervals.reindex g f).reindex g' f').box := by
        rw [IntervalGrid.reindex_reindex]; exact hb
      exact ⟨hb, γ', ⟨IntervalGrid.mapsTo_box_reindex _ g' f' (x := timeParam p) hb', β, hp, hβ⟩,
        hγ⟩
  · simp only [value_relabel, TopologicalSimplex.map_comp]
    rfl

/-- A relabelling of a reindexed family is a relabelling of the family. -/
theorem relabel_reindex (ψ : Fin m → Option (Fin m')) (φ' : Fin m' → Fin c → Option (Fin m''))
    (g' : ∀ i, Fin (k'' i + 1) →o Fin (k' i + 1)) (f' : e ⟶ a) :
    χ.relabel (σ.reindex ψ g f) φ' g' f' =
      χ.relabel σ (fun β t ↦ (ψ β).bind (φ' · t)) (fun i ↦ (g i).comp (g' i)) (f' ≫ f) := by
  rw [← relabel_eq_reindex χ σ g f ψ, relabel_relabel]

/-- A reindexing of a relabelled family is a relabelling of the family. -/
theorem reindex_relabel (ψ : Fin m' → Option (Fin m''))
    (g' : ∀ i, Fin (k'' i + 1) →o Fin (k' i + 1)) (f' : e ⟶ a) :
    (χ.relabel σ φ g f).reindex ψ g' f' =
      χ.relabel σ (fun β t ↦ (φ β t).bind ψ) (fun i ↦ (g i).comp (g' i)) (f' ≫ f) := by
  rw [← relabel_eq_reindex χ (χ.relabel σ φ g f) g' f' ψ, relabel_relabel]

/-- Relabelling every label by itself, with all intervals and parameters, changes nothing. -/
theorem relabel_id (σ : StructuredFamily (fieldStructure D) m k a) :
    χ.relabel σ (fun β _ ↦ some β) (fun _ ↦ OrderHom.id) (𝟙 a) = σ := by
  rw [relabel_eq_reindex, StructuredFamily.reindex_id]

/-- A relabelling commutes with a reindexing when it does so on labels. -/
theorem relabel_comm_reindex {m₁ : ℕ} (φ₀ : Fin m → Fin c → Option (Fin m₁))
    (ψ₀ : Fin m₁ → Option (Fin m'')) (ψ : Fin m → Option (Fin m'))
    (φ₁ : Fin m' → Fin c → Option (Fin m'')) (h : ∀ β t, (ψ β).bind (φ₁ · t) = (φ₀ β t).bind ψ₀) :
    χ.relabel (σ.reindex ψ g f) φ₁ (fun _ ↦ OrderHom.id) (𝟙 a) =
      (χ.relabel σ φ₀ (fun _ ↦ OrderHom.id) (𝟙 b)).reindex ψ₀ g f := by
  rw [relabel_reindex, reindex_relabel, Category.id_comp, Category.comp_id]
  simp only [h]
  rfl

/-- Relabellings that agree on the colours that occur in each part are equal. -/
theorem relabel_congr {φ' : Fin m → Fin c → Option (Fin m')}
    (h : ∀ β p (hp : p ∈ σ.family.part β),
      φ β (χ.colourAt σ ⟨p, σ.family.mem_total_of_mem_part hp⟩) =
        φ' β (χ.colourAt σ ⟨p, σ.family.mem_total_of_mem_part hp⟩)) :
    χ.relabel σ φ g f = χ.relabel σ φ' g f := by
  refine eq_of_mem_iff rfl (fun γ p ↦ ?_) fun p _ _ ↦ rfl
  simp only [mem_part_relabel]
  exact and_congr_right fun _ ↦ exists_congr fun β ↦ exists_congr fun hp ↦ by rw [h β _ hp]

end Colouring

end CobordismLow.Coproduct
