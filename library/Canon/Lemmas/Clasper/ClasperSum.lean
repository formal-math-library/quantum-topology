/-
The union of two graph claspers with disjoint neighbourhoods, and the surgery on it.
-/
import Canon.Clasper.Graph
import Canon.Lemmas.Clasper.GraphAtlas
import Canon.Lemmas.Clasper.GraphTransport
import Canon.Lemmas.Clasper.ExchangeCompose
import Canon.Lemmas.Clasper.SurgeryUnique
import Canon.Lemmas.Clasper.ChartOpen
import Canon.Lemmas.Clasper.IncidenceGraph

/-!
# The union of two graph claspers

Two graph claspers for the same set whose atlases cover disjoint neighbourhoods form together a
graph clasper: its constituents and edges are those of the first followed by those of the
second.  Systems of solid tori of the two claspers form a system of solid tori of the union, and
if surgery on each of the two claspers is realised by a map, the composite of the two maps
realises surgery on the union.

## Main definitions and results

* `Clasper.sumInl`, `Clasper.sumInr`, `Clasper.placeInl`, `Clasper.placeInr`: the constituents
  and the places of each of two decomposed surfaces among those of both.
* `Clasper.sumEnds`, `Clasper.sumChart`, `Clasper.sumTube`: the incidences, the charts and the
  solid tori of both.
* `Clasper.IsAtlas.sum`: two atlases with disjoint images form an atlas.
* `Clasper.GraphClasper.sum`: the union of two graph claspers.
* `Clasper.GraphClasper.IsSurgeryTube.sum`, `Clasper.GraphClasper.isSurgeryMap_sum`: its solid
  tori and the surgery on it.
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

/-! ### Indices -/

section Index

variable {a₁ b₁ c₁ e₁ a₂ b₂ c₂ e₂ : ℕ}

/-- An index of the first of two families is not an index of the second. -/
theorem castAdd_ne_natAdd {m n : ℕ} (i : Fin m) (j : Fin n) :
    Fin.castAdd n i ≠ Fin.natAdd m j := by
  intro h
  have h1 := congrArg Fin.val h
  rw [Fin.val_castAdd, Fin.val_natAdd] at h1
  omega

/-- The constituents of the first of two decomposed surfaces among the constituents of both. -/
def sumInl : Fin a₁ ⊕ Fin b₁ ⊕ Fin c₁ → Fin (a₁ + a₂) ⊕ Fin (b₁ + b₂) ⊕ Fin (c₁ + c₂) :=
  Sum.map (Fin.castAdd a₂) (Sum.map (Fin.castAdd b₂) (Fin.castAdd c₂))

/-- The constituents of the second of two decomposed surfaces among the constituents of both. -/
def sumInr : Fin a₂ ⊕ Fin b₂ ⊕ Fin c₂ → Fin (a₁ + a₂) ⊕ Fin (b₁ + b₂) ⊕ Fin (c₁ + c₂) :=
  Sum.map (Fin.natAdd a₁) (Sum.map (Fin.natAdd b₁) (Fin.natAdd c₁))

/-- The places for ends of edges of the first of two decomposed surfaces among the places of
both. -/
def placeInl : Fin a₁ ⊕ Fin b₁ ⊕ Fin c₁ × Fin 3 →
    Fin (a₁ + a₂) ⊕ Fin (b₁ + b₂) ⊕ Fin (c₁ + c₂) × Fin 3 :=
  Sum.map (Fin.castAdd a₂) (Sum.map (Fin.castAdd b₂) (Prod.map (Fin.castAdd c₂) id))

/-- The places for ends of edges of the second of two decomposed surfaces among the places of
both. -/
def placeInr : Fin a₂ ⊕ Fin b₂ ⊕ Fin c₂ × Fin 3 →
    Fin (a₁ + a₂) ⊕ Fin (b₁ + b₂) ⊕ Fin (c₁ + c₂) × Fin 3 :=
  Sum.map (Fin.natAdd a₁) (Sum.map (Fin.natAdd b₁) (Prod.map (Fin.natAdd c₁) id))

/-- Every constituent of the two decomposed surfaces is a constituent of the first or of the
second. -/
theorem forall_sumConstituent
    {motive : Fin (a₁ + a₂) ⊕ Fin (b₁ + b₂) ⊕ Fin (c₁ + c₂) → Prop}
    (h₁ : ∀ c, motive (sumInl c)) (h₂ : ∀ c, motive (sumInr c)) : ∀ c, motive c := by
  rintro (l | d | v)
  · induction l using Fin.addCases with
    | left i => exact h₁ (Sum.inl i)
    | right i => exact h₂ (Sum.inl i)
  · induction d using Fin.addCases with
    | left i => exact h₁ (Sum.inr (Sum.inl i))
    | right i => exact h₂ (Sum.inr (Sum.inl i))
  · induction v using Fin.addCases with
    | left i => exact h₁ (Sum.inr (Sum.inr i))
    | right i => exact h₂ (Sum.inr (Sum.inr i))

/-- Every place of the two decomposed surfaces is a place of the first or of the second. -/
theorem forall_sumPlace
    {motive : Fin (a₁ + a₂) ⊕ Fin (b₁ + b₂) ⊕ Fin (c₁ + c₂) × Fin 3 → Prop}
    (h₁ : ∀ x, motive (placeInl x)) (h₂ : ∀ x, motive (placeInr x)) : ∀ x, motive x := by
  rintro (l | d | ⟨v, k⟩)
  · induction l using Fin.addCases with
    | left i => exact h₁ (Sum.inl i)
    | right i => exact h₂ (Sum.inl i)
  · induction d using Fin.addCases with
    | left i => exact h₁ (Sum.inr (Sum.inl i))
    | right i => exact h₂ (Sum.inr (Sum.inl i))
  · induction v using Fin.addCases with
    | left i => exact h₁ (Sum.inr (Sum.inr (i, k)))
    | right i => exact h₂ (Sum.inr (Sum.inr (i, k)))

/-- Distinct constituents of the first surface are distinct constituents of both. -/
theorem sumInl_injective :
    Injective (sumInl : Fin a₁ ⊕ Fin b₁ ⊕ Fin c₁ →
      Fin (a₁ + a₂) ⊕ Fin (b₁ + b₂) ⊕ Fin (c₁ + c₂)) :=
  Sum.map_injective.2 ⟨Fin.castAdd_injective _ _,
    Sum.map_injective.2 ⟨Fin.castAdd_injective _ _, Fin.castAdd_injective _ _⟩⟩

/-- Distinct constituents of the second surface are distinct constituents of both. -/
theorem sumInr_injective :
    Injective (sumInr : Fin a₂ ⊕ Fin b₂ ⊕ Fin c₂ →
      Fin (a₁ + a₂) ⊕ Fin (b₁ + b₂) ⊕ Fin (c₁ + c₂)) :=
  Sum.map_injective.2 ⟨Fin.natAdd_injective _ _,
    Sum.map_injective.2 ⟨Fin.natAdd_injective _ _, Fin.natAdd_injective _ _⟩⟩

/-- A constituent of the first surface is not a constituent of the second. -/
theorem sumInl_ne_sumInr (c : Fin a₁ ⊕ Fin b₁ ⊕ Fin c₁) (c' : Fin a₂ ⊕ Fin b₂ ⊕ Fin c₂) :
    (sumInl c : Fin (a₁ + a₂) ⊕ Fin (b₁ + b₂) ⊕ Fin (c₁ + c₂)) ≠ sumInr c' := by
  rcases c with l | d | v <;> rcases c' with l' | d' | v' <;>
    simp [sumInl, sumInr, castAdd_ne_natAdd]

/-- Distinct places of the first surface are distinct places of both. -/
theorem placeInl_injective :
    Injective (placeInl : Fin a₁ ⊕ Fin b₁ ⊕ Fin c₁ × Fin 3 →
      Fin (a₁ + a₂) ⊕ Fin (b₁ + b₂) ⊕ Fin (c₁ + c₂) × Fin 3) :=
  Sum.map_injective.2 ⟨Fin.castAdd_injective _ _, Sum.map_injective.2
    ⟨Fin.castAdd_injective _ _, (Fin.castAdd_injective _ _).prodMap injective_id⟩⟩

/-- Distinct places of the second surface are distinct places of both. -/
theorem placeInr_injective :
    Injective (placeInr : Fin a₂ ⊕ Fin b₂ ⊕ Fin c₂ × Fin 3 →
      Fin (a₁ + a₂) ⊕ Fin (b₁ + b₂) ⊕ Fin (c₁ + c₂) × Fin 3) :=
  Sum.map_injective.2 ⟨Fin.natAdd_injective _ _, Sum.map_injective.2
    ⟨Fin.natAdd_injective _ _, (Fin.natAdd_injective _ _).prodMap injective_id⟩⟩

/-- The constituent at a place of the first surface. -/
theorem endConstituent_placeInl (x : Fin a₁ ⊕ Fin b₁ ⊕ Fin c₁ × Fin 3) :
    endConstituent (placeInl x : Fin (a₁ + a₂) ⊕ Fin (b₁ + b₂) ⊕ Fin (c₁ + c₂) × Fin 3) =
      sumInl (endConstituent x) := by
  rcases x with l | d | ⟨v, k⟩ <;> rfl

/-- The constituent at a place of the second surface. -/
theorem endConstituent_placeInr (x : Fin a₂ ⊕ Fin b₂ ⊕ Fin c₂ × Fin 3) :
    endConstituent (placeInr x : Fin (a₁ + a₂) ⊕ Fin (b₁ + b₂) ⊕ Fin (c₁ + c₂) × Fin 3) =
      sumInr (endConstituent x) := by
  rcases x with l | d | ⟨v, k⟩ <;> rfl

/-- The slot of a place of the first surface. -/
theorem endSlot_placeInl (x : Fin a₁ ⊕ Fin b₁ ⊕ Fin c₁ × Fin 3) :
    endSlot (placeInl x : Fin (a₁ + a₂) ⊕ Fin (b₁ + b₂) ⊕ Fin (c₁ + c₂) × Fin 3) =
      endSlot x := by
  rcases x with l | d | ⟨v, k⟩ <;> rfl

/-- The slot of a place of the second surface. -/
theorem endSlot_placeInr (x : Fin a₂ ⊕ Fin b₂ ⊕ Fin c₂ × Fin 3) :
    endSlot (placeInr x : Fin (a₁ + a₂) ⊕ Fin (b₁ + b₂) ⊕ Fin (c₁ + c₂) × Fin 3) =
      endSlot x := by
  rcases x with l | d | ⟨v, k⟩ <;> rfl

/-- The chart domain of a constituent of the first surface. -/
theorem chartDomain_sumInl (c : Fin a₁ ⊕ Fin b₁ ⊕ Fin c₁) :
    chartDomain (sumInl c : Fin (a₁ + a₂) ⊕ Fin (b₁ + b₂) ⊕ Fin (c₁ + c₂)) = chartDomain c := by
  rcases c with l | d | v <;> rfl

/-- The chart domain of a constituent of the second surface. -/
theorem chartDomain_sumInr (c : Fin a₂ ⊕ Fin b₂ ⊕ Fin c₂) :
    chartDomain (sumInr c : Fin (a₁ + a₂) ⊕ Fin (b₁ + b₂) ⊕ Fin (c₁ + c₂)) = chartDomain c := by
  rcases c with l | d | v <;> rfl

/-- A place at a constituent of the first decomposed surface is a place of the first. -/
theorem exists_placeInl_of_endConstituent
    {x : Fin (a₁ + a₂) ⊕ Fin (b₁ + b₂) ⊕ Fin (c₁ + c₂) × Fin 3} {c : Fin a₁ ⊕ Fin b₁ ⊕ Fin c₁}
    (h : endConstituent x = sumInl c) : ∃ y, x = placeInl y := by
  revert h
  refine forall_sumPlace (motive := fun x => endConstituent x = sumInl c → ∃ y, x = placeInl y)
    (fun y _ => ⟨y, rfl⟩) (fun y h => ?_) x
  rw [endConstituent_placeInr] at h
  exact absurd h.symm (sumInl_ne_sumInr _ _)

/-- A place at a constituent of the second decomposed surface is a place of the second. -/
theorem exists_placeInr_of_endConstituent
    {x : Fin (a₁ + a₂) ⊕ Fin (b₁ + b₂) ⊕ Fin (c₁ + c₂) × Fin 3} {c : Fin a₂ ⊕ Fin b₂ ⊕ Fin c₂}
    (h : endConstituent x = sumInr c) : ∃ y, x = placeInr y := by
  revert h
  refine forall_sumPlace (motive := fun x => endConstituent x = sumInr c → ∃ y, x = placeInr y)
    (fun y h => ?_) (fun y _ => ⟨y, rfl⟩) x
  rw [endConstituent_placeInl] at h
  exact absurd h (sumInl_ne_sumInr _ _)

/-- The places of two decomposed surfaces: those of the first or those of the second. -/
def placeSplit : Fin (a₁ + a₂) ⊕ Fin (b₁ + b₂) ⊕ Fin (c₁ + c₂) × Fin 3 ≃
    (Fin a₁ ⊕ Fin b₁ ⊕ Fin c₁ × Fin 3) ⊕ (Fin a₂ ⊕ Fin b₂ ⊕ Fin c₂ × Fin 3) where
  toFun := Sum.elim (Fin.addCases (fun i => Sum.inl (Sum.inl i)) fun i => Sum.inr (Sum.inl i))
    (Sum.elim
      (Fin.addCases (fun i => Sum.inl (Sum.inr (Sum.inl i))) fun i => Sum.inr (Sum.inr (Sum.inl i)))
      fun vk => Fin.addCases (fun i => Sum.inl (Sum.inr (Sum.inr (i, vk.2))))
        (fun i => Sum.inr (Sum.inr (Sum.inr (i, vk.2)))) vk.1)
  invFun := Sum.elim placeInl placeInr
  left_inv := by
    refine forall_sumPlace (fun x => ?_) (fun x => ?_)
    · rcases x with l | d | ⟨v, k⟩ <;> simp [placeInl]
    · rcases x with l | d | ⟨v, k⟩ <;> simp [placeInr, placeInl]
  right_inv := by
    rintro (x | x)
    · rcases x with l | d | ⟨v, k⟩ <;> simp [placeInl]
    · rcases x with l | d | ⟨v, k⟩ <;> simp [placeInr]

/-- A place of the first surface, among the places of both, is recognised as such. -/
theorem placeSplit_placeInl (x : Fin a₁ ⊕ Fin b₁ ⊕ Fin c₁ × Fin 3) :
    (placeSplit (placeInl x) :
      (Fin a₁ ⊕ Fin b₁ ⊕ Fin c₁ × Fin 3) ⊕ (Fin a₂ ⊕ Fin b₂ ⊕ Fin c₂ × Fin 3)) = Sum.inl x :=
  placeSplit.apply_symm_apply (Sum.inl x)

/-- A place of the second surface, among the places of both, is recognised as such. -/
theorem placeSplit_placeInr (x : Fin a₂ ⊕ Fin b₂ ⊕ Fin c₂ × Fin 3) :
    (placeSplit (placeInr x) :
      (Fin a₁ ⊕ Fin b₁ ⊕ Fin c₁ × Fin 3) ⊕ (Fin a₂ ⊕ Fin b₂ ⊕ Fin c₂ × Fin 3)) = Sum.inr x :=
  placeSplit.apply_symm_apply (Sum.inr x)

/-- The ends of the edges of two decomposed surfaces: those of the first or those of the
second. -/
def edgeSplit : Fin (e₁ + e₂) × Bool ≃ Fin e₁ × Bool ⊕ Fin e₂ × Bool where
  toFun x := Fin.addCases (fun i => Sum.inl (i, x.2)) (fun i => Sum.inr (i, x.2)) x.1
  invFun := Sum.elim (fun y => (Fin.castAdd e₂ y.1, y.2)) fun y => (Fin.natAdd e₁ y.1, y.2)
  left_inv := by
    rintro ⟨e, b⟩
    induction e using Fin.addCases with
    | left i => simp
    | right i => simp
  right_inv := by
    rintro (⟨e, b⟩ | ⟨e, b⟩) <;> simp

/-- The incidences of two decomposed surfaces together. -/
def sumEnds (ends₁ : Fin a₁ ⊕ Fin b₁ ⊕ Fin c₁ × Fin 3 ≃ Fin e₁ × Bool)
    (ends₂ : Fin a₂ ⊕ Fin b₂ ⊕ Fin c₂ × Fin 3 ≃ Fin e₂ × Bool) :
    Fin (a₁ + a₂) ⊕ Fin (b₁ + b₂) ⊕ Fin (c₁ + c₂) × Fin 3 ≃ Fin (e₁ + e₂) × Bool :=
  placeSplit.trans ((Equiv.sumCongr ends₁ ends₂).trans edgeSplit.symm)

/-- The end of an edge at a place of the first surface: the end in the first surface. -/
theorem sumEnds_placeInl (ends₁ : Fin a₁ ⊕ Fin b₁ ⊕ Fin c₁ × Fin 3 ≃ Fin e₁ × Bool)
    (ends₂ : Fin a₂ ⊕ Fin b₂ ⊕ Fin c₂ × Fin 3 ≃ Fin e₂ × Bool)
    (x : Fin a₁ ⊕ Fin b₁ ⊕ Fin c₁ × Fin 3) :
    sumEnds ends₁ ends₂ (placeInl x) = (Fin.castAdd e₂ (ends₁ x).1, (ends₁ x).2) := by
  show edgeSplit.symm (Equiv.sumCongr ends₁ ends₂ (placeSplit (placeInl x))) = _
  rw [placeSplit_placeInl]
  rfl

/-- The end of an edge at a place of the second surface: the end in the second surface. -/
theorem sumEnds_placeInr (ends₁ : Fin a₁ ⊕ Fin b₁ ⊕ Fin c₁ × Fin 3 ≃ Fin e₁ × Bool)
    (ends₂ : Fin a₂ ⊕ Fin b₂ ⊕ Fin c₂ × Fin 3 ≃ Fin e₂ × Bool)
    (x : Fin a₂ ⊕ Fin b₂ ⊕ Fin c₂ × Fin 3) :
    sumEnds ends₁ ends₂ (placeInr x) = (Fin.natAdd e₁ (ends₂ x).1, (ends₂ x).2) := by
  show edgeSplit.symm (Equiv.sumCongr ends₁ ends₂ (placeSplit (placeInr x))) = _
  rw [placeSplit_placeInr]
  rfl

variable {M : Type*}

/-- The charts of two decomposed surfaces together. -/
def sumChart (χ₁ : Fin a₁ ⊕ Fin b₁ ⊕ Fin c₁ → ℝ × ℂ → M)
    (χ₂ : Fin a₂ ⊕ Fin b₂ ⊕ Fin c₂ → ℝ × ℂ → M) :
    Fin (a₁ + a₂) ⊕ Fin (b₁ + b₂) ⊕ Fin (c₁ + c₂) → ℝ × ℂ → M :=
  Sum.elim (Fin.append (fun i => χ₁ (Sum.inl i)) fun i => χ₂ (Sum.inl i))
    (Sum.elim (Fin.append (fun i => χ₁ (Sum.inr (Sum.inl i))) fun i => χ₂ (Sum.inr (Sum.inl i)))
      (Fin.append (fun i => χ₁ (Sum.inr (Sum.inr i))) fun i => χ₂ (Sum.inr (Sum.inr i))))

/-- The chart of a constituent of the first surface. -/
theorem sumChart_sumInl (χ₁ : Fin a₁ ⊕ Fin b₁ ⊕ Fin c₁ → ℝ × ℂ → M)
    (χ₂ : Fin a₂ ⊕ Fin b₂ ⊕ Fin c₂ → ℝ × ℂ → M) (c : Fin a₁ ⊕ Fin b₁ ⊕ Fin c₁) :
    sumChart χ₁ χ₂ (sumInl c) = χ₁ c := by
  rcases c with l | d | v <;> simp [sumChart, sumInl]

/-- The chart of a constituent of the second surface. -/
theorem sumChart_sumInr (χ₁ : Fin a₁ ⊕ Fin b₁ ⊕ Fin c₁ → ℝ × ℂ → M)
    (χ₂ : Fin a₂ ⊕ Fin b₂ ⊕ Fin c₂ → ℝ × ℂ → M) (c : Fin a₂ ⊕ Fin b₂ ⊕ Fin c₂) :
    sumChart χ₁ χ₂ (sumInr c) = χ₂ c := by
  rcases c with l | d | v <;> simp [sumChart, sumInr]

/-- The solid tori of two families together, indexed by the ends of the edges of both. -/
def sumTube (κ₁ : Fin e₁ × Bool → ℝ × ℂ → M) (κ₂ : Fin e₂ × Bool → ℝ × ℂ → M) :
    Fin (e₁ + e₂) × Bool → ℝ × ℂ → M :=
  fun x => Sum.elim κ₁ κ₂ (edgeSplit x)

/-- The solid torus at an end of an edge of the first family. -/
theorem sumTube_castAdd (κ₁ : Fin e₁ × Bool → ℝ × ℂ → M) (κ₂ : Fin e₂ × Bool → ℝ × ℂ → M)
    (e : Fin e₁) (b : Bool) : sumTube κ₁ κ₂ (Fin.castAdd e₂ e, b) = κ₁ (e, b) := by
  simp [sumTube, edgeSplit]

/-- The solid torus at an end of an edge of the second family. -/
theorem sumTube_natAdd (κ₁ : Fin e₁ × Bool → ℝ × ℂ → M) (κ₂ : Fin e₂ × Bool → ℝ × ℂ → M)
    (e : Fin e₂) (b : Bool) : sumTube κ₁ κ₂ (Fin.natAdd e₁ e, b) = κ₂ (e, b) := by
  simp [sumTube, edgeSplit]

/-- The union of two families of sets, the first followed by the second. -/
theorem iUnion_append {m n : ℕ} (u : Fin m → Set M) (v : Fin n → Set M) :
    ⋃ i, Fin.append u v i = (⋃ i, u i) ∪ ⋃ j, v j := by
  ext x
  simp only [mem_iUnion, mem_union]
  constructor
  · rintro ⟨i, hi⟩
    induction i using Fin.addCases with
    | left i => exact Or.inl ⟨i, by rwa [Fin.append_left] at hi⟩
    | right i => exact Or.inr ⟨i, by rwa [Fin.append_right] at hi⟩
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact ⟨Fin.castAdd n i, by rwa [Fin.append_left]⟩
    · exact ⟨Fin.natAdd m i, by rwa [Fin.append_right]⟩

end Index

/-! ### Two atlases -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- **Two atlases with disjoint images form an atlas.**  If two decomposed surfaces have atlases
of star charts in standard position with respect to the same set, and no chart of the first
meets a chart of the second, then the charts of both form an atlas of the two surfaces taken
together: the pieces of the first followed by the pieces of the second. -/
theorem IsAtlas.sum {nl₁ nd₁ nn₁ ne₁ nl₂ nd₂ nn₂ ne₂ : ℕ}
    {leaf₁ : Fin nl₁ → Set M} {diskLeaf₁ : Fin nd₁ → Set M} {node₁ : Fin nn₁ → Set M}
    {edge₁ : Fin ne₁ → Set M} {ends₁ : Fin nl₁ ⊕ Fin nd₁ ⊕ Fin nn₁ × Fin 3 ≃ Fin ne₁ × Bool}
    {twist₁ : Fin ne₁ → Bool} {χ₁ : Fin nl₁ ⊕ Fin nd₁ ⊕ Fin nn₁ → ℝ × ℂ → M}
    {leaf₂ : Fin nl₂ → Set M} {diskLeaf₂ : Fin nd₂ → Set M} {node₂ : Fin nn₂ → Set M}
    {edge₂ : Fin ne₂ → Set M} {ends₂ : Fin nl₂ ⊕ Fin nd₂ ⊕ Fin nn₂ × Fin 3 ≃ Fin ne₂ × Bool}
    {twist₂ : Fin ne₂ → Bool} {χ₂ : Fin nl₂ ⊕ Fin nd₂ ⊕ Fin nn₂ → ℝ × ℂ → M}
    (h₁ : IsAtlas o γ leaf₁ diskLeaf₁ node₁ edge₁ ends₁ twist₁ χ₁)
    (h₂ : IsAtlas o γ leaf₂ diskLeaf₂ node₂ edge₂ ends₂ twist₂ χ₂)
    (hd : ∀ c p c' p', p ∈ chartDomain c → p' ∈ chartDomain c' → χ₁ c p ≠ χ₂ c' p') :
    IsAtlas o γ (Fin.append leaf₁ leaf₂) (Fin.append diskLeaf₁ diskLeaf₂)
      (Fin.append node₁ node₂) (Fin.append edge₁ edge₂) (sumEnds ends₁ ends₂)
      (Fin.append twist₁ twist₂) (sumChart χ₁ χ₂) := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := h₁
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ := h₂
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine forall_sumConstituent (fun c => ?_) (fun c => ?_)
    · rw [sumChart_sumInl, chartDomain_sumInl]
      exact p1 c
    · rw [sumChart_sumInr, chartDomain_sumInr]
      exact q1 c
  · refine forall_sumConstituent (fun c => ?_) (fun c => ?_)
    · rw [sumChart_sumInl, chartDomain_sumInl]
      exact p2 c
    · rw [sumChart_sumInr, chartDomain_sumInr]
      exact q2 c
  · intro l
    induction l using Fin.addCases with
    | left i =>
      show _ = sumChart χ₁ χ₂ (sumInl (Sum.inl i)) '' stdAnnulus
      rw [Fin.append_left, sumChart_sumInl]
      exact p3 i
    | right i =>
      show _ = sumChart χ₁ χ₂ (sumInr (Sum.inl i)) '' stdAnnulus
      rw [Fin.append_right, sumChart_sumInr]
      exact q3 i
  · intro d
    induction d using Fin.addCases with
    | left i =>
      show _ = sumChart χ₁ χ₂ (sumInl (Sum.inr (Sum.inl i))) '' stdDisc
      rw [Fin.append_left, sumChart_sumInl]
      exact p4 i
    | right i =>
      show _ = sumChart χ₁ χ₂ (sumInr (Sum.inr (Sum.inl i))) '' stdDisc
      rw [Fin.append_right, sumChart_sumInr]
      exact q4 i
  · intro v
    induction v using Fin.addCases with
    | left i =>
      show _ = sumChart χ₁ χ₂ (sumInl (Sum.inr (Sum.inr i))) '' stdDisc
      rw [Fin.append_left, sumChart_sumInl]
      exact p5 i
    | right i =>
      show _ = sumChart χ₁ χ₂ (sumInr (Sum.inr (Sum.inr i))) '' stdDisc
      rw [Fin.append_right, sumChart_sumInr]
      exact q5 i
  · refine forall_sumPlace (fun x => ?_) (fun x => ?_)
    · rw [sumEnds_placeInl, endConstituent_placeInl, endSlot_placeInl, sumChart_sumInl]
      show Fin.append edge₁ edge₂ (Fin.castAdd ne₂ (ends₁ x).1) = _
      rw [Fin.append_left]
      exact p6 x
    · rw [sumEnds_placeInr, endConstituent_placeInr, endSlot_placeInr, sumChart_sumInr]
      show Fin.append edge₁ edge₂ (Fin.natAdd ne₁ (ends₂ x).1) = _
      rw [Fin.append_right]
      exact q6 x
  · refine forall_sumConstituent
      (fun c => forall_sumConstituent (fun c' => ?_) (fun c' => ?_))
      (fun c => forall_sumConstituent (fun c' => ?_) (fun c' => ?_))
    · intro p p' hp hp'
      rw [chartDomain_sumInl] at hp hp'
      rw [sumChart_sumInl, sumChart_sumInl, p7 c c' p p' hp hp']
      refine or_congr (and_congr_left' sumInl_injective.eq_iff.symm) ⟨?_, ?_⟩
      · rintro ⟨x, y, hxy, he, hx, hy, q, hq, e1, e2⟩
        refine ⟨placeInl x, placeInl y, placeInl_injective.ne hxy, ?_, ?_, ?_, q, hq, ?_, ?_⟩
        · rw [sumEnds_placeInl, sumEnds_placeInl]
          exact congrArg (Fin.castAdd ne₂) he
        · rw [endConstituent_placeInl, hx]
        · rw [endConstituent_placeInl, hy]
        · rw [endSlot_placeInl]
          exact e1
        · rw [endSlot_placeInl, sumEnds_placeInl]
          show p' = slotRot (endSlot y)
            (stdFlip (Fin.append twist₁ twist₂ (Fin.castAdd ne₂ (ends₁ x).1)) q)
          rw [Fin.append_left]
          exact e2
      · rintro ⟨X, Y, hXY, he, hX, hY, q, hq, e1, e2⟩
        obtain ⟨x, rfl⟩ := exists_placeInl_of_endConstituent hX
        obtain ⟨y, rfl⟩ := exists_placeInl_of_endConstituent hY
        rw [sumEnds_placeInl, sumEnds_placeInl] at he
        rw [endConstituent_placeInl] at hX hY
        rw [endSlot_placeInl] at e1
        rw [endSlot_placeInl, sumEnds_placeInl] at e2
        have e2' : p' = slotRot (endSlot y)
            (stdFlip (Fin.append twist₁ twist₂ (Fin.castAdd ne₂ (ends₁ x).1)) q) := e2
        rw [Fin.append_left] at e2'
        exact ⟨x, y, fun h => hXY (congrArg placeInl h), Fin.castAdd_injective _ _ he,
          sumInl_injective hX, sumInl_injective hY, q, hq, e1, e2'⟩
    · intro p p' hp hp'
      rw [chartDomain_sumInl] at hp
      rw [chartDomain_sumInr] at hp'
      rw [sumChart_sumInl, sumChart_sumInr]
      constructor
      · intro h
        exact absurd h (hd c p c' p' hp hp')
      · rintro (⟨h, -⟩ | ⟨X, Y, -, he, hX, hY, -⟩)
        · exact absurd h (sumInl_ne_sumInr c c')
        · obtain ⟨x, rfl⟩ := exists_placeInl_of_endConstituent hX
          obtain ⟨y, rfl⟩ := exists_placeInr_of_endConstituent hY
          rw [sumEnds_placeInl, sumEnds_placeInr] at he
          exact absurd he (castAdd_ne_natAdd _ _)
    · intro p p' hp hp'
      rw [chartDomain_sumInr] at hp
      rw [chartDomain_sumInl] at hp'
      rw [sumChart_sumInr, sumChart_sumInl]
      constructor
      · intro h
        exact absurd h.symm (hd c' p' c p hp' hp)
      · rintro (⟨h, -⟩ | ⟨X, Y, -, he, hX, hY, -⟩)
        · exact absurd h.symm (sumInl_ne_sumInr c' c)
        · obtain ⟨x, rfl⟩ := exists_placeInr_of_endConstituent hX
          obtain ⟨y, rfl⟩ := exists_placeInl_of_endConstituent hY
          rw [sumEnds_placeInr, sumEnds_placeInl] at he
          exact absurd he.symm (castAdd_ne_natAdd _ _)
    · intro p p' hp hp'
      rw [chartDomain_sumInr] at hp hp'
      rw [sumChart_sumInr, sumChart_sumInr, q7 c c' p p' hp hp']
      refine or_congr (and_congr_left' sumInr_injective.eq_iff.symm) ⟨?_, ?_⟩
      · rintro ⟨x, y, hxy, he, hx, hy, q, hq, e1, e2⟩
        refine ⟨placeInr x, placeInr y, placeInr_injective.ne hxy, ?_, ?_, ?_, q, hq, ?_, ?_⟩
        · rw [sumEnds_placeInr, sumEnds_placeInr]
          exact congrArg (Fin.natAdd ne₁) he
        · rw [endConstituent_placeInr, hx]
        · rw [endConstituent_placeInr, hy]
        · rw [endSlot_placeInr]
          exact e1
        · rw [endSlot_placeInr, sumEnds_placeInr]
          show p' = slotRot (endSlot y)
            (stdFlip (Fin.append twist₁ twist₂ (Fin.natAdd ne₁ (ends₂ x).1)) q)
          rw [Fin.append_right]
          exact e2
      · rintro ⟨X, Y, hXY, he, hX, hY, q, hq, e1, e2⟩
        obtain ⟨x, rfl⟩ := exists_placeInr_of_endConstituent hX
        obtain ⟨y, rfl⟩ := exists_placeInr_of_endConstituent hY
        rw [sumEnds_placeInr, sumEnds_placeInr] at he
        rw [endConstituent_placeInr] at hX hY
        rw [endSlot_placeInr] at e1
        rw [endSlot_placeInr, sumEnds_placeInr] at e2
        have e2' : p' = slotRot (endSlot y)
            (stdFlip (Fin.append twist₁ twist₂ (Fin.natAdd ne₁ (ends₂ x).1)) q) := e2
        rw [Fin.append_right] at e2'
        exact ⟨x, y, fun h => hXY (congrArg placeInr h), Fin.natAdd_injective _ _ he,
          sumInr_injective hX, sumInr_injective hY, q, hq, e1, e2'⟩
  · intro l
    induction l using Fin.addCases with
    | left i =>
      intro p hp
      show sumChart χ₁ χ₂ (sumInl (Sum.inl i)) p ∉ γ
      rw [sumChart_sumInl]
      exact p8 i p hp
    | right i =>
      intro p hp
      show sumChart χ₁ χ₂ (sumInr (Sum.inl i)) p ∉ γ
      rw [sumChart_sumInr]
      exact q8 i p hp
  · intro v
    induction v using Fin.addCases with
    | left i =>
      intro p hp
      show sumChart χ₁ χ₂ (sumInl (Sum.inr (Sum.inr i))) p ∉ γ
      rw [sumChart_sumInl]
      exact p9 i p hp
    | right i =>
      intro p hp
      show sumChart χ₁ χ₂ (sumInr (Sum.inr (Sum.inr i))) p ∉ γ
      rw [sumChart_sumInr]
      exact q9 i p hp
  · intro d
    induction d using Fin.addCases with
    | left i =>
      show ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧ ∀ p ∈ diskLeafDomain,
        sumChart χ₁ χ₂ (sumInl (Sum.inr (Sum.inl i))) p ∈ γ ↔ p.2 ∈ F
      rw [sumChart_sumInl]
      exact p10 i
    | right i =>
      show ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧ ∀ p ∈ diskLeafDomain,
        sumChart χ₁ χ₂ (sumInr (Sum.inr (Sum.inl i))) p ∈ γ ↔ p.2 ∈ F
      rw [sumChart_sumInr]
      exact q10 i

/-! ### The union of two graph claspers -/

namespace GraphClasper

/-- The solid tori of a system of solid tori of a graph clasper lie in the neighbourhood of the
clasper that the atlas covers. -/
theorem IsSurgeryTube.apply_mem {G : GraphClasper o γ} {N : Set M}
    {κ : Fin G.numEdges × Bool → ℝ × ℂ → M} (h : G.IsSurgeryTube N κ)
    (x : Fin G.numEdges × Bool) (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) : κ x (t, w) ∈ N := by
  obtain ⟨ends, twist, χ, -, rfl, hκ⟩ := h
  obtain ⟨y, rfl⟩ := ends.surjective x
  rw [hκ y t w hw]
  exact mem_iUnion.2 ⟨_, mem_image_of_mem _
    (slotRot_stdTube_mem_chartDomain_of_norm_le_two y t (hw.trans (by norm_num)))⟩

/-- The surface of a graph clasper lies in the neighbourhood that an atlas covers. -/
theorem IsSurgeryTube.carrier_subset_tube {G : GraphClasper o γ} {N : Set M}
    {κ : Fin G.numEdges × Bool → ℝ × ℂ → M} (h : G.IsSurgeryTube N κ) : G.carrier ⊆ N := by
  obtain ⟨ends, twist, χ, hχ, rfl, -⟩ := h
  intro y hy
  have hy' : y ∈ ⋃ c, χ c '' stdStar c := by
    rw [hχ.iUnion_image_stdStar]
    exact hy
  obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 hy'
  exact mem_iUnion.2 ⟨c, p, stdStar_subset_chartDomain c hp, rfl⟩

/-- The neighbourhood of a graph clasper that an atlas covers is open. -/
theorem IsSurgeryTube.isOpen {G : GraphClasper o γ} {N : Set M}
    {κ : Fin G.numEdges × Bool → ℝ × ℂ → M} (h : G.IsSurgeryTube N κ) : IsOpen N := by
  obtain ⟨ends, twist, χ, hχ, rfl, -⟩ := h
  exact hχ.isOpen_iUnion_image

/-- **The union of two graph claspers** for the same set which have atlases covering disjoint
neighbourhoods: the leaves, disk-leaves, nodes and edges of the first, followed by those of the
second. -/
def sum (G₁ G₂ : GraphClasper o γ)
    (h : ∃ (N₁ : Set M) (κ₁ : Fin G₁.numEdges × Bool → ℝ × ℂ → M) (N₂ : Set M)
      (κ₂ : Fin G₂.numEdges × Bool → ℝ × ℂ → M),
      G₁.IsSurgeryTube N₁ κ₁ ∧ G₂.IsSurgeryTube N₂ κ₂ ∧ Disjoint N₁ N₂) : GraphClasper o γ where
  numLeaves := G₁.numLeaves + G₂.numLeaves
  numDiskLeaves := G₁.numDiskLeaves + G₂.numDiskLeaves
  numNodes := G₁.numNodes + G₂.numNodes
  numEdges := G₁.numEdges + G₂.numEdges
  leaf := Fin.append G₁.leaf G₂.leaf
  diskLeaf := Fin.append G₁.diskLeaf G₂.diskLeaf
  node := Fin.append G₁.node G₂.node
  edge := Fin.append G₁.edge G₂.edge
  exists_atlas' := by
    obtain ⟨N₁, κ₁, N₂, κ₂, ⟨ends₁, twist₁, χ₁, hχ₁, hN₁, -⟩, ⟨ends₂, twist₂, χ₂, hχ₂, hN₂, -⟩,
      hd⟩ := h
    refine ⟨sumEnds ends₁ ends₂, Fin.append twist₁ twist₂, sumChart χ₁ χ₂,
      hχ₁.sum hχ₂ fun c p c' p' hp hp' heq => ?_⟩
    exact disjoint_left.1 hd (by rw [hN₁]; exact mem_iUnion.2 ⟨c, p, hp, rfl⟩)
      (by rw [hN₂]; exact mem_iUnion.2 ⟨c', p', hp', heq.symm⟩)

variable {G₁ G₂ : GraphClasper o γ}
  (h : ∃ (N₁ : Set M) (κ₁ : Fin G₁.numEdges × Bool → ℝ × ℂ → M) (N₂ : Set M)
    (κ₂ : Fin G₂.numEdges × Bool → ℝ × ℂ → M),
    G₁.IsSurgeryTube N₁ κ₁ ∧ G₂.IsSurgeryTube N₂ κ₂ ∧ Disjoint N₁ N₂)

/-- The surface of the union of two graph claspers is the union of their surfaces. -/
theorem carrier_sum : (G₁.sum G₂ h).carrier = G₁.carrier ∪ G₂.carrier := by
  show (⋃ l, Fin.append G₁.leaf G₂.leaf l) ∪ (⋃ d, Fin.append G₁.diskLeaf G₂.diskLeaf d) ∪
    (⋃ v, Fin.append G₁.node G₂.node v) ∪ (⋃ e, Fin.append G₁.edge G₂.edge e) = _
  rw [iUnion_append, iUnion_append, iUnion_append, iUnion_append]
  ext x
  simp only [carrier, mem_union]
  tauto

/-- Systems of solid tori of two graph claspers, in disjoint neighbourhoods, form a system of
solid tori of the union of the two claspers, in the union of the neighbourhoods. -/
theorem IsSurgeryTube.sum {N₁ N₂ : Set M} {κ₁ : Fin G₁.numEdges × Bool → ℝ × ℂ → M}
    {κ₂ : Fin G₂.numEdges × Bool → ℝ × ℂ → M} (h₁ : G₁.IsSurgeryTube N₁ κ₁)
    (h₂ : G₂.IsSurgeryTube N₂ κ₂) (hd : Disjoint N₁ N₂) :
    (G₁.sum G₂ h).IsSurgeryTube (N₁ ∪ N₂) (sumTube κ₁ κ₂) := by
  obtain ⟨ends₁, twist₁, χ₁, hχ₁, hN₁, hκ₁⟩ := h₁
  obtain ⟨ends₂, twist₂, χ₂, hχ₂, hN₂, hκ₂⟩ := h₂
  show ∃ (ends : Fin (G₁.numLeaves + G₂.numLeaves) ⊕ Fin (G₁.numDiskLeaves + G₂.numDiskLeaves) ⊕
      Fin (G₁.numNodes + G₂.numNodes) × Fin 3 ≃ Fin (G₁.numEdges + G₂.numEdges) × Bool)
      (twist : Fin (G₁.numEdges + G₂.numEdges) → Bool)
      (χ : Fin (G₁.numLeaves + G₂.numLeaves) ⊕ Fin (G₁.numDiskLeaves + G₂.numDiskLeaves) ⊕
        Fin (G₁.numNodes + G₂.numNodes) → ℝ × ℂ → M),
    IsAtlas o γ (Fin.append G₁.leaf G₂.leaf) (Fin.append G₁.diskLeaf G₂.diskLeaf)
      (Fin.append G₁.node G₂.node) (Fin.append G₁.edge G₂.edge) ends twist χ ∧
    N₁ ∪ N₂ = ⋃ c, χ c '' chartDomain c ∧
    ∀ x t w, ‖w‖ ≤ 1 → sumTube κ₁ κ₂ (ends x) (t, w) =
      χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w)))
  refine ⟨sumEnds ends₁ ends₂, Fin.append twist₁ twist₂, sumChart χ₁ χ₂,
    hχ₁.sum hχ₂ fun c p c' p' hp hp' heq => ?_, ?_, ?_⟩
  · exact disjoint_left.1 hd (by rw [hN₁]; exact mem_iUnion.2 ⟨c, p, hp, rfl⟩)
      (by rw [hN₂]; exact mem_iUnion.2 ⟨c', p', hp', heq.symm⟩)
  · ext y
    constructor
    · rintro (hy | hy)
      · rw [hN₁] at hy
        obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 hy
        exact mem_iUnion.2 ⟨sumInl c, p, by rw [chartDomain_sumInl]; exact hp,
          by rw [sumChart_sumInl]⟩
      · rw [hN₂] at hy
        obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 hy
        exact mem_iUnion.2 ⟨sumInr c, p, by rw [chartDomain_sumInr]; exact hp,
          by rw [sumChart_sumInr]⟩
    · intro hy
      obtain ⟨c, hc⟩ := mem_iUnion.1 hy
      revert hc
      refine forall_sumConstituent
        (motive := fun c => y ∈ sumChart χ₁ χ₂ c '' chartDomain c → y ∈ N₁ ∪ N₂)
        (fun c hc => ?_) (fun c hc => ?_) c
      · rw [sumChart_sumInl, chartDomain_sumInl] at hc
        exact Or.inl (by rw [hN₁]; exact mem_iUnion.2 ⟨c, hc⟩)
      · rw [sumChart_sumInr, chartDomain_sumInr] at hc
        exact Or.inr (by rw [hN₂]; exact mem_iUnion.2 ⟨c, hc⟩)
  · refine forall_sumPlace (fun x => ?_) (fun x => ?_)
    · intro t w hw
      rw [sumEnds_placeInl, endConstituent_placeInl, endSlot_placeInl, sumChart_sumInl,
        sumTube_castAdd]
      exact hκ₁ x t w hw
    · intro t w hw
      rw [sumEnds_placeInr, endConstituent_placeInr, endSlot_placeInr, sumChart_sumInr,
        sumTube_natAdd]
      exact hκ₂ x t w hw

/-- **Surgery on the union of two graph claspers.**  Let the maps `f₁` and `f₂` realise surgery
on the graph claspers `G₁` and `G₂` along systems of solid tori in disjoint neighbourhoods
`N₁` and `N₂`.  Then `f₂ ∘ f₁` realises surgery on the union of `G₁` and `G₂`. -/
theorem isSurgeryMap_sum [T2Space M] {N₁ N₂ : Set M}
    {κ₁ ν₁ : Fin G₁.numEdges × Bool → ℝ × ℂ → M} {κ₂ ν₂ : Fin G₂.numEdges × Bool → ℝ × ℂ → M}
    {f₁ f₂ : M → M} {K₁ K₂ : Set M}
    (hκ₁ : G₁.IsSurgeryTube N₁ κ₁) (hκ₂ : G₂.IsSurgeryTube N₂ κ₂) (hd : Disjoint N₁ N₂)
    (hK₁ : IsCompact K₁) (hK₁N : K₁ ⊆ N₁) (hf₁ : ∀ p, p ∉ K₁ → f₁ p = p)
    (hK₂ : IsCompact K₂) (hK₂N : K₂ ⊆ N₂) (hf₂ : ∀ p, p ∉ K₂ → f₂ p = p)
    (h₁ : IsTubeExchange o κ₁ ν₁ f₁) (h₂ : IsTubeExchange o κ₂ ν₂ f₂) :
    (G₁.sum G₂ h).IsSurgeryMap (f₂ ∘ f₁) := by
  have hfS : ∀ p, p ∉ N₁ → f₁ p = p := fun p hp => hf₁ p fun hpK => hp (hK₁N hpK)
  have hκ₁N : ∀ x (t : ℝ) (w : ℂ), ‖w‖ < 1 → κ₁ x (t, w) ∈ N₁ := fun x t w hw =>
    hκ₁.apply_mem x t hw.le
  have hκ₁' : ∀ x (t : ℝ) (w : ℂ), ‖w‖ < 1 → w ≠ 0 → κ₁ x (t, w) ∉ tubeCores κ₁ :=
    fun x t w hw h0 => hκ₁.apply_notMem_tubeCores x t h0 hw.le
  have hκ₂' : ∀ x (t : ℝ) (w : ℂ), ‖w‖ < 1 → w ≠ 0 → κ₂ x (t, w) ∉ tubeCores κ₂ :=
    fun x t w hw h0 => hκ₂.apply_notMem_tubeCores x t h0 hw.le
  have hex := h₁.comp h₂ hκ₁.isCompact_tubeCores.isClosed hκ₂.isCompact_tubeCores.isClosed hfS
    (fun x t => hκ₁N x t 0 (by simp)) (fun x q hq => h₁.nu_mem hfS hκ₁N hκ₁' x hq)
    (fun y t w hw hmem => disjoint_left.1 hd hmem (hκ₂.apply_mem y t hw.le)) hκ₂'
  refine isSurgeryMap_iff_exists_isTubeExchange.2 ⟨N₁ ∪ N₂, sumTube κ₁ κ₂,
    fun x => Sum.elim (fun x => f₂ ∘ ν₁ x) ν₂ (edgeSplit x), hκ₁.sum h hκ₂ hd,
    ⟨K₁ ∪ K₂, hK₁.union hK₂, union_subset_union hK₁N hK₂N, fun p hp => ?_⟩,
    hex.reindex edgeSplit⟩
  show f₂ (f₁ p) = p
  rw [hf₁ p fun h => hp (Or.inl h), hf₂ p fun h => hp (Or.inr h)]

end GraphClasper

end Clasper
