import Canon.CobordismLow.DimensionOne.Proofs.Cells.Levels
import Canon.CobordismLow.DimensionOne.Proofs.Lists.Degeneracy
import Canon.CobordismLow.DimensionOne.Proofs.Lists.Pairing

/-!
# Families with few components

Auxiliary facts for attaching cells: a family with one component is determined by its shape and
has no automorphisms, and components come from their cores along maps of levels.

## Main results

* `CobordismLow.DimensionOne.Lists.Family.nonempty_hom_of_single`: families of one component.
* `CobordismLow.DimensionOne.Lists.exists_pieces_eq_shape`: components from their cores.
* `CobordismLow.DimensionOne.Lists.exists_comp_faceMap`: maps of levels missing a level.
-/

open CategoryTheory

namespace CobordismLow.DimensionOne.Lists

variable {α : Type*} {k k' m m' : ℕ}

/-- A component without names is its own shape. -/
theorem shape_unit (l : List (Crossing k Unit)) : shape l = l :=
  (List.map_congr_left fun _ _ ↦ rfl).trans (List.map_id l)

/-- A component comes from its core along a map of levels, up to names. -/
theorem exists_pieces_eq_shape {l : List (Crossing k α)} (hl : IsList l) {K : ℕ}
    (hK : (turns l).toFinset.card = K) :
    ∃ θ : Fin (k + 1) →o Fin (K + 1), pieces θ (word K (core l).1 (core l).2) = [shape l] := by
  subst hK
  exact ⟨usedMap k (turns l).toFinset, pieces_usedMap hl⟩

/-- A map of levels which misses a level factors through the other levels. -/
theorem exists_comp_faceMap (θ : Fin (k' + 1) →o Fin (k + 2)) {j : Fin (k + 2)}
    (h : ∀ x, θ x ≠ j) : ∃ θ' : Fin (k' + 1) →o Fin (k + 1), θ = (faceMap j).comp θ' := by
  choose f hf using fun x ↦ Fin.exists_succAbove_eq (h x)
  refine ⟨⟨f, fun x y hxy ↦ ?_⟩, OrderHom.ext _ _ (funext fun x ↦ (hf x).symm)⟩
  exact (Fin.strictMono_succAbove j).le_iff_le.1 ((hf x).symm ▸ (hf y).symm ▸ θ.monotone hxy)

namespace Family

variable {F G : Family m k}

/-- A family has at most one component exactly when any two of its components agree. -/
theorem size_le_one_iff :
    F.size ≤ 1 ↔ ∀ β, ∀ l ∈ F.lists β, ∀ β', ∀ l' ∈ F.lists β', β = β' ∧ l = l' := by
  rw [size, ← Finset.card_sigma, Finset.card_le_one]
  constructor
  · intro h β l hl β' l' hl'
    have := h ⟨β, l⟩ (by simp [hl]) ⟨β', l'⟩ (by simp [hl'])
    simpa using this
  · rintro h ⟨β, l⟩ hl ⟨β', l'⟩ hl'
    obtain ⟨rfl, rfl⟩ := h β l (by simpa using hl) β' l' (by simpa using hl')
    rfl

/-- A family with at most one component has no automorphisms. -/
theorem subsingleton_end (h : F.size ≤ 1) : Subsingleton (F ⟶ F) :=
  have : ∀ i, Subsingleton {l // l ∈ F.lists i} := fun i ↦
    ⟨fun x y ↦ Subtype.ext (size_le_one_iff.1 h i x.1 x.2 i y.1 y.2).2⟩
  homEquiv.injective.subsingleton (α := F ⟶ F) (β := {e : ∀ i,
    {l // l ∈ F.lists i} ≃ {l // l ∈ F.lists i} // ∀ i l, shape (e i l).1 = shape l.1})

/-- Families of one component with the same label and shape are isomorphic. -/
theorem nonempty_hom_of_single (hF : F.size ≤ 1) (hG : G.size ≤ 1) {β : Fin m}
    {l c : List (Pt k)} (hl : l ∈ F.lists β) (hc : c ∈ G.lists β) (h : shape c = shape l) :
    Nonempty (F ⟶ G) := by
  have hG' := size_le_one_iff.1 hG
  have hF' := size_le_one_iff.1 hF
  let e : ∀ i, {x // x ∈ F.lists i} ≃ {x // x ∈ G.lists i} := fun i ↦
    { toFun := fun x ↦ ⟨c, (hF' i x.1 x.2 β l hl).1.symm ▸ hc⟩
      invFun := fun x ↦ ⟨l, (hG' i x.1 x.2 β c hc).1.symm ▸ hl⟩
      left_inv := fun x ↦ Subtype.ext (hF' i x.1 x.2 β l hl).2.symm
      right_inv := fun x ↦ Subtype.ext (hG' i x.1 x.2 β c hc).2.symm }
  exact ⟨homEquiv.symm ⟨e, fun i x ↦ h.trans (congrArg shape (hF' i x.1 x.2 β l hl).2.symm)⟩⟩

/-- A family all whose components are one list with one label has at most one component. -/
theorem size_le_one_of_forall {β : Fin m} {l : List (Pt k)}
    (h : ∀ i, ∀ x ∈ F.lists i, i = β ∧ x = l) : F.size ≤ 1 :=
  size_le_one_iff.2 fun i x hx i' x' hx' ↦
    ⟨(h i x hx).1.trans (h i' x' hx').1.symm, (h i x hx).2.trans (h i' x' hx').2.symm⟩

end Family

end CobordismLow.DimensionOne.Lists
