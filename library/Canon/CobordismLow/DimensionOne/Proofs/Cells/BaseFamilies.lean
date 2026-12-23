import Canon.CobordismLow.DimensionOne.Proofs.Cells.Levels
import Canon.CobordismLow.DimensionOne.Proofs.Cells.PairModel

/-!
# Images of a pairing by their components

A family of straight components and caps with at most one component is an image of a pairing.
With more components it is one exactly when there are two, straight of the two signs.

## Main results

* `CobordismLow.DimensionOne.Cells.mem_pairClass_of_size_le_one`: families with one component.
* `CobordismLow.DimensionOne.Cells.shapes_of_mem_pairClass`,
  `mem_pairClass_of_shapes`: families with more components.
-/

open CategoryTheory Simplicial Opposite HigherCat

namespace CobordismLow.DimensionOne.Cells

open Lists

variable {m k : ℕ}

/-- The components of a family with their labels. -/
def components (F : Family m k) : Finset (Σ _ : Fin m, List (Pt k)) :=
  Finset.univ.sigma F.lists

/-- The components with labels are counted by the size. -/
theorem card_components (F : Family m k) : (components F).card = F.size :=
  Finset.card_sigma _ _

/-- Membership in the components with their labels. -/
theorem mem_components {F : Family m k} {i : Fin m} {l : List (Pt k)} :
    (⟨i, l⟩ : Σ _ : Fin m, List (Pt k)) ∈ components F ↔ l ∈ F.lists i := by
  simp [components]

/-- The only map of levels to one level. -/
def toPoint (k : ℕ) : Fin (k + 1) →o Fin 1 :=
  OrderHom.const _ 0

/-- An image of the cap has an inner turn with a label, or is an image of the two points. -/
theorem cap_pull_cases (φ : Fin 1 → Option (Fin m)) (θ : Fin (k + 1) →o Fin 2) :
    ((∃ β, φ 0 = some β) ∧ 1 ≤ slabMap θ 1 ∧ slabMap θ 1 ≤ k) ∨
      ∃ ψ, (capFamily posName_ne_negName).pull φ θ = pointPair.pull ψ (toPoint k) := by
  let u : Index.mk 1 1 ⟶ Index.mk m k := indexHom φ θ
  have hl : homLabels u = φ := homLabels_indexHom (d := Index.mk m k) φ θ
  rcases arrowElt_cases (l := op ⦋0⦌) u with ⟨⟨β, hβ⟩, h₁, h₂⟩ | ⟨v, hv⟩
  · exact Or.inl ⟨⟨β, hl ▸ hβ⟩, h₁, h₂⟩
  · refine Or.inr ⟨homLabels v, ?_⟩
    have e := obj_arrowElt (l := op ⦋0⦌) u
    rw [hv, obj_pointsElt] at e
    refine (e.trans (congrArg (fun χ => (capFamily posName_ne_negName).pull χ θ) hl)).symm.trans ?_
    exact congrArg (pointPair.pull (homLabels v))
      (OrderHom.ext _ _ (funext fun _ => Subsingleton.elim (α := Fin 1) _ _))

/-- The labels that put a straight component with the given sign in a label. -/
def straightLabels (s : Bool) (i : Fin m) : Fin 2 → Option (Fin m) :=
  if s then ![some i, none] else ![none, some i]

/-- A family of straight components and caps with at most one component is an image of a
pairing. -/
theorem mem_pairClass_of_size_le_one {F : Family m k} (hF : baseClass.Mem F) (h : F.size ≤ 1) :
    pairClass.Mem F := by
  have h' : (components F).card ≤ 1 := (card_components F).trans_le h
  have huniq : ∀ {i j : Fin m} {l c : List (Pt k)}, l ∈ F.lists i → c ∈ F.lists j →
      i = j ∧ l = c := fun hl hc => by
    have := Finset.card_le_one.1 h' _ (mem_components.2 hl) _ (mem_components.2 hc)
    exact ⟨congrArg Sigma.fst this, eq_of_heq (Sigma.mk.inj this).2⟩
  have hinj : F.ShapeInjective := fun i l hl c hc _ =>
    (huniq (Finset.mem_coe.1 hl) (Finset.mem_coe.1 hc)).2
  by_cases hne : ∃ i, ∃ l, l ∈ F.lists i
  · obtain ⟨i, l, hl⟩ := hne
    have hshape : ∀ j w, F.HasShape j w ↔ j = i ∧ w = shape l := fun j w => by
      constructor
      · rintro ⟨c, hc, rfl⟩
        exact ⟨(huniq hc hl).1, by rw [(huniq hc hl).2]⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨l, hl, rfl⟩
    obtain ⟨hz, hs⟩ := shape_eq_word (F.isList i l hl)
    rcases stage_le_cap (LowerSet.mem_Iic_iff.1 (hF i l hl)) with ht | ⟨hu, x, ht⟩
    · refine Or.inr ⟨straightLabels (startsUp l) i, toPoint k,
        Family.nonempty_hom_of_hasShape (shapeInjective_pointPair _ _) hinj fun j w => ?_⟩
      rw [hasShape_pointPair, hshape, hs, ht]
      cases startsUp l <;> simp [straightLabels, Fin.exists_fin_two, eq_comm]
    · rw [ht, hu] at hz
      obtain ⟨h₁, h₂, -⟩ := hz
      let θ : Fin (k + 1) →o Fin 2 :=
        ⟨fun j => if (j : ℕ) < x then 0 else 1, fun a b hab => by
          simp only
          have : (a : ℕ) ≤ b := hab
          split_ifs <;> omega⟩
      have hθ : slabMap θ 1 = x := by
        have hcount : (Finset.univ.filter fun j => (θ j : ℕ) < 1) =
            Finset.univ.filter fun j : Fin (k + 1) => (j : ℕ) < x :=
          Finset.filter_congr fun j _ => by
            change ((if (j : ℕ) < x then (0 : Fin 2) else 1 : Fin 2) : ℕ) < 1 ↔ _
            split_ifs with hj <;> simp [hj]
        rw [slabMap, hcount, Fin.card_filter_val_lt]
        omega
      refine Or.inl ⟨fun _ => some i, θ, Family.nonempty_hom_of_hasShape
        (shapeInjective_cap _ (hθ ▸ h₁) (hθ ▸ h₂)) hinj fun j w => ?_⟩
      rw [hasShape_cap (hθ ▸ h₁) (hθ ▸ h₂), hshape, hs, hu, ht, hθ]
      simp [eq_comm]
  · refine Or.inr ⟨fun _ => none, toPoint k,
      Family.nonempty_hom_of_hasShape (shapeInjective_pointPair _ _) hinj fun j w => ?_⟩
    rw [hasShape_pointPair]
    exact ⟨fun ⟨_, h, _⟩ => (nomatch h), fun ⟨l, hl, _⟩ => (hne ⟨j, l, hl⟩).elim⟩

/-- An image of a pairing with more than one component has two, straight of the two signs. -/
theorem shapes_of_mem_pairClass {F : Family m k} (hF : pairClass.Mem F) (h : 2 ≤ F.size) :
    F.size = 2 ∧ (∃ i, F.HasShape i (word k true [])) ∧ ∃ j, F.HasShape j (word k false []) := by
  have key : ∀ {ψ : Fin 2 → Option (Fin m)} (_ : pointPair.pull ψ (toPoint k) ⟶ F),
      F.size = 2 ∧ (∃ i, F.HasShape i (word k true [])) ∧
        ∃ j, F.HasShape j (word k false []) := by
    intro ψ f
    have hsize := Family.size_eq_of_hom f
    -- each component of the image is the piece of a labelled point
    have hcard : (components (pointPair.pull ψ (toPoint k))).card ≤
        (Finset.univ.filter fun j : Fin 2 => ψ j ≠ none).card := by
      classical
      refine Finset.card_le_card_of_injOn (fun c => if startsUp c.2 then 0 else 1) (fun c hc => ?_)
        fun c hc c' hc' e => ?_
      · obtain ⟨j, hj, e⟩ :=
          hasShape_pointPair.1 ⟨c.2, mem_components.1 (Finset.mem_coe.1 hc), rfl⟩
        have hu : startsUp c.2 = (j == 0) := by
          rw [← startsUp_shape, e, (word_spec (t := []) trivial).2.1]
        refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
        simp only [hu]
        fin_cases j <;> simpa using hj ▸ Option.some_ne_none _
      · obtain ⟨j, hj, e₁⟩ :=
          hasShape_pointPair.1 ⟨c.2, mem_components.1 (Finset.mem_coe.1 hc), rfl⟩
        obtain ⟨j', hj', e₂⟩ :=
          hasShape_pointPair.1 ⟨c'.2, mem_components.1 (Finset.mem_coe.1 hc'), rfl⟩
        have hu : startsUp c.2 = (j == 0) := by
          rw [← startsUp_shape, e₁, (word_spec (t := []) trivial).2.1]
        have hu' : startsUp c'.2 = (j' == 0) := by
          rw [← startsUp_shape, e₂, (word_spec (t := []) trivial).2.1]
        obtain rfl : j = j' := by
          simp only [hu, hu'] at e
          revert e
          fin_cases j <;> fin_cases j' <;> simp
        obtain ⟨i, l⟩ := c
        obtain ⟨i', l'⟩ := c'
        obtain rfl : i = i' := Option.some.inj (hj.symm.trans hj')
        rw [shapeInjective_pointPair ψ _ i (Finset.mem_coe.2 (mem_components.1 hc))
          (Finset.mem_coe.2 (mem_components.1 hc')) (e₁.trans e₂.symm)]
    rw [card_components, hsize] at hcard
    have hle : (Finset.univ.filter fun j : Fin 2 => ψ j ≠ none).card ≤ 2 :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin 2)
    have hall : ∀ j, ψ j ≠ none := fun j hj => by
      have : (Finset.univ.filter fun j : Fin 2 => ψ j ≠ none).card <
          (Finset.univ : Finset (Fin 2)).card :=
        Finset.card_lt_card (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _) |>.2
          ⟨j, Finset.mem_univ _, fun h' => (Finset.mem_filter.1 h').2 hj⟩)
      rw [Finset.card_univ, Fintype.card_fin] at this
      omega
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 (hall 0)
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hall 1)
    exact ⟨le_antisymm (hcard.trans hle) h,
      ⟨i, (Family.hasShape_iff_of_hom f).1 (hasShape_pointPair.2 ⟨0, hi, rfl⟩)⟩,
      ⟨j, (Family.hasShape_iff_of_hom f).1 (hasShape_pointPair.2 ⟨1, hj, rfl⟩)⟩⟩
  rcases hF with ⟨φ, θ, ⟨f⟩⟩ | ⟨φ, θ, ⟨f⟩⟩
  · rcases cap_pull_cases φ θ with ⟨⟨β, hβ⟩, h₁, h₂⟩ | ⟨ψ, e⟩
    · exfalso
      have hle : (components ((capFamily posName_ne_negName).pull φ θ)).card ≤ 1 := by
        refine Finset.card_le_one.2 fun ⟨i, l⟩ hl ⟨i', l'⟩ hl' => ?_
        obtain ⟨hi, e₁⟩ := (hasShape_cap h₁ h₂).1 ⟨l, mem_components.1 hl, rfl⟩
        obtain ⟨hi', e₂⟩ := (hasShape_cap h₁ h₂).1 ⟨l', mem_components.1 hl', rfl⟩
        obtain rfl : i = i' := Option.some.inj (hi.symm.trans hi')
        rw [shapeInjective_cap φ h₁ h₂ i (Finset.mem_coe.2 (mem_components.1 hl))
          (Finset.mem_coe.2 (mem_components.1 hl')) (e₁.trans e₂.symm)]
      rw [card_components, Family.size_eq_of_hom f] at hle
      omega
    · exact key (eqToHom e.symm ≫ f)
  · exact key (ψ := φ) (eqToHom (congrArg (pointPair.pull φ)
      (OrderHom.ext _ _ (funext fun _ => Subsingleton.elim (α := Fin 1) _ _))) ≫ f)

/-- A family with two components, straight of the two signs, is an image of a pairing. -/
theorem mem_pairClass_of_shapes {F : Family m k} (h : F.size = 2) {i j : Fin m}
    (hi : F.HasShape i (word k true [])) (hj : F.HasShape j (word k false [])) :
    pairClass.Mem F := by
  classical
  obtain ⟨a, ha, hsa⟩ := hi
  obtain ⟨b, hb, hsb⟩ := hj
  have hab : shape a ≠ shape b := fun e => by
    rw [hsa, hsb] at e
    exact Bool.noConfusion (word_inj (t := []) (t' := []) trivial trivial e).1
  have hcard : (components F).card = 2 := (card_components F).trans h
  have hpair : components F = {⟨i, a⟩, ⟨j, b⟩} := by
    refine (Finset.eq_of_subset_of_card_le (fun c hc => ?_) ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl <;> exact mem_components.2 ‹_›
    · rw [hcard, Finset.card_pair fun e => hab (congrArg (fun c => shape c.2) e)]
  have hmem : ∀ {i' : Fin m} {l : List (Pt k)}, l ∈ F.lists i' →
      (i' = i ∧ l = a) ∨ (i' = j ∧ l = b) := fun hl => by
    simpa [hpair] using mem_components.2 hl
  have hinj : F.ShapeInjective := fun i' l hl l' hl' e => by
    rcases hmem (Finset.mem_coe.1 hl) with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
      rcases hmem (Finset.mem_coe.1 hl') with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · rfl
    · exact absurd e hab
    · exact absurd e.symm hab
    · rfl
  refine Or.inr ⟨![some i, some j], toPoint k,
    Family.nonempty_hom_of_hasShape (shapeInjective_pointPair _ _) hinj fun i' w => ?_⟩
  rw [hasShape_pointPair, Fin.exists_fin_two]
  constructor
  · rintro (⟨hi', rfl⟩ | ⟨hj', rfl⟩)
    · obtain rfl := Option.some.inj hi'
      exact ⟨a, ha, hsa⟩
    · obtain rfl := Option.some.inj hj'
      exact ⟨b, hb, hsb⟩
  · rintro ⟨l, hl, rfl⟩
    rcases hmem hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, hsa⟩
    · exact Or.inr ⟨rfl, hsb⟩

end CobordismLow.DimensionOne.Cells
