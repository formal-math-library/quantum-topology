import Canon.CobordismLow.DimensionOne.Proofs.Lists.Renaming
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.SnakeLists

/-!
# Families without two components of one shape and one label

Such a family has no renaming but the identity and is determined up to isomorphism by the shapes
of its components with each label.  The images of two points and of a cap are of this kind, and
their shapes are straight or turn once, starting upwards: these are the shapes of lowest stage.

## Main definitions

* `Lists.Family.HasShape`, `Lists.Family.ShapeInjective`.

## Main results

* `Lists.Family.nonempty_hom_of_hasShape`, `Lists.Family.subsingleton_hom`.
* `Lists.stage_le_cap`: the components of lowest stage.
-/

open CategoryTheory HigherCat

namespace CobordismLow.DimensionOne.Lists

variable {α : Type*} {k k' m m' : ℕ}

/-- A word seen by new levels is cut from the word with the new slabs. -/
theorem pieces_word (θ : Fin (k' + 1) →o Fin (k + 1)) {up : Bool} {t : List ℕ}
    (h : ∀ s ∈ t, s ≤ k + 1) :
    pieces θ (word k up t) = split (word k' up (t.map (slabMap θ))) := by
  rw [pieces, word, pullSeq_expand]
  · simp only [path, List.map_cons, List.map_append, List.map_nil, slabMap_startSlab,
      slabMap_finish]
    rfl
  · intro s hs
    simp only [path, List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
      or_false] at hs
    rcases hs with rfl | hs | rfl
    · cases up <;> simp [startSlab]
    · exact h s hs
    · exact finish_le _ _ _

/-- A straight word stays straight. -/
theorem pieces_word_nil (θ : Fin (k' + 1) →o Fin (k + 1)) (up : Bool) :
    pieces θ (word k up []) = [word k' up []] := by
  rw [pieces_word θ (by simp), word, path]
  exact split_expand (by cases up <;> simp [startSlab]) trivial

/-- A word with one turn upwards keeps it while it lies in an inner slab. -/
theorem pieces_word_single (θ : Fin (k' + 1) →o Fin (k + 1)) {x : ℕ} (hx : x ≤ k + 1)
    (h₁ : 1 ≤ slabMap θ x) (h₂ : slabMap θ x ≤ k') :
    pieces θ (word k true [x]) = [word k' true [slabMap θ x]] := by
  rw [pieces_word θ (by simpa using hx), word, path]
  exact split_expand (by simp [startSlab]) ⟨h₁, h₂, by simp [startSlab]; omega, trivial⟩

/-- The components of lowest stage are straight or turn once, starting upwards. -/
theorem stage_le_cap {l : List (Crossing k α)} (h : stage l ≤ mkStage 1 1 1) :
    turns l = [] ∨ startsUp l = true ∧ ∃ x, turns l = [x] := by
  rw [stage] at h
  cases ht : turns l with
  | nil => exact Or.inl rfl
  | cons x r =>
    refine Or.inr ?_
    rw [ht] at h
    cases hu : startsUp l with
    | false =>
      exfalso
      rw [hu] at h
      simp only [wordStage, Bool.false_eq_true, if_false, ← not_lt, mkStage_lt_iff] at h
      omega
    | true =>
      refine ⟨rfl, ?_⟩
      rw [hu] at h
      cases r with
      | nil => exact ⟨x, rfl⟩
      | cons y r =>
        exfalso
        simp only [wordStage, if_true, List.length_cons] at h
        split_ifs at h <;> simp only [← not_lt, mkStage_lt_iff] at h <;> omega

namespace Family

variable {F G : Family m k}

/-- Some component with the label has the shape. -/
def HasShape (F : Family m k) (i : Fin m) (w : List (Crossing k Unit)) : Prop :=
  ∃ l ∈ F.lists i, shape l = w

/-- No two components with the same label have the same shape. -/
def ShapeInjective (F : Family m k) : Prop :=
  ∀ i, Set.InjOn shape (F.lists i : Set (List (Pt k)))

/-- Renamings keep the shapes present. -/
theorem hasShape_iff_of_hom (f : F ⟶ G) {i : Fin m} {w : List (Crossing k Unit)} :
    F.HasShape i w ↔ G.HasShape i w := by
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨_, Hom.map_mem f hl, Hom.shape_map f l⟩
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨l, hl, rfl⟩ := Hom.exists_map_eq f hc
    exact ⟨l, hl, (Hom.shape_map f l).symm⟩

/-- Families with the same shapes, none twice with one label, are isomorphic. -/
theorem nonempty_hom_of_hasShape (hF : F.ShapeInjective) (hG : G.ShapeInjective)
    (h : ∀ i w, F.HasShape i w ↔ G.HasShape i w) : Nonempty (F ⟶ G) := by
  choose g hg hgs using fun i (l : {l // l ∈ F.lists i}) => (h i (shape l.1)).1 ⟨l.1, l.2, rfl⟩
  let e (i : Fin m) : {l // l ∈ F.lists i} ≃ {l // l ∈ G.lists i} :=
    Equiv.ofBijective (fun l => ⟨g i l, hg i l⟩) ⟨fun l l' e => Subtype.ext (hF i l.2 l'.2 (by
      rw [← hgs i l, ← hgs i l', show g i l = g i l' from congrArg Subtype.val e])), fun c => by
      obtain ⟨l, hl, hs⟩ := (h i (shape c.1)).2 ⟨c.1, c.2, rfl⟩
      exact ⟨⟨l, hl⟩, Subtype.ext (hG i (hg i _) c.2 ((hgs i _).trans hs))⟩⟩
  obtain ⟨f, -⟩ := exists_hom e hgs
  exact ⟨f⟩

/-- A family without two components of one shape and label has at most one renaming from any
other. -/
theorem subsingleton_hom (hG : G.ShapeInjective) : Subsingleton (F ⟶ G) := by
  refine ⟨fun f g => hom_ext ?_⟩
  rintro p ⟨i, l, hl, hp⟩
  exact List.map_inj_left.1 (hG i (Hom.map_mem f hl) (Hom.map_mem g hl)
    ((Hom.shape_map f l).trans (Hom.shape_map g l).symm)) p hp

/-- The shapes in an image are those of the pieces. -/
theorem hasShape_pull {φ : Fin m → Option (Fin m')} {θ : Fin (k' + 1) →o Fin (k + 1)}
    {i : Fin m'} {w : List (Crossing k' Unit)} :
    (F.pull φ θ).HasShape i w ↔
      ∃ j, φ j = some i ∧ ∃ l ∈ F.lists j, w ∈ pieces θ (shape l) := by
  simp only [HasShape, mem_lists_pull, pieces_shape, List.mem_map]
  constructor
  · rintro ⟨c, ⟨j, hj, l, hl, hc⟩, rfl⟩
    exact ⟨j, hj, l, hl, c, hc, rfl⟩
  · rintro ⟨j, hj, l, hl, c, hc, rfl⟩
    exact ⟨c, ⟨j, hj, l, hl, hc⟩, rfl⟩

/-- The shapes in an image of a family with one component for each label. -/
theorem hasShape_pull_ofVec {v : Fin m → List (Pt k)} {hv hs} {φ : Fin m → Option (Fin m')}
    {θ : Fin (k' + 1) →o Fin (k + 1)} {i : Fin m'} {w : List (Crossing k' Unit)} :
    ((Family.ofVec v hv hs).pull φ θ).HasShape i w ↔
      ∃ j, φ j = some i ∧ w ∈ pieces θ (shape (v j)) := by
  simp [hasShape_pull]

/-- An image of a family with one component for each label is shape injective when the pieces
sent to one label have different shapes. -/
theorem shapeInjective_pull_ofVec {v : Fin m → List (Pt k)} {hv hs}
    {φ : Fin m → Option (Fin m')} {θ : Fin (k' + 1) →o Fin (k + 1)}
    (hone : ∀ j, φ j ≠ none → ∃ w, pieces θ (shape (v j)) = [w])
    (hdiff : ∀ j j', φ j ≠ none → φ j = φ j' →
      pieces θ (shape (v j)) = pieces θ (shape (v j')) → j = j') :
    ((Family.ofVec v hv hs).pull φ θ).ShapeInjective := by
  intro i c hc c' hc' e
  obtain ⟨j, hj, l, hl, hcl⟩ := mem_lists_pull.1 (Finset.mem_coe.1 hc)
  obtain ⟨j', hj', l', hl', hcl'⟩ := mem_lists_pull.1 (Finset.mem_coe.1 hc')
  obtain rfl : l = v j := Finset.mem_singleton.1 hl
  obtain rfl : l' = v j' := Finset.mem_singleton.1 hl'
  obtain ⟨w, hw⟩ := hone j (by simp [hj])
  obtain ⟨w', hw'⟩ := hone j' (by simp [hj'])
  rw [pieces_shape] at hw hw'
  obtain ⟨c₀, hc₀, -⟩ := List.map_eq_singleton_iff.1 hw
  obtain ⟨c₁, hc₁, -⟩ := List.map_eq_singleton_iff.1 hw'
  rw [hc₀, List.mem_singleton] at hcl
  rw [hc₁, List.mem_singleton] at hcl'
  subst hcl hcl'
  obtain rfl := hdiff j j' (by simp [hj]) (hj.trans hj'.symm)
    (by rw [pieces_shape, pieces_shape, hc₀, hc₁, List.map_singleton, List.map_singleton, e])
  rw [hc₀] at hc₁
  exact List.cons.inj hc₁ |>.1

end Family

end CobordismLow.DimensionOne.Lists
