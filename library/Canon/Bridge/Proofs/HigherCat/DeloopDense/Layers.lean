import Canon.HigherCat.UnderlyingEm
import Canon.Lemmas.HigherCat.UnderlyingEmInsert

/-!
# Multi-indices with a layered new direction

The multi-index of length `m + 1 + k` with a given entry put in after the first `m` entries is
functorial in that entry.  Its cells are the pairs of a cell of the first `m` entries and an
interval of the new entry, and a map of the new entry acts on the second component alone.

## Main definitions and results

* `HigherCat.Bridge.layerIndex a`: the index functor, with `layerIndexMap` in the entry.
* `HigherCat.Bridge.cutCell_layerIndexMap`: the action on cells.
-/

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

open InfinityCat

variable {p q : ℕ}

/-- The selection functor with the entry `a` in place of the missing ones. -/
def selectWith (ρ : Fin q → Option (Fin p)) (a : SimplexCategory) :
    (Fin p → SimplexCategory) ⥤ (Fin q → SimplexCategory) :=
  Functor.pi' fun i =>
    (ρ i).elim ((Functor.const _).obj a) (Pi.eval fun _ : Fin p => SimplexCategory)

/-- The map of entries given by a map of the missing one. -/
def selectWithEntry {a b : SimplexCategory} (φ : a ⟶ b) :
    ∀ o : Option (Fin p),
      o.elim ((Functor.const _).obj a) (Pi.eval fun _ : Fin p => SimplexCategory) ⟶
        o.elim ((Functor.const _).obj b) (Pi.eval fun _ : Fin p => SimplexCategory)
  | none => (Functor.const _).map φ
  | some _ => 𝟙 _

/-- The selection functor is functorial in the missing entry. -/
def selectWithMap (ρ : Fin q → Option (Fin p)) {a b : SimplexCategory} (φ : a ⟶ b) :
    selectWith ρ a ⟶ selectWith ρ b where
  app K i := (selectWithEntry φ (ρ i)).app K
  naturality _ _ g := funext fun i => (selectWithEntry φ (ρ i)).naturality g

/-- The entries of `insertIndex`. -/
def insertSlotIndex (m k : ℕ) : Fin (m + 1 + k) → Option (Fin (m + k)) :=
  Fin.addCases (Fin.lastCases none fun i => some (Fin.castAdd k i))
    fun j => some (Fin.natAdd m j)

/-- The multi-index with the entry `a` after the first `m` entries. -/
def layerIndex (m k : ℕ) (a : SimplexCategory) :
    (Fin (m + k) → SimplexCategory) ⥤ (Fin (m + 1 + k) → SimplexCategory) :=
  selectWith (insertSlotIndex m k) a

/-- The layered multi-index is functorial in the new entry. -/
def layerIndexMap (m k : ℕ) {a b : SimplexCategory} (φ : a ⟶ b) :
    layerIndex m k a ⟶ layerIndex m k b :=
  selectWithMap _ φ

variable (m k : ℕ) (a : SimplexCategory) (K : Fin (m + k) → SimplexCategory)

/-- An old entry of a layered multi-index. -/
theorem layerIndex_obj_castSucc (i : Fin m) :
    (layerIndex m k a).obj K (Fin.castAdd k i.castSucc) = K (Fin.castAdd k i) := by
  simp [layerIndex, selectWith, insertSlotIndex, Functor.pi'_obj, Pi.eval]

/-- The new entry of a layered multi-index. -/
theorem layerIndex_obj_last :
    (layerIndex m k a).obj K (Fin.castAdd k (Fin.last m)) = a := by
  simp [layerIndex, selectWith, insertSlotIndex, Functor.pi'_obj]

/-- A morphism of entries under equalities keeps the values. -/
theorem val_map_of_eq {a a' b b' : SimplexCategory} (f : a ⟶ b) (g : a' ⟶ b') (ha : a = a')
    (hb : b = b') (h : HEq f g) (x : Fin (a.len + 1)) (y : Fin (a'.len + 1))
    (hxy : (x : ℕ) = y) : (f.toOrderHom x : ℕ) = g.toOrderHom y := by
  subst ha hb
  rw [eq_of_heq h, Fin.ext hxy]

/-- Each component of the map in the new entry at an old place is an identity, at the new place it
is the map. -/
theorem layerIndexMap_app_castSucc_heq {b : SimplexCategory} (φ : a ⟶ b) (i : Fin m) :
    HEq ((layerIndexMap m k φ).app K (Fin.castAdd k i.castSucc))
      (𝟙 (K (Fin.castAdd k i))) := by
  have h : insertSlotIndex m k (Fin.castAdd k i.castSucc) = some (Fin.castAdd k i) := by
    simp [insertSlotIndex]
  change HEq ((selectWithEntry φ (insertSlotIndex m k (Fin.castAdd k i.castSucc))).app K) _
  generalize insertSlotIndex m k (Fin.castAdd k i.castSucc) = o at h ⊢
  subst h
  rfl

/-- The component at the new place. -/
theorem layerIndexMap_app_last_heq {b : SimplexCategory} (φ : a ⟶ b) :
    HEq ((layerIndexMap m k φ).app K (Fin.castAdd k (Fin.last m))) φ := by
  have h : insertSlotIndex m k (Fin.castAdd k (Fin.last m)) = none := by simp [insertSlotIndex]
  change HEq ((selectWithEntry φ (insertSlotIndex m k (Fin.castAdd k (Fin.last m)))).app K) _
  generalize insertSlotIndex m k (Fin.castAdd k (Fin.last m)) = o at h ⊢
  subst h
  rfl

/-- The first `m` entries of a multi-index, as an object of `Δ^m`. -/
abbrev head {m k : ℕ} (K : Fin (m + k) → SimplexCategory) : DeltaN.{0} m :=
  (headIndex m k ⋙ DeltaN.lift.{0} m).obj K

/-- An entry of the head. -/
theorem head_shape (i : Fin m) : (head K).shape i = K (Fin.castAdd k i) := rfl

/-- The cell of a layered multi-index given by an old cell and a layer. -/
def layerCell (c : DeltaN.Cell (head K).shape) (t : Fin a.len) :
    DeltaN.Cell (head ((layerIndex m k a).obj K)).shape :=
  Fin.lastCases (motive := fun i => Fin ((head ((layerIndex m k a).obj K)).shape i).len)
    (Fin.cast (congrArg SimplexCategory.len (layerIndex_obj_last m k a K)).symm t)
    fun i => Fin.cast (congrArg SimplexCategory.len (layerIndex_obj_castSucc m k a K i)).symm (c i)

/-- The old coordinates of a layered cell. -/
theorem val_layerCell_castSucc (c : DeltaN.Cell (head K).shape) (t : Fin a.len) (i : Fin m) :
    (layerCell m k a K c t i.castSucc : ℕ) = c i := by
  simp [layerCell]
  rfl

/-- The new coordinate of a layered cell. -/
theorem val_layerCell_last (c : DeltaN.Cell (head K).shape) (t : Fin a.len) :
    (layerCell m k a K c t (Fin.last m) : ℕ) = t := by
  simp [layerCell]
  rfl

/-- Every cell of a layered multi-index is layered. -/
theorem exists_layerCell_eq (d : DeltaN.Cell (head ((layerIndex m k a).obj K)).shape) :
    ∃ c t, layerCell m k a K c t = d := by
  refine ⟨fun i => Fin.cast (congrArg SimplexCategory.len (layerIndex_obj_castSucc m k a K i))
    (d i.castSucc), Fin.cast (congrArg SimplexCategory.len (layerIndex_obj_last m k a K))
    (d (Fin.last m)), funext fun i => ?_⟩
  induction i using Fin.lastCases with
  | last => exact Fin.ext (val_layerCell_last _ _ _ _ _ _)
  | cast i => exact Fin.ext (val_layerCell_castSucc _ _ _ _ _ _ _)

/-- A map of the new entry keeps the old coordinates and covers the layers by its intervals. -/
theorem cutCell_layerIndexMap {b : SimplexCategory} (φ : a ⟶ b)
    (c c' : DeltaN.Cell (head K).shape) (t : Fin b.len) (s : Fin a.len) :
    DeltaN.cutCell ((headIndex (m + 1) k ⋙ DeltaN.lift.{0} (m + 1)).map
        ((layerIndexMap m k φ).app K)) (layerCell m k b K c t) =
      some (layerCell m k a K c' s) ↔
      c' = c ∧ φ.toOrderHom s.castSucc ≤ t.castSucc ∧ t.succ ≤ φ.toOrderHom s.succ := by
  rw [DeltaN.cutCell_eq_some_iff]
  have hl : ∀ (x : Fin _) (y : Fin (a.len + 1)), (x : ℕ) = y →
      ((((headIndex (m + 1) k ⋙ DeltaN.lift.{0} (m + 1)).map ((layerIndexMap m k φ).app K))
        (Fin.last m)).toOrderHom x : ℕ) = φ.toOrderHom y := fun x y hxy =>
    val_map_of_eq _ φ (layerIndex_obj_last m k a K) (layerIndex_obj_last m k b K)
      (layerIndexMap_app_last_heq m k a K φ) x y hxy
  have ho : ∀ (i : Fin m) (x : Fin _) (y : Fin ((K (Fin.castAdd k i)).len + 1)), (x : ℕ) = y →
      ((((headIndex (m + 1) k ⋙ DeltaN.lift.{0} (m + 1)).map ((layerIndexMap m k φ).app K))
        i.castSucc).toOrderHom x : ℕ) = y := fun i x y hxy =>
    val_map_of_eq _ (𝟙 (K (Fin.castAdd k i))) (layerIndex_obj_castSucc m k a K i)
      (layerIndex_obj_castSucc m k b K i) (layerIndexMap_app_castSucc_heq m k a K φ i) x y hxy
  have hc := fun i => val_layerCell_castSucc m k a K c' s i
  have hd := fun i => val_layerCell_castSucc m k b K c t i
  have hs := val_layerCell_last m k a K c' s
  have ht := val_layerCell_last m k b K c t
  constructor
  · intro h
    refine ⟨funext fun i => ?_, ?_, ?_⟩
    · obtain ⟨h₁, h₂⟩ := h i.castSucc
      have e₁ := ho i (layerCell m k a K c' s i.castSucc).castSucc (c' i).castSucc (hc i)
      have e₂ := ho i (layerCell m k a K c' s i.castSucc).succ (c' i).succ (by
        simp only [Fin.val_succ, hc i])
      refine Fin.ext ?_
      simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ] at h₁ h₂
      simp only [Fin.val_castSucc, Fin.val_succ] at e₁ e₂
      have := hd i
      omega
    · obtain ⟨h₁, -⟩ := h (Fin.last m)
      have e₁ := hl (layerCell m k a K c' s (Fin.last m)).castSucc s.castSucc hs
      simp only [Fin.le_def, Fin.val_castSucc] at h₁ e₁ ⊢
      omega
    · obtain ⟨-, h₂⟩ := h (Fin.last m)
      have e₂ := hl (layerCell m k a K c' s (Fin.last m)).succ s.succ (by
        simp only [Fin.val_succ, hs])
      simp only [Fin.le_def, Fin.val_succ] at h₂ e₂ ⊢
      omega
  · rintro ⟨rfl, h₁, h₂⟩ i
    induction i using Fin.lastCases with
    | last =>
      have e₁ := hl (layerCell m k a K c' s (Fin.last m)).castSucc s.castSucc hs
      have e₂ := hl (layerCell m k a K c' s (Fin.last m)).succ s.succ (by
        simp only [Fin.val_succ, hs])
      simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ] at h₁ h₂ e₁ e₂ ⊢
      omega
    | cast i =>
      have e₁ := ho i (layerCell m k a K c' s i.castSucc).castSucc (c' i).castSucc (hc i)
      have e₂ := ho i (layerCell m k a K c' s i.castSucc).succ (c' i).succ (by
        simp only [Fin.val_succ, hc i])
      simp only [Fin.val_castSucc, Fin.val_succ] at e₁ e₂
      have := hd i
      simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]
      omega

end HigherCat.Bridge
