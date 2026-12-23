/-
Functors that put something into a cell.
-/
import Canon.Lemmas.CircleCore.Insertion.Cells
import Canon.Lemmas.CircleCore.Insertion.Placed
import Canon.Lemmas.CircleCore.States.SheetValue

/-!
# Functors that put something into a cell

What is put into a cell at a place gives another version of the whole cell. This is a functor of the
thing put in. If a cell consists of two cells, of which the second one has the first one at its
place, then this functor is the composite of those for the two cells.

## Main definitions and results

* `AdditionalLemmas.CircleCore.IsInsertion π p F`: the functor `F` puts things into the cell `p` at the
  place `π`.
* `AdditionalLemmas.CircleCore.exists_isInsertion`, `AdditionalLemmas.CircleCore.IsInsertion.iso`: there is an
  essentially unique one.
* `AdditionalLemmas.CircleCore.IsInsertion.comp`, `AdditionalLemmas.CircleCore.IsInsertion.id`: composites and
  identities.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open Published3 (IsInjectivelyFibrant)
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {m a b m₁ a₁ b₁ m₂ a₂ b₂ : ℕ}
  {π : Fin m × Fin a × Fin b} {π₁ : Fin m₁ × Fin a₁ × Fin b₁} {π₂ : Fin m₂ × Fin a₂ × Fin b₂}
  {p : Cell R m a b} {p₁ : Cell R m₁ a₁ b₁} {p₂ : Cell R m₂ a₂ b₂} {q q' q'' : Cell R 1 1 1}

theorem shows_cellAt (π : Fin m × Fin a × Fin b) : Shows (cellAt π) π 0 :=
  ⟨if_pos rfl, ⟨le_rfl, Fin.castSucc_lt_succ⟩, ⟨le_rfl, Fin.castSucc_lt_succ⟩⟩

/-- **The functor `F` puts things into the cell `p` at the place `π`.** At the place there is the
cell `q`, and the whole is the cell `q'`. -/
def IsInsertion (π : Fin m × Fin a × Fin b) (p : Cell R m a b)
    (F : hoCat (placed 0 q) ⥤ hoCat (placed 0 q')) : Prop :=
  ∃ (h : AgreeOff 0 (p.face (cellAt π)) q)
    (h' : AgreeOff 0 (p.face (wholeCell m a b)) q'),
    Nonempty (hoCat.map (placed.map (shows_cellAt π) h) ⋙ F ≅
      hoCat.map (placed.map (shows_wholeCell π) h'))

section Calculus

/-- Faces of faces. -/
theorem placed_map_comp {s : gridObj m a b ⟶ gridObj m₁ a₁ b₁}
    {t : gridObj m₁ a₁ b₁ ⟶ gridObj m₂ a₂ b₂}
    {r : gridObj m a b ⟶ gridObj m₂ a₂ b₂} (e : s ≫ t = r) (hs : Shows s π π₁) (ht : Shows t π₁ π₂)
    (hr : Shows r π π₂) (h : AgreeOff π₁ (p.face s) p₁)
    (h' : AgreeOff π₂ (p₁.face t) p₂)
    (h'' : AgreeOff π₂ (p.face r) p₂) :
    placed.map hs h ≫ placed.map ht h' = placed.map hr h'' := by
  rw [← cancel_mono (placed.ι _ _), Category.assoc, placed.map_ι, placed.map_ι, placed.map_ι_assoc,
    ← e, Functor.map_comp]

variable (hR : IsStrictTarget R)

include hR in
/-- The thing at a place determines the cell, up to equivalence. -/
theorem isEquivalence_placed_map (h : AgreeOff 0 (p.face (cellAt π)) q) :
    (hoCat.map (placed.map (shows_cellAt π) h)).IsEquivalence :=
  isEquivalence_hoCat_map_of_rlp
    ((determines_cellAt hR.fibrant hR.monoidal hR.segal hR.point π).2 p q h)

include hR in
/-- Things can be put into a cell. -/
theorem exists_isInsertion (h : AgreeOff 0 (p.face (cellAt π)) q)
    (h' : AgreeOff 0 (p.face (wholeCell m a b)) q') :
    ∃ F : hoCat (placed 0 q) ⥤ hoCat (placed 0 q'), IsInsertion π p F :=
  have := isEquivalence_placed_map hR h
  ⟨(hoCat.map (placed.map (shows_cellAt π) h)).inv ⋙ hoCat.map (placed.map (shows_wholeCell π) h'),
    h, h', ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
      (hoCat.map (placed.map (shows_cellAt π) h)).asEquivalence.unitIso.symm _ ≪≫
        Functor.leftUnitor _⟩⟩

namespace IsInsertion

include hR in
/-- There is only one way to put things into a cell. -/
theorem iso {F F' : hoCat (placed 0 q) ⥤ hoCat (placed 0 q')} (hF : IsInsertion π p F)
    (hF' : IsInsertion π p F') : Nonempty (F ≅ F') := by
  obtain ⟨h, h', ⟨α⟩⟩ := hF
  obtain ⟨_, _, ⟨α'⟩⟩ := hF'
  have := isEquivalence_placed_map hR h
  exact ⟨((Functor.whiskeringLeft _ _ _).obj
    (hoCat.map (placed.map (shows_cellAt π) h))).preimageIso (α ≪≫ α'.symm)⟩

/-- **Composites.** The cell `p` consists of the cell `p₁` and the cell `p₂`, which has `p₁` at its
place. -/
theorem comp {F : hoCat (placed 0 q) ⥤ hoCat (placed 0 q')}
    {F' : hoCat (placed 0 q') ⥤ hoCat (placed 0 q'')} (hF : IsInsertion π₁ p₁ F)
    (hF' : IsInsertion π₂ p₂ F') {s₁ : gridObj m a b ⟶ gridObj m₁ a₁ b₁}
    {s₂ : gridObj m a b ⟶ gridObj m₂ a₂ b₂} (h₁ : AgreeOff π₁ (p.face s₁) p₁)
    (h₂ : AgreeOff π₂ (p.face s₂) p₂)
    (e₁ : s₁ ≫ cellAt π₁ = cellAt π := by exact gridObj_hom_ext)
    (e : s₁ ≫ wholeCell m₁ a₁ b₁ = s₂ ≫ cellAt π₂ := by exact gridObj_hom_ext)
    (e₂ : s₂ ≫ wholeCell m₂ a₂ b₂ = wholeCell m a b := by exact gridObj_hom_ext) :
    IsInsertion π p (F ⋙ F') := by
  obtain ⟨h, h', ⟨α⟩⟩ := hF
  obtain ⟨k, k', ⟨β⟩⟩ := hF'
  have hs₁ : Shows s₁ π π₁ := shows_of_comp_cellAt (e₁ ▸ shows_cellAt π)
  have hs₂ : Shows s₂ π π₂ := shows_of_comp_cellAt (e ▸ hs₁.comp (shows_wholeCell π₁))
  have hq : AgreeOff 0 (p.face (cellAt π)) q := by
    rw [← e₁, ← p.face_face]
    exact (h₁.map (shows_cellAt π₁)).trans h
  have hq' : AgreeOff 0 (p.face (wholeCell m a b)) q'' := by
    rw [← e₂, ← p.face_face]
    exact (h₂.map (shows_wholeCell π₂)).trans k'
  have i : placed.map hs₁ h₁ ≫ placed.map (shows_wholeCell π₁) h' =
      placed.map hs₂ h₂ ≫ placed.map (shows_cellAt π₂) k := by
    rw [← cancel_mono (placed.ι _ _), Category.assoc, Category.assoc, placed.map_ι, placed.map_ι,
      placed.map_ι_assoc, placed.map_ι_assoc, ← Functor.map_comp, ← Functor.map_comp, e]
  refine ⟨hq, hq', ⟨?_⟩⟩
  rw [← placed_map_comp e₁ hs₁ (shows_cellAt π₁) (shows_cellAt π) h₁ h hq,
    ← placed_map_comp e₂ hs₂ (shows_wholeCell π₂) (shows_wholeCell π) h₂ k' hq', hoCat.map_comp,
    hoCat.map_comp]
  have i' : hoCat.map (placed.map hs₁ h₁) ⋙ hoCat.map (placed.map (shows_wholeCell π₁) h') =
      hoCat.map (placed.map hs₂ h₂) ⋙ hoCat.map (placed.map (shows_cellAt π₂) k) := by
    rw [← hoCat.map_comp, i, hoCat.map_comp]
  exact Functor.isoWhiskerRight (Functor.isoWhiskerLeft (hoCat.map (placed.map hs₁ h₁)) α) F' ≪≫
    Functor.isoWhiskerRight (eqToIso i') F' ≪≫
      Functor.isoWhiskerLeft (hoCat.map (placed.map hs₂ h₂)) β

/-- A cell may be replaced by a face of it that shows the place and is the whole. -/
theorem of_face {F : hoCat (placed 0 q) ⥤ hoCat (placed 0 q')} (hF : IsInsertion π₁ p₁ F)
    {s : gridObj m a b ⟶ gridObj m₁ a₁ b₁} (h : AgreeOff π₁ (p.face s) p₁)
    (e : s ≫ cellAt π₁ = cellAt π := by exact gridObj_hom_ext)
    (e' : s ≫ wholeCell m₁ a₁ b₁ = wholeCell m a b := by exact gridObj_hom_ext) :
    IsInsertion π p F := by
  obtain ⟨k, k', ⟨α⟩⟩ := hF
  have hs : Shows s π π₁ := shows_of_comp_cellAt (e ▸ shows_cellAt π)
  have hq : AgreeOff 0 (p.face (cellAt π)) q := by
    rw [← e, ← p.face_face]
    exact (h.map (shows_cellAt π₁)).trans k
  have hq' : AgreeOff 0 (p.face (wholeCell m a b)) q' := by
    rw [← e', ← p.face_face]
    exact (h.map (shows_wholeCell π₁)).trans k'
  refine ⟨hq, hq', ⟨?_⟩⟩
  rw [← placed_map_comp e hs (shows_cellAt π₁) (shows_cellAt π) h k hq,
    ← placed_map_comp e' hs (shows_wholeCell π₁) (shows_wholeCell π) h k' hq', hoCat.map_comp,
    hoCat.map_comp]
  exact Functor.isoWhiskerLeft (hoCat.map (placed.map hs h)) α

include hR in
/-- Nothing changes if the cell `p` is the thing put in, but for a degeneracy `s`. -/
theorem id {t₁ : gridObj m₁ a₁ b₁ ⟶ gridObj m₂ a₂ b₂} {t₂ : gridObj m₂ a₂ b₂ ⟶ gridObj 1 1 1}
    (hq : AgreeOff 0 ((p₁.face t₁).face t₂) q) {t : gridObj m₁ a₁ b₁ ⟶ gridObj m a b}
    (hp : AgreeOff π p (p₁.face t)) (s : gridObj 1 1 1 ⟶ gridObj m a b)
    (e₀ : t₁ ≫ t₂ ≫ s = t := by exact gridObj_hom_ext)
    (e : s ≫ cellAt π = 𝟙 _ := by exact gridObj_hom_ext)
    (e' : s ≫ wholeCell m a b = 𝟙 _ := by exact gridObj_hom_ext) :
    IsInsertion π p (𝟭 (hoCat (placed 0 q))) := by
  have h₀ : Shows (𝟙 (gridObj 1 1 1)) 0 0 := ⟨rfl, carries_id _, carries_id _⟩
  have hs : Shows s 0 π := shows_of_comp_cellAt (e ▸ h₀)
  have h : AgreeOff π p (q.face s) := by
    rw [← e₀, ← p₁.face_face, ← Cell.face_face] at hp
    exact hp.trans (hq.map hs)
  have hid {t : gridObj m a b ⟶ gridObj 1 1 1} (e : s ≫ t = 𝟙 _) : (q.face s).face t = q := by
    rw [q.face_face, e]
    exact congrArg (objMap · q) ((grids R).map_id _)
  have k : AgreeOff 0 (p.face (cellAt π)) q := (h.map (shows_cellAt π)).trans (.of_eq (hid e))
  have k' : AgreeOff 0 (p.face (wholeCell m a b)) q :=
    (h.map (shows_wholeCell π)).trans (.of_eq (hid e'))
  let S : placed 0 q ⟶ placed π p := placed.map hs h.symm
  have hS {t : gridObj m a b ⟶ gridObj 1 1 1} (e : s ≫ t = 𝟙 _) (ht : Shows t π 0)
      (k : AgreeOff 0 (p.face t) q) : hoCat.map S ⋙ hoCat.map (placed.map ht k) = 𝟭 _ := by
    have : S ≫ placed.map ht k = 𝟙 _ := by
      rw [← cancel_mono (placed.ι _ _), Category.assoc, placed.map_ι, placed.map_ι_assoc,
        ← Functor.map_comp, e, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
    rw [← hoCat.map_comp, this, hoCat.map_id]
  have h₁ := hS e (shows_cellAt π) k
  have := isEquivalence_placed_map hR k
  have : (hoCat.map S ⋙ hoCat.map (placed.map (shows_cellAt π) k)).IsEquivalence :=
    h₁ ▸ inferInstance
  have : (hoCat.map S).IsEquivalence :=
    Functor.isEquivalence_of_comp_right _ (hoCat.map (placed.map (shows_cellAt π) k))
  exact ⟨k, k', ⟨Functor.rightUnitor _ ≪≫
    ((Functor.whiskeringLeft _ _ _).obj (hoCat.map S)).preimageIso
      (eqToIso (h₁.trans (hS e' (shows_wholeCell π) k').symm))⟩⟩

end IsInsertion

end Calculus

end AdditionalLemmas.CircleCore

end
