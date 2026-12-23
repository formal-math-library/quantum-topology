/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Subdivision.Glued

/-!
# A family of systems carried into one space

Systems carried into one space by maps that may identify points, but no point of an open
tetrahedron or an open face with any other, make a system on the union of their images.  It has
their tetrahedra, gluings and free faces.

## Main definitions

* `FieldTheoryResults.RimSystem.IsAlone`: open tetrahedra and open faces are alone in their fibres.
* `FieldTheoryResults.RimSystem.imageSystem`: the system on the union of the images.

## Main results

* `FieldTheoryResults.RimSystem.eqvGen_imageSystem`: gluings of the systems are gluings of it.
-/

open Function Set
open Relation (EqvGen)

noncomputable section

namespace FieldTheoryResults.RimSystem

open DefectTQFT DefectTQFT.TetraSystem

variable {W : Type} [TopologicalSpace W] {ι : Type} [Fintype ι] {V : ι → Type}
  [∀ c, TopologicalSpace (V c)] {B : ∀ c, Set (V c)} (T : ∀ c, TetraSystem (V c) (B c))
  (j : ∀ c, C(V c, W))

/-- No point of an open tetrahedron or an open face is identified with another point. -/
def IsAlone : Prop :=
  ∀ c t (y : stdSimplex ℝ (Fin 4)), (Finset.univ.filter fun i => y i = 0).card ≤ 1 →
    ∀ c' v, j c' v = j c ((T c).cell t y) → (⟨c', v⟩ : Σ c, V c) = ⟨c, (T c).cell t y⟩

/-- The union of the images. -/
abbrev imageSet : Set W :=
  ⋃ c, range (j c)

/-- A map of the family into the union of the images. -/
def toImage (c : ι) : C(V c, imageSet j) :=
  ⟨fun v => ⟨j c v, mem_iUnion.2 ⟨c, mem_range_self v⟩⟩, (j c).continuous.subtype_mk _⟩

/-- The numbering of all tetrahedra. -/
def imageIndex : (Σ c, Fin (T c).card) ≃ Fin (Fintype.card (Σ c, Fin (T c).card)) :=
  Fintype.equivFin _

/-- The gluing of all tetrahedra. -/
def imageMate (a : Fin (Fintype.card (Σ c, Fin (T c).card)) × Fin 4) :
    Option (Fin (Fintype.card (Σ c, Fin (T c).card)) × Fin 4) :=
  ((T ((imageIndex T).symm a.1).1).mate (((imageIndex T).symm a.1).2, a.2)).map fun b =>
    (imageIndex T ⟨_, b.1⟩, b.2)

/-- The gluing on numbered tetrahedra. -/
theorem imageMate_index {c : ι} (a : Fin (T c).card × Fin 4) :
    imageMate T (imageIndex T ⟨c, a.1⟩, a.2) =
      ((T c).mate a).map fun b => (imageIndex T ⟨c, b.1⟩, b.2) := by
  let F : (Σ c, Fin (T c).card) → Option (Fin (Fintype.card (Σ c, Fin (T c).card)) × Fin 4) :=
    fun x => ((T x.1).mate (x.2, a.2)).map fun b => (imageIndex T ⟨x.1, b.1⟩, b.2)
  exact congrArg F ((imageIndex T).symm_apply_apply ⟨c, a.1⟩)

/-- A glued pair comes from one system. -/
theorem exists_of_imageMate {a b : Fin (Fintype.card (Σ c, Fin (T c).card)) × Fin 4}
    (h : imageMate T a = some b) : ∃ c a' b', (T c).mate a' = some b' ∧
      a = (imageIndex T ⟨c, a'.1⟩, a'.2) ∧ b = (imageIndex T ⟨c, b'.1⟩, b'.2) := by
  obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨_, _, b', hb', by simp, rfl⟩

/-- The tetrahedra in the union of the images. -/
def imageCell (t : Fin (Fintype.card (Σ c, Fin (T c).card))) :
    C(stdSimplex ℝ (Fin 4), imageSet j) :=
  (toImage j ((imageIndex T).symm t).1).comp
    ((T ((imageIndex T).symm t).1).cell ((imageIndex T).symm t).2)

/-- A numbered tetrahedron in the union. -/
theorem imageCell_index (c : ι) (t : Fin (T c).card) :
    imageCell T j (imageIndex T ⟨c, t⟩) = (toImage j c).comp ((T c).cell t) :=
  congrArg (fun x : Σ c, Fin (T c).card => (toImage j x.1).comp ((T x.1).cell x.2))
    ((imageIndex T).symm_apply_apply ⟨c, t⟩)

variable (hj : IsAlone T j)

/-- **The system on the union of the images**, with the images of the free sets as free set. -/
def imageSystem : TetraSystem (imageSet j) {w | ∃ c, ∃ v ∈ B c, toImage j c v = w} where
  card := Fintype.card (Σ c, Fin (T c).card)
  cell := imageCell T j
  positive t := (T ((imageIndex T).symm t).1).positive ((imageIndex T).symm t).2
  mate := imageMate T
  mate_symm a b h := by
    obtain ⟨c, a', b', hm, rfl, rfl⟩ := exists_of_imageMate T h
    rw [imageMate_index, (T c).mate_symm _ _ hm]
    rfl
  mate_ne a h := by
    obtain ⟨c, a', b', hm, ha, hb⟩ := exists_of_imageMate T h
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (ha.symm.trans hb)
    exact (T c).mate_ne a' (hm.trans (congrArg some (Prod.ext
      (eq_of_heq (Sigma.mk.inj ((imageIndex T).injective h₁)).2).symm h₂.symm)))
  cell_face a b h q := by
    obtain ⟨c, a', b', hm, rfl, rfl⟩ := exists_of_imageMate T h
    simp only [imageCell_index, ContinuousMap.comp_apply]
    rw [(T c).cell_face _ _ hm q]
  direction a b h := by
    obtain ⟨c, a', b', hm, rfl, rfl⟩ := exists_of_imageMate T h
    have key : ∀ t : Fin (T c).card,
        (T ((imageIndex T).symm (imageIndex T ⟨c, t⟩)).1).positive
          ((imageIndex T).symm (imageIndex T ⟨c, t⟩)).2 = (T c).positive t := fun t =>
      congrArg (fun x : Σ c, Fin (T c).card => (T x.1).positive x.2)
        ((imageIndex T).symm_apply_apply ⟨c, t⟩)
    rw [key, key]
    exact (T c).direction _ _ hm
  cell_injective u u' y y' hy h := by
    obtain ⟨⟨c, t⟩, rfl⟩ := (imageIndex T).surjective u
    obtain ⟨⟨c', t'⟩, rfl⟩ := (imageIndex T).surjective u'
    rw [imageCell_index, imageCell_index] at h
    obtain ⟨rfl, hv⟩ := Sigma.mk.inj (hj c t y hy c' _ (congrArg Subtype.val h).symm)
    rcases (T c').cell_injective t t' y y' hy (eq_of_heq hv).symm with
      ⟨rfl, rfl⟩ | ⟨l, l', hm, hl, hl', hi⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · refine Or.inr ⟨l, l', ?_, hl, hl', hi⟩
      have := imageMate_index T (t, l)
      rw [hm] at this
      exact this
  cell_surjective x := by
    obtain ⟨w, hw⟩ := x
    obtain ⟨c, v, rfl⟩ := mem_iUnion.1 hw
    obtain ⟨t, y, rfl⟩ := (T c).cell_surjective v
    exact ⟨imageIndex T ⟨c, t⟩, y, by rw [imageCell_index]; rfl⟩
  mem_boundary u y hy := by
    obtain ⟨⟨c, t⟩, rfl⟩ := (imageIndex T).surjective u
    rw [imageCell_index]
    have hmem : toImage j c ((T c).cell t y) ∈ {w | ∃ c, ∃ v ∈ B c, toImage j c v = w} ↔
        (T c).cell t y ∈ B c := by
      constructor
      · rintro ⟨c', v, hv, e⟩
        obtain ⟨rfl, hv'⟩ := Sigma.mk.inj (hj c t y hy c' v (congrArg Subtype.val e))
        obtain rfl := eq_of_heq hv'
        exact hv
      · exact fun h => ⟨c, _, h, rfl⟩
    refine hmem.trans (((T c).mem_boundary t y hy).trans
      (exists_congr fun l => and_congr_right fun _ => ?_))
    rw [imageMate_index T (t, l), Option.map_eq_none_iff]

/-- A numbered tetrahedron keeps its sign. -/
theorem positive_imageIndex (c : ι) (t : Fin (T c).card) :
    (imageSystem T j hj).positive (imageIndex T ⟨c, t⟩) = (T c).positive t :=
  congrArg (fun x : Σ c, Fin (T c).card => (T x.1).positive x.2)
    ((imageIndex T).symm_apply_apply ⟨c, t⟩)

/-- A numbered face keeps its direction. -/
theorem outgoing_imageIndex (c : ι) (a : Fin (T c).card × Fin 4) :
    (imageSystem T j hj).outgoing (imageIndex T ⟨c, a.1⟩, a.2) = (T c).outgoing a := by
  show ((imageSystem T j hj).positive _ == _) = ((T c).positive a.1 == _)
  rw [positive_imageIndex]

/-- **A chain of gluings of a system is one of the union.** -/
theorem eqvGen_imageSystem {c : ι} {x x' : Fin (T c).card × stdSimplex ℝ (Fin 4)}
    (h : EqvGen (T c).Glue x x') :
    EqvGen (imageSystem T j hj).Glue (imageIndex T ⟨c, x.1⟩, x.2)
      (imageIndex T ⟨c, x'.1⟩, x'.2) := by
  induction h with
  | rel a b hab =>
    obtain ⟨l, l', q, hm, ha, hb⟩ := hab
    refine EqvGen.rel _ _ ⟨l, l', q, ?_, ha, hb⟩
    exact (imageMate_index T (a.1, l)).trans (congrArg (Option.map _) hm)
  | refl a => exact EqvGen.refl _
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans _ _ _ ih'

end FieldTheoryResults.RimSystem

end
