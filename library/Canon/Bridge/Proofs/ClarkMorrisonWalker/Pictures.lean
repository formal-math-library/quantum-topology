/-
The pictures of the local relations, in the two parts of the library.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.GenusZero
import Canon.Bridge.Proofs.ClarkMorrisonWalker.Insertion

/-!
# The pictures of the relations in both forms

Each picture of the relations between dotted disoriented surfaces is, up to relabelling, the
picture of the same name in the other form.

## Main results

* `ClarkMorrisonWalker.circlesRelabelling`, `ClarkMorrisonWalker.fourMarksRelabelling`;
* `ClarkMorrisonWalker.LocalPicture.matches_sphere`, `matches_disc`, `matches_tube`,
  `matches_discPair_withDots`, `matches_seamDisc`, `matches_facingSeams`, `matches_turnedSeams`.
-/

noncomputable section

open scoped Classical

namespace ClarkMorrisonWalker

attribute [local instance] DisorientedSmoothing.circleFintype DisorientedSmoothing.sourceFintype
  DisorientedSmoothing.sinkFintype

open Sum
open Canon.ClarkMorrisonWalker (Relabelling)
open Canon.ClarkMorrisonWalker.LocalPictures (closedRegion withDots)

/-- Circles without marks in both forms. -/
def circlesRelabelling (C : Type) [Fintype C] [DecidableEq C] :
    Relabelling (DisorientedSmoothing.ofCircles C).toOther
      (Canon.ClarkMorrisonWalker.DisorientedSmoothing.ofCircles C) where
  circle := Equiv.refl _
  mark := ⟨fun m => (Sum.elim PEmpty.elim PEmpty.elim m), Empty.elim,
    fun m => (Sum.elim PEmpty.elim PEmpty.elim m), fun m => m.elim⟩
  isSink_mark m := (Sum.elim PEmpty.elim PEmpty.elim m)
  interval_mark x := (Sum.elim PEmpty.elim PEmpty.elim x.1)

/-- The circle with four marks in both forms. -/
def fourMarksRelabelling :
    Relabelling LocalPicture.fourMarks.toOther Canon.ClarkMorrisonWalker.LocalPictures.fourMarks
        where
  circle := ⟨fun c => PEmpty.elim c, Empty.elim, fun c => PEmpty.elim c, fun c => c.elim⟩
  mark :=
    { toFun := Sum.elim (fun s => (s, !s)) fun t => (t, t)
      invFun := fun m => if m.1 = m.2 then inr m.1 else inl m.1
      left_inv := by rintro (s | t) <;> [cases s; cases t] <;> rfl
      right_inv := by rintro ⟨⟨⟩, ⟨⟩⟩ <;> rfl }
  isSink_mark := by rintro (s | t) <;> [cases s; cases t] <;> rfl
  interval_mark := by rintro ⟨s | t, b⟩ <;> [cases s; cases t] <;> cases b <;> rfl

namespace DisorientedSurface

/-- The product on the empty smoothing in both forms. -/
theorem matches_product_empty :
    (DisorientedSurface.product DisorientedSmoothing.empty).Matches emptyRelabelling
      (Canon.ClarkMorrisonWalker.DisorientedSurface.refl _) :=
  ((show (DisorientedSurface.product DisorientedSmoothing.empty).toOther.IsHomeomorphic
      (Canon.ClarkMorrisonWalker.DisorientedSurface.refl DisorientedSmoothing.empty.toOther) from
    Quotient.exact ((toOtherCob_mk (DisorientedSurface.product
        DisorientedSmoothing.empty)).symm.trans
      (toOtherCob_id _))).relabel emptyRelabelling emptyRelabelling).trans
    (Canon.ClarkMorrisonWalker.DisorientedSurface.isHomeomorphic_refl_relabel emptyRelabelling)

end DisorientedSurface

namespace LocalPicture

local instance {S T : DisorientedSmoothing} (Y : DisorientedSurface S T) : Fintype Y.Region :=
  Fintype.ofFinite _

local instance {S T : DisorientedSmoothing} (Y : DisorientedSurface S T) : Fintype Y.Seam :=
  Fintype.ofFinite _

open DisorientedSurface (Matches isHomeomorphic_relabel_of_pieces)

/-- A dotted sphere in both forms. -/
theorem matches_sphere_withDots (k : ℕ) :
    (sphere.withDots fun _ => k).Matches emptyRelabelling
      (withDots (closedRegion 0) fun _ => k) := by
  refine ⟨⟨fun z => PEmpty.elim z, Empty.elim, fun z => PEmpty.elim z, fun z => z.elim⟩,
    fun m => isEmptyElim m, ?_⟩
  have hu : (Finset.univ : Finset (sphere.withDots fun _ => k).Region).val = {()} := by
    rw [show (Finset.univ : Finset (sphere.withDots fun _ => k).Region) = {()} from
      Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ _, fun _ _ => rfl⟩]
    rfl
  refine (congrArg (fun s => ((Multiset.map _ s).map _).map _) hu).trans ?_
  simp only [withDots, closedRegion, Multiset.map_singleton]
  refine congrArg (fun x => ({x} : Multiset _)) (Canon.BarNatan.ComponentData.ext ?_ ?_ rfl)
  · ext a
    rcases a with a | a | a <;> exact isEmptyElim a
  · show 4 * (2 : ℤ) - (((sphere.withDots fun _ => k).markSides _).card : ℤ) = 8 - 8 * (0 : ℕ)
    have : IsEmpty (Canon.ClarkMorrisonWalker.BoundarySide DisorientedSmoothing.empty.toOther
        DisorientedSmoothing.empty.toOther) := ⟨fun x => isEmptyElim
          (α := EndMark DisorientedSmoothing.empty DisorientedSmoothing.empty) x.1⟩
    exact (fun n (hn : n = 0) => by subst hn; norm_num :
      ∀ n : ℕ, n = 0 → 4 * (2 : ℤ) - n = 8 - 8 * (0 : ℕ)) _
        (Finset.card_eq_zero.2 (Finset.eq_empty_of_isEmpty _))

/-- A sphere in both forms. -/
theorem matches_sphere : sphere.Matches emptyRelabelling (closedRegion 0) :=
  matches_sphere_withDots 0

/-- The disc in both forms, with dots. -/
theorem matches_disc_withDots (k : ℕ) :
    (disc.withDots fun _ => k).Matches (circlesRelabelling Unit)
      (withDots Canon.ClarkMorrisonWalker.LocalPictures.disc fun _ => k) :=
  isHomeomorphic_relabel_of_pieces _ _ _ _
    ⟨fun z => PEmpty.elim z, Empty.elim, fun z => PEmpty.elim z, fun z => z.elim⟩
    (fun m => isEmptyElim m) (fun _ => ()) id Function.injective_id
    (fun r => ⟨inl r, rfl⟩) (fun _ => rfl) (fun _ => zero_le_one) (fun _ => k) (fun _ => rfl)
    (by simp only [withDots, Canon.ClarkMorrisonWalker.LocalPictures.disc,
        Canon.ClarkMorrisonWalker.DisorientedSurface.ofPieces, Multiset.map_map]; rfl)

/-- The disc in both forms. -/
theorem matches_disc :
    disc.Matches (circlesRelabelling Unit) Canon.ClarkMorrisonWalker.LocalPictures.disc :=
  isHomeomorphic_relabel_of_pieces _ _ _ _
    ⟨fun z => PEmpty.elim z, Empty.elim, fun z => PEmpty.elim z, fun z => z.elim⟩
    (fun m => isEmptyElim m) (fun _ => ()) id Function.injective_id
    (fun r => ⟨inl r, rfl⟩) (fun _ => rfl) (fun _ => zero_le_one) (fun _ => 0) (fun _ => rfl) rfl

/-- The tube in both forms. -/
theorem matches_tube :
    tube.Matches (circlesRelabelling Bool)
      (Canon.ClarkMorrisonWalker.LocalPictures.twoCircles true) :=
  isHomeomorphic_relabel_of_pieces _ _ _ _
    ⟨fun z => PEmpty.elim z, Empty.elim, fun z => PEmpty.elim z, fun z => z.elim⟩
    (fun m => isEmptyElim m)
    (Sum.elim (fun c => true || c) (Sum.elim Fin.elim0 fun x => x.1.elim)) (fun _ => true)
    (fun _ _ _ => rfl) (fun r => ⟨inl true, rfl⟩)
    (fun a => by
      rcases a with c | c | ⟨z, -⟩
      exacts [rfl, c.elim, z.elim])
    (fun _ => le_rfl) (fun _ => 0) (fun _ => rfl) rfl

/-- The discs on two circles in both forms, one of them dotted. -/
theorem matches_discPair_withDots (b : Bool) :
    (discPair.withDots fun r : Bool => if r = b then 1 else 0).Matches (circlesRelabelling Bool)
      (withDots (Canon.ClarkMorrisonWalker.LocalPictures.twoCircles false)
        fun s => if inl b ∈ s then 1 else 0) :=
  isHomeomorphic_relabel_of_pieces _ _ _ _
    ⟨fun z => PEmpty.elim z, Empty.elim, fun z => PEmpty.elim z, fun z => z.elim⟩
    (fun m => isEmptyElim m)
    (Sum.elim (fun c => false || c) (Sum.elim Fin.elim0 fun x => x.1.elim)) id
    Function.injective_id (fun r => ⟨inl r, rfl⟩)
    (fun a => by
      rcases a with c | c | ⟨z, -⟩
      exacts [Bool.false_or c, c.elim, z.elim])
    (fun _ => zero_le_one)
    (fun q => if inl b ∈ (Finset.univ.filter fun a : Bool ⊕ Fin 0 ⊕ Empty × Bool =>
      Sum.elim (fun c => false || c) (Sum.elim Fin.elim0 fun x => x.1.elim) a = q) then 1 else 0)
    (fun r => by cases r <;> cases b <;> simp [DisorientedSurface.withDots, id])
    (by simp only [withDots, Canon.ClarkMorrisonWalker.LocalPictures.twoCircles,
        Canon.ClarkMorrisonWalker.DisorientedSurface.ofPieces, Multiset.map_map]; rfl)

/-- The disc with a seam in both forms. -/
theorem matches_seamDisc (inward : Bool) :
    (seamDisc inward).Matches (circlesRelabelling Unit)
      (Canon.ClarkMorrisonWalker.LocalPictures.seamDisc inward) :=
  isHomeomorphic_relabel_of_pieces _ _ _ _ (Equiv.refl _) (fun m => isEmptyElim m)
    (Sum.elim (fun _ => !inward) (Sum.elim Fin.elim0 Prod.snd))
        (fun r : Bool => bif r then inward else !inward)
    (by
      intro a b
      cases inward <;> cases a <;> cases b <;>
        first | exact fun _ => rfl | (intro h; exact absurd h (by decide)))
    (fun r => by
      cases r
      · exact ⟨inl (), rfl⟩
      · exact ⟨inr (inr ((), inward)), by cases inward <;> rfl⟩)
    (fun a => by
      rcases a with c | c | ⟨z, b⟩
      · cases inward <;> rfl
      · exact c.elim
      · cases inward <;> cases b <;> rfl)
    (fun r => by cases r <;> first | exact zero_le_one | exact le_rfl) (fun _ => 0) (fun _ => rfl)
        rfl

/-- The disc with a seam in both forms, the small disc dotted if `small`, the other region if
not. -/
theorem matches_seamDisc_withDots (inward small : Bool) :
    ((seamDisc inward).withDots fun r : Bool => if r = small then 1 else 0).Matches
      (circlesRelabelling Unit)
      (withDots (Canon.ClarkMorrisonWalker.LocalPictures.seamDisc inward)
        fun s => if inl () ∈ s then (bif small then 0 else 1) else (bif small then 1 else 0)) :=
  isHomeomorphic_relabel_of_pieces _ _ _ _ (Equiv.refl _) (fun m => isEmptyElim m)
    (Sum.elim (fun _ => !inward) (Sum.elim Fin.elim0 Prod.snd))
        (fun r : Bool => bif r then inward else !inward)
    (by
      intro a b
      cases inward <;> cases a <;> cases b <;>
        first | exact fun _ => rfl | (intro h; exact absurd h (by decide)))
    (fun r => by
      cases r
      · exact ⟨inl (), rfl⟩
      · exact ⟨inr (inr ((), inward)), by cases inward <;> rfl⟩)
    (fun a => by
      rcases a with c | c | ⟨z, b⟩
      · cases inward <;> rfl
      · exact c.elim
      · cases inward <;> cases b <;> rfl)
    (fun r => by cases r <;> first | exact zero_le_one | exact le_rfl)
    (fun q => if inl () ∈ (Finset.univ.filter fun a : Unit ⊕ Fin 0 ⊕ Unit × Bool =>
      Sum.elim (fun _ => !inward) (Sum.elim Fin.elim0 Prod.snd) a = q) then
          (bif small then 0 else 1)
      else (bif small then 1 else 0))
    (fun r => by cases r <;> cases small <;> cases inward <;>
      simp [DisorientedSurface.withDots])
    (by simp only [withDots, Canon.ClarkMorrisonWalker.LocalPictures.seamDisc,
        Canon.ClarkMorrisonWalker.DisorientedSurface.ofPieces, Multiset.map_map]; rfl)

/-- The facing seams in both forms. -/
theorem matches_facingSeams :
    facingSeams.Matches fourMarksRelabelling
      Canon.ClarkMorrisonWalker.LocalPictures.facingSeams :=
  isHomeomorphic_relabel_of_pieces _ _ _ _ ⟨not, not, Bool.not_not, Bool.not_not⟩
    (by
      rintro ((s | t) | (e | e))
      · cases s <;> rfl
      · cases t <;> rfl
      · exact e.elim
      · exact e.elim)
    (Sum.elim Empty.elim (Sum.elim Fin.elim0 fun x => if x.2 then none else some x.1))
    (Option.map not) (Option.map_injective fun a b h => by cases a <;> cases b <;> simp_all)
    (fun r => by
      cases r with
      | none => exact ⟨inr (inr (true, true)), rfl⟩
      | some z => exact ⟨inr (inr (z, false)), rfl⟩)
    (fun a => by
      rcases a with c | c | ⟨z, b⟩
      · exact c.elim
      · exact c.elim
      · cases b <;> cases z <;> rfl)
    (fun _ => zero_le_one) (fun _ => 0) (fun _ => rfl) rfl

/-- The turned seams in both forms. -/
theorem matches_turnedSeams :
    turnedSeams.Matches fourMarksRelabelling
      Canon.ClarkMorrisonWalker.LocalPictures.turnedSeams :=
  isHomeomorphic_relabel_of_pieces _ _ _ _ (Equiv.refl _)
    (by
      rintro ((s | t) | (e | e))
      · cases s <;> rfl
      · cases t <;> rfl
      · exact e.elim
      · exact e.elim)
    (Sum.elim Empty.elim (Sum.elim Fin.elim0 fun x => if x.2 then some x.1 else none))
    id Function.injective_id
    (fun r => by
      cases r with
      | none => exact ⟨inr (inr (true, false)), rfl⟩
      | some z => exact ⟨inr (inr (z, true)), rfl⟩)
    (fun a => by
      rcases a with c | c | ⟨z, b⟩
      · exact c.elim
      · exact c.elim
      · cases b <;> cases z <;> rfl)
    (fun _ => zero_le_one) (fun _ => 0) (fun _ => rfl) rfl

end LocalPicture

end ClarkMorrisonWalker

end
