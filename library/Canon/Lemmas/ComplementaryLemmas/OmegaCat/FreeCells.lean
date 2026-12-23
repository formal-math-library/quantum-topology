import Canon.Lemmas.ComplementaryLemmas.OmegaCat.Disk
import Canon.Lemmas.ComplementaryLemmas.OmegaCat.Skeleton
import Mathlib.AlgebraicTopology.RelativeCellComplex.Basic

/-!
# Strict ω-categories that are free on cells

A strict ω-category is free on given cells if a strict ω-functor on the cells of dimension less than
`n` extends to dimension `n`, uniquely, as soon as the images of the given `n`-cells are chosen. It
is then obtained from the initial object by attaching disks along their boundaries.

## Main definitions

* `ComplementaryLemmas.OmegaCat.IsFreeOn`: a strict ω-category is free on given cells.
* `ComplementaryLemmas.OmegaCat.IsFreeOn.cellComplex`: the presentation by attached disks.
-/

universe u

open CategoryTheory Limits HomotopicalAlgebra

namespace ComplementaryLemmas.OmegaCat

variable (X : OmegaCat.{u}) {E : ℕ → Type u} (c : ∀ n, E n → X.carrier)

/-- The strict ω-category `X` is free on the cells `c`: these have the right dimensions, and a
strict ω-functor on the cells of dimension less than `n` extends to those of dimension at most `n`
with prescribed values on the cells `c n`, in exactly one way, when the sources and targets of the
values are the images of the sources and targets. -/
structure IsFreeOn : Prop where
  src_cell (n : ℕ) (e : E n) : X.str.src n (c n e) = c n e
  exists_extension (n : ℕ) (Y : OmegaCat.{u}) (F : skel X n ⟶ Y) (y : E n → Y.carrier) :
    (∀ e, Y.str.src n (y e) = y e) →
    (∀ (m : ℕ) (e : E n) (a : (skel X n).carrier), m + 1 = n →
      ((skelVal X n).toFun a = X.str.src m (c n e) → F.toFun a = Y.str.src m (y e)) ∧
        ((skelVal X n).toFun a = X.str.tgt m (c n e) → F.toFun a = Y.str.tgt m (y e))) →
    ∃ G : skel X (n + 1) ⟶ Y, skelMap X n.le_succ ≫ G = F ∧
      ∀ (e : E n) (a : (skel X (n + 1)).carrier), (skelVal X (n + 1)).toFun a = c n e →
        G.toFun a = y e
  eq_of_eq (n : ℕ) (Y : OmegaCat.{u}) (G G' : skel X (n + 1) ⟶ Y) :
    skelMap X n.le_succ ≫ G = skelMap X n.le_succ ≫ G' →
    (∀ (e : E n) (a : (skel X (n + 1)).carrier), (skelVal X (n + 1)).toFun a = c n e →
      G.toFun a = G'.toFun a) → G = G'

namespace IsFreeOn

variable {X c} (h : IsFreeOn X c)

include h

/-- The strict ω-functor from the disk to a given cell. -/
theorem exists_cellMap (n : ℕ) (e : E n) :
    ∃ f : disk n ⟶ skel X (n + 1), (skelVal X (n + 1)).toFun (f.toFun (diskCell n)) = c n e := by
  have hx : (skel X (n + 1)).str.src n ⟨c n e, n, n.lt_succ_self, h.src_cell n e⟩ =
    ⟨c n e, n, n.lt_succ_self, h.src_cell n e⟩ := Subtype.ext (h.src_cell n e)
  obtain ⟨f, hf⟩ := exists_disk_hom hx
  exact ⟨f, congrArg (skelVal X (n + 1)).toFun hf⟩

/-- The strict ω-functor from the disk to a given cell. -/
noncomputable def cellMap (n : ℕ) (e : E n) : disk n ⟶ skel X (n + 1) :=
  (h.exists_cellMap n e).choose

/-- The strict ω-functor to a given cell sends the top cell to it. -/
theorem cellMap_diskCell (n : ℕ) (e : E n) :
    (skelVal X (n + 1)).toFun ((h.cellMap n e).toFun (diskCell n)) = c n e :=
  (h.exists_cellMap n e).choose_spec

/-- The boundary of a given cell consists of cells of lower dimension. -/
theorem cellMap_diskBoundary_mem (n : ℕ) (e : E n) (a : (diskBoundary.{u} n).carrier) :
    (diskIncl n ≫ h.cellMap n e ≫ skelVal X (n + 1)).toFun a ∈ below X n := by
  obtain _ | n := n
  · exact nomatch a
  · refine ⟨n, n.lt_succ_self, ?_⟩
    rw [← Hom.map_src, src_diskBoundary]

/-- The attaching map of a given cell. -/
noncomputable def boundaryMap (n : ℕ) (e : E n) : diskBoundary n ⟶ skel X n :=
  subLift _ _ (h.cellMap_diskBoundary_mem n e)

/-- The attaching map of a given cell is its restriction to the boundary. -/
theorem boundaryMap_comp (n : ℕ) (e : E n) :
    h.boundaryMap n e ≫ skelMap X n.le_succ = diskIncl n ≫ h.cellMap n e :=
  OmegaCat.hom_ext fun _ => rfl

/-- The attaching map sends the sides of the boundary to the source and the target of the given
cell. -/
theorem boundaryMap_side (n : ℕ) (e : E (n + 1)) :
    (skelVal X (n + 1)).toFun ((h.boundaryMap (n + 1) e).toFun (side false n)) =
        X.str.src n (c (n + 1) e) ∧
      (skelVal X (n + 1)).toFun ((h.boundaryMap (n + 1) e).toFun (side true n)) =
        X.str.tgt n (c (n + 1) e) := by
  have key (i : Bool) : (skelVal X (n + 1)).toFun ((h.boundaryMap (n + 1) e).toFun (side i n)) =
      (h.cellMap (n + 1) e ≫ skelVal X (n + 2)).toFun ((diskIncl (n + 1)).toFun (side i n)) := rfl
  rw [key, key, diskIncl_side_false, diskIncl_side_true, Hom.map_src, Hom.map_tgt, comp_toFun,
    h.cellMap_diskCell]
  exact ⟨rfl, rfl⟩

/-- The skeleton of dimension `n` is obtained by attaching a disk for each given cell. -/
theorem isPushout (n : ℕ) : IsPushout (sigmaDesc _ (h.boundaryMap n))
    (sigmaDesc _ fun e : E n => diskIncl n ≫ sigmaInj (fun _ => disk n) e)
    (skelMap X n.le_succ) (sigmaDesc _ (h.cellMap n)) := by
  have hex (s : PushoutCocone (sigmaDesc _ (h.boundaryMap n))
      (sigmaDesc _ fun e : E n => diskIncl n ≫ sigmaInj (fun _ => disk n) e)) :
      ∃ G : skel X (n + 1) ⟶ s.pt, skelMap X n.le_succ ≫ G = s.inl ∧
        ∀ (e : E n) (a : (skel X (n + 1)).carrier), (skelVal X (n + 1)).toFun a = c n e →
          G.toFun a = (sigmaInj (fun _ => disk n) e ≫ s.inr).toFun (diskCell n) := by
    refine h.exists_extension n s.pt s.inl _ (fun e => ?_) fun m e a hm => ?_
    · rw [← Hom.map_src, src_diskCell]
    · subst hm
      have key (i : Bool) : s.inl.toFun ((h.boundaryMap (m + 1) e).toFun (side i m)) =
          (sigmaInj (fun _ => disk (m + 1)) e ≫ s.inr).toFun
            ((diskIncl (m + 1)).toFun (side i m)) :=
        congrArg (fun F : sigma (fun _ : E (m + 1) => diskBoundary (m + 1)) ⟶ s.pt =>
          F.toFun ⟨e, side i m⟩) s.condition
      obtain ⟨h₀, h₁⟩ := h.boundaryMap_side m e
      refine ⟨fun ha => ?_, fun ha => ?_⟩
      · rw [skelVal_injective X _ (ha.trans h₀.symm), key, diskIncl_side_false, Hom.map_src]
      · rw [skelVal_injective X _ (ha.trans h₁.symm), key, diskIncl_side_true, Hom.map_tgt]
  choose G hG hG' using hex
  refine ⟨⟨OmegaCat.hom_ext fun _ => rfl⟩, ⟨PushoutCocone.IsColimit.mk _ G hG (fun s => ?_)
    fun s F hF hF' => h.eq_of_eq n _ _ _ (hF.trans (hG s).symm) fun e a ha => ?_⟩⟩
  · refine Cofan.IsColimit.hom_ext (isColimitSigmaCofan _) _ _ fun e => disk_hom_ext ?_
    exact hG' s e _ (h.cellMap_diskCell n e)
  · rw [hG' s e a ha, ← hF', skelVal_injective X _ (ha.trans (h.cellMap_diskCell n e).symm)]
    rfl

/-- A strict ω-category that is free on given cells is obtained from the initial object by attaching
disks along their boundaries, one for each of the cells. -/
noncomputable def cellComplex : RelativeCellComplex.{u} (J := ℕ)
    (fun n (_ : Unit) => diskIncl.{u} n) (initial.to X) where
  toTransfiniteCompositionOfShape := skelComposition X
  attachCells n _ :=
    { ι := E n
      π := fun _ => ()
      cofan₁ := sigmaCofan fun _ => diskBoundary n
      cofan₂ := sigmaCofan fun _ => disk n
      isColimit₁ := isColimitSigmaCofan _
      isColimit₂ := isColimitSigmaCofan _
      m := sigmaDesc _ fun e : E n => diskIncl n ≫ sigmaInj (fun _ => disk n) e
      hm := fun _ => OmegaCat.hom_ext fun _ => rfl
      g₁ := sigmaDesc _ (h.boundaryMap n)
      g₂ := sigmaDesc _ (h.cellMap n)
      isPushout := h.isPushout n }

/-- The atomic cells of a strict ω-category that is free on given cells are these cells. -/
theorem atomCell_cellComplex (n : ℕ) (e : E n) :
    CategoryTheory.Polygraph.atomCell h.cellComplex n e = c n e :=
  h.cellMap_diskCell n e

end IsFreeOn

end ComplementaryLemmas.OmegaCat
