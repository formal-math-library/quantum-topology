/-
The blocks at one circle as morphisms of open surfaces.
-/
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.HomPresentation
import Canon.Lemmas.ChainFactorization.ClosedSector.CornerWords
import Canon.Lemmas.ChainFactorization.ClosedSector.Placed
import Canon.Lemmas.ChainFactorization.TheoryCalabiYau.Basic

/-!
# The blocks at one circle as morphisms

The degeneration of the generator of a based cyclic word at a block is the composite, in the
category of open surfaces, of reorderings of intervals, the disc of the block and the generator of
the word that is left.

* `ChainFactorization.ClosedSector.wordHom`: the identification of the intervals of a word.
* `ChainFactorization.ClosedSector.blockTerm_eq_act`: one block.
-/

universe u

noncomputable section

namespace ChainFactorization.ClosedSector

open CategoryTheory CellList ChainDGCategory DGSymmetricMonoidalCategory DerivedExtension
  TheoryCalabiYau

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u}

variable (K d L) in
/-- The object of one outgoing circle. -/
abbrev oneCircle : OpenClosed K d L := ⟨circleBoundary L⟩

/-- The intervals of a word as the open part of its generator. -/
def wordHom (W : ClosedWord L) :
    (openObject (arcs W.1) : Open K d L) ⟶
      genTarget (oneCircle K d L) (ClosedWord.cornersEquiv L W) :=
  relabelHom W.cornersIso

/-- The open part of the generator as the intervals of the word. -/
def wordHomInv (W : ClosedWord L) :
    genTarget (oneCircle K d L) (ClosedWord.cornersEquiv L W) ⟶
      (openObject (arcs W.1) : Open K d L) :=
  relabelHom W.cornersIso.symm

theorem wordHom_inv (W : ClosedWord L) :
    (wordHom W : (openObject (arcs W.1) : Open K d L) ⟶ _) ≫ wordHomInv W = 𝟙 _ :=
  ((relabelHom_comp (X := openObject (arcs W.1))
      (Y := genTarget (oneCircle K d L) (ClosedWord.cornersEquiv L W))
      (Z := openObject (arcs W.1)) _ _).trans
    (congrArg _ (BoundaryIso.self_trans_symm _))).trans (relabelHom_refl _)

theorem wordHomInv_hom (W : ClosedWord L) :
    (wordHomInv W : genTarget (oneCircle K d L) (ClosedWord.cornersEquiv L W) ⟶ _) ≫ wordHom W =
      𝟙 _ :=
  ((relabelHom_comp (X := genTarget (oneCircle K d L) (ClosedWord.cornersEquiv L W))
      (Y := openObject (arcs W.1))
      (Z := genTarget (oneCircle K d L) (ClosedWord.cornersEquiv L W)) _ _).trans
    (congrArg _ (BoundaryIso.symm_trans_self _))).trans (relabelHom_refl _)

theorem closedDegZero_wordHom (W : ClosedWord L) :
    closedDegZero (Open K d L) (wordHom W : (openObject (arcs W.1) : Open K d L) ⟶ _) :=
  closedDegZero_relabelHom _

/-- A relabelled cell as a composite with relabellings. -/
theorem openHom_reindex {X X' Y Y' : Open K d L}
    (e : BoundaryIso X.obj.boundary X'.obj.boundary)
    (f : BoundaryIso Y.obj.boundary Y'.obj.boundary)
    {l : CellList X.obj.boundary Y.obj.boundary} (hl : l.IsNodal) :
    (openHom (chainClass K d (l.reindex e f)) : X' ⟶ Y') =
      relabelHom (X := X') (Y := X) e.symm ≫ openHom (chainClass K d l) ≫
        relabelHom (X := Y) (Y := Y') f := by
  refine InducedCategory.hom_ext ?_
  show chainClass K d (l.reindex e f) = glueChain K d _ _ _ (surfaceRelabel K d e.symm)
    (glueChain K d _ _ _ (chainClass K d l) (surfaceRelabel K d f))
  rw [surfaceRelabel, surfaceRelabel, glueChain_chainClass hl (isNodal_relabelling_iso f),
    glueSum_relabelling_iso_right f hl,
    glueChain_chainClass (isNodal_relabelling_iso e.symm) (hl.reindex _ f),
    glueSum_relabelling_iso_left e.symm (hl.reindex _ f), reindex_reindex]
  congr 2

/-- A position as the image of the one that a reordering moves to it. -/
theorem val_symm_of_dest {α β : List (L × L)} (τ : IntervalPerm α β) {p : ℕ} (hp : p < α.length)
    {q : Fin β.length} (h : τ.dest p = q.val) : (τ.equiv.symm q).val = p := by
  rw [show q = τ.equiv ⟨p, hp⟩ from Fin.ext (by rw [← h, IntervalPerm.dest, dif_pos hp]),
    Equiv.symm_apply_apply]

/-- A disc beside intervals between the open parts of two generators. -/
theorem openHom_reindex_cellBeside (W V : ClosedWord L) {P : List (L × L)} {g : Disc L}
    (τ : IntervalPerm (arcs W.1) (P ++ g.source)) (ρ : IntervalPerm (P ++ g.target) (arcs V.1)) :
    (openHom (chainClass K d ((g.cellBeside P).reindex (τ.boundaryIso.symm.trans W.cornersIso)
        (ρ.boundaryIso.trans V.cornersIso))) :
      genTarget (oneCircle K d L) (ClosedWord.cornersEquiv L W) ⟶
        genTarget (oneCircle K d L) (ClosedWord.cornersEquiv L V)) =
      (wordHomInv W : genTarget (oneCircle K d L) (ClosedWord.cornersEquiv L W) ⟶ _) ≫
        permHom τ ≫ discHom g P ≫ permHom ρ ≫ wordHom V := by
  refine (openHom_reindex (X := openObject (P ++ g.source))
    (X' := genTarget (oneCircle K d L) (ClosedWord.cornersEquiv L W))
    (Y := openObject (P ++ g.target))
    (Y' := genTarget (oneCircle K d L) (ClosedWord.cornersEquiv L V))
    (τ.boundaryIso.symm.trans W.cornersIso) (ρ.boundaryIso.trans V.cornersIso)
    (g.isNodal_cellBeside P)).trans ?_
  have e₁ : (wordHomInv W : genTarget (oneCircle K d L) (ClosedWord.cornersEquiv L W) ⟶ _) ≫
      permHom τ = relabelHom (X := genTarget (oneCircle K d L) (ClosedWord.cornersEquiv L W))
        (Y := openObject (P ++ g.source)) (τ.boundaryIso.symm.trans W.cornersIso).symm :=
    (relabelHom_comp (X := genTarget (oneCircle K d L) (ClosedWord.cornersEquiv L W))
      (Y := openObject (arcs W.1)) (Z := openObject (P ++ g.source)) _ _).trans
      (congrArg _ (BoundaryIso.ext_apply (fun c => c.elim0) fun _ => rfl))
  have e₂ : (permHom ρ : (openObject (P ++ g.target) : Open K d L) ⟶ _) ≫ wordHom V =
      relabelHom (X := openObject (P ++ g.target))
        (Y := genTarget (oneCircle K d L) (ClosedWord.cornersEquiv L V))
        (ρ.boundaryIso.trans V.cornersIso) :=
    relabelHom_comp (X := openObject (P ++ g.target)) (Y := openObject (arcs V.1))
      (Z := genTarget (oneCircle K d L) (ClosedWord.cornersEquiv L V)) _ _
  refine (congrArg₂ (fun a b => a ≫ (discHom g P : (openObject (P ++ g.source) : Open K d L) ⟶ _)
    ≫ b) e₁.symm e₂.symm).trans ?_
  simp only [Category.assoc]

/-- A block of the boundary by any relabelled generating disc with the same intervals. -/
theorem blockTerm_eq_glueSum {u v : List L} {s i j : ℕ} (hs : 2 ≤ s) (hi : i + s ≤ u.length)
    (hj : j < u.length) (hc : CyclicBar.collapse i s j = 0)
    (hv : v = blockWord (u.rotate (u.length - j)) i s) {P : List (L × L)} {g : Disc L}
    (e : BoundaryIso (openBoundary (P ++ g.source)) (circleTarget u))
    (f : BoundaryIso (openBoundary (P ++ g.target)) (circleTarget v))
    (hg : g.source.length = s) (ht : g.target.length = 1) (hP : P.length + s = u.length)
    (hin : ∀ k : Fin g.source.length,
      (discIn e k).val = (i + k.val + (u.length - j)) % u.length)
    (hbeside : ∀ m : Fin P.length,
      (besideIn e f m).1.val =
          ((if m.val < i then m.val else m.val + s) + (u.length - j)) % u.length ∧
        (besideIn e f m).2.val = if m.val < i then m.val else m.val + 1)
    (hout : (discOut f ht).val = i) :
    blockTerm K d u s i j =
      glueSum K d ((g.cellBeside P).reindex e f) (genCell (circleWord v)) := by
  subst hv
  have hlen : i < (blockWord (u.rotate (u.length - j)) i s).length := by simp; omega
  have hne : ∀ c, circleWord (blockWord (u.rotate (u.length - j)) i s) c ≠ [] :=
    fun _ => List.ne_nil_of_length_pos (Nat.lt_of_le_of_lt (Nat.zero_le i) hlen)
  rw [blockTerm, dif_pos hlen,
    glueSum_genCell K d rfl hne (chainClass_degeneration_genCell K d u hs hi hj hc hlen).1,
    glueSum_genCell K d rfl hne ((g.isNodal_cellBeside P).reindex e f),
    chainClass_blockDisc (K := K) (d := d) hi hlen e f hg ht hP hin hbeside hout]

/-- The generator of a word after a cell, as the action of the morphism of that cell. -/
theorem act_openHom_gen (W V : ClosedWord L)
    {φ : CellList (circleTarget W.corners) (circleTarget V.corners)} (hφ : φ.IsNodal) :
    (homFunctor (openInclusion K d L) (oneCircle K d L)).act
        (openHom (chainClass K d φ) :
          genTarget (oneCircle K d L) (ClosedWord.cornersEquiv L W) ⟶
            genTarget (oneCircle K d L) (ClosedWord.cornersEquiv L V))
        (chainClass K d (genCell (ClosedWord.cornersEquiv L V).1)) =
      glueSum K d φ (genCell (circleWord V.corners)) :=
  (act_gen (oneCircle K d L) (ClosedWord.cornersEquiv L V)
    (genTarget (oneCircle K d L) (ClosedWord.cornersEquiv L W)) _).trans
    (glueSum_genCell K d rfl (ClosedWord.cornersEquiv L V).2 hφ).symm

/-- **One block of the boundary of a generator**: any reorderings that bring the block behind the
other intervals, in their order, and the new interval back to the place of the block, give it. -/
theorem blockTerm_eq_act {W V : ClosedWord L} {s i j : ℕ} (hs : 2 ≤ s) (hi : i + s ≤ W.size)
    (hj : j < W.size) (hc : CyclicBar.collapse i s j = 0)
    (hV : V.corners = blockWord (W.corners.rotate (W.size - j)) i s)
    {P : List (L × L)} {g : Disc L} (hg : g.source.length = s) (ht : g.target.length = 1)
    (τ : IntervalPerm (arcs W.1) (P ++ g.source)) (ρ : IntervalPerm (P ++ g.target) (arcs V.1))
    (hτ : ∀ k < s, τ.dest ((i + k + (W.size - j)) % W.size) = P.length + k)
    (hτ' : ∀ m < P.length,
      τ.dest (((if m < i then m else m + s) + (W.size - j)) % W.size) = m)
    (hρ : ∀ m < P.length, ρ.dest m = if m < i then m else m + 1)
    (hρ' : ρ.dest P.length = i) :
    blockTerm K d W.corners s i j =
      (homFunctor (openInclusion K d L) (oneCircle K d L)).act
        ((wordHomInv W : genTarget (oneCircle K d L) (ClosedWord.cornersEquiv L W) ⟶ _) ≫
          permHom τ ≫ discHom g P ≫ permHom ρ ≫ wordHom V)
        (chainClass K d (genCell (ClosedWord.cornersEquiv L V).1)) := by
  have hn := W.length_corners
  have hW := W.length_arcs_val
  have hlt := τ.length_eq
  rw [List.length_append] at hlt
  set e : BoundaryIso (openBoundary (P ++ g.source)) (circleTarget W.corners) :=
    τ.boundaryIso.symm.trans W.cornersIso with he
  set f : BoundaryIso (openBoundary (P ++ g.target)) (circleTarget V.corners) :=
    ρ.boundaryIso.trans V.cornersIso with hf
  rw [blockTerm_eq_glueSum hs (hn.symm ▸ hi) (hn.symm ▸ hj) hc (hn.symm ▸ hV) e f hg ht
    (by omega) (fun k => ?hin) (fun m => ⟨?hbin, ?hbout⟩) ?hout]
  · rw [← openHom_reindex_cellBeside W V τ ρ]
    exact (act_openHom_gen W V ((g.isNodal_cellBeside P).reindex e f)).symm
  case hin =>
    have h := val_symm_of_dest τ (p := (i + k.val + (W.size - j)) % W.size)
      ((Nat.mod_lt _ W.one_le_size).trans_eq hW.symm)
      (q := (appendIso P g.source).intervals (Fin.natAdd _ k)) (hτ k.val (hg ▸ k.isLt))
    rw [hn]
    exact h
  case hbin =>
    have h := val_symm_of_dest τ
      (p := ((if m.val < i then m.val else m.val + s) + (W.size - j)) % W.size)
      ((Nat.mod_lt _ W.one_le_size).trans_eq hW.symm)
      (q := (appendIso P g.source).intervals (Fin.castAdd _ m)) (hτ' m.val m.isLt)
    rw [hn]
    exact h
  case hbout =>
    have h := hρ m.val m.isLt
    rw [IntervalPerm.dest, dif_pos (by rw [List.length_append]; omega)] at h
    exact h
  case hout =>
    have h := hρ'
    rw [IntervalPerm.dest, dif_pos (by rw [List.length_append, ht]; omega)] at h
    exact h

end ChainFactorization.ClosedSector
