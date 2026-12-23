/-
Unions of discs with repeated free discs, and with other names of the boundaries.
-/
import Canon.Lemmas.ChainFactorization.OpenPresentation.DiscLists
import Canon.Lemmas.ChainFactorization.TheoryCalabiYau.Basic

/-!
# Unions of discs in the category of open surfaces

A disc without marked points has degree `d`. So if `d` is odd, then a surface with two such discs
with the same brane has the chain zero. Strips that rename the boundaries of a union of discs give
the union of discs whose permutation is the conjugate one.

## Main results

* `ChainFactorization.CellList.IsDiscs.chainClass_eq_zero`: two equal discs without marked points.
* `ChainFactorization.CellList.IsDiscs.exists_homMk_eq_comp_relabelHom`,
  `exists_homMk_eq_relabelHom_comp`: other names of the boundaries.
-/

universe w u

noncomputable section

namespace ChainFactorization

open CategoryTheory CellItem TheoryCalabiYau

namespace CellList.IsDiscs

section Free

variable {K : Type w} [Field K] [CharZero K] {L : Type u} {d : ℤ} {α β : OpenClosedBoundary L}
  {l : CellList α β} {π : Equiv.Perm (Fin α.numOpen ⊕ Fin β.numOpen)} {s : Multiset L}

/-- Two equal discs without marked points have the chain zero, if their degree is odd. -/
theorem chainClass_eq_zero (h : l.IsDiscs π s) (hα : α.numClosed = 0) (hβ : β.numClosed = 0)
    (hd : Odd d) (hs : ¬ s.Nodup) (h2 : IsUnit (2 : K)) : chainClass K d l = 0 := by
  obtain ⟨m, t, rfl⟩ : ∃ m t, s = m ::ₘ m ::ₘ t := by
    simpa [Multiset.nodup_iff_ne_cons_cons] using hs
  have hp : (l.filterMap freeLabel).Perm (m :: m :: t.toList) :=
    Multiset.coe_eq_coe.1 (h.free.trans (by simp [← Multiset.cons_coe]))
  have key (A B C D : CellList α β) (x) : (A ++ (B ++ (x :: x :: C ++ D))).Perm
      (x :: x :: (A ++ B ++ (C ++ D))) := by
    rw [← List.append_assoc]
    exact List.perm_middle.trans (List.perm_middle.cons _)
  obtain ⟨hR, ε, hε⟩ := UpToSign.of_perm (K := K) (d := d) h.isNodal
    ((perm_sorted hα hβ l).trans ((((hp.map freeDisc).append_right _).append_left _
      |>.append_left _).trans (key _ _ (t.toList.map freeDisc) _ _)))
  have hx := chainClass_eq_smul (K := K) hR rfl
    (CellRelation.exchange (d := d) [] _ (freeDisc m) (freeDisc m))
  have hdeg : ((freeDisc m : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen)
      (Fin β.numOpen)).degree d) = d := by simp [CellItem.degree, cellDim, detCount]
  rw [hdeg, Int.negOnePow_odd _ (hd.mul hd)] at hx
  have h0 {M : Type _} [AddCommGroup M] [Module K M] {c : M}
      (hc : c = (((-1 : ℤˣ) : ℤ) : K) • c) (a : K) : a • c = 0 := by
    rw [h2.smul_eq_zero.1 (show (2 : K) • c = 0 by rw [two_smul]; nth_rw 1 [hc]; simp), smul_zero]
  exact hε.trans (h0 (M := SurfaceChains K d α β) hx _)

end Free

section Relabel

variable {K : Type u} [Field K] [CharZero K]
  {L : Type u} {d : ℤ} {X Y Z : Open K d L} {s : Multiset L}

/-- Outgoing boundaries with other names. -/
theorem exists_homMk_eq_comp_relabelHom (f : BoundaryIso Y.obj.boundary Z.obj.boundary)
    {l : CellList X.obj.boundary Y.obj.boundary} {l' : CellList X.obj.boundary Z.obj.boundary}
    {π : Equiv.Perm (Fin X.obj.boundary.numOpen ⊕ Fin Y.obj.boundary.numOpen)}
    (h : l.IsDiscs π s) (h' : l'.IsDiscs (((Equiv.refl _).sumCongr f.intervals).permCongr π) s) :
    ∃ ε : ℤˣ, (ObjectProperty.homMk (chainClass K d l') : X ⟶ Z) =
      ((ε : ℤ) : K) • (ObjectProperty.homMk (chainClass K d l) : X ⟶ Y) ≫ relabelHom f := by
  obtain ⟨-, ε, hε⟩ := h'.upToSign (K := K) (d := d) X.property Z.property
    (h.reindex (BoundaryIso.refl _) f)
  have hf := isNodal_relabelling _ _ f.closed f.intervals f.src_eq f.tgt_eq
  exact ⟨ε, InducedCategory.hom_ext (hε.trans (congrArg _
    ((glueChain_chainClass h.isNodal hf).trans
      (glueSum_relabelling_iso_right f h.isNodal)).symm))⟩

/-- Incoming boundaries with other names. -/
theorem exists_homMk_eq_relabelHom_comp (f : BoundaryIso X.obj.boundary Y.obj.boundary)
    {l : CellList X.obj.boundary Z.obj.boundary} {l' : CellList Y.obj.boundary Z.obj.boundary}
    {π : Equiv.Perm (Fin X.obj.boundary.numOpen ⊕ Fin Z.obj.boundary.numOpen)}
    (h : l.IsDiscs π s) (h' : l'.IsDiscs ((f.intervals.sumCongr (Equiv.refl _)).permCongr π) s) :
    ∃ ε : ℤˣ, (ObjectProperty.homMk (chainClass K d l) : X ⟶ Z) =
      ((ε : ℤ) : K) • relabelHom f ≫ (ObjectProperty.homMk (chainClass K d l') : Y ⟶ Z) := by
  have h₁ := h'.reindex f.symm (BoundaryIso.refl _)
  rw [show (f.symm.intervals.sumCongr (BoundaryIso.refl Z.obj.boundary).intervals).permCongr
    ((f.intervals.sumCongr (Equiv.refl _)).permCongr π) = π from
      (f.intervals.sumCongr (Equiv.refl _)).permCongr.symm_apply_apply π] at h₁
  obtain ⟨-, ε, hε⟩ := IsDiscs.upToSign (K := K) (d := d) X.property Z.property h h₁
  have hf := isNodal_relabelling _ _ f.closed f.intervals f.src_eq f.tgt_eq
  exact ⟨ε, InducedCategory.hom_ext (hε.trans (congrArg _
    ((glueChain_chainClass hf h'.isNodal).trans
      (glueSum_relabelling_iso_left f h'.isNodal)).symm))⟩

end Relabel

end CellList.IsDiscs

end ChainFactorization
