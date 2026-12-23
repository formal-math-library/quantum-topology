/-
Annuli freely generate modulo units, at the level of chains.
-/
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.CornerUnits
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.GraftCut
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.Lowering
import Canon.Lemmas.ChainFactorization.Cellular.Boundary.Surface

/-!
# The annuli generate freely modulo units

For open incoming boundary `α` every chain to `β` is a sum over the words `w` of composites with
the generator of `w`; such a sum vanishes only if each summand comes from units; the boundary of a
generator involves only generators of smaller total length; units and merges are cycles.

* `ChainFactorization.CellList.iSup_range_graftChain`: the generators generate.
* `ChainFactorization.CellList.mem_unitCells_of_graftChain_eq_zero`: relations come from units.
* `ChainFactorization.CellList.boundarySum_genCell_mem`: the boundary lowers the weight.
-/

universe w u

namespace ChainFactorization.CellList

open scoped DirectSum

variable (K : Type w) [CommRing K] {L : Type u} (d : ℤ) {α β : OpenClosedBoundary L}

/-- The total length of the words of a generator. -/
def weight (w : Fin β.numClosed → List L) : ℕ := ∑ c, (w c).length

/-- Composing a cell with a generator is grafting its chain. -/
theorem glueSum_genCell {w : Fin β.numClosed → List L} (hα : α.numClosed = 0)
    (hne : ∀ c, w c ≠ []) {φ : CellList α (cutBoundary β w)} (hφ : φ.IsNodal) :
    glueSum K d φ (genCell w) = graftChain K d w hα hne (chainClass K d φ) := by
  rw [glueSum_eq_chainClass K d rfl, graftChain_chainClass K hα hne hφ,
    (chainClass_openGlue_genCell hne hφ).1]

/-- A cell with the words `w` is a combination of the generator of `w`. -/
theorem chainClass_mem_range_graftChain (hα : α.numClosed = 0) {w : Fin β.numClosed → List L}
    (hne : ∀ c, w c ≠ []) {l : CellList α β} (hl : l.IsNodal) (hw : HasWords w l) :
    chainClass K d l ∈ LinearMap.range (graftChain (α := α) K d w hα hne) := by
  rw [chainClass_eq_graft_cut K d hα hne hl hw]
  exact Submodule.smul_mem _ _ (LinearMap.mem_range_self _ _)

/-- **The generators generate.** -/
theorem iSup_range_graftChain (hα : α.numClosed = 0) :
    (⨆ w : Words β, LinearMap.range (graftChain (α := α) K d w.1 hα w.2)) = ⊤ := by
  set S := ⨆ w : Words β, LinearMap.range (graftChain (α := α) K d w.1 hα w.2)
  have h : S.mkQ = 0 := surfaceChains_ext fun l hl => by
    obtain ⟨w, hw, hne⟩ := exists_hasWords hl hα
    rw [LinearMap.zero_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact le_iSup (fun w : Words β => LinearMap.range (graftChain (α := α) K d w.1 hα w.2))
      ⟨w, hne⟩ (chainClass_mem_range_graftChain K d hα hne hl hw)
  rw [← S.ker_mkQ, h, LinearMap.ker_zero]

open Classical in
/-- **Relations between generators come from units.** -/
theorem mem_unitCells_of_graftChain_eq_zero (hα : α.numClosed = 0)
    (z : ⨁ w : Words β, SurfaceChains K d α (cutBoundary β w.1))
    (hz : DirectSum.toModule K (Words β) (SurfaceChains K d α β)
      (fun w => graftChain (α := α) K d w.1 hα w.2) z = 0) (w : Words β) :
    z w ∈ unitCells K d w.1 := by
  have key : cutChain K d w.1 hα ∘ₗ DirectSum.toModule K (Words β) (SurfaceChains K d α β)
      (fun w => graftChain (α := α) K d w.1 hα w.2) =
      (unitCells K d w.1).mkQ ∘ₗ
        DirectSum.component K (Words β) (fun w => SurfaceChains K d α (cutBoundary β w.1)) w := by
    refine DirectSum.linearMap_ext K fun v => LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, DirectSum.toModule_lof]
    rcases eq_or_ne v w with rfl | hv
    · rw [cutChain_graftChain K d hα v.2, DirectSum.component.lof_self]
    · rw [cutChain_graftChain_of_ne K d hα v.2 fun h => hv (Subtype.ext h.symm),
        DirectSum.component.of, dif_neg hv, map_zero]
  have h := LinearMap.congr_fun key z
  rw [LinearMap.comp_apply, hz, map_zero] at h
  exact (Submodule.Quotient.mk_eq_zero _).1 h.symm

/-- **The boundary of a generator lowers the weight.** -/
theorem boundarySum_genCell_mem (w : Words β) :
    boundarySum K d (genCell w.1) ∈ ⨆ (w' : Words β) (_ : weight w'.1 < weight w.1),
      LinearMap.range (graftChain (α := cutBoundary β w.1) K d w'.1 rfl w'.2) := by
  refine list_sum_mem fun x hx => ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
  refine Submodule.smul_mem _ _ ?_
  have hs := (isNodal_boundaryTerms d (isNodal_genCell w.1 w.2) ht).1
  obtain ⟨w', hw', hne⟩ := exists_hasWords hs rfl
  exact le_iSup₂ (f := fun (w' : Words β) (_ : weight w'.1 < weight w.1) =>
      LinearMap.range (graftChain (α := cutBoundary β w.1) K d w'.1 rfl w'.2)) ⟨w', hne⟩
    (sum_length_lt_of_mem_boundaryTerms w.2 ht hs hw')
    (chainClass_mem_range_graftChain K d rfl hne hs hw')

/-- A cell whose components are discs with at most three slots has no boundary. -/
theorem boundaryTerms_eq_nil {γ δ : OpenClosedBoundary L} (l : CellList γ δ)
    (h : ∀ x ∈ l, x.annulusIndex = none ∧ x.word.length ≤ 3) : l.boundaryTerms d = [] := by
  have hg : ∀ g : CellList γ δ,
      (∀ x ∈ g, x.annulusIndex = none ∧ x.word.length ≤ 3) → splitList d g = [] := by
    intro g
    induction g with
    | nil => intro; rfl
    | cons x g ih =>
      intro hg
      have hx : x.splitTerms d = [] := List.eq_nil_iff_forall_not_mem.2 fun t ht => by
        obtain ⟨h₁, h₂⟩ := hg x List.mem_cons_self
        have := annulusSize_splitTerms_lt (Or.inr h₂) ht
        cases x <;> simp [annulusSize, CellItem.annulusIndex] at h₁ this
      rw [splitList, hx, ih fun y hy => hg y (List.mem_cons_of_mem x hy)]
      rfl
  refine hg _ fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  obtain ⟨h₁, h₂⟩ := h y hy
  cases y <;> simp_all [CellItem.mapSlots, CellItem.annulusIndex, CellItem.word]

/-- Units are cycles. -/
theorem boundarySum_unitCell {T : OpenClosedBoundary L} (j : Fin T.numOpen) :
    boundarySum K d (unitCell T j) = 0 := by
  rw [boundarySum, boundaryTerms_eq_nil d _ fun x hx => ?_, signedSum_nil]
  simp [unitCell, unitStrips, stripItems] at hx
  rcases hx with rfl | rfl | ⟨i, rfl | rfl | rfl⟩ <;>
    simp [CellItem.annulusIndex, CellItem.word]

/-- Merges are cycles. -/
theorem boundarySum_mergeCell {T : OpenClosedBoundary L} (j m : Fin T.numOpen) (h : m ≠ j) :
    boundarySum K d (mergeCell T j m h) = 0 := by
  rw [boundarySum, boundaryTerms_eq_nil d _ fun x hx => ?_, signedSum_nil]
  simp [mergeCell, mergeStrips, stripItems] at hx
  rcases hx with rfl | rfl | rfl | rfl | ⟨i, -, rfl | rfl | rfl⟩ <;>
    simp [CellItem.annulusIndex, CellItem.word]

end ChainFactorization.CellList
