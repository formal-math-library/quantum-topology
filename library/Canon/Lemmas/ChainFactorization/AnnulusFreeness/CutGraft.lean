/-
Cutting a grafted cell gives the open part back.
-/
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.GraftRelation
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.UnitInsert

/-!
# Cutting after grafting

Cutting a grafted cell along its annuli leaves the open part with a strip at every corner, and
absorbing the strips gives the open part back without a sign.  A grafted cell has no other words,
so cutting for other words gives zero.

* `ChainFactorization.chainClass_map_mapSlots_of_injOn`: renaming the slots of a surface by a map
  injective on them.
* `ChainFactorization.CellList.cutChain_graftChain`: cutting after grafting.
* `ChainFactorization.CellList.cutChain_graftChain_of_ne`: other words give zero.
-/

universe w u

namespace ChainFactorization

variable {K : Type w} [CommRing K] {L : Type u} {d : ℤ} {α β : OpenClosedBoundary L}

/-- Renaming the slots of a surface by a map that is injective on them keeps its chain. -/
theorem chainClass_map_mapSlots_of_injOn {l : CellList α β} (hl : l.IsNodal) {g : ℕ → ℕ}
    (hg : ∀ a ∈ l.slots, ∀ b ∈ l.slots, g a = g b → a = b) :
    chainClass K d (l.map (CellItem.mapSlots g)) = chainClass K d l := by
  obtain ⟨τ, hτ⟩ := exists_perm_of_injOn l.slots hg
  refine Eq.trans (congrArg _ (List.map_congr_left fun x hx => ?_)) (chainClass_map_mapSlots τ l)
  refine CellItem.mapSlots_congr x (fun a ha => (hτ a ?_).symm)
    fun a ha => (hτ a (hl.end_mem_slots hx ha)).symm
  exact CellList.mem_slots.2 ⟨x, hx, ha⟩

namespace CellList

open CellItem

variable {w : Fin β.numClosed → List L}

/-- The strips of the cut standard annuli at the corners `T`. -/
def cutStrips (w : Fin β.numClosed → List L) (T : List (Σ c, Fin (w c).length)) :
    CellList α (cutBoundary β w) :=
  T.flatMap fun z => cornerStrip w z.1 z.2 (cornerSlot w z)

open Classical in
/-- An item of the open part in a cut graft in which the strips at the corners off `T` are
absorbed. -/
noncomputable def cutGraftItem (w : Fin β.numClosed → List L)
    (T : List (Σ c, Fin (w c).length)) :
    CellItem L (Fin 0) (Fin α.numClosed) (Fin α.numOpen) (Fin (β.numOpen + ∑ c, (w c).length)) →
      CellItem L (Fin 0) (Fin α.numClosed) (Fin α.numOpen) (Fin (β.numOpen + ∑ c, (w c).length))
  | .openOut j a =>
    match (cutSlot β w).symm j with
    | .inl _ => .openOut j (2 * (2 * a))
    | .inr z => if z ∈ T then .edge (2 * cornerSlot w z) (2 * (2 * a)) else .openOut j (2 * (2 * a))
  | x => x.mapSlots fun a => 2 * (2 * a)

/-- Without strips every item is renamed. -/
theorem cutGraftItem_nil (x : CellItem L (Fin 0) (Fin α.numClosed) (Fin α.numOpen)
    (Fin (β.numOpen + ∑ c, (w c).length))) :
    cutGraftItem w [] x = x.mapSlots fun a => 2 * (2 * a) := by
  cases x with
  | openOut j a =>
    simp only [cutGraftItem]
    split <;> simp [mapSlots]
  | _ => rfl

/-- A cut graft is the strips of the annuli followed by the items of the open part. -/
theorem cut_graft (m : CellList α (cutBoundary β w)) :
    cut w (graft w m) = cutStrips w (corners w) ++ m.map (cutGraftItem w (corners w)) := by
  rw [cut, graft, List.flatMap_append]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · rw [graftAnnuli, cutStrips, corners, List.flatMap_map, List.flatMap_assoc]
    refine List.flatMap_congr fun c _ => ?_
    rw [cutItem_annulus w (by simp), List.flatMap_map]
    refine List.flatMap_congr fun k _ => ?_
    simp [cornerSlot]
  · rw [List.flatMap_map, List.map_eq_flatMap]
    refine List.flatMap_congr fun x _ => ?_
    cases x with
    | annulus c v => exact c.elim0
    | openOut j a =>
      simp only [graftItem, cutGraftItem]
      rcases h : (cutSlot β w).symm j with o | z
      · simp [cutItem, ← h]
      · simp [cutItem, mem_corners w z, cornerSlot, ← h]
    | disc v => simp [graftItem, cutGraftItem, cutItem, mapSlots, Function.comp_def, Prod.map]
    | _ => simp [graftItem, cutGraftItem, cutItem, mapSlots]

/-- Absorbing the strips at the corners `T`. -/
theorem chainClass_cutStrips {m : CellList α (cutBoundary β w)} (hm : m.IsNodal) :
    ∀ T : List (Σ c, Fin (w c).length), T.Nodup →
      IsNodal (cutStrips w T ++ m.map (cutGraftItem w T)) →
      chainClass K d (cutStrips w T ++ m.map (cutGraftItem w T)) = chainClass K d m := by
  intro T
  induction T with
  | nil =>
    intro _ _
    rw [List.map_congr_left fun x _ => cutGraftItem_nil x]
    exact chainClass_map_mapSlots_of_injOn hm fun a _ b _ h => by omega
  | cons z T ih =>
    intro hnd hs
    rw [List.nodup_cons] at hnd
    obtain ⟨m₁, m₂, b, hsplit, h₁, h₂⟩ := hm.exists_split_openOut (cutSlot β w (.inr z))
    have hcongr : ∀ n : CellList α (cutBoundary β w),
        (∀ c, CellItem.openOut (cutSlot β w (.inr z)) c ∉ n) →
        n.map (cutGraftItem w (z :: T)) = n.map (cutGraftItem w T) := by
      intro n hn
      refine List.map_congr_left fun x hx => ?_
      cases x with
      | openOut j a =>
        simp only [cutGraftItem]
        rcases h : (cutSlot β w).symm j with o | y
        · rfl
        · have hy : y ≠ z := fun e => hn a (by rwa [← e, ← h, Equiv.apply_symm_apply])
          simp [hy]
      | _ => rfl
    have hL : cutStrips w (z :: T) ++ m.map (cutGraftItem w (z :: T)) =
        [] ++ (.disc [(2 * cornerSlot w z + 1, some ((w z.1).get (prevCorner z.2))),
            (2 * cornerSlot w z, some ((w z.1).get z.2))] ::
          .openOut (cutSlot β w (.inr z)) (2 * cornerSlot w z + 1) ::
            ((cutStrips w T ++ m₁.map (cutGraftItem w T)) ++
              .edge (2 * cornerSlot w z) (2 * (2 * b)) :: m₂.map (cutGraftItem w T))) := by
      rw [hsplit, List.map_append, List.map_cons, hcongr m₁ h₁, hcongr m₂ h₂]
      simp [cutStrips, cornerStrip, cutGraftItem]
    rw [hL] at hs ⊢
    obtain ⟨e, hs'⟩ := chainClass_absorb_strip (K := K) (d := d) _ _ _ hs
    have hL' : [] ++ ((cutStrips w T ++ m₁.map (cutGraftItem w T)) ++
        .openOut (cutSlot β w (.inr z)) (2 * (2 * b)) :: m₂.map (cutGraftItem w T)) =
        cutStrips w T ++ m.map (cutGraftItem w T) := by
      simp [hsplit, cutGraftItem, hnd.1]
    rw [hL'] at e hs'
    rw [e]
    exact ih hnd.2 hs'

/-- The chain of a cut graft is the chain of the open part. -/
theorem chainClass_cut_graft (hα : α.numClosed = 0) (hne : ∀ c, w c ≠ [])
    {m : CellList α (cutBoundary β w)} (hm : m.IsNodal) :
    chainClass K d (cut w (graft w m)) = chainClass K d m := by
  have h := (hm.graft hα hne).cut (hasWords_graft m) hα
  rw [cut_graft] at h ⊢
  exact chainClass_cutStrips hm _ (nodup_corners w) h

variable (K d)

/-- **Cutting after grafting** gives the open part, modulo units. -/
theorem cutChain_graftChain (hα : α.numClosed = 0) (hne : ∀ c, w c ≠ [])
    (x : SurfaceChains K d α (cutBoundary β w)) :
    cutChain K d w hα (graftChain K d w hα hne x) = (unitCells K d w).mkQ x := by
  refine LinearMap.congr_fun (f := cutChain K d w hα ∘ₗ graftChain K d w hα hne)
    (g := (unitCells K d w).mkQ) (surfaceChains_ext fun m hm => ?_) x
  rw [LinearMap.comp_apply, graftChain_chainClass K hα hne hm,
    cutChain_chainClass K d w hα (hm.graft hα hne), cutValue_of_hasWords (hasWords_graft m),
    cutSign_graft, Int.negOnePow_zero, Units.val_one, Int.cast_one, one_smul,
    chainClass_cut_graft hα hne hm]

/-- Grafts of other words have no cut. -/
theorem cutChain_graftChain_of_ne (hα : α.numClosed = 0) {w' : Fin β.numClosed → List L}
    (hne : ∀ c, w c ≠ []) (h : w' ≠ w) (x : SurfaceChains K d α (cutBoundary β w)) :
    cutChain K d w' hα (graftChain K d w hα hne x) = 0 := by
  refine LinearMap.congr_fun (f := cutChain K d w' hα ∘ₗ graftChain K d w hα hne)
    (g := 0) (surfaceChains_ext fun m hm => ?_) x
  rw [LinearMap.comp_apply, graftChain_chainClass K hα hne hm,
    cutChain_chainClass K d w' hα (hm.graft hα hne), LinearMap.zero_apply, cutValue, if_neg]
  intro hw
  refine h (funext fun c => ?_)
  have hc : CellItem.annulus c ((List.finRange (w c).length).map fun k =>
      (graftSlot (cutSlot β w (.inr ⟨c, k⟩)), some ((w c).get k))) ∈ graft w m :=
    List.mem_append_left _ (List.mem_map.2 ⟨c, List.mem_finRange c, rfl⟩)
  exact (List.map_injective_iff.2 (Option.some_injective L))
    ((hw c _ hc).symm.trans (hasWords_graft m c _ hc))

end CellList

end ChainFactorization
