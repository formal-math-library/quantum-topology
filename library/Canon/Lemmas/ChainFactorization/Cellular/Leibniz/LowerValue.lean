/-
The value at the end of a series of gluings.
-/
import Canon.Lemmas.ChainFactorization.Cellular.Boundary.ChainRules
import Canon.Lemmas.ChainFactorization.Cellular.Boundary.Surface
import Canon.Lemmas.ChainFactorization.Cellular.Leibniz.Base
import Canon.Lemmas.ChainFactorization.Cellular.Leibniz.Invariance
import Canon.Lemmas.ChainFactorization.Cellular.OpenLeibniz
import Canon.Lemmas.ChainFactorization.CellularUnion.Coherence

/-!
# The value at the end of a series of gluings

When nothing is left to glue the items are those of a composite and the value is its chain; on
lists with items of the middle object the value is `0`, so that it has the symmetries of chains.

* `ChainFactorization.CellList.lowerValue`: the value.
* `ChainFactorization.CellList.isGlueInvariant_lowerValue`: its symmetries.
* `ChainFactorization.CellList.glueValue_lowerValue_joinOpen`: composites.
* `ChainFactorization.CellList.signedSum_boundarySum_glueTerms_eq`: boundaries of composites.
-/

universe u v w

namespace ChainFactorization.CellList

open CellItem

variable {L : Type u} (K : Type v) [CommRing K] (d : ℤ) {α β γ : OpenClosedBoundary L}

/-- The chain of a list in which nothing is left to glue, and `0` on other lists. -/
noncomputable def lowerValue (g : List (PairItem α β γ)) : SurfaceChains K d α γ :=
  if g.all (fun x => (lowerItem x).isSome) then chainClass K d (g.filterMap lowerItem) else 0

variable {K d}

/-- A list of kept items has the chain of the lowered items. -/
theorem lowerValue_of_forall {g : List (PairItem α β γ)}
    (h : ∀ x ∈ g, (lowerItem x).isSome = true) :
    lowerValue K d g = chainClass K d (g.filterMap lowerItem) :=
  if_pos (List.all_eq_true.2 h)

/-- A list with an item of the middle object has the value `0`. -/
theorem lowerValue_of_not {g : List (PairItem α β γ)}
    (h : ¬ ∀ x ∈ g, (lowerItem x).isSome = true) : lowerValue K d g = 0 :=
  if_neg fun e => h (List.all_eq_true.1 e)

/-- **The value has the symmetries of chains.** -/
theorem isGlueInvariant_lowerValue :
    IsGlueInvariant (K := K) d (lowerValue K d : List (PairItem α β γ) → _) := by
  have hrename : ∀ (f : Equiv.Perm ℕ) (g : List (PairItem α β γ)),
      lowerValue K d (g.map (CellItem.mapSlots f)) = lowerValue K d g := fun f g => by
    by_cases h : ∀ x ∈ g, (lowerItem x).isSome = true
    · rw [lowerValue_of_forall h, lowerValue_of_forall (by
        simpa [lowerItem_mapSlots] using h), List.filterMap_map,
        ← chainClass_map_mapSlots f (g.filterMap lowerItem), List.map_filterMap]
      exact congrArg _ (List.filterMap_congr fun x _ => lowerItem_mapSlots f x)
    · rw [lowerValue_of_not h, lowerValue_of_not (by simpa [lowerItem_mapSlots] using h)]
  refine ⟨⟨fun f _ => hrename f, fun A x y B => ?_, fun A a t B => ?_, fun A a b B => ?_⟩, hrename⟩
  · by_cases h : ∀ z ∈ A ++ x :: y :: B, (lowerItem z).isSome = true
    · obtain ⟨x', hx⟩ := Option.isSome_iff_exists.1 (h x (by simp))
      obtain ⟨y', hy⟩ := Option.isSome_iff_exists.1 (h y (by simp))
      rw [lowerValue_of_forall h, lowerValue_of_forall fun z hz => h z
        (((List.Perm.swap x y B).append_left A).mem_iff.1 hz)]
      simp only [List.filterMap_append, List.filterMap_cons, hx, hy]
      rw [← degree_of_lowerItem (d := d) hx, ← degree_of_lowerItem (d := d) hy]
      exact chainClass_exchange _ _ _ _
    · rw [lowerValue_of_not h, lowerValue_of_not fun h' => h fun z hz => h' z
        (((List.Perm.swap x y B).append_left A).mem_iff.2 hz)]
      exact (smul_zero (M := K) (A := SurfaceChains K d α γ) _).symm
  · by_cases h : ∀ z ∈ A ++ .disc (a :: t) :: B, (lowerItem z).isSome = true
    · rw [lowerValue_of_forall h, lowerValue_of_forall fun z hz => by
        simp only [List.mem_append, List.mem_cons] at hz
        rcases hz with hz | rfl | hz
        exacts [h z (by simp [hz]), rfl, h z (by simp [hz])]]
      simp only [List.filterMap_append, List.filterMap_cons, lowerItem]
      simpa [CellItem.rotationSign, sign] using chainClass_rotate (K := K) (d := d)
        (A.filterMap lowerItem : CellList α γ) (B.filterMap lowerItem) a t
    · rw [lowerValue_of_not h, lowerValue_of_not fun h' => h fun z hz => by
        simp only [List.mem_append, List.mem_cons] at hz
        rcases hz with hz | rfl | hz
        exacts [h' z (by simp [hz]), rfl, h' z (by simp [hz])]]
      exact (smul_zero (M := K) (A := SurfaceChains K d α γ) _).symm
  · by_cases h : ∀ z ∈ A ++ .edge a b :: B, (lowerItem z).isSome = true
    · rw [lowerValue_of_forall h, lowerValue_of_forall fun z hz => by
        simp only [List.mem_append, List.mem_cons] at hz
        rcases hz with hz | rfl | hz
        exacts [h z (by simp [hz]), rfl, h z (by simp [hz])]]
      simp only [List.filterMap_append, List.filterMap_cons, lowerItem]
      exact chainClass_reverse _ _ _ _
    · rw [lowerValue_of_not h, lowerValue_of_not fun h' => h fun z hz => by
        simp only [List.mem_append, List.mem_cons] at hz
        rcases hz with hz | rfl | hz
        exacts [h' z (by simp [hz]), rfl, h' z (by simp [hz])]]
      exact (smul_zero (M := K) (A := SurfaceChains K d α γ) _).symm

variable {l : CellList α β} {r : CellList β γ}

/-- When no boundary is left to glue every item is kept. -/
theorem IsGlueState.isSome_lowerItem {g : List (PairItem α β γ)} (h : IsGlueState l r [] g)
    {y : PairItem α β γ} (hy : y ∈ g) : (lowerItem y).isSome = true := by
  rcases y with v | w | ⟨c | c, w⟩ | ⟨a, b⟩ | ⟨c | c, a⟩ | ⟨o | o, a⟩ | ⟨o | o, a⟩
  case annulus.inr =>
    have := h.annulus_perm.mem_iff.1 (List.mem_filterMap.2 ⟨_, hy, rfl⟩)
    simp at this
  case closedIn.inr =>
    have := h.closedIn_perm.mem_iff.1
      (List.mem_map_of_mem (List.mem_filterMap.2 ⟨_, hy, rfl⟩ : (Sum.inr c, a) ∈ _))
    simp at this
  case openIn.inr =>
    have := h.openIn_perm.mem_iff.1
      (List.mem_map_of_mem (List.mem_filterMap.2 ⟨_, hy, rfl⟩ : (Sum.inr o, a) ∈ _))
    simp at this
  case openOut.inr =>
    have := h.openOut_perm.mem_iff.1
      (List.mem_map_of_mem (List.mem_filterMap.2 ⟨_, hy, rfl⟩ : (Sum.inr o, a) ∈ _))
    simp at this
  all_goals rfl

variable (hl : l.IsNodal) (hr : r.IsNodal)
include hl hr

/-- Functions that agree where nothing is left to glue have equal series of gluings. -/
theorem glueValue_congr_final {M : Type w} [AddCommGroup M] [Module K M]
    {F F' : List (PairItem α β γ) → M}
    (h : ∀ g, IsGlueState l r [] g → F g = F' g) :
    glueValue K d F (List.finRange β.numClosed) (joinOpen (pairList l r)) =
      glueValue K d F' (List.finRange β.numClosed) (joinOpen (pairList l r)) := by
  suffices key : ∀ cs g, cs.Nodup → IsGlueState l r cs g → KeepsNarrow l r cs g →
      glueValue K d F cs g = glueValue K d F' cs g from
    key _ _ (List.nodup_finRange _) (isGlueState_joinOpen hl hr) (keepsNarrow_joinOpen _)
  intro cs
  induction cs with
  | nil => exact fun g _ hg _ => h g hg
  | cons c cs ih =>
    intro g hcs hg hn
    have e := hg.glueClosed_eq_selfGlue hr d hcs hn
    simp only [glueValue_cons, signedSum]
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    rw [ih t.2 (List.nodup_cons.1 hcs).2
      (IsGlueState.of_mem_glueClosed hr (t := (0, g)) hg hcs (e ▸ ht)).1
      (hn.of_mem_glueClosed hr hg hcs (e ▸ ht))]

/-- **The composite chain as a series of gluings.** -/
theorem glueValue_lowerValue_joinOpen :
    glueValue K d (lowerValue K d) (List.finRange β.numClosed) (joinOpen (pairList l r)) =
      glueSum K d l r := by
  rw [glueSum, signedSum_glueTerms_eq_glueValue hl hr]
  exact glueValue_congr_final hl hr fun g hg =>
    lowerValue_of_forall fun y hy => hg.isSome_lowerItem hy

/-- **The boundary of the composite as a series of gluings**, split at the end. -/
theorem signedSum_boundarySum_glueTerms_eq :
    signedSum K (boundarySum K d) (glueTerms d l r) =
      glueValue K d (fun g => signedSum K (lowerValue K d) (splitList d (g.map (mapSlots (· + 2)))))
        (List.finRange β.numClosed) (joinOpen (pairList l r)) := by
  rw [signedSum_glueTerms_eq_glueValue hl hr]
  refine glueValue_congr_final hl hr fun g hg => ?_
  have hkept : ∀ y ∈ g.map (mapSlots (· + 2)), (lowerItem y).isSome = true := fun y hy => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    simpa [lowerItem_mapSlots] using hg.isSome_lowerItem hz
  have hshift : (g.filterMap lowerItem : CellList α γ).map (mapSlots (· + 2)) =
      (g.map (mapSlots (· + 2))).filterMap lowerItem := by
    rw [List.filterMap_map, List.map_filterMap]
    exact List.filterMap_congr fun x _ => (lowerItem_mapSlots _ x).symm
  rw [boundarySum, boundaryTerms, hshift, splitList_filterMap d _ _ fun x hx => ⟨fun y hy =>
    ⟨degree_of_lowerItem hy, ?_⟩, fun e => by simpa [e] using hkept x hx⟩]
  · simp only [signedSum, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    simp only [Function.comp_apply, Prod.map, id_eq]
    rw [lowerValue_of_forall fun y hy => ?_]
    obtain ⟨pre, x, post, e, u, hu, ht'⟩ := exists_of_mem_splitList ht
    rw [ht', List.mem_append, List.mem_append] at hy
    rw [e] at hkept
    obtain ⟨mk, w, v, V, U, hmk, -, hxw, -, -, hu'⟩ := CellItem.exists_of_mem_splitTerms hu
    rcases hy with (hy | hy) | hy
    · exact hkept y (List.mem_append_left _ hy)
    · rw [hu'] at hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl
      · rcases hmk with ⟨hmk, -⟩ | ⟨c, hmk⟩
        · rw [hmk]
          rfl
        · have hx' := hkept x (by simp)
          rw [hxw, hmk] at hx'
          rw [hmk]
          rcases c with c | c
          · rfl
          · exact hx'
      · rfl
      · rfl
    · exact hkept y (List.mem_append_right _ (List.mem_cons_of_mem _ hy))
  · rcases x with v | w | ⟨c | c, w⟩ | ⟨a, b⟩ | ⟨c | c, a⟩ | ⟨o | o, a⟩ | ⟨o | o, a⟩ <;>
      simp [lowerItem] at hy <;> subst hy <;> try rfl
    · simpa using (splitTerms_natural d (g := id) rfl rfl (lowerItem (α := α) (β := β) (γ := γ))
        (fun v => by simp [lowerItem]) (fun a b => rfl) w).1
    · simpa using (splitTerms_natural d (g := id) rfl rfl (lowerItem (α := α) (β := β) (γ := γ))
        (fun v => by simp [lowerItem]) (fun a b => rfl) w).2 (Sum.inl c) c
        fun v => by simp [lowerItem]

end ChainFactorization.CellList
