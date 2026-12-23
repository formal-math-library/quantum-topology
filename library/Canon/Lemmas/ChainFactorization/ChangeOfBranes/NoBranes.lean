/-
Surfaces without branes as surfaces without free boundaries.
-/
import Canon.Lemmas.ChainFactorization.Cellular.FreeBranes.Chains
import Canon.Lemmas.ChainFactorization.ChangeOfBranes.Chains
import Canon.Lemmas.FurtherNotions.CircleCap.Rims.OpenCircles

/-!
# Surfaces without branes

If there are no branes, surfaces have no free boundaries.  So their chains are those of the surfaces
with branes that have no free boundary.

## Main results

* `ChainFactorization.mapChains_injective`
* `ChainFactorization.exists_mapChains_eq`
-/

universe w u

namespace ChainFactorization

open FurtherNotions.CircleCap

variable {L L' : Type u} (f : L → L') {W CI OI OO : Type}

/-- A word with its labels forgotten. -/
abbrev clearWord (w : List (ℕ × Option L')) : List (ℕ × Option L) :=
  w.map (Prod.map id fun _ => none)

theorem mapWord_clearWord {w : List (ℕ × Option L')} (h : wordBranes w = ∅) :
    mapWord f (clearWord w) = w := by
  rw [mapWord, clearWord, List.map_map]
  refine (List.map_congr_left fun x hx => ?_).trans (List.map_id w)
  rcases hx' : x.2 with _ | v
  · exact Prod.ext rfl hx'.symm
  · exact absurd (h ▸ mem_wordBranes.2 (List.mem_map.2 ⟨x, hx, hx'⟩)) (Set.notMem_empty v)

/-- An item with its labels forgotten; a disc without corners has none. -/
def CellItem.clear : CellItem L' W CI OI OO → CellItem L W CI OI OO
  | freeDisc _ => disc []
  | disc w => disc (clearWord w)
  | annulus c w => annulus c (clearWord w)
  | edge a b => edge a b
  | closedIn c a => closedIn c a
  | openIn o a => openIn o a
  | openOut o a => openOut o a

theorem CellItem.mapBranes_clear {x : CellItem L' W CI OI OO} (h : x.branes = ∅) :
    x.clear.mapBranes f = x := by
  cases x with
  | freeDisc v => exact absurd h (Set.singleton_ne_empty v)
  | disc w => exact congrArg disc (mapWord_clearWord f h)
  | annulus c w => exact congrArg (annulus c) (mapWord_clearWord f h)
  | _ => rfl

theorem CellItem.clear_mapSlots (x : CellItem L' W CI OI OO) (g : ℕ → ℕ) :
    (x.mapSlots g).clear = (x.clear : CellItem L W CI OI OO).mapSlots g := by
  cases x <;> simp [clear, mapSlots]

theorem CellItem.clear_mapEnds (x : CellItem L' W CI OI OO) (g : ℕ → ℕ) :
    (x.mapEnds g).clear = (x.clear : CellItem L W CI OI OO).mapEnds g := by
  cases x <;> rfl

variable [IsEmpty L] {α β : OpenClosedBoundary L}

namespace CellList

/-- A surface without free boundary with its labels forgotten. -/
abbrev clear (l : CellList (mapBoundary f α) (mapBoundary f β)) : CellList α β :=
  l.map CellItem.clear

variable {f} {l : CellList (mapBoundary f α) (mapBoundary f β)}

omit [IsEmpty L] in
theorem mapBranes_clear (h : itemBranes l = ∅) : (clear f l).mapBranes f = l := by
  rw [mapBranes, clear, List.map_map]
  refine (List.map_congr_left fun x hx => CellItem.mapBranes_clear f ?_).trans (List.map_id l)
  exact Set.subset_empty_iff.1 fun v hv => h ▸ mem_itemBranes.2 ⟨x, hx, hv⟩

theorem itemBranes_mapBranes (l : CellList α β) : itemBranes (l.mapBranes f) = ∅ := by
  have hw (w : List (ℕ × Option L)) : wordBranes (mapWord f w) = ∅ :=
    Set.eq_empty_of_forall_notMem fun v hv => by
      obtain ⟨x, hx, hxv⟩ := List.mem_map.1 (mem_wordBranes.1 hv)
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      exact isEmptyElim (Option.map_eq_some_iff.1 hxv).choose
  refine Set.eq_empty_of_forall_notMem fun v hv => ?_
  obtain ⟨x, hx, hxv⟩ := mem_itemBranes.1 hv
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
  cases y with
  | freeDisc v => exact isEmptyElim v
  | disc w => exact (hw w).subset hxv
  | annulus c w => exact (hw w).subset hxv
  | _ => simp [CellItem.mapBranes] at hxv

theorem clear_mapBranes (l : CellList α β) : clear f (l.mapBranes f) = l := by
  have hw (w : List (ℕ × Option L)) : clearWord (mapWord f w) = w := by
    rw [mapWord, clearWord, List.map_map]
    refine (List.map_congr_left fun x _ => ?_).trans (List.map_id w)
    rcases x with ⟨a, _ | v⟩
    · rfl
    · exact isEmptyElim v
  rw [mapBranes, clear, List.map_map]
  refine (List.map_congr_left fun x _ => ?_).trans (List.map_id l)
  cases x with
  | freeDisc v => exact isEmptyElim v
  | disc w => exact congrArg CellItem.disc (hw w)
  | annulus c w => exact congrArg (CellItem.annulus c) (hw w)
  | _ => rfl

theorem isNodal_of_mapBranes {l : CellList α β} (h : (l.mapBranes f).IsNodal) : l.IsNodal := by
  have hL (a b : Option L) : a = b := by
    rcases a with _ | a
    · rcases b with _ | b
      · rfl
      · exact isEmptyElim b
    · exact isEmptyElim a
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄⟩ := h
  refine ⟨by rwa [slots_mapBranes] at h₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ _ => ⟨hL _ _, hL _ _⟩,
    fun o => isEmptyElim (α.src o), fun o => isEmptyElim (β.src o),
    fun _ _ _ => ⟨hL _ _, hL _ _⟩, ?_, ?_⟩
  · rw [slots_mapBranes] at h₂
    simpa [mapBranes, List.flatMap_map] using h₂
  · simpa [mapBranes, List.filterMap_map, Function.comp_def] using h₃
  · simpa [mapBranes, List.filterMap_map, Function.comp_def] using h₄
  · simpa [mapBranes, List.filterMap_map, Function.comp_def] using h₅
  · simpa [mapBranes, List.filterMap_map, Function.comp_def] using h₆
  · exact fun w hw e => h₇ _ (List.mem_map_of_mem hw) (congrArg (mapWord f) e)
  · exact fun c w hw e => h₈ c _ (List.mem_map_of_mem hw) (congrArg (mapWord f) e)
  · simpa only [slots_mapBranes, labelAfter_mapBranes, closedInSlots_mapBranes, faceStep_mapBranes,
      Option.map_eq_none_iff] using h₁₃
  · simpa only [closedInSlots_mapBranes, faceStep_mapBranes] using h₁₄

omit [IsEmpty L] in
open CellItem in
/-- Relations between surfaces without free boundary persist when labels are forgotten. -/
theorem relation_clear {l' : CellList (mapBoundary f α) (mapBoundary f β)} {d c : ℤ}
    (h : CellRelation d l c l') (hb : itemBranes l = ∅) :
    CellRelation d (clear f l) c (clear f l') := by
  cases h with
  | rename l σ =>
    simpa [Function.comp_def, clear_mapSlots] using CellRelation.rename (d := d) (clear f l) σ
  | exchange pre post x y =>
    simp only [itemBranes_append, itemBranes_cons, Set.union_empty_iff] at hb
    have := CellRelation.exchange (d := d) (clear f pre) (clear f post) x.clear y.clear
    rw [← CellItem.degree_mapBranes f x.clear, ← CellItem.degree_mapBranes f y.clear,
      CellItem.mapBranes_clear f hb.2.1, CellItem.mapBranes_clear f hb.2.2.1] at this
    simpa [clear] using this
  | rotate pre post q t =>
    simpa [CellItem.clear, rotationSign] using CellRelation.rotate (d := d) (clear f pre)
      (clear f post) (Prod.map id (fun _ => none) q) (clearWord t)
  | reverse pre post a b =>
    simpa [CellItem.clear] using CellRelation.reverse (d := d) (clear f pre) (clear f post) a b
  | absorbBivalent pre post a b y la lb hne =>
    have := CellRelation.absorbBivalent (d := d) (clear f pre) (clear f post) a b y none none hne
    simp only [clear, List.map_append, List.map_cons, List.map_map, Function.comp_def,
      ← clear_mapEnds] at this ⊢
    exact this
  | absorbUnit pre post a b la lb q r hla hlast =>
    simpa [CellItem.clear] using CellRelation.absorbUnit (d := d) (clear f pre) (clear f post) a b
      none none (Prod.map id (fun _ => none) q) (Prod.map id (fun _ => none) r) rfl rfl
  | absorbUnitPair pre post a b x lb hlb =>
    subst hlb
    exact absurd (hb ▸ mem_itemBranes.2 ⟨disc [(b, some x)], by simp, by simp [mem_wordBranes]⟩)
      (Set.notMem_empty x)
  | unitAtDisc pre post a b la lb w hw hla hlast =>
    obtain ⟨z, hz, -⟩ := Option.map_eq_some_iff.1 hlast
    simpa [CellItem.clear] using CellRelation.unitAtDisc (d := d) (clear f pre) (clear f post) a b
      none none (clearWord w) (by simpa using hw) rfl (by simp [List.getLast?_map, hz])
  | unitAtAnnulus pre post a b la lb c v w hv hla hlast =>
    obtain ⟨z, hz, -⟩ := Option.map_eq_some_iff.1 hlast
    simpa [CellItem.clear] using CellRelation.unitAtAnnulus (d := d) (clear f pre) (clear f post) a
      b none none c (clearWord v) (clearWord w) (by simpa using hv) rfl
      (by simp [List.getLast?_map, hz])

end CellList

open CellList

variable {K : Type w} [Field K] {d : ℤ} {f}

open scoped Classical in
/-- The chain of a surface without free boundary respects the relations. -/
theorem respectsRelations_clear :
    RespectsRelations K d fun l : CellList (mapBoundary f α) (mapBoundary f β) =>
      if itemBranes l = ∅ then chainClass K d (clear f l) else 0 := by
  refine respectsRelations_of_eq fun l c l' hl h => ?_
  have h₀ (x : SurfaceChains K d α β) : ((0 : ℤ) : K) • x = 0 := by
    rw [Int.cast_zero]
    exact zero_smul K x
  by_cases hb : itemBranes l = ∅
  · have hl' : (clear f l).IsNodal := isNodal_of_mapBranes (by rwa [mapBranes_clear hb])
    rw [if_pos hb, chainClass_eq_of_relation K d hl' (relation_clear h hb)]
    obtain rfl | hc := eq_or_ne c 0
    · rw [h₀, h₀]
    · rw [if_pos ((itemBranes_relation hl h hc).trans hb)]
  · rw [if_neg hb]
    obtain rfl | hc := eq_or_ne c 0
    · rw [h₀]
    · rw [if_neg fun e => hb ((itemBranes_relation hl h hc).symm.trans e)]
      exact (smul_zero _).symm

variable (f)

/-- **Without branes** chains of surfaces are those of the surfaces with branes that have no free
boundary: the change of branes has a left inverse `r`, and `r` followed by the change of branes is
the projection to the surfaces without free boundary. -/
theorem exists_leftInverse_mapChains :
    ∃ r : SurfaceChains K d (mapBoundary f α) (mapBoundary f β) →ₗ[K] SurfaceChains K d α β,
      (∀ x, r (mapChains f K d x) = x) ∧ ∀ y, mapChains f K d (r y) = branesProj K d ∅ y := by
  classical
  let r := liftChains _ (respectsRelations_clear (K := K) (d := d) (f := f) (α := α) (β := β))
  refine ⟨r, fun x => ?_, fun y => ?_⟩
  · refine DFunLike.congr_fun (f := r ∘ₗ mapChains f K d) (g := LinearMap.id)
      (surfaceChains_ext fun l hl => ?_) x
    rw [LinearMap.comp_apply, mapChains, liftChains_chainClass _ hl]
    refine (liftChains_chainClass _ (hl.mapBranes f)).trans ?_
    rw [if_pos (itemBranes_mapBranes l), clear_mapBranes]
    rfl
  · refine DFunLike.congr_fun (f := mapChains f K d ∘ₗ r) (g := branesProj K d ∅)
      (surfaceChains_ext fun l hl => ?_) y
    rw [LinearMap.comp_apply]
    refine (congrArg (mapChains f K d) (liftChains_chainClass _ hl)).trans ?_
    by_cases hb : itemBranes l = ∅
    · rw [if_pos hb, mapChains,
        liftChains_chainClass _ (isNodal_of_mapBranes (by rwa [mapBranes_clear hb])),
        mapBranes_clear hb, branesProj_chainClass hl hb.subset]
    · rw [if_neg hb, map_zero,
        branesProj_chainClass_of_not hl fun h => hb (Set.subset_empty_iff.1 h)]

/-- Without branes, changing them is injective on chains. -/
theorem mapChains_injective :
    Function.Injective (mapChains f K d : SurfaceChains K d α β →ₗ[K] _) := by
  obtain ⟨r, hr, -⟩ := exists_leftInverse_mapChains (K := K) (d := d) (α := α) (β := β) f
  exact Function.LeftInverse.injective hr

/-- The chains of the surfaces without free boundary are those of the surfaces without branes. -/
theorem exists_mapChains_eq (y : SurfaceChains K d (mapBoundary f α) (mapBoundary f β)) :
    ∃ x : SurfaceChains K d α β, mapChains f K d x = branesProj K d ∅ y := by
  obtain ⟨r, -, hr⟩ := exists_leftInverse_mapChains (K := K) (d := d) (α := α) (β := β) f
  exact ⟨r y, hr y⟩

end ChainFactorization
