/-
Disoriented surfaces, in the two parts of the library.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.Smoothing
import Mathlib.Logic.Equiv.Fintype

/-!
# Disoriented surfaces in both forms

A disoriented surface is recorded in `ClarkMorrisonWalker.DisorientedSurface` by indexed regions
with their Euler characteristics, and in `Canon.ClarkMorrisonWalker.DisorientedSurface` by the
multiset of its regions, each with four times its Euler characteristic less the sides of marks on
it.  This file reads a surface of the first kind as one of the second kind.

## Main results

* `ClarkMorrisonWalker.DisorientedSurface.toOther`;
* `toOther_isHomeomorphic_iff`, `toOther_ofOther_isHomeomorphic`: a bijection of cobordisms;
* `eulerChar_toOther`, `regions_toOther`, `toOther_isHomeomorphic_iff`.
-/

noncomputable section

open scoped Classical

namespace ClarkMorrisonWalker

attribute [local instance] DisorientedSmoothing.circleFintype DisorientedSmoothing.sourceFintype
  DisorientedSmoothing.sinkFintype

open Sum
open Canon.BarNatan (ComponentData)

local instance {S T : DisorientedSmoothing} (Y : DisorientedSurface S T) : Fintype Y.Seam :=
  Fintype.ofFinite _

local instance {S T : DisorientedSmoothing} (Y : DisorientedSurface S T) : Fintype Y.Region :=
  Fintype.ofFinite _

namespace DisorientedSurface

variable {S T : DisorientedSmoothing} (Y : DisorientedSurface S T)

/-- The sides of marks on the boundary of a region. -/
def markSides (r : Y.Region) : Finset (Canon.ClarkMorrisonWalker.BoundarySide S.toOther
    T.toOther) :=
  Finset.univ.filter fun x => Y.regionOf (sidePiece Y.seamOf x.1 x.2) = r

/-- A region in the other form. -/
def otherRegion (r : Y.Region) :
    ComponentData (Canon.ClarkMorrisonWalker.SurfaceAtom S.toOther T.toOther Y.Seam) :=
  ⟨Finset.univ.filter fun p => Y.regionOf p = r, 4 * Y.euler r - (Y.markSides r).card, Y.dots r⟩

theorem mem_otherRegion {r : Y.Region}
    {p : Canon.ClarkMorrisonWalker.SurfaceAtom S.toOther T.toOther Y.Seam} :
    p ∈ (Y.otherRegion r).boundary ↔ Y.regionOf p = r := by
  simp [otherRegion]

theorem regionSides_otherRegion (r : Y.Region) :
    Canon.ClarkMorrisonWalker.regionSides (S := S.toOther) (T := T.toOther) Y.seamOf
      (Y.otherRegion r) = Y.markSides r := by
  ext x
  rw [Canon.ClarkMorrisonWalker.regionSides, Finset.mem_filter, mem_otherRegion, markSides,
    Finset.mem_filter]
  rfl

variable {Y} in
/-- Pieces on one boundary curve lie in one region, and on one of its boundary curves. -/
theorem boundaryCurve_eq_of_eqvGen {Z R : Type} {sm : EndMark S T → Z}
    {rg : BoundaryPiece S T Z → R} (hrg : ∀ p q, IntervalStep sm p q → rg p = rg q)
    {p q : BoundaryPiece S T Z} (h : Relation.EqvGen (IntervalStep sm) p q) :
    rg p = rg q ∧ ∀ (r : R) (hp : rg p = r) (hq : rg q = r),
      (Quot.mk _ ⟨p, hp⟩ : BoundaryCurveOf sm rg r) = Quot.mk _ ⟨q, hq⟩ := by
  induction h with
  | rel p q h => exact ⟨hrg p q h, fun r hp hq => Quot.sound h⟩
  | refl p => exact ⟨rfl, fun r hp hq => rfl⟩
  | symm p q _ ih => exact ⟨ih.1.symm, fun r hq hp => (ih.2 r hp hq).symm⟩
  | trans p q s _ _ ih ih' =>
    exact ⟨ih.1.trans ih'.1, fun r hp hs =>
      (ih.2 r hp (ih.1.symm.trans hp)).trans (ih'.2 r (ih.1.symm.trans hp) hs)⟩

/-- Boundary curves are counted alike in both forms. -/
theorem card_image_boundaryCurveOf {Z R : Type} [Fintype Z] (sm : EndMark S T → Z)
    (rg : BoundaryPiece S T Z → R) (hrg : ∀ p q, IntervalStep sm p q → rg p = rg q) (r : R) :
    (((Finset.univ : Finset (Canon.ClarkMorrisonWalker.SurfaceAtom S.toOther T.toOther Z)).filter
        fun p => rg p = r).image (Canon.ClarkMorrisonWalker.boundaryCurve (S := S.toOther)
      (T := T.toOther) sm)).card = Nat.card (BoundaryCurveOf sm rg r) := by
  rw [← Nat.card_eq_finsetCard]
  refine (Nat.card_eq_of_bijective (Quot.lift (fun p => ⟨Canon.ClarkMorrisonWalker.boundaryCurve
      (S := S.toOther) (T := T.toOther) sm p.1,
    Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, p.2⟩)⟩) fun p q h =>
        Subtype.ext ?_) ⟨?_, ?_⟩).symm
  · ext a
    simp only [Canon.ClarkMorrisonWalker.boundaryCurve, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact ⟨fun ha => .trans _ _ _ (.symm _ _ (.rel _ _ h.toOther)) ha,
      fun ha => .trans _ _ _ (.rel _ _ h.toOther) ha⟩
  · rintro ⟨⟨p, hp⟩⟩ ⟨⟨q, hq⟩⟩ h
    have hq' : q ∈ Canon.ClarkMorrisonWalker.boundaryCurve (S := S.toOther) (T := T.toOther)
        sm p := by
      rw [show Canon.ClarkMorrisonWalker.boundaryCurve (S := S.toOther) (T := T.toOther) sm p
        = _ from congrArg Subtype.val h]
      simpa [Canon.ClarkMorrisonWalker.boundaryCurve] using Relation.EqvGen.refl q
    simp only [Canon.ClarkMorrisonWalker.boundaryCurve, Finset.mem_filter, Finset.mem_univ,
      true_and] at hq'
    exact (boundaryCurve_eq_of_eqvGen hrg (eqvGen_intervalStep_iff.1 hq')).2 r hp hq
  · rintro ⟨c, hc⟩
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hc
    exact ⟨Quot.mk _ ⟨p, (Finset.mem_filter.1 hp).2⟩, rfl⟩

/-- The boundary curves of a region are counted alike in both forms. -/
theorem card_image_boundaryCurve (r : Y.Region) :
    ((Y.otherRegion r).boundary.image (Canon.ClarkMorrisonWalker.boundaryCurve (S := S.toOther)
      (T := T.toOther) Y.seamOf)).card = Nat.card (Y.BoundaryCurve r) :=
  card_image_boundaryCurveOf Y.seamOf Y.regionOf Y.regionOf_step r

/-- A bijection over equal lists of values, counted with multiplicity. -/
theorem exists_equiv_of_map_univ_eq {α β γ : Type*} [Fintype α] [Fintype β] (f : α → γ)
    (g : β → γ) (h : Finset.univ.val.map f = Finset.univ.val.map g) :
    ∃ e : α ≃ β, ∀ a, g (e a) = f a := by
  have hfib : ∀ c, Fintype.card {a // f a = c} = Fintype.card {b // g b = c} := fun c => by
    have hc := congrArg (Multiset.count c) h
    rw [Multiset.count_map, Multiset.count_map] at hc
    rw [Fintype.card_subtype, Fintype.card_subtype, Finset.card_def, Finset.card_def,
      Finset.filter_val, Finset.filter_val]
    simpa only [eq_comm] using hc
  exact ⟨Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (hfib c), Equiv.ofFiberEquiv_map _⟩

/-- Data with the same regions in the other form, up to renaming seams, are homeomorphic. -/
theorem isHomeomorphic_of_map_otherRegion {Y Y' : DisorientedSurface S T} (eZ : Y.Seam ≃ Y'.Seam)
    (hz : ∀ m, eZ (Y.seamOf m) = Y'.seamOf m)
    (hreg : (Finset.univ.val.map Y.otherRegion).map (Canon.BarNatan.ComponentData.map
      (Canon.ClarkMorrisonWalker.DisorientedSurface.renameSeams (S := S.toOther) (T := T.toOther)
        eZ)) = Finset.univ.val.map Y'.otherRegion) : Y.IsHomeomorphic Y' := by
  have hside : ∀ m b,
      Canon.ClarkMorrisonWalker.DisorientedSurface.renameSeams (S := S.toOther) (T := T.toOther)
        eZ (sidePiece Y.seamOf m b) = sidePiece Y'.seamOf m b := fun m b => by
    simp [sidePiece, Canon.ClarkMorrisonWalker.DisorientedSurface.renameSeams, hz]
  rw [Multiset.map_map] at hreg
  obtain ⟨eR, heR⟩ := exists_equiv_of_map_univ_eq _ _ hreg
  have hp : ∀ p, eR (Y.regionOf p) = Y'.regionOf
      (Canon.ClarkMorrisonWalker.DisorientedSurface.renameSeams (S := S.toOther) (T := T.toOther)
        eZ p) := fun p => by
    refine (Y'.mem_otherRegion.1 ?_).symm
    rw [heR]
    exact Finset.mem_image_of_mem _ (Y.mem_otherRegion.2 rfl)
  refine ⟨eZ, eR, hz, hp, fun r => ?_, fun r => congrArg ComponentData.dots (heR r)⟩
  have hs : Y'.markSides (eR r) = Y.markSides r := by
    ext x
    simp only [markSides, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hside, ← hp, eR.injective.eq_iff]
  have := congrArg ComponentData.degree (heR r)
  simp only [Function.comp_apply, Canon.BarNatan.ComponentData.map_degree, otherRegion, hs] at this
  omega

end DisorientedSurface

namespace DisorientedSurface

open DisorientedSurface

variable {S T : DisorientedSmoothing} (Y : DisorientedSurface S T)

/-- The surface in the other form. -/
abbrev toOther : Canon.ClarkMorrisonWalker.DisorientedSurface S.toOther T.toOther where
  Seam := Y.Seam
  seamOf := Y.seamOf
  card_ends_le z := by
    rcases Y.seam_ends z with h | ⟨a, b, -, -, h⟩
    · simp [h]
    · exact (Finset.card_le_card fun m hm => by simpa [h] using hm).trans
        (Finset.card_le_two (a := a) (b := b))
  card_entries_eq z := by
    rcases Y.seam_ends z with h | ⟨a, b, ha, hb, h⟩
    · simp [h]
    · rw [Finset.card_eq_one.2 ⟨a, ?_⟩, Finset.card_eq_one.2 ⟨b, ?_⟩] <;> ext m <;>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          EndMark.isEntry_eq, h] <;>
        refine ⟨fun hm => ?_, fun hm => by subst hm; simp [ha, hb]⟩
      all_goals rcases hm with ⟨rfl | rfl, hm⟩ <;> first | rfl | simp [ha, hb] at hm
  regions := Finset.univ.val.map Y.otherRegion
  countP_eq_one p := by
    rw [Multiset.countP_map, ← Finset.filter_val, ← Finset.card_def, Finset.card_eq_one]
    exact ⟨Y.regionOf p, by ext r; simp [mem_otherRegion, eq_comm]⟩
  isRegion p hp := by
    obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hp
    refine ⟨fun x hx => ?_, (Y.exists_genus r).choose, ?_⟩
    · rw [regionSides_otherRegion] at hx ⊢
      simp only [markSides, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [← hx]
      rcases intervalStep_or_of_other (seamOf := Y.seamOf)
          (p := sidePiece Y.seamOf x.1 x.2) ⟨x, rfl, rfl⟩ with h | h
      · exact (Y.regionOf_step _ _ h).symm
      · exact Y.regionOf_step _ _ h
    · rw [regionSides_otherRegion, card_image_boundaryCurve, ← (Y.exists_genus r).choose_spec]
      simp [otherRegion]

theorem regions_toOther : Y.toOther.regions = Finset.univ.val.map Y.otherRegion :=
  rfl

variable {Y} {Y' : DisorientedSurface S T}

/-- Two surfaces are homeomorphic in one form when they are in the other. -/
theorem toOther_isHomeomorphic_iff :
    Y.toOther.IsHomeomorphic Y'.toOther ↔ Y.IsHomeomorphic Y' := by
  have hside : ∀ {eZ : Y.Seam ≃ Y'.Seam}, (∀ m, eZ (Y.seamOf m) = Y'.seamOf m) → ∀ m b,
      Canon.ClarkMorrisonWalker.DisorientedSurface.renameSeams (S := S.toOther) (T := T.toOther)
        eZ (sidePiece Y.seamOf m b) = sidePiece Y'.seamOf m b := fun hz m b => by
    simp [sidePiece, Canon.ClarkMorrisonWalker.DisorientedSurface.renameSeams, hz]
  constructor
  · rintro ⟨eZ, hz, hreg⟩
    exact isHomeomorphic_of_map_otherRegion eZ hz hreg
  · rintro ⟨eZ, eR, hz, hp, he, hd⟩
    refine ⟨eZ, hz, ?_⟩
    rw [regions_toOther, regions_toOther, Multiset.map_map]
    conv_rhs => rw [← Finset.map_univ_equiv eR, Finset.map_val, Multiset.map_map]
    refine Multiset.map_congr rfl fun r _ => ?_
    have hs : Y'.markSides (eR r) = Y.markSides r := by
      ext x
      simp only [markSides, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hside hz]
      exact ⟨fun h => eR.injective ((hp _).trans h), fun h => (hp _).symm.trans (congrArg eR h)⟩
    simp only [Function.comp_apply, otherRegion, Equiv.coe_toEmbedding]
    refine ComponentData.ext ?_ ?_ ?_
    · ext p
      simp only [Canon.BarNatan.ComponentData.map_boundary, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨q, rfl, rfl⟩
        exact (hp q).symm
      · intro h
        refine ⟨Sum.map id (Sum.map id (Prod.map eZ.symm id)) p, eR.injective ?_, ?_⟩
        · rw [hp, ← h]
          rcases p with c | c | ⟨z, b⟩ <;> simp
        · rcases p with c | c | ⟨z, b⟩ <;>
            simp [Canon.ClarkMorrisonWalker.DisorientedSurface.renameSeams]
    · simp [hs, he]
    · simp [hd]

section ofOther

variable (W : Canon.ClarkMorrisonWalker.DisorientedSurface S.toOther T.toOther)

/-- The regions of a surface of the other form, numbered. -/
abbrev numberedRegion (i : Fin W.regions.toList.length) :
    ComponentData (Canon.ClarkMorrisonWalker.SurfaceAtom S.toOther T.toOther W.Seam) :=
  W.regions.toList.get i

theorem map_numberedRegion : Finset.univ.val.map (numberedRegion W) = W.regions := by
  rw [Fin.univ_val_map, List.ofFn_get, W.regions.coe_toList]

theorem existsUnique_numberedRegion
    (p : Canon.ClarkMorrisonWalker.SurfaceAtom S.toOther T.toOther W.Seam) :
    ∃! i, p ∈ (numberedRegion W i).boundary := by
  have h := W.countP_eq_one p
  rw [← map_numberedRegion W, Multiset.countP_map, ← Finset.filter_val, ← Finset.card_def,
    Finset.card_eq_one] at h
  obtain ⟨i, hi⟩ := h
  refine ⟨i, (Finset.mem_filter.1 ((Finset.ext_iff.1 hi i).2 (Finset.mem_singleton_self i))).2,
    fun j hj => Finset.mem_singleton.1 ((Finset.ext_iff.1 hi j).1 ?_)⟩
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩

/-- The region of a piece of boundary, by its number. -/
def regionNumber (p : BoundaryPiece S T W.Seam) : Fin W.regions.toList.length :=
  (existsUnique_numberedRegion W p).exists.choose

theorem regionNumber_eq_iff {p : BoundaryPiece S T W.Seam} {i : Fin W.regions.toList.length} :
    regionNumber W p = i ↔ p ∈ (numberedRegion W i).boundary :=
  ⟨fun h => h ▸ (existsUnique_numberedRegion W p).exists.choose_spec, fun h =>
    (existsUnique_numberedRegion W p).unique (existsUnique_numberedRegion W p).exists.choose_spec h⟩

theorem isRegion_numberedRegion (i : Fin W.regions.toList.length) :
    Canon.ClarkMorrisonWalker.IsRegion W.seamOf (numberedRegion W i) :=
  W.isRegion _ (Multiset.mem_toList.1 (List.get_mem _ i))

theorem regionNumber_step {p q : BoundaryPiece S T W.Seam}
    (h : IntervalStep (S := S) (T := T) W.seamOf p q) : regionNumber W p = regionNumber W q := by
  obtain ⟨x, rfl, rfl⟩ := h.toOther
  refine ((regionNumber_eq_iff W).2 ?_).symm
  exact (Finset.mem_filter.1 ((isRegion_numberedRegion W _).1 x
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, (regionNumber_eq_iff W).1 rfl⟩))).2

/-- The Euler characteristic of a numbered region. -/
abbrev numberedEuler (i : Fin W.regions.toList.length) : ℤ :=
  ((numberedRegion W i).degree +
    (Canon.ClarkMorrisonWalker.regionSides W.seamOf (numberedRegion W i)).card) / 4

theorem four_mul_numberedEuler (i : Fin W.regions.toList.length) :
    4 * numberedEuler W i = (numberedRegion W i).degree +
      (Canon.ClarkMorrisonWalker.regionSides W.seamOf (numberedRegion W i)).card := by
  obtain ⟨g, hg⟩ := (isRegion_numberedRegion W i).2
  show 4 * (_ / 4) = _
  omega

/-- The curves of a numbered region are counted alike in both forms. -/
theorem card_image_numberedRegion (i : Fin W.regions.toList.length) :
    ((numberedRegion W i).boundary.image
        (Canon.ClarkMorrisonWalker.boundaryCurve W.seamOf)).card =
      Nat.card (BoundaryCurveOf (S := S) (T := T) W.seamOf (regionNumber W) i) := by
  have e : (numberedRegion W i).boundary =
      Finset.univ.filter fun p => regionNumber W p = i := by
    ext p
    rw [Finset.mem_filter]
    exact ⟨fun h => ⟨Finset.mem_univ _, (regionNumber_eq_iff W).2 h⟩,
      fun h => (regionNumber_eq_iff W).1 h.2⟩
  rw [e]
  convert card_image_boundaryCurveOf (S := S) (T := T) W.seamOf (regionNumber W)
    (fun _ _ => regionNumber_step W) i

/-- A surface of the other form in this form. -/
abbrev ofOther : DisorientedSurface S T where
  Seam := W.Seam
  Region := Fin W.regions.toList.length
  seamOf := W.seamOf
  regionOf := regionNumber W
  regionOf_step _ _ := regionNumber_step W
  euler := numberedEuler W
  dots i := (numberedRegion W i).dots
  seam_ends z := by
    by_cases h : ∃ m, W.seamOf m = z
    · obtain ⟨m, rfl⟩ := h
      have hn := W.isEntry_mate m
      rw [EndMark.isEntry_eq, EndMark.isEntry_eq] at hn
      refine .inr ?_
      by_cases hm : EndMark.isEntry (S := S) (T := T) m = true
      · exact ⟨m, W.mate m, hm, by rw [hn, hm]; rfl, fun m' => W.seamOf_eq_iff⟩
      · exact ⟨W.mate m, m, by rw [hn]; simpa using hm, by simpa using hm,
          fun m' => W.seamOf_eq_iff.trans or_comm⟩
    · exact .inl fun m hm => h ⟨m, hm⟩
  exists_genus i := by
    obtain ⟨g, hg⟩ := (isRegion_numberedRegion W i).2
    refine ⟨g, ?_⟩
    have h₁ := four_mul_numberedEuler W i
    rw [card_image_numberedRegion W i] at hg
    omega

theorem boundary_otherRegion_ofOther (i : Fin W.regions.toList.length) :
    ((ofOther W).otherRegion i).boundary = (numberedRegion W i).boundary := by
  ext p
  exact ((ofOther W).mem_otherRegion).trans (regionNumber_eq_iff W)

theorem markSides_ofOther (i : Fin W.regions.toList.length) :
    (ofOther W).markSides i =
      Canon.ClarkMorrisonWalker.regionSides W.seamOf (numberedRegion W i) := by
  ext x
  simp [DisorientedSurface.markSides, Canon.ClarkMorrisonWalker.regionSides, sidePiece,
    Canon.ClarkMorrisonWalker.sideAtom, regionNumber_eq_iff]
  exact ⟨fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, fun h => (Finset.mem_filter.1 h).2⟩

/-- Every surface of the other form comes from one of this form. -/
theorem toOther_ofOther_isHomeomorphic : (ofOther W).toOther.IsHomeomorphic W := by
  refine ⟨Equiv.refl _, fun m => rfl, ?_⟩
  rw [← map_numberedRegion W, regions_toOther, Multiset.map_map]
  refine Multiset.map_congr (by congr; exact Subsingleton.elim _ _) fun i _ => ?_
  have hren : Canon.ClarkMorrisonWalker.DisorientedSurface.renameSeams (S := S.toOther)
      (T := T.toOther) (Equiv.refl W.Seam) = id := by
    funext p
    rcases p with p | p | p <;> rfl
  refine ComponentData.ext ?_ ?_ rfl
  · show (((ofOther W).otherRegion i).map _).boundary = _
    rw [hren, Canon.BarNatan.ComponentData.map_id, boundary_otherRegion_ofOther]
  · show 4 * (ofOther W).euler i - ((ofOther W).markSides i).card = _
    rw [markSides_ofOther]
    have := four_mul_numberedEuler W i
    show 4 * numberedEuler W i - _ = _
    omega

end ofOther

end DisorientedSurface

end ClarkMorrisonWalker

end
