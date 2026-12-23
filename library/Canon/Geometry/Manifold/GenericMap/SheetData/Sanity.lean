import Canon.Geometry.Manifold.GenericMap.SheetData
import Canon.Geometry.Manifold.GenericMap.SheetData.Widening.Agreement
import Canon.Lemmas.ComplementaryLemmas.GenericMap.CuspPlaneSheets
import Canon.Lemmas.ComplementaryLemmas.GenericMap.ModelNeighbourhood
import Canon.Lemmas.ComplementaryLemmas.GenericMap.TriplePlanesSheetData
import Canon.Lemmas.Geometry.Manifold.CrossingLines
import Canon.Lemmas.Geometry.Manifold.CuspSheetData
import Canon.Lemmas.Geometry.Manifold.PlanarDiagramExamples
import Canon.Lemmas.Geometry.Manifold.SelfCrossingSheetData
import Canon.Lemmas.Geometry.Manifold.TwoChartFold
import Canon.Models.LipsGraphic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Basic
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Data.Finite.Perm

/-!
# Tests for cusp sheet data

Cusp sheet data are the same thing as the source's picture: three distinct elements `p`, `a`, `b`
of the large sheet set with `T₀ = {p, a}` and `T₁ = {p, b}` the elements missed by the two maps,
the second map being the first followed by the exchange of `a` and `b`. The two maps differ, and
they differ at exactly one sheet; the two fold arcs may be exchanged; the set of sheets outside
the cusp is not empty, and a finite one has two elements fewer than the set of sheets inside. The
standard cusp, with one sheet outside and three inside, and the cusp with extra sheets are cusp
sheet data. A pair of maps with two-element complements meeting in one element, but not related
by the exchange, is not.

Swallowtail sheet data are the triples of maps meeting the three conditions of the source, and
they are determined by the three maps. The first and the third map differ, so that one cusp
gone through forth and back is not a swallowtail, and neither are the maps `(0, 1)`, `(0, 2)`,
`(1, 2)`, which are cusp sheet data twice. The sheets of the region with the fewest sheets,
those in the images of the first and the third map, are counted on the smallest swallowtail, on
one with a further sheet carried along, and on one in which the first and the third map miss
disjoint pairs of sheets: then the large set has four sheets more than that region.

Fold gluing data are the bijections `S₀ ⊔ T₀ → S₁ ⊔ T₁` that carry `S₀` to `S₁` and `T₀` to `T₁`.
They exist exactly when the two sheet sets have equally many elements; fold sheet data with `n`
sheets have `n! · 2` of them to themselves, twelve for three sheets, the exchange of the two
extra sheets being one of them.

The local sheet data of every kind exist. Their regions and walls are counted kind by kind as in
the tables, and two sheets are born across each wall (across the lower arcs of a swallowtail when
the first and the third map miss disjoint pairs), the different branches by different inclusions.

Sheet data for planar graphics are tested on the fold in the square, on the square with no fold
and on the lips. The graphic of the fold is its segment, that of the lips a closed curve through
two cusps; a neighbourhood is of type cusp, crossing, fold or non-singular by what it contains.
The two halves of the square are different components off the segment and one component of the
square. The fold has sheet data with any finite set `S` of sheets on the left and `S` and a pair
on the right; its data are always of fold type, the sides of an arc lie in different regions, and
the exchange of two charts exchanges the sheets. The cover of sheet data of a graphic in the plane
is open. The sheets of the fold data are those of the fold map `((x - 1/2)² + 1/2, y)`.

The plane with one fold line, covered by two half planes that share a piece of the line, shows the
gluing at work. Bijections of the sheets over the two sides of the line are the gluing of sheet data
exactly when they are fold gluing data, and an exchange of an old sheet with a new one is not. A
chart is glued to itself by the identity, and in the other order by the inverse. The plane with two
crossing fold lines is one chart of two crossing folds; taken twice it is no cover. The plane with
the critical values of `(x³ + xy, y)` is one chart of a cusp, with all cusp sheet data.

In `ℝ² × I` folds cross where two fold surfaces meet, and where one surface crosses itself: the
slab around the crossing of a connected surface with itself is a chart of two crossing folds, and
has sheet data. So do three planes that cross at one point, and a line of cusps that crosses a
plane. There the plane cuts each branch of the cusps into two pieces, which carry the same map.

The models of Table 1.11 are those of generic pictures. Small neighbourhoods of a point have such a
model if up to three fold surfaces cross there in general position, if two of them touch in the time
slice, or if a fold surface crosses a line of 2D Morse points or of cusps transversely.
-/

namespace GenericMap.CuspSheetData

open Set Function

variable {S S'' : Type}

/-- The source's form of cusp sheet data: the maps miss `T₀ = {p, a}` and `T₁ = {p, b}`, which
meet in the single element `p`, and the second map is the first followed by the exchange of the
two elements `a` and `b` of `(T₀ ∪ T₁) ∖ {p}`. -/
theorem exists_pair_exchange [DecidableEq S''] (c : CuspSheetData S S'') :
    ∃ p a b : S'', p ≠ a ∧ p ≠ b ∧ a ≠ b ∧ (range c.i₀)ᶜ = {p, a} ∧
      (range c.i₁)ᶜ = {p, b} ∧ c.i₁ = Equiv.swap a b ∘ c.i₀ :=
  c.exists_swap

/-- The complement of the image of a map followed by an exchange. -/
theorem compl_range_exchange_comp [DecidableEq S''] {i₀ : S → S''} {p a b : S''}
    (hpa : p ≠ a) (hpb : p ≠ b) (ha : (range i₀)ᶜ = {p, a}) :
    (range (Equiv.swap a b ∘ i₀))ᶜ = {p, b} := by
  rw [range_comp, ← image_compl_eq (Equiv.bijective _), ha, image_pair,
    Equiv.swap_apply_of_ne_of_ne hpa hpb, Equiv.swap_apply_left]

/-- Conversely, an injective map missing exactly two elements `p` and `a`, together with a third
element `b`, gives cusp sheet data whose second map is the first followed by the exchange of `a`
and `b`. -/
theorem exists_of_pair_exchange [DecidableEq S''] {i₀ : S → S''} {p a b : S''}
    (hi₀ : Injective i₀) (hpa : p ≠ a) (hpb : p ≠ b) (hab : a ≠ b)
    (ha : (range i₀)ᶜ = {p, a}) :
    ∃ c : CuspSheetData S S'', c.i₀ = i₀ ∧ c.i₁ = Equiv.swap a b ∘ i₀ :=
  exists_of_swap hi₀ hpa hpb hab ha (compl_range_exchange_comp hpa hpb ha) rfl

/-- The two maps of cusp sheet data are different. -/
theorem i₀_ne_i₁ (c : CuspSheetData S S'') : c.i₀ ≠ c.i₁ := by
  intro h
  have h1 := c.ncard_inter
  rw [← h, inter_self, c.ncard₀] at h1
  exact absurd h1 (by decide)

/-- The set of sheets outside the cusp is not empty. -/
theorem nonempty_sheets (c : CuspSheetData S S'') : Nonempty S := by
  by_contra h
  rw [not_nonempty_iff] at h
  exact c.i₀_ne_i₁ (Subsingleton.elim _ _)

/-- The two maps differ at exactly one sheet: the one sent to `b` by the first map and to `a` by
the second. -/
theorem existsUnique_moved (c : CuspSheetData S S'') : ∃! s, c.i₀ s ≠ c.i₁ s := by
  classical
  obtain ⟨p, a, b, hpa, hpb, hab, ha, hb, h⟩ := c.exists_swap
  have hb' : b ∈ range c.i₀ := by
    by_contra hb'
    rw [← mem_compl_iff, ha] at hb'
    rcases hb' with rfl | hb'
    · exact hpb rfl
    · exact hab hb'.symm
  have ha' : a ∉ range c.i₀ := by
    rw [← mem_compl_iff, ha]
    exact Or.inr rfl
  obtain ⟨s₀, hs₀⟩ := hb'
  refine ⟨s₀, ?_, fun s hs => ?_⟩
  · show c.i₀ s₀ ≠ c.i₁ s₀
    rw [h, comp_apply, hs₀, Equiv.swap_apply_right]
    exact hab.symm
  · have hs : c.i₀ s ≠ c.i₁ s := hs
    rw [h, comp_apply] at hs
    have hsa : c.i₀ s ≠ a := fun e => ha' ⟨s, e⟩
    have hsb : c.i₀ s = b := by
      by_contra hsb
      exact hs (Equiv.swap_apply_of_ne_of_ne hsa hsb).symm
    exact c.injective₀ (hsb.trans hs₀.symm)

/-- The two fold arcs may be exchanged. -/
theorem exists_exchanged (c : CuspSheetData S S'') :
    ∃ d : CuspSheetData S S'', d.i₀ = c.i₁ ∧ d.i₁ = c.i₀ := by
  classical
  obtain ⟨p, a, b, hpa, hpb, hab, ha, hb, h⟩ := c.exists_swap
  refine exists_of_swap c.injective₁ hpb hpa hab.symm hb ha ?_
  funext s
  rw [h, comp_apply, comp_apply, Equiv.swap_comm, Equiv.swap_apply_self]

/-- A finite set of sheets outside the cusp has two elements fewer than the set of sheets
inside. -/
theorem card_eq_add_two [Finite S] (c : CuspSheetData S S'') : Nat.card S'' = Nat.card S + 2 := by
  have hfin : (range c.i₀)ᶜ.Finite := finite_of_ncard_pos (by rw [c.ncard₀]; decide)
  rw [← ncard_add_ncard_compl (range c.i₀) (finite_range _) hfin, c.ncard₀,
    ← Nat.card_coe_set_eq, Nat.card_range_of_injective c.injective₀]

/-- The standard cusp: one sheet outside, three inside; the first arc sends the sheet to the
bottom sheet and the second to the top one. -/
theorem exists_standard : ∃ c : CuspSheetData (Fin 1) (Fin 3), c.i₀ 0 = 0 ∧ c.i₁ 0 = 2 := by
  have ha : (range fun _ : Fin 1 => (0 : Fin 3))ᶜ = {1, 2} := by
    ext x
    fin_cases x <;> simp
  obtain ⟨c, h₀, h₁⟩ := exists_of_pair_exchange (S := Fin 1) (S'' := Fin 3)
    (i₀ := fun _ => 0) (p := 1) (a := 2) (b := 0) (fun _ _ _ => Subsingleton.elim _ _)
    (by decide) (by decide) (by decide) ha
  exact ⟨c, by rw [h₀], by rw [h₁]; rfl⟩

/-- The cusp with extra sheets: the sheets `X` away from the cusp are carried along unchanged by
both arcs, and the remaining sheet goes to the bottom and to the top of the three sheets at the
cusp. -/
theorem exists_extraSheets (X : Type) :
    ∃ c : CuspSheetData (X ⊕ Unit) (X ⊕ Fin 3),
      (∀ x, c.i₀ (Sum.inl x) = Sum.inl x ∧ c.i₁ (Sum.inl x) = Sum.inl x) ∧
        c.i₀ (Sum.inr ()) = Sum.inr 0 ∧ c.i₁ (Sum.inr ()) = Sum.inr 2 := by
  classical
  have ha : (range (Sum.map id fun _ : Unit => (0 : Fin 3) : X ⊕ Unit → X ⊕ Fin 3))ᶜ =
      {Sum.inr 1, Sum.inr 2} := by
    ext y
    rcases y with x | k
    · simp
    · fin_cases k <;> simp
  obtain ⟨c, h₀, h₁⟩ := exists_of_pair_exchange (S := X ⊕ Unit) (S'' := X ⊕ Fin 3)
    (i₀ := Sum.map id fun _ => 0) (p := Sum.inr 1) (a := Sum.inr 2) (b := Sum.inr 0)
    (Sum.map_injective.2 ⟨injective_id, fun _ _ _ => Subsingleton.elim _ _⟩)
    (by simp) (by simp) (by simp) ha
  refine ⟨c, fun x => ⟨by rw [h₀]; rfl, ?_⟩, by rw [h₀]; rfl, ?_⟩
  · rw [h₁, comp_apply, Sum.map_inl, id, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
  · rw [h₁, comp_apply, Sum.map_inr, Equiv.swap_apply_right]

/-- Two maps whose complements have two elements each and meet in one element, but which are not
related by the exchange, are not cusp sheet data. -/
theorem not_exists_rotated :
    ¬ ∃ c : CuspSheetData (Fin 2) (Fin 4), c.i₀ = ![0, 1] ∧ c.i₁ = ![1, 2] := by
  rintro ⟨c, h₀, h₁⟩
  have h := (c.square 0).2
  rw [h₀, h₁] at h
  exact h (by simp) ⟨1, rfl⟩

/-- Two maps with disjoint complements are not cusp sheet data. -/
theorem not_exists_disjoint :
    ¬ ∃ c : CuspSheetData (Fin 2) (Fin 4), c.i₀ = ![0, 1] ∧ c.i₁ = ![2, 3] := by
  rintro ⟨c, h₀, h₁⟩
  obtain ⟨s, -, hs⟩ := c.existsUnique_moved
  have h0 := hs 0
  have h1 := hs 1
  rw [h₀, h₁] at h0 h1
  exact absurd ((h0 (by decide)).trans (h1 (by decide)).symm) (by decide)

end GenericMap.CuspSheetData

namespace GenericMap.FoldsSheetData

/-- The fold sheet data with sheet set `S` and pair of extra sheets `T`. -/
def ofPair (S T : Type) [Finite S] (hT : Nat.card T = 2) : FoldSheetData where
  S := S
  T := fun _ => T
  card_T := fun _ => hT

/-- The fold sheet data with three sheets on one side of the arc and two more on the other. -/
def threeSheets : FoldSheetData :=
  ofPair (Fin 3) Bool (by rw [Nat.card_eq_fintype_card, Fintype.card_bool])

/-- The sets of extra sheets are finite. -/
theorem finite_T {n : ℕ} (F : FoldsSheetData n) (k : Fin n) : Finite (F.T k) :=
  Nat.finite_of_card_ne_zero (by rw [F.card_T]; decide)

/-- Over the region lying on the side `false` of every arc the sheets are the set `S`. -/
def regionFalseEquiv {n : ℕ} (F : FoldsSheetData n) : F.Region (fun _ => false) ≃ F.S :=
  haveI : IsEmpty {k : Fin n // (fun _ => false) k = true} := ⟨fun k => Bool.false_ne_true k.2⟩
  Equiv.sumEmpty _ _

/-- Over the other side of the arc of fold sheet data the sheets are `S ⊔ T`: the
identification of the two sheet sets up to the pair `T`. -/
def regionTrueEquiv (F : FoldSheetData) : F.Region (fun _ => true) ≃ F.S ⊕ F.T 0 :=
  Equiv.sumCongr (Equiv.refl _)
    { toFun := fun x => cast (congrArg F.T (Subsingleton.elim _ _)) x.2
      invFun := fun t => ⟨⟨0, rfl⟩, t⟩
      left_inv := fun x => by
        obtain ⟨⟨k, hk⟩, t⟩ := x
        obtain rfl : k = 0 := Subsingleton.elim _ _
        rfl
      right_inv := fun t => rfl }

/-- Sheet sets `S₀`, `S₁` of the two sides, a pair `T`, and an identification `S₀ ≅ S₁ ⊔ T` or
`S₀ ⊔ T ≅ S₁` come from fold sheet data: some side `b` of it has the sheets `S₀` and the other
side the sheets `S₁`. -/
theorem exists_of_sheetSets {S₀ S₁ T : Type} [Finite S₀] [Finite S₁] (hT : Nat.card T = 2)
    (h : Nonempty (S₀ ≃ S₁ ⊕ T) ∨ Nonempty (S₀ ⊕ T ≃ S₁)) :
    ∃ (F : FoldSheetData) (b : Bool), Nonempty (F.T 0 ≃ T) ∧
      Nonempty (F.Region (fun _ => b) ≃ S₀) ∧ Nonempty (F.Region (fun _ => !b) ≃ S₁) := by
  rcases h with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · exact ⟨ofPair S₁ T hT, true, ⟨Equiv.refl _⟩,
      ⟨(regionTrueEquiv (ofPair S₁ T hT)).trans e.symm⟩, ⟨regionFalseEquiv (ofPair S₁ T hT)⟩⟩
  · exact ⟨ofPair S₀ T hT, false, ⟨Equiv.refl _⟩,
      ⟨regionFalseEquiv (ofPair S₀ T hT)⟩, ⟨(regionTrueEquiv (ofPair S₀ T hT)).trans e⟩⟩

/-- The number of sheets over a region: those of `S` and two more for every arc on whose side
`true` the region lies. -/
theorem card_region {n : ℕ} (F : FoldsSheetData n) (b : Fin n → Bool) :
    Nat.card (F.Region b) = Nat.card F.S + 2 * Fintype.card {k // b k = true} := by
  have := F.finite
  have := F.finite_T
  rw [Region, Nat.card_sum, Nat.card_sigma]
  simp only [F.card_T, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- The two sides of a fold arc differ by exactly two sheets. -/
theorem card_region_fold (F : FoldSheetData) :
    Nat.card (F.Region fun _ => true) = Nat.card (F.Region fun _ => false) + 2 := by
  have := F.finite
  have := F.finite_T
  rw [Nat.card_congr F.regionTrueEquiv, Nat.card_congr F.regionFalseEquiv, Nat.card_sum,
    F.card_T]

/-- Sheet sets differing by three elements do not come from fold sheet data. -/
theorem not_exists_of_three :
    ¬ ∃ F : FoldSheetData, Nonempty (F.Region (fun _ => false) ≃ Fin 1) ∧
      Nonempty (F.Region (fun _ => true) ≃ Fin 4) := by
  rintro ⟨F, ⟨e₀⟩, ⟨e₁⟩⟩
  have h := F.card_region_fold
  rw [Nat.card_congr e₀, Nat.card_congr e₁, Nat.card_fin, Nat.card_fin] at h
  exact absurd h (by decide)

/-- The fold sheet data `threeSheets` has three sheets on one side and five on the other. -/
theorem card_region_threeSheets :
    Nat.card (threeSheets.Region fun _ => false) = 3 ∧
      Nat.card (threeSheets.Region fun _ => true) = 5 := by
  have h : Nat.card threeSheets.S = 3 := by
    change Nat.card (Fin 3) = 3
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [card_region_fold, Nat.card_congr threeSheets.regionFalseEquiv, h]
  exact ⟨rfl, rfl⟩

/-- At a crossing of two fold arcs the four regions have `|S|`, `|S| + 2`, `|S| + 2` and
`|S| + 4` sheets. -/
theorem card_region_crossing (F : FoldCrossingSheetData) :
    Nat.card (F.Region ![false, false]) = Nat.card F.S ∧
      Nat.card (F.Region ![true, false]) = Nat.card F.S + 2 ∧
      Nat.card (F.Region ![false, true]) = Nat.card F.S + 2 ∧
      Nat.card (F.Region ![true, true]) = Nat.card F.S + 4 := by
  simp only [card_region]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> congr 1

/-- With no arc there is one region, whose sheets are `S`; at a triple crossing the regions below
and above all three arcs have `|S|` and `|S| + 6` sheets. -/
theorem card_region_zero_three (F : FoldsSheetData 0) (G : FoldsSheetData 3) :
    (∀ b, Nat.card (F.Region b) = Nat.card F.S) ∧
      Nat.card (G.Region fun _ => false) = Nat.card G.S ∧
      Nat.card (G.Region fun _ => true) = Nat.card G.S + 6 := by
  simp only [card_region]
  refine ⟨fun b => ?_, ?_, ?_⟩ <;> simp

/-- The sheets over a point of the plane are finitely many, so `S` is not countably infinite. -/
theorem not_exists_infinite : ¬ ∃ F : FoldSheetData, Nonempty (F.S ≃ ℕ) := by
  rintro ⟨F, ⟨e⟩⟩
  have := F.finite
  exact not_finite_iff_infinite.2 (Infinite.of_injective _ e.symm.injective) F.finite

/-- The pair of extra sheets of fold sheet data has neither one nor three elements. -/
theorem not_exists_card_T :
    ¬ ∃ F : FoldSheetData, Nat.card (F.T 0) = 1 ∨ Nat.card (F.T 0) = 3 := by
  rintro ⟨F, h | h⟩ <;> rw [F.card_T] at h <;> exact absurd h (by decide)

end GenericMap.FoldsSheetData

namespace GenericMap.SwallowtailSheetData

open Set Function

variable {S S'' : Type}

/-- Swallowtail sheet data are the triples of maps `(i₀, i₁, i₂)` from `S` to the large sheet
set such that `i₀(S) ∩ i₂(S) = i₀(S) ∩ i₁(S) ∩ i₂(S)` and both `(i₀, i₁)` and `(i₁, i₂)` are
cusp sheet data. -/
theorem exists_iff (j₀ j₁ j₂ : S → S'') :
    (∃ w : SwallowtailSheetData S S'', w.c₀₁.i₀ = j₀ ∧ w.c₀₁.i₁ = j₁ ∧ w.c₁₂.i₁ = j₂) ↔
      range j₀ ∩ range j₂ = range j₀ ∩ range j₁ ∩ range j₂ ∧
        (∃ c : CuspSheetData S S'', c.i₀ = j₀ ∧ c.i₁ = j₁) ∧
        ∃ c : CuspSheetData S S'', c.i₀ = j₁ ∧ c.i₁ = j₂ := by
  constructor
  · rintro ⟨w, rfl, rfl, rfl⟩
    exact ⟨w.inter, ⟨w.c₀₁, rfl, rfl⟩, ⟨w.c₁₂, w.shared.symm, rfl⟩⟩
  · rintro ⟨h, ⟨c, rfl, rfl⟩, ⟨d, hd, rfl⟩⟩
    exact ⟨⟨c, d, hd.symm, h⟩, rfl, rfl, rfl⟩

/-- Swallowtail sheet data are determined by their three maps. -/
theorem eq_of_maps_eq {w w' : SwallowtailSheetData S S''} (h₀ : w.c₀₁.i₀ = w'.c₀₁.i₀)
    (h₁ : w.c₀₁.i₁ = w'.c₀₁.i₁) (h₂ : w.c₁₂.i₁ = w'.c₁₂.i₁) : w = w' := by
  obtain ⟨c, d, hs, hi⟩ := w
  obtain ⟨c', d', hs', hi'⟩ := w'
  have hc : c = c' := CuspSheetData.ext_maps h₀ h₁
  have hd : d = d' := CuspSheetData.ext_maps (by rw [← hs, ← hs', h₁]) h₂
  subst hc hd
  rfl

/-- The first and the third map are different. -/
theorem i₀_ne_i₂ (w : SwallowtailSheetData S S'') : w.c₀₁.i₀ ≠ w.c₁₂.i₁ := by
  intro h
  have hsub : range w.c₀₁.i₀ ⊆ range w.c₀₁.i₁ := by
    have h1 := w.inter
    rw [← h, inter_self] at h1
    intro x hx
    rw [h1] at hx
    exact hx.1.2
  have hfin : (range w.c₀₁.i₀)ᶜ.Finite := finite_of_ncard_pos (by rw [w.c₀₁.ncard₀]; decide)
  have heq : (range w.c₀₁.i₁)ᶜ = (range w.c₀₁.i₀)ᶜ :=
    eq_of_subset_of_ncard_le (compl_subset_compl.2 hsub)
      (by rw [w.c₀₁.ncard₀, w.c₀₁.ncard₁]) hfin
  have h2 := w.c₀₁.ncard_inter
  rw [heq, inter_self, w.c₀₁.ncard₀] at h2
  exact absurd h2 (by decide)

/-- Going forth and back along one cusp is not a swallowtail: no swallowtail sheet data have the
first map as their third map. -/
theorem not_exists_i₂_eq_i₀ : ¬ ∃ w : SwallowtailSheetData S S'', w.c₁₂.i₁ = w.c₀₁.i₀ :=
  fun ⟨w, h⟩ => i₀_ne_i₂ w h.symm

/-- Two cusp sheet data with a common map need not be swallowtail sheet data: `(0, 1)`,
`(0, 2)` and `(1, 2)`, from two sheets to four, give cusp sheet data twice, but the sheet `1`
lies in the images of the first and the third map and not in that of the second. -/
theorem not_exists_rotating :
    ¬ ∃ w : SwallowtailSheetData (Fin 2) (Fin 4),
      w.c₀₁.i₀ = ![0, 1] ∧ w.c₀₁.i₁ = ![0, 2] ∧ w.c₁₂.i₁ = ![1, 2] := by
  rintro ⟨w, h₀, h₁, h₂⟩
  have h : (1 : Fin 4) ∈ range w.c₀₁.i₀ ∩ range w.c₁₂.i₁ := by
    rw [h₀, h₂]
    exact ⟨⟨1, rfl⟩, ⟨0, rfl⟩⟩
  rw [w.inter, h₁] at h
  obtain ⟨s, hs⟩ := h.1.2
  revert hs
  revert s
  decide

/-- The sheets of the region with the fewest sheets lie in the image of the second map too. -/
theorem middle_subset_range_i₁ (w : SwallowtailSheetData S S'') (x : w.Middle) :
    Subtype.val x ∈ range w.c₀₁.i₁ := by
  have hx : Subtype.val x ∈ range w.c₀₁.i₀ ∩ range w.c₁₂.i₁ := x.2
  exact ((Set.ext_iff.1 w.inter _).1 hx).1.2

/-- With a single sheet in `S`, the region with the fewest sheets has no sheet at all. -/
theorem isEmpty_middle_of_subsingleton [Subsingleton S] (w : SwallowtailSheetData S S'') :
    IsEmpty w.Middle := by
  refine ⟨fun x => ?_⟩
  have hx : Subtype.val x ∈ range w.c₀₁.i₀ ∩ range w.c₁₂.i₁ := x.2
  obtain ⟨s, hs⟩ := hx.1
  obtain ⟨t, ht⟩ := hx.2
  refine i₀_ne_i₂ w (funext fun u => ?_)
  rw [Subsingleton.elim u s, hs, ← ht, Subsingleton.elim s t]

/-- When the pairs of sheets missed by the first and the third map are disjoint, the large set
has exactly four sheets more than the region with the fewest sheets. -/
theorem card_eq_card_middle_add_four [Finite S''] (w : SwallowtailSheetData S S'')
    (h : Disjoint (range w.c₀₁.i₀)ᶜ (range w.c₁₂.i₁)ᶜ) :
    Nat.card S'' = Nat.card w.Middle + 4 := by
  have h1 : Nat.card w.Middle = (range w.c₀₁.i₀ ∩ range w.c₁₂.i₁).ncard :=
    Nat.card_coe_set_eq _
  have h2 := ncard_add_ncard_compl (range w.c₀₁.i₀ ∩ range w.c₁₂.i₁)
  rw [compl_inter, ncard_union_eq h, w.c₀₁.ncard₀, w.c₁₂.ncard₁] at h2
  rw [h1, ← h2]

/-- The smallest swallowtail sheet data: one sheet in `S` and three in the large set, the three
maps sending the sheet to the three sheets in turn. -/
def standard : SwallowtailSheetData (Fin 1) (Fin 3) where
  c₀₁ :=
    { i₀ := fun _ => 0
      i₁ := fun _ => 1
      injective₀ := fun _ _ _ => Subsingleton.elim _ _
      injective₁ := fun _ _ _ => Subsingleton.elim _ _
      ncard₀ := by rw [ncard_eq_toFinset_card']; decide
      ncard₁ := by rw [ncard_eq_toFinset_card']; decide
      ncard_inter := by rw [ncard_eq_toFinset_card']; decide
      square := by decide }
  c₁₂ :=
    { i₀ := fun _ => 1
      i₁ := fun _ => 2
      injective₀ := fun _ _ _ => Subsingleton.elim _ _
      injective₁ := fun _ _ _ => Subsingleton.elim _ _
      ncard₀ := by rw [ncard_eq_toFinset_card']; decide
      ncard₁ := by rw [ncard_eq_toFinset_card']; decide
      ncard_inter := by rw [ncard_eq_toFinset_card']; decide
      square := by decide }
  shared := rfl
  inter := by
    ext x
    fin_cases x <;> simp

/-- The three maps of the smallest swallowtail sheet data send the sheet to `0`, `1`, `2`. -/
theorem standard_maps :
    standard.c₀₁.i₀ 0 = 0 ∧ standard.c₀₁.i₁ 0 = 1 ∧ standard.c₁₂.i₁ 0 = 2 :=
  ⟨rfl, rfl, rfl⟩

/-- Swallowtail sheet data with a further sheet `0`, which all three maps carry along: two sheets
in `S`, four in the large set. -/
def extraSheet : SwallowtailSheetData (Fin 2) (Fin 4) where
  c₀₁ :=
    { i₀ := ![0, 1]
      i₁ := ![0, 2]
      injective₀ := by decide
      injective₁ := by decide
      ncard₀ := by rw [ncard_eq_toFinset_card']; decide
      ncard₁ := by rw [ncard_eq_toFinset_card']; decide
      ncard_inter := by rw [ncard_eq_toFinset_card']; decide
      square := by decide }
  c₁₂ :=
    { i₀ := ![0, 2]
      i₁ := ![0, 3]
      injective₀ := by decide
      injective₁ := by decide
      ncard₀ := by rw [ncard_eq_toFinset_card']; decide
      ncard₁ := by rw [ncard_eq_toFinset_card']; decide
      ncard_inter := by rw [ncard_eq_toFinset_card']; decide
      square := by decide }
  shared := rfl
  inter := by
    ext x
    fin_cases x <;> simp

/-- The region with the fewest sheets of the swallowtail sheet data `extraSheet` has exactly
one sheet, the one that all three maps carry along. -/
theorem card_middle_extraSheet : Nat.card extraSheet.Middle = 1 := by
  change Nat.card ↥(range ![(0 : Fin 4), 1] ∩ range ![(0 : Fin 4), 3]) = 1
  rw [Nat.card_coe_set_eq, ncard_eq_toFinset_card']
  decide

/-- Swallowtail sheet data in which the first and the third map miss disjoint pairs of sheets:
the maps `(0, 1)`, `(0, 3)` and `(2, 3)` from two sheets to four, missing `{2, 3}`, `{1, 2}` and
`{0, 1}`. -/
def disjointPairs : SwallowtailSheetData (Fin 2) (Fin 4) where
  c₀₁ :=
    { i₀ := ![0, 1]
      i₁ := ![0, 3]
      injective₀ := by decide
      injective₁ := by decide
      ncard₀ := by rw [ncard_eq_toFinset_card']; decide
      ncard₁ := by rw [ncard_eq_toFinset_card']; decide
      ncard_inter := by rw [ncard_eq_toFinset_card']; decide
      square := by decide }
  c₁₂ :=
    { i₀ := ![0, 3]
      i₁ := ![2, 3]
      injective₀ := by decide
      injective₁ := by decide
      ncard₀ := by rw [ncard_eq_toFinset_card']; decide
      ncard₁ := by rw [ncard_eq_toFinset_card']; decide
      ncard_inter := by rw [ncard_eq_toFinset_card']; decide
      square := by decide }
  shared := rfl
  inter := by
    ext x
    fin_cases x <;> simp

/-- The maps `(0, 1)`, `(0, 3)` and `(2, 3)` from two sheets to four are swallowtail sheet data,
and their region with the fewest sheets has no sheet, although the images of the first two maps
meet, as do those of the last two. -/
theorem exists_disjointPairs :
    ∃ w : SwallowtailSheetData (Fin 2) (Fin 4),
      w.c₀₁.i₀ = ![0, 1] ∧ w.c₀₁.i₁ = ![0, 3] ∧ w.c₁₂.i₁ = ![2, 3] ∧ IsEmpty w.Middle := by
  refine ⟨disjointPairs, rfl, rfl, rfl, ⟨fun x => ?_⟩⟩
  have hx : Subtype.val x ∈ range ![(0 : Fin 4), 1] ∩ range ![(2 : Fin 4), 3] := x.2
  obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := hx
  revert hs ht
  generalize Subtype.val x = y
  revert s t y
  decide

end GenericMap.SwallowtailSheetData

namespace GenericMap.FoldGluingDataSanity

open GenericMap.FoldsSheetData

/-- The bijection `S₀ ⊔ T₀ → S₁ ⊔ T₁` of fold gluing data. -/
def toSumEquiv {F G : FoldSheetData} (g : FoldGluingData F G) : F.S ⊕ F.T 0 ≃ G.S ⊕ G.T 0 :=
  Equiv.sumCongr g.1 g.2

/-- Different fold gluing data give different bijections `S₀ ⊔ T₀ → S₁ ⊔ T₁`. -/
theorem toSumEquiv_injective {F G : FoldSheetData} :
    Function.Injective (toSumEquiv (F := F) (G := G)) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  have ha : a = a' := Equiv.ext fun s =>
    Sum.inl_injective (congrFun (congrArg DFunLike.coe h) (Sum.inl s))
  have hb : b = b' := Equiv.ext fun t =>
    Sum.inr_injective (congrFun (congrArg DFunLike.coe h) (Sum.inr t))
  rw [ha, hb]

/-- Fold gluing data are the isomorphisms of pairs `(S₀, T₀) ≅ (S₁, T₁)` of the source: the
bijections `S₀ ⊔ T₀ → S₁ ⊔ T₁` that they give are exactly those that carry `S₀` to `S₁` and `T₀`
to `T₁`. -/
theorem range_toSumEquiv {F G : FoldSheetData} :
    Set.range (toSumEquiv (F := F) (G := G)) =
      {e | (∀ s, ∃ s', e (Sum.inl s) = Sum.inl s') ∧ ∀ t, ∃ t', e (Sum.inr t) = Sum.inr t'} := by
  ext e
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨fun s => ⟨g.1 s, rfl⟩, fun t => ⟨g.2 t, rfl⟩⟩
  · rintro ⟨hS, hT⟩
    have hS' : ∀ s', ∃ s, e.symm (Sum.inl s') = Sum.inl s := by
      intro s'
      rcases h : e.symm (Sum.inl s') with s | t
      · exact ⟨s, rfl⟩
      · obtain ⟨t', ht'⟩ := hT t
        rw [← h, e.apply_symm_apply] at ht'
        exact absurd ht' Sum.inl_ne_inr
    have hT' : ∀ t', ∃ t, e.symm (Sum.inr t') = Sum.inr t := by
      intro t'
      rcases h : e.symm (Sum.inr t') with s | t
      · obtain ⟨s', hs'⟩ := hS s
        rw [← h, e.apply_symm_apply] at hs'
        exact absurd hs' Sum.inr_ne_inl
      · exact ⟨t, rfl⟩
    choose a ha using hS
    choose a' ha' using hS'
    choose b hb using hT
    choose b' hb' using hT'
    refine ⟨(⟨a, a', fun s => ?_, fun s' => ?_⟩, ⟨b, b', fun t => ?_, fun t' => ?_⟩), ?_⟩
    · apply Sum.inl_injective
      rw [← ha', ← ha, e.symm_apply_apply]
    · apply Sum.inl_injective
      rw [← ha, ← ha', e.apply_symm_apply]
    · apply Sum.inr_injective
      rw [← hb', ← hb, e.symm_apply_apply]
    · apply Sum.inr_injective
      rw [← hb, ← hb', e.apply_symm_apply]
    · ext x
      rcases x with s | t
      · exact (ha s).symm
      · exact (hb t).symm

/-- Fold gluing data exist exactly when the two sheet sets have the same number of elements. -/
theorem nonempty_iff (F G : FoldSheetData) :
    Nonempty (FoldGluingData F G) ↔ Nat.card F.S = Nat.card G.S := by
  have := F.finite
  have := G.finite
  have := F.finite_T 0
  have := G.finite_T 0
  constructor
  · rintro ⟨g⟩
    exact Nat.card_congr g.1
  · intro h
    obtain ⟨a⟩ := Finite.card_eq.1 h
    obtain ⟨b⟩ := Finite.card_eq.1 ((F.card_T 0).trans (G.card_T 0).symm)
    exact ⟨(a, b)⟩

/-- Fold sheet data with `n` sheets have `n! · 2` fold gluing data to themselves: the
permutations of the sheets, and the exchange or not of the two extra sheets. -/
theorem card_self (F : FoldSheetData) :
    Nat.card (FoldGluingData F F) = (Nat.card F.S).factorial * 2 := by
  have := F.finite
  have := F.finite_T 0
  rw [FoldGluingData, Nat.card_prod]
  have h1 : Nat.card (F.S ≃ F.S) = (Nat.card F.S).factorial := Nat.card_perm
  have h2 : Nat.card (F.T 0 ≃ F.T 0) = (Nat.card (F.T 0)).factorial := Nat.card_perm
  rw [h1, h2, F.card_T]
  rfl

/-- The fold sheet data with three sheets have twelve fold gluing data to themselves. -/
theorem card_threeSheets : Nat.card (FoldGluingData threeSheets threeSheets) = 12 := by
  rw [card_self]
  change (Nat.card (Fin 3)).factorial * 2 = 12
  rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  rfl

/-- The exchange of the two extra sheets is fold gluing data other than the identity. -/
theorem swap_ne_refl :
    ((Equiv.refl (Fin 3), (Equiv.swap false true : Bool ≃ Bool)) :
        FoldGluingData threeSheets threeSheets) ≠ (Equiv.refl (Fin 3), Equiv.refl Bool) := by
  intro h
  have h1 := congrArg (fun g : (Fin 3 ≃ Fin 3) × (Bool ≃ Bool) => g.2 false) h
  exact absurd h1 (by decide)

/-- There are no fold gluing data between sheet data with one sheet and with three sheets. -/
theorem isEmpty_of_card_ne :
    IsEmpty (FoldGluingData
      (ofPair (Fin 1) Bool (by rw [Nat.card_eq_fintype_card, Fintype.card_bool])) threeSheets) := by
  rw [← not_nonempty_iff, nonempty_iff]
  change Nat.card (Fin 1) ≠ Nat.card (Fin 3)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin]
  decide

end GenericMap.FoldGluingDataSanity

namespace GenericMap.LocalSheetDataSanity

open Set Function LocalSheetData

/-- A finite sheet set `S` together with one pair for each arc whose bit is set. -/
theorem card_sum_pairs {A : Type} [Finite A] {n : ℕ} {T : Fin n → Type}
    (hT : ∀ k, Nat.card (T k) = 2) (b : Fin n → Bool) :
    Nat.card (A ⊕ Σ k : {k // b k = true}, T k) =
      Nat.card A + 2 * Fintype.card {k // b k = true} := by
  have : ∀ k, Finite (T k) := fun k => Nat.finite_of_card_ne_zero (by rw [hT]; decide)
  rw [Nat.card_sum, Nat.card_sigma]
  simp only [hT, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- Setting one further bit gives one further element. -/
theorem card_set_bit {n : ℕ} (b : Fin n → Bool) (k : Fin n) (hk : b k = false) :
    Fintype.card {j // (b j || decide (j = k)) = true} = Fintype.card {j // b j = true} + 1 := by
  rw [Fintype.card_subtype, Fintype.card_subtype]
  have h : Finset.univ.filter (fun j => (b j || decide (j = k)) = true) =
      insert k (Finset.univ.filter fun j => b j = true) := by
    ext j
    simp [or_comm]
  rw [h, Finset.card_insert_of_notMem]
  simp [hk]

/-- Every kind of neighbourhood carries sheet data. -/
theorem exists_kind (κ : LocalKind) : ∃ L : LocalSheetData, L.kind = κ := by
  have h2 : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]
  rcases κ with n | n | _
  · exact ⟨.folds ⟨Fin 1, fun _ : Fin n => Bool, fun _ => h2⟩, rfl⟩
  · obtain ⟨c, -⟩ := CuspSheetData.exists_standard
    exact ⟨.cusp c (fun _ : Fin n => Bool) (fun _ => h2), rfl⟩
  · obtain ⟨w, -⟩ := SwallowtailSheetData.exists_disjointPairs
    exact ⟨.swallowtail w, rfl⟩

/-- A cusp crossed by one fold is of kind `cusp 1`, not of the kind of a cusp alone. -/
theorem kind_cusp_fold {S S'' : Type} (c : CuspSheetData S S'') :
    (LocalSheetData.cusp c (fun _ : Fin 1 => Bool)
      (fun _ => by rw [Nat.card_eq_fintype_card, Fintype.card_bool])).kind = LocalKind.cusp 1 ∧
      LocalKind.cusp 1 ≠ LocalKind.cusp 0 :=
  ⟨rfl, fun h => by injection h with h; exact absurd h (by decide)⟩

/-- The numbers of regions: two beside a fold, four at a crossing, two at a cusp, four at a cusp
crossed by a fold, three at a swallowtail. -/
theorem card_region_tables {S S'' R R'' : Type} (c : CuspSheetData S S'')
    (w : SwallowtailSheetData R R'') (F : FoldsSheetData 1) (G : FoldsSheetData 2)
    (T₀ : Fin 0 → Type) (h₀ : ∀ k, Nat.card (T₀ k) = 2) (T₁ : Fin 1 → Type)
    (h₁ : ∀ k, Nat.card (T₁ k) = 2) :
    Nat.card (folds F).Region = 2 ∧ Nat.card (folds G).Region = 4 ∧
      Nat.card (cusp c T₀ h₀).Region = 2 ∧ Nat.card (cusp c T₁ h₁).Region = 4 ∧
      Nat.card (swallowtail w).Region = 3 := by
  simp [LocalSheetData.Region]

/-- The numbers of walls: one for a fold, four at a crossing, two at a cusp, five at a
swallowtail. -/
theorem card_wall_tables {S S'' R R'' : Type} (c : CuspSheetData S S'')
    (w : SwallowtailSheetData R R'') (F : FoldsSheetData 1) (G : FoldsSheetData 2)
    (T₀ : Fin 0 → Type) (h₀ : ∀ k, Nat.card (T₀ k) = 2) :
    Nat.card (folds F).Wall = 1 ∧ Nat.card (folds G).Wall = 4 ∧
      Nat.card (cusp c T₀ h₀).Wall = 2 ∧ Nat.card (swallowtail w).Wall = 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change Nat.card (Σ k : Fin 1, {b : Fin 1 → Bool // b k = false}) = 1
    rw [Nat.card_eq_fintype_card]; rfl
  · change Nat.card (Σ k : Fin 2, {b : Fin 2 → Bool // b k = false}) = 4
    rw [Nat.card_eq_fintype_card]; rfl
  · change Nat.card ((Fin 2 × (Fin 0 → Bool)) ⊕
      Σ k : Fin 0, {r : Bool × (Fin 0 → Bool) // r.2 k = false}) = 2
    rw [Nat.card_eq_fintype_card]; rfl
  · change Nat.card (Fin 3 ⊕ Fin 2) = 5
    rw [Nat.card_eq_fintype_card]; rfl

/-- Across a wall exactly two sheets are born: the region above it has two more than the region
below it. For the two lower arcs of a swallowtail this needs the first and the third map to miss
disjoint pairs of sheets, which the three conditions, as stated here, do not give. The sheet sets are
assumed finite. -/
theorem card_upper (L : LocalSheetData) (hfin : ∀ r, Finite (L.Sheets r)) (w : L.Wall)
    (hdisj : ∀ {S S'' : Type} (v : SwallowtailSheetData S S''), L = .swallowtail v →
      Disjoint (range v.c₀₁.i₀)ᶜ (range v.c₁₂.i₁)ᶜ) :
    Nat.card (L.Sheets (L.upper w)) = Nat.card (L.Sheets (L.lower w)) + 2 := by
  rcases L with ⟨F⟩ | ⟨c, T, hT⟩ | ⟨v⟩
  · obtain ⟨k, b, hb⟩ := w
    change Nat.card (F.Region fun j => b j || decide (j = k)) = Nat.card (F.Region b) + 2
    rw [F.card_region, F.card_region, card_set_bit b k hb, mul_add]
    omega
  · rename_i S S'' n
    have : Finite (S ⊕ Σ k : {k // (fun _ : Fin n => false) k = true}, T k) :=
      hfin (false, fun _ => false)
    have : Finite (S'' ⊕ Σ k : {k // (fun _ : Fin n => false) k = true}, T k) :=
      hfin (true, fun _ => false)
    have : Finite S := Finite.sum_left (Σ k : {k // (fun _ : Fin n => false) k = true}, T k)
    have : Finite S'' := Finite.sum_left (Σ k : {k // (fun _ : Fin n => false) k = true}, T k)
    rcases w with ⟨j, b⟩ | ⟨k, ⟨o, b⟩, hb⟩
    · change Nat.card (S'' ⊕ Σ k : {k // b k = true}, T k) =
        Nat.card (S ⊕ Σ k : {k // b k = true}, T k) + 2
      rw [card_sum_pairs hT, card_sum_pairs hT, c.card_eq_add_two]
      omega
    · change Nat.card (cond o S'' S ⊕ Σ j : {j // (b j || decide (j = k)) = true}, T j) =
        Nat.card (cond o S'' S ⊕ Σ j : {j // b j = true}, T j) + 2
      have : Finite (cond o S'' S) := by cases o <;> assumption
      rw [card_sum_pairs hT, card_sum_pairs hT, card_set_bit b k hb, mul_add]
      omega
  · rename_i S S''
    have : Finite S := hfin (0 : Fin 3)
    have : Finite S'' := hfin (2 : Fin 3)
    rcases w with j | j
    · change Nat.card S'' = Nat.card S + 2
      exact v.c₀₁.card_eq_add_two
    · change Nat.card S = Nat.card v.Middle + 2
      have h₁ := v.card_eq_card_middle_add_four (hdisj v rfl)
      have h₂ := v.c₀₁.card_eq_add_two
      omega

/-- The three upper arcs of a swallowtail carry three different inclusions, and the two cusp
branches two different ones. -/
theorem incl_branches_ne {S S'' R R'' : Type} (c : CuspSheetData S S'')
    (w : SwallowtailSheetData R R'') (T : Fin 0 → Type) (hT : ∀ k, Nat.card (T k) = 2) :
    (∃ s, (cusp c T hT).incl (.inl (0, fun _ => false)) (.inl s) ≠
        (cusp c T hT).incl (.inl (1, fun _ => false)) (.inl s)) ∧
      (∃ s, (swallowtail w).incl (.inl 0) s ≠ (swallowtail w).incl (.inl 1) s) ∧
      ∃ s, (swallowtail w).incl (.inl 0) s ≠ (swallowtail w).incl (.inl 2) s := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨s, hs⟩ := Function.ne_iff.1 c.i₀_ne_i₁
    exact ⟨s, fun h => hs (Sum.inl.inj h)⟩
  · obtain ⟨s, hs⟩ := Function.ne_iff.1 w.c₀₁.i₀_ne_i₁
    exact ⟨s, hs⟩
  · obtain ⟨s, hs⟩ := Function.ne_iff.1 w.i₀_ne_i₂
    exact ⟨s, hs⟩

/-- The inclusion of a wall is read between the regions below and above it, and no other map of
those sheet sets is. -/
theorem isInclAt_iff (L : LocalSheetData) (w : L.Wall)
    (e : L.Sheets (L.lower w) → L.Sheets (L.upper w)) : L.IsInclAt w e ↔ e = L.incl w := by
  constructor
  · rintro ⟨_, _, h⟩
    funext s
    simpa using h s
  · rintro rfl
    exact ⟨rfl, rfl, fun _ => rfl⟩

/-- On the swallowtail data with disjoint missed pairs the regions have `2`, `0` and `4` sheets. -/
theorem card_sheets_disjointPairs :
    Nat.card ((swallowtail SwallowtailSheetData.disjointPairs).Sheets (0 : Fin 3)) = 2 ∧
      Nat.card ((swallowtail SwallowtailSheetData.disjointPairs).Sheets (1 : Fin 3)) = 0 ∧
      Nat.card ((swallowtail SwallowtailSheetData.disjointPairs).Sheets (2 : Fin 3)) = 4 := by
  refine ⟨?_, ?_, ?_⟩
  · change Nat.card (Fin 2) = 2
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  · change Nat.card ↥(range ![(0 : Fin 4), 1] ∩ range ![(2 : Fin 4), 3]) = 0
    rw [Nat.card_coe_set_eq, ncard_eq_toFinset_card']
    decide
  · change Nat.card (Fin 4) = 4
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]

end GenericMap.LocalSheetDataSanity

namespace GenericMap.SheetDataExamples

open Set Function LocalSheetData

/-- The graphic of the fold is the segment, of the square without folds the empty set, and of the
lips the closed curve through the two cusps. -/
theorem locus_examples :
    FoldLine.graphic.locus = FoldLine.line ∧ SwapCharts.graphic.locus = ∅ ∧
      LipsGraphic.lips.locus = {y | y 0 ^ 2 = (1 - y 1 ^ 2) ^ 3} :=
  ⟨FoldLine.graphic_locus, SwapCharts.graphic_locus, LipsGraphic.lips_locus⟩

/-- The points and the cusps of the lips belong to its graphic, and the origin does not. -/
theorem locus_lips_points :
    ![0, 1] ∈ LipsGraphic.lips.locus ∧ ![1, 0] ∈ LipsGraphic.lips.locus ∧
      ![0, 0] ∉ LipsGraphic.lips.locus := by
  rw [LipsGraphic.lips_locus]
  refine ⟨?_, ?_, ?_⟩ <;> simp [LipsGraphic.lipsLocus]

/-- The square is a fold chart of the fold, its left quarter is non-singular, and so is the square
without folds; the upper half plane, with one of the two cusps, is a cusp chart of the lips and the
origin alone is non-singular. -/
theorem kindIn_examples :
    FoldLine.graphic.kindIn (Icc 0 1) = .folds 1 ∧
      FoldLine.graphic.kindIn {q | q 0 < 1 / 4} = .folds 0 ∧
      SwapCharts.graphic.kindIn univ = .folds 0 ∧
      LipsGraphic.lips.kindIn {q | 0 < q 1} = .cusp 0 ∧
      LipsGraphic.lips.kindIn {![0, 0]} = .folds 0 := by
  classical
  refine ⟨FoldLine.graphic_kindIn, ?_, SwapCharts.graphic_kindIn _, ?_, ?_⟩
  · unfold Graphic2D.kindIn
    rw [if_neg, if_neg, if_neg]
    · rintro ⟨q, hq, hl⟩
      rw [FoldLine.graphic_locus] at hl
      have h1 : q 0 < 1 / 4 := hq
      have h2 : q 0 = 1 / 2 := hl.1
      linarith
    · rintro ⟨c, c', h, -⟩
      exact h (Subsingleton.elim (α := Unit) c c')
    · simp [FoldLine.graphic]
  · unfold Graphic2D.kindIn
    rw [if_pos]
    exact ⟨![0, 1], show (0 : ℝ) < 1 from one_pos,
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  · have h0 : ![0, 0] ∉ LipsGraphic.lips.locus := locus_lips_points.2.2
    unfold Graphic2D.kindIn
    rw [if_neg, if_neg, if_neg]
    · rintro ⟨q, rfl, hl⟩
      exact h0 hl
    · rintro ⟨c, c', -, q, rfl, hc, -⟩
      exact h0 (Or.inl (Or.inl (mem_iUnion.2 ⟨c, hc⟩)))
    · rintro ⟨q, rfl, hc⟩
      exact h0 (Or.inr hc)

/-- Two fold curves meeting in a set without cusps make it a crossing chart. -/
theorem kindIn_crossing {X : Set (Fin 2 → ℝ)} (G : Graphic2D X) {V : Set (Fin 2 → ℝ)}
    (hcusp : Disjoint V ↑G.cusp) {c c' : G.Curve} (hc : c ≠ c') {q : Fin 2 → ℝ} (hV : q ∈ V)
    (h : q ∈ G.curve c) (h' : q ∈ G.curve c') : G.kindIn V = .folds 2 := by
  classical
  unfold Graphic2D.kindIn
  rw [if_neg, if_pos ⟨c, c', hc, q, hV, h, h'⟩]
  rintro ⟨y, hy, hy'⟩
  exact disjoint_left.1 hcusp hy hy'

/-- A set holding a cusp inversion or a cusp flip point of a graphic in `ℝ² × I` is no chart of
folds alone. -/
theorem kindIn_cusp_points {X : Set (Fin 2 → ℝ)} (G : Graphic3D X) {V : Set (Fin 3 → ℝ)}
    (p : G.point) (hV : p.1 ∈ V) (hp : (G.pointLabel p).1 = 1 ∨ (G.pointLabel p).1 = 2) (n : ℕ) :
    G.kindIn V ≠ .folds n := by
  classical
  unfold Graphic3D.kindIn
  intro h
  rw [if_pos (show (∃ a, (G.arcLabel a).isRight ∧ (V ∩ G.arc a).Nonempty) ∨
    ∃ q : G.point, q.1 ∈ V ∧ ((G.pointLabel q).1 = 1 ∨ (G.pointLabel q).1 = 2) from
      Or.inr ⟨p, hV, hp⟩)] at h
  split_ifs at h

/-- Every set has one of the types of Table 1.10. -/
theorem exists_model2D {X : Set (Fin 2 → ℝ)} (G : Graphic2D X) (V : Set (Fin 2 → ℝ)) :
    ∃ Fs, (G.kindIn V).Model2D Fs := by
  unfold Graphic2D.kindIn
  split_ifs
  exacts [⟨_, 1, rfl⟩, ⟨_, 1, 1, rfl⟩, ⟨_, Or.inl ⟨1, rfl⟩⟩, ⟨[], rfl⟩]

/-- The fold over the zero function is the fold normal form; the fold over `g = y₁` of index `ε`
sends the point `(-2, 3, 0)` to `(4ε + 3, 3, 0)`. -/
theorem foldOver_zero (ε : ℤˣ) :
    foldOver ε (fun _ _ => 0) = SingularityType.fold.normalForm ε ∧
      foldOver ε (fun u _ => u) ![-2, 3, 0] = ![((ε : ℤ) : ℝ) * 4 + 3, 3, 0] := by
  refine ⟨funext fun x => ?_, ?_⟩
  · rw [FoldLine.normalForm_fold]
    simp [foldOver, FoldLine.foldF]
  · ext k
    fin_cases k <;> simp [foldOver]
    norm_num

/-- The two halves of the square are different components off the segment, and the inclusion
into the square sends them to its one component. -/
theorem componentsIncl_halves :
    (ConnectedComponents.mk (FoldLine.base false) ≠ ConnectedComponents.mk (FoldLine.base true)) ∧
      componentsIncl (sdiff_subset : Icc (0 : Fin 2 → ℝ) 1 \ FoldLine.graphic.locus ⊆ Icc 0 1)
          (.mk (FoldLine.base false)) =
        componentsIncl sdiff_subset (.mk (FoldLine.base true)) := by
  refine ⟨fun h => ?_, ?_⟩
  · have h' := congrArg FoldLine.sideEquiv h
    rw [FoldLine.sideEquiv_mk, FoldLine.sideEquiv_mk,
      FoldLine.side_eq_of_mem_half (FoldLine.base_mem_half false),
      FoldLine.side_eq_of_mem_half (FoldLine.base_mem_half true)] at h'
    exact Bool.false_ne_true (congrFun h' 0)
  · exact FoldLine.mk_eq_mk_of_mem (convex_Icc 0 1).isPreconnected subset_rfl
      (FoldLine.base false).2.1 (FoldLine.base true).2.1

/-- The map of components of an inclusion carries the component of a point to that of the same
point, and is compatible with composition. -/
theorem componentsIncl_comp {X : Type} [TopologicalSpace X] {r s t : Set X} (h : r ⊆ s)
    (h' : s ⊆ t) (C : ConnectedComponents r) :
    componentsIncl h' (componentsIncl h C) = componentsIncl (h.trans h') C ∧
      ∀ x : r, componentsIncl h (.mk x) = .mk ⟨x, h x.2⟩ := by
  refine ⟨?_, fun x => rfl⟩
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe C
  rfl

/-- A cusp has two branch walls, one for each of its fold arcs. -/
theorem card_branchWalls_cusp {S S'' : Type} (c : CuspSheetData S S'') (T₀ : Fin 0 → Type)
    (h₀ : ∀ k, Nat.card (T₀ k) = 2) :
    Nat.card {x // (cusp c T₀ h₀).IsBranchWall x} = 2 := by
  have e : {x // (cusp c T₀ h₀).IsBranchWall x} ≃ Fin 2 :=
    { toFun := fun x => match x with
        | ⟨.inl j, _⟩ => j.1
        | ⟨.inr k, _⟩ => k.1.elim0
      invFun := fun j => ⟨.inl (j, Fin.elim0), trivial⟩
      left_inv := fun x => by
        rcases x with ⟨⟨j, b⟩ | ⟨k, -⟩, hx⟩
        · obtain rfl : b = Fin.elim0 := funext fun k => k.elim0
          rfl
        · exact k.elim0
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Folds have no branch wall and a swallowtail has five. -/
theorem card_branchWalls_others {R R'' : Type} (w : SwallowtailSheetData R R'')
    (F : FoldsSheetData 2) :
    Nat.card {x // (folds F).IsBranchWall x} = 0 ∧
      Nat.card {x // (swallowtail w).IsBranchWall x} = 5 := by
  refine ⟨?_, ?_⟩
  · have : IsEmpty {x // (folds F).IsBranchWall x} := ⟨fun x => x.2⟩
    exact Nat.card_of_isEmpty
  · rw [Nat.card_congr
      (Equiv.subtypeUnivEquiv (p := (swallowtail w).IsBranchWall) fun _ => trivial)]
    change Nat.card (Fin 3 ⊕ Fin 2) = 5
    rw [Nat.card_eq_fintype_card]; rfl

/-- Over a chart of `n` crossing folds sheet data consist of a set and `n` pairs. -/
theorem exists_folds {X : Type} [TopologicalSpace X] {Ψ : Set X} {κ : Set X → LocalKind} {ι : Type}
    {U : ι → Set X} (D : SheetData Ψ κ U) (i : ι) (n : ℕ) (hn : κ (U i) = .folds n) :
    ∃ F : FoldsSheetData n, D.loc i = .folds F := by
  have h := D.kind_loc i
  rw [hn] at h
  generalize D.loc i = L at h ⊢
  rcases L with ⟨F⟩ | ⟨c, T, hT⟩ | ⟨w⟩
  · obtain rfl := LocalKind.folds.inj h
    exact ⟨F, rfl⟩
  · exact nomatch h
  · exact nomatch h

/-- The two sides of a fold arc lie in different regions. -/
theorem sides_ne {m : ℕ} {Ψ : Set (Fin (m + 1) → ℝ)} {κ : Set (Fin (m + 1) → ℝ) → LocalKind}
    {ι : Type} {U : ι → Set (Fin (m + 1) → ℝ)} {S : SheetData Ψ κ U} {α : Type}
    {Φ : α → Set (Fin (m + 1) → ℝ)} {idx : α → ℤˣ} (A : S.ArcData Φ idx) (i : ι) (a : α)
    (p : Fin (m + 1) → ℝ) (hp : p ∈ U i ∩ Φ a) (C : ConnectedComponents ↥(U i \ Ψ))
    (hC : IsSideAt C p (-idx a)) :
    S.region i C ≠ (S.loc i).upper (A.wall i a (.mk ⟨p, hp⟩)) := by
  rw [A.lower_side i a p hp C hC]
  generalize A.wall i a (.mk ⟨p, hp⟩) = w
  generalize S.loc i = L at w ⊢
  intro h
  rcases L with ⟨F⟩ | ⟨c, T, hT⟩ | ⟨v⟩
  · obtain ⟨k, b, hb⟩ := w
    have h' : b k = (b k || decide (k = k)) := congrFun h k
    simp [hb] at h'
  · rcases w with ⟨j, b⟩ | ⟨k, ⟨o, b⟩, hb⟩
    · exact Bool.false_ne_true (congrArg Prod.fst h)
    · have h' : b k = (b k || decide (k = k)) := congrFun (congrArg Prod.snd h) k
      have hb' : b k = false := hb
      simp [hb'] at h'
  · rcases w with j | j
    · exact absurd h (show (0 : Fin 3) ≠ 2 by decide)
    · exact absurd h (show (1 : Fin 3) ≠ 0 by decide)

/-- The fold with three sheets over the left half has five over the right half, and arc data
whose sides are the two halves. -/
theorem foldLine_sheets :
    Nat.card ((FoldLine.sheetData (Fin 3)).loc () |>.Sheets
        ((FoldLine.sheetData (Fin 3)).region () (.mk (FoldLine.base false)))) = 3 ∧
      Nat.card ((FoldLine.sheetData (Fin 3)).loc () |>.Sheets
        ((FoldLine.sheetData (Fin 3)).region () (.mk (FoldLine.base true)))) = 5 ∧
      Nonempty ((FoldLine.sheetData (Fin 3)).ArcData FoldLine.graphic.smoothFold
        FoldLine.graphic.foldIndex) := by
  have h : ∀ b, (FoldLine.sheetData (Fin 3)).region () (.mk (FoldLine.base b)) = fun _ => b :=
    fun b => (FoldLine.sideEquiv_mk _).trans
      (funext fun _ => FoldLine.side_eq_of_mem_half (FoldLine.base_mem_half b))
  refine ⟨?_, ?_, ⟨FoldLine.arcData _⟩⟩
  · rw [h]
    change Nat.card ((FoldLine.foldSheets (Fin 3)).Region fun _ => false) = 3
    rw [FoldsSheetData.card_region]
    simp [FoldLine.foldSheets]
  · rw [h]
    change Nat.card ((FoldLine.foldSheets (Fin 3)).Region fun _ => true) = 5
    rw [FoldsSheetData.card_region]
    simp [FoldLine.foldSheets]

/-- Sheet data of planar graphics exist: the fold with any finite set of sheets, and the square
taken twice. -/
theorem sheetData2D_examples (S : Type) [Finite S] :
    Nonempty (SheetData2D FoldLine.graphic fun _ : Unit => Icc (0 : Fin 2 → ℝ) 1) ∧
      Nonempty (SheetData2D SwapCharts.graphic fun _ : Bool => Icc (0 : Fin 2 → ℝ) 1) :=
  ⟨⟨FoldLine.sheetData2D S⟩, ⟨SwapCharts.sheetData2D⟩⟩

/-- In the overlap of the two charts the gluing exchanges the two sheets, and each chart is glued
to itself by the identity. -/
theorem swapCharts_glue (c c') (b : Bool) :
    SwapCharts.sheetData2D.glue false true c (.inl b) = .inl (!b) ∧
      SwapCharts.sheetData2D.glue false false c' (.inl b) = .inl b :=
  ⟨rfl, rfl⟩

/-- Sheet data of a graphic in the whole plane have an open cover of the plane, so that the plane
and a closed half plane are no cover of sheet data. -/
theorem isOpen_cover {G : Graphic2D univ} {ι : Type} {U : ι → Set (Fin 2 → ℝ)}
    (D : SheetData2D G U) (i : ι) : IsOpen (U i) := by
  obtain ⟨V, hV, hU⟩ := D.isOpen i
  rw [hU, inter_univ]
  exact hV

/-- Cusp gluing data carry the pairs missed by the two maps to the pairs missed by the two maps,
and so the sheet common to the two pairs to the common sheet. -/
theorem cuspGluingData_pairs {S S'' R R'' : Type} {c : CuspSheetData S S''}
    {c' : CuspSheetData R R''} (g : CuspGluingData c c') :
    g.f'' '' (range c.i₀)ᶜ = (range c'.i₀)ᶜ ∧ g.f'' '' (range c.i₁)ᶜ = (range c'.i₁)ᶜ := by
  have key : ∀ (i : S → S'') (j : R → R''), (∀ s, g.f'' (i s) = j (g.f s)) →
      g.f'' '' (range i)ᶜ = (range j)ᶜ := fun i j h => by
    rw [image_compl_eq g.f''.bijective, ← range_comp, show g.f'' ∘ i = j ∘ g.f from funext h,
      g.f.surjective.range_comp]
  exact ⟨key _ _ g.comm₀, key _ _ g.comm₁⟩

/-- The fold map of the square with fold value `x = 1/2`: `q ↦ ((q₀ - 1/2)² + 1/2, q₁)`. -/
noncomputable def foldMap (q : Fin 2 → ℝ) : Fin 2 → ℝ := ![(q 0 - 1 / 2) ^ 2 + 1 / 2, q 1]

/-- The preimage of the left half of the square under the fold map is empty. -/
theorem preimage_half_false : foldMap ⁻¹' FoldLine.half false = ∅ := by
  refine eq_empty_of_forall_notMem fun q hq => ?_
  have h : (q 0 - 1 / 2) ^ 2 + 1 / 2 < 1 / 2 := hq.2
  linarith [sq_nonneg (q 0 - 1 / 2)]

/-- On which side of `1/2` a point over the right half lies. -/
noncomputable def foldSign (q : ↥(foldMap ⁻¹' FoldLine.half true)) : Bool := decide (1 / 2 < q.1 0)

theorem foldMap_coord_ne (q : ↥(foldMap ⁻¹' FoldLine.half true)) : q.1 0 ≠ 1 / 2 := fun h => by
  have h' : 1 / 2 < (q.1 0 - 1 / 2) ^ 2 + 1 / 2 := q.2.2
  rw [h] at h'
  norm_num at h'

/-- The two lifts of the centre `(3/4, 1/2)` of the right half. -/
noncomputable def foldLift (b : Bool) : ↥(foldMap ⁻¹' FoldLine.half true) :=
  ⟨FoldLine.point (if b then 1 else 0), by
    have e : foldMap (FoldLine.point (if b then 1 else 0)) = (FoldLine.base true).1 := by
      cases b <;> ext k <;> fin_cases k <;> norm_num [foldMap, FoldLine.point, FoldLine.base]
    show foldMap _ ∈ FoldLine.half true
    rw [e]
    exact FoldLine.base_mem_half true⟩

/-- The preimage of the right half under the fold map has two components, one on either side of
`q₀ = 1/2`, each carried onto that half. -/
noncomputable def foldComponents :
    ConnectedComponents ↥(foldMap ⁻¹' FoldLine.half true) ≃ Bool where
  toFun C :=
    have hc : Continuous foldSign := by
      have hq : Continuous fun q : ↥(foldMap ⁻¹' FoldLine.half true) => q.1 0 :=
        (continuous_apply 0).comp continuous_subtype_val
      refine (continuous_bool_rng true).2 ⟨?_, ?_⟩
      · have h : foldSign ⁻¹' {true} = {q | 1 / 2 ≤ q.1 0} := by
          ext q
          simp only [foldSign, mem_preimage, mem_singleton_iff, decide_eq_true_eq, mem_ofPred_eq]
          exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (foldMap_coord_ne q).symm⟩
        rw [h]
        exact isClosed_le continuous_const hq
      · have h : foldSign ⁻¹' {true} = {q | 1 / 2 < q.1 0} := by
          ext q
          simp [foldSign]
        rw [h]
        exact isOpen_lt continuous_const hq
    hc.connectedComponentsLift C
  invFun b := .mk (foldLift b)
  left_inv C := by
    obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe C
    show ConnectedComponents.mk (foldLift (foldSign q)) = ConnectedComponents.mk q
    have key : ∀ r : ↥(foldMap ⁻¹' FoldLine.half true),
        r.1 1 ∈ Icc (0 : ℝ) 1 ∧ (r.1 0 - 1 / 2) ^ 2 ≤ 1 / 2 := fun r =>
      ⟨⟨r.2.1.1 1, r.2.1.2 1⟩, by
        have h : (r.1 0 - 1 / 2) ^ 2 + 1 / 2 ≤ 1 := r.2.1.2 0
        linarith⟩
    rw [ConnectedComponents.coe_eq_coe']
    have hseg : segment ℝ q.1 (foldLift (foldSign q)).1 ⊆ foldMap ⁻¹' FoldLine.half true := by
      rintro x ⟨a, b, ha, hb, hab, rfl⟩
      obtain ⟨⟨h1, h1'⟩, h2⟩ := key q
      obtain ⟨⟨g1, g1'⟩, g2⟩ := key (foldLift (foldSign q))
      set l := (foldLift (foldSign q)).1 with hl
      have x0 : (a • q.1 + b • l) 0 = a * q.1 0 + b * l 0 := rfl
      have x1 : (a • q.1 + b • l) 1 = a * q.1 1 + b * l 1 := rfl
      have hpos : 0 < (a * (q.1 0 - 1 / 2) + b * (l 0 - 1 / 2)) ^ 2 := by
        refine pow_two_pos_of_ne_zero fun h0 => ?_
        rcases lt_or_gt_of_ne (foldMap_coord_ne q) with hlt | hgt
        · have hd : foldSign q = false := decide_eq_false (not_lt.2 hlt.le)
          have hl0 : l 0 = 0 := by
            rw [hl, hd]
            simp [foldLift, FoldLine.point]
          rw [hl0] at h0
          nlinarith
        · have hd : foldSign q = true := decide_eq_true hgt
          have hl0 : l 0 = 1 := by
            rw [hl, hd]
            simp [foldLift, FoldLine.point]
          rw [hl0] at h0
          nlinarith
      have hle : (a * (q.1 0 - 1 / 2) + b * (l 0 - 1 / 2)) ^ 2 ≤ 1 / 2 := by
        have e : a * (q.1 0 - 1 / 2) ^ 2 + b * (l 0 - 1 / 2) ^ 2 -
            (a * (q.1 0 - 1 / 2) + b * (l 0 - 1 / 2)) ^ 2 =
              a * b * ((q.1 0 - 1 / 2) - (l 0 - 1 / 2)) ^ 2 := by
          obtain rfl : b = 1 - a := by linarith
          ring
        nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg ((q.1 0 - 1 / 2) - (l 0 - 1 / 2)))]
      have e0 : (a • q.1 + b • l) 0 - 1 / 2 = a * (q.1 0 - 1 / 2) + b * (l 0 - 1 / 2) := by
        rw [x0]
        obtain rfl : b = 1 - a := by linarith
        ring
      refine ⟨⟨fun k => ?_, fun k => ?_⟩, ?_⟩
      · fin_cases k
        · show (0 : ℝ) ≤ ((a • q.1 + b • l) 0 - 1 / 2) ^ 2 + 1 / 2
          positivity
        · show (0 : ℝ) ≤ (a • q.1 + b • l) 1
          rw [x1]
          positivity
      · fin_cases k
        · show ((a • q.1 + b • l) 0 - 1 / 2) ^ 2 + 1 / 2 ≤ 1
          rw [e0]
          linarith
        · show (a • q.1 + b • l) 1 ≤ 1
          rw [x1]
          nlinarith
      · show 1 / 2 < ((a • q.1 + b • l) 0 - 1 / 2) ^ 2 + 1 / 2
        rw [e0]
        linarith
    have hpre : IsPreconnected (Subtype.val ⁻¹' segment ℝ q.1 (foldLift (foldSign q)).1 :
        Set ↥(foldMap ⁻¹' FoldLine.half true)) := by
      refine (Topology.IsInducing.subtypeVal.isPreconnected_image).1 ?_
      rw [Subtype.image_preimage_coe, inter_eq_right.2 hseg]
      exact (convex_segment _ _).isPreconnected
    exact hpre.subset_connectedComponent (left_mem_segment ℝ q.1 _) (right_mem_segment ℝ q.1 _)
  right_inv b := by
    show foldSign (foldLift b) = b
    cases b <;> norm_num [foldSign, foldLift, FoldLine.point]

/-- The sheet data induced by the fold map: over each half of the square its preimage has as many
components as the sheet data of the fold with no sheet on the left, none and two. -/
theorem foldMap_sheets :
    ∀ b, Nat.card (ConnectedComponents ↥(foldMap ⁻¹' FoldLine.half b)) =
      Nat.card ((FoldLine.sheetData Empty).loc () |>.Sheets
        ((FoldLine.sheetData Empty).region () (.mk (FoldLine.base b)))) := by
  intro b
  have h : (FoldLine.sheetData Empty).region () (.mk (FoldLine.base b)) = fun _ => b :=
    (FoldLine.sideEquiv_mk _).trans
      (funext fun _ => FoldLine.side_eq_of_mem_half (FoldLine.base_mem_half b))
  rw [h]
  change _ = Nat.card ((FoldLine.foldSheets Empty).Region fun _ => b)
  rw [FoldsSheetData.card_region]
  cases b
  · rw [preimage_half_false]
    have : IsEmpty (ConnectedComponents ↥(∅ : Set (Fin 2 → ℝ))) :=
      ⟨fun C => by obtain ⟨x, -⟩ := ConnectedComponents.surjective_coe C; exact x.2⟩
    rw [Nat.card_of_isEmpty]
    simp [FoldLine.foldSheets]
  · rw [Nat.card_congr foldComponents]
    simp [FoldLine.foldSheets]

end GenericMap.SheetDataExamples

namespace GenericMap.SheetDataExamples

open Set Filter
open scoped Manifold ContDiff Topology

/-- The one point of the plane at the origin. -/
def onePoint : Set (Fin 2 → ℝ) := {0}

theorem mem_axis {y : Fin 3 → ℝ} (hy : y ∈ prism onePoint univ) : y 0 = 0 ∧ y 1 = 0 :=
  ⟨by simpa using congrFun (show (![y 0, y 1] : Fin 2 → ℝ) = 0 from hy.1) 0,
    by simpa using congrFun (show (![y 0, y 1] : Fin 2 → ℝ) = 0 from hy.1) 1⟩

theorem isFlagChartAt_id' (b : Fin 3 → ℝ) : IsFlagChartAt id b :=
  { contDiffOn := ⟨univ, univ_mem, contDiffOn_id⟩
    hasFDerivAt := ⟨ContinuousLinearEquiv.refl ℝ _, hasFDerivAt_id b⟩
    comp_two := fun _ _ h => h
    comp_one := fun _ _ h _ => h
    pos := fun i => by rw [fderiv_id]; simp }

theorem fderiv_of_line {F : (Fin 3 → ℝ) → Fin 3 → ℝ} {a u w : Fin 3 → ℝ}
    (hF : DifferentiableAt ℝ F a) (h : HasDerivAt (fun t : ℝ => F (a + t • u)) w 0) :
    fderiv ℝ F a u = w := by
  have hl : HasDerivAt (fun t : ℝ => a + t • u) u 0 := by
    simpa using HasDerivAt.const_add a (HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) u)
  have hF' : HasFDerivAt F (fderiv ℝ F a) ((fun t : ℝ => a + t • u) 0) := by
    simpa using hF.hasFDerivAt
  exact (hF'.comp_hasDerivAt (0 : ℝ) hl).unique h

theorem hasDerivAt_coord (a u : Fin 3 → ℝ) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => a i + t * u i) (u i) 0 := by
  simpa using HasDerivAt.const_add (a i) (HasDerivAt.mul_const (hasDerivAt_id (0 : ℝ)) (u i))

/-- The 2D Morse normal form with both signs positive. -/
def morseForm (x : Fin 3 → ℝ) : Fin 3 → ℝ := ![x 0, x 0 ^ 2 + x 1 ^ 2, x 2]

theorem differentiable_morseForm : Differentiable ℝ morseForm := by
  intro x
  rw [differentiableAt_pi]
  intro i
  fin_cases i
  · show DifferentiableAt ℝ (fun x : Fin 3 → ℝ => x 0) x
    fun_prop
  · show DifferentiableAt ℝ (fun x : Fin 3 → ℝ => x 0 ^ 2 + x 1 ^ 2) x
    fun_prop
  · show DifferentiableAt ℝ (fun x : Fin 3 → ℝ => x 2) x
    fun_prop

theorem fderiv_morseForm (a u : Fin 3 → ℝ) :
    fderiv ℝ morseForm a u = ![u 0, 2 * a 0 * u 0 + 2 * a 1 * u 1, u 2] := by
  refine fderiv_of_line (differentiable_morseForm a) ?_
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · exact hasDerivAt_coord a u 0
  · show HasDerivAt (fun t : ℝ => (a 0 + t * u 0) ^ 2 + (a 1 + t * u 1) ^ 2) _ 0
    refine HasDerivAt.congr_deriv (((hasDerivAt_coord a u 0).fun_pow 2).add
      ((hasDerivAt_coord a u 1).fun_pow 2)) ?_
    simp
  · exact hasDerivAt_coord a u 2

theorem axis_mem_graphic_morse {y : Fin 3 → ℝ} (hy : y ∈ prism onePoint univ) :
    y ∈ Manifold.graphic 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) morseForm := by
  obtain ⟨h0, h1⟩ := mem_axis hy
  simp only [Manifold.graphic, Manifold.criticalSet, mfderiv_eq_fderiv, mem_image, mem_ofPred_eq]
  refine ⟨![0, 0, y 2], fun h => ?_, ?_⟩
  · obtain ⟨u, hu⟩ := h ![0, 1, 0]
    have hu := (fderiv_morseForm ![0, 0, y 2] u).symm.trans hu
    simpa using congrFun hu 1
  · ext i
    fin_cases i <;> simp [morseForm, h0, h1]

theorem axis_notMem_foldGraphic_morse {y : Fin 3 → ℝ} (hy : y ∈ prism onePoint univ) (ε : ℤˣ) :
    y ∉ foldGraphic morseForm ε := by
  obtain ⟨h0, h1⟩ := mem_axis hy
  rintro ⟨a, ha, e⟩
  have e0 : a 0 = 0 := by simpa [morseForm, h0] using congrFun e 0
  have e1 : a 0 ^ 2 + a 1 ^ 2 = 0 := by simpa [morseForm, h1] using congrFun e 1
  rw [e0] at e1
  have e2 : a 1 = 0 := by simpa using e1
  obtain ⟨u, hu, -⟩ := ha.2.1 ![0, 1, 0]
  rw [fderiv_morseForm] at hu
  simp [e0, e2] at hu

/-- The graphic over one point of the plane whose only part is a 2D Morse point. -/
def morsePointGraphic : Graphic2D onePoint where
  Curve := Empty
  curve := fun c => c.elim
  foldIndex := fun c => c.elim
  morse := {0}
  morseIndex := fun _ => ((1, 1) : ℤˣ × ℤˣ)
  cusp := ∅
  cuspIndex := fun p => (Finset.notMem_empty _ p.2).elim
  subset := by simp [onePoint]
  isPreconnected := fun c => c.elim
  isLocalGraph := fun c => c.elim
  closure_subset := fun c => c.elim
  disjoint := fun c => c.elim
  disjoint_morse_cusp := by simp
  transverse := fun c => c.elim
  no_triple := fun c => (c 0).elim
  morse_model := fun p => by
    have hp : p.1 = 0 := Finset.mem_singleton.1 p.2
    have hF : SingularityType.morse2D.normalForm ((1, 1) : ℤˣ × ℤˣ) = morseForm := by
      funext x
      ext i
      fin_cases i <;> simp [morseForm]
    show IsLocalModelAt _ _ _ _ (SingularityType.morse2D.normalForm ((1, 1) : ℤˣ × ℤˣ))
    rw [hF]
    refine ⟨id, isFlagChartAt_id' _, ?_, univ, univ_mem, ?_, fun ε => ?_⟩
    · rw [hp]; ext i; fin_cases i <;> simp
    · ext y
      simp only [mem_inter_iff, mem_univ, and_true, mem_preimage, id]
      refine and_congr_left fun hy => iff_of_true ?_ (axis_mem_graphic_morse hy)
      refine ⟨?_, trivial⟩
      rw [show ![y 0, y 1] = 0 from hy.1]
      simp
    · ext y
      simp only [mem_inter_iff, mem_univ, and_true, mem_preimage, id]
      refine and_congr_left fun hy => iff_of_false ?_ (axis_notMem_foldGraphic_morse hy ε)
      rintro ⟨h, -⟩
      simp at h
  cusp_model := fun p => (Finset.notMem_empty _ p.2).elim

/-- The cusp normal form with positive sign. -/
def cuspForm (x : Fin 3 → ℝ) : Fin 3 → ℝ := ![x 0 ^ 3 + x 0 * x 1, x 1, x 2]

theorem differentiable_cuspForm : Differentiable ℝ cuspForm := by
  intro x
  rw [differentiableAt_pi]
  intro i
  fin_cases i
  · show DifferentiableAt ℝ (fun x : Fin 3 → ℝ => x 0 ^ 3 + x 0 * x 1) x
    fun_prop
  · show DifferentiableAt ℝ (fun x : Fin 3 → ℝ => x 1) x
    fun_prop
  · show DifferentiableAt ℝ (fun x : Fin 3 → ℝ => x 2) x
    fun_prop

theorem fderiv_cuspForm (a u : Fin 3 → ℝ) :
    fderiv ℝ cuspForm a u = ![(3 * a 0 ^ 2 + a 1) * u 0 + a 0 * u 1, u 1, u 2] := by
  refine fderiv_of_line (differentiable_cuspForm a) ?_
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · show HasDerivAt (fun t : ℝ => (a 0 + t * u 0) ^ 3 + (a 0 + t * u 0) * (a 1 + t * u 1)) _ 0
    refine HasDerivAt.congr_deriv (((hasDerivAt_coord a u 0).fun_pow 3).add
      ((hasDerivAt_coord a u 0).mul (hasDerivAt_coord a u 1))) ?_
    simp
    ring
  · exact hasDerivAt_coord a u 1
  · exact hasDerivAt_coord a u 2

theorem axis_mem_graphic_cusp {y : Fin 3 → ℝ} (hy : y ∈ prism onePoint univ) :
    y ∈ Manifold.graphic 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) cuspForm := by
  obtain ⟨h0, h1⟩ := mem_axis hy
  simp only [Manifold.graphic, Manifold.criticalSet, mfderiv_eq_fderiv, mem_image, mem_ofPred_eq]
  refine ⟨![0, 0, y 2], fun h => ?_, ?_⟩
  · obtain ⟨u, hu⟩ := h ![1, 0, 0]
    have hu := (fderiv_cuspForm ![0, 0, y 2] u).symm.trans hu
    simpa using congrFun hu 0
  · ext i
    fin_cases i <;> simp [cuspForm, h0, h1]

theorem axis_notMem_foldGraphic_cusp {y : Fin 3 → ℝ} (hy : y ∈ prism onePoint univ) (ε : ℤˣ) :
    y ∉ foldGraphic cuspForm ε := by
  obtain ⟨h0, h1⟩ := mem_axis hy
  rintro ⟨a, ha, e⟩
  have e1 : a 1 = 0 := by simpa [cuspForm, h1] using congrFun e 1
  have e0 : a 0 ^ 3 + a 0 * a 1 = 0 := by simpa [cuspForm, h0] using congrFun e 0
  rw [e1] at e0
  have e2 : a 0 = 0 := by simpa using e0
  obtain ⟨v, hv, hFv, c, hc, u, hu⟩ := ha.2.2
  rw [fderiv_cuspForm] at hFv
  have v1 : v 1 = 0 := by simpa using congrFun hFv 1
  have v2 : v 2 = 0 := by simpa using congrFun hFv 2
  have hline : (fun s : ℝ => cuspForm (a + s • v)) =
      fun s : ℝ => s ^ 3 • ![v 0 ^ 3, 0, 0] + ![0, 0, a 2] := by
    funext s
    ext i
    fin_cases i <;> simp [cuspForm, e1, e2, v1, v2]
    ring
  have hd1 : deriv (fun s : ℝ => s ^ 3 • (![v 0 ^ 3, 0, 0] : Fin 3 → ℝ) + ![0, 0, a 2]) =
      fun s : ℝ => (3 * s ^ 2) • (![v 0 ^ 3, 0, 0] : Fin 3 → ℝ) := by
    funext s
    exact (by simpa using (((hasDerivAt_id s).fun_pow 3).smul_const
      (![v 0 ^ 3, 0, 0] : Fin 3 → ℝ)).add_const (![0, 0, a 2] : Fin 3 → ℝ) :
      HasDerivAt _ ((3 * s ^ 2) • (![v 0 ^ 3, 0, 0] : Fin 3 → ℝ)) s).deriv
  have hd2 : deriv (fun s : ℝ => (3 * s ^ 2) • (![v 0 ^ 3, 0, 0] : Fin 3 → ℝ)) 0 = 0 := by
    have h := ((((hasDerivAt_id (0 : ℝ)).fun_pow 2).const_mul 3).smul_const
      (![v 0 ^ 3, 0, 0] : Fin 3 → ℝ))
    simpa using h.deriv
  rw [hline, iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2, fderiv_cuspForm] at hu
  have := congrFun hu 0
  simp [e1, e2] at this
  subst this
  simp at hc

/-- The graphic over one point of the plane whose only part is a cusp. -/
def cuspPointGraphic : Graphic2D onePoint where
  Curve := Empty
  curve := fun c => c.elim
  foldIndex := fun c => c.elim
  morse := ∅
  morseIndex := fun p => (Finset.notMem_empty _ p.2).elim
  cusp := {0}
  cuspIndex := fun _ => (1 : ℤˣ)
  subset := by simp [onePoint]
  isPreconnected := fun c => c.elim
  isLocalGraph := fun c => c.elim
  closure_subset := fun c => c.elim
  disjoint := fun c => c.elim
  disjoint_morse_cusp := by simp
  transverse := fun c => c.elim
  no_triple := fun c => (c 0).elim
  morse_model := fun p => (Finset.notMem_empty _ p.2).elim
  cusp_model := fun p => by
    have hp : p.1 = 0 := Finset.mem_singleton.1 p.2
    have hF : SingularityType.cusp.normalForm (1 : ℤˣ) = cuspForm := by
      funext x
      ext i
      fin_cases i <;> simp [cuspForm]
    show IsLocalModelAt _ _ _ _ (SingularityType.cusp.normalForm (1 : ℤˣ))
    rw [hF]
    refine ⟨id, isFlagChartAt_id' _, ?_, univ, univ_mem, ?_, fun ε => ?_⟩
    · rw [hp]; ext i; fin_cases i <;> simp
    · ext y
      simp only [mem_inter_iff, mem_univ, and_true, mem_preimage, id]
      refine and_congr_left fun hy => iff_of_true ?_ (axis_mem_graphic_cusp hy)
      refine ⟨?_, trivial⟩
      rw [show ![y 0, y 1] = 0 from hy.1]
      simp
    · ext y
      simp only [mem_inter_iff, mem_univ, and_true, mem_preimage, id]
      refine and_congr_left fun hy => iff_of_false ?_ (axis_notMem_foldGraphic_cusp hy ε)
      rintro ⟨h, -⟩
      simp at h

/-- The lines `y₀ = 0` and `y₀ = y₁`. -/
def crossLine (b : Bool) : Set (Fin 2 → ℝ) := {q | q 0 = if b then q 1 else 0}

theorem crossLine_tangent_ne (p : Fin 2 → ℝ) (hp : p ∈ crossLine false ∩ crossLine true) :
    tangentConeAt ℝ (crossLine false) p ≠ tangentConeAt ℝ (crossLine true) p := by
  intro h
  have hp0 : p 0 = 0 := by simpa [crossLine] using hp.1
  have hp1 : p 0 = p 1 := by simpa [crossLine] using hp.2
  have hmem : (![1, 1] : Fin 2 → ℝ) ∈ tangentConeAt ℝ (crossLine true) p := by
    have := mem_tangentConeAt_of_segment_subset (x := p) (y := p + ![1, 1]) (s := crossLine true) ?_
    · simpa using this
    · rintro q ⟨a, b, -, -, hab, rfl⟩
      obtain rfl : a = 1 - b := by linarith
      have hp1' : p 1 = 0 := hp1 ▸ hp0
      have e0 : (((1 - b) • p + b • (p + ![1, 1]) : Fin 2 → ℝ)) 0 = b := by
        simp [hp0, Matrix.vecHead]
      have e1 : (((1 - b) • p + b • (p + ![1, 1]) : Fin 2 → ℝ)) 1 = b := by
        simp [hp1', Matrix.vecHead, Matrix.vecTail]
      show (((1 - b) • p + b • (p + ![1, 1]) : Fin 2 → ℝ)) 0 = if true = true then _ else _
      rw [if_pos rfl, e0, e1]
  rw [← h] at hmem
  have hcl : IsClosed {v : Fin 2 → ℝ | v 0 = 0} :=
    isClosed_eq (continuous_apply 0) continuous_const
  obtain ⟨α, l, hl, c, d, hd0, hd, hcd⟩ := exists_fun_of_mem_tangentConeAt hmem
  have := hcl.mem_of_tendsto hcd (hd.mono fun n hn => by
    have : (p + d n) 0 = 0 := by simpa [crossLine] using hn
    simp [hp0] at this
    simp [this])
  simp at this

/-- The graphic in the plane with two fold lines crossing at the origin. -/
def crossGraphic : Graphic2D (univ : Set (Fin 2 → ℝ)) where
  Curve := Bool
  curve := crossLine
  foldIndex := fun _ => 1
  morse := ∅
  morseIndex := fun p => (Finset.notMem_empty _ p.2).elim
  cusp := ∅
  cuspIndex := fun p => (Finset.notMem_empty _ p.2).elim
  subset := subset_univ _
  isPreconnected := fun b => by
    refine Convex.isPreconnected ?_
    intro x hx y hy a c ha hc hac
    cases b <;> simp_all [crossLine]
  isLocalGraph := fun b p _ => ⟨fun t => if b then t else 0, by
    cases b
    · simpa using contDiffAt_const
    · exact contDiffAt_id, univ, univ_mem, by simp [crossLine]⟩
  closure_subset := fun b => by
    have : IsClosed (crossLine b) :=
      isClosed_eq (continuous_apply 0) (by cases b <;> simp [continuous_apply, continuous_const])
    rw [this.closure_eq]
    exact fun q hq => Or.inl (Or.inl hq.1)
  disjoint := fun _ => by simp
  disjoint_morse_cusp := by simp
  transverse := fun c c' h p hp => by
    cases c <;> cases c'
    · exact absurd rfl h
    · exact crossLine_tangent_ne p hp
    · exact (crossLine_tangent_ne p ⟨hp.2, hp.1⟩).symm
    · exact absurd rfl h
  no_triple := fun c p _ => by
    have := Fintype.card_le_of_embedding c
    simp at this
  morse_model := fun p => (Finset.notMem_empty _ p.2).elim
  cusp_model := fun p => (Finset.notMem_empty _ p.2).elim


/-- A 2D Morse point is a point of the graphic, and a chart that meets the graphic in nothing else
has the sheet data `(S, T)` of a fold. -/
theorem kindIn_morse_point {X : Set (Fin 2 → ℝ)} (G : Graphic2D X) {p : Fin 2 → ℝ}
    (hp : p ∈ G.morse) : p ∈ G.locus ∧ G.kindIn {p} = .folds 1 := by
  classical
  have hl : p ∈ G.locus := Or.inl (Or.inr hp)
  refine ⟨hl, ?_⟩
  unfold Graphic2D.kindIn
  rw [if_neg, if_neg, if_pos ⟨p, mem_singleton p, hl⟩]
  · rintro ⟨c, c', -, q, rfl, hc, -⟩
    exact disjoint_left.1 (G.disjoint c) hc (Or.inl hp)
  · rintro ⟨q, rfl, hc⟩
    exact disjoint_left.1 G.disjoint_morse_cusp hp hc

/-- A cusp is a point of the graphic, and a chart around it has cusp sheet data with no fold
crossing the cusp. -/
theorem kindIn_cusp_point {X : Set (Fin 2 → ℝ)} (G : Graphic2D X) {p : Fin 2 → ℝ}
    (hp : p ∈ G.cusp) : p ∈ G.locus ∧ G.kindIn {p} = .cusp 0 := by
  classical
  refine ⟨Or.inr hp, ?_⟩
  unfold Graphic2D.kindIn
  rw [if_pos]
  exact ⟨p, mem_singleton p, hp⟩

/-- Each kind of chart of Table 1.10 occurs: a Morse point gives `folds 1`, a cusp `cusp 0`, the
crossing of two lines `folds 2`, and a point of one of the lines off the crossing `folds 1`. -/
theorem kindIn_concrete :
    morsePointGraphic.kindIn {0} = .folds 1 ∧ cuspPointGraphic.kindIn {0} = .cusp 0 ∧
      crossGraphic.kindIn univ = .folds 2 ∧ crossGraphic.kindIn {![1, 1]} = .folds 1 := by
  classical
  refine ⟨(kindIn_morse_point _ (by simp [morsePointGraphic])).2,
    (kindIn_cusp_point _ (by simp [cuspPointGraphic])).2,
    kindIn_crossing crossGraphic (c := false) (c' := true) (q := 0) (by simp [crossGraphic])
      Bool.false_ne_true (mem_univ _) (show (0 : Fin 2 → ℝ) 0 = _ by simp)
      (show (0 : Fin 2 → ℝ) 0 = _ by simp), ?_⟩
  unfold Graphic2D.kindIn
  rw [if_neg, if_neg, if_pos]
  · exact ⟨![1, 1], rfl, Or.inl (Or.inl (mem_iUnion.2 ⟨true, show (![1, 1] : Fin 2 → ℝ) 0 = _ by
      simp⟩))⟩
  · rintro ⟨c, c', h, q, rfl, hc, hc'⟩
    cases c <;> cases c' <;> first | exact h rfl | simp [crossGraphic, crossLine] at hc hc'
  · rintro ⟨q, -, hq⟩
    simp [crossGraphic] at hq

end GenericMap.SheetDataExamples

namespace GenericMap.LocalSheetDataSanity

open Function LocalSheetData

/-- Crossing a fold keeps each sheet that was there: whatever map is the inclusion at a wall of a
fold sends an old sheet to itself, never to the pair that is born and to no other old sheet. -/
theorem isInclAt_fold_keeps {n : ℕ} (F : FoldsSheetData n) (w : (folds F).Wall)
    (e : (folds F).Sheets ((folds F).lower w) → (folds F).Sheets ((folds F).upper w))
    (he : (folds F).IsInclAt w e) (s : F.S) : e (.inl s) = .inl s := by
  rw [(isInclAt_iff _ w e).1 he]
  rfl

/-- The two branches of a cusp are told apart by their inclusions: the inclusion at the first
branch is not one at the second. -/
theorem isInclAt_cusp_branches {S S'' : Type} (c : CuspSheetData S S'') (T : Fin 0 → Type)
    (hT : ∀ k, Nat.card (T k) = 2) :
    ¬ (cusp c T hT).IsInclAt (.inl (1, fun k => k.elim0))
        ((cusp c T hT).incl (.inl (0, fun k => k.elim0))) := by
  intro h
  obtain ⟨s, hs⟩ := Function.ne_iff.1 c.i₀_ne_i₁
  have h' := (isInclAt_iff (cusp c T hT) (.inl (1, fun k => k.elim0))
    ((cusp c T hT).incl (.inl (0, fun k => k.elim0)))).1 h
  exact hs (Sum.inl.inj (congrFun h' (.inl s)))

/-- At a crossing the two ways across the arcs agree: from the region below both arcs, an old
sheet arrives at the same sheet of the region above both, whichever arc is crossed first. -/
theorem incl_crossing_commutes (F : FoldsSheetData 2) (s : F.S) :
    (folds F).incl ⟨0, ![false, false], rfl⟩ (.inl s) = .inl s ∧
      (folds F).incl ⟨1, ![true, false], rfl⟩ (.inl s) = .inl s ∧
      (folds F).incl ⟨0, ![false, true], rfl⟩ (.inl s) = .inl s ∧
      (folds F).upper ⟨1, ![true, false], rfl⟩ = (folds F).upper ⟨0, ![false, true], rfl⟩ := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  funext k
  fin_cases k <;> rfl

/-- Every kind is that of crossing folds, of a cusp with crossing folds, or of a swallowtail. -/
theorem kind_cases (κ : LocalKind) :
    (∃ n, κ = .folds n) ∨ (∃ n, κ = .cusp n) ∨ κ = .swallowtail := by
  rcases κ with n | n | _
  · exact Or.inl ⟨n, rfl⟩
  · exact Or.inr (Or.inl ⟨n, rfl⟩)
  · exact Or.inr (Or.inr rfl)

end GenericMap.LocalSheetDataSanity

namespace GenericMap.SheetDataExamples

open Set Filter
open scoped Manifold ContDiff Topology

/-- A fold surface may cross itself. The planes `y₀ = 0` and `y₀ = y₁` are one connected surface,
and the slab around their crossing is a chart of two crossing folds; a point of the surface off the
crossing is a chart of one fold. -/
theorem kindIn_selfCrossing :
    SelfCrossing.graphic.kindIn (prism univ (Icc 0 1)) = .folds 2 ∧
      SelfCrossing.graphic.kindIn {![1, 1, 0]} = .folds 1 := by
  classical
  refine ⟨SelfCrossing.kindIn_slab, ?_⟩
  unfold Graphic3D.kindIn
  rw [if_neg, if_neg, if_neg, if_neg, if_neg, if_pos]
  · exact ⟨![1, 1, 0], rfl, SelfCrossing.locus_eq.symm.subset
      ⟨⟨1, by simp [SelfCrossing.slope]⟩, by simp⟩⟩
  · rw [SelfCrossing.crossing_two]
    rintro (⟨q, rfl, h, -⟩ | ⟨-, a, -⟩)
    · simp at h
    · exact Empty.elim a
  · rw [SelfCrossing.crossing_three, inter_empty]
    exact not_nonempty_empty
  · rintro (⟨a, -⟩ | ⟨p, -⟩)
    · exact Empty.elim a
    · exact (Finset.notMem_empty _ p.2).elim
  · rintro ⟨-, a, -⟩
    exact Empty.elim a
  · rintro ⟨p, -⟩
    exact (Finset.notMem_empty _ p.2).elim

/-- The smooth part of that surface is the surface without the line of crossing. -/
theorem smoothFold_selfCrossing (s : SelfCrossing.graphic.Sheet) :
    SelfCrossing.graphic.smoothFold s =
      {p | (p 0 = 0 ∨ p 0 = p 1) ∧ p 1 ≠ 0 ∧ p 2 ∈ Icc (0 : ℝ) 1} := by
  rw [SelfCrossing.smoothFold_eq]
  ext p
  simp only [SelfCrossing.surface, SelfCrossing.slope, Fin.exists_fin_two, mem_ofPred_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul]
  exact ⟨fun h => ⟨h.1.1, h.2, h.1.2⟩, fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩⟩

/-- It carries sheet data, the slab being one chart of two crossing folds. -/
theorem sheetData3D_selfCrossing :
    Nonempty (SheetData3D SelfCrossing.graphic fun _ : Unit => prism univ (Icc 0 1)) :=
  ⟨SelfCrossing.sheetData3D Unit⟩

/-- Where two different fold surfaces in `ℝ² × I` meet, off the arcs, two folds cross. -/
theorem mem_crossing_of_ne (G : Graphic3D (univ : Set (Fin 2 → ℝ))) {s s' : G.Sheet} (hs : s ≠ s')
    {p : Fin 3 → ℝ} (hp : p ∈ G.sheet s ∩ G.sheet s') (hpa : p ∉ ⋃ a, G.arc a) :
    p ∈ G.crossing 2 := by
  by_contra hc
  have heq : ∀ g g', IsLocalBranchAt G.sheet p g → IsLocalBranchAt G.sheet p g' →
      ∀ᶠ q in 𝓝 p, q ∈ ⋃ s, G.sheet s → (q 0 = g (q 1, q 2) ↔ q 0 = g' (q 1, q 2)) := by
    intro g g' h h'
    obtain ⟨U, hU, hg⟩ := G.transverse_branch p g g' h h' <| by
      by_contra hne
      refine hc ⟨![g, g'], fun i => ?_, fun i j hij => ?_⟩
      · fin_cases i
        exacts [h, h']
      · fin_cases i <;> fin_cases j
        exacts [absurd rfl hij, hne, Ne.symm hne, absurd rfl hij]
    exact mem_of_superset hU fun q hq hq' => hg q ⟨hq, hq'⟩
  have key : ∀ s, p ∈ G.sheet s → ∃ g, IsLocalBranchAt G.sheet p g ∧
      ∀ᶠ q in 𝓝 p, q ∈ G.sheet s ↔ q 0 = g (q 1, q 2) ∧ q 2 ∈ Icc (0 : ℝ) 1 := by
    intro s hps
    obtain ⟨n, g, hg, -, U, hU, h⟩ := G.sheet_isLocalGraph s p (by simp [hps, hpa])
    have hslab : ∀ q ∈ G.sheet s, q 2 ∈ Icc (0 : ℝ) 1 := fun q hq =>
      (G.subset (Or.inl (Or.inl (mem_iUnion.2 ⟨s, hq⟩)))).2
    have hmem : ∀ q ∈ U, ∀ i, q 0 = g i (q 1, q 2) → q 2 ∈ Icc (0 : ℝ) 1 → q ∈ G.sheet s :=
      fun q hq i hi h2 => (h.symm.subset ⟨⟨mem_iUnion.2 ⟨i, hi⟩, hq⟩, mem_univ _, h2⟩).1
    have hbr : ∀ i, g i (p 1, p 2) = p 0 → IsLocalBranchAt G.sheet p (g i) := fun i hi =>
      ⟨hg i, hi, s, hps, U, hU, fun q hq r hr _ h2 hq0 => hmem q hq i hq0 (h2 ▸ hslab r hr.1)⟩
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.1 (h.subset ⟨hps, mem_of_mem_nhds hU⟩).1.1
    have hi₀ : p 0 = g i₀ (p 1, p 2) := hi₀
    refine ⟨g i₀, hbr i₀ hi₀.symm, ?_⟩
    have hnear : ∀ᶠ q in 𝓝 p, ∀ i, q 0 = g i (q 1, q 2) → g i (p 1, p 2) = p 0 := by
      refine eventually_all.2 fun i => ?_
      by_cases hi : g i (p 1, p 2) = p 0
      · exact Eventually.of_forall fun _ _ => hi
      · have h0 : Tendsto (fun q : Fin 3 → ℝ => q 0) (𝓝 p) (𝓝 (p 0)) :=
          (continuous_apply 0).tendsto p
        have h1 : Tendsto (fun q : Fin 3 → ℝ => g i (q 1, q 2)) (𝓝 p) (𝓝 (g i (p 1, p 2))) :=
          Tendsto.comp (ContDiffAt.continuousAt (hg i))
            (((continuous_apply 1).prodMk (continuous_apply 2)).tendsto p)
        filter_upwards [(h0.sub h1).eventually_ne (sub_ne_zero.2 (Ne.symm hi))] with q hq hq'
        exact absurd (sub_eq_zero.2 hq') hq
    have hall : ∀ᶠ q in 𝓝 p, ∀ i, g i (p 1, p 2) = p 0 → q ∈ ⋃ s, G.sheet s →
        (q 0 = g i (q 1, q 2) ↔ q 0 = g i₀ (q 1, q 2)) :=
      eventually_all.2 fun i => eventually_imp_distrib_left.2 fun hi =>
        heq _ _ (hbr i hi) (hbr i₀ hi₀.symm)
    filter_upwards [hnear, hall, hU] with q hn ha hqU
    refine ⟨fun hq => ⟨?_, hslab q hq⟩, fun hq => hmem q hqU i₀ hq.1 hq.2⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (h.subset ⟨hq, hqU⟩).1.1
    exact (ha i (hn i hi) (mem_iUnion.2 ⟨s, hq⟩)).1 hi
  obtain ⟨g, hg, h⟩ := key s hp.1
  obtain ⟨g', hg', h'⟩ := key s' hp.2
  refine G.transverse s s' hs p hp (tangentConeAt_congr (nhdsWithin_eq_iff_eventuallyEq.2 ?_))
  filter_upwards [h, h', heq g g' hg hg'] with q hq hq' hgg'
  refine propext ⟨fun hm => ?_, fun hm => ?_⟩
  · exact hq'.2 ⟨(hgg' (mem_iUnion.2 ⟨s, hm⟩)).1 (hq.1 hm).1, (hq.1 hm).2⟩
  · exact hq.2 ⟨(hgg' (mem_iUnion.2 ⟨s', hm⟩)).2 (hq'.1 hm).1, (hq'.1 hm).2⟩

end GenericMap.SheetDataExamples

namespace GenericMap.SheetDataExamples

open Set Filter LocalSheetData
open scoped Topology Manifold

/-- A chart is glued to itself by the identity. -/
theorem glue_self {X : Type} [TopologicalSpace X] {Ψ : Set X} {κ : Set X → LocalKind} {ι : Type}
    {U : ι → Set X} (D : SheetData Ψ κ U) (i : ι) (y : X) (h : y ∈ (U i ∩ U i) \ Ψ) :
    D.glue i i (.mk ⟨y, h⟩) = Equiv.refl _ :=
  Equiv.ext fun s => (D.glue i i (.mk ⟨y, h⟩)).injective
    (DFunLike.congr_fun (D.cocycle i i i y ⟨⟨h.1, h.1.1⟩, h.2⟩) s)

/-- The gluing of two charts in the other order is the inverse, so that two bijections which are not
inverse to each other are no gluing. -/
theorem glue_comm {X : Type} [TopologicalSpace X] {Ψ : Set X} {κ : Set X → LocalKind} {ι : Type}
    {U : ι → Set X} (D : SheetData Ψ κ U) (i j : ι) (y : X) (h : y ∈ (U i ∩ U j) \ Ψ)
    (h' : y ∈ (U j ∩ U i) \ Ψ) : D.glue j i (.mk ⟨y, h'⟩) = (D.glue i j (.mk ⟨y, h⟩)).symm :=
  Equiv.ext fun s => by
    have e := DFunLike.congr_fun ((D.cocycle i j i y ⟨⟨h.1, h.1.1⟩, h.2⟩).trans
      (glue_self D i y ⟨⟨h.1.1, h.1.1⟩, h.2⟩)) ((D.glue i j (.mk ⟨y, h⟩)).symm s)
    exact (congrArg (D.glue j i (.mk ⟨y, h'⟩))
      ((D.glue i j (.mk ⟨y, h⟩)).apply_symm_apply s)).symm.trans e

/-- The plane with one fold line is covered by two half planes that share a piece of the line. Their
gluing over the two sides of the line is that of sheet data exactly when it is fold gluing data
`(φ, ψ)`: `φ` permutes the sheets of `S` on both sides and `ψ` the pair beyond the line. -/
theorem nonempty_arcData_halfPlanes_iff (S : Type) [Finite S]
    (γ : ∀ b : Bool, Equiv.Perm ((FoldLine.foldSheets S).Region fun _ => b)) :
    Nonempty ((TwoChartFold.sheetData S γ).ArcData TwoChartFold.graphic.smoothFold
        TwoChartFold.graphic.foldIndex) ↔
      ∃ g : FoldGluingData (FoldLine.foldSheets S) (FoldLine.foldSheets S),
        γ = TwoChartFold.glueOf g :=
  TwoChartFold.nonempty_arcData_iff γ

/-- Non-example. Bijections that take a sheet of `S` to one of the two new sheets beyond the line
are no gluing across a fold. -/
theorem isEmpty_arcData_of_apply_eq {S : Type} [Finite S]
    {γ : ∀ b : Bool, Equiv.Perm ((FoldLine.foldSheets S).Region fun _ => b)} {s : S} {t}
    (h : γ true (.inl s) = .inr t) :
    IsEmpty ((TwoChartFold.sheetData S γ).ArcData TwoChartFold.graphic.smoothFold
      TwoChartFold.graphic.foldIndex) := by
  rw [← not_nonempty_iff, nonempty_arcData_halfPlanes_iff, TwoChartFold.exists_eq_glueOf_iff]
  intro hk
  have e := h.symm.trans (hk s)
  rcases hs : γ false (.inl s) with u | ⟨⟨k, hk⟩, u⟩
  · rw [hs] at e
    exact Sum.inr_ne_inl e
  · exact Bool.false_ne_true hk

/-- The cover by the two half planes has sheet data with every fold gluing data, and the plane with
two crossing fold lines is one chart of two crossing folds. -/
theorem sheetData2D_plane (S : Type) [Finite S]
    (g : FoldGluingData (FoldLine.foldSheets S) (FoldLine.foldSheets S)) :
    (∃ D : SheetData2D TwoChartFold.graphic TwoChartFold.chart,
        D.toSheetData = TwoChartFold.sheetData S (TwoChartFold.glueOf g)) ∧
      Nonempty (SheetData2D SelfCrossing.lines fun _ : Unit => univ) ∧
      SelfCrossing.lines.kindIn univ = .folds 2 :=
  ⟨⟨TwoChartFold.sheetData2D g, rfl⟩, ⟨SelfCrossing.Plane.sheetData2D S⟩,
    SelfCrossing.Plane.kindIn_univ⟩

/-- The critical values of the map `(x³ + xy, y)` are a curve with a cusp. The plane is one chart of
a cusp for this graphic, and all cusp sheet data are sheet data of it. -/
theorem sheetData2D_cusp {S S'' : Type} (c : CuspSheetData S S'') :
    PlanarCusp.graphic.locus = Manifold.graphic 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) PlanarCusp.cuspMap ∧
      PlanarCusp.graphic.kindIn univ = .cusp 0 ∧
      ∃ D : SheetData2D PlanarCusp.graphic fun _ : Unit => univ,
        D.loc () = .cusp c Fin.elim0 fun k => k.elim0 :=
  ⟨PlanarCusp.locus_eq.trans PlanarCusp.graphic_cuspMap.symm, PlanarCusp.kindIn_univ,
    PlanarCusp.sheetData2D c, rfl⟩

/-- Non-example. The plane taken twice is no cover for two crossing fold lines: an overlap has no
crossing. -/
theorem isEmpty_sheetData2D_twice :
    IsEmpty (SheetData2D SelfCrossing.lines fun _ : Bool => univ) := by
  refine ⟨fun D => ?_⟩
  have h := (D.double false true Bool.false_ne_true).2.2 (0 : Fin 2) (1 : Fin 2)
    (show (0 : Fin 2) ≠ 1 by decide)
  exact disjoint_left.1 h ⟨mem_univ (0 : Fin 2 → ℝ), mem_univ _⟩
    ⟨show (0 : Fin 2 → ℝ) 0 = _ by simp, show (0 : Fin 2 → ℝ) 0 = _ by simp⟩

/-- In the swallowtail with disjoint missed pairs two sheets are born across each of its five
arcs. -/
theorem card_upper_disjointPairs (w : (swallowtail SwallowtailSheetData.disjointPairs).Wall) :
    Nat.card ((swallowtail SwallowtailSheetData.disjointPairs).Sheets (upper _ w)) =
      Nat.card ((swallowtail SwallowtailSheetData.disjointPairs).Sheets (lower _ w)) + 2 := by
  obtain ⟨h₀, h₁, h₂⟩ := LocalSheetDataSanity.card_sheets_disjointPairs
  rcases w with j | j
  · exact h₂.trans (congrArg (· + 2) h₀).symm
  · exact h₀.trans (congrArg (· + 2) h₁).symm

end GenericMap.SheetDataExamples

namespace ComplementaryLemmas.SheetDataExamples

open Set Filter GenericMap
open scoped ContDiff Manifold Topology

/-- All small neighbourhoods of `p` are normal coordinate neighbourhoods of the kind `κ` for the
picture `S` with the fold surfaces `L`. -/
def HasModel (κ : LocalKind) (S : Set (Fin 3 → ℝ)) (L : ℤˣ → Set (Fin 3 → ℝ)) (p : Fin 3 → ℝ) :
    Prop :=
  ∃ Fs, κ.Model3D Fs ∧ ∀ᶠ V in (𝓝 p).smallSets, p ∈ V → IsModelNbhd S L V Fs

/-- Up to three fold surfaces through a point are a crossing of folds, if their lines in the time
slice have different slopes there, and if three surfaces have no common tangent direction. -/
theorem hasModel_folds {n : ℕ} (hn : 0 < n) (hn' : n ≤ 3) {g : Fin n → ℝ × ℝ → ℝ}
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) {p : Fin 3 → ℝ} (hp : ∀ i, g i (p 1, p 2) = p 0)
    (slope : Function.Injective fun i => fderiv ℝ (g i) (p 1, p 2) (1, 0))
    (general : n = 3 → ∀ v : Fin 3 → ℝ,
      (∀ i, v 0 = fderiv ℝ (g i) (p 1, p 2) (v 1, v 2)) → v = 0) (e : Fin n → ℤˣ) :
    HasModel (.folds n) {y | ∃ i, y 0 = g i (y 1, y 2)}
      (fun ε => {y | ∃ i, ε = e i ∧ y 0 = g i (y 1, y 2)}) p := by
  have hg i : ∀ᶠ q in 𝓝 (p 1, p 2), ContDiffAt ℝ ∞ (g i) q := .of_forall fun q => (hg i).contDiffAt
  obtain rfl | rfl | rfl : n = 1 ∨ n = 2 ∨ n = 3 := by lia
  · obtain ⟨Fs, h, h'⟩ := FoldGraphic.exists_model_fold (R := univ) (hg 0) (hp 0) (e 0)
      (S := {y | ∃ i, y 0 = g i (y 1, y 2)})
      (L := fun ε => {y | ∃ i, ε = e i ∧ y 0 = g i (y 1, y 2)}) (by simp) (by simp)
    exact ⟨Fs, h, h'.mono fun V hV hp => hV hp (subset_univ V)⟩
  · obtain ⟨Fs, h, h'⟩ := FoldGraphic.exists_model_crossing (R := univ) hg hp slope e
      (.of_forall fun y _ => Iff.rfl) (.of_forall fun y _ ε => Iff.rfl)
    exact ⟨Fs, h, h'.mono fun V hV hp => hV hp (subset_univ V)⟩
  · obtain ⟨Fs, h, h'⟩ := FoldGraphic.exists_model_triple (R := univ) hg hp slope (general rfl) e
      (.of_forall fun y _ => Iff.rfl) (.of_forall fun y _ ε => Iff.rfl)
    exact ⟨Fs, h, h'.mono fun V hV hp => hV hp (subset_univ V)⟩

/-- Two fold surfaces whose lines in the time slice touch with different curvatures, and move at
different speeds, are a crossing inversion. -/
theorem hasModel_inversion {g : Fin 2 → ℝ × ℝ → ℝ} (hg : ∀ i, ContDiff ℝ ∞ (g i)) {p : Fin 3 → ℝ}
    (hp : ∀ i, g i (p 1, p 2) = p 0)
    (touch : fderiv ℝ (g 0) (p 1, p 2) (1, 0) = fderiv ℝ (g 1) (p 1, p 2) (1, 0))
    (curved : iteratedDeriv 2 (fun s => g 1 (p 1 + s, p 2) - g 0 (p 1 + s, p 2)) 0 ≠ 0)
    (time : fderiv ℝ (g 0) (p 1, p 2) (0, 1) ≠ fderiv ℝ (g 1) (p 1, p 2) (0, 1)) (e : Fin 2 → ℤˣ) :
    HasModel (.folds 2) {y | ∃ i, y 0 = g i (y 1, y 2)}
      (fun ε => {y | ∃ i, ε = e i ∧ y 0 = g i (y 1, y 2)}) p := by
  obtain ⟨Fs, h, h'⟩ := FoldGraphic.exists_model_inversion (R := univ)
    (fun i => .of_forall fun q => (hg i).contDiffAt) hp touch curved time e
    (.of_forall fun y _ => Iff.rfl) (.of_forall fun y _ ε => Iff.rfl)
  exact ⟨Fs, h, h'.mono fun V hV hp => hV hp (subset_univ V)⟩

/-- A fold surface `y₀ = g(y₁, y₂)` through a line of 2D Morse points or of cusps, the axis
`y₀ = y₁ = 0`, is one of the models if it is transverse to that line, and for cusps also to their
direction in the time slice. -/
theorem hasModel_arc (i : SingularityType.morse2D.Index ⊕ SingularityType.cusp.Index)
    {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (h0 : g 0 = 0) (h₂ : fderiv ℝ g 0 (0, 1) ≠ 0)
    (h₁ : i.isRight → fderiv ℝ g 0 (1, 0) ≠ 0) (e : ℤˣ) :
    HasModel (if i.isRight then .cusp 1 else .folds 2)
      (Manifold.graphic 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ)
        (Sum.elim SingularityType.morse2D.normalForm SingularityType.cusp.normalForm i) ∪
          {y | y 0 = g (y 1, y 2)})
      (fun ε => foldGraphic (Sum.elim SingularityType.morse2D.normalForm
        SingularityType.cusp.normalForm i) ε ∪ {y | ε = e ∧ y 0 = g (y 1, y 2)}) 0 := by
  have hid := SwapCharts.isFlagChartAt_id 0
  have hg : ∀ᶠ q in 𝓝 0, ContDiffAt ℝ ∞ g q := .of_forall fun q => hg.contDiffAt
  rcases i with i | i
  · obtain ⟨Fs, h, h'⟩ := FoldGraphic.exists_model_morseFold (R := univ) (i := i) hg h0 h₂ e hid rfl
      (.of_forall fun y _ => Iff.rfl) (.of_forall fun y _ ε => Iff.rfl)
    exact ⟨Fs, h, h'.mono fun V hV hp => hV hp (subset_univ V)⟩
  · obtain ⟨Fs, h, h'⟩ := FoldGraphic.exists_model_cuspFold (R := univ) (i := i) hg h0 (h₁ rfl) h₂ e
      hid rfl (.of_forall fun y _ => Iff.rfl) (.of_forall fun y _ ε => Iff.rfl)
    exact ⟨Fs, h, h'.mono fun V hV hp => hV hp (subset_univ V)⟩

/-- Three fold planes that cross at one point have sheet data: the slab is one chart of three
crossing folds. -/
theorem exists_sheetData3D_triplePlanes :
    Nonempty (SheetData3D TriplePlanes.graphic fun _ : Unit => prism univ (Icc (0 : ℝ) 1)) :=
  ⟨TriplePlanes.sheetData3D Unit ⟨1, 1, 1, 2, one_lt_two, 1, TriplePlanes.planeFolds_eq⟩⟩

/-- The slab around the point where a line of cusps crosses a fold plane is one chart, and all cusp
sheet data with a further pair of sheets are sheet data of it. -/
theorem exists_sheetData3D_cuspPlane {S S'' : Type} (c : CuspSheetData S S'') {T : Fin 1 → Type}
    (hT : ∀ k, Nat.card (T k) = 2) :
    ∃ D : SheetData3D CuspPlane.graphic fun _ : Unit => CuspPlane.slab, D.loc () = .cusp c T hT :=
  ⟨CuspPlane.sheetData3D c hT, rfl⟩

/-- The plane cuts each of the two fold surfaces that end at the cusps into two pieces. In all sheet
data of that slab both pieces carry the same map of the cusp sheet data. -/
theorem isSameCuspArc_cuspPlane :
    ∀ (D : SheetData3D CuspPlane.graphic fun _ : Unit => CuspPlane.slab) (ε : ℤˣ)
      (C C' : ConnectedComponents ↥(CuspPlane.slab ∩ CuspPlane.graphic.smoothFold (some ε))),
      IsSameCuspArc (D.loc ()) (D.arcs.wall () (some ε) C) (D.arcs.wall () (some ε) C') :=
  CuspPlane.isSameCuspArc

end ComplementaryLemmas.SheetDataExamples
