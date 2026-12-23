/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.States.RowLabels
import Canon.Lemmas.CircleCore.States.SheetsOver
import Canon.Lemmas.CircleCore.States.SomeColours

/-!
# Sheets with lines between the colours of a surface

A sheet over a planar surface in several colours may have lines between the colours. Its columns are
sheets over the surfaces of some of the colours. The same surface has many heights and pits; any two
sheets over it are joined over common ones.

## Main definitions and results

* `AdditionalLemmas.CircleCore.Chart.Rows`: the sheets over a surface, with lines between its colours.
* `AdditionalLemmas.CircleCore.Chart.fold`, `AdditionalLemmas.CircleCore.Chart.column`: the columns of a
  sheet.
* `AdditionalLemmas.CircleCore.Chart.exists_inter`: common sheets of two charts.
-/

open CategoryTheory HigherBord HigherCat HigherCat.NUpleSimplicialSpace HigherFusion Set Simplicial
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {a b l m : ℕ} {s : Fin m → (⦋a⦌ ⟶ ⦋1⦌)}

/-- The surfaces of the colours with the lines of a sheet depend on the sheet alone. -/
theorem Colouring.members_congr {Z Z' : Stack b} {Y : Colouring Z m} {Y' : Colouring Z' m}
    (h : Y.bordism 0 = Y'.bordism 0) {P : Y.Ground} {P' : Y'.Ground}
    {u : Fin (l + 1) → (Z.over (Y.site s P)).space.carrier}
    {u' : Fin (l + 1) → (Z'.over (Y'.site s P')).space.carrier} (hu : ∀ r, (u r).1 = (u' r).1) :
    (Y.members u).toTuple = (Y'.members u').toTuple := by
  have hI : (Y.members u).I = (Y'.members u').I :=
    funext fun i => congrArg (IntSimplex.reindex
      (levelMap a (SimplexCategory.δ (Fin.last (b + 1))) i)) (congrFun (Stack.cuts_congr hu) i)
  refine PlanarFamily.toTuple_eq hI fun β => Set.ext fun x => ?_
  have key (hb : x.2 ∈ boxFamily (Y.members u).I) :
      (Y.stack β).M (x.1 0, x.2.1 0) = x.2.1 1 ↔ (Y'.stack β).M (x.1 0, x.2.1 0) = x.2.1 1 :=
    eq_iff_of_bordism_eq h (level_mem (Stack.isCutAt_line u) hb)
  constructor
  · rintro ⟨hx, hb⟩
    exact ⟨(key hb).1 hx, hI ▸ hb⟩
  · rintro ⟨hx, hb⟩
    exact ⟨(key (hI ▸ hb)).2 hx, hI ▸ hb⟩

namespace Chart

variable {N : (Discs.Bord m b).Obj} (c : Chart N)

/-- The sheets over the surface, with lines between its colours. -/
abbrev Rows (s : Fin m → (⦋a⦌ ⟶ ⦋1⦌)) : Type :=
  (c.stack.over (c.colouring.site s c.ground)).space.carrier

/-- **There are sheets with lines between the colours.** -/
theorem nonempty_rows {d : Fin (a + 1) → ℝ × ℝ} (hd : (c.colouring.site s c.ground).IsBetween d) :
    Nonempty (c.Rows s) := by
  obtain ⟨u, C, hu⟩ := Stack.exists_over hd c.colouring.isInside_iUnion
  exact ⟨⟨_, hu⟩⟩

section Column

variable {N' : (Discs.Bord 1 b).Obj} {γ : Fin m → Fin 2}
  (hN : objMap (gridsMap (SegalGamma.ofFun γ) (𝟙 _) (𝟙 _)) N = N')

/-- The surface of some of the colours. -/
def fold : Chart N' where
  stack := (c.colouring.exists_isFold γ).choose
  colouring := (c.colouring.exists_isFold γ).choose_spec.choose
  bordism_eq := ((c.colouring.exists_isFold γ).choose_spec.choose_spec.bordism_eq
    c.bordism_eq).symm.trans hN
  ground := ⟨c.ground, (c.colouring.exists_isFold γ).choose_spec.choose_spec.iUnion_subset.trans
    c.ground.2.1, c.ground.2.2⟩

theorem isFold_fold : c.colouring.IsFold (c.fold hN).colouring γ :=
  (c.colouring.exists_isFold γ).choose_spec.choose_spec

theorem mem_iUnion_fold {q : ℝ × ℝ} :
    q ∈ ⋃ j, (c.fold hN).colouring.part j ↔ ∃ β, γ β = 1 ∧ q ∈ c.colouring.part β := by
  simp only [(c.isFold_fold hN).part, mem_iUnion, Fin.exists_fin_one, exists_prop]
  rfl

variable {φ : ⦋1⦌ ⟶ ⦋a⦌} (hφ : ∀ β, γ β = if φ ≫ s β = 𝟙 _ then 1 else 0)

/-- **The columns of a sheet** with lines between the colours. -/
def column (u : c.Rows s) : (c.fold hN).Sheets :=
  (c.isFold_fold hN).column subset_rfl hφ u

variable {c} {c' : Chart N} (hc : ∀ β, c'.colouring.part β ⊆ c.colouring.part β)

include hc in
/-- A column depends on the sheet alone. -/
theorem column_congr {u : c.Rows s} {u' : c'.Rows s} (hu : u.1 = u'.1) :
    (c.column hN hφ u).1 = (c'.column hN hφ u').1 := by
  refine Prod.ext (funext fun i => funext fun j =>
    congrFun (congrFun (congrArg Prod.fst hu) i) (columnMap φ (b + 1) i j)) (funext fun q => ?_)
  have h₁ : q ∈ (⋃ β, c'.colouring.part β) → ∃ β, q ∈ c'.colouring.part β := mem_iUnion.1
  by_cases hq' : q ∈ (⋃ β, c'.colouring.part β) \ ⋃ j, (c'.fold hN).colouring.part j
  · obtain ⟨β, hβ⟩ := h₁ hq'.1
    have hq : q ∈ (⋃ β, c.colouring.part β) \ ⋃ j, (c.fold hN).colouring.part j := by
      refine ⟨mem_iUnion.2 ⟨β, hc β hβ⟩, fun h => hq'.2 ?_⟩
      obtain ⟨β', hβ', h⟩ := (c.mem_iUnion_fold hN).1 h
      obtain rfl := Colouring.part_eq (hc β hβ) h
      exact (c'.mem_iUnion_fold hN).2 ⟨β, hβ', hβ⟩
    refine (Pits.flatten_of_mem hq).trans (Eq.trans ?_ (Pits.flatten_of_mem hq').symm)
    rw [hu]
    rfl
  · refine Eq.trans ?_ (Pits.flatten_of_notMem hq').symm
    by_cases hq : q ∈ (⋃ β, c.colouring.part β) \ ⋃ j, (c.fold hN).colouring.part j
    · refine (Pits.flatten_of_mem hq).trans (Eq.trans ?_
        ((Pits.IsSurface.sheet_eq u'.2).2.2.2.1 q fun h => hq' ⟨h, fun h' => hq.2 ?_⟩).symm)
      · rw [hu]
        rfl
      · obtain ⟨β, hβ, h⟩ := (c'.mem_iUnion_fold hN).1 h'
        exact (c.mem_iUnion_fold hN).2 ⟨β, hβ, hc β h⟩
    · exact (Pits.flatten_of_notMem hq).trans (congrFun (congrArg Prod.snd hu) q)

end Column

theorem isBetween (u : c.Rows s) : (c.colouring.site s c.ground).IsBetween (u.1.1 0) :=
  have h : (c.stack.over (c.colouring.site s c.ground)).IsSurface u.1 := u.2
  ⟨h.lt, h.mono, h.left, h.right⟩

variable {c} in
/-- **Two charts have common sheets** with a chart with smaller pits. -/
theorem exists_inter {c' : Chart N} (u : c.Rows s) (u' : c'.Rows s) :
    ∃ (i : Chart N) (v v' : i.Rows s) (w : c.Rows s) (w' : c'.Rows s), w.1 = v.1 ∧ w'.1 = v'.1 ∧
      ∀ β, i.colouring.part β ⊆ c.colouring.part β ∩ c'.colouring.part β := by
  have h := c.bordism_eq.trans c'.bordism_eq.symm
  let Y := c.colouring.inter h
  have hY : Y.bordism 0 = c.colouring.bordism 0 := rfl
  have hd := Colouring.isBetween_site_of_subset (Y := Y) (G := Y.wholePlate)
    (fun _ => inter_subset_left) (c.isBetween u)
  have hd' := Colouring.isBetween_site_of_subset (Y := Y) (G := Y.wholePlate)
    (fun _ => inter_subset_right) (c'.isBetween u')
  obtain ⟨v, hv, hw, -⟩ := Colouring.exists_isSurface (Y₃ := Y) hY rfl hd (c.isBetween u) hd
  obtain ⟨v', hv', hw', -⟩ := Colouring.exists_isSurface (Y₃ := Y) (hY.trans h) rfl hd'
    (c'.isBetween u') hd'
  exact ⟨⟨c.stack, Y, hY.trans c.bordism_eq, Y.wholePlate⟩, ⟨v, hv⟩, ⟨v', hv'⟩, ⟨v, hw⟩, ⟨v', hw'⟩,
    rfl, rfl, fun _ => subset_rfl⟩

end Chart

end AdditionalLemmas.CircleCore

end
