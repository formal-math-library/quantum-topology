/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.Geometry.LargerPits
import Canon.Lemmas.CircleCore.States.SimplexCovers
import Canon.Lemmas.CircleCore.States.StateLabels

/-!
# All sheets over a surface

The same planar bordism is the surface of many heights, and the pits of a sheet over it may be
chosen in many ways. Any two such sheets are joined over a common one. So their labels have the same
value, in a canonical way.

## Main definitions and results

* `AdditionalLemmas.CircleCore.Chart s`: a height and pits for the surface `s`.
* `AdditionalLemmas.CircleCore.sheetCover`: the labels of all sheets over a surface with states.
* `AdditionalLemmas.CircleCore.Colouring.exists_isSurface`: common sheets.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherBord
  HigherCat HigherCat.NUpleSimplicialSpace HigherFusion Set
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {b m : ℕ} {Z Z' : Stack b} {Y : Colouring Z m} {Y' : Colouring Z' m}

/-- A planar bordism determines the graphs of its surfaces. -/
theorem graph_eq_of_toTuple_eq {k : Fin 3 → ℕ} {l : ℕ} {P Q : PlanarFamily m k l} {β : Fin m}
    (h : P.toTuple.1.2 β = Q.toTuple.1.2 β) : P.graph β = Q.graph β :=
  image_injective.2 HigherBord.Total.toInf_injective ((P.toStrSimplex β).image_graphInf.symm.trans
    ((congrArg _ h).trans (Q.toStrSimplex β).image_graphInf))

namespace Colouring

theorem c_eq_of_bordism_eq (h : Y.bordism 0 = Y'.bordism 0) : Z.c = Z'.c :=
  funext fun j => congrArg (fun t => (t.1.1 1).a j (ExtSimplex.vertex 0)) h

theorem eq_iff_of_bordism_eq (h : Y.bordism 0 = Y'.bordism 0) {β : Fin m} {q : ℝ × ℝ} {t : ℝ}
    (ht : t ∈ Ioo (Z.c 0) (Z.c (Fin.last b) + 1)) :
    (Y.stack β).M q = t ↔ (Y'.stack β).M q = t := by
  have key {Z Z' : Stack b} {Y : Colouring Z m} {Y' : Colouring Z' m}
      (h : Y.bordism 0 = Y'.bordism 0) (ht : t ∈ Ioo (Z.c 0) (Z.c (Fin.last b) + 1))
      (hq : (Y.stack β).M q = t) : (Y'.stack β).M q = t := by
    have h₁ := mem_Ioo_of_mem_plate (Y.subset β ((Y.eq_iff (Ioo_subset_Icc_self ht)).1 hq).1)
    let x : HigherBord.Total 1 3 0 := (fun _ => q.1, ![q.2, t, 1 / 2], ExtSimplex.vertex 0)
    have hx : x ∈ (Y.family (Z.isCutAt_levelCuts (iUnion_subset Y.subset))).graph β := by
      refine ⟨hq, Fin.forall_fin_succ.2 ⟨⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨ht, ?_, ?_⟩⟩⟩
      · exact (show (0 : ℝ) < 1 / 4 by norm_num).trans h₁.1
      · exact h₁.2.trans (show (3 / 4 : ℝ) < 1 by norm_num)
      · exact (show (0 : ℝ) < 1 / 2 by norm_num)
      · exact (show (1 / 2 : ℝ) < 1 by norm_num)
    exact ((graph_eq_of_toTuple_eq (congrArg (fun t => t.1.2 β) h)).subset hx).1
  exact ⟨key h ht, key h.symm (c_eq_of_bordism_eq h ▸ ht)⟩

/-- The whole surface consists of those of the colours. -/
theorem eq_iff_exists (Y : Colouring Z m) {q : ℝ × ℝ} {t : ℝ}
    (ht : t ∈ Icc (Z.c 0) (Z.c (Fin.last b) + 1)) : Z.M q = t ↔ ∃ β, (Y.stack β).M q = t := by
  refine ⟨fun e => ?_, fun ⟨β, e⟩ => ((Y.eq_iff ht).1 e).2⟩
  obtain ⟨β, hβ⟩ := mem_iUnion.1 (interior_subset (Y.isInside_iUnion q (e.trans_le ht.2)))
  exact ⟨β, (Y.eq_iff ht).2 ⟨hβ, e⟩⟩

theorem exists_le (Y : Colouring Z m) {q : ℝ × ℝ} (hq : Z.M q ≤ Z.c (Fin.last b) + 1) :
    ∃ β, (Y.stack β).M q ≤ Z.c (Fin.last b) + 1 := by
  obtain ⟨β, hβ⟩ := mem_iUnion.1 (interior_subset (Y.isInside_iUnion q hq))
  exact ⟨β, le_of_not_gt fun h' => ((Y.agree β).gt q hβ h').not_ge hq⟩

section Bordism

variable (h : Y.bordism 0 = Y'.bordism 0)

include h

/-- The surfaces of a bordism lie in the parts of any colouring of it. -/
theorem isInside_part_of_bordism_eq (β : Fin m) : (Y'.stack β).IsInside (Y.part β) := by
  intro q hq
  have hc := c_eq_of_bordism_eq h
  have hc' : (Y'.stack β).c = Z.c := (Y'.c_eq β).trans hc.symm
  obtain ⟨-, h'⟩ := Stack.exists_le_of_graph (m := 1) (Z := Y'.stack β) (H := fun _ => Y.stack β)
    (fun q hq => interior_mono (Y'.subset β) (Y'.isInside β q hq))
    (fun _ => (Y.c_eq β).trans hc'.symm)
    (fun q t ht => by
      rw [hc'] at ht
      exact (eq_iff_of_bordism_eq h ht).symm.trans (exists_const (Fin 1)).symm) hq
  exact Y.isInside β q (h'.trans_eq (by rw [hc', Y.c_eq]))

theorem isInside_of_bordism_eq : Z'.IsInside (⋃ β, Y.part β) := by
  intro q hq
  obtain ⟨β, hβ⟩ := Y'.exists_le hq
  exact interior_mono (subset_iUnion Y.part β)
    (isInside_part_of_bordism_eq h β q (by rwa [Y'.c_eq]))

theorem total_iff_of_bordism_eq {q : ℝ × ℝ} {t : ℝ}
    (ht : t ∈ Ioo (Z.c 0) (Z.c (Fin.last b) + 1)) : Z.M q = t ↔ Z'.M q = t := by
  refine (Y.eq_iff_exists (Ioo_subset_Icc_self ht)).trans
    ((exists_congr fun β => eq_iff_of_bordism_eq h ht).trans (Y'.eq_iff_exists ?_).symm)
  exact c_eq_of_bordism_eq h ▸ Ioo_subset_Icc_self ht

/-- **A sheet with larger pits** over the same surfaces. -/
theorem isSurface_of_subset (hP : ∀ β, Y.part β ⊆ Y'.part β) {G : Y.Ground} {G' : Y'.Ground}
    (hG : G'.1 ⊆ G.1) {a : ℕ} {s : Fin m → (⦋a⦌ ⟶ ⦋1⦌)}
    {c : (∀ i : Fin 3, Fin (steps a (b + 1) i + 1) → ℝ × ℝ) × (ℝ × ℝ → ℝ)}
    (hc : (Z.over (Y.site s G)).IsSurface c) (hd : (Y'.site s G').IsBetween (c.1 0)) :
    (Z'.over (Y'.site s G')).IsSurface c := by
  have hin := isInside_of_bordism_eq h
  have e := c_eq_of_bordism_eq h
  refine Stack.isSurface_of_subset hc (iUnion_mono hP) hG le_rfl hd e.symm ?_ hin
  exact agree_of_graph (isCompact_iUnion Y.isCompact) Z'.contDiff Z.contDiff Z.c_lt
    (fun q _ hq => hin q (by rwa [← e])) (fun q _ => Y.isInside_iUnion q)
    (fun q hq => Z'.exists_fderiv_ne_zero (by rwa [← e])) (fun q => Z.exists_fderiv_ne_zero)
    fun q _ t ht => (total_iff_of_bordism_eq h ht).symm

variable (Y) in
/-- The same surfaces in smaller parts of the plane. -/
def inter : Colouring Z m where
  stack := Y.stack
  part β := Y.part β ∩ Y'.part β
  c_eq := Y.c_eq
  agree β := (Y.agree β).subset inter_subset_left
  isInside β q hq := interior_inter.superset
    ⟨Y.isInside β q hq, isInside_part_of_bordism_eq h.symm β q hq⟩
  disjoint := fun β β' hβ => (Y.disjoint hβ).mono inter_subset_left inter_subset_left
  isCompact β := (Y.isCompact β).inter_right (Y'.isCompact β).isClosed
  subset β := inter_subset_left.trans (Y.subset β)
  isInside_iUnion q hq := by
    obtain ⟨β, hβ⟩ := Y.exists_le hq
    have hβ' : (Y.stack β).M q ≤ (Y.stack β).c (Fin.last b) + 1 := by rwa [Y.c_eq]
    exact interior_mono (subset_iUnion (fun β => Y.part β ∩ Y'.part β) β) (interior_inter.superset
      ⟨Y.isInside β q hβ', isInside_part_of_bordism_eq h.symm β q hβ'⟩)

end Bordism

theorem isBetween_site_of_subset (hP : ∀ β, Y.part β ⊆ Y'.part β) {G : Y.Ground} {G' : Y'.Ground}
    {a : ℕ} {s : Fin m → (⦋a⦌ ⟶ ⦋1⦌)} {d : Fin (a + 1) → ℝ × ℝ} (hd : (Y'.site s G').IsBetween d) :
    (Y.site s G).IsBetween d where
  lt := hd.lt
  mono := hd.mono
  left j q hq := hd.left j q (biUnion_mono subset_rfl (fun β _ => hP β) hq)
  right j q hq := hd.right j q (biUnion_mono subset_rfl (fun β _ => hP β) hq)

/-- **Sheets over the same surfaces have a common one**, with given lines. -/
theorem exists_isSurface {Z₁ Z₂ Z₃ : Stack b} {Y₁ : Colouring Z₁ m} {Y₂ : Colouring Z₂ m}
    {Y₃ : Colouring Z₃ m} (h₂ : Y₁.bordism 0 = Y₂.bordism 0) (h₃ : Y₁.bordism 0 = Y₃.bordism 0)
    {G₁ : Y₁.Ground} {G₂ : Y₂.Ground} {G₃ : Y₃.Ground} {a : ℕ} {s : Fin m → (⦋a⦌ ⟶ ⦋1⦌)}
    {d : Fin (a + 1) → ℝ × ℝ} (d₁ : (Y₁.site s G₁).IsBetween d) (d₂ : (Y₂.site s G₂).IsBetween d)
    (d₃ : (Y₃.site s G₃).IsBetween d) : ∃ c, (Z₁.over (Y₁.site s G₁)).IsSurface c ∧
      (Z₂.over (Y₂.site s G₂)).IsSurface c ∧ (Z₃.over (Y₃.site s G₃)).IsSurface c := by
  let Y : Colouring Z₁ m := (Y₁.inter h₂).inter (Y' := Y₃) h₃
  obtain ⟨u, C, hu⟩ := Stack.exists_over (Z := Z₁) (isBetween_site_of_subset (Y := Y)
    (G := Y.wholePlate) (fun β => inter_subset_left.trans inter_subset_left) d₁) Y.isInside_iUnion
  exact ⟨_, isSurface_of_subset (Y := Y) (Y' := Y₁) rfl
      (fun β => inter_subset_left.trans inter_subset_left) G₁.2.2 hu d₁,
    isSurface_of_subset (Y := Y) h₂ (fun β => inter_subset_left.trans inter_subset_right) G₂.2.2 hu
      d₂,
    isSurface_of_subset (Y := Y) h₃ (fun β => inter_subset_right) G₃.2.2 hu d₃⟩

/-- The lines of the bounding circle run outside all pits. -/
theorem isBetween_site (Y : Colouring Z m) (G : Y.Ground) :
    (Y.site (fun _ => 𝟙 ⦋1⦌) G).IsBetween ![(0, 1 / 4), (3 / 4, 1)] where
  lt := Fin.forall_fin_two.2 ⟨by norm_num, by norm_num⟩
  mono := Fin.monotone_iff_le_succ.2 fun i => by
    obtain rfl := Fin.fin_one_eq_zero i
    exact ⟨by norm_num, by norm_num⟩
  left j q hq := by
    obtain ⟨β, hj, hq'⟩ := mem_iUnion₂.1 hq
    obtain rfl : j = 1 := hj
    exact (mem_Ioo_of_mem_plate (Y.subset β hq')).2
  right j q hq := by
    obtain ⟨β, hj, hq'⟩ := mem_iUnion₂.1 hq
    obtain rfl : j = 0 := hj
    exact (mem_Ioo_of_mem_plate (Y.subset β hq')).1

end Colouring

/-- The bordism `s` as the surface of a height, with pits round its colours. -/
structure Chart (s : (Discs.Bord m b).Obj) where
  /-- The height. -/
  stack : Stack b
  /-- The pits. -/
  colouring : Colouring stack m
  bordism_eq : colouring.bordism 0 = s
  /-- The part of the plane that the sheets pass. -/
  ground : colouring.Ground

/-- The sheets over the surface. -/
abbrev Chart.Sheets {s : (Discs.Bord 1 b).Obj} (i : Chart s) : Type := i.colouring.Sheets i.ground

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {f : PBordFrGamma 3 3 ⟶ R}
  {x : (R.obj (1 : ℕ)).Obj} {M : ℕ} (h₀ : ∀ K L, Subsingleton (((R.obj (0 : ℕ)).obj K).obj L))
  (hf : IsConstantOnSheets f x) (hc : IsConstantOnClusters f M) (hM : 1 ≤ M)

/-- **The labels of all sheets over a surface with states.** -/
def sheetCover (s : (Discs.Bord 1 b).Obj) :
    SimplexCover (Chart s) ((∀ i, Fin (steps 1 (b + 1) i + 1) → ℝ × ℝ) × (ℝ × ℝ → ℝ)) (Fill f s)
      ((labelledWells b).space x ⦋1⦌) where
  carrier i := (i.stack.over (i.colouring.site (fun _ => 𝟙 ⦋1⦌) i.ground)).space.carrier
  family i := i.colouring.labels h₀ hf hc hM i.bordism_eq i.ground
  agree {i j _} _ _ h := Colouring.labels_congr h₀ hf hc hM _ _
    (Stack.cell_floor_congr _ _ h rfl fun _ _ =>
      Colouring.total_iff_of_bordism_eq (i.bordism_eq.trans j.bordism_eq.symm))
    (Stack.cell_sheet_congr _ _ h)
  exists_mem i j k := Colouring.exists_isSurface (i.bordism_eq.trans j.bordism_eq.symm)
    (i.bordism_eq.trans k.bordism_eq.symm) (i.colouring.isBetween_site _)
    (j.colouring.isBetween_site _) (k.colouring.isBetween_site _)

end AdditionalLemmas.CircleCore

end
