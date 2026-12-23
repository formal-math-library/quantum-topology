/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.Geometry.Levels
import Canon.Lemmas.CircleCore.Geometry.Part
import Canon.Lemmas.CircleCore.Labels.WellCells

/-!
# Planar sheets with wells

A sheet with pits that it passes in its last step is a sheet with wells.

## Main definitions

* `AdditionalLemmas.CircleCore.Pits.wellCell`: families of planar sheets with wells.
* `AdditionalLemmas.CircleCore.Pits.lower`: the surfaces in the wells, if they are the same in all
members. -/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherFusion Set
open scoped ContDiff Topology

noncomputable section

namespace AdditionalLemmas.CircleCore.Pits

variable {a b l : ℕ} (G : Pits (steps a (b + 1)))

/-- The sheet passes the pits in its last step. -/
structure IsWell : Prop where
  low : ∀ q ∈ G.pit, q ∈ G.low (Fin.last (b + 1)) ∩ (G.level (Fin.last (b + 1))).below
  high : ∀ q ∈ G.pit, q ∈ G.high (Fin.last b).castSucc

variable {G} (hG : G.IsWell) (u : Fin (l + 1) → G.space.carrier)

/-- The plain sheet beside the lower part of the pits. -/
def line : Sheet (steps a b) l :=
  G.outer u (levelMap a (SimplexCategory.δ (Fin.last (b + 1))))

variable {N : PlanarFamily 1 (steps a b) l} (hI : N.I = (line u).I)
  (hN : IsIn G.pit ((G.space.simplex u).h 0) N)

include hG in
theorem IsWell.reached (q : ℝ × ℝ) (hq : q ∈ G.pit) :
    q ∈ G.left (levelMap a (SimplexCategory.δ (Fin.last (b + 1))) 0 0) ∨
      q ∈ G.right (levelMap a (SimplexCategory.δ (Fin.last (b + 1))) 0 (Fin.last _)) ∨
        q ∈ G.high (levelMap a (SimplexCategory.δ (Fin.last (b + 1))) 1 (Fin.last _)) :=
  .inr (.inr (Fin.succAbove_last_apply (Fin.last b) ▸ hG.high q hq :
    q ∈ G.high ((Fin.last (b + 1)).succAbove (Fin.last b))))

/-- The plain sheet beside the surfaces in the pits. -/
def floor : PlanarFamily 2 (steps a b) l :=
  beside (line u).toFamily N hI (isBeside_outer u _ hG.reached hI hN)

include hI hN in
/-- The surfaces do not meet the lines. -/
theorem ne_of_mem_line (v : ⦋0⦌ ⟶ ⦋a⦌) (β : Fin 1) (s : ExtSimplex l) (y : ℝ) (t : Fin 3 → ℝ)
    (ht : (t, s) ∈ boxFamily fun i => ((line u).I i).reindex (columnMap v b i)) :
    N.h β (s.1, y, t 0) ≠ t 1 := fun e => by
  have h := (hN s y t (hI ▸ fun i => ⟨(((line u).I i).a_mono _ _ (Fin.zero_le _) s).trans_lt
    (ht i).1, (ht i).2.trans_le (((line u).I i).b_mono _ _ (Fin.le_last _) s)⟩)).1 ⟨β, e⟩
  have H : G.IsSurface (G.space.mix u s).1 := (G.space.mix u s).2
  have ht0 : t 0 ∈ Ioo ((G.space.mix u s).1.1 0 (v.toOrderHom 0)).1
    ((G.space.mix u s).1.1 0 (v.toOrderHom 0)).2 := ht 0
  exact H.notMem (q := (y, t 0)) ⟨ht0.1.le, ht0.2.le⟩ h.1

/-- **Families of planar sheets with wells.** -/
def wellCell : WellCell a b l where
  sheet := (G.space.simplex u).toTuple
  floor := (floor hG u hI hN).toTuple
  fold := (toTuple_reindex_eq_fold u _ hG.reached hI hN fun β => by fin_cases β <;> rfl).symm
  line := by
    have h : StableStrTuple.gamma (SegalGamma.segalMorphism 2 0).hom.toFun
        (floor hG u hI hN).toTuple = (line u).toFamily.toTuple :=
      toTuple_beside_head _ _ _ _ rfl fun β => by fin_cases β; rfl
    exact h ▸ isPlain_toTuple (a := a) (b := b) _
  top := by
    have h := toTuple_reindex_eq_outer u (levelMap a (SimplexCategory.const ⦋0⦌ ⦋b + 1⦌
      (Fin.last (b + 1)))) fun q hq => .inr (.inr (.inl (hG.low q hq)))
    exact h ▸ isPlain_toTuple (a := a) (b := 0) _
  sheet_wall v := by
    have h := toTuple_reindex_eq_outer u (columnMap v (b + 1)) fun q hq =>
      (G.left_or_right _ q hq).imp_right .inl
    exact h ▸ isPlain_toTuple (a := 0) (b := b + 1) _
  floor_wall v := ⟨(line u).reindex (columnMap v b), (toTuple_beside_reindex (line u).toFamily N hI
    _ (columnMap v b) rfl (ne_of_mem_line u hI hN v)).symm⟩

theorem base_wellCell : (wellCell hG u hI hN).base = N.toTuple :=
  toTuple_beside_tail _ _ _ _ rfl fun β => by fin_cases β; rfl

/-- In all members the pits contain the surface `M`, as long as the sheet has not passed them. -/
structure IsOver (G : Pits (steps a (b + 1))) (M : ℝ × ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ M
  regular : ∀ c, G.IsSurface c → ∀ (j : Fin (b + 1)) q,
    M q ∈ Icc (c.1 1 j.castSucc).1 (c.1 1 j.castSucc).2 → ∃ v, fderiv ℝ M q v ≠ 0
  agree : ∀ c, G.IsSurface c → Agree G.pit M (c.1 1 0).1 (c.1 1 (Fin.last b).castSucc).2 c.2
  gt : ∀ c, G.IsSurface c → ∀ q ∉ G.pit, (c.1 1 (Fin.last b).castSucc).2 < M q

variable {M : ℝ × ℝ → ℝ} (hM : G.IsOver M)

theorem δ_last_apply (j : Fin (b + 1)) :
    levelMap a (SimplexCategory.δ (Fin.last (b + 1))) 1 j = j.castSucc :=
  Fin.succAbove_last_apply j

/-- The cuts of the lower part. -/
theorem line_levels (j : Fin (b + 1)) (s : ExtSimplex l) :
    ((line u).I 1).a j s = ((G.space.mix u s).1.1 1 j.castSucc).1 ∧
      ((line u).I 1).b j s = ((G.space.mix u s).1.1 1 j.castSucc).2 := by
  rw [← δ_last_apply (a := a)]
  exact ⟨rfl, rfl⟩

/-- The levels of the lower part. -/
theorem box_line {s : ExtSimplex l} {t : Fin 3 → ℝ} (ht : (t, s) ∈ boxFamily (line u).I) :
    t 1 ∈ Ioo ((G.space.mix u s).1.1 1 0).1 ((G.space.mix u s).1.1 1 (Fin.last b).castSucc).2 :=
  ⟨(line_levels u 0 s).1.symm.trans_lt (ht 1).1, (ht 1).2.trans_eq (line_levels u (Fin.last b) s).2⟩

include hM in
/-- In the lower part the surface and the sheet agree over the pits, and there is nothing
elsewhere. -/
theorem IsOver.isIn {s : ExtSimplex l} {x : ℝ} {t : Fin 3 → ℝ}
    (ht : (t, s) ∈ boxFamily (line u).I) :
    M (x, t 0) = t 1 ↔ (x, t 0) ∈ G.pit ∧ (G.space.mix u s).1.2 (x, t 0) = t 1 := by
  have H : G.IsSurface (G.space.mix u s).1 := (G.space.mix u s).2
  have ht1 := box_line u ht
  by_cases hq : (x, t 0) ∈ G.pit
  · exact ((hM.agree _ H).eq_iff hq ⟨ht1.1.le, ht1.2.le⟩).symm.trans (and_iff_right hq).symm
  · exact iff_of_false (fun e => (hM.gt _ H _ hq).not_gt (e.trans_lt ht1.2)) fun e => hq e.1

/-- The surfaces in the pits, with the cuts of the sheets. -/
def lower : PlanarFamily 1 (steps a b) l where
  I := (line u).I
  h _ y := M y.2
  contDiff _ := hM.contDiff.comp contDiff_snd
  bounded := ⟨G.R, fun _ s x t ht hx => G.bounded _ ((hM.isIn u ht).1 hx).1⟩
  disjoint _ _ _ _ _ _ _ _ := Subsingleton.elim _ _
  cut_zero _ j s x t ht hx hj := by
    have H : G.IsSurface (G.space.mix u s).1 := (G.space.mix u s).2
    exact absurd ((hM.isIn u ht).1 hx).1 (H.notMem (j := j) (q := (x, t 0)) hj)
  cut_one _ j s x t ht hx hj := by
    have H : G.IsSurface (G.space.mix u s).1 := (G.space.mix u s).2
    exact hM.regular _ H j (x, t 0) (hx.symm ▸
      ⟨(line_levels u j s).1.symm.trans_le hj.1, hj.2.trans_eq (line_levels u j s).2⟩)

include hM in
theorem IsOver.isIn_lower : IsIn G.pit ((G.space.simplex u).h 0) (lower u hM) := fun s x t ht => by
  refine (exists_const (Fin 1)).trans ((hM.isIn u ht).trans (and_congr_right fun _ => ?_))
  rw [G.space.mix_apply]
  rfl

/-- **Families of sheets over a surface.** -/
def sheetCell : WellCell a b l :=
  wellCell hG u (N := lower u hM) rfl (hM.isIn_lower u)

theorem base_sheetCell : (sheetCell hG u hM).base = (lower u hM).toTuple :=
  base_wellCell _ _ _ _

/-- The members of the floor. -/
theorem gamma_floor_sheetCell (i : Fin 2) :
    StableStrTuple.gamma (SegalGamma.segalMorphism 2 i).hom.toFun (sheetCell hG u hM).floor =
      (![(line u).toFamily, lower u hM] i).toTuple := by
  fin_cases i
  · exact toTuple_beside_head _ _ _ _ rfl fun β => by fin_cases β; rfl
  · exact toTuple_beside_tail _ _ _ _ rfl fun β => by fin_cases β; rfl

section Spatial

variable {l' : ℕ} {ι : Fin (l' + 1) → Fin (l + 1)} (hι : ι.Injective)

include hι

theorem spatial_outer {k' : Fin 3 → ℕ} (g : ∀ i, Fin (k' i + 1) →o Fin (steps a (b + 1) i + 1)) :
    (outer u g).spatial ι = outer (u ∘ ι) g := by
  have hm (s) : G.space.mix u (ExtSimplex.map ι s) = G.space.mix (u ∘ ι) s :=
    Subtype.ext (ExtSimplex.sum_mixWeight_pushforward hι s.1 fun i => (u i).1)
  exact Sheet.ext (funext fun i => IntSimplex.ext
      (funext fun j => funext fun s => congrArg (fun c => (c.1.1 i (g i j)).1) (hm s))
      (funext fun j => funext fun s => congrArg (fun c => (c.1.1 i (g i j)).2) (hm s)))
    (funext fun s => congrArg (fun c : G.space.carrier => G.position c.1.2) (hm s))
    (funext fun s => congrArg (fun c : G.space.carrier => G.slope c.1.2) (hm s))

/-- Faces of families of sheets. -/
theorem spatial_sheet : StableStrTuple.spatial ι (sheetCell hG u hM).sheet =
    (sheetCell hG (u ∘ ι) hM).sheet :=
  G.space.toTuple_simplex_spatial u hι

/-- Faces of the lower parts. -/
theorem spatial_floor : StableStrTuple.spatial ι (sheetCell hG u hM).floor =
    (sheetCell hG (u ∘ ι) hM).floor := by
  have hl : (line u).spatial ι = line (u ∘ ι) := spatial_outer u hι _
  refine ext_of_members fun i => ?_
  refine (StableStrTuple.gamma_spatial _ _ _).trans
    (Eq.trans ?_ (gamma_floor_sheetCell _ _ _ i).symm)
  refine (congrArg _ (gamma_floor_sheetCell hG u hM i)).trans ?_
  fin_cases i
  · exact ((line u).toTuple_spatial ι).trans (congrArg (fun T => T.toFamily.toTuple) hl)
  · exact (PlanarFamily.toTuple_spatial (lower u hM) ι).trans
      (toTuple_eq_of_iff (congrArg Sheet.I hl) fun s x t ht => Iff.rfl)

end Spatial

section Part

variable {a' b' : ℕ} {G' : Pits (steps a' (b' + 1))}
  {g : ∀ i, Fin (steps a' (b' + 1) i + 1) →o Fin (steps a (b + 1) i + 1)} (hP : G.IsPart g G')
  (hG' : G'.IsWell) {M' : ℝ × ℝ → ℝ} (hM' : G'.IsOver M')

/-- The lower part of a part of a sheet. -/
theorem IsPart.floor {g₀ : ∀ i, Fin (steps a' b' i + 1) →o Fin (steps a b i + 1)}
    (hg : ∀ i, (levelMap a (SimplexCategory.δ (Fin.last (b + 1))) i).comp (g₀ i) =
      (g i).comp (levelMap a' (SimplexCategory.δ (Fin.last (b' + 1))) i))
    (h : ∀ (s : ExtSimplex l) (x : ℝ) (t : Fin 3 → ℝ),
      (t, s) ∈ boxFamily (line fun r => hP.map (u r)).I → (M (x, t 0) = t 1 ↔ M' (x, t 0) = t 1)) :
    StableStrTuple.reindex g₀ (sheetCell hG u hM).floor =
      (sheetCell hG' (fun r => hP.map (u r)) hM').floor := by
  have hl : (line u).reindex g₀ = line fun r => hP.map (u r) :=
    (congrArg (outer u) (funext hg)).trans (hP.outer_map u _).symm
  refine ext_of_members fun i => ?_
  refine (StableStrTuple.gamma_reindex _ _ _).trans
    (Eq.trans ?_ (gamma_floor_sheetCell _ _ _ i).symm)
  refine (congrArg _ (gamma_floor_sheetCell hG u hM i)).trans ?_
  fin_cases i
  · exact ((line u).toTuple_reindex g₀).trans (congrArg (fun T => T.toFamily.toTuple) hl)
  · refine (PlanarFamily.toTuple_reindex (lower u hM) g₀).trans
      (toTuple_eq_of_iff (congrArg Sheet.I hl) fun s x t ht => h s x t (hl ▸ ht))

end Part

end AdditionalLemmas.CircleCore.Pits

end
