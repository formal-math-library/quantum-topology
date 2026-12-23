/-
Chains of planar surfaces in several colours, with circles round discs at their cuts.
-/
import Canon.Lemmas.Bordism.Higher.CircleLoop
import Canon.Lemmas.CircleCore.Ring.SlidePath
import Canon.Lemmas.HigherFusion.GappedBoundary.PlanarStates

/-!
# Chains of planar surfaces

A chain of planar surfaces in `m` colours is cut at some levels. There the surfaces of every colour
consist of circles round given discs. Between the levels they are free, and so the surfaces with
given circles form a convex set.

## Main definitions

* `AdditionalLemmas.CircleCore.Circles m a`: discs in `m` colours at `a + 1` levels.
* `AdditionalLemmas.CircleCore.Circles.cell`: the surfaces over a simplex of heights.

## Main results

* `AdditionalLemmas.CircleCore.Circles.map_cell`, `AdditionalLemmas.CircleCore.Circles.fold_cell`: selected
  levels, and changes of colours.
* `AdditionalLemmas.CircleCore.Circles.exists_slide`: surfaces without critical points are identities up
  to a path.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherCat.NUpleSimplicialSpace
open HigherFusion Set

open scoped ContDiff Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

open Discs

variable {m m' a a' l l' : ℕ}

/-- The cuts of chains of surfaces: those of the bounding circle in the directions `0` and `2`, and
from `c j` to `c j + 1` in the direction `1`. -/
def levelCuts (c : Fin (a + 1) → ℝ) (hc : Monotone c) (l : ℕ) : ∀ i : Fin 3,
    IntSimplex ((consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋a⦌, zeroIndex 1)) i).len l
  | 0 => IntSimplex.constPair l 0 (1 / 4) (3 / 4) 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  | 1 =>
    { a j _ := c j
      b j _ := c j + 1
      smooth_a _ := ExtSimplex.isSmooth_const _
      smooth_b _ := ExtSimplex.isSmooth_const _
      lt _ _ := lt_add_one _
      a_mono _ _ h _ := hc h
      b_mono _ _ h _ := add_le_add_left (hc h) 1 }
  | 2 => IntSimplex.const 0 l 0 1 one_pos

/-- Empty tuples are cells of the unit. -/
theorem mem_unitCells_of_forall_eq_empty {b : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ}
    {k : (Fin 1 → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (x : (((grids (PBordFrGamma 3 3)).obj (m, b)).obj k).obj l) (hx : ∀ β, x.1.2 β = ∅) :
    x ∈ (unitCells (PBordFrGamma 3 3) (m, b) k).obj l := by
  refine ⟨StableStrTuple.empty _ _ 3 0 x.1.1, ?_⟩
  refine (congrArg (fun t => (t.app k).app l (StableStrTuple.empty _ _ 3 0 x.1.1))
    (grids_map_gamma (PBordFrGamma 3 3) (SegalGamma.unitHom m) b.1 b.2)).trans ?_
  refine (StableStrTuple.empty_gamma _ _ _).trans (Subtype.ext (Prod.ext rfl (funext fun β => ?_)))
  exact (hx β).symm

/-- The sides of planar surfaces that lie between the two lines of the bounding circle. -/
theorem side_toTuple_mem_unitCells (P : PlanarFamily m (fun i =>
      ((consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋a⦌, zeroIndex 1)) i).len) l)
    (hP : ∀ (β : Fin m) (s : ExtSimplex l) (x : ℝ) (t : Fin 3 → ℝ), (t, s) ∈ boxFamily P.I →
      P.h β (s.1, x, t 0) = t 1 → (P.I 0).b (0 : Fin 2) s ≤ t 0 ∧ t 0 ≤ (P.I 0).a (1 : Fin 2) s)
    {z : ((Bord m a).obj (op (zeroIndex 1))) _⦋l⦌} (hz : P.toTuple = z) (i : Fin 2) :
    ((gridsMap (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 _)).app _).app _ z ∈
      (unitCells (PBordFrGamma 3 3) _ _).obj _ := by
  let ψ (i' : Fin 3) := ((consFunctor 2).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i ×ₘ
    𝟙 ((consFunctor 1).obj (⦋a⦌, zeroIndex 1))) i').toOrderHom
  have e := (congrArg (fun t => (t.app _).app _ z) (grids_map_left (PBordFrGamma 3 3) m
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op (op ⦋a⦌))).trans
      ((congrArg (StableStrTuple.reindex ψ) hz.symm).trans (P.toTuple_reindex ψ))
  refine Set.mem_of_eq_of_mem e (mem_unitCells_of_forall_eq_empty _ fun β =>
    eq_empty_iff_forall_notMem.2 fun z hz => ?_)
  obtain ⟨x, u, ⟨⟨hx, hx'⟩, -⟩, -⟩ := (P.reindex ψ).mem_graphInf.1 hz
  have h₁ := hP β x.2.2 (x.1 0) x.2.1 (boxFamily_reindex_subset P.I ψ hx') hx
  have h₂ := hx' 0
  fin_cases i
  · exact (h₂.2.trans_le h₁.1).false
  · exact (h₁.2.trans_lt h₂.1).false

/-- **Discs in `m` colours at `a + 1` levels**: at each level the discs of different colours are
disjoint, and all of them lie in the bounding disc. -/
structure Circles (m a : ℕ) where
  /-- The discs of a colour at a level. -/
  discs : Fin m → Fin (a + 1) → Set ((ℝ × ℝ) × ℝ × ℝ)
  /-- The levels. -/
  level : Fin (a + 1) → ℝ
  mono : Monotone level
  inside {β j q} : q ∈ region (discs β j) → circleHeight q < 9 / 8
  disjoint {β β' j q} : q ∈ region (discs β j) → q ∈ region (discs β' j) → β = β'

namespace Circles

/-- The surfaces with the given circles, as heights over the plane. -/
structure IsHeight (T : Circles m a) (h : Fin m → ℝ × ℝ → ℝ) : Prop where
  contDiff β : ContDiff ℝ ∞ (h β)
  isCut β j : IsCut (fun d : T.discs β j => discHeight d.1) (T.level j) (h β)

variable {T : Circles m a} {h : Fin (l + 1) → Fin m → ℝ × ℝ → ℝ}

theorem IsHeight.mem_region {h : Fin m → ℝ × ℝ → ℝ} (H : T.IsHeight h) {β j q}
    (hq : h β q < T.level j + 1) : q ∈ region (T.discs β j) := by
  by_contra hq'
  refine hq.not_gt ((H.isCut β j).above fun d => ?_)
  by_contra! hd
  exact hq' ⟨d.1, d.2, hd⟩

/-- Convex combinations of surfaces with the given circles. -/
theorem isHeight_sum (H : ∀ i, T.IsHeight (h i)) {w : Fin (l + 1) → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) : T.IsHeight fun β q => ∑ i, w i * h i β q where
  contDiff β := ContDiff.sum fun i _ => contDiff_const.mul ((H i).contDiff β)
  isCut β j := by
    have := IsCut.sum (c := fun _ => T.level j) (fun i => (H i).isCut β j) hw hs
    rwa [← Finset.sum_mul, hs, one_mul] at this

/-- Up to the last level the surfaces over a simplex lie over the bounding disc. -/
theorem circleHeight_lt (H : ∀ i, T.IsHeight (h i)) {β : Fin m} {s : ExtSimplex l} {q : ℝ × ℝ}
    (hq : ∑ i, ExtSimplex.mixWeight i s.1 * h i β q < T.level (Fin.last a) + 1) :
    circleHeight q < 9 / 8 :=
  T.inside ((isHeight_sum H (fun i => ExtSimplex.mixWeight_nonneg i s.1)
    (ExtSimplex.sum_mixWeight s)).mem_region hq)

/-- The surfaces over a simplex with given vertices. -/
def family (T : Circles m a) (h : Fin (l + 1) → Fin m → ℝ × ℝ → ℝ) (H : ∀ i, T.IsHeight (h i)) :
    PlanarFamily m (fun i =>
      ((consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋a⦌, zeroIndex 1)) i).len) l :=
  have H' (s : ExtSimplex l) := isHeight_sum H (fun i => ExtSimplex.mixWeight_nonneg i s.1)
    (ExtSimplex.sum_mixWeight s)
  have hI {t : Fin 3 → ℝ} {s : ExtSimplex l}
      (ht : (t, s) ∈ boxFamily (levelCuts T.level T.mono l)) : t 1 < T.level (Fin.last a) + 1 :=
    (ht 1).2
  have hin {β : Fin m} {s : ExtSimplex l} {x : ℝ} {t : Fin 3 → ℝ}
      (ht : (t, s) ∈ boxFamily (levelCuts T.level T.mono l))
      (h₁ : ∑ i, ExtSimplex.mixWeight i s.1 * h i β (x, t 0) = t 1) :
      64 * (x ^ 2 + (t 0 - 1 / 2) ^ 2) - 1 / 2 < 9 / 8 :=
    circleHeight_lt H (h₁.trans_lt (hI ht))
  { I := levelCuts T.level T.mono l
    h β y := ∑ i, ExtSimplex.mixWeight i y.1 * h i β y.2
    contDiff β := ContDiff.sum fun i _ => ((ExtSimplex.contDiff_mixWeight i).comp contDiff_fst).mul
      (((H i).contDiff β).comp contDiff_snd)
    bounded := ⟨1, fun β s x t ht h₁ => abs_le_of_sq_le_sq (by nlinarith [hin ht h₁]) one_pos.le⟩
    disjoint β β' s x t ht h₁ h₂ := T.disjoint ((H' s).mem_region (h₁.trans_lt (hI ht)))
      ((H' s).mem_region (h₂.trans_lt (hI ht)))
    cut_zero β j s x t ht h₁ h₂ := by
      have h₃ := hin ht h₁
      exfalso
      change Fin 2 at j
      fin_cases j
      · have h₄ : t 0 ≤ 1 / 4 := h₂.2
        nlinarith
      · have h₄ : 3 / 4 ≤ t 0 := h₂.1
        nlinarith
    cut_one β j s x t ht h₁ h₂ := ((H' s).isCut β j).exists_fderiv_ne_zero
      (fun d => (contDiff_discHeight d.1).continuous)
      (fun d q hq => exists_fderiv_discHeight_ne_zero (by linarith [hq.1]))
      (h₂.1.trans_eq h₁.symm) (h₁.trans_le h₂.2) }

/-- The surfaces over a simplex, as framed bordisms. -/
def cell (T : Circles m a) (h : Fin (l + 1) → Fin m → ℝ × ℝ → ℝ) (H : ∀ i, T.IsHeight (h i)) :
    ((Bord m a).obj (op (zeroIndex 1))) _⦋l⦌ :=
  (T.family h H).toTuple

/-- Surfaces with the same levels and graphs. -/
theorem cell_eq {T' : Circles m a} {h' : Fin (l + 1) → Fin m → ℝ × ℝ → ℝ}
    (H : ∀ i, T.IsHeight (h i)) (H' : ∀ i, T'.IsHeight (h' i)) (hT : T.level = T'.level)
    (hh : ∀ (s : ExtSimplex l) β q t, T.level 0 < t → t < T.level (Fin.last a) + 1 →
      (∑ i, ExtSimplex.mixWeight i s.1 * h i β q = t ↔
        ∑ i, ExtSimplex.mixWeight i s.1 * h' i β q = t)) : T.cell h H = T'.cell h' H' := by
  have hI : (T.family h H).I = (T'.family h' H').I := by
    change levelCuts _ _ _ = levelCuts _ _ _
    congr
  refine PlanarFamily.toTuple_eq hI fun β => Set.ext fun x => ?_
  refine (and_congr Iff.rfl (by rw [hI])).trans (and_congr_left fun hx => ?_)
  exact hh x.2.2 β _ _ (hI ▸ hx 1).1 (hI ▸ hx 1).2

/-- Selected levels. -/
@[simps]
def select (T : Circles m a) (g : Fin (a' + 1) →o Fin (a + 1)) : Circles m a' where
  discs β j := T.discs β (g j)
  level j := T.level (g j)
  mono := T.mono.comp g.monotone
  inside := T.inside
  disjoint := T.disjoint

theorem IsHeight.select {h : Fin m → ℝ × ℝ → ℝ} (H : T.IsHeight h)
    (g : Fin (a' + 1) →o Fin (a + 1)) : (T.select g).IsHeight h :=
  ⟨H.contDiff, fun β j => H.isCut β (g j)⟩

/-- The structure maps in the direction `1`. -/
theorem map_cell (H : ∀ i, T.IsHeight (h i)) (g : ⦋a'⦌ ⟶ ⦋a⦌) :
    ((gridsMap (𝟙 _) (𝟙 _) g).app _).app _ (T.cell h H) =
      (T.select g.toOrderHom).cell h fun i => (H i).select _ := by
  refine (congrArg (fun t => (t.app _).app _ (T.cell h H))
    (grids_map_right (PBordFrGamma 3 3) m (op ⦋1⦌) g.op)).trans ?_
  let ψ (i : Fin 3) :=
    ((consFunctor 2).map (𝟙 ⦋1⦌ ×ₘ (consFunctor 1).map (g ×ₘ 𝟙 (zeroIndex 1))) i).toOrderHom
  have hI : ((T.family h H).reindex ψ).I =
      ((T.select g.toOrderHom).family h fun i => (H i).select _).I :=
    funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  exact (PlanarFamily.toTuple_reindex (T.family h H) ψ).trans (PlanarFamily.toTuple_eq hI fun β =>
    Set.ext fun x => and_congr Iff.rfl (by rw [hI]))

/-- **Changes of colours**: the surfaces of a new colour are the unions of the old ones. -/
theorem fold_cell {T' : Circles m' a} {h' : Fin (l + 1) → Fin m' → ℝ × ℝ → ℝ}
    (H : ∀ i, T.IsHeight (h i)) (H' : ∀ i, T'.IsHeight (h' i)) (γ : Fin m → Fin (m' + 1))
    (hT : T.level = T'.level)
    (hh : ∀ (s : ExtSimplex l) j q t, T.level 0 < t → t < T.level (Fin.last a) + 1 →
      (∑ i, ExtSimplex.mixWeight i s.1 * h' i j q = t ↔
        ∃ β, γ β = j.succ ∧ ∑ i, ExtSimplex.mixWeight i s.1 * h i β q = t)) :
    ((gridsMap (SegalGamma.ofFun γ) (𝟙 _) (𝟙 _)).app _).app _ (T.cell h H) = T'.cell h' H' := by
  refine (congrArg (fun t => (t.app _).app _ (T.cell h H))
    (grids_map_gamma (PBordFrGamma 3 3) (SegalGamma.ofFun γ) (op ⦋1⦌) (op ⦋a⦌))).trans ?_
  have hI : (T.family h H).I = (T'.family h' H').I := by
    change levelCuts _ _ _ = levelCuts _ _ _
    congr
  refine PlanarFamily.toTuple_gamma (T.family h H) (Fin.cases 0 γ) (T'.family h' H') hI fun j =>
    Set.ext fun x => ?_
  rw [mem_iUnion₂]
  constructor
  · rintro ⟨hx, hx'⟩
    rw [← hI] at hx'
    obtain ⟨β, hβ, e⟩ := (hh x.2.2 j _ _ (hx' 1).1 (hx' 1).2).1 hx
    exact ⟨β, hβ, e, hx'⟩
  · rintro ⟨β, hβ, hx, hx'⟩
    exact ⟨(hh x.2.2 j _ _ (hx' 1).1 (hx' 1).2).2 ⟨β, hβ, hx⟩, hI ▸ hx'⟩

/-- The sides of chains of surfaces are the unit. -/
theorem side_cell_mem_unitCells (H : ∀ i, T.IsHeight (h i)) (i : Fin 2) :
    ((gridsMap (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 _)).app _).app _ (T.cell h H) ∈
      (unitCells (PBordFrGamma 3 3) _ _).obj _ := by
  refine side_toTuple_mem_unitCells (T.family h H) (fun β s x t ht hx => ?_) rfl i
  have h₁ : 64 * (x ^ 2 + (t 0 - 1 / 2) ^ 2) - 1 / 2 < 9 / 8 :=
    circleHeight_lt H (hx.trans_lt (ht 1).2)
  change 1 / 4 ≤ t 0 ∧ t 0 ≤ 3 / 4
  constructor <;> nlinarith

section Bordism

variable {h : Fin m → ℝ × ℝ → ℝ} (H : T.IsHeight h)

theorem sum_mixWeight_mul (s : ExtSimplex 0) (x : ℝ) :
    ∑ i : Fin 1, ExtSimplex.mixWeight i s.1 * x = x := by
  rw [← Finset.sum_mul, ExtSimplex.sum_mixWeight, one_mul]

/-- A chain of surfaces, as a chain of framed bordisms. -/
def bordism (T : Circles m a) (h : Fin m → ℝ × ℝ → ℝ) (H : T.IsHeight h) : (Bord m a).Obj :=
  T.cell (fun _ : Fin 1 => h) fun _ => H

/-- Chains with the same levels and graphs. -/
theorem bordism_congr {T' : Circles m a} {h' : Fin m → ℝ × ℝ → ℝ} (H' : T'.IsHeight h')
    (hT : T.level = T'.level) (hh : ∀ β q t, T.level 0 < t → t < T.level (Fin.last a) + 1 →
      (h β q = t ↔ h' β q = t)) : T.bordism h H = T'.bordism h' H' :=
  cell_eq _ _ hT fun s β q t h₀ h₁ => by
    rw [sum_mixWeight_mul, sum_mixWeight_mul]
    exact hh β q t h₀ h₁

/-- Selected levels of a chain. -/
theorem map_bordism (g : ⦋a'⦌ ⟶ ⦋a⦌) : objMap (gridsMap (𝟙 _) (𝟙 _) g) (T.bordism h H) =
    (T.select g.toOrderHom).bordism h (H.select _) :=
  map_cell _ g

/-- Changes of colours of a chain. -/
theorem fold_bordism {T' : Circles m' a} {h' : Fin m' → ℝ × ℝ → ℝ} (H' : T'.IsHeight h')
    (γ : Fin m → Fin (m' + 1)) (hT : T.level = T'.level)
    (hh : ∀ j q t, T.level 0 < t → t < T.level (Fin.last a) + 1 →
      (h' j q = t ↔ ∃ β, γ β = j.succ ∧ h β q = t)) :
    objMap (gridsMap (SegalGamma.ofFun γ) (𝟙 _) (𝟙 _)) (T.bordism h H) = T'.bordism h' H' :=
  fold_cell _ _ γ hT fun s j q t h₀ h₁ => ((Eq.congr_left (sum_mixWeight_mul s _)).trans
    (hh j q t h₀ h₁)).trans (exists_congr fun _ =>
      and_congr_right' (Eq.congr_left (sum_mixWeight_mul s _)).symm)

end Bordism

section Slide

variable {T : Circles m 1} {h : Fin m → ℝ × ℝ → ℝ}

/-- **Surfaces without critical points are identities up to a path.** -/
theorem exists_slide (H : T.IsHeight h)
    (hr : ∀ β q, T.level 0 ≤ h β q → ∃ v, fderiv ℝ (h β) q v ≠ 0) :
    ∃ γ : SSet.Edge (T.bordism h H) (objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.σ 0))
        (objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ 0)) (T.bordism h H))),
      ∀ i : Fin 2, ((gridsMap (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 _)).app _).app _ γ.edge ∈
        (unitCells (PBordFrGamma 3 3) _ _).obj _ := by
  let P := T.family (fun _ : Fin 1 => h) fun _ => H
  have hP : P.IsRegular := by
    intro β s x t ht hx
    have hs := ExtSimplex.sum_mixWeight s
    rw [Fin.sum_univ_one] at hs
    have e (q) : P.h β (s.1, q) = h β q := by
      change ∑ i, ExtSimplex.mixWeight i s.1 * h β q = _
      rw [Fin.sum_univ_one, hs, one_mul]
    rw [e] at hx
    simp only [e]
    exact hr β _ ((ht 1).1.le.trans_eq hx.symm)
  let g : ⦋1⦌ ⟶ ⦋1⦌ := SimplexCategory.σ 0 ≫ SimplexCategory.δ 0
  let g' := (consFunctor 2).map (𝟙 ⦋1⦌ ×ₘ (consFunctor 1).map (g ×ₘ 𝟙 (zeroIndex 1)))
  let γ := PlanarFamily.slideEdge hP g' rfl
  let c := T.bordism h H
  have e : objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.σ 0))
      (objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ 0)) c) =
        (((PBordFrGamma 3 3).obj m).map g'.op).app (op ⦋0⦌) P.toTuple := by
    let M : SegalGamma := m
    have e' : (𝟙 M ×ₘ 𝟙 (op ⦋1⦌) ×ₘ (SimplexCategory.δ (0 : Fin 2)).op) ≫
        (𝟙 M ×ₘ 𝟙 _ ×ₘ (SimplexCategory.σ (0 : Fin 1)).op) = 𝟙 M ×ₘ 𝟙 _ ×ₘ g.op := by simp [g]
    have e₁ := congrArg (fun t => objMap t c) (((grids (PBordFrGamma 3 3)).map_comp _ _).symm.trans
      ((congrArg (grids (PBordFrGamma 3 3)).map e').trans
        (grids_map_right (PBordFrGamma 3 3) m (op ⦋1⦌) g.op)))
    exact e₁
  refine ⟨SSet.Edge.mk γ.edge γ.src_eq (γ.tgt_eq.trans e.symm), side_toTuple_mem_unitCells
    (PlanarFamily.slide ![0, 1] (hP.spatial fun _ : Fin 2 => 0) rfl) (fun β s x t ht hx => ?_) rfl⟩
  have ht' := PlanarFamily.boxFamily_conv_subset (P.spatial fun _ : Fin 2 => 0) ![0, 1]
    (fun i => (g' i).toOrderHom) ht
  have h₁ : 64 * (x ^ 2 + (t 0 - 1 / 2) ^ 2) - 1 / 2 < 9 / 8 :=
    circleHeight_lt (h := fun _ : Fin 1 => h) (fun _ => H) (s := ExtSimplex.map (fun _ => 0) s)
      (hx.trans_lt (ht' 1).2)
  let w := Real.smoothTransition (ExtSimplex.affine ![0, 1] s)
  change (1 - w) * (1 / 4) + w * (1 / 4) ≤ t 0 ∧ t 0 ≤ (1 - w) * (3 / 4) + w * (3 / 4)
  constructor <;> nlinarith

end Slide

end Circles

end AdditionalLemmas.CircleCore

end
