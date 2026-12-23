/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.Geometry.Colours
import Canon.Lemmas.CircleCore.Labels.Surfaces

/-!
# Sheets over moving surfaces

A surface in the wells of a sheet may move while its levels stay fixed. The sheets over all
positions of the surface form a convex set, and so a path of surfaces lies below a path of sheets.

## Main definitions

* `AdditionalLemmas.CircleCore.Stack.Motion Z K`: positions of the surface `Z` inside `K`.
* `AdditionalLemmas.CircleCore.Stack.Motion.over`: the pits of the sheets over them.
* `AdditionalLemmas.CircleCore.Stack.Motion.family`: simplices of positions as framed bordisms.
* `AdditionalLemmas.CircleCore.Stack.Motion.cell`: simplices of sheets over them.
-/

open CategoryTheory HigherBord HigherCat HigherCat.NUpleSimplicialSpace HigherFusion Set Simplicial
open scoped ContDiff Topology

noncomputable section

namespace AdditionalLemmas.CircleCore.Stack

variable {a b l : ℕ} {Z : Stack b} {K : Set (ℝ × ℝ)}

variable (Z K) in
/-- **Positions of a surface** inside `K`: a convex set of surfaces with the same levels. -/
structure Motion where
  /-- The heights of the surfaces. -/
  carrier : Set (ℝ × ℝ → ℝ)
  mem : Z.M ∈ carrier
  convex : Convex ℝ carrier
  contDiff : ∀ M ∈ carrier, ContDiff ℝ ∞ M
  regular : ∀ M ∈ carrier, ∀ j q, M q ∈ Icc (Z.c j) (Z.c j + 1) → ∃ v, fderiv ℝ M q v ≠ 0
  isInside : ∀ M ∈ carrier, ∀ q, M q ≤ Z.c (Fin.last b) + 1 → q ∈ interior K
  subset : K ⊆ plate

namespace Motion

variable (C : Z.Motion K)

/-- The condition at a level on sheets over the surfaces. -/
def level (P : Set (ℝ × ℝ)) (j : Fin (b + 1)) : Level P where
  carrier := {Z.c j} ×ˢ {u | ∃ M ∈ C.carrier, (∀ q ∈ K, u q = M q) ∧
    ∀ q ∈ P, q ∉ K → Z.c (Fin.last b) + 1 < u q}
  convex := (convex_singleton _).prod fun u ⟨M, hM, hu, hu'⟩ v ⟨N, hN, hv, hv'⟩ s t hs ht hst =>
    ⟨s • M + t • N, C.convex hM hN hs ht hst,
      fun q hq => congrArg₂ (s * · + t * ·) (hu q hq) (hv q hq),
      fun q hq hq' => convex_Ioi (Z.c (Fin.last b) + 1) (hu' q hq hq') (hv' q hq hq') hs ht hst⟩
  regular := by
    rintro ⟨c, u⟩ ⟨rfl, M, hM, hu, hu'⟩ q hq hc
    have hB : u q ≤ Z.c (Fin.last b) + 1 :=
      hc.2.trans (add_le_add_left (Z.mono (Fin.le_last j)) 1)
    have hK : q ∈ K := by_contra fun h => (hu' q hq h).not_ge hB
    have hq' : q ∈ interior K := C.isInside M hM q (hu q hK ▸ hB)
    have e : u =ᶠ[𝓝 q] M := Filter.eventually_of_mem (mem_interior_iff_mem_nhds.1 hq') hu
    rw [e.fderiv_eq]
    exact C.regular M hM j q (hu q hK ▸ hc)

variable (X : Site a)

/-- **The pits of the sheets over the positions of a surface.** -/
def over : Pits (steps a (b + 1)) :=
  { Z.over X with
    level := Fin.snoc (α := fun _ : Fin (b + 2) => Level X.pit) (C.level X.pit) (.passed X.pit) }

variable {X}

@[simp]
theorem over_level_castSucc (j : Fin (b + 1)) :
    (C.over X).level j.castSucc = C.level X.pit j :=
  Fin.snoc_castSucc (α := fun _ : Fin (b + 2) => Level X.pit) _ _ _

@[simp]
theorem over_level_last : (C.over X).level (Fin.last (b + 1)) = .passed X.pit :=
  Fin.snoc_last (α := fun _ : Fin (b + 2) => Level X.pit) _ _

theorem isWell_over : (C.over X).IsWell where
  low q hq := ⟨((Z.isWell_over X).low q hq).1, by
    rw [over_level_last]
    exact fun p hp => hp q hq⟩
  high := (Z.isWell_over X).high

variable {C} in
/-- Sheets over one of the surfaces. -/
theorem isSurface_over {Z' : Stack b} (hc : Z'.c = Z.c) (hZ' : Z'.M ∈ C.carrier) {c}
    (h : (Z'.over X).IsSurface c) (hK : ∀ q ∈ K, c.2 q = Z'.M q) : (C.over X).IsSurface c where
  contDiff := h.contDiff
  lt := h.lt
  mono := h.mono
  two := h.two
  one := h.one
  mono_one := h.mono_one
  left := h.left
  right := h.right
  sheet := h.sheet
  level := by
    have hB (q) (hq : q ∈ X.pit) (hq' : q ∉ K) : Z.c (Fin.last b) + 1 < c.2 q := by
      have h' := h.level (Fin.last b).castSucc
      rw [Stack.over_level_castSucc] at h'
      rw [← hc]
      exact h'.2.gt q hq (not_le.1 fun e => hq' (interior_subset (C.isInside _ hZ' q (hc ▸ e))))
    have key (j : Fin (b + 2)) : ((c.1 1 j).1, c.2) ∈ ((C.over X).level j).carrier := by
      have h' := h.level j
      induction j using Fin.lastCases with
      | last =>
        rw [Stack.over_level_last] at h'
        rwa [over_level_last]
      | cast j =>
        rw [Stack.over_level_castSucc] at h'
        rw [over_level_castSucc]
        exact ⟨hc ▸ h'.1, _, hZ', hK, hB⟩
    exact key

section Family

variable {C} {M : Fin (l + 1) → ℝ × ℝ → ℝ} (hM : ∀ i, M i ∈ C.carrier)

include hM in
/-- The position over a point of the simplex. -/
theorem sum_mem (s : ExtSimplex l) :
    (fun q => ∑ i, ExtSimplex.mixWeight i s.1 * M i q) ∈ C.carrier := by
  have h := C.convex.sum_mem (fun i _ => ExtSimplex.mixWeight_nonneg i s.1)
    (ExtSimplex.sum_mixWeight s) fun i _ => hM i
  convert h using 1
  ext q
  simp

variable {J : ∀ i, IntSimplex (steps a b i) l} (hJ : Z.IsCutAt K J)

include hM hJ in
theorem mem_of_box {s : ExtSimplex l} {x : ℝ} {t : Fin 3 → ℝ} (ht : (t, s) ∈ boxFamily J)
    (h : ∑ i, ExtSimplex.mixWeight i s.1 * M i (x, t 0) = t 1) : (x, t 0) ∈ interior K :=
  C.isInside _ (sum_mem hM s) _ (h.trans_le ((ht 1).2.trans_eq (hJ.level (Fin.last b) s).2).le)

/-- **Simplices of positions as framed bordisms.** -/
def family : PlanarFamily 1 (steps a b) l where
  I := J
  h _ y := ∑ i, ExtSimplex.mixWeight i y.1 * M i y.2
  contDiff _ := ContDiff.sum fun i _ => ((ExtSimplex.contDiff_mixWeight i).comp contDiff_fst).mul
    ((C.contDiff _ (hM i)).comp contDiff_snd)
  bounded := ⟨1 / 4, fun _ s x t ht hx =>
    abs_le_of_mem_plate (C.subset (interior_subset (mem_of_box hM hJ ht hx)))⟩
  disjoint _ _ _ _ _ _ _ _ := Subsingleton.elim _ _
  cut_zero _ j s x t ht hx hj :=
    absurd hj (hJ.line j s _ (interior_subset (mem_of_box hM hJ ht hx)))
  cut_one _ j s x t ht hx hj := by
    rw [(hJ.level j s).1, (hJ.level j s).2] at hj
    exact C.regular _ (sum_mem hM s) j (x, t 0) (hx.symm ▸ hj)

end Family

section Sheets

theorem levels_over {c} (hc : (C.over X).IsSurface c) (j : Fin (b + 1)) :
    (c.1 1 j.castSucc).1 = Z.c j ∧ (c.1 1 j.castSucc).2 = Z.c j + 1 := by
  have h := hc.level j.castSucc
  rw [over_level_castSucc] at h
  exact ⟨h.1, (hc.one _).trans (congrArg (· + 1) h.1)⟩

variable {C} (hK : K ⊆ X.pit) (u : Fin (l + 1) → (C.over X).space.carrier)

include hK in
/-- The levels and lines of sheets over the surfaces. -/
theorem isCutAt_line : Z.IsCutAt K (Pits.line u).I where
  levels i := by
    have h (s) : (C.over X).IsSurface ((C.over X).space.mix u s).1 := ((C.over X).space.mix u s).2
    fin_cases i
    · refine IntSimplex.ext (funext fun j => funext fun s => ?_)
        (funext fun j => funext fun s => ?_)
      · exact (Pits.line_levels u j s).1.trans (levels_over C (h s) j).1
      · exact (Pits.line_levels u j s).2.trans (levels_over C (h s) j).2
    · refine IntSimplex.ext (funext fun j => funext fun s => ?_)
        (funext fun j => funext fun s => ?_)
      · exact congrArg Prod.fst (congrFun (h s).two _)
      · exact congrArg Prod.snd (congrFun (h s).two _)
  line j s q hq hj := by
    have h : (C.over X).IsSurface ((C.over X).space.mix u s).1 := ((C.over X).space.mix u s).2
    exact h.notMem (j := j) hj (hK hq)

variable {M : Fin (l + 1) → ℝ × ℝ → ℝ} (hM : ∀ i, M i ∈ C.carrier)
  (hu : ∀ i, ∀ q ∈ K, (u i).1.2 q = M i q)

include hu in
theorem mix_eq (s : ExtSimplex l) {q : ℝ × ℝ} (hq : q ∈ K) :
    ((C.over X).space.mix u s).1.2 q = ∑ i, ExtSimplex.mixWeight i s.1 * M i q := by
  rw [PlanarSpace.mix_apply]
  exact Finset.sum_congr rfl fun i _ => congrArg _ (hu i q hq)

include hu in
/-- The surfaces are what is in the pits. -/
theorem isIn_family : Pits.IsIn (C.over X).pit (((C.over X).space.simplex u).h 0)
    (family hM (isCutAt_line hK u)) := by
  intro s x t ht
  have H : (C.over X).IsSurface ((C.over X).space.mix u s).1 := ((C.over X).space.mix u s).2
  have e := (C.over X).space.mix_apply u s (x, t 0)
  constructor
  · rintro ⟨_, h⟩
    have hq := interior_subset (mem_of_box hM (isCutAt_line hK u) ht h)
    exact ⟨hK hq, e.symm.trans ((mix_eq u hu s hq).trans h)⟩
  · rintro ⟨hq, h⟩
    have ht1 : t 1 ≤ Z.c (Fin.last b) + 1 :=
      (ht 1).2.le.trans_eq ((isCutAt_line hK u).level (Fin.last b) s).2
    have h' := H.level (Fin.last b).castSucc
    rw [over_level_castSucc] at h'
    obtain ⟨-, -, -, -, h'⟩ := h'
    have hqK : (x, t 0) ∈ K := by_contra fun hqK => (h' _ hq hqK).not_ge ((e.trans h).trans_le ht1)
    exact ⟨0, (mix_eq u hu s hqK).symm.trans (e.trans h)⟩

/-- **Simplices of sheets over the positions of a surface.** -/
def cell : WellCell a b l :=
  Pits.wellCell C.isWell_over u (N := family hM (isCutAt_line hK u)) rfl (isIn_family hK u hM hu)

theorem base_cell : (cell hK u hM hu).base = (family hM (isCutAt_line hK u)).toTuple :=
  Pits.base_wellCell _ _ _ _

/-- Faces of simplices of sheets. -/
theorem spatial_sheet {l' : ℕ} {ι : Fin (l' + 1) → Fin (l + 1)} (hι : ι.Injective) :
    StableStrTuple.spatial ι (cell hK u hM hu).sheet =
      (cell hK (u ∘ ι) (fun i => hM (ι i)) fun i => hu (ι i)).sheet :=
  (C.over X).space.toTuple_simplex_spatial u hι

/-- The members of the floor. -/
theorem gamma_floor (i : Fin 2) :
    StableStrTuple.gamma (SegalGamma.segalMorphism 2 i).hom.toFun (cell hK u hM hu).floor =
      (![(Pits.line u).toFamily, family hM (isCutAt_line hK u)] i).toTuple := by
  fin_cases i
  · exact toTuple_beside_head _ _ _ _ rfl fun β => by fin_cases β; rfl
  · exact toTuple_beside_tail _ _ _ _ rfl fun β => by fin_cases β; rfl

/-- Faces of the lower parts. -/
theorem spatial_floor {l' : ℕ} {ι : Fin (l' + 1) → Fin (l + 1)} (hι : ι.Injective) :
    StableStrTuple.spatial ι (cell hK u hM hu).floor =
      (cell hK (u ∘ ι) (fun i => hM (ι i)) fun i => hu (ι i)).floor := by
  have hl : (Pits.line u).spatial ι = Pits.line (u ∘ ι) := Pits.spatial_outer u hι _
  refine ext_of_members fun i => ?_
  refine (StableStrTuple.gamma_spatial _ _ _).trans (Eq.trans ?_ (gamma_floor _ _ _ _ i).symm)
  refine (congrArg _ (gamma_floor hK u hM hu i)).trans ?_
  fin_cases i
  · exact ((Pits.line u).toTuple_spatial ι).trans (congrArg (fun T => T.toFamily.toTuple) hl)
  · refine (PlanarFamily.toTuple_spatial (family hM (isCutAt_line hK u)) ι).trans
      (toTuple_eq_of_iff (congrArg Sheet.I hl) fun s x t ht => Eq.congr_left ?_)
    exact ExtSimplex.sum_mixWeight_pushforward hι s.1 fun i => M i (x, t 0)

section Part

variable {b' : ℕ} {Z' : Stack b'} (hZ' : Z'.IsInside X.pit)
  {g : ∀ i, Fin (steps a (b' + 1) i + 1) →o Fin (steps a (b + 1) i + 1)}
  {v : Fin (l + 1) → (Z'.over X).space.carrier}
  (hv : ∀ r, (v r).1 = (fun i j => (u r).1.1 i (g i j), (u r).1.2))

include hv in
theorem mix_part (s : ExtSimplex l) : ((Z'.over X).space.mix v s).1 =
    (fun i j => ((C.over X).space.mix u s).1.1 i (g i j), ((C.over X).space.mix u s).1.2) := by
  refine Prod.ext (funext fun i => funext fun j => ?_) ?_
  · simp [PlanarSpace.mix, Prod.fst_sum, hv]
  · simp [PlanarSpace.mix, Prod.snd_sum, hv]

include hv in
/-- Between some levels the sheets may be sheets over one surface. -/
theorem reindex_sheet : StableStrTuple.reindex g (cell hK u hM hu).sheet =
    (Stack.cell hZ' v).sheet :=
  (C.over X).space.toTuple_simplex_reindex _ g u v
    (fun r i j => congrArg (fun c => c.1 i j) (hv r)) fun r => congrArg Prod.snd (hv r)

include hv in
/-- The lower part, where the surface does not move. -/
theorem reindex_floor {g₀ : ∀ i, Fin (steps a b' i + 1) →o Fin (steps a b i + 1)}
    (hg : ∀ i, (levelMap a (SimplexCategory.δ (Fin.last (b + 1))) i).comp (g₀ i) =
      (g i).comp (levelMap a (SimplexCategory.δ (Fin.last (b' + 1))) i))
    (h : ∀ (s : ExtSimplex l) (q), ∀ t ∈ Ioo (Z'.c 0) (Z'.c (Fin.last b') + 1),
      (∑ i, ExtSimplex.mixWeight i s.1 * M i q = t ↔ Z'.M q = t)) :
    StableStrTuple.reindex g₀ (cell hK u hM hu).floor = (Stack.cell hZ' v).floor := by
  have hl : (Pits.line u).reindex g₀ = Pits.line v := by
    have hm := mix_part u hv
    have hI (i) (j : Fin (steps a b' i + 1)) (s : ExtSimplex l) := (congrArg
      (((C.over X).space.mix u s).1.1 i) (DFunLike.congr_fun (hg i) j)).trans
        (congrArg (fun c => c.1 i (levelMap a (SimplexCategory.δ (Fin.last (b' + 1))) i j))
          (hm s)).symm
    refine Sheet.ext (funext fun i => IntSimplex.ext
      (funext fun j => funext fun s => congrArg Prod.fst (hI i j s))
      (funext fun j => funext fun s => congrArg Prod.snd (hI i j s))) (funext fun s => ?_)
        (funext fun s => ?_)
    · exact congrArg (fun c => (Z'.over X).position c.2) (hm s).symm
    · exact congrArg (fun c => (Z'.over X).slope c.2) (hm s).symm
  refine ext_of_members fun i => ?_
  refine (StableStrTuple.gamma_reindex _ _ _).trans
    (Eq.trans ?_ (Pits.gamma_floor_sheetCell _ _ _ i).symm)
  refine (congrArg _ (gamma_floor hK u hM hu i)).trans ?_
  fin_cases i
  · exact ((Pits.line u).toTuple_reindex g₀).trans (congrArg (fun T => T.toFamily.toTuple) hl)
  · refine (PlanarFamily.toTuple_reindex (family hM (isCutAt_line hK u)) g₀).trans
      (toTuple_eq_of_iff (congrArg Sheet.I hl) fun s x t ht => ?_)
    have ht' : (t, s) ∈ boxFamily (Pits.line v).I := hl ▸ ht
    have hv' := Stack.levels_over ((Z'.over X).space.mix v s).2
    have ht1 := Pits.box_line v ht'
    exact h s (x, t 0) (t 1) ⟨(hv' 0).1.symm.trans_lt ht1.1,
      ht1.2.trans_eq (hv' (Fin.last b')).2⟩

end Part

end Sheets

end Motion

end AdditionalLemmas.CircleCore.Stack

end
