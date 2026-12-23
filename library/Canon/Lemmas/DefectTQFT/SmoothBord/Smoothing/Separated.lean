/-
Families of functions with shared numbers and with different ones.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.Smoothing.Lowered
import Canon.Lemmas.DefectTQFT.SmoothBord.Starring.Tip

/-!
# Separating the numbers of vertices

A family of functions may follow the barycentric coordinates of a triangulation with a common number
for two vertices, so that the coordinates of these are added.  When one of the two vertices lies
inside the manifold and gets its own number, the families are linked: the coordinate of this vertex
is lowered until only a small tip is left, which changes its number, and is raised again.

## Main results

* `TriangulationB.IsOfClass.areLinked_of_ne`: one vertex gets another number.
* `TriangulationB.IsOfClass.areLinked_of_merged`: all vertices get their own numbers.
-/

open Set Filter Topology Function
open DefectTQFT (coordinates)
open DefectTQFT.Linear
open Manifold (FollowsAt AreLinked)
open FieldTheoryResults.Orbifold (continuous_coordinates)
open scoped Manifold ContDiff

namespace FunOnFinite

variable {n N : ℕ} {e e' : Fin n → Fin N}

theorem linearMap_eq_sum (e : Fin n → Fin N) (c : Fin n → ℝ) :
    linearMap ℝ ℝ e c = ∑ v, c v • Pi.single (e v) 1 := merge_eq_sum e c

/-- Only the numbers of the entries that are not zero matter. -/
theorem linearMap_congr {c : Fin n → ℝ} (h : ∀ v, c v ≠ 0 → e' v = e v) :
    linearMap ℝ ℝ e' c = linearMap ℝ ℝ e c := by
  rw [linearMap_eq_sum, linearMap_eq_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : c v = 0
  · rw [hv, zero_smul, zero_smul]
  · rw [h v hv]

/-- The part of the sums over equal numbers without one term. -/
theorem linearMap_sub_smul {w : Fin n} (h : ∀ v ≠ w, e' v = e v) (c : Fin n → ℝ) :
    linearMap ℝ ℝ e' c - c w • Pi.single (e' w) 1 =
      linearMap ℝ ℝ e c - c w • Pi.single (e w) 1 := by
  rw [linearMap_eq_sum, linearMap_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ w),
    ← Finset.add_sum_erase _ (fun v => c v • (Pi.single (e v) 1 : Fin N → ℝ)) (Finset.mem_univ w),
    add_sub_cancel_left, add_sub_cancel_left]
  exact Finset.sum_congr rfl fun v hv => by rw [h v (Finset.ne_of_mem_erase hv)]

end FunOnFinite

/-- The numbers of the small functions do not matter. -/
theorem Manifold.FollowsAt.of_forall_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {n N : ℕ} {Φ : M → Fin n → ℝ} {e e' : Fin n → Fin N} {F : M → Fin N → ℝ}
    {ε : ℝ} {x : M} (h : FollowsAt I Φ e ε F x) (he : ∀ v, ε ≤ Φ x v → e' v = e v)
    (hn : ‖F x - FunOnFinite.linearMap ℝ ℝ e' (Φ x)‖ < ε) : FollowsAt I Φ e' ε F x where
  isLipschitzAt := h.isLipschitzAt
  norm_sub_lt := hn
  exists_le_sum c hc h0 hl := by
    have h1 (v) (hv : c v ≠ 0) : e' v = e v := he v (hl v hv)
    obtain ⟨κ, hκ, h2⟩ := h.exists_le_sum c (by rwa [← FunOnFinite.linearMap_congr h1]) h0 hl
    refine ⟨κ, hκ, h2.mono fun p hp t ht hpt => (hp t ht hpt).trans_eq ?_⟩
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : c v = 0
    · rw [hv, zero_mul, zero_mul]
    · rw [h1 v hv]

namespace TriangulationB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {T : TriangulationB M} {ε : ℝ} {N : ℕ} {e e' : Fin T.numVertices → Fin N}
  {B : Set (Finset (Fin T.numVertices))} {F F' : M → Fin N → ℝ}

/-- A family that follows the coordinates agrees near the boundary with one where vertices inside
the manifold have other numbers. -/
theorem IsOfClass.exists_followsAt_of_forall_eq [IsManifold I 1 M] (hT : T.IsOfClass I 1)
    (hε : 0 < ε) (hB : I.boundary M = ⋃ s ∈ B, T.simplex s)
    (hD : ∀ v, e' v ≠ e v → ∀ y ∈ I.boundary M, coordinates T y v = 0)
    (hF : ∀ x ∈ I.interior M, FollowsAt I (coordinates T) e ε F x) (hFc : Continuous F)
    (hFb : ∀ y ∈ I.boundary M, ‖F y - FunOnFinite.linearMap ℝ ℝ e (coordinates T y)‖ < ε) :
    ∃ F' : M → Fin N → ℝ, (∀ x ∈ I.interior M, FollowsAt I (coordinates T) e' ε F' x) ∧
      F' =ᶠ[𝓝ˢ (I.boundary M)] F := by
  have hc (v) : Continuous fun y => coordinates T y v :=
    (continuous_apply v).comp continuous_coordinates
  have he' := (LinearMap.toContinuousLinearMap (FunOnFinite.linearMap ℝ ℝ e')).continuous
  obtain ⟨χ, hχ, ⟨K, hKU, hK, hχ0⟩, hχ1, hχ'⟩ := hT.exists_isSteadyAt hε (B := B)
    (U := {y | ‖F y - FunOnFinite.linearMap ℝ ℝ e' (coordinates T y)‖ < ε} ∩
      ⋂ v ∈ {v | e' v ≠ e v}, {y | coordinates T y v < ε})
    ((isOpen_lt (hFc.sub (he'.comp continuous_coordinates)).norm continuous_const).inter
      ((toFinite _).isOpen_biInter fun v _ => isOpen_lt (hc v) continuous_const))
    (hB.superset.trans fun y hy => ⟨by
      have h (v) (hv : coordinates T y v ≠ 0) : e' v = e v := by_contra fun h => hv (hD v h y hy)
      rw [mem_ofPred_eq, FunOnFinite.linearMap_congr h]
      exact hFb y hy, mem_iInter₂.2 fun v hv => by rwa [mem_ofPred_eq, hD v hv y hy]⟩)
  refine ⟨fun y => (1 - χ y) • FunOnFinite.linearMap ℝ ℝ e' (coordinates T y) + χ y • F y,
    fun x hx => ?_, eventually_nhdsSet_iff_forall.2 fun x hx =>
      (hχ1 x (hB.subset hx)).mono fun y hy => by simp [hy]⟩
  by_cases hxK : x ∈ K
  · refine (hT.followsAt_coordinates hε hx).blend ((hF x hx).of_forall_eq (fun v hv => ?_)
      (hKU hxK).1) hχ ((hχ' x).2 hx) (hχ' x).1
    by_contra h
    exact (mem_iInter₂.1 (hKU hxK).2 v h).not_ge hv
  · exact (hT.followsAt_coordinates hε hx).congr ((hK.isOpen_compl.eventually_mem hxK).mono
      fun y hy => by simp [hχ0 y hy])

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]

/-- **One vertex gets another number.**  Two families that follow the coordinates are linked if
their numbers are different only for one vertex `w` inside the manifold. -/
theorem IsOfClass.areLinked_of_ne (hT : T.IsOfClass I 1) (hε : 0 < ε)
    (hTε : ∀ s ∈ T.complex.faces, 4 * ε * s.card ≤ 1)
    (he : ∀ i, (Finset.univ.filter fun v => e v = i).card ≤ 2)
    (he' : ∀ i, (Finset.univ.filter fun v => e' v = i).card ≤ 2) {w : Fin T.numVertices}
    (hee' : ∀ v ≠ w, e' v = e v) (hstar : InjOn e' {v | {v, w} ∈ T.faces})
    (hB : I.boundary M = ⋃ s ∈ B, T.simplex s) (hw : ∀ y ∈ I.boundary M, coordinates T y w = 0)
    (hF : ∀ x ∈ I.interior M, FollowsAt I (coordinates T) e ε F x)
    (hF' : ∀ x ∈ I.interior M, FollowsAt I (coordinates T) e' ε F' x)
    (hFF' : F' =ᶠ[𝓝ˢ (I.boundary M)] F) : AreLinked I (I.interior M) F F' := by
  rcases eq_or_ne (e w) (e' w) with hew | hew
  · obtain rfl : e' = e := funext fun v => by
      by_cases h : v = w
      · rw [h, hew]
      · exact hee' v h
    exact hT.areLinked_of_followsAt hTε he hF hF' hFF'
  have hε1 : ε / 2 < 1 := by
    have := hTε {w} (T.singleton_mem w)
    rw [Finset.card_singleton, Nat.cast_one, mul_one] at this
    linarith
  have hcw : Continuous fun y => coordinates T y w :=
    (continuous_apply w).comp continuous_coordinates
  obtain ⟨χ, hχ, ⟨K, hKU, hK, hχ0⟩, hχ1, hχ'⟩ := hT.exists_isSteadyAt hε (B := B)
    (U := interior {y | F' y = F y} ∩ {y | coordinates T y w < ε / 2})
    (isOpen_interior.inter (isOpen_lt hcw continuous_const)) (hB.superset.trans fun y hy =>
      ⟨mem_interior_iff_mem_nhds.2 (eventually_nhdsSet_iff_forall.1 hFF' y hy), by
        rw [mem_ofPred_eq, hw y hy]; exact half_pos hε⟩)
  let G (y : M) : Fin N → ℝ := χ y • F y + (1 - χ y) •
    (FunOnFinite.linearMap ℝ ℝ e (coordinates T y) - coordinates T y w • Pi.single (e w) 1)
  -- the tip
  obtain ⟨x, hx⟩ := exists_coordinates_eq (T.singleton_mem w)
    ⟨single_mem_stdSimplex ℝ w, fun v hv => Pi.single_eq_of_ne (by simpa using hv) 1⟩
  have hxI : x ∈ I.interior M := (I.isInteriorPoint_or_isBoundaryPoint x).resolve_right fun h => by
    simpa [hx] using hw x h
  have htip := hT.eventually_areLinked_tip_of_injOn hxI hx hstar hew
    (U := I.interior M ∩ {y | ε / 2 < coordinates T y w}) (F := G)
    ((I.isOpen_interior one_ne_zero).inter (isOpen_lt continuous_const hcw))
    ⟨hxI, by simpa [hx] using hε1⟩ fun y ⟨_, (hy : ε / 2 < coordinates T y w)⟩ => by
      have hy0 : χ y = 0 := hχ0 y fun h => hy.not_gt (hKU h).2
      simp only [G]
      rw [hy0, zero_smul, zero_add, sub_zero, one_smul, ← FunOnFinite.linearMap_sub_smul hee',
        sub_add_cancel]
      rfl
  obtain ⟨d, h, hd⟩ := (htip.and (Ioo_mem_nhdsGT (sub_pos.2 hε1))).exists
  have hlow {e : Fin T.numVertices → Fin N} (he) {F : M → Fin N → ℝ} (hF) :=
    hT.areLinked_lower hTε he hw hF hχ (fun y hy => ⟨(hχ' y).1, (hχ' y).2 hy⟩)
      (eventually_nhdsSet_iff_forall.2 fun y hy => hχ1 y (hB.subset hy)) hK hχ0 (half_pos hε)
      (half_lt_self hε) (fun y hy => (hKU hy).2) (δ := 1 - d) (by linarith [hd.2])
      (by linarith [hd.1]) (e := e) (F := F)
  refine (hlow he hF).trans ((h.mono inter_subset_left).symm.trans ?_)
  convert (hlow he' hF').symm using 2 with y
  rw [FunOnFinite.linearMap_sub_smul hee']
  by_cases hy : y ∈ K
  · rw [interior_subset (s := {y | F' y = F y}) (hKU hy).1]
  · simp only [G, hχ0 y hy, zero_smul]

/-- **All vertices get their own numbers.**  Let two families follow the coordinates, one with the
numbers `e` and one with different numbers `e'` for all vertices.  They are linked if the vertices
that get other numbers lie inside the manifold and can be ordered such that, at each step, the
numbers of the neighbours are different. -/
theorem IsOfClass.areLinked_of_merged (hT : T.IsOfClass I 1) (hε : 0 < ε)
    (hTε : ∀ s ∈ T.complex.faces, 4 * ε * s.card ≤ 1) (he' : Injective e')
    (he : InjOn e {v | e' v ≠ e v}) {r : Fin T.numVertices → ℕ} (hr : InjOn r {v | e' v ≠ e v})
    (hstar : ∀ v v' w, e' v ≠ e v → e' w ≠ e w → e v = e' v' → {v', w} ∈ T.faces → r v ≤ r w)
    (hB : I.boundary M = ⋃ s ∈ B, T.simplex s)
    (hD : ∀ v, e' v ≠ e v → ∀ y ∈ I.boundary M, coordinates T y v = 0)
    (hF : ∀ x ∈ I.interior M, FollowsAt I (coordinates T) e ε F x) (hFc : Continuous F)
    (hF' : ∀ x ∈ I.interior M, FollowsAt I (coordinates T) e' ε F' x)
    (hFb : ∀ y ∈ I.boundary M, ‖F' y - FunOnFinite.linearMap ℝ ℝ e' (coordinates T y)‖ < ε)
    (hFF' : F' =ᶠ[𝓝ˢ (I.boundary M)] F) : AreLinked I (I.interior M) F F' := by
  let g (k : ℕ) (v : Fin T.numVertices) : Fin N := if r v < k then e' v else e v
  have hg {k v} (h : e' v ≠ e v → r v < k) : g k v = e' v := by
    by_cases hv : r v < k
    · exact if_pos hv
    · exact (if_neg hv).trans (not_ne_iff.1 fun h' => hv (h h')).symm
  have hg' {k v} (h : ¬(e' v ≠ e v → r v < k)) : g k v = e v := if_neg fun h' => h fun _ => h'
  have hstep {k v} (h : e' v ≠ e v → r v ≠ k) : g (k + 1) v = g k v := by
    by_cases hv : e' v = e v
    · rw [hg fun h => absurd hv h, hg fun h => absurd hv h]
    · have := h hv
      simp only [g, show r v < k + 1 ↔ r v < k by omega]
  have hcard (k i) : (Finset.univ.filter fun v => g k v = i).card ≤ 2 := by
    have h1 : (Finset.univ.filter fun v => g k v = i) ⊆ (Finset.univ.filter fun v => e' v = i) ∪
        Finset.univ.filter fun v => e' v ≠ e v ∧ e v = i := fun v hv => by
      by_cases h : e' v ≠ e v → r v < k
      · exact Finset.mem_union_left _ (by simpa [hg h] using hv)
      · exact Finset.mem_union_right _ (by simpa [hg' h, (Classical.not_imp.1 h).1] using hv)
    refine (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans
      (add_le_add (Finset.card_le_one.2 fun v hv v' hv' => he' ?_)
        (Finset.card_le_one.2 fun v hv v' hv' => ?_)))
    · rw [(Finset.mem_filter.1 hv).2, (Finset.mem_filter.1 hv').2]
    · obtain ⟨-, h, rfl⟩ := Finset.mem_filter.1 hv
      obtain ⟨-, h', h''⟩ := Finset.mem_filter.1 hv'
      exact he h h' h''.symm
  have hG (k) := hT.exists_followsAt_of_forall_eq (e := e) (e' := g k) hε hB (fun v hv =>
    hD v fun h => hv ((hg fun h' => absurd h h').trans h)) hF hFc fun y hy => by
      rw [← hFF'.self_of_nhdsSet hy, ← FunOnFinite.linearMap_congr (e' := e') fun v hv =>
        by_contra fun h => hv (hD v h y hy)]
      exact hFb y hy
  choose G hG hGF using hG
  have hGG (k k') : G k' =ᶠ[𝓝ˢ (I.boundary M)] G k := (hGF k').trans (hGF k).symm
  have key (k) : AreLinked I (I.interior M) (G 0) (G k) := by
    induction k with
    | zero => exact .refl _
    | succ k ih =>
      refine ih.trans ?_
      by_cases h : ∃ w, e' w ≠ e w ∧ r w = k
      · obtain ⟨w, hw, rfl⟩ := h
        refine hT.areLinked_of_ne hε hTε (hcard _) (hcard _) (w := w) (fun v hv =>
          hstep fun h => hr.ne h hw hv) (fun v hv v' hv' h => ?_) hB (hD w hw) (hG _) (hG _)
            (hGG _ _)
        have h1 {v v'} (hv : ¬(e' v ≠ e v → r v < r w + 1)) (hv' : {v', w} ∈ T.faces)
            (h : e v = e' v') : False := by
          push Not at hv
          exact absurd (hstar v v' w hv.1 hw h hv') (by omega)
        by_cases a : e' v ≠ e v → r v < r w + 1 <;> by_cases a' : e' v' ≠ e v' → r v' < r w + 1
        · exact he' (by rwa [hg a, hg a'] at h)
        · exact (h1 a' hv (by rw [← hg a, ← hg' a', h])).elim
        · exact (h1 a hv' (by rw [← hg a', ← hg' a, h])).elim
        · rw [hg' a, hg' a'] at h
          exact he (Classical.not_imp.1 a).1 (Classical.not_imp.1 a').1 h
      · have h1 : g (k + 1) = g k := funext fun v => hstep fun h' h'' => h ⟨v, h', h''⟩
        exact hT.areLinked_of_followsAt hTε (hcard k) (hG k) (h1 ▸ hG (k + 1)) (hGG _ _)
  have h0 : g 0 = e := funext fun v => if_neg (Nat.not_lt_zero _)
  have h1 : g (Finset.univ.sup r + 1) = e' := funext fun v =>
    if_pos (Nat.lt_succ_of_le (Finset.le_sup (f := r) (Finset.mem_univ v)))
  exact (hT.areLinked_of_followsAt hTε (h0 ▸ hcard 0) hF (h0 ▸ hG 0) (hGF 0)).trans
    ((key _).trans (hT.areLinked_of_followsAt hTε he'.card_filter_le_two
      (h1 ▸ hG (Finset.univ.sup r + 1)) hF' (hFF'.trans (hGF _).symm)))

end TriangulationB
