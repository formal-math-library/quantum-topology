/-
Two stratified manifolds triangulated by the same complex.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.OrientedCharts
import Canon.Lemmas.OrientedStratified.Topological

/-!
# Manifolds triangulated by the same complex

Two stratified manifolds with oriented strata that are triangulated by the same labelled complex
with signs are homeomorphic by a map that takes strata to strata and keeps their orientations, in
the topological sense.

## Main results

* `DefectTQFT.StratifiedComplex.IsLabelledTriangulation.isOriented`: the charts of the strata are
  oriented charts of the complex.
* `DefectTQFT.StratifiedComplex.IsLabelledTriangulation.isTopIsoAt`: the homeomorphism keeps strata
  and orientations.
-/

open Set Filter Topology SignedModel OrientedStratified
open scoped Manifold

universe u v

namespace OrientedStratified.Stratification

variable {C : ∀ j, Set (Fin j → ℝ)} {n j : ℕ} {X Y : Type u} [TopologicalSpace X]
  [TopologicalSpace Y] {S : Stratification C n X} {S' : Stratification C n Y}

theorem mem_skeleton_iff (S : Stratification C n X) {i : ℕ} {x : X} (hx : x ∈ S.stratum i) :
    x ∈ S.skeleton j ↔ i ≤ j :=
  ⟨fun h => not_lt.1 fun hij => hx.2 j hij h, fun h => S.monotone h hx.1⟩

/-- Topological coordinates may be read in any chart at an interior point. -/
theorem HasTopCoordinates.exists_of_mem {σ : ℤˣ} {q : X → Fin j → ℝ} {x : S.stratum j}
    (h : S.HasTopCoordinates j σ q x) {c : OpenPartialHomeomorph (S.stratum j) (SignedModel (C j))}
    (hc : c ∈ (S.strataAtlas j).charts) (hx : x ∈ c.source)
    (hxi : ((c x).2 : Fin j → ℝ) ∈ _root_.interior (C j)) :
    ∃ g, HasLocalDegree (σ * (c x).1) g (c x).2 ∧ ∀ᶠ y : S.stratum j in 𝓝 x, q y = g (c y).2 := by
  obtain ⟨_, e, he, hxe, g, hg, hq⟩ := h
  have hp : c x ∈ (c.symm ≫ₕ e).source := ⟨c.map_source hx, by
    show c.symm (c x) ∈ e.source
    rwa [c.left_inv hx]⟩
  have hex : (c.symm ≫ₕ e) (c x) = e x := congrArg e (c.left_inv hx)
  obtain ⟨G, hG, hGd⟩ := (((S.strataAtlas j).compatible c hc e he).1 _ hp).isDegreeChangeAt.2 hxi
  rw [hex, one_mul] at hGd
  have hGx : G (c x).2 = (e x).2 := by rw [← hG.apply_eq, hex]
  refine ⟨g ∘ G, ?_, ?_⟩
  · have h1 := hGd.comp (hGx ▸ hg)
    rwa [mul_comm σ, ← mul_assoc, mul_assoc (c x).1, Int.units_mul_self, mul_one, mul_comm] at h1
  · filter_upwards [hq, (c.continuousAt hx).eventually hG, c.open_source.mem_nhds hx]
      with y h1 h2 h3
    rw [h1, Function.comp_apply, ← h2.2]
    exact congrArg (fun z => g (e z).2) (c.left_inv h3).symm

end OrientedStratified.Stratification

namespace DefectTQFT.StratifiedComplex

open Stratification

variable {n c d : ℕ} {L : Fin (n + 1) → Type v} {X Y : Type u} [TopologicalSpace X]
  [TopologicalSpace Y] {C : ∀ j, Set (Fin j → ℝ)} {K : StratifiedComplex L c}
  {S : Stratification C d X} {S' : Stratification C d Y} {k : X → Σ i, L i} {k' : Y → Σ i, L i}
  {h : K.Space ≃ₜ X} {h' : K.Space ≃ₜ Y}

/-- The strata are parts of a complex with the same labels. -/
theorem isPart_of_labelAt_eq (hl : ∀ x, K.labelAt x = some (k (h x)))
    (hk : ∀ x, ∃ j, j + c = ((k x).1 : ℕ) ∧ x ∈ S.stratum j) (j : ℕ) :
    K.IsPart (j + c) fun y : S.stratum j => h.symm y := by
  have key : ∀ x : K.Space, h x ∈ S.stratum j ↔ x ∈ K.indexSet (j + c) := fun x => by
    obtain ⟨i, hi, hx⟩ := hk (h x)
    refine ⟨fun hj => ⟨_, hl x, by rw [← hi, S.stratum_unique hx hj]⟩, fun ⟨y, hy, hyj⟩ => ?_⟩
    obtain rfl := Option.some_inj.1 (hy.symm.trans (hl x))
    rwa [show j = i by omega]
  refine ⟨fun z => (key _).1 (by rw [h.apply_symm_apply]; exact z.2), ?_⟩
  exact (h.symm.subtype fun x => by rw [← key, h.apply_symm_apply]).isOpenEmbedding

namespace IsLabelledTriangulation

/-- The charts of the strata are oriented charts of the complex. -/
theorem isOriented (hh : K.IsLabelledTriangulation S k h) {j : ℕ}
    {e : OpenPartialHomeomorph (S.stratum j) (SignedModel (C j))}
    (he : e ∈ (S.strataAtlas j).charts) : K.IsOriented (fun y : S.stratum j => h.symm y) e :=
  fun {s} hs hT z hz hzs hi => by
    have h1 := hh.hasTopCoordinates hs hT hzs
    rw [h.apply_symm_apply] at h1
    exact h1.exists_of_mem he hz hi

/-- The strata are parts of the complex. -/
theorem isPart (hh : K.IsLabelledTriangulation S k h)
    (hk : ∀ x, ∃ j, j + c = ((k x).1 : ℕ) ∧ x ∈ S.stratum j) (j : ℕ) :
    K.IsPart (j + c) fun y : S.stratum j => h.symm y :=
  isPart_of_labelAt_eq hh.labelAt_eq hk j

/-- Two manifolds triangulated by one complex have corresponding strata. -/
theorem mem_stratum_iff (hh : K.IsLabelledTriangulation S k h)
    (hk : ∀ x, ∃ j, j + c = ((k x).1 : ℕ) ∧ x ∈ S.stratum j)
    (hh' : K.IsLabelledTriangulation S' k' h')
    (hk' : ∀ x, ∃ j, j + c = ((k' x).1 : ℕ) ∧ x ∈ S'.stratum j) (j : ℕ) (x : X) :
    h' (h.symm x) ∈ S'.stratum j ↔ x ∈ S.stratum j := by
  have key : k' (h' (h.symm x)) = k x := Option.some_inj.1
    ((hh'.labelAt_eq _).symm.trans ((hh.labelAt_eq _).trans (by rw [h.apply_symm_apply])))
  obtain ⟨i, hi, hx⟩ := hk x
  obtain ⟨i', hi', hx'⟩ := hk' (h' (h.symm x))
  rw [key, ← hi] at hi'
  obtain rfl : i' = i := by omega
  exact ⟨fun hj => S'.stratum_unique hx' hj ▸ hx, fun hj => S.stratum_unique hx hj ▸ hx'⟩

/-- **Two manifolds triangulated by one complex** are homeomorphic with strata and orientations. -/
theorem isTopIsoAt (hh : K.IsLabelledTriangulation S k h)
    (hk : ∀ x, ∃ j, j + c = ((k x).1 : ℕ) ∧ x ∈ S.stratum j)
    (hh' : K.IsLabelledTriangulation S' k' h')
    (hk' : ∀ x, ∃ j, j + c = ((k' x).1 : ℕ) ∧ x ∈ S'.stratum j)
    (hi : ∀ j (x : S.stratum j) (y : S'.stratum j), h' (h.symm x) = y →
      (x ∈ interiorPoints (S.strataAtlas j) ↔ y ∈ interiorPoints (S'.strataAtlas j))) (x : X) :
    S.IsTopIsoAt S' (h.symm.trans h') x := by
  have hs := mem_stratum_iff hh hk hh' hk'
  refine ⟨Eventually.of_forall fun y j => ?_, fun j hx => ?_⟩
  · obtain ⟨i, hi⟩ := S.exists_mem_stratum y
    exact (S'.mem_skeleton_iff ((hs i y).2 hi)).trans (S.mem_skeleton_iff hi).symm
  · let φ : S.stratum j ≃ₜ S'.stratum j := (h.symm.trans h').subtype fun x => (hs j x).symm
    refine ⟨φ, Eventually.of_forall fun _ => rfl, ?_⟩
    obtain ⟨c', hc', hx'⟩ := (S'.strataAtlas j).exists_mem_source (φ ⟨x, hx⟩)
    have ho : K.IsOriented (fun y : S.stratum j => h.symm y) (φ.toOpenPartialHomeomorph ≫ₕ c') := by
      intro s hs hT z hz hzs hi
      have hφ : ∀ y : S.stratum j, h'.symm (φ y) = h.symm y := fun y => h'.symm_apply_apply _
      obtain ⟨g, hg, hgy⟩ := hh'.isOriented hc' hs hT (φ z) hz.2
        ((congrArg (fun w : K.Space => K.support w.1) (hφ z)).trans hzs) hi
      refine ⟨g, hg, ?_⟩
      filter_upwards [φ.continuous.continuousAt.eventually hgy] with y hy
      rw [← hφ, hy]
      rfl
    refine ⟨φ.toOpenPartialHomeomorph ≫ₕ c', MaximalAtlas.mem_of_cover _
      (MaximalAtlas.subset_topological _) (S.strataAtlas j).exists_mem_source fun d hd =>
        ho.symm_trans_mem (hh.isPart hk j) (hh.isOriented hd) fun p hp => ?_, c',
      MaximalAtlas.subset_topological _ hc', ⟨trivial, hx'⟩, fun y hy => hy.2, fun _ _ => rfl⟩
    set e := φ.toOpenPartialHomeomorph ≫ₕ c'
    obtain ⟨z, hz, rfl⟩ : ∃ z ∈ e.source, e z = p := ⟨_, e.map_target hp.1, e.right_inv hp.1⟩
    have hzd : z ∈ d.source := (e.left_inv hz) ▸ (show e.symm (e z) ∈ d.source from hp.2)
    have h1 := mem_interiorPoints_iff keepsInterior_smoothGroupoid hd hzd
    have h2 := mem_interiorPoints_iff keepsInterior_smoothGroupoid hc' hz.2
    refine h2.symm.trans ((hi j _ _ rfl).symm.trans (h1.trans (iff_of_eq ?_)))
    exact congrArg (fun w => ((d w).2 : Fin j → ℝ) ∈ _root_.interior (C j)) (e.left_inv hz).symm

end IsLabelledTriangulation

end DefectTQFT.StratifiedComplex
