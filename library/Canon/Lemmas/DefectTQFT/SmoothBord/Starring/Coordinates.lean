/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Pachner.Linear.StarWeights
import Canon.Lemmas.DefectTQFT.SmoothBord.Starring.Basic
import Canon.Lemmas.DefectTQFT.SmoothBord.Starring.LinearSubdivision

/-!
# Barycentric coordinates of a starred triangulation

* `TriangulationB.height`: the largest multiple of the coordinates of a point below given ones.
* `TriangulationB.IsDividedInto.coordinates_eq`: the coordinates after a starring.
-/

open Finset Function DefectTQFT.Linear
open DefectTQFT (coordinates)

noncomputable section

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X] {N : ℕ}

/-- The largest multiple of the coordinates of `x` below those of `y`. -/
def height (T : TriangulationB X) (x y : X) : ℝ :=
  sSup {t | ∀ i, t * coordinates T x i ≤ coordinates T y i}

variable {T S S' : TriangulationB X} {p : Fin S.numVertices → Fin T.numVertices → ℝ}
  {p' : Fin S'.numVertices → Fin T.numVertices → ℝ} {A : Chain (Fin T.numVertices → ℝ)}

/-- The weights of a point on the vertices of a linear subdivision. -/
def place (p : Fin S.numVertices → Fin T.numVertices → ℝ) (y : X) : (Fin T.numVertices → ℝ) →₀ ℝ :=
  ∑ i, Finsupp.single (p i) (coordinates S y i)

theorem place_apply (hp : Injective p) (y : X) (i : Fin S.numVertices) :
    place p y (p i) = coordinates S y i := by
  rw [place, Finsupp.finsetSum_apply, sum_eq_single_of_mem i (mem_univ i) fun j _ hj =>
    Finsupp.single_eq_of_ne (hp.ne hj.symm), Finsupp.single_eq_same]

theorem exists_of_place_ne_zero {y : X} {v : Fin T.numVertices → ℝ} (h : place p y v ≠ 0) :
    ∃ i, p i = v ∧ coordinates S y i ≠ 0 := by
  rw [place, Finsupp.finsetSum_apply] at h
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero h
  have hv : v = p i := of_not_not fun h => hi (Finsupp.single_eq_of_ne h)
  exact ⟨i, hv.symm, by rwa [hv, Finsupp.single_eq_same] at hi⟩

theorem IsDividedInto.place_mem (h : T.IsDividedInto S p A) (y : X) :
    place p y ∈ weights A ∧ point (place p y) = coordinates T y := by
  obtain ⟨s, hs, hy⟩ := Set.mem_iUnion₂.1 (S.toHomeomorph.symm y).2
  obtain ⟨-, F, hF, hsF⟩ := (h.mem_faces_iff s).1 hs
  refine ⟨⟨fun v => ?_, ?_, F, hF, fun v hv => ?_⟩, ?_⟩
  · rw [place, Finsupp.finsetSum_apply]
    exact sum_nonneg fun i _ => Finsupp.single_nonneg.2 (hy.1.1 i) v
  · rw [place, map_sum, ← hy.1.2]
    exact sum_congr rfl fun i _ => by
      rw [mass, Finsupp.linearCombination_single, smul_eq_mul, mul_one]; rfl
  · obtain ⟨i, rfl, hi⟩ := exists_of_place_ne_zero (Finsupp.mem_support_iff.1 hv)
    exact hsF (mem_image_of_mem p (of_not_not fun h => hi (hy.2 i h)))
  · rw [place, map_sum, h.isLinearSubdivision]
    exact sum_congr rfl fun i _ => by rw [point, Finsupp.linearCombination_single, id_eq]

/-- The weights have the numbers of the vertices. -/
theorem coordinatesIn_eq_place (hp : Injective p) {q : Fin N → Fin T.numVertices → ℝ}
    (hq : Injective q) {e : Fin S.numVertices → Fin N} (he : ∀ i, q (e i) = p i) (y : X)
    (k : Fin N) : S.coordinatesIn e y k = place p y (q k) := by
  have hei : Injective e := fun i j h => hp (by rw [← he, ← he, h])
  by_cases hk : ∃ i, e i = k
  · obtain ⟨i, rfl⟩ := hk
    rw [coordinatesIn, hei.extend_apply, he, place_apply hp]
  · rw [coordinatesIn, extend_apply' _ _ _ hk, Pi.zero_apply]
    by_contra h
    obtain ⟨i, hi, -⟩ := exists_of_place_ne_zero (Ne.symm h)
    exact hk ⟨i, hq ((he i).trans hi)⟩

/-- **The coordinates after a starring**, for common numbers `q` of the vertices. -/
theorem IsDividedInto.coordinates_eq {r : Finset (Fin T.numVertices → ℝ)}
    {w : Fin T.numVertices → ℝ} (hA : Set.InjOn point (weights A)) (h : T.IsDividedInto S p A)
    (h' : T.IsDividedInto S' p' (starAt r w A)) (hw : IsInner r w) (hr : ∃ F ∈ A.support, r ⊆ F)
    (hwA : ∀ F ∈ A.support, w ∉ F) {x : X} (hx : coordinates T x = w)
    {q : Fin N → Fin T.numVertices → ℝ} (hq : Injective q) {e : Fin S.numVertices → Fin N}
    (he : ∀ i, q (e i) = p i) {e' : Fin S'.numVertices → Fin N} (he' : ∀ i, q (e' i) = p' i)
    {j : Fin N} (hj : q j = w) (y : X) : S'.coordinatesIn e' y =
      S.coordinatesIn e y - S.height x y • S.coordinatesIn e x + S.height x y • Pi.single j 1 := by
  have hp := h.isLinearSubdivision.injective
  obtain ⟨a, ha, ha₁, haw⟩ := hw
  obtain ⟨F, hF, hrF⟩ := hr
  obtain ⟨hxA, hxw⟩ := h.place_mem x
  have hax : place p x = weigh r a := hA hxA
    ⟨fun v => by
      by_cases hv : v ∈ r
      · rw [weigh_apply_of_mem a hv]
        exact (ha v hv).le
      · rw [weigh_apply_of_notMem a hv], (mass_weigh r a).trans ha₁, F, hF,
      (support_weigh r a).trans hrF⟩ (by rw [hxw, hx, point_weigh, haw])
  have hsupp : (place p x).support = r := by
    refine (hax ▸ support_weigh r a).antisymm fun v hv => ?_
    rw [hax, Finsupp.mem_support_iff, weigh_apply_of_mem a hv]
    exact (ha v hv).ne'
  obtain ⟨hyA, hy⟩ := h.place_mem y
  obtain ⟨hyA', hy'⟩ := h'.place_mem y
  obtain ⟨hmax, heq⟩ := eq_of_mem_weights_starAt hA hwA hxA (hxw.trans hx) hyA (hsupp.symm ▸ hyA')
    (hy'.trans hy.symm)
  have hheight : S.height x y = place p' y w := by
    rw [height, ← hmax.csSup_eq]
    congr 1
    ext t
    refine ⟨fun ht v => ?_, fun ht i => by simpa only [place_apply hp] using ht (p i)⟩
    by_cases hv : ∃ i, p i = v
    · obtain ⟨i, rfl⟩ := hv
      simpa only [place_apply hp] using ht i
    · have h₀ : ∀ z : X, place p z v = 0 := fun z => by
        by_contra h
        obtain ⟨i, hi, -⟩ := exists_of_place_ne_zero h
        exact hv ⟨i, hi⟩
      rw [h₀, h₀, mul_zero]
  ext k
  rw [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
    coordinatesIn_eq_place h'.isLinearSubdivision.injective hq he', heq,
    coordinatesIn_eq_place hp hq he, coordinatesIn_eq_place hp hq he, hheight, Finsupp.add_apply,
    Finsupp.sub_apply, Finsupp.smul_apply]
  congr 1
  by_cases hk : k = j
  · rw [hk, hj, Finsupp.single_eq_same, Pi.single_eq_same, smul_eq_mul, mul_one]
  · rw [Finsupp.single_eq_of_ne fun h => hk (hq (h.trans hj.symm)), Pi.single_eq_of_ne hk,
      smul_zero]

end TriangulationB

end
