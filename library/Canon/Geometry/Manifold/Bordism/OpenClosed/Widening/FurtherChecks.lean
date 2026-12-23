import Canon.Geometry.Manifold.Bordism.OpenClosed
import Canon.Lemmas.Manifold.CornerWall


open Set Topology Manifold Module
open scoped ContDiff

noncomputable section

universe u v

local notation "𝓠" m:max => modelWithCornersEuclideanQuadrant m
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem stdOneManifold_reflect_mem_iff (a : ℕ) {k : ℕ} (n : Fin k → Fin 2) (p : ℝ²) :
    !₂[p 0, -p 1] ∈ stdOneManifold a n ↔ p ∈ stdOneManifold a n := by
  simp only [stdOneManifold, mem_iUnion]
  refine exists_congr fun j => ?_
  split_ifs <;> simp

theorem stdTangent_reflect (a : ℕ) {k : ℕ} (n : Fin k → Fin 2) (p : ℝ²)
    (hp : ∃ j, n j = 0 ∧ (p 0 - (a + (j : ℕ) + 1 : ℝ)) ^ 2 + p 1 ^ 2 = (1 / 4) ^ 2) :
    stdTangent a n !₂[p 0, -p 1] = -!₂[stdTangent a n p 0, -stdTangent a n p 1] := by
  have hp' : ∃ j, n j = 0 ∧ ((!₂[p 0, -p 1] : ℝ²) 0 - (a + (j : ℕ) + 1 : ℝ)) ^ 2 +
      (!₂[p 0, -p 1] : ℝ²) 1 ^ 2 = (1 / 4) ^ 2 := by
    simpa [neg_sq] using hp
  rw [stdTangent, if_pos hp', stdTangent, if_pos hp]
  ext i
  fin_cases i <;> simp

theorem stdTangent_segment (a : ℕ) {k : ℕ} (n : Fin k → Fin 2) (j : Fin k) (hj : n j = 1)
    (q : ℝ²) (hq1 : q 1 = 0)
    (hq0 : q 0 ∈ Icc ((a + (j : ℕ) + 1 : ℝ) - 1 / 4) (a + (j : ℕ) + 1 + 1 / 4)) :
    stdTangent a n q = !₂[1, 0] := by
  rw [stdTangent, if_neg]
  rintro ⟨j', hj', hq⟩
  have hne : (j' : ℕ) ≠ j := fun h => by
    have e : j' = j := Fin.ext h
    subst e
    rw [hj] at hj'
    exact absurd hj' (by decide)
  rw [hq1] at hq
  obtain ⟨h1, h2⟩ := hq0
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have hc : ((j' : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
    have hd : 3 / 4 ≤ q 0 - (a + (j' : ℕ) + 1 : ℝ) := by linarith
    nlinarith [hd]
  · have hc : ((j : ℕ) : ℝ) + 1 ≤ (j' : ℕ) := by exact_mod_cast h
    have hd : 3 / 4 ≤ (a + (j' : ℕ) + 1 : ℝ) - q 0 := by linarith
    nlinarith [hd]

theorem stdTangent_reflect_segment (a : ℕ) {k : ℕ} (n : Fin k → Fin 2) (j : Fin k)
    (hj : n j = 1) (p : ℝ²) (hp1 : p 1 = 0)
    (hp0 : p 0 ∈ Icc ((a + (j : ℕ) + 1 : ℝ) - 1 / 4) (a + (j : ℕ) + 1 + 1 / 4)) :
    !₂[2 * (a + (j : ℕ) + 1 : ℝ) - p 0, 0] ∈ stdOneManifold a n ∧
      stdTangent a n !₂[2 * (a + (j : ℕ) + 1 : ℝ) - p 0, 0] =
        -!₂[-stdTangent a n p 0, stdTangent a n p 1] := by
  obtain ⟨h1, h2⟩ := hp0
  have hr : (!₂[2 * (a + (j : ℕ) + 1 : ℝ) - p 0, 0] : ℝ²) 0 ∈
      Icc ((a + (j : ℕ) + 1 : ℝ) - 1 / 4) (a + (j : ℕ) + 1 + 1 / 4) := by
    simp only [mem_Icc]
    constructor <;> simp <;> linarith
  refine ⟨mem_iUnion.2 ⟨j, ?_⟩, ?_⟩
  · rw [if_neg (by rw [hj]; decide)]
    exact ⟨by simp, hr⟩
  · rw [stdTangent_segment a n j hj _ (by simp) hr, stdTangent_segment a n j hj p hp1 ⟨h1, h2⟩]
    ext i
    fin_cases i <;> simp

namespace OpenClosedFurtherChecks

theorem not_subset_inter_iff {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanQuadrant 2) X]
    (hX : ∀ x : X, {F ∈ ChartedSpace.connectedFaces (m := 2) X | x ∈ F}.encard =
      ChartedSpace.cornerIndex (m := 2) x)
    {F₀ F₁ : Set X} (h₀ : ChartedSpace.IsFace (m := 2) X F₀)
    (h₁ : ChartedSpace.IsFace (m := 2) X F₁) :
    (∀ F ∈ ChartedSpace.connectedFaces (m := 2) X, ¬F ⊆ F₀ ∩ F₁) ↔
      ∀ x ∈ F₀ ∩ F₁, ChartedSpace.cornerIndex (m := 2) x = 2 ∧
        ∃ G₀ ∈ ChartedSpace.connectedFaces (m := 2) X,
          ∃ G₁ ∈ ChartedSpace.connectedFaces (m := 2) X,
            G₀ ≠ G₁ ∧ G₀ ⊆ F₀ ∧ G₁ ⊆ F₁ ∧ x ∈ G₀ ∧ x ∈ G₁ := by
  constructor
  · rintro h x ⟨hx₀, hx₁⟩
    obtain ⟨𝓕₀, h𝓕₀, -, rfl⟩ := h₀
    obtain ⟨𝓕₁, h𝓕₁, -, rfl⟩ := h₁
    obtain ⟨G₀, hG₀, hxG₀⟩ := hx₀
    obtain ⟨G₁, hG₁, hxG₁⟩ := hx₁
    have hne : G₀ ≠ G₁ := by
      rintro rfl
      exact h G₀ (h𝓕₀ hG₀) fun y hy => ⟨⟨G₀, hG₀, hy⟩, ⟨G₀, hG₁, hy⟩⟩
    refine ⟨le_antisymm ?_ ?_, G₀, h𝓕₀ hG₀, G₁, h𝓕₁ hG₁, hne, subset_sUnion_of_mem hG₀,
      subset_sUnion_of_mem hG₁, hxG₀, hxG₁⟩
    · unfold ChartedSpace.cornerIndex OpenPartialHomeomorph.cornerIndex
      exact (Finset.card_filter_le _ _).trans (by simp)
    · have hsub : ({G₀, G₁} : Set (Set X)) ⊆
          {F ∈ ChartedSpace.connectedFaces (m := 2) X | x ∈ F} := by
        rintro F (rfl | rfl)
        exacts [⟨h𝓕₀ hG₀, hxG₀⟩, ⟨h𝓕₁ hG₁, hxG₁⟩]
      have hle := Set.encard_le_encard hsub
      rw [Set.encard_pair hne, hX] at hle
      exact_mod_cast hle
  · rintro h F ⟨x, hx1, rfl⟩ hsub
    have hx : x ∈ closure (connectedComponentIn
        {y : X | ChartedSpace.cornerIndex (m := 2) y = 1} x) :=
      subset_closure (mem_connectedComponentIn hx1)
    have h2 := (h x (hsub hx)).1
    omega

theorem janichStructure_not_subset_inter_iff {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanQuadrant 2) X] (J : ChartedSpace.JanichStructure (m := 2) X 2) :
    (∀ F ∈ ChartedSpace.connectedFaces (m := 2) X, ¬F ⊆ J.face 0 ∩ J.face 1) ↔
      ∀ x ∈ J.face 0 ∩ J.face 1, ChartedSpace.cornerIndex (m := 2) x = 2 ∧
        ∃ G₀ ∈ ChartedSpace.connectedFaces (m := 2) X,
          ∃ G₁ ∈ ChartedSpace.connectedFaces (m := 2) X,
            G₀ ≠ G₁ ∧ G₀ ⊆ J.face 0 ∧ G₁ ⊆ J.face 1 ∧ x ∈ G₀ ∧ x ∈ G₁ :=
  not_subset_inter_iff J.encard_connectedFaces (J.isFace 0) (J.isFace 1)

theorem janichSurface_face_inter (M : JanichSurface.{u}) :
    ∀ x ∈ M.faces.face 0 ∩ M.faces.face 1, ChartedSpace.cornerIndex (m := 2) x = 2 ∧
      ∃ G₀ ∈ ChartedSpace.connectedFaces (m := 2) M.carrier,
        ∃ G₁ ∈ ChartedSpace.connectedFaces (m := 2) M.carrier,
          G₀ ≠ G₁ ∧ G₀ ⊆ M.faces.face 0 ∧ G₁ ⊆ M.faces.face 1 ∧ x ∈ G₀ ∧ x ∈ G₁ :=
  (janichStructure_not_subset_inter_iff M.faces).1 (M.faces.not_subset_inter 0 1 (by decide))

end OpenClosedFurtherChecks
