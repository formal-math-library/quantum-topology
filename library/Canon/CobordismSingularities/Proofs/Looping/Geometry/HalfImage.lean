import Canon.Bordism.Higher.FramedBoundary

/-!
# Maps of graph spaces that keep the hyperplane

A map of graph spaces that keeps the first coordinate of the point and of the vector and the
values, and carries the cuts through a set back to cuts, sends a graph that crosses the
hyperplane transversally to such a graph and keeps the condition on the frame along it.

## Main definitions

* `CobordismSingularities.Looping.KeepsWall Φ`: the first coordinates and the values are kept.
* `CobordismSingularities.Looping.PullsCuts I I' Φ G`: the new cuts come from old ones.

## Main results

* `CobordismSingularities.Looping.isTransverse_image`, `isInwardFramed_image`.
-/

open HigherBord Bundle

noncomputable section

namespace CobordismSingularities.Looping

variable {d d' l : ℕ} {K : Fin d → ℕ} {K' : Fin d' → ℕ} {X : Type} {F : Type} {E : X → Type}

/-- A map of triples that keeps the first coordinates and the values and depends for points only
on points. -/
structure KeepsWall (Φ : GraphInf F E d l → GraphInf F E d' l) : Prop where
  /-- The first coordinate of the point is kept. -/
  pointCoord : ∀ z, (Φ z).1.1.1 0 = z.1.1.1 0
  /-- The first coordinate of the vector is kept. -/
  vecCoord : ∀ z, (Φ z).1.2.1 0 = z.1.2.1 0
  /-- The value is kept. -/
  value : ∀ z, (Φ z).2 = z.2
  /-- The point depends only on the point. -/
  point : ∀ z z', z'.1.1 = z.1.1 → (Φ z').1.1 = (Φ z).1.1

/-- A map keeping the first coordinates keeps the half-space. -/
theorem KeepsWall.image_inter_halfSpace {Φ : GraphInf F E d l → GraphInf F E d' l}
    (hΦ : KeepsWall Φ) (G : Set (GraphInf F E d l)) :
    Φ '' (G ∩ GraphInf.halfSpace F E d l) = Φ '' G ∩ GraphInf.halfSpace F E d' l := by
  rw [← Set.image_inter_preimage]
  congr 2
  ext z
  show 0 ≤ z.1.1.1 0 ↔ 0 ≤ (Φ z).1.1.1 0
  rw [hΦ.pointCoord]

/-- Where the image of a point of `G` is in a new cut the point is in an old one, and vectors
tangent to the fibre of the old cut go to vectors tangent to the fibre of the new one. -/
def PullsCuts (I : ∀ i : Fin d, IntSimplex (K i) l) (I' : ∀ i : Fin d', IntSimplex (K' i) l)
    (Φ : GraphInf F E d l → GraphInf F E d' l) (G : Set (GraphInf F E d l)) : Prop :=
  ∀ (i : Fin d') (j : Fin (K' i + 1)), ∀ z ∈ G,
    (I' i).a j (Φ z).1.1.2.2 ≤ (Φ z).1.1.2.1 i → (Φ z).1.1.2.1 i ≤ (I' i).b j (Φ z).1.1.2.2 →
      ∃ (i₀ : Fin d) (j₀ : Fin (K i₀ + 1)),
        ((I i₀).a j₀ z.1.1.2.2 ≤ z.1.1.2.1 i₀ ∧ z.1.1.2.1 i₀ ≤ (I i₀).b j₀ z.1.1.2.2) ∧
          ∀ z', z'.1.1 = z.1.1 → (∀ i', i₀ ≤ i' → z'.1.2.2 i' = 0) →
            ∀ i', i ≤ i' → (Φ z').1.2.2 i' = 0

variable {I : ∀ i : Fin d, IntSimplex (K i) l} {I' : ∀ i : Fin d', IntSimplex (K' i) l}
  {Φ : GraphInf F E d l → GraphInf F E d' l}

/-- The image of a transverse graph is transverse. -/
theorem isTransverse_image (hΦ : KeepsWall Φ) {G : Set (GraphInf F E d l)}
    (h : GraphInf.IsTransverse I G) (hcut : PullsCuts I I' Φ G) :
    GraphInf.IsTransverse I' (Φ '' G) := by
  refine ⟨?_, fun i j => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩ h0
    rw [hΦ.pointCoord] at h0
    obtain ⟨z', hz', hpt, hne⟩ := h.1 z hz h0
    exact ⟨Φ z', ⟨z', hz', rfl⟩, hΦ.point z z' hpt, by rwa [hΦ.vecCoord]⟩
  · rintro _ ⟨z, hz, rfl⟩ h0 h1 h2
    rw [hΦ.pointCoord] at h0
    obtain ⟨i₀, j₀, ⟨ha, hb⟩, hbox'⟩ := hcut i j z hz h1 h2
    obtain ⟨z', hz', hpt, hne, hbox⟩ := h.2 i₀ j₀ z hz h0 ha hb
    exact ⟨Φ z', ⟨z', hz', rfl⟩, hΦ.point z z' hpt, by rwa [hΦ.vecCoord],
      hbox' z' hpt hbox⟩

/-- The image of a graph framed along the hyperplane is so framed. -/
theorem isInwardFramed_image {n : ℕ}
    {Φ : GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) d l →
      GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) d' l}
    (hΦ : KeepsWall Φ)
    {G : Set (GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) d l)}
    (h : GraphInf.IsInwardFramed G) : GraphInf.IsInwardFramed (Φ '' G) := by
  rintro _ ⟨z, hz, rfl⟩ h0
  rw [hΦ.pointCoord] at h0
  show SignType.sign ((show EuclideanSpace ℝ (Fin (n + 1)) from (Φ z).2.snd) (Fin.last n)) = _
  rw [hΦ.value, hΦ.vecCoord]
  exact h z hz h0

end CobordismSingularities.Looping
