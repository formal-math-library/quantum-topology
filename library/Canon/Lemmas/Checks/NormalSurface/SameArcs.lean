import Canon.Lemmas.NormalSurface.Skeleton.FaceIsotopy
import Canon.Lemmas.NormalSurface.TetrahedronExtension

/-!
# Discs in a tetrahedron with equally many arcs at each corner

Two properly embedded discs which cut a tetrahedron into balls, and whose boundaries consist of
equally many normal arcs at each corner of each face, are carried onto one another by a
homeomorphism of the tetrahedron which preserves the faces.

## Main results

* `NormalSurface.Checks.exists_boundaryMap`: the homeomorphism on the boundary, for all sets.
* `NormalSurface.Checks.exists_isFacePreserving_image_eq`: the homeomorphism, for discs.
-/

open Set Metric Topology

namespace NormalSurface.Checks

variable {Z Z' : Set (stdSimplex ℝ (Fin 4))} {n : Fin 4 → Fin 4 → ℕ}
  {L L' : Fin 4 → Fin 4 → ℕ → Set (stdSimplex ℝ (Fin 4))}

/-- A corner arc misses the vertices. -/
theorem cornerPoint_notMem {a b v : Fin 4} {A : Set (stdSimplex ℝ (Fin 4))}
    (h : IsCornerArc a b A) : cornerPoint v ∉ A := by
  obtain ⟨-, ψ, c, hψ, hb, hc, rfl⟩ := h
  rintro ⟨x, ⟨hx, hx0⟩, hxv⟩
  have hv : x = cornerPoint v := (eq_cornerPoint_iff v x).2 fun i hi =>
    (hψ.apply_eq_zero_iff x hx i).1 (by rw [hxv, cornerPoint_apply, Pi.single_eq_of_ne hi])
  have hva : v ≠ a := fun e => by
    have : (x : Fin 4 → ℝ) a = 0 := hx
    rw [hv, cornerPoint_apply, e, Pi.single_eq_same] at this
    exact one_ne_zero this
  have h0 : c v = 0 := by rw [← affineValue_cornerPoint c v, ← hv]; exact hx0
  rcases eq_or_ne v b with rfl | hvb
  · exact hb.ne h0
  · exact (hc v hva hvb).ne' h0

/-- A set that meets the faces in arcs misses the vertices. -/
theorem cornerPoint_notMem_of_isArcLayout (hL : ∀ a, IsArcLayout a (n a) (L a))
    (hu : ∀ a, layoutUnion (n a) (L a) = Z ∩ faceSet a) (v : Fin 4) : cornerPoint v ∉ Z := by
  intro hv
  obtain ⟨a, ha⟩ := exists_ne v
  obtain ⟨b, i, hi, hvL⟩ := mem_layoutUnion.1
    ((hu a).superset ⟨hv, cornerPoint_mem_faceSet ha.symm⟩)
  exact cornerPoint_notMem ((hL a).isCornerArc b i hi) hvL

/-- Two sets which meet every face in equally many arcs at each corner have the same trace on the
boundary of the tetrahedron, up to a homeomorphism of the boundary which preserves the faces. -/
theorem exists_boundaryMap (hL : ∀ a, IsArcLayout a (n a) (L a))
    (hL' : ∀ a, IsArcLayout a (n a) (L' a))
    (hu : ∀ a, layoutUnion (n a) (L a) = Z ∩ faceSet a)
    (hu' : ∀ a, layoutUnion (n a) (L' a) = Z' ∩ faceSet a) :
    ∃ g : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4), Continuous g ∧
      BijOn g simplexBoundary simplexBoundary ∧
      (∀ x ∈ simplexBoundary, ∀ i, (g x : Fin 4 → ℝ) i = 0 ↔ (x : Fin 4 → ℝ) i = 0) ∧
      g '' (Z ∩ simplexBoundary) = Z' ∩ simplexBoundary := by
  choose Φ hΦ _ hΦ1 using fun a => exists_faceIsotopy (hL a) (hL' a) (hu a) (hu' a)
    (cornerPoint_notMem_of_isArcLayout hL hu) (cornerPoint_notMem_of_isArcLayout hL' hu')
  obtain ⟨b, hb, hbij, hz⟩ := exists_boundaryFamily hΦ
  refine ⟨fun x => b (1, x), by fun_prop, hbij 1, hz 1, ?_⟩
  have hS (W : Set (stdSimplex ℝ (Fin 4))) : W ∩ simplexBoundary = ⋃ a, W ∩ faceSet a := by
    ext x
    simp [simplexBoundary, faceSet]
  rw [hS, hS, image_iUnion]
  refine iUnion_congr fun a => ?_
  rw [← hΦ1 a]
  exact image_congr fun x hx => hb a 1 x hx.2

/-- Two discs which cut the tetrahedron into balls and meet every face in equally many arcs at each
corner are carried onto one another by a homeomorphism which preserves the faces. -/
theorem exists_isFacePreserving_image_eq
    (hZ : ∃ A B, BallCut.IsCut (EuclideanSpace ℝ (Fin 3)) ℂ simplexBoundary Z A B)
    (hZ' : ∃ A B, BallCut.IsCut (EuclideanSpace ℝ (Fin 3)) ℂ simplexBoundary Z' A B)
    (hL : ∀ a, IsArcLayout a (n a) (L a)) (hL' : ∀ a, IsArcLayout a (n a) (L' a))
    (hu : ∀ a, layoutUnion (n a) (L a) = Z ∩ faceSet a)
    (hu' : ∀ a, layoutUnion (n a) (L' a) = Z' ∩ faceSet a) :
    ∃ φ : stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4), IsFacePreserving φ ∧ φ '' Z = Z' := by
  obtain ⟨g, hg, hb, hz, hgZ⟩ := exists_boundaryMap hL hL' hu hu'
  obtain ⟨φ, hφ, hφZ⟩ := BallCut.exists_homeomorph_image_eq isBallPair_tetrahedron
    (D := fun _ : Fin 1 => Z) (D' := fun _ : Fin 1 => Z')
    (fun i j hij => (hij (Subsingleton.elim i j)).elim)
    (fun i j hij => (hij (Subsingleton.elim i j)).elim) (fun _ => hZ) (fun _ => hZ')
    (fun i j hij => (hij (Subsingleton.elim i j)).elim) hg.continuousOn hb fun _ => hgZ
  refine ⟨φ, fun x a => ?_, hφZ 0⟩
  by_cases hx : x ∈ simplexBoundary
  · rw [hφ hx]
    exact hz x hx a
  · refine ⟨fun h0 => ?_, fun h0 => (hx ⟨a, h0⟩).elim⟩
    obtain ⟨y, hy, hyx⟩ := hb.surjOn (show φ x ∈ simplexBoundary from ⟨a, h0⟩)
    rw [← hφ hy] at hyx
    exact (hx (φ.injective hyx ▸ hy)).elim

end NormalSurface.Checks
