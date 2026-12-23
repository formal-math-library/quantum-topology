/-
The strata of smoothed coordinates.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.SmoothedTriangulation
import Canon.Lemmas.DefectTQFT.SmoothBord.Smoothing.Independence
import Canon.Lemmas.DefectTQFT.SmoothBord.TransverseFamily
import Canon.Lemmas.Triangulation.SimplexDimension

/-!
# Strata of smoothed coordinates

The smoothed barycentric coordinates of a triangulated closed manifold or bordism are transverse to
each other, so that the points where given ones are the largest are the strata of a stratified
manifold or bordism.

## Main results

* `DefectTQFT.SmoothedTriangulation.isTransverseAt`
* `DefectTQFT.SmoothedBordism.isTransverseFamily`
-/

open OrientedStratified MaximalAtlas Manifold
open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT

variable {m : ℕ} {X Y : BordismB.ClosedOrientedManifold m}

private theorem smoothingError_pos (m : ℕ) : 0 < smoothingError m := by
  unfold smoothingError
  positivity

theorem smoothingError_mul_le {k : ℕ} (h : k ≤ m + 2) : 4 * smoothingError m * k ≤ 1 := by
  have h2 : (k : ℝ) ≤ m + 2 := by exact_mod_cast h
  unfold smoothingError
  rw [← mul_div_assoc, mul_one, ← div_div, div_self four_ne_zero, one_div, inv_mul_le_one₀]
  exacts [h2, by positivity]

/-- Some smoothed coordinate is positive. -/
theorem _root_.TriangulationB.IsSmoothedAt.exists_pos {M : Type*} [TopologicalSpace M]
    {T : TriangulationB M} {ε : ℝ} {l : M → Fin T.numVertices → ℝ} {x : M}
    (h : T.IsSmoothedAt ε l x) (hT : ∀ s ∈ T.complex.faces, 4 * ε * s.card ≤ 1) :
    ∃ v, 0 < l x v := by
  obtain ⟨s, hs, -⟩ := TriangulationB.exists_coordinates_mem (T := T) x
  have : Nonempty (Fin T.numVertices) := ⟨(T.nonempty_of_mem s hs).choose⟩
  obtain ⟨v, hv⟩ := Finite.exists_max (l x)
  have h1 := h.le_coordinates hT hv
  have h2 := (norm_le_pi_norm (l x - coordinates T x) v).trans_lt h.norm_sub_lt
  exact ⟨v, by linarith [(abs_lt.1 h2).1, Pi.sub_apply (l x) (coordinates T x) v]⟩

/-- The largest smoothed coordinates are those of vertices of one simplex. -/
theorem _root_.TriangulationB.IsSmoothedAt.exists_largest_subset {M : Type*} [TopologicalSpace M]
    {T : TriangulationB M} {ε : ℝ} {l : M → Fin T.numVertices → ℝ} {x : M}
    (h : T.IsSmoothedAt ε l x) (hT : ∀ s ∈ T.complex.faces, 4 * ε * s.card ≤ 1) :
    ∃ s ∈ T.faces, largest (l x) ⊆ s :=
  let ⟨s, hs, h1⟩ := TriangulationB.exists_coordinates_mem (T := T) x
  ⟨s, hs, fun v hv => by_contra fun hv' => ((norm_nonneg _).trans_lt h.norm_sub_lt).not_ge
    ((h.le_coordinates hT (mem_largest.1 hv)).trans_eq (h1.2 v hv'))⟩

namespace SmoothedTriangulation

variable (s : SmoothedTriangulation X)

theorem smoothingError_mul_card_le {t : Finset (Fin s.toTriangulation.numVertices)}
    (ht : t ∈ s.toTriangulation.complex.faces) : 4 * smoothingError m * t.card ≤ 1 := by
  have := s.isOfClass.card_le_finrank ht
  rw [finrank_euclideanSpace_fin] at this
  exact smoothingError_mul_le (by omega)

/-- Some smoothed coordinate is positive. -/
theorem exists_pos (x : X.carrier) : ∃ v, 0 < s.coord x v :=
  (s.isSmoothed.isSmoothedAt x).exists_pos fun _ => s.smoothingError_mul_card_le

/-- The smoothed coordinates are transverse to each other. -/
theorem isTransverseAt (o : Manifold.Orientation (𝓡 m) X.carrier) (x : X.carrier) :
    IsTransverseAt (ofOrientation o) s.coord x := by
  have : Nonempty (Fin s.toTriangulation.numVertices) := ⟨(s.exists_pos x).choose⟩
  exact isTransverseAt_ofOrientation o (.of_forall fun y => s.isSmoothed.contMDiff y)
    (affineIndependent_largest (P := EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) (b := s.coord x)
      (g := fun v => mfderiv (𝓡 m) 𝓘(ℝ, ℝ) (fun y => s.coord y v) x)
      (s.isSmoothed.affineIndependent_mfderiv s.isOfClass (smoothingError_pos m)
        (fun _ => s.smoothingError_mul_card_le) x))

end SmoothedTriangulation

variable {W : BordismB X Y} {s : SmoothedTriangulation X} {t : SmoothedTriangulation Y}

namespace SmoothedBordism

variable (u : SmoothedBordism W s t)

theorem smoothingError_mul_card_le {r : Finset (Fin u.toTriangulation.numVertices)}
    (hr : r ∈ u.toTriangulation.complex.faces) : 4 * smoothingError m * r.card ≤ 1 := by
  have := u.isOfClass.card_le_finrank hr
  rw [finrank_euclideanSpace_fin] at this
  exact smoothingError_mul_le (by omega)

/-- Some smoothed coordinate is positive. -/
theorem exists_pos (x : W.carrier) : ∃ v, 0 < u.coord x v :=
  (u.isSmoothed.isSmoothedAt x).exists_pos fun _ => u.smoothingError_mul_card_le

theorem exists_largest_subset (x : W.carrier) :
    ∃ c ∈ u.toTriangulation.faces, largest (u.coord x) ⊆ c :=
  (u.isSmoothed.isSmoothedAt x).exists_largest_subset fun _ => u.smoothingError_mul_card_le

/-- The smoothed coordinates of a bordism are a transverse family. -/
theorem isTransverseFamily : W.IsTransverseFamily s.coord t.coord u.coord where
  isTransverseAt x := by
    have : Nonempty (Fin u.toTriangulation.numVertices) := ⟨(u.exists_pos (innerVal x)).choose⟩
    exact isTransverseAt_innerVal _ (.of_forall fun y => u.isSmoothed.contMDiff y)
      (u.isSmoothed.affineIndependent_mfderiv u.isOfClass (smoothingError_pos m)
        (fun _ => u.smoothingError_mul_card_le) _)
  exists_inCollar := ⟨u.inVertex, u.strictMono_inVertex, u.isSmoothed.exists_inCollar⟩
  exists_outCollar := ⟨u.outVertex, u.strictMono_outVertex, u.isSmoothed.exists_outCollar⟩
  exists_pos_in := s.exists_pos
  exists_pos_out := t.exists_pos

end SmoothedBordism

end DefectTQFT

end
