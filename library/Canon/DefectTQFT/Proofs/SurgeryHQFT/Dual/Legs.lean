/-
The legs of the dual graph in a regular system.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.System
import Canon.Lemmas.Manifold.TangentBundleExt
import Mathlib.Geometry.Manifold.MFDeriv.Tangent

/-!
# The legs in a space

The legs of the model, carried into the space by the tetrahedra, with their framings.  Around a
common face two of them are the straight line through the origin of the sewn chart, with constant
framing; at a free face of a regular system a leg runs along the collar.

## Main results

* `DefectTQFT.TetraSystem.chart_inward_mate`: the two tetrahedra agree on a common face.
* `DefectTQFT.TetraSystem.eq_of_chart_eq`: points of legs and squares meet only by the gluing.
* `DefectTQFT.TetraSystem.sew_eventuallyEq_left`, `DefectTQFT.TetraSystem.sew_eventuallyEq_right`:
  the sewn chart beside the face.
* `DefectTQFT.TetraSystem.legFrame_one`: the framed end of a leg.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology
open BordismB RibbonGraphB

noncomputable section

namespace DefectTQFT

theorem tangentMap_congr_germ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (2 + 1)) M]
    {f g : E → M} {x v : E} (h : f =ᶠ[𝓝 x] g) :
    tangentMap 𝓘(ℝ, E) (𝓡∂ (2 + 1)) f ⟨x, v⟩ = tangentMap 𝓘(ℝ, E) (𝓡∂ (2 + 1)) g ⟨x, v⟩ :=
  Manifold.tangentBundle_ext h.self_of_nhds
    (congrArg (fun L : E →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => L v) h.mfderiv_eq)

namespace DualModel

theorem bary_combination (c : Fin 4 → ℝ) (h : ∑ i, c i = 1) :
    bary (∑ i, c i • vertex i) = c := by
  funext i
  rw [Fin.sum_univ_four] at h
  fin_cases i <;> simp [bary, vertex, Fin.sum_univ_four] <;> linarith

end DualModel

namespace TetraSystem

theorem inward_zero_zero (j : Fin 4) (s : ℝ) :
    inward j 0 0 s = (1 - s) • DualModel.leg j 1 := by
  rw [inward, DualModel.leg_one, Finset.sum_erase_eq_sub (Finset.mem_univ j), Fin.sum_univ_four]
  fin_cases j <;>
    (refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [Fin.succAbove, DualModel.vertex] <;> ring)

theorem leg_eq_inward {j : Fin 4} {t : ℝ} (ht : 4 / 5 ≤ t) :
    DualModel.leg j t = inward j 0 0 (17 / 20 * (1 - t)) := by
  rw [inward_zero_zero, DualModel.leg_eq_smul ht]
  congr 1
  ring

/-- The three vertices of the face in the model, weighted. -/
def faceWeights (u v : ℝ) : Fin 3 → ℝ :=
  ![1 / 3 + u, 1 / 3 + v, 1 / 3 - u - v]

theorem inward_face (j : Fin 4) (u v : ℝ) :
    inward j u v 0 = ∑ i, faceWeights u v i • DualModel.vertex (j.succAbove i) := by
  simp [inward, faceWeights, Fin.sum_univ_three]

theorem faceWeights_mem {u v : ℝ} (hu : |u| < 1 / 6) (hv : |v| < 1 / 6) :
    faceWeights u v ∈ stdSimplex ℝ (Fin 3) := by
  rw [abs_lt] at hu hv
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> simp [faceWeights] <;> linarith
  · simp [faceWeights, Fin.sum_univ_three]
    ring

theorem bary_inward_face (j : Fin 4) (u v : ℝ) :
    DualModel.bary (inward j u v 0) = Fin.insertNth (α := fun _ => ℝ) j 0 (faceWeights u v) := by
  have h : inward j u v 0 =
      ∑ i, Fin.insertNth (α := fun _ => ℝ) j 0 (faceWeights u v) i • DualModel.vertex i := by
    rw [Fin.sum_univ_succAbove _ j, inward_face]
    simp
  rw [h, DualModel.bary_combination]
  rw [Fin.sum_univ_succAbove _ j]
  simp [faceWeights, Fin.sum_univ_three]
  ring

variable {W : Type} [TopologicalSpace W] {B : Set W} (T : TetraSystem W B)

theorem chart_of_mem {t : Fin T.card} {p : ℝ × ℝ × ℝ}
    (h : DualModel.bary p ∈ stdSimplex ℝ (Fin 4)) : T.chart t p = T.cell t ⟨_, h⟩ :=
  dif_pos h

theorem chart_inward_face (a : Fin T.card × Fin 4) {u v : ℝ} (hu : |u| < 1 / 6)
    (hv : |v| < 1 / 6) :
    T.chart a.1 (inward a.2 u v 0) =
      T.cell a.1 (stdSimplex.map a.2.succAbove ⟨_, faceWeights_mem hu hv⟩) := by
  have e : DualModel.bary (inward a.2 u v 0) =
      (stdSimplex.map a.2.succAbove ⟨_, faceWeights_mem hu hv⟩ : Fin 4 → ℝ) := by
    rw [bary_inward_face, stdSimplex.map_coe]
    funext i
    rcases Fin.eq_self_or_eq_succAbove a.2 i with rfl | ⟨m, rfl⟩
    · rw [Fin.insertNth_apply_same, FunOnFinite.linearMap_apply_apply]
      simp [Fin.succAbove_ne]
    · rw [Fin.insertNth_apply_succAbove, FunOnFinite.linearMap_apply_apply]
      simp [Finset.sum_filter]
      rfl
  rw [T.chart_of_mem (e ▸ (stdSimplex.map a.2.succAbove ⟨_, faceWeights_mem hu hv⟩).2)]
  exact congrArg _ (Subtype.ext e)

/-- The two tetrahedra at a common face agree on it near its barycentre. -/
theorem chart_inward_mate {a b : Fin T.card × Fin 4} (h : T.mate a = some b) {u v : ℝ}
    (hu : |u| < 1 / 6) (hv : |v| < 1 / 6) :
    T.chart a.1 (inward a.2 u v 0) = T.chart b.1 (inward b.2 u v 0) := by
  rw [T.chart_inward_face a hu hv, T.chart_inward_face b hu hv]
  exact T.cell_face a b h _

/-- Below the face the sewn chart is the first tetrahedron. -/
theorem sew_eventuallyEq_left (a b : Fin T.card × Fin 4) {w : ℝ × ℝ × ℝ} (hw : w.2.2 < 0) :
    T.sew a b =ᶠ[𝓝 w] fun z => T.chart a.1 (inward a.2 z.1 z.2.1 (-z.2.2)) := by
  filter_upwards [(isOpen_lt (by fun_prop : Continuous fun z : ℝ × ℝ × ℝ => z.2.2)
    continuous_const).mem_nhds hw] with z hz
  exact if_pos (le_of_lt hz)

/-- Above the face the sewn chart is the second tetrahedron. -/
theorem sew_eventuallyEq_right (a b : Fin T.card × Fin 4) {w : ℝ × ℝ × ℝ} (hw : 0 < w.2.2) :
    T.sew a b =ᶠ[𝓝 w] fun z => T.chart b.1 (inward b.2 z.1 z.2.1 z.2.2) := by
  filter_upwards [(isOpen_lt continuous_const
    (by fun_prop : Continuous fun z : ℝ × ℝ × ℝ => z.2.2)).mem_nhds hw] with z hz
  exact if_neg (not_le.2 hz)

/-- The point `t` of the leg to the face `a`. -/
def legPoint (a : Fin T.card × Fin 4) (t : ℝ) : W :=
  T.chart a.1 (DualModel.leg a.2 t)

theorem openTetrahedron_mem_stdSimplex {p : ℝ × ℝ × ℝ} (hp : p ∈ DualModel.openTetrahedron) :
    DualModel.bary p ∈ stdSimplex ℝ (Fin 4) :=
  ⟨fun i => (hp i).le, DualModel.sum_bary p⟩

theorem bary_leg_one (j : Fin 4) :
    DualModel.bary (DualModel.leg j 1) = Fin.insertNth (α := fun _ => ℝ) j 0 (fun _ => 1 / 3) := by
  rw [show DualModel.leg j 1 = inward j 0 0 0 by rw [inward_zero_zero]; simp, bary_inward_face]
  refine congrArg _ (funext fun i => ?_)
  fin_cases i <;> simp [faceWeights]

/-- The barycentric coordinates of a point of a piece: positive inside, one vanishing at an end. -/
theorem exists_piece_coords {p : ℝ × ℝ × ℝ}
    (hp : p ∈ DualModel.openTetrahedron ∪ range fun j => DualModel.leg j 1) :
    ∃ h : DualModel.bary p ∈ stdSimplex ℝ (Fin 4),
      (Finset.univ.filter fun i => (⟨_, h⟩ : stdSimplex ℝ (Fin 4)) i = 0).card ≤ 1 ∧
        ∀ i, DualModel.bary p i = 0 → p = DualModel.leg i 1 := by
  rcases hp with hp | ⟨j, rfl⟩
  · refine ⟨openTetrahedron_mem_stdSimplex hp, Finset.card_le_one.2 fun i hi => ?_,
      fun i hi => absurd hi (hp i).ne'⟩
    exact absurd (Finset.mem_filter.1 hi).2 (hp i).ne'
  · have hz : ∀ i, DualModel.bary (DualModel.leg j 1) i = 0 → i = j := fun i hi => by
      rw [bary_leg_one] at hi
      rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨m, rfl⟩
      · rfl
      · simp at hi
    refine ⟨⟨fun i => ?_, DualModel.sum_bary _⟩, Finset.card_le_one.2 fun i hi i' hi' => ?_,
      fun i hi => by rw [hz i hi]⟩
    · rw [bary_leg_one]
      rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨m, rfl⟩ <;> simp
    · rw [hz i (Finset.mem_filter.1 hi).2, hz i' (Finset.mem_filter.1 hi').2]

/-- Points of pieces meet only at the ends of two legs to one face. -/
theorem eq_of_chart_eq {t t' : Fin T.card} {p p' : ℝ × ℝ × ℝ}
    (hp : p ∈ DualModel.openTetrahedron ∪ range fun j => DualModel.leg j 1)
    (hp' : p' ∈ DualModel.openTetrahedron ∪ range fun j => DualModel.leg j 1)
    (h : T.chart t p = T.chart t' p') :
    (t = t' ∧ p = p') ∨ ∃ j j', T.mate (t, j) = some (t', j') ∧ p = DualModel.leg j 1 ∧
      p' = DualModel.leg j' 1 := by
  obtain ⟨hy, hc, hz⟩ := exists_piece_coords hp
  obtain ⟨hy', -, hz'⟩ := exists_piece_coords hp'
  rw [T.chart_of_mem hy, T.chart_of_mem hy'] at h
  rcases T.cell_injective t t' ⟨_, hy⟩ ⟨_, hy'⟩ hc h with
    ⟨rfl, he⟩ | ⟨j, j', hm, hj, hj', -⟩
  · refine Or.inl ⟨rfl, ?_⟩
    have e : DualModel.bary p = DualModel.bary p' := congrArg Subtype.val he
    rw [← DualModel.sum_bary_smul_vertex p, e, DualModel.sum_bary_smul_vertex]
  · exact Or.inr ⟨j, j', hm, hz j hj, hz' j' hj'⟩

/-- A point of the boundary on a piece is the end of a leg to a free face. -/
theorem chart_mem_boundary {t : Fin T.card} {p : ℝ × ℝ × ℝ}
    (hp : p ∈ DualModel.openTetrahedron ∪ range fun j => DualModel.leg j 1)
    (h : T.chart t p ∈ B) : ∃ j, T.mate (t, j) = none ∧ p = DualModel.leg j 1 := by
  obtain ⟨hy, hc, hz⟩ := exists_piece_coords hp
  rw [T.chart_of_mem hy] at h
  obtain ⟨j, hj, hm⟩ := (T.mem_boundary t ⟨_, hy⟩ hc).1 h
  exact ⟨j, hm, hz j hj⟩

theorem leg_mem_piece (j : Fin 4) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    DualModel.leg j s ∈ DualModel.openTetrahedron ∪ range fun j => DualModel.leg j 1 := by
  rcases hs.2.lt_or_eq with h | rfl
  · exact Or.inl (DualModel.leg_mem_openTetrahedron j ⟨hs.1, h⟩)
  · exact Or.inr ⟨j, rfl⟩

/-- Points of legs meet only at the barycentre of a common face. -/
theorem legPoint_eq {a b : Fin T.card × Fin 4} {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (h : T.legPoint a s = T.legPoint b t) :
    (a = b ∧ s = t) ∨ (T.mate a = some b ∧ s = 1 ∧ t = 1) := by
  rcases T.eq_of_chart_eq (leg_mem_piece _ hs) (leg_mem_piece _ ht) h with
    ⟨e, hp⟩ | ⟨j, j', hm, hp, hp'⟩
  · obtain ⟨e', hst⟩ := DualModel.leg_injective hs.1 ht.1 hp
    exact Or.inl ⟨Prod.ext e e', hst⟩
  · obtain ⟨rfl, h1⟩ := DualModel.leg_injective hs.1 zero_le_one hp
    obtain ⟨rfl, h1'⟩ := DualModel.leg_injective ht.1 zero_le_one hp'
    exact Or.inr ⟨hm, h1, h1'⟩

section Framing

variable {P Q : ClosedOrientedManifold 2} {V : BordismB P Q}
  (S : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier))

open Classical in
/-- The framing of the leg to the face `a`: the image of that of the model, at the face itself
half the vector from the last to the first vertex of the face. -/
def legFrame (a : Fin S.card × Fin 4) (t : ℝ) : TangentBundle (𝓡∂ (2 + 1)) V.carrier :=
  ⟨S.legPoint a t, @ite (EuclideanSpace ℝ (Fin (2 + 1))) (t = 1) _
    (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (fun z : ℝ × ℝ => S.chart a.1 (inward a.2 z.1 z.2 0)) 0
      ((1 / 2 : ℝ), (0 : ℝ)))
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (S.chart a.1) (DualModel.leg a.2 t)
      (DualModel.legFraming a.2 t))⟩

variable {S}

theorem legPoint_one (a : Fin S.card × Fin 4) :
    S.legPoint a 1 = S.chart a.1 (inward a.2 0 0 0) := by
  show S.chart a.1 (DualModel.leg a.2 1) = _
  rw [leg_eq_inward (by norm_num : (4 : ℝ) / 5 ≤ 1)]
  simp

/-- The framed end of a leg, from a map that is the face near its barycentre. -/
theorem legFrame_one {a : Fin S.card × Fin 4} {f : ℝ × ℝ → V.carrier}
    (h : (fun z : ℝ × ℝ => S.chart a.1 (inward a.2 z.1 z.2 0)) =ᶠ[𝓝 0] f) :
    S.legFrame a 1 =
      tangentMap 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) f ⟨0, ((1 / 2 : ℝ), (0 : ℝ))⟩ := by
  rw [← tangentMap_congr_germ h]
  exact Manifold.tangentBundle_ext (legPoint_one a) (if_pos rfl)

end Framing

end TetraSystem

end DefectTQFT

end
