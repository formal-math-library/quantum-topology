/-
Tubes of a framed tangle without circles, as a bottom-top tangle in the cube.
-/
import Canon.Lemmas.FiniteTypeFoundations.Examples.CubeCobordism
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.Placement

/-!
# Tangles of tubes in the cube

Tubes around a framed tangle without closed components are a bottom-top tangle in the cube, and
the framed tangle is a surgery presentation of it.

## Main definitions

* `FiniteTypeFoundations.LineCap.cubeTangle`.

## Main results

* `FiniteTypeFoundations.LineCap.isSurgeryPresentation_cubeTangle`.
-/

open Set Topology Metric

noncomputable section

namespace FiniteTypeFoundations.LineCap

variable {g f : ℕ} {S : FramedTangleB (g + f) 0} {K : ArcIndex g f → ℝ × ℂ → Space}
  {J : Fin 0 → ℝ × ℂ → Space}

theorem tube_mem_standardCube (hT : AreTubesOf S K J) (a : ArcIndex g f) (p : TubeDomain) :
    K a ((p.1 : ℝ), (p.2 : ℂ)) ∈ standardCube := by
  have hw := mem_closedBall_zero_iff.1 p.2.2
  rcases eq_or_ne (p.1 : ℝ) 0 with h | h
  · rw [h, (hT.2.2.1 a _ hw).1]
    exact (mem_modelSurface_zero.1 (endPoint a false p.2).2).1
  rcases eq_or_ne (p.1 : ℝ) 1 with h' | h'
  · rw [h', (hT.2.2.1 a _ hw).2]
    exact (mem_modelSurface_zero.1 (endPoint a true p.2).2).1
  exact openCube_subset_standardCube
    (hT.2.2.2.1 a _ ⟨p.1.2.1.lt_of_ne h.symm, p.1.2.2.lt_of_ne h'⟩ _ hw)

/-- The tube of the component `a` in the cube. -/
def cubeTube (hT : AreTubesOf S K J) (a : ArcIndex g f) : C(TubeDomain, ↥standardCube) :=
  ⟨fun p => ⟨_, tube_mem_standardCube hT a p⟩,
    ((hT.1 a).1.continuous.comp (by fun_prop :
      Continuous fun p : TubeDomain => (((p.1 : ℝ), (p.2 : ℂ)) : ℝ × ℂ))).subtype_mk _⟩

/-- The tubes as a bottom-top tangle in the cube. -/
def cubeTangle (hT : AreTubesOf S K J) : BottomTopTangle g f where
  toCobordism := cubeCobordism
  tube := cubeTube hT
  isEmbedding_tube := by
    have : T2Space cubeCobordism.carrier := cubeCobordism.isTopologicalManifold.t2Space
    refine (Continuous.isClosedEmbedding ?_ ?_).isEmbedding
    · exact continuous_prod_of_discrete_left.2 fun a => (cubeTube hT a).continuous
    · rintro ⟨a, t, w⟩ ⟨b, s, v⟩ e
      have h := hT.2.2.2.2.2.1 (x₁ := (a, (t : ℝ), (w : ℂ))) (x₂ := (b, (s : ℝ), (v : ℂ)))
        ⟨t.2, mem_closedBall_zero_iff.1 w.2⟩ ⟨s.2, mem_closedBall_zero_iff.1 v.2⟩
        (congrArg Subtype.val e)
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, ht, hw⟩ := h
      exact Prod.ext rfl (Prod.ext (Subtype.ext ht) (Subtype.ext hw))
  tube_zero a w := Subtype.ext (hT.2.2.1 a w (mem_closedBall_zero_iff.1 w.2)).1
  tube_one a w := Subtype.ext (hT.2.2.1 a w (mem_closedBall_zero_iff.1 w.2)).2
  tube_notMem a t w h0 h1 h := by
    refine (mem_boundary_standardCube _).1 h ?_
    exact hT.2.2.2.1 a t ⟨t.2.1.lt_of_ne fun e => h0 (Subtype.ext e.symm),
      t.2.2.lt_of_ne fun e => h1 (Subtype.ext e)⟩ w (mem_closedBall_zero_iff.1 w.2)

/-- A framed tangle presents the tangle of its tubes. -/
theorem isSurgeryPresentation_cubeTangle (hT : AreTubesOf S K J) :
    IsSurgeryOn S (cubeTangle hT) := by
  refine ⟨K, J, hT, ⟨fun q => ⟨q.1, q.2.1⟩, continuous_subtype_val.subtype_mk _⟩,
    fun j => j.elim0,
    fun q q' e => Subtype.ext (congrArg (fun x : ↥standardCube => (x : Space)) e),
    fun p => p.1.elim0, ?_, fun q j => j.elim0, fun q q' e => Subtype.ext e,
    fun q a p e => Subtype.ext e, fun q j => j.elim0⟩
  exact Set.eq_univ_of_forall fun (x : ↥standardCube) => Or.inl
    ⟨⟨(x : Space), x.2, by simp⟩, rfl⟩

/-- A point of the cube is in the exterior when it is off the open tubes. -/
theorem mem_exterior_cubeTangle (hT : AreTubesOf S K J) (x : ↥standardCube) :
    x ∈ (cubeTangle hT).exterior ↔
      (x : Space) ∉ ⋃ a, K a '' (Icc (0 : ℝ) 1 ×ˢ ball (0 : ℂ) 1) := by
  show ¬ (x ∈ ⋃ a, (cubeTangle hT).openTube a) ↔ _
  refine not_congr ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨a, ⟨⟨t, w⟩, hw, rfl⟩⟩ := mem_iUnion.1 h
    exact mem_iUnion.2 ⟨a, ((t : ℝ), (w : ℂ)), ⟨t.2, mem_ball_zero_iff.2 hw⟩, rfl⟩
  · obtain ⟨a, ⟨t, w⟩, ⟨ht, hw⟩, e⟩ := mem_iUnion.1 h
    rw [mem_ball_zero_iff] at hw
    exact mem_iUnion.2 ⟨a,
      (⟨t, ht⟩, ⟨w, mem_closedBall_zero_iff.2 (by linarith)⟩), hw, Subtype.ext e⟩

end FiniteTypeFoundations.LineCap

end
