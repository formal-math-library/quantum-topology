import Canon.Lemmas.DiscEmbedding.Endgame.FlatHandle
import Canon.Lemmas.TopManifold.DiscBundleOpen
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# The flat disc of a filled handle

Let the inside of a filling of the handle, with the attaching collar, lie in a 4-manifold `M` so
that exactly the outer circle times the fibres goes to the boundary. The flat handle, continued by
the collar, is then a flat disc in `M`, and over its circle it is the given map.
-/

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace DiscEmbedding

open BingWhitehead (SolidTorus torusInterior)

/-- The attaching collar over the fibres of radius `3/8`. -/
def thinCollar : Set (ℂ × ℂ) := collar ∩ {x | ‖x.2‖ ≤ 3 / 8}

theorem mem_thinCollar_of_one_le {x : ℂ × ℂ} (h : 1 ≤ ‖x.1‖) (h1 : ‖x.1‖ ≤ 2)
    (h2 : ‖x.2‖ ≤ 3 / 8) : x ∈ thinCollar :=
  ⟨⟨h, h1, by linarith⟩, h2⟩

/-- The coordinates of the flat disc in the handle with its collar. -/
noncomputable def discCoord
    (p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × EuclideanSpace ℝ (Fin 2)) : ℂ × ℂ :=
  ((2 : ℝ) • Complex.orthonormalBasisOneI.repr.symm p.1,
    (3 / 8 : ℝ) • Complex.orthonormalBasisOneI.repr.symm
      (Homeomorph.unitBall p.2 : EuclideanSpace ℝ (Fin 2)))

variable (p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × EuclideanSpace ℝ (Fin 2))

theorem norm_discCoord_fst : ‖(discCoord p).1‖ = 2 * ‖(p.1 : EuclideanSpace ℝ (Fin 2))‖ := by
  rw [discCoord, norm_smul, LinearIsometryEquiv.norm_map, Real.norm_two]

theorem norm_discCoord_fst_le : ‖(discCoord p).1‖ ≤ 2 := by
  rw [norm_discCoord_fst]
  linarith [mem_closedBall_zero_iff.1 p.1.2]

theorem norm_discCoord_snd_le : ‖(discCoord p).2‖ ≤ 3 / 8 := by
  rw [discCoord, norm_smul, LinearIsometryEquiv.norm_map, Real.norm_of_nonneg (by norm_num)]
  exact mul_le_of_le_one_right (by norm_num)
    (mem_ball_zero_iff.1 (Homeomorph.unitBall p.2).2).le

theorem continuous_discCoord : Continuous discCoord := by
  unfold discCoord
  fun_prop

theorem injective_discCoord : Injective discCoord := by
  intro p q h
  refine Prod.ext (Subtype.ext (Complex.orthonormalBasisOneI.repr.symm.injective
    (smul_right_injective ℂ (two_ne_zero' ℝ) (congrArg Prod.fst h :))))
    (Homeomorph.unitBall.injective (Subtype.ext (Complex.orthonormalBasisOneI.repr.symm.injective
      (smul_right_injective ℂ (show (3 / 8 : ℝ) ≠ 0 by norm_num) (congrArg Prod.snd h :)))))

namespace DesignFilling

variable {T : LevelTori ℂ (SolidTorus ℂ)} (F : DesignFilling T)
  (hroot : ∀ j, range (T.chart [] j) ⊆ torusInterior ℂ)
include hroot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M]

/-- **The flat disc.** The inside of a filling with its collar in `M`, only the outer circle times
the fibres at the boundary, carries a flat disc which over the circle is the given map. -/
theorem exists_flatDisc {ι : ℂ × ℂ → M} (hι : ContinuousOn ι (F.inside ∪ thinCollar))
    (hιi : InjOn ι (F.inside ∪ thinCollar))
    (hbd : ∀ x ∈ thinCollar, ι x ∈ (𝓡∂ 4).boundary M ↔ ‖x.1‖ = 2)
    (hint : ∀ x ∈ F.inside, ι x ∉ (𝓡∂ 4).boundary M) :
    ∃ e : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × EuclideanSpace ℝ (Fin 2) → M,
      TopManifold.IsFlatDiscEmbedding e ∧ range e ⊆ ι '' (F.inside ∪ thinCollar) ∧
      ∀ p, ‖(p.1 : EuclideanSpace ℝ (Fin 2))‖ = 1 → e p = ι (discCoord p) := by
  classical
  obtain ⟨g, hgc, hgi, hgr, hgm, -⟩ := F.exists_flatHandle hroot
  set g' : ℂ × ℂ → ℂ × ℂ := fun x => if ‖x.1‖ ≤ 1 then g x else x with hg'
  set W : Set (ℂ × ℂ) := closedBall 0 2 ×ˢ closedBall 0 (3 / 8)
  have hW : ∀ {x}, x ∈ W → ‖x.1‖ ≤ 2 ∧ ‖x.2‖ ≤ 3 / 8 := fun {x} hx =>
    ⟨mem_closedBall_zero_iff.1 hx.1, mem_closedBall_zero_iff.1 hx.2⟩
  have hin : ∀ {x}, x ∈ W → ‖x.1‖ ≤ 1 → x ∈ innerHandle := fun {x} hx h =>
    ⟨mem_closedBall_zero_iff.2 h, hx.2⟩
  have hglue : ∀ {x}, x ∈ W → ‖x.1‖ = 1 → g x = x := fun {x} hx h => by
    rw [hgr ⟨hin hx h.le, Or.inl h⟩]
    exact F.eqOn_collar ⟨h.ge, (hW hx).1, by linarith [(hW hx).2]⟩
  have hc : ContinuousOn g' W := by
    refine ContinuousOn.if (fun x hx => ?_) (hgc.mono fun x hx => ?_) continuousOn_id
    · exact hglue hx.1 (frontier_le_subset_eq continuous_fst.norm continuous_const hx.2)
    · rw [(isClosed_le continuous_fst.norm continuous_const).closure_eq] at hx
      exact hin hx.1 hx.2
  have hm : MapsTo g' W (F.inside ∪ thinCollar) := fun x hx => by
    by_cases h : ‖x.1‖ ≤ 1
    · simp only [hg', if_pos h]
      exact Or.inl (hgm (hin hx h))
    · simp only [hg', if_neg h]
      exact Or.inr (mem_thinCollar_of_one_le (not_le.1 h).le (hW hx).1 (hW hx).2)
  have hmixed : ∀ {x y}, x ∈ W → y ∈ W → ‖x.1‖ ≤ 1 → 1 < ‖y.1‖ → g x ≠ y := by
    intro x y hx hy h1 h2 he
    have hyc : y ∈ collar := ⟨h2.le, (hW hy).1, by linarith [(hW hy).2]⟩
    have hmem := hgm (hin hx h1)
    rw [he, show y = F.toFun y from (F.eqOn_collar hyc).symm] at hmem
    rcases hmem with ⟨z, ⟨hz, hzi⟩, hze⟩ | hmem
    · rw [F.injOn hz (collar_subset hroot hyc) hze] at hzi
      linarith [(mem_innerHandle hzi).1]
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hmem
      exact F.notMem_gap (collar_subset hroot hyc) hk
  have hi : InjOn g' W := fun x hx y hy he => by
    by_cases h1 : ‖x.1‖ ≤ 1 <;> by_cases h2 : ‖y.1‖ ≤ 1 <;>
      simp only [hg', h1, h2, if_true, if_false] at he
    · exact hgi (hin hx h1) (hin hy h2) he
    · exact absurd he (hmixed hx hy h1 (not_le.1 h2))
    · exact absurd he.symm (hmixed hy hx h2 (not_le.1 h1))
    · exact he
  have hp : ∀ p, discCoord p ∈ W := fun p =>
    ⟨mem_closedBall_zero_iff.2 (norm_discCoord_fst_le p),
      mem_closedBall_zero_iff.2 (norm_discCoord_snd_le p)⟩
  refine ⟨fun p => ι (g' (discCoord p)), TopManifold.isFlatDiscEmbedding_of_injective
    (hι.comp_continuous (hc.comp_continuous continuous_discCoord hp) fun p => hm (hp p))
    (fun p q h => injective_discCoord (hi (hp p) (hp q) (hιi (hm (hp p)) (hm (hp q)) h)))
    (fun p => ?_), range_subset_iff.2 fun p => ⟨_, hm (hp p), rfl⟩, fun p h => ?_⟩
  · by_cases h : ‖(discCoord p).1‖ ≤ 1
    · simp only [hg', if_pos h]
      refine iff_of_false (hint _ (hgm (hin (hp p) h))) fun h1 => ?_
      rw [norm_discCoord_fst, h1] at h
      linarith
    · simp only [hg', if_neg h]
      rw [hbd _ (mem_thinCollar_of_one_le (not_le.1 h).le (norm_discCoord_fst_le p)
        (norm_discCoord_snd_le p)), norm_discCoord_fst]
      constructor <;> intro h' <;> linarith
  · have h1 : ¬‖(discCoord p).1‖ ≤ 1 := by rw [norm_discCoord_fst, h]; norm_num
    simp only [hg', if_neg h1]

end DesignFilling

end DiscEmbedding
