/-
Tower data from two placements of one model.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.TowerTransport

/-!
# Two placements of one model

The outer slab and the middle column of both tower domains are images of one model under two maps
of the directions that are the identity on the outer column.  Their functions are then carried
from the model, the outer map of the pair is the composite of the placements, and the hypotheses on
the homology of the slices are read in the model.

## Main definitions and results

* `FarFloer.HaydenSundberg.IsTowerModel`: a model with two placements.
* `FarFloer.HaydenSundberg.IsTowerModel.isTowerTransport`: the data of the first domain.
* `FarFloer.HaydenSundberg.IsTowerModel.slices`: its slices.
-/

open AlgebraicTopology CategoryTheory Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.HaydenSundberg

open SingularHomology

/-- The four-dimensional Euclidean space, in which the ball lies. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The first integral homology functor. -/
private abbrev F₁ : TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
  (singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))

/-- A set of directions. -/
private abbrev dirs (F : E4 → ℝ) (c : ℝ) : Set E4 :=
  sphere (0 : E4) 1 ∩ {u | F u < c}

/-- A model of the outer slab, middle column and outer column, with two placements that are the
identity on the outer column. -/
structure IsTowerModel (δ : ℝ) (g k h : E4 → ℝ) (V V₀ V₁ : Set E4)
    (ι₀ ι₀' ι₁ ι₁' : E4 → E4) : Prop where
  /-- The margin is positive. -/
  pos : 0 < δ
  /-- The margin is small. -/
  small : δ ≤ 1/4
  /-- The functions are smooth along the sphere. -/
  contDiff : ∀ u, ‖u‖ = 1 → ∀ F ∈ [g, k, h], ContDiffAt ℝ ∞ F u
  /-- The values lie between `0` and `4`. -/
  range : ∀ u, ‖u‖ = 1 → ∀ F ∈ [g, k, h], F u ∈ Ioo (0 : ℝ) 4
  /-- The levels `1` and `2` are regular. -/
  regular : ∀ u, ‖u‖ = 1 → ∀ F ∈ [g, k], F u = 1 ∨ F u = 2 → fderiv ℝ (F ∘ sliceDir) u ≠ 0
  /-- The outer column is regular. -/
  regular_top : ∀ u, ‖u‖ = 1 → h u = 1 → fderiv ℝ (h ∘ sliceDir) u ≠ 0
  /-- Near the boundary of the outer slab the two functions of it agree. -/
  mid : ∀ u, ‖u‖ = 1 →
    g u = k u ∨ (g u ≤ 2 - δ ∧ k u ≤ 2 - δ) ∨ (2 + δ ≤ g u ∧ 2 + δ ≤ k u)
  /-- On the outer column the model is in place and both placements keep it. -/
  top : ∀ u, ‖u‖ = 1 → g u < 1 + δ ∨ h u < 1 + δ →
    g u = h u ∧ u ∈ V ∧ ι₀ u = u ∧ ι₁ u = u
  /-- The first placement. -/
  first : IsDirDiffeo V V₀ ι₀ ι₀'
  /-- The second placement. -/
  second : IsDirDiffeo V V₁ ι₁ ι₁'
  /-- The placements are defined on the outer slab. -/
  subset : ∀ u, ‖u‖ = 1 → g u ≤ 2 + 2 * δ ∨ k u ≤ 2 + 2 * δ → u ∈ V

namespace IsTowerModel

variable {δ : ℝ} {g k h : E4 → ℝ} {V V₀ V₁ : Set E4} {ι₀ ι₀' ι₁ ι₁' : E4 → E4}
  (H : IsTowerModel δ g k h V V₀ V₁ ι₀ ι₀' ι₁ ι₁')

include H in
/-- **The data of the first domain**: the carried functions of the model, an inner slab with its
map, and the composite of the placements. -/
theorem isTowerTransport {e : E4 → ℝ} {U U' : Set E4} {χ χ' : E4 → E4}
    (he : ∀ u, ‖u‖ = 1 → ContDiffAt ℝ ∞ e u ∧ e u ∈ Ioo (0 : ℝ) 4 ∧
      (e u = 1 ∨ e u = 2 → fderiv ℝ (e ∘ sliceDir) u ≠ 0))
    (hlow : ∀ u, ‖u‖ = 1 → e u < 1 + δ ∨ transport δ V₀ ι₀' k u < 1 + δ →
      e u = transport δ V₀ ι₀' k u ∧ χ u = ι₁ (ι₀' u))
    (hχ : IsDirDiffeo U U' χ χ') (hU : ∀ u, ‖u‖ = 1 → e u ≤ 2 + 2 * δ → u ∈ U) :
    IsTowerTransport δ e (transport δ V₀ ι₀' k) (transport δ V₀ ι₀' g) h U U' V₀ V₁
      χ χ' (ι₁ ∘ ι₀') (ι₀ ∘ ι₁') := by
  have hδ := H.pos
  have hδ' := H.small
  have hg : ∀ u, ‖u‖ = 1 → ContDiffAt ℝ ∞ g u := fun u hu => H.contDiff u hu g (by simp)
  have hk : ∀ u, ‖u‖ = 1 → ContDiffAt ℝ ∞ k u := fun u hu => H.contDiff u hu k (by simp)
  have hsg : ∀ u, ‖u‖ = 1 → g u ≤ 2 + 2 * δ → u ∈ V := fun u hu h => H.subset u hu (Or.inl h)
  have hsk : ∀ u, ‖u‖ = 1 → k u ≤ 2 + 2 * δ → u ∈ V := fun u hu h => H.subset u hu (Or.inr h)
  have hoff : ∀ {F : E4 → ℝ} {u}, ‖u‖ = 1 → transport δ V₀ ι₀' F u ≤ 2 + 2 * δ → u ∈ V₀ :=
    fun {F u} hu h => by
      by_contra hn
      rw [IsDirDiffeo.transport_of_notMem hu hn] at h
      linarith
  have hrange : ∀ {F : E4 → ℝ}, (∀ u, ‖u‖ = 1 → F u ∈ Ioo (0 : ℝ) 4) →
      ∀ u, ‖u‖ = 1 → transport δ V₀ ι₀' F u ∈ Ioo (0 : ℝ) 4 := fun {F} hF u hu => by
    by_cases hV : u ∈ V₀
    · rw [IsDirDiffeo.transport_apply hu hV]
      exact capThree_mem_Ioo hδ (by linarith) (hF _ (H.first.map' u hu hV).1)
    · rw [IsDirDiffeo.transport_of_notMem hu hV]
      norm_num
  refine
    { pos := hδ, small := hδ', contDiff := ?_, range := ?_, regular := ?_,
      regular_top := H.regular_top, low := hlow, mid := ?_, top := ?_,
      inner := hχ, inner_subset := hU, outer := H.first.symm.trans H.second,
      outer_subset := fun u hu hlt => hlt.elim (hoff hu) (hoff hu) }
  · intro u hu F hF
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl | rfl | rfl
    exacts [(he u hu).1, H.first.contDiffAt_transport hδ hk hsk hu,
      H.first.contDiffAt_transport hδ hg hsg hu, H.contDiff u hu F (by simp)]
  · intro u hu F hF
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl | rfl | rfl
    exacts [(he u hu).2.1, hrange (fun v hv => H.range v hv k (by simp)) u hu,
      hrange (fun v hv => H.range v hv g (by simp)) u hu, H.range u hu F (by simp)]
  · intro u hu F hF hval
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
    have hlt : F u < 2 + δ := by rcases hval with a | a <;> linarith
    rcases hF with rfl | rfl | rfl
    · exact (he u hu).2.2 hval
    · obtain ⟨-, -, ev, hv, -⟩ := H.first.of_transport_lt hδ hδ' hu hlt
      rw [ev] at hval
      exact H.first.fderiv_transport_ne_zero hδ hδ' hk hsk hu hlt
        (H.regular _ hv k (by simp) hval)
    · obtain ⟨-, -, ev, hv, -⟩ := H.first.of_transport_lt hδ hδ' hu hlt
      rw [ev] at hval
      exact H.first.fderiv_transport_ne_zero hδ hδ' hg hsg hu hlt
        (H.regular _ hv g (by simp) hval)
  · intro u hu
    by_cases hV : u ∈ V₀
    · rw [IsDirDiffeo.transport_apply hu hV, IsDirDiffeo.transport_apply hu hV]
      rcases H.mid _ (H.first.map' u hu hV).1 with a | ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inl (by rw [a])
      · exact Or.inr (Or.inl ⟨by rw [capThree_of_le hδ (by linarith)]; exact a,
          by rw [capThree_of_le hδ (by linarith)]; exact b⟩)
      · exact Or.inr (Or.inr ⟨le_capThree (by linarith) a, le_capThree (by linarith) b⟩)
    · exact Or.inl (by
        rw [IsDirDiffeo.transport_of_notMem hu hV, IsDirDiffeo.transport_of_notMem hu hV])
  · intro u hu hlt
    obtain ⟨hlt', hgh, hV, h₀, h₁⟩ : g u < 1 + δ ∧ g u = h u ∧ u ∈ V ∧ ι₀ u = u ∧ ι₁ u = u := by
      rcases hlt with hlt | hlt
      · obtain ⟨-, -, ev, hv, -, hι⟩ := H.first.of_transport_lt hδ hδ' hu (by linarith)
        obtain ⟨a, b, c, d⟩ := H.top _ hv (Or.inl (by linarith))
        have hfix : ι₀' u = u := c.symm.trans hι
        rw [hfix] at ev a b c d
        exact ⟨by linarith, a, b, c, d⟩
      · obtain ⟨a, b, c, d⟩ := H.top u hu (Or.inr hlt)
        exact ⟨by linarith, a, b, c, d⟩
    have hι : ι₀' u = u := by
      conv_lhs => rw [← h₀]
      exact (H.first.map u hu hV).2.2.1
    refine ⟨?_, show ι₁ (ι₀' u) = u by rw [hι]; exact h₁⟩
    rw [← hgh]
    conv_lhs => rw [← h₀]
    exact H.first.transport_map hδ hu hV (by linarith)

include H in
/-- The outer column of the model lies in its outer slab. -/
theorem top_column_subset : dirs h 1 ⊆ dirs g 2 := fun u hu => by
  have hh : h u < 1 := hu.2
  obtain ⟨a, -⟩ := H.top u (mem_sphere_zero_iff_norm.1 hu.1) (Or.inr (by linarith [H.pos]))
  exact ⟨hu.1, show g u < 2 by linarith⟩

include H in
/-- The middle column of the model lies in its outer slab. -/
theorem column_subset : dirs k 1 ⊆ dirs g 2 := fun u hu => by
  have hk : k u < 1 := hu.2
  refine ⟨hu.1, show g u < 2 from ?_⟩
  have := H.pos
  have := H.small
  rcases H.mid u (mem_sphere_zero_iff_norm.1 hu.1) with a | ⟨a, b⟩ | ⟨a, b⟩ <;> linarith

include H in
/-- **The slices of the first domain from those of the model**: the outer slab is connected and
its first homology is generated by the two columns. -/
theorem slices [PathConnectedSpace (dirs g 2)]
    (hgen : ∀ x, ∃ a b, (F₁.map (subspaceInclusion H.top_column_subset)).hom a +
      (F₁.map (subspaceInclusion H.column_subset)).hom b = x) :
    PathConnectedSpace (dirs (transport δ V₀ ι₀' g) 2) ∧
      ∀ (hA : dirs h 1 ⊆ dirs (transport δ V₀ ι₀' g) 2)
        (hB : dirs (transport δ V₀ ι₀' k) 1 ⊆ dirs (transport δ V₀ ι₀' g) 2) x,
        ∃ a b, (F₁.map (subspaceInclusion hA)).hom a +
          (F₁.map (subspaceInclusion hB)).hom b = x := by
  obtain ⟨ΦG, hG⟩ := H.first.exists_homeomorph_dirs (F := g) H.pos H.small
    (fun u hu h => H.subset u hu (Or.inl h)) le_rfl
  obtain ⟨ΦK, hK⟩ := H.first.exists_homeomorph_dirs (F := k) H.pos H.small
    (fun u hu h => H.subset u hu (Or.inr h)) one_le_two
  refine ⟨ΦG.symm.toHomotopyEquiv.pathConnectedSpace, fun hA hB x =>
    exists_add_eq_of_homeomorph ΦG (Homeomorph.refl _) ΦK (fun y => ?_) (fun y => ?_) hgen x⟩
  · rw [(hG _).1]
    exact (H.top y (mem_sphere_zero_iff_norm.1 y.2.1)
      (Or.inr (by linarith [show h y.1 < 1 from y.2.2, H.pos]))).2.2.1.symm
  · rw [(hG _).1, (hK _).1]

end IsTowerModel

end FarFloer.HaydenSundberg

end
