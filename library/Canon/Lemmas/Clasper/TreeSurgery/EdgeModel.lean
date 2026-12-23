/-
The surgery on one edge in the standard model, seen from either of its ends.
-/
import Canon.Lemmas.Clasper.TreeSurgery.Regions
import Canon.Lemmas.Clasper.EdgeTree
import Canon.Lemmas.Clasper.ExchangeCompose
import Canon.Lemmas.Clasper.SurgeryUnique
import Canon.Lemmas.Clasper.TubeRegluing

/-!
# One edge in the standard model

The clasp surgery map realises the surgery along the two tubes of an edge with a support that is
thin at the first end and flat at the second.  Conjugated by the flip it does the same with the
ends exchanged, and the two maps differ by a compactly supported diffeomorphism.

## Main results

* `Clasper.TreeSurgery.isSupportedExchange_edge`, `exists_isSupportedExchange_edge_flip`: the two
  realisations of the surgery on the edge.
* `Clasper.TreeSurgery.exists_flip_correction`: the diffeomorphism which turns one into the
  other.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Clasper.TreeSurgery

/-- The two tubes of the standard edge. -/
def edgeTubes (x : Fin 1 × Bool) : ℝ × ℂ → ℝ × ℂ :=
  if x.2 then stdFlip false ∘ stdTube else stdTube

/-- A compact set that carries the clasp surgery map and both tubes. -/
def edgeSupport : Set (ℝ × ℂ) := tubeRegion ∪ stdFlip false '' cylinder (9 / 10) (206 / 100)

/-- The cores of the standard edge are those of the clasp. -/
theorem tubeCores_edgeTubes : GraphClasper.tubeCores edgeTubes = claspCores := rfl

/-- The cores of the standard edge form a compact set. -/
theorem isCompact_claspCores : IsCompact claspCores := by
  have hper : ∀ z : ℝ × ℂ → ℝ × ℂ, Continuous z →
      IsCompact (range fun t : ℝ => z (stdTube (t, 0))) := fun z hz => by
    have hp : Periodic (fun t : ℝ => z (stdTube (t, 0))) (2 * Real.pi) := fun t => by
      simp only [stdTube_add_two_pi]
    rw [← hp.image_Icc Real.two_pi_pos 0]
    exact isCompact_Icc.image
      (hz.comp (contDiff_stdTube.continuous.comp (continuous_id.prodMk continuous_const)))
  refine isCompact_iUnion fun x => ?_
  rcases x with ⟨i, b⟩
  cases b
  · exact hper id continuous_id
  · exact hper _ continuous_stdFlip_false

/-- The clasp surgery map realises the surgery along the two tubes of the standard edge within
the support of the edge. -/
theorem isSupportedExchange_edge :
    IsSupportedExchange stdOr edgeTubes claspNu claspSurgery edgeSupport where
  exchange := isTubeRegluing_of_t2 claspSurgery_spec.2
  isCompact := isCompact_tubeRegion.union
    ((isCompact_cylinder _ _).image continuous_stdFlip_false)
  isClosed_cores := by
    rw [tubeCores_edgeTubes]
    exact isCompact_claspCores.isClosed
  apply_of_notMem p hp := by
    rw [edgeSupport, mem_union, not_or, mem_flip_image] at hp
    exact claspSurgery_eq_self hp.1 hp.2
  tube_mem := by
    rintro ⟨i, b⟩ t w hw
    have hw' : ‖w‖ ≤ 21 / 20 := by linarith
    cases b
    · exact Or.inl (stdTube_mem_tubeRegion t hw')
    · refine Or.inr (mem_image_of_mem _ ?_)
      obtain ⟨h1, -, h3⟩ := tubeRegion_bounds (stdTube_mem_tubeRegion t hw')
      exact ⟨h1.trans (by norm_num), h3.trans (by norm_num)⟩
  tube_notMem_cores := by
    rintro ⟨i, b⟩ t w hw h0 hc
    have hw2 : ‖w‖ ≤ 2 := by linarith
    have hre : -40 < w.re := by linarith [(abs_le.1 ((Complex.abs_re_le_norm w).trans hw2)).1]
    rw [tubeCores_edgeTubes, mem_claspCores] at hc
    cases b
    · change (∃ s, stdTube (s, 0) = stdTube (t, w)) ∨
        ∃ s, stdFlip false (stdTube (s, 0)) = stdTube (t, w) at hc
      rcases hc with ⟨s, hs⟩ | ⟨s, hs⟩
      · exact h0 (exists_int_of_stdTube_eq (by norm_num) hre hs).1.symm
      · exact stdTube_ne_stdFlip_stdTube false t s hw2 (by norm_num) hs.symm
    · change (∃ s, stdTube (s, 0) = stdFlip false (stdTube (t, w))) ∨
        ∃ s, stdFlip false (stdTube (s, 0)) = stdFlip false (stdTube (t, w)) at hc
      rcases hc with ⟨s, hs⟩ | ⟨s, hs⟩
      · exact stdTube_ne_stdFlip_stdTube false s t (by norm_num) hw2 hs
      · have h := congrArg (stdFlip false) hs
        rw [stdFlip_false_involutive, stdFlip_false_involutive] at h
        exact h0 (exists_int_of_stdTube_eq (by norm_num) hre h).1.symm

/-- The untwisted flip preserves the standard orientation. -/
theorem preserves_stdFlip_false : stdOr.Preserves stdOr (stdFlip false) :=
  fun p => (smoothPosAt_stdFlip p).preservesAt

/-- The clasp surgery map conjugated by the flip realises the surgery along the same tubes. -/
theorem exists_isSupportedExchange_edge_flip :
    ∃ ν : Fin 1 × Bool → ℝ × ℂ → ℝ × ℂ, IsSupportedExchange stdOr edgeTubes ν
      (stdFlip false ∘ claspSurgery ∘ stdFlip false) (stdFlip false '' edgeSupport) := by
  have hinj : Injective (stdFlip false) :=
    LeftInverse.injective stdFlip_false_involutive
  have h := (isSupportedExchange_edge.map contMDiff_stdFlip_false hinj
    preserves_stdFlip_false).reindex ((Equiv.refl (Fin 1)).prodCongr (Equiv.swap false true))
  have e1 : (fun x : Fin 1 × Bool => stdFlip false ∘
      edgeTubes ((Equiv.refl (Fin 1)).prodCongr (Equiv.swap false true) x)) = edgeTubes := by
    funext x p
    obtain ⟨i, b⟩ := x
    cases b <;> simp [edgeTubes, stdFlip_false_involutive]
  have e2 : extend (stdFlip false) (stdFlip false ∘ claspSurgery) id =
      stdFlip false ∘ claspSurgery ∘ stdFlip false := by
    funext p
    conv_lhs => rw [← stdFlip_false_involutive p]
    rw [hinj.extend_apply]
    rfl
  rw [e1, e2] at h
  exact ⟨_, h⟩

/-- The two realisations of the surgery on the standard edge differ by a diffeomorphism of the
model which fixes all points outside their supports. -/
theorem exists_flip_correction :
    ∃ g : (ℝ × ℂ) ≃ₘ⟮𝓘(ℝ, ℝ × ℂ), 𝓘(ℝ, ℝ × ℂ)⟯ (ℝ × ℂ),
      (∀ p, p ∉ edgeSupport ∪ stdFlip false '' edgeSupport → g p = p) ∧
      ∀ p, p ∉ claspCores → g (stdFlip false (claspSurgery (stdFlip false p))) =
        claspSurgery p := by
  obtain ⟨ν, h⟩ := exists_isSupportedExchange_edge_flip
  obtain ⟨g, hg⟩ := h.exchange.exists_diffeomorph h.isClosed_cores
    (fun x t w h0 hw => h.tube_notMem_cores x t w hw h0) isSupportedExchange_edge.exchange
  refine ⟨g, fun p hp => ?_, fun p hp => hg p hp⟩
  rw [mem_union, not_or] at hp
  have hc : p ∉ GraphClasper.tubeCores edgeTubes :=
    fun hc => hp.1 (isSupportedExchange_edge.cores_subset hc)
  have := hg p hc
  rwa [h.apply_of_notMem p hp.2, isSupportedExchange_edge.apply_of_notMem p hp.1] at this

end Clasper.TreeSurgery
