/-
A band over a surface in an oriented manifold orients the surface.
-/
import Canon.Lemmas.Manifold.FibreOrientation
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.Pullback

/-!
# Orientations under bands

A local diffeomorphism of the product of an even-dimensional manifold, possibly with boundary,
and the line into an oriented manifold determines an orientation of the first factor.

## Main results

* `FieldTheoryResults.RTDefect.exists_orientation_preserves_band`: the orientation.
-/

open Set Filter Function Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.RTDefect

universe u v

variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {I : ModelWithCorners ℝ F G} {L : Type*} [TopologicalSpace L]
  [ChartedSpace G L] [IsManifold I ∞ L] {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {M : Type v} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold J 1 M]

/-- A band over an even-dimensional manifold in an oriented manifold orients it. -/
theorem exists_orientation_preserves_band (hF : Even (finrank ℝ F))
    (oM : Manifold.Orientation J M) (oR : Manifold.Orientation 𝓘(ℝ) ℝ) (c : L × ℝ → M)
    (hc : IsLocalDiffeomorph (I.prod 𝓘(ℝ)) J ∞ c) :
    ∃ o : Manifold.Orientation I L, (o.prod oR).Preserves oM c := by
  let h : ℝ × L → M := c ∘ Prod.swap
  have hh : IsLocalDiffeomorph (𝓘(ℝ).prod I) J ∞ h := fun p =>
    ((Diffeomorph.prodComm 𝓘(ℝ) I ℝ L ∞).isLocalDiffeomorph p).comp J M (hc _)
  let g : (⊤ : TopologicalSpace.Opens (ℝ × L)) → M := h ∘ Subtype.val
  have hg : ∀ p, IsLocalDiffeomorphAt (𝓘(ℝ).prod I) J ∞ g p := fun p =>
    (Manifold.isLocalDiffeomorph_subtype_val _ p).comp J M (hh p)
  have hg1 : ContMDiff (𝓘(ℝ).prod I) J 1 g := fun p => (hg p).contMDiffAt.of_le (by simp)
  have hgb : ∀ p, Bijective (mfderiv (𝓘(ℝ).prod I) J g p) := fun p =>
    ((hg p).mfderivToContinuousLinearEquiv (by simp)).bijective
  obtain ⟨o, ho⟩ := Manifold.exists_orientation_slice (⊤ : TopologicalSpace.Opens (ℝ × L))
    (oM.comap g hg1 hgb) 0 (fun _ => trivial) (oR.toFun 0)
  refine ⟨o, fun q => ?_⟩
  have hc1 : ∀ q, ContMDiffAt (I.prod 𝓘(ℝ)) J 1 c q := fun q =>
    (hc q).contMDiffAt.of_le (by simp)
  -- where the band preserves is open, and closed
  have hop : IsOpen {q | (o.prod oR).PreservesAt oM c q} :=
    isOpen_iff_mem_nhds.2 fun q hq => hq.eventually (hc1 q)
  have hcl : IsClosed {q | (o.prod oR).PreservesAt oM c q} :=
    isClosed_of_closure_subset fun q hq =>
      Manifold.Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt (by simp) (hc q) hq
  -- it contains the middle
  let p : (⊤ : TopologicalSpace.Opens (ℝ × L)) := ⟨(0, q.1), trivial⟩
  have hp : ((oR.prod o).restrictOpens ⊤).toFun p = (oM.comap g hg1 hgb).toFun p := by
    rw [Manifold.Orientation.restrictOpens_toFun, ho q.1]
    rfl
  obtain ⟨A, hA, hAo⟩ := Manifold.Orientation.preserves_comap oM g hg1 hgb p
  have h1 : ((oR.prod o).restrictOpens ⊤).PreservesAt oM (h ∘ Subtype.val) p := ⟨A, hA, hp ▸ hAo⟩
  have h2 : (oR.prod o).PreservesAt oM h (0, q.1) :=
    ((oR.prod o).restrictOpens_preserves ⊤ p).of_comp_right h1
      ((hh _).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := 1) p).mdifferentiableAt one_ne_zero)
  have h0 : (o.prod oR).PreservesAt oM c (q.1, 0) := by
    have h3 := h2.comp (f := Prod.swap) (x := ((q.1, 0) : L × ℝ))
      (Manifold.Orientation.preserves_prod_swap_of_even o oR (hF.mul_right _) _)
      ((hh _).mdifferentiableAt (by simp))
      (((contMDiff_snd.prodMk contMDiff_fst) _).mdifferentiableAt
        (one_ne_zero (α := WithTop ℕ∞)))
    exact h3.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  exact (isPreconnected_range (Continuous.prodMk_right q.1)).subset_isClopen ⟨hcl, hop⟩
    ⟨(q.1, 0), ⟨0, rfl⟩, h0⟩ ⟨q.2, rfl⟩

end FieldTheoryResults.RTDefect

end
