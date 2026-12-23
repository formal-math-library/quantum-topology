/-
The boundary of the embedded pair of pants of a handleslide.
-/
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Manifold3.Handlebody
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Geometry.Manifold.ContMDiff.Defs

/-!
# The boundary circles of an embedded pair of pants

The disc with two holes carried into a surface by an injective immersion of a neighbourhood is
closed, its frontier lies in the three boundary circles, and each of these circles is adherent to
its interior and to its complement.

## Main results

* `FloerAnalysis.BP.pants_image_topology`: the statement above.
-/

open Set Metric
open scoped Manifold ContDiff Topology

namespace FloerAnalysis.BP

/-- The disc of radius `3` without two closed discs. -/
private def openPants : Set ℂ :=
  ball 0 3 ∩ (closedBall 0 (1 / 4))ᶜ ∩ (closedBall 1 (1 / 4))ᶜ

/-- A circle is adherent to the complement of its closed disc. -/
theorem mem_closure_compl_closedBall {a z : ℂ} {r : ℝ} (hr : r ≠ 0) (hz : z ∈ sphere a r) :
    z ∈ closure (closedBall a r)ᶜ := by
  rw [closure_compl, interior_closedBall _ hr]
  exact fun h => (ne_of_lt (mem_ball.1 h)) hz

/-- The three boundary circles of the disc with two holes are adherent to the open pants and to
the complement of the closed ones. -/
theorem mem_closure_pants {z : ℂ}
    (hz : z ∈ sphere (0 : ℂ) 3 ∪ sphere 0 (1 / 4) ∪ sphere 1 (1 / 4)) :
    z ∈ closure openPants ∧ z ∈ closure (Manifold3.discWithHoles 2)ᶜ := by
  have hd : dist (1 : ℂ) 0 = 1 := by simp
  have htri1 := dist_triangle z 1 0
  have htri2 := dist_triangle_left (1 : ℂ) 0 z
  rcases hz with (hz | hz) | hz <;> rw [mem_sphere] at hz
  · constructor
    · refine closure_mono ?_ ((IsOpen.inter_closure
        (isClosed_closedBall.isOpen_compl.inter isClosed_closedBall.isOpen_compl))
        (⟨⟨?_, ?_⟩, ?_⟩ : z ∈ (closedBall (0 : ℂ) (1 / 4))ᶜ ∩ (closedBall 1 (1 / 4))ᶜ ∩
          closure (ball (0 : ℂ) 3)))
      · exact fun x hx => ⟨⟨hx.2, hx.1.1⟩, hx.1.2⟩
      · simp only [mem_compl_iff, mem_closedBall, not_le]; linarith
      · simp only [mem_compl_iff, mem_closedBall, not_le]; linarith
      · rw [closure_ball _ (by norm_num : (3 : ℝ) ≠ 0), mem_closedBall]; exact hz.le
    · refine closure_mono (fun x hx => ?_) (mem_closure_compl_closedBall (by norm_num) hz)
      intro h
      have := h.1
      norm_num at this
      exact hx (mem_closedBall_zero_iff.2 this)
  · constructor
    · refine closure_mono ?_ ((IsOpen.inter_closure
        (isOpen_ball.inter isClosed_closedBall.isOpen_compl))
        (⟨⟨?_, ?_⟩, mem_closure_compl_closedBall (by norm_num) hz⟩ :
          z ∈ ball (0 : ℂ) 3 ∩ (closedBall 1 (1 / 4))ᶜ ∩ closure (closedBall 0 (1 / 4))ᶜ))
      · exact fun x hx => ⟨⟨hx.1.1, hx.2⟩, hx.1.2⟩
      · rw [mem_ball]; linarith
      · simp only [mem_compl_iff, mem_closedBall, not_le]; linarith
    · refine closure_mono (s := ball (0 : ℂ) (1 / 4)) (t := (Manifold3.discWithHoles 2)ᶜ)
        (fun x hx h => ?_) (show z ∈ closure (ball (0 : ℂ) (1 / 4)) by
          rw [closure_ball _ (by norm_num : (1 / 4 : ℝ) ≠ 0), mem_closedBall]; exact hz.le)
      have := h.2 0 (by norm_num)
      rw [mem_ball, dist_zero_right] at hx
      simp at this
      linarith
  · constructor
    · refine closure_mono ?_ ((IsOpen.inter_closure
        (isOpen_ball.inter isClosed_closedBall.isOpen_compl))
        (⟨⟨?_, ?_⟩, mem_closure_compl_closedBall (by norm_num) hz⟩ :
          z ∈ ball (0 : ℂ) 3 ∩ (closedBall 0 (1 / 4))ᶜ ∩ closure (closedBall 1 (1 / 4))ᶜ))
      · exact fun x hx => ⟨⟨hx.1.1, hx.1.2⟩, hx.2⟩
      · rw [mem_ball]; linarith
      · simp only [mem_compl_iff, mem_closedBall, not_le]; linarith
    · refine closure_mono (s := ball (1 : ℂ) (1 / 4)) (t := (Manifold3.discWithHoles 2)ᶜ)
        (fun x hx h => ?_) (show z ∈ closure (ball (1 : ℂ) (1 / 4)) by
          rw [closure_ball _ (by norm_num : (1 / 4 : ℝ) ≠ 0), mem_closedBall]; exact hz.le)
      have := h.2 1 (by norm_num)
      rw [mem_ball, dist_eq_norm] at hx
      simp at this
      linarith

/-- An injective endomorphism of the plane is surjective. -/
theorem surjective_of_injective_plane {L : ℂ →L[ℝ] ℂ} (h : Function.Injective L) :
    Function.Surjective L :=
  LinearMap.surjective_of_injective (f := L.toLinearMap) h

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]

/-- An injective immersion of an open plane set into a surface carries the disc with two holes to
a closed set with frontier in the three boundary circles, each adherent to the interior and to
the complement. -/
theorem pants_image_topology [T2Space S] {U : Set ℂ} {P : ℂ → S} (hU : IsOpen U)
    (hsub : Manifold3.discWithHoles 2 ⊆ U) (hinj : InjOn P U)
    (hP : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P U)
    (hd : ∀ ζ ∈ U, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P ζ)) :
    IsClosed (P '' Manifold3.discWithHoles 2) ∧
      frontier (P '' Manifold3.discWithHoles 2) ⊆
        P '' sphere 0 3 ∪ P '' sphere 0 (1 / 4) ∪ P '' sphere 1 (1 / 4) ∧
      ∀ C ∈ ({P '' sphere 0 3, P '' sphere 0 (1 / 4), P '' sphere 1 (1 / 4)} : Set (Set S)),
        C ⊆ P '' Manifold3.discWithHoles 2 ∧
          C ⊆ closure (interior (P '' Manifold3.discWithHoles 2)) ∧
          C ⊆ closure (P '' Manifold3.discWithHoles 2)ᶜ := by
  set Q := Manifold3.discWithHoles 2 with hQ
  have hQc : IsClosed Q := by
    simp only [hQ, Manifold3.discWithHoles, ofPred_and, ofPred_forall]
    exact (isClosed_le continuous_norm continuous_const).inter
      (isClosed_iInter fun k => isClosed_iInter fun _ =>
        isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  have hQb : Q ⊆ closedBall 0 3 := fun x hx => by
    rw [mem_closedBall_zero_iff]
    have := hx.1
    norm_num at this
    exact this
  have hclosed : IsClosed (P '' Q) :=
    (((isCompact_closedBall _ _).of_isClosed_subset hQc hQb).image_of_continuousOn
      (hP.continuousOn.mono hsub)).isClosed
  have hopen : ∀ O : Set ℂ, IsOpen O → O ⊆ U → IsOpen (P '' O) := fun O hO hOU =>
    Manifold.isOpen_image_of_isLocalDiffeomorphAt hO fun x hx =>
      Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint
        (Filter.eventually_of_mem (hU.mem_nhds (hOU hx)) fun y hy =>
          hP.contMDiffAt (hU.mem_nhds hy))
        ⟨hd x (hOU hx), surjective_of_injective_plane (hd x (hOU hx))⟩
  have hint : openPants ⊆ Q := by
    rintro x ⟨⟨h3, h0⟩, h1⟩
    simp only [mem_ball, mem_compl_iff, mem_closedBall, not_le, dist_eq_norm, sub_zero] at h3 h0 h1
    refine ⟨by norm_num; linarith, fun k hk => ?_⟩
    interval_cases k <;> simp <;> linarith
  have hinterior : P '' openPants ⊆ interior (P '' Q) :=
    interior_maximal (image_mono hint) (hopen _
      ((isOpen_ball.inter isClosed_closedBall.isOpen_compl).inter
        isClosed_closedBall.isOpen_compl) (hint.trans hsub))
  refine ⟨hclosed, ?_, fun C hC => ?_⟩
  · rw [hclosed.frontier_eq]
    rintro _ ⟨⟨x, hx, rfl⟩, hni⟩
    by_contra h
    simp only [mem_union, not_or] at h
    refine hni (hinterior ⟨x, ⟨⟨?_, ?_⟩, ?_⟩, rfl⟩)
    · exact mem_ball.2 (lt_of_le_of_ne (mem_closedBall.1 (hQb hx))
        fun e => h.1.1 ⟨x, mem_sphere.2 e, rfl⟩)
    · simp only [mem_compl_iff, mem_closedBall, not_le]
      have := hx.2 0 (by norm_num)
      simp at this
      exact lt_of_le_of_ne (by rw [dist_zero_right]; linarith)
        fun e => h.1.2 ⟨x, mem_sphere.2 e.symm, rfl⟩
    · simp only [mem_compl_iff, mem_closedBall, not_le]
      have := hx.2 1 (by norm_num)
      simp at this
      exact lt_of_le_of_ne (by rw [dist_eq_norm]; linarith)
        fun e => h.2 ⟨x, mem_sphere.2 e.symm, rfl⟩
  · have key : ∀ x ∈ sphere (0 : ℂ) 3 ∪ sphere 0 (1 / 4) ∪ sphere 1 (1 / 4),
        P x ∈ P '' Q ∧ P x ∈ closure (interior (P '' Q)) ∧ P x ∈ closure (P '' Q)ᶜ := by
      intro x hx
      obtain ⟨hin, hout⟩ := mem_closure_pants hx
      have hxQ : x ∈ Q := hQc.closure_subset_iff.2 hint hin
      have hc : ∀ O : Set ℂ, ContinuousWithinAt P O x ∨ O ⊆ U → x ∈ closure O →
          P x ∈ closure (P '' O) := fun O hO h =>
        ((hO.elim id fun hOU => (hP.continuousOn x (hsub hxQ)).mono hOU)).mem_closure_image h
      refine ⟨⟨x, hxQ, rfl⟩, closure_mono hinterior (hc _ (Or.inr (hint.trans hsub)) hin), ?_⟩
      refine closure_mono ?_ (hc (U ∩ Qᶜ) (Or.inr inter_subset_left)
        (hU.inter_closure ⟨hsub hxQ, hout⟩))
      rintro _ ⟨y, ⟨hyU, hyQ⟩, rfl⟩ ⟨y', hy', he⟩
      exact hyQ (hinj (hsub hy') hyU he ▸ hy')
    rcases hC with rfl | rfl | rfl <;>
      refine ⟨?_, ?_, ?_⟩ <;> rintro _ ⟨x, hx, rfl⟩
    · exact (key x (Or.inl (Or.inl hx))).1
    · exact (key x (Or.inl (Or.inl hx))).2.1
    · exact (key x (Or.inl (Or.inl hx))).2.2
    · exact (key x (Or.inl (Or.inr hx))).1
    · exact (key x (Or.inl (Or.inr hx))).2.1
    · exact (key x (Or.inl (Or.inr hx))).2.2
    · exact (key x (Or.inr hx)).1
    · exact (key x (Or.inr hx)).2.1
    · exact (key x (Or.inr hx)).2.2

end FloerAnalysis.BP
