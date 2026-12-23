/-
Squares in the interior of a world sheet extend smoothly.
-/
import Canon.Lemmas.Analysis.Seeley.Rectangle
import Canon.Lemmas.DefectTQFT.FRS.Lift
import Canon.Lemmas.Manifold.SmoothRetraction

/-!
# Extensions of squares

A smooth square in the interior of a world sheet is a square of the upper sheet of a double, a
closed surface, which is a smooth retract of an open set of a Euclidean space; so it extends
smoothly to an open set of the plane.

## Main results

* `DefectTQFT.FRS.Double.exists_extension_square`.
-/

open CategoryTheory MonoidalCategory Set
open RibbonGraphB (unitSquare)
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.Double

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A}

/-- A smooth square in the interior of the world sheet has a smooth extension to an open set of
the plane. -/
theorem exists_extension_square (D : Double X) {g : ℝ × ℝ → X.carrier}
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ g unitSquare)
    (hint : ∀ q ∈ unitSquare, g q ∈ (𝓡∂ 2).interior X.carrier) :
    ∃ (O : Set (ℝ × ℝ)) (G : ℝ × ℝ → X.carrier), IsOpen O ∧ unitSquare ⊆ O ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ G O ∧ EqOn G g unitSquare := by
  classical
  set I : TopologicalSpace.Opens X.carrier := ⟨(𝓡∂ 2).interior X.carrier,
    (𝓡∂ 2).isOpen_interior (by simp : (∞ : WithTop ℕ∞) ≠ 0)⟩
  have hpos : ∀ x : I, 0 < D.height x := fun x =>
    (D.isBoundaryDefining.nonneg _).lt_of_ne' fun h0 =>
      (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint (x : X.carrier)).1 x.2
        ((D.isBoundaryDefining.eq_zero_iff _).1 h0)
  -- the upper sheet
  have hex : ∀ x : I, ∃ s, D.incl s = ((x : X.carrier), Real.sqrt (D.height x)) := fun x => by
    have : ((x : X.carrier), Real.sqrt (D.height x)) ∈
        {p : X.carrier × ℝ | p.2 ^ 2 = D.height p.1} := Real.sq_sqrt (hpos x).le
    rwa [← D.range_incl] at this
  choose S hS using hex
  have hcomp : ContMDiff (𝓡∂ 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (D.incl ∘ S) := fun x => by
    refine ContMDiffAt.congr_of_eventuallyEq ?_ (Filter.Eventually.of_forall hS)
    exact contMDiff_subtype_val.contMDiffAt.prodMk
      (ContDiffAt.comp_contMDiffAt (f := fun y : I => D.height y)
        (Real.contDiffAt_sqrt (hpos x).ne')
        (D.isBoundaryDefining.contMDiff.comp contMDiff_subtype_val x))
  have hSc : Continuous S :=
    (D.incl.continuous.isClosedEmbedding D.injective_incl).isInducing.continuous_iff.2
      hcomp.continuous
  have hSs : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ S :=
    Manifold.contMDiff_of_comp_immersion D.contMDiff_incl D.injective_mfderiv_incl hSc hcomp
  have h₀ : ((0, 0) : ℝ × ℝ) ∈ unitSquare := by constructor <;> simp
  have : Nonempty D.surface.surface.carrier := ⟨S ⟨g (0, 0), hint _ h₀⟩⟩
  obtain ⟨n, ι, U, ρ, hι, hU, hρ, hmem, hinv⟩ :=
    Manifold.exists_smooth_retraction (n := 2) (M := D.surface.surface.carrier)
  let T : X.carrier → EuclideanSpace ℝ (Fin n) := fun x =>
    if hx : x ∈ I then ι (S ⟨x, hx⟩) else 0
  have hT : ∀ q ∈ unitSquare, ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞ (T ∘ g) unitSquare q :=
    fun q hq => by
      have h1 : ContMDiffAt (𝓡∂ 2) (𝓡 n) ∞ (fun x : I => T x) ⟨g q, hint q hq⟩ := by
        refine ((hι.comp hSs) _).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
        exact dif_pos x.2
      exact (contMDiffAt_subtype_iff.1 h1).comp_contMDiffWithinAt q (hg q hq)
  have hf : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => T (g (q.1, (q.2 + 1) / 2)))
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
    have h1 : ContDiffOn ℝ ∞ (T ∘ g) unitSquare := contMDiffOn_iff_contDiffOn.1 hT
    have h2 : ContDiff ℝ ∞ (fun q : ℝ × ℝ => ((q.1, (q.2 + 1) / 2) : ℝ × ℝ)) := by fun_prop
    refine h1.comp h2.contDiffOn fun q hq => ⟨hq.1, ?_, ?_⟩ <;> linarith [hq.2.1, hq.2.2]
  obtain ⟨F, hF, hFf⟩ := SeeleyExtension.exists_contDiff_extension_rect_of_contDiffOn _ hf
  set F' : ℝ × ℝ → EuclideanSpace ℝ (Fin n) := fun q => F (q.1, 2 * q.2 - 1)
  have hF' : ContDiff ℝ ∞ F' := hF.comp (by fun_prop)
  have hF'T : ∀ q (hq : q ∈ unitSquare), F' q = ι (S ⟨g q, hint q hq⟩) := fun q hq => by
    show F (q.1, 2 * q.2 - 1) = _
    rw [hFf (q.1, 2 * q.2 - 1) ⟨hq.1, by linarith [hq.2.1], by linarith [hq.2.2]⟩,
      show ((2 * q.2 - 1 + 1) / 2 : ℝ) = q.2 by ring]
    exact dif_pos _
  refine ⟨F' ⁻¹' U, fun q => (D.incl (ρ (F' q))).1, hU.preimage hF'.continuous, fun q hq => ?_,
    ?_, fun q hq => ?_⟩
  · show F' q ∈ U
    rw [hF'T q hq]
    exact hmem _
  · exact contMDiff_fst.comp_contMDiffOn (D.contMDiff_incl.comp_contMDiffOn
      (hρ.comp hF'.contMDiff.contMDiffOn fun q hq => hq))
  · show (D.incl (ρ (F' q))).1 = g q
    rw [hF'T q hq, hinv, hS]

end DefectTQFT.FRS.Double

end
