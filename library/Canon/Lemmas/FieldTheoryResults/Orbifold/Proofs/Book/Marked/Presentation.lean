/-
An open book with a given surgery map away from the slots.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.Presentation.Book

/-!
# Open books of a given surgery

A surgery along a closed braid with the blackboard framing has an open book whose surgery map is
the given one on the first page away from the slots.

## Main results

* `FieldTheoryResults.Orbifold.exists_presentation_of_surgeryMap`: the open book.
-/

open scoped Manifold ContDiff Topology
open Complex (I)
open Set Braid Braid.ClosedBraid DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open Metric (sphere)

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {M : Type} [TopologicalSpace M] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [ChartedSpace H M]
  [IsManifold J ∞ M] {o : Manifold.Orientation J M}

/-- **The open book of a surgery map.**  A surgery along a closed braid with the blackboard
framing has an open book, with trivial labels, whose surgery map is the given one at the points of
the first page away from the slots. -/
theorem exists_presentation_of_surgeryMap {n m : ℕ} {w : List (Fin (n - 1) × Bool)}
    {f : Fin m → Fin n} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : IsClosedBraidFrom w f L) {A : Knot.Tube L.toSphere}
    {σ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hσ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) A 0 1 o σ)
    (hlk : ∀ c, (A.corePair c).sphereLinkingNumber 0 1 =
      ReshetikhinTuraev.linkingMatrix w (ReshetikhinTuraev.Component.mk w (f c))
        (ReshetikhinTuraev.Component.mk w (f c))) :
    ∃ P : Presentation punitGroupEquiv w (fun _ => PUnit.unit) (fun _ => PUnit.unit) o
        (ContinuousMap.const M PUnit.unit),
      ∀ z : ℂ, z.re < n → (∀ k : Fin n, 1 / 10 ≤ ‖z - k.val‖) →
        P.surgery (Knot.stereoInv (cyl (pagePos n z) 0)) =
          σ (Knot.stereoInv (cyl (pagePos n z) 0)) := by
  obtain ⟨T₀, ε, hε, hε', hT₀o, hT₀lk, hT₀⟩ := exists_roundTube hL
  set T₁ : Knot.Tube L := T₀.squash (fun _ => 1) fun _ => zero_le_one with hT₁def
  have hT₁ : ∀ c (y : ℝ × ℂ), T₁ c y =
      cyl (strandPos w (f c) (Function.minimalPeriod (strandPerm w) (f c) * y.1) +
        (tubeScale ε y.2 * y.2.im, tubeScale ε y.2 * y.2.re))
        (Function.minimalPeriod (strandPerm w) (f c) * y.1) := fun c y => by
    rw [show T₁ c y = T₀ c (y.1, Knot.radialShrink 1 y.2) from rfl, hT₀, univBall_squash hε,
      pageDisc, hL.2, ← cyl_add]
    simp
  obtain ⟨σ₀, hσ₀, hagree⟩ := exists_surgeryMap_of_framing hσ T₀.toSphere hT₀o
    (fun c => (hlk c).trans (hT₀lk c).symm) T₁.toSphere fun c y => rfl
  have hframe : ∀ c, (T₁.toSphere.corePair c).sphereLinkingNumber 0 1 =
      ReshetikhinTuraev.linkingMatrix w (ReshetikhinTuraev.Component.mk w (f c))
        (ReshetikhinTuraev.Component.mk w (f c)) := fun c => by
    rw [show T₁.toSphere = T₀.toSphere.squash (fun _ => 1) (fun _ => zero_le_one) from rfl,
      Knot.Tube.sphereLinkingNumber_corePair_squash, hT₀lk]
  have hσ₀' := hσ₀
  obtain ⟨hT2, -, h, r, s, hemb, -, -, hhs, -, hcov, hdet, hglue, hinj, hcore⟩ := hσ₀'
  have hh : ∀ c, Continuous (h c) := fun c => (hhs c).continuous
  have hglue' : ∀ (c : Fin m) (y : L.toSphere.complement) (a u θ : ℝ),
      (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = T₁.toSphere c (θ + (s c : ℝ) * a,
        Complex.exp ((u : ℂ) + ((-a : ℝ) : ℂ) * I)) →
      σ₀ y = h c (a, Complex.exp ((u : ℂ) + (θ : ℂ) * I)) := fun c y a u θ hy => by
    refine hglue c y a u θ ?_
    have hr : r c = -1 := by
      have := hdet c
      simp only [Pi.zero_apply, Pi.one_apply] at this
      linarith
    rw [hy, hr]
    simp
  set q : C(page n × Icc (0 : ℝ) 1, M) := ⟨fun y => quotientMap hL σ₀ h ((y.1 : ℂ), (y.2 : ℝ)),
    (continuousOn_quotientMap hL hT₁ hε hε' hemb hh hglue').comp_continuous (by fun_prop)
      fun y => ⟨y.1.2, y.2.2⟩⟩
  refine ⟨{
    m := m, base := f, link := L, isClosedBraidFrom := hL, radius := ε, radius_pos := hε
    radius_le := hε', tube := T₁, tube_apply := hT₁, framing := hframe, surgery := σ₀
    isSurgeryMap := hσ₀, toMap := ContinuousMap.const M PUnit.unit
    homotopic := ContinuousMap.Homotopic.refl _, quot := q
    quot_surjective := fun y => ?_
    quot_eq_iff := quotientMap_eq_iff hL hemb hinj hcore
    quot_eq_book := fun y hy => quotientMap_of_off hL hy _
    quot_hole_notMem := fun y k hk ⟨z, hz, e⟩ => ?_
    exists_loop := fun _ => ⟨Path.refl _, fun _ => rfl, rfl⟩ }, fun z hre hd => hagree _ ?_⟩
  · obtain ⟨p, hp, τ, hτ, e⟩ := exists_quotientMap_eq hL (T₁ := T₁) hglue' hcov hh y
    exact ⟨(⟨p, hp⟩, ⟨τ, hτ⟩), e⟩
  · refine hcore (hL.baseOf k) (-Complex.arg (slotDir ((y.1 : ℂ) - k.val))) ⟨⟨z, hz⟩, e.trans ?_⟩
    exact quotientMap_of_hole hL hk.le _
  · intro c y e
    obtain ⟨u, ζ⟩ := y
    have e' := Knot.stereoInv_injective (show Knot.stereoInv (T₀ c (u, ζ)) = _ from e)
    rw [hT₀] at e'
    refine pageDisc_ne_cyl hL hre ?_ hd c u e'
    have hv := (OpenPartialHomeomorph.univBall (0 : ℂ) ε).map_source
      (show ζ ∈ (OpenPartialHomeomorph.univBall (0 : ℂ) ε).source by simp)
    rw [OpenPartialHomeomorph.univBall_target _ hε, Metric.mem_ball, dist_zero_right] at hv
    linarith

end FieldTheoryResults.Orbifold

end
