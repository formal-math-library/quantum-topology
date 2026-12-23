/-
Flattenings along peripheral simple closed curves.
-/
import Canon.KnotResurgence.PeripheralCurve
import Canon.Lemmas.Checks.PeripheralHolonomy
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.LoopFlux
import Canon.Lemmas.KnotResurgence.SymplecticProperty
import Canon.Lemmas.SpineCalculus.Flattening.ManyCusps

/-!
# Flattenings along peripheral curves

A peripheral simple closed curve on a torus cusp of an ideal triangulation is not null-homotopic
there, since its class in the homology of the cusp triangulation is not zero.  So this class has a
dual functional, and Neumann's theorem gives a flattening along the curve.

## Main results

* `ComplementaryLemmas.PeripheralFlattening.loopClass_eq_zero`: a loop that represents a point has class
  zero.
* `TuraevViro.GluedTetrahedra.CuspLoop.isPeripheralCurve_iff_represents`: peripheral loops are the
  loops of the essential simple closed curves.
* `ComplementaryLemmas.PeripheralFlattening.exists_isCombinatorialFlattening`: every peripheral simple
  closed curve has a flattening.
-/

noncomputable section

open Finset TuraevViro TuraevViro.GluedTetrahedra
open SpineCalculus SpineCalculus.Peripheral Checks.PeripheralHolonomy
open FurtherProofs.StokesIntegrality
open scoped unitInterval

namespace ComplementaryLemmas.PeripheralFlattening

universe u

variable {M : Type u} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- A loop that represents a constant curve has class zero: all degrees along it vanish. -/
theorem loopClass_eq_zero (hT : T.IsTorusCusped) {L : T.CuspLoop} {b : M}
    (hL : L.Represents (ContinuousMap.const Circle b)) : loopClass L = 0 := by
  classical
  have := t2Space T
  let H : ∀ k, T.cuspTorus k ≃ₜ Circle × Circle := fun k =>
    (nonempty_homeomorph_cuspTorus hT k).some
  let en := (Fintype.equivFin T.Cusp).symm
  let e : Fin (Fintype.card T.Cusp) → Circle × Circle → M := fun i w => ((H (en i)).symm w : M)
  have hr : ∀ i, Set.range (e i) = T.cuspTorus (en i) := fun i =>
    ((H (en i)).symm.surjective.range_comp Subtype.val).trans Subtype.range_coe
  have he : ∀ i, Topology.IsEmbedding (e i) := fun i =>
    Topology.IsEmbedding.subtypeVal.comp (H (en i)).symm.isEmbedding
  have hu : ⋃ i, Set.range (e i) = T.truncationSurface := by
    simp only [hr, ← iUnion_cuspTorus hT.1.1]
    exact en.surjective.iUnion_comp T.cuspTorus
  obtain ⟨ℓ, hℓ⟩ := exists_isTorusCoordinates he (fun i j hij => by
    show Disjoint (Set.range (e i)) (Set.range (e j))
    rw [hr, hr]
    exact pairwise_disjoint_cuspTorus hT.1.1 (en.injective.ne hij)) hu
  refine displacementVec_fluxClass_injective hT rfl he hu hℓ (funext fun k => ?_)
  change displacementOn (ℓ k) (fluxClass hT.1 rfl (loopClass L)) =
    displacementOn (ℓ k) (fluxClass hT.1 rfl 0)
  rw [displacementOn_loopClass_of_represents hT.1 (ℓ k) hL, map_zero, map_zero, Int.cast_eq_zero]
  exact (congrArg Circle.degree (ContinuousMap.ext fun _ => rfl)).trans
    (Circle.degree_const (ℓ k ⟨b, mem_truncationSurface_of_represents hT.1.1 hL 1⟩))

/-- **Peripheral loops are the loops of the essential simple closed curves**: the curves without
self-intersections on a cusp torus that are not null-homotopic there.  Every such curve is
represented by a loop: `TuraevViro.GluedTetrahedra.exists_cuspLoop_represents`. -/
theorem _root_.TuraevViro.GluedTetrahedra.CuspLoop.isPeripheralCurve_iff_represents
    (hT : T.IsTorusCusped) {L : T.CuspLoop} :
    L.IsPeripheralCurve ↔ ∃ (k : T.Cusp) (μ : C(Circle, M)), Function.Injective μ ∧
      (∀ θ, μ θ ∈ T.cuspTorus k) ∧ (¬∃ b, μ.HomotopicWith (ContinuousMap.const Circle b)
        fun l => ∀ θ, l θ ∈ T.cuspTorus k) ∧ L.Represents μ := by
  refine ⟨fun hL => ?_, fun ⟨k, μ, hinj, hmem, hess, hrep⟩ => ⟨?_, fun h => ?_⟩⟩
  · obtain ⟨⟨x, γ, hγ⟩, -⟩ := id hL
    obtain ⟨c, hc⟩ := Published3.exists_circlePath_eq (γ := γ.toContinuousMap)
      (γ.source.trans γ.target.symm)
    have hcγ : ∀ s : I, c (Circle.exp (2 * Real.pi * s)) = γ s := fun s =>
      congrArg (fun f : C(I, M) => f s) hc
    have hrep : L.Represents c := represents_of_isSimpleRealization hγ hcγ
    have hsurj : ∀ θ : Circle, ∃ s : I, (s : ℝ) < 1 ∧ Circle.exp (2 * Real.pi * s) = θ :=
      fun θ => by
        obtain ⟨t, rfl⟩ := Circle.exp_surjective θ
        refine ⟨⟨Int.fract (t / (2 * Real.pi)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
          Int.fract_lt_one _, ?_⟩
        rw [Circle.exp_eq_exp]
        refine ⟨-⌊t / (2 * Real.pi)⌋, ?_⟩
        simp only [Int.fract]
        push_cast
        field_simp
        ring
    refine ⟨T.cuspAt (L.step 0).1 ((L.step 0).2 0), c, fun θ θ' h => ?_, fun θ => ?_, ?_, hrep⟩
    · obtain ⟨s, hs, rfl⟩ := hsurj θ
      obtain ⟨s', hs', rfl⟩ := hsurj θ'
      rw [hcγ, hcγ] at h
      rw [hγ.1 hs hs' h]
    · obtain ⟨s, hs, rfl⟩ := hsurj θ
      rw [hcγ]
      obtain ⟨-, a, b, h⟩ := hγ
      obtain ⟨i, s', -, rfl⟩ := CuspLoop.exists_time L hs
      refine ⟨_, ⟨CuspLoop.chordPoint (L.step i).2 (a i) (b i) s',
        CuspLoop.chordPoint_mem _ _ _ s' _⟩, (L.step i).2 0, L.ideal_step i, cuspAt_step L i,
        by simp [CuspLoop.chordPoint], ?_⟩
      rw [← Path.extend_apply γ (CuspLoop.time i s').2]
      exact (h i s').symm
    · rintro ⟨b, ⟨H⟩⟩
      obtain ⟨y, δ, d, h1, h2, h3⟩ := hrep
      exact hL.loopClass_ne_zero (loopClass_eq_zero hT (b := b) ⟨y, δ, d, h1, h2, h3.trans
        ⟨⟨H.toHomotopy, fun t θ => ⟨_, H.prop t θ⟩⟩⟩⟩)
  · obtain ⟨x, γ, -, hγ, -⟩ := hrep
    exact ⟨x, γ, hγ⟩
  · obtain ⟨φ, hφ⟩ := exists_dual_loopClass hT (fun _ : Fin 1 => k)
      (Function.injective_of_subsingleton _) (fun _ => L) (fun _ => μ) (fun _ => hinj)
      (fun _ => hmem) (fun _ => hess) (fun _ => hrep) 0
    rw [L.flux_eq_loopFlux] at h
    have h0 : loopClass L = 0 :=
      (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_addSubgroupOf.2 h)
    simpa [h0] using hφ 0

/-- **Neumann's theorem for one curve**: every peripheral simple closed curve on the cusps of an
ideal triangulation with torus cusps has a flattening. -/
theorem exists_isCombinatorialFlattening (hT : T.IsTorusCusped) {L : T.CuspLoop}
    (hL : L.IsPeripheralCurve) : ∃ f, T.IsCombinatorialFlattening L f := by
  obtain ⟨k, μ, hinj, hmem, hess, hrep⟩ := (CuspLoop.isPeripheralCurve_iff_represents hT).1 hL
  obtain ⟨f, hf⟩ := SpineCalculus.exists_isCombinatorialFlattening hT (fun _ : Fin 1 => L)
    (exists_dual_loopClass hT (fun _ : Fin 1 => k) (Function.injective_of_subsingleton _) _
      (fun _ => μ) (fun _ => hinj) (fun _ => hmem) (fun _ => hess) fun _ => hrep)
  exact ⟨f, hf 0⟩

end ComplementaryLemmas.PeripheralFlattening

end
