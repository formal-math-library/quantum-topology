/-
The gluing equation of a peripheral curve.
-/
import Canon.Lemmas.Checks.CuspLoop.CompletenessEquations
import Canon.Lemmas.FurtherProofs.StokesIntegrality.TorusLoops

/-!
# The gluing equation of a peripheral curve

A closed curve on the cusp tori gives an equation for the shapes through any normal loop that
represents it. Where the edge equations hold the product of parameters along a loop depends on its
peripheral class alone, and loops that represent one curve have one class, so the equation belongs
to the curve.

## Main results

* `Checks.PeripheralHolonomy.loopClass_eq_of_represents`: a curve has one peripheral class.
* `Checks.PeripheralHolonomy.holonomy_eq_of_represents`: a curve has one gluing equation.
-/

noncomputable section

open Finset Equiv
open TuraevViro TuraevViro.GluedTetrahedra TuraevViro.GluedTetrahedra.CuspLoop UpperHalfSpace
open SpineCalculus SpineCalculus.Peripheral FurtherProofs.StokesIntegrality
open scoped unitInterval

namespace Checks.PeripheralHolonomy

universe u

variable {M : Type u} [TopologicalSpace M] {T : GluedTetrahedra M} {z : T.Tet → ℂ}

/-- The pairing of the flux of a loop with a function of the sides. -/
theorem sum_loopFlux_smul {A : Type*} [AddCommGroup A] (L : T.CuspLoop)
    (g : T.Tet → Fin 4 → Fin 4 → A) :
    ∑ t, ∑ a, ∑ b, loopFlux L t a b • g t a b = ∑ i,
      (g (L.step i).1 ((L.step i).2 0) ((L.step i).2 3) -
        g (L.step i).1 ((L.step i).2 0) ((L.step i).2 2)) := by
  classical
  simp only [← Fintype.sum_prod_type']
  simp only [loopFlux, sum_smul]
  rw [sum_comm]
  simp [sub_smul, sum_sub_distrib, exitSide, entrySide, ite_smul]

/-- The displacement of the class of a loop is that along a path that realises it. -/
theorem displacementOn_loopClass_of_isRealization (hT : T.IsOrientedIdeal)
    (ℓ : C(T.truncationSurface, Circle)) {L : T.CuspLoop} {x : M} {γ : Path x x}
    (hγ : L.IsRealization γ) (F : C(I, ℝ)) (hF : ∀ s hs, Circle.exp (F s) = ℓ ⟨γ s, hs⟩) :
    displacementOn ℓ (fluxClass hT rfl (loopClass L)) = (F 1 - F 0) / (2 * Real.pi) := by
  have hI := hT.1
  choose G hG using exists_triangle_lift hI ℓ
  have hpath : ∀ i s,
      γ (time i s) = chordSpot L (fun _ => CuspLoop.half) (fun _ => CuspLoop.half) i s := by
    intro i s
    rw [chordSpot_eq]
    exact ((Path.extend_apply γ (time i s).2).symm.trans (hγ i s)).trans
      (congrArg (fun p => T.homeo (Quot.mk _ p))
        (Sigma.subtype_ext rfl (chordPoint_half _ _).symm))
  have hend : ∀ (π : Perm (Fin 4)) (s : I) (k : Fin 4), (s : ℝ) = (if k = 3 then 1 else 0) →
      (k = 2 ∨ k = 3) → chordDot π CuspLoop.half CuspLoop.half s = midDot (π 0) (π k) := by
    intro π s k hs hk
    refine Subtype.ext (funext fun d => ?_)
    obtain ⟨d, rfl⟩ := π.surjective d
    show chordPoint _ _ _ _ _ = _
    rw [chordPoint_half]
    rcases hk with rfl | rfl <;>
      fin_cases d <;> simp [segmentPoint, midDot, hs]
  rw [sum_lift_chord hI ℓ G hG _ _ γ hpath F hF, sum_div,
    show loopClass L = QuotientAddGroup.mk ⟨loopFlux L, loopFlux_mem_peripheralCycles L⟩ from rfl,
    fluxClass_mk, chainClass_peripheralChain hI]
  simp only [map_sum, map_zsmul]
  rw [sum_loopFlux_smul L fun t a b => displacementOn ℓ (spoke T t a b)]
  refine sum_congr rfl fun i _ => ?_
  rw [displacementOn_spoke hI ℓ _ _ _ (hG _ _), displacementOn_spoke hI ℓ _ _ _ (hG _ _),
    hend _ 0 2 (by simp) (Or.inl rfl), hend _ 1 3 (by simp) (Or.inr rfl)]
  ring

/-- A represented curve lies on the truncation surface. -/
theorem mem_truncationSurface_of_represents (hI : ∀ t a, T.ideal t a) {L : T.CuspLoop}
    {μ : C(Circle, M)} (hL : L.Represents μ) (θ : Circle) : μ θ ∈ T.truncationSurface := by
  obtain ⟨_, _, _, -, -, ⟨H⟩⟩ := hL
  obtain ⟨c, hc⟩ := H.prop 1 θ
  rw [← iUnion_cuspTorus hI]
  exact Set.mem_iUnion.2 ⟨c, by simpa using hc⟩

/-- The displacement of the class of a loop is the degree on the curve that it represents. -/
theorem displacementOn_loopClass_of_represents (hT : T.IsOrientedIdeal)
    (ℓ : C(T.truncationSurface, Circle)) {L : T.CuspLoop} {μ : C(Circle, M)}
    (hL : L.Represents μ) :
    displacementOn ℓ (fluxClass hT rfl (loopClass L)) = Circle.degree
      (ℓ.comp ⟨_, μ.continuous.subtype_mk (mem_truncationSurface_of_represents hT.1 hL)⟩) := by
  obtain ⟨x, γ, c, hc, hγ, hγc, hdeg⟩ := exists_realization_degree_eq hT.1 ℓ hL
    (mem_truncationSurface_of_represents hT.1 hL)
  obtain ⟨F, hF⟩ := Circle.exists_lift (ℓ.comp ⟨_, c.continuous.subtype_mk hc⟩)
  have h1 := Circle.lift_add_two_pi F.continuous hF 0
  rw [displacementOn_loopClass_of_isRealization hT ℓ hγ
    ⟨fun s : I => F (2 * Real.pi * s), by fun_prop⟩ fun s hs => (hF _).trans
      (congrArg ℓ (Subtype.ext (hγc s))), ← hdeg]
  simp only [ContinuousMap.coe_mk, Set.Icc.coe_one, Set.Icc.coe_zero, mul_one, mul_zero]
  rw [zero_add] at h1
  rw [h1, add_sub_cancel_left, mul_div_cancel_right₀ _ Real.two_pi_pos.ne']

/-- **Loops that represent one curve have one peripheral class.** -/
theorem loopClass_eq_of_represents (hT : T.IsTorusCusped) {L L' : T.CuspLoop} {μ : C(Circle, M)}
    (hL : L.Represents μ) (hL' : L'.Represents μ) : loopClass L = loopClass L' := by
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
    displacementOn (ℓ k) (fluxClass hT.1 rfl (loopClass L'))
  rw [displacementOn_loopClass_of_represents hT.1 (ℓ k) hL,
    displacementOn_loopClass_of_represents hT.1 (ℓ k) hL']

/-- **A peripheral curve has one gluing equation**: where the parameters around every edge multiply
to one, all loops that represent the curve have the same product of parameters. -/
theorem holonomy_eq_of_represents (hT : T.IsTorusCusped) (hz : ∀ t, z t ≠ 0 ∧ z t ≠ 1)
    (he : ∀ e, ∏ t, ∏ j, edgeParameters (z t) j ^ T.edgeCount e t j = 1) {L L' : T.CuspLoop}
    {μ : C(Circle, M)} (hL : L.Represents μ) (hL' : L'.Represents μ) :
    L.holonomy z = L'.holonomy z := by
  obtain ⟨H, hH⟩ := CompletenessEquations.exists_holonomyHom hT.1 hz he
  rw [← hH, ← hH, loopClass_eq_of_represents hT hL hL']

end Checks.PeripheralHolonomy

end
