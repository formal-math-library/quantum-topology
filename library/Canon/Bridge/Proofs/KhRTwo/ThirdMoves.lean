/-
Foam maps of moves whose disc can be cleared agree with the values of cobordisms.
-/
import Canon.Bridge.Proofs.KhRTwo.Cleared
import Canon.Bridge.Proofs.KhRTwo.DiscMoves
import Canon.Bridge.Proofs.KhRTwo.ThirdDetour.Clearable

/-!
# Moves whose disc can be cleared

The foam map of a move and the value of its mirror image in Bar-Natan's theory both keep what lies
outside a disc.  They agree, up to one sign and torsion, if an isotopy at rest outside leads to a
link with at most one crossing over the disc and no loop there.  This holds of positive third moves
whose disc can be cleared.

## Main results

* `KhRTwo.agrees_of_clearable`: the map of such a move agrees.
* `KhRTwo.exists_hasAgreeingMap_of_isClearable`: clearable third moves have maps that agree.
-/

noncomputable section

open FoamCat Set
open scoped Manifold ContDiff
open Diagram (PlaneDiagram)
open FloerLinks.CyclicThird
open FloerLinks.MoveStep (drawnLink exists_isMoveArcs exists_moveEvent)
open FloerLinks.Picture (toPlane)

namespace KhRTwo

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {X Y : DrawnLink}

/-- **Moves whose disc can be cleared.**  The map of a move agrees if an isotopy at rest off a
larger disc leads to a link with at most one crossing and no loop there. -/
theorem agrees_of_clearable {V : DrawnLink} {E : Knot.LinkCobordism X.link Y.link} {Φ}
    (hE : IsTracedBy X Y E Φ) {R : Knot.LinkCobordism X.link V.link} {Ψ} (hR : IsTracedBy X V R Ψ)
    {U : Set (ℝ × ℝ)} {f : GradedChainMap 2 X.diagram Y.diagram 0} (hf : IsReidemeisterMap U f)
    (hχ : EqOn X.chart Y.chart (interior U)ᶜ) {c : EuclideanSpace ℝ (Fin 2)} {r₀ r₁ : ℝ}
    (h₀ : 0 ≤ r₀) (h : r₀ < r₁) (hU : X.chart '' U ⊆ Canon.roundDisc (toPlane c) r₁)
    (hErest : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∉ Canon.roundDisc (toPlane c) r₀ →
      ((x, t) ∈ E.carrier ↔ x ∈ X.link.carrier))
    (hRrest : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∉ Canon.roundDisc (toPlane c) r₀ →
      ((x, t) ∈ R.carrier ↔ x ∈ X.link.carrier))
    {D : PlaneDiagram V.numComponents} (hD : D.IsProjectionOf V.link)
    (hone : (D.crossings ∩ Metric.closedBall c r₁).Subsingleton)
    (hloop : ∀ i s t, s < t → (∀ u ∈ Icc s t, D i u ∈ Metric.closedBall c r₁) → D i s ≠ D i t) :
    Agrees E f := by
  obtain ⟨φ, hφ⟩ := exists_isComparison X
  obtain ⟨φ', hφ'⟩ := exists_isComparison Y
  obtain ⟨g, hF⟩ := isOutsideEquiv_carry hf hχ hφ hφ'
  obtain ⟨ψ, B, B', hψ, hψB, hB⟩ :=
    exists_isOutsideEquiv (Knot.LinkCobordism.isTrack_of_levels hE.1 hE.2) h₀ h hErest
  obtain ⟨-, C, C', -, -, hC⟩ :=
    exists_isOutsideEquiv (Knot.LinkCobordism.isTrack_of_levels hR.1 hR.2) h₀ h hRrest
  have hr : 0 ≤ r₁ := h₀.trans h.le
  obtain ⟨ε, m, hm, hz⟩ := (hF.mono (compl_subset_compl.2 hU)).exists_agree hB hC
    (fun x x' hx hx' => by
      rw [Equiv.coe_refl, image_id, notMem_compl_iff] at hx hx'
      exact eq_of_crossingPoint_mem hD hr hone hx hx')
    fun B k => by
      rw [Equiv.coe_refl, image_id]
      exact exists_markedCircle_eq_of_disc hD hr hone hloop B k
  refine ⟨φ, φ', ψ, hφ, hφ', hψ, agreesUnder_of_carry hφ hφ' ⟨ε, m, hm, fun z hz' => ?_⟩⟩
  convert add_mem (hz z hz') (zsmul_mem (hψB z hz') (m * ε : ℤ)) using 1
  module

variable {n : ℕ} {L₀ L₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {Φ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- The points of a family at rest off a disc. -/
theorem mem_carrier_iff_of_isRestingOff {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (h : IsRestingOff c r Φ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∉ Knot.vertCylinder (Metric.closedBall c r)) :
    x ∈ (Φ t).carrier ↔ x ∈ (Φ 0).carrier := by
  simp only [Knot.Link.carrier, mem_iUnion, mem_range]
  constructor
  · rintro ⟨i, θ, rfl⟩
    exact ⟨i, θ, ((h t ht i θ).1 fun hmem => hx ((h t ht i θ).2 hmem)).symm⟩
  · rintro ⟨i, θ, rfl⟩
    exact ⟨i, θ, (h t ht i θ).1 hx⟩

/-- A round disc in pairs of coordinates. -/
theorem toPlane_mem_iff {c z : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 ≤ r) :
    toPlane z ∈ Canon.roundDisc (toPlane c) r ↔ z ∈ Metric.closedBall c r := by
  rw [Metric.mem_closedBall, EuclideanSpace.dist_eq, Real.sqrt_le_left hr, Fin.sum_univ_two,
    Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  rfl

/-- Positive third moves have agreeing maps if their disc can be cleared. -/
theorem exists_hasAgreeingMap_of_isClearable (h : Knot.IsIsotopyPath L₀ L₁ Φ)
    {D H : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hD : D.IsProjectionOf L₀)
    (hH : H.IsProjectionOf L₁) (hdisc : IsDiscFamily c r Φ D H)
    (hslide : IsPositiveSlide D H c r) (hclear : IsClearable L₀ c r) :
    ∃ (A B : DrawnLink) (T : Knot.LinkCobordism A.link B.link),
      (Knot.LinkCobordism.track Φ h).SameFrames T ∧ HasAgreeingMap T := by
  obtain ⟨M, Ψ, E, b, r₀, r₁, hΨ, hrest, hE, hsub, hr, hone, hloop⟩ := hclear
  obtain ⟨⟨t₀, -, -, hgen⟩, hoff, -⟩ := hdisc
  obtain ⟨-, η, hη, h0, h1⟩ := id h
  have hH' : H.IsProjectionOf (Φ 1) := by rw [h1 1 (by linarith)]; exact hH
  have hoff' := hoff
  simp only [IsRestingOff, h0 0 hη] at hoff'
  obtain ⟨D₀, D₁, U, χ, χ', hd, hd', f, T, hT, hf, hχ, -, hcov, hTr, hTrest, hmap⟩ :=
    exists_moveEvent hasMoveMaps_two (isTrace_track h hD hH) hH' hgen hoff' (.inr (.inr hslide))
      (half_pos (sub_pos.2 hr))
  have hr' : 0 < r := by
    obtain ⟨_, _, _, _, hA⟩ := exists_isMoveArcs (.inr (.inr hslide))
    exact hA.pair.pos
  have hr₀ : 0 ≤ r₀ := dist_nonneg.trans (hsub (Metric.mem_closedBall_self hr'.le))
  obtain ⟨D₂, χ₂, hu, hap, hdr⟩ := FloerLinks.Picture.exists_drawnLink_of_isProjectionOf hE
  obtain ⟨-, η', hη', h0', -⟩ := id hΨ
  have hball : Metric.closedBall c (r + (r₁ - r₀) / 2) ⊆ Metric.closedBall b r₁ := by
    have h := Metric.cthickening_subset_of_subset ((r₁ - r₀) / 2) hsub
    rw [cthickening_closedBall (by linarith) hr'.le, cthickening_closedBall (by linarith) hr₀,
      add_comm] at h
    exact h.trans (Metric.closedBall_subset_closedBall (by linarith))
  refine ⟨drawnLink hd, drawnLink hd', T, hT, 0, f, 1,
    fun k _ => by rw [one_smul]; exact hmap k, ?_⟩
  refine agrees_of_clearable (V := drawnLink ⟨hu, hap, hdr⟩) (R := Knot.LinkCobordism.track Ψ hΨ)
    (Ψ := Ψ) hTr ⟨hΨ.1, fun _ _ _ => Iff.rfl⟩ hf hχ hr₀ hr ?_ ?_ ?_ hE hone hloop
  · intro y hy
    obtain ⟨z, rfl⟩ : ∃ z, toPlane z = y := ⟨!₂[y.1, y.2], rfl⟩
    exact (toPlane_mem_iff (hr₀.trans hr.le)).2
      (hball ((toPlane_mem_iff (by linarith)).1 (hcov hy)))
  · exact fun t ht x hx => hTrest t ht x fun hmem => hx
      ((toPlane_mem_iff (z := Diagram.vertProj x) hr₀).2
        (hsub ((toPlane_mem_iff (z := Diagram.vertProj x) hr'.le).1 hmem)))
  · intro t ht x hx
    have h := mem_carrier_iff_of_isRestingOff hrest ht fun hmem =>
      hx ((toPlane_mem_iff (z := Diagram.vertProj x) hr₀).2 hmem)
    rw [h0' 0 hη'] at h
    exact h

end KhRTwo

end
