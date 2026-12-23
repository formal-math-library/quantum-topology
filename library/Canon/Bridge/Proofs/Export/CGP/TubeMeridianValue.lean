/-
The colour of a component of a presentation of the empty graph as a value on the tube's meridian.
-/
import Canon.Bridge.Proofs.CGP.PresentationMeridian
import Canon.Bridge.Proofs.CGP.Torsion.Value
import Canon.Bridge.Proofs.Export.CGP.TubeSign
import Canon.Lemmas.Export.CGP.SphereGluing.Change
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.SingularCohomology.EvalLoop
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PositiveGluing
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SpincPhase.CoreLink
import Canon.Other.Proofs.Lemmas.Topology.TubeClassExtension

/-!
# The class on the meridians of the tube of a presentation

On a surgery presentation of the empty graph the colour of a component is the value of the class
on the circle of radius one of a disc of the tube, carried to the manifold.

## Main results

* `Export.exists_tube_meridian_evalLoop_eq`
-/

open CategoryTheory Set
open scoped Manifold ContDiff Real

noncomputable section

namespace Export

open AlgebraicTopology QuantumGroup UnrolledSl2 Metric

universe u

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {Tb : Knot.Tube L}

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {T : RibbonGraphB.InManifold (WeightModuleB 2) o}
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {Λ : RibbonGraphB.Diagram
    (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB 2))
    RibbonGraphB.Boundary.empty}
  {κ : Fin n → Fin Λ.graph.ribbons}
  {g : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}

/-- **The colour of a component is the value of the class on the meridian of the tube**, for a
presentation of the empty graph. -/
theorem exists_tube_meridian_evalLoop_eq [T2Space M] (hT : T.support = ∅)
    {w : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    (h : CGP.IsPresentationColouring Tb φ Λ κ T
      (singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
        ⟨Subtype.val, continuous_subtype_val⟩ w) g) (i : Fin n) :
    ∃ μ : C(Circle, M), (∀ z : Circle, μ z = φ (Tb i (0, (z : ℂ)))) ∧
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (FundamentalGroup.circleLoop μ) w = g (κ i) := by
  have hp := h.1
  obtain ⟨k, hk, τ, hτ, hstereo, -⟩ := hp.exists_tubeFraming
  have hnoT : ∀ x, x ∉ T.support := fun x => by simp [hT]
  let F := Λ.annuliLink hp.2.1 fun j => (hp.2.2.1 j).1
  -- the circle of the thinned tube, read in space, is a positive meridian
  obtain ⟨δ, hδ, hδτ⟩ := hτ.1.exists_isMeridianLoop_tubeSign i
  set c : ℝ := (√(1 + k i))⁻¹ with hc
  have hc0 : 0 < c := inv_pos.2 (Real.sqrt_pos.2 (by linarith [hk i]))
  have hδ' : ∀ z : Circle, Canon.toSphereThree (δ z : EuclideanSpace ℝ (Fin 3)) =
      Tb i (0, (c : ℂ) * z) := fun z => by
    rw [hδτ, tubeSign_eq_one_of_stereoInv_eq hp.1.2.1 hτ.1 (hk i) (hstereo i), one_mul,
      Knot.toSphereThree_eq_stereoInv, hstereo, mul_zero, Knot.radialShrink]
    rw [show (⟨(z : ℂ).re, (z : ℂ).im⟩ : ℂ) = z from rfl, Circle.normSq_coe, mul_one,
      Complex.real_smul]
  -- the graph without points
  let E₀ := (Canon.ClosedEmbeddedRibbonGraph.empty (Canon.UnrolledWeightModule 2)
    (Canon.CouponColour (Canon.UnrolledWeightModule 2)) (𝓡 3) (EuclideanSpace ℝ (Fin 3))).1
  have hE : E₀.image = ∅ := eq_empty_iff_forall_notMem.2 fun y hy => by
    simp only [Canon.EmbeddedRibbonGraph.image, mem_union, mem_iUnion] at hy
    rcases hy with ⟨e | e, -⟩ | ⟨k, -⟩
    exacts [e.elim0, e.elim0, k.elim0]
  have hrest := hp.rest_support_eq_empty hT
  rw [CGP.IsSurgeryPresentation.rest, RibbonGraphB.Diagram.support_withoutAnnuli,
    union_empty_iff] at hrest
  have hsurj : ∀ r, ∃ j, κ j = r := fun r => by
    by_contra hr
    exact eq_empty_iff_forall_notMem.1 hrest.1 (Λ.strand r 0)
      (mem_iUnion₂.2 ⟨r, by simpa using not_exists.1 hr, 0, left_mem_Icc.2 zero_le_one, rfl⟩)
  have hcover : F.toLink.image ∪ E₀.image = Skein.ofCoords3 '' Λ.support := by
    rw [hE, union_empty]
    ext x
    simp only [Canon.Link.image, RibbonGraphB.Diagram.support, mem_iUnion, mem_range, mem_image,
      mem_union]
    refine ⟨fun ⟨j, t, ht⟩ => ⟨Λ.strand (κ j) (Int.fract t),
      Or.inl ⟨κ j, _, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, rfl⟩, ?_⟩, ?_⟩
    · rw [← ht]
      show Skein.ofCoords3 (Λ.strand (κ j) (Int.fract t)) = Skein.ofCoords3 (Λ.strand (κ j) t)
      refine congrArg Skein.ofCoords3 ?_
      have h' := (Λ.annular_periodic (κ j) (hp.2.2.1 j).1).1.sub_int_mul_eq ⌊t⌋ (x := t)
      rwa [mul_one] at h'
    · rintro ⟨q, ⟨r, t, -, rfl⟩ | ⟨c', u, hu, rfl⟩, rfl⟩
      · obtain ⟨j, rfl⟩ := hsurj r
        exact ⟨j, t, rfl⟩
      · exact (eq_empty_iff_forall_notMem.1 hrest.2 _ (mem_iUnion.2 ⟨c', u, hu, rfl⟩)).elim
  let γL : C(Circle, ↥(F.toLink.image ∪ E₀.image)ᶜ) :=
    ⟨fun z => ⟨δ z, fun h' => (δ z).2 (by rwa [hE, union_empty] at h')⟩,
      (continuous_subtype_val.comp δ.continuous).subtype_mk _⟩
  have hγL : Canon.IsMeridianLoop (Canon.standardOrientation 3)
      (F.toLink.image ∪ E₀.image) (F.curve i) univ γL := by
    obtain ⟨χ, h1, h2, h3, h4, ⟨s, hs, hsc, hsz⟩, h6⟩ := hδ
    refine ⟨χ, h1, h2, h3, fun x => ?_, ⟨s, hs, hsc, hsz⟩, h6⟩
    rw [hE, union_empty]
    exact h4 x
  -- the complement of the link in the sphere and the surgery map on it
  have hmem : ∀ (r : ℝ), 0 < r → ∀ z : Circle, Tb i (0, (r : ℂ) * z) ∈ L.complement := by
    intro r hr z
    rw [L.mem_complement]
    intro j a e
    rw [← Tb.core j a] at e
    rcases mul_eq_zero.1 (Tb.injective e).2.1.symm with h' | h'
    · exact hr.ne' (by exact_mod_cast h')
    · exact Circle.coe_ne_zero _ h'
  obtain ⟨-, -, -, -, -, -, hsm, -⟩ := hp.1
  let j : C(↥L.complement, M) := ⟨fun y => φ y, hsm.continuous⟩
  obtain ⟨f, hf⟩ := singularCohomologyB.exists_loopHomologyHom j w
  have hcont : ∀ r : C(unitInterval × Circle, ℝ), Continuous fun p => Tb i (0, (r p : ℂ) * p.2) :=
    fun r => (Tb.contMDiff_self i).continuous.comp (continuous_const.prodMk
      ((Complex.continuous_ofReal.comp r.continuous).mul
        (continuous_subtype_val.comp continuous_snd)))
  let ρ : C(unitInterval × Circle, ℝ) :=
    ⟨fun p => c + (p.1 : ℝ) * (1 - c), by fun_prop⟩
  have hρ : ∀ p, 0 < ρ p := fun p => by
    show 0 < c + (p.1 : ℝ) * (1 - c)
    rcases eq_or_lt_of_le p.1.2.1 with h0 | h0
    · rw [← h0]
      simpa using hc0
    · nlinarith [mul_nonneg (sub_nonneg.2 p.1.2.2) hc0.le]
  let H : C(unitInterval × Circle, ↥L.complement) :=
    ⟨fun p => ⟨_, hmem _ (hρ p) p.2⟩, (hcont ρ).subtype_mk _⟩
  let γ₀ : C(Circle, ↥L.complement) := H.comp ((ContinuousMap.const _ 0).prodMk (.id _))
  let γ₁ : C(Circle, ↥L.complement) := H.comp ((ContinuousMap.const _ 1).prodMk (.id _))
  have hhom : γ₀.Homotopic γ₁ := ⟨⟨H, fun _ => rfl, fun _ => rfl⟩⟩
  have hT₀ : ∀ z, (j.comp γ₀) z ∈ (T.support)ᶜ := fun z => hnoT _
  let γ' : C(Circle, ↥(T.support)ᶜ) :=
    ⟨fun z => ⟨(j.comp γ₀) z, hT₀ z⟩, (j.comp γ₀).continuous.subtype_mk _⟩
  have : Nonempty (Canon.UnrolledWeightModule 2) :=
    ⟨Canon.UnrolledWeightModule.highestWeightModule 2 0⟩
  have hval := h.evalLoop_meridian_eq E₀ rfl (by rw [hE]; exact disjoint_empty _) hcover
    (by rw [hE, image_empty, hT]) i hγL (γ' := γ') fun z => by
      show φ (Tb i (0, ((c + ((0 : unitInterval) : ℝ) * (1 - c) : ℝ) : ℂ) * z)) = _
      rw [Set.Icc.coe_zero, zero_mul, add_zero]
      exact congrArg φ (hδ' z).symm
  refine ⟨j.comp γ₁, fun z => ?_, ?_⟩
  · show φ (Tb i (0, ((c + ((1 : unitInterval) : ℝ) * (1 - c) : ℝ) : ℂ) * z)) = _
    simp
  · rw [← hval, singularCohomologyB.evalLoop_map, ← hf γ₁,
      ← Canon.loopHomologyClass_eq_of_homotopic hhom, hf γ₀]
    exact singularCohomologyB.evalLoop_congr _ _ (fun s => rfl) w

end Export

end
