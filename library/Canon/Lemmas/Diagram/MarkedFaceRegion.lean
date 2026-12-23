/-
The arcs of a marked code, the region beside a face, and marked images under isotopies.
-/
import Canon.Lemmas.Diagram.MarkedFaces
import Canon.Lemmas.Diagram.PresentsErase
import Canon.Lemmas.Diagram.Raw.Drawing.FaceRegion
import Canon.Lemmas.Diagram.StraightenCrossing

/-!
# The region beside a face of a marked code

Every dart of a code marked on a plane diagram begins an arc of positive parameter length without
crossings inside, which ends at the other dart of the arc.  The points just to the right of the
walk around a face lie in one connected set off the diagram.  An isotopy of the plane carries a
marking along with the same curves and parameters.

## Main results

* `Diagram.PD.IsMarking.exists_arc_lengths`
* `Diagram.PD.IsMarking.mapDiffeo`
-/

open Set Filter ComplexCurve

open scoped Topology Manifold ContDiff

namespace Diagram

namespace PD

variable {k : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram k} {comp : P.Dart → Fin k}
  {par : P.Dart → ℝ}

/-- **Arcs and the regions beside faces.**  The darts begin arcs of lengths `len`; for two darts of
one face, a connected set off the diagram contains the points just right of both arcs. -/
theorem IsMarking.exists_arc_lengths (h : P.IsMarking o D comp par) :
    ∃ len : P.Dart → ℝ, (∀ d, 0 < len d) ∧ (∀ d, len (P.edge d) = len d) ∧
      (∀ d θ, SameParam (comp d) (comp (P.edge d)) (par d + o.sgn d * θ)
        (par (P.edge d) + o.sgn (P.edge d) * (len d - θ))) ∧
      (∀ d, ∀ θ ∈ Ioo 0 (len d), D (comp d) (par d + o.sgn d * θ) ∉ D.crossings) ∧
      ∀ x e : P.Dart, (P.rotPerm * P.edgePerm).SameCycle x e →
        ∃ S : Set (EuclideanSpace ℝ (Fin 2)), IsPreconnected S ∧ (∀ l v, D l v ∉ S) ∧
          ∀ d, d = x ∨ d = e → ∀ θ ∈ Ioo 0 (len d), ∀ u : EuclideanSpace ℝ (Fin 2),
            planeDet (o.sgn d • deriv (D (comp d)) (par d + o.sgn d * θ)) u < 0 →
              ∀ᶠ ε : ℝ in 𝓝[>] 0, D (comp d) (par d + o.sgn d * θ) + ε • u ∈ S := by
  obtain ⟨A, hcurve, hvel, rfl, rfl⟩ := h.toRaw.exists_complexDrawing
  refine ⟨A.len, A.len_pos, A.len_edge, A.sameParam_arc, fun d θ hθ hc => ?_, fun x e hxe => ?_⟩
  · obtain ⟨i, j, s, t, hs, ht, hne⟩ := hc
    have hsimple : ∀ l v, D l v = D (A.comp d) (A.par d + o.sgn d * θ) →
        SameParam l (A.comp d) v (A.par d + o.sgn d * θ) := fun l v hv =>
      A.isSimple_arc d hθ l v (by rw [hcurve, hcurve]; exact congrArg planeToComplex hv)
    exact hne ((hsimple i s hs).trans (hsimple j t ht).symm)
  · obtain ⟨C, hC, hCs, hx, he⟩ := A.exists_isRightOf_of_sameCycle
      (d := x) (d' := e) (by exact hxe)
    let Φ : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
      (LinearEquiv.ofInjectiveOfFinrankEq (planeToComplex : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ)
        planeToComplex_injective (by simp [Complex.finrank_real_complex])).toContinuousLinearEquiv
    have hΦ : ∀ v, Φ v = planeToComplex v := fun v => rfl
    refine ⟨Φ.toHomeomorph ⁻¹' C, Φ.toHomeomorph.isPreconnected_preimage.2 hC, fun l v hv => ?_,
      ?_⟩
    · refine hCs hv ⟨l, v, ?_⟩
      rw [hcurve]
      exact (hΦ _).symm
    · intro d hd θ hθ u hu
      have hR : A.IsRightOf C d := by rcases hd with rfl | rfl <;> assumption
      refine (hR θ hθ (planeToComplex u) ?_).mono fun ε hε => ?_
      · show cross ((o.sgn d : ℂ) * A.velocity (A.comp d) (A.par d + o.sgn d * θ)) _ < 0
        rw [hvel, ← Complex.real_smul, ← map_smul, cross_planeToComplex]
        exact hu
      · show Φ (D (A.comp d) (A.par d + o.sgn d * θ) + ε • u) ∈ C
        rw [hΦ, map_add, map_smul, Complex.real_smul, ← hcurve]
        exact hε

/-- A stretch of an arc reaches from its dart. -/
theorem reaches_of_lt (o : P.Orientation) {comp : P.Dart → Fin k} {par : P.Dart → ℝ} {d : P.Dart}
    {θ : ℝ} (hθ : 0 < θ)
    (hfree : ∀ τ ∈ Ioo 0 θ, D (comp d) (par d + o.sgn d * τ) ∉ D.crossings) :
    P.Reaches o D comp par d (comp d) (par d) (par d + o.sgn d * θ) := by
  cases hd : o.out d
  · have hs : o.sgn d = -1 := o.sgn_of_not_out (by simp [hd])
    rw [hs]
    refine ⟨SameParam.refl _ _, by linarith, ⟨fun h => by simp [hd] at h, fun h => by linarith⟩,
      fun t ht => ?_⟩
    rw [uIoo_of_gt (by linarith)] at ht
    have := hfree (par d - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [hs] at this
    rwa [show par d + -1 * (par d - t) = t by ring] at this
  · have hs : o.sgn d = 1 := o.sgn_of_out hd
    rw [hs]
    refine ⟨SameParam.refl _ _, by linarith, ⟨fun _ => by linarith, fun _ => hd⟩, fun t ht => ?_⟩
    rw [uIoo_of_lt (by linarith)] at ht
    have := hfree (t - par d) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [hs] at this
    rwa [one_mul, add_sub_cancel] at this

/-- An isotopy of the plane carries a marking along. -/
theorem IsMarking.mapDiffeo (h : P.IsMarking o D comp par)
    (ψ : ℝ → EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2))
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      fun p : ℝ × EuclideanSpace ℝ (Fin 2) => ψ p.1 p.2)
    (hψ0 : ψ 0 = Diffeomorph.refl 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ∞) :
    P.IsMarking o (D.mapDiffeo (ψ 1)) comp par := by
  have hid : ∀ _ : Fin k, IsCircleReparam id :=
    fun _ => ⟨contDiff_id, fun _ => rfl, fun t => by simp⟩
  have hg : Function.Injective (ψ 1) := (ψ 1).injective
  have hD' : ∀ i t, D.mapDiffeo (ψ 1) i t = ψ 1 (D i (id t)) := fun i t => rfl
  have hcr := PlaneDiagram.crossings_eq_image hid hg hD'
  have hmem : ∀ i t, D.mapDiffeo (ψ 1) i t ∈ (D.mapDiffeo (ψ 1)).crossings ↔
      D i t ∈ D.crossings := fun i t => by
    rw [hcr, hD']
    exact hg.mem_set_image
  refine ⟨h.1, fun c => ⟨congrArg (ψ 1) (h.2.1 c).1, (h.2.1 c).2⟩, fun c => h.2.2.1 c,
    fun c => ?_, ?_, fun d hd => ?_, ?_⟩
  · refine (h.2.2.2.1 c).trans (planeDet_deriv_image_pos_iff hid
      ((ψ 1).contDiff.differentiable (by simp)) (planeDet_fderiv_isotopy_pos ψ hψ hψ0 1) hD'
      (h.2.1 c).1).symm
  · rw [hcr]
    exact hg.injOn.bijOn_image.comp h.2.2.2.2.1
  · obtain ⟨δ, hδ, hs, hfree⟩ := h.2.2.2.2.2.1 d hd
    exact ⟨δ, hδ, hs, fun θ hθ => mt (hmem _ _).1 (hfree θ hθ)⟩
  · rw [h.2.2.2.2.2.2]
    simp only [hmem]

end PD

end Diagram
