/-
The saddle relation along isotopies of tubes.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Periodicity.Saddle
import Canon.Lasagna.SphereProduct.Proofs.Shapes.TubeTransport
import Canon.Lemmas.Lasagna.CableBraid.Model.EveryTube

/-!
# The saddle relation along isotopies of tubes

The transports of the cables of carried tubes intertwine bare annuli, dots on strands and braid
cobordisms, so the saddle relation passes along carried tubes.  Every tube is carried to a model
tube, which is the image in the sphere of a tube in space, so the relation for tubes in space
gives it for all.

## Main results

* `Lasagna.HasSaddleRelation.of_isotopic`: the relation along a carried tube.
* `Lasagna.hasSaddleRelation_of_spaceTubes`: tubes in space suffice.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Filter

noncomputable section

namespace Lasagna

variable {F : Type} [Field F] {m : ℕ}
  {L L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {A : Theory.{0} F 2} {T : Knot.Tube L} {T' : Knot.Tube L'}
  {Ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)}

/-- **The saddle relation passes along carried tubes.** -/
theorem HasSaddleRelation.of_isotopic (h : HasSaddleRelation A T x)
    (hi : Manifold.IsSmoothlyIsotopicRefl Ξ)
    (hT : ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → Ξ (T i (t, w)) = T' i (t, w)) :
    HasSaddleRelation A T' x := by
  intro k R s b E' hd hE' hperm
  obtain ⟨E, hE, hcomm⟩ := A.exists_isBraid_comp_transportSum hi hT hE'
  have hrel := h k R s b E hd hE hperm
  refine LinearMap.ext fun v => ?_
  obtain ⟨w, rfl⟩ := (A.cableTransport hi hT k).surjective v
  have hbare : A.bareMap T' k R.1 (A.cableTransport hi hT k w) =
      A.cableTransport hi hT (addPair k R.1) (A.bareMap T k R.1 w) :=
    LinearMap.congr_fun (A.bareMap_comp_transportSum hi hT R.1) w
  have hdot : ∀ (a : Strand (addPair k R.1)) (u : ⨁ d, A.space (cable T (addPair k R.1)) d),
      A.strandDot T' a x (A.cableTransport hi hT (addPair k R.1) u) =
        A.cableTransport hi hT (addPair k R.1) (A.strandDot T a x u) :=
    fun a u => LinearMap.congr_fun (A.strandDot_comp_transportSum hi hT a x) u
  have hbraid : ∀ u : ⨁ d, A.space (cable T (addPair k R.1)) d,
      A.totalMap E' (A.cableTransport hi hT (addPair k R.1) u) =
        A.cableTransport hi hT (addPair k R.1) (A.totalMap E u) :=
    fun u => LinearMap.congr_fun hcomm u
  have e := congrArg (A.cableTransport hi hT (addPair k R.1)) (LinearMap.congr_fun hrel w)
  simp only [LinearMap.comp_apply, LinearMap.add_apply] at e ⊢
  rw [hbare, hdot, hdot, ← map_add, hbraid]
  exact e

/-- **Tubes in space suffice** for the saddle relation. -/
theorem hasSaddleRelation_of_spaceTubes
    (h : ∀ {n : ℕ} {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (T₀ : Knot.Tube L₀)
      (x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)),
      A.IsDot x → HasSaddleRelation A T₀.toSphere x)
    (hx : A.IsDot x) : HasSaddleRelation A T x := by
  obtain ⟨W, hW, hgen, hev⟩ := CableBraid.exists_isModelTube_carried T
  obtain ⟨ε, ⟨L', T', Ξ, hi, hmod, hT⟩, T₀, hT₀⟩ :=
    (hev.and (CableBraid.Winding.eventually_exists_spaceTube hgen hW)).exists
  refine (h T₀ x hx).of_isotopic hi.symm fun i t w hw => ?_
  have e : T₀.toSphere i (t, w) = Ξ (T i (t, w)) := by
    rw [hT i t w hw, hmod.2]
    exact congrArg Knot.stereoInv (hT₀ i (t, w))
  rw [e, Ξ.symm_apply_apply]

end Lasagna

end
