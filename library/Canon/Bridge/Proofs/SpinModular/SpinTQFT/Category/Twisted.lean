/-
Spin structures that do not extend over a point of the complement.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.OpenPart
import Canon.Lemmas.Manifold.SpinTorsor

/-!
# Twisted points

A spin structure on an open part `V` of a manifold is twisted at a point `x` when in every
neighbourhood of `x` some loop of frames over `V` that bounds in the frames over the
neighbourhood has transport `-1`; then the structure extends over no neighbourhood of `x`.  Along
a circle removed from a 3-manifold this says that the structure is twisted on the meridian.

## Main definitions

* `Manifold.RigidSpinStructure.IsTwistedAt q x`

## Main results

* `Manifold.RigidSpinStructure.IsTwistedAt.map`: twisted points go to twisted points.
-/

open scoped Manifold ContDiff
open Module TopologicalSpace Set

noncomputable section

namespace Manifold.RigidSpinStructure

universe v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type v} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
  {M' : Type v} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  {o : Orientation I M} {o' : Orientation I' M'} {V : Opens M} {V' : Opens M'}

open OrientedFrameBundle

/-- In every neighbourhood `U` of `x` a loop of frames over `V` that bounds among the frames over
`U` has transport `-1`. -/
def IsTwistedAt (q : RigidSpinStructure (o.restrictOpens V)) (x : M) : Prop :=
  ∀ U : Set M, IsOpen U → x ∈ U →
    ∃ (p : OrientedFrameBundle (o.restrictOpens V)) (γ : Path p p)
      (F : Path.Homotopy (γ.map (push (o.restrictOpens_preserves V)
        (contMDiff_subtype_val (n := 1) (U := V))).continuous) (Path.refl _)),
      (∀ st, proj (F st) ∈ U) ∧ q.toFun γ = -1

/-- A map that carries the part into the part carries twisted points to twisted points. -/
theorem IsTwistedAt.map {q : RigidSpinStructure (o.restrictOpens V)}
    {q' : RigidSpinStructure (o'.restrictOpens V')} {f : M → M'} (hf : o.Preserves o' f)
    (hc : ContMDiff I I' 1 f) (hV : ∀ y ∈ V, f y ∈ V')
    {A : Set (OrientedFrameBundle (o.restrictOpens V))} (h : q.IsPullback (opensMap f hV) q' A)
    {x : M} (hx : q.IsTwistedAt x) : q'.IsTwistedAt (f x) := by
  intro U hU hxU
  obtain ⟨p, γ, F, hF, hval⟩ := hx (f ⁻¹' U) (hU.preimage hc.continuous) hxU
  have hpres : (o.restrictOpens V).Preserves (o'.restrictOpens V') (opensMap f hV) :=
    Orientation.Preserves.opensMap hc hV fun y _ => hf y
  let P := push hpres (contMDiff_opensMap hc hV)
  have hval' := fun a => OrientedFrameBundle.push_val_push_opensMap hc hV hf a
  refine ⟨P p, γ.map P.continuous,
    ((F.map (push hf hc)).pathCast (hval' p) (hval' p)).cast
      (Path.ext (funext fun t => (hval' (γ t)).symm))
      (Path.ext (funext fun _ => (hval' p).symm)), fun st => hF st, ?_⟩
  obtain ⟨k, -, hk⟩ := (isPullback_iff hpres (contMDiff_opensMap hc hV)).1 h
  have := congrArg (fun τ : PathTransport _ ℤˣ => τ.toFun γ) hk
  simp only [transport_toFun, PathTransport.gauge_toFun] at this
  rw [hval, Int.units_inv_eq_self, mul_comm (k p), mul_assoc, Int.units_mul_self, mul_one] at this
  exact this.symm

end Manifold.RigidSpinStructure

end
