/-
The homology of a link with a component that bounds a disc, modulo the dot on it.
-/
import Canon.Bridge.Proofs.Lasagna.Twist.Ignores
import Canon.Lasagna.SphereProduct.Proofs.CapCup.FiniteDimension
import Canon.Lemmas.FurtherNotions.Models.Discs.DotKernel

/-!
# A component that bounds a disc

The neck of the cylinder over a component that bounds a disc is cut: the identity is the map of
the component that dies and is born again, dotted before or after.  The first of these passes
through the homology of the other components and the second one lies in the image of the dot on
the component.  So the homology modulo the dot is no bigger than that of the other components.

## Main result

* `StatementNotions.finrank_quotient_le_of_ball`: the bound.
-/

open scoped Manifold ContDiff Topology DirectSum
open Set Metric Function Module
open Lasagna
open Lasagna.LevelSheet (Slice)
open Lasagna.Saddle (coneChart)

noncomputable section

namespace StatementNotions

attribute [local instance] optionOrder

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere. -/
private abbrev S3 : Type := sphere (0 : E4) 1

variable {q : Slice → S3} {σ : ℝ} {K rest : SphereLink} {k : Type} [Field k] [CharZero k]
  {A : Theory.{0} k 2} {x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)}

/-- **The homology modulo the dot** on a component that bounds a disc in a chart is no bigger than
that of the other components, if the ball of the neck keeps the orientation. -/
theorem finrank_quotient_le_of_ball (hA : A.IsKhRTwo) (hx : A.IsDot x)
    (hq : ContMDiff 𝓘(ℝ, Slice) (𝓡 3) ∞ q) (hinj : Injective q)
    (himm : ∀ p, Injective (mfderiv 𝓘(ℝ, Slice) (𝓡 3) q p)) (hσ : σ * σ = 1)
    {b : Ball (Manifold.Orientation.euclidean 4)} (hb : b.toFun = coneChart q ∘ discCoord σ)
    (hK : K.IsPlanarLevel q univ fun w => σ * (w.re ^ 2 + w.im ^ 2 - 9 / 25))
    (hrest : ∀ p ∈ rest.carrier, p ∉ range q)
    (hoff : ∀ v : TangentBundle (𝓡 3) S3, v.proj ∉ range q →
      (v ∈ K.tangents ↔ v ∈ rest.tangents) ∧ (v ∈ K.framing ↔ v ∈ rest.framing))
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {C : Diagram (fun _ : Unit => K) K}
    (hbC : ∀ p ∈ closedBall (0 : E4) 1, (C.ball ()).toFun p = s • p)
    (hcC : C.surface.carrier = K.cone s)
    {F : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K) K} (hF : C.IsDottedOn F)
    {w₀ : ℂ} (hw₀ : w₀.re ^ 2 + w₀.im ^ 2 = 9 / 25)
    (h0 : ∃ t : ℝ, 0 < t ∧ (F.ball none).toFun 0 = t • (q (w₀, 0) : E4)) :
    finrank k ((⨁ p, A.space K p) ⧸ LinearMap.range (A.dotMap F x)) ≤
      finrank k (⨁ p, A.space rest p) := by
  obtain ⟨f, g, hfg, -⟩ := exists_neckCut_of_ball hA.hasUnlinkValues hx (hA.ignoresFraming K)
    (hA.ignoresFraming rest) hq hinj himm hσ hb hK hrest hoff hs hbC hcC hF hw₀ h0
  have := hA.finiteDimensional_space rest
  refine LinearMap.finrank_le_finrank_of_surjective
    (f := (LinearMap.range (A.dotMap F x)).mkQ ∘ₗ f) fun v => ?_
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ v
  refine ⟨g (A.dotMap F x v), ?_⟩
  rw [LinearMap.comp_apply, eq_comm, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  exact ⟨f (g v), by rw [eq_sub_iff_add_eq, hfg]⟩

end StatementNotions

end
