import Canon.Lemmas.ComplementaryLemmas.ClosedSubmanifold.Family
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Smooth families of submanifolds under smooth families of open embeddings

Let `c (s, ·)`, with `s` in a normed space `P`, be a smooth family of injective maps from `ℝ^B` to
itself such that the points `(s, c (s, x))` form an open set, on which the inverse maps are smooth.
The preimages under these maps of the fibres of a smooth family of submanifolds of `ℝ^B` are again a
smooth family of submanifolds.
-/

open CoordinateSpace Set Filter
open scoped ContDiff Topology

namespace ComplementaryLemmas.ClosedSubmanifold

variable {B : Type*} {d : ℕ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A smooth family, with parameters in `P`, of open embeddings of `ℝ^B` into itself: smooth
injective maps `c (s, ·)` such that the points `(s, c (s, x))` form an open subset of `P × ℝ^B`, on
which the inverse map is smooth. -/
structure OpenEmbeddingFamily (P B : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [Fintype B] where
  /-- The embeddings. -/
  toFun : P × (B → ℝ) → B → ℝ
  /-- The inverse maps. -/
  inv : P × (B → ℝ) → B → ℝ
  /-- The set of the points `(s, c (s, x))`. -/
  range : Set (P × (B → ℝ))
  contDiff : ContDiff ℝ ∞ toFun
  isOpen_range : IsOpen range
  mem_range : ∀ z, (z.1, toFun z) ∈ range
  contDiffOn_inv : ContDiffOn ℝ ∞ inv range
  left_inv : ∀ z, inv (z.1, toFun z) = z.2
  right_inv : ∀ z ∈ range, toFun (z.1, inv z) = z.2

/-- For a map into `ℝ^B` that is differentiable at a point, the vector of the partial derivatives
of the coordinates is the value of the derivative on a vector of the standard basis. -/
theorem partialDeriv_eq_fderiv {f : (Fin d → ℝ) → B → ℝ} {v : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f v) (i : Fin d) :
    partialDeriv f i v = fderiv ℝ f v (Pi.single i 1) := by
  funext b
  simp only [partialDeriv, (hasFDerivAt_pi'.1 hf.hasFDerivAt b).fderiv]
  rfl

/-- The preimages of a smooth family of submanifolds under a smooth family of open embeddings are a
smooth family of submanifolds. -/
theorem IsFamilyAt.preimage [Fintype B] (c : OpenEmbeddingFamily P B) {T : Set (P × (B → ℝ))}
    {z : P × (B → ℝ)} (h : IsFamilyAt d T (z.1, c.toFun z)) :
    IsFamilyAt d {z | (z.1, c.toFun z) ∈ T} z := by
  obtain ⟨e, hq⟩ := h
  have hc : Continuous fun z : P × (B → ℝ) => (z.1, c.toFun z) :=
    continuous_fst.prodMk c.contDiff.continuous
  have hF : ContDiffOn ℝ ∞ (fun w : P × (Fin d → ℝ) => (w.1, e.F w)) e.source :=
    contDiffOn_fst.prodMk (contDiffOn_pi.2 e.smoothOn)
  have hS : IsOpen (e.source ∩ (fun w => (w.1, e.F w)) ⁻¹' c.range) :=
    hF.continuousOn.isOpen_inter_preimage e.isOpen_source c.isOpen_range
  have hk : ContDiffOn ℝ ∞ (fun w : P × (Fin d → ℝ) => c.inv (w.1, e.F w))
      (e.source ∩ (fun w => (w.1, e.F w)) ⁻¹' c.range) :=
    c.contDiffOn_inv.comp (hF.mono inter_subset_left) fun w hw => hw.2
  refine ⟨{
    source := e.source ∩ (fun w => (w.1, e.F w)) ⁻¹' c.range
    target := (fun z => (z.1, c.toFun z)) ⁻¹' e.target
    F := fun w => c.inv (w.1, e.F w)
    G := fun z => e.G (z.1, c.toFun z)
    isOpen_source := hS
    isOpen_target := e.isOpen_target.preimage hc
    smoothOn := contDiffOn_pi.1 hk
    linearIndependent := fun w hw => ?_
    map_source := fun w hw => ?_
    left_inv := fun w hw => ?_
    continuousOn := e.continuousOn.comp hc.continuousOn fun z hz => hz
    map_target := fun z hz => ⟨e.map_target _ hz, ?_⟩
    right_inv := fun z hz => ?_ }, hq⟩
  · have hs : ContDiff ℝ ∞ fun v : Fin d → ℝ => (w.1, v) := contDiff_const.prodMk contDiff_id
    have hd : DifferentiableAt ℝ (fun v : Fin d → ℝ => c.inv (w.1, e.F (w.1, v))) w.2 :=
      (ContDiffAt.comp (f := fun v => (w.1, v)) w.2 (hk.contDiffAt (hS.mem_nhds hw))
        hs.contDiffAt).differentiableAt (by simp)
    have hd' : DifferentiableAt ℝ (fun v : Fin d → ℝ => e.F (w.1, v)) w.2 :=
      (ContDiffAt.comp (f := fun v => (w.1, v)) w.2 ((contDiffOn_pi.2 e.smoothOn).contDiffAt
        (e.isOpen_source.mem_nhds hw.1)) hs.contDiffAt).differentiableAt (by simp)
    have hdc : DifferentiableAt ℝ (fun x : B → ℝ => c.toFun (w.1, x)) (c.inv (w.1, e.F w)) :=
      (c.contDiff.comp (contDiff_const.prodMk contDiff_id)).contDiffAt.differentiableAt (by simp)
    have hcomp : (fun v : Fin d → ℝ => e.F (w.1, v)) =ᶠ[𝓝 w.2]
        (fun x : B → ℝ => c.toFun (w.1, x)) ∘ fun v : Fin d → ℝ => c.inv (w.1, e.F (w.1, v)) := by
      filter_upwards [(hS.preimage hs.continuous).eventually_mem hw] with v hv
      exact (c.right_inv _ hv.2).symm
    have hli : LinearIndependent ℝ (fderiv ℝ (fun x : B → ℝ => c.toFun (w.1, x))
        (c.inv (w.1, e.F w)) ∘ fun i =>
          partialDeriv (fun v => c.inv (w.1, e.F (w.1, v))) i w.2) := by
      convert e.linearIndependent w hw.1 using 1
      funext i
      rw [partialDeriv_eq_fderiv hd', hcomp.fderiv_eq, fderiv_comp w.2 hdc hd,
        Function.comp_apply, partialDeriv_eq_fderiv hd]
      rfl
    exact LinearIndependent.of_comp (fderiv ℝ (fun x : B → ℝ => c.toFun (w.1, x))
      (c.inv (w.1, e.F w))).toLinearMap hli
  · show (w.1, c.toFun (w.1, c.inv (w.1, e.F w))) ∈ T ∩ e.target
    rw [c.right_inv _ hw.2]
    exact e.map_source w hw.1
  · show e.G (w.1, c.toFun (w.1, c.inv (w.1, e.F w))) = w.2
    rw [c.right_inv _ hw.2]
    exact e.left_inv w hw.1
  · show (z.1, e.F (z.1, e.G (z.1, c.toFun z))) ∈ c.range
    rw [e.right_inv _ hz]
    exact c.mem_range z
  · show c.inv (z.1, e.F (z.1, e.G (z.1, c.toFun z))) = z.2
    rw [e.right_inv _ hz]
    exact c.left_inv z

end ComplementaryLemmas.ClosedSubmanifold
