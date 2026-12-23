/-
Straightening of a submersion between Banach spaces with complemented kernel.
-/
import Canon.Lemmas.FloerAnalysis.SS.LocalChart
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.Complemented
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Straightening of submersions

A map `g` of class `C^r`, `r ≠ 0`, between Banach spaces, whose derivative at `a` is surjective
with complemented kernel `K`, is the first projection in local coordinates of class `C^r`
with values in the product of the target and `K`.

## Main results

* `FloerAnalysis.exists_kerProdEquiv`: the linear case.
* `FloerAnalysis.exists_straightening`: the straightening.
-/

open Set Filter Topology
open scoped ContDiff

namespace FloerAnalysis

variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

/-- A surjective map of Banach spaces with complemented kernel is the first projection after an
isomorphism of its source with the product of its target and its kernel, which fixes the
kernel. -/
theorem exists_kerProdEquiv (L : X →L[ℝ] Z) (hL : L.range = ⊤) (hker : L.ker.ClosedComplemented) :
    ∃ e : X ≃L[ℝ] Z × L.ker, (∀ x, (e x).1 = L x) ∧ ∀ k : L.ker, e (k : X) = (0, k) := by
  obtain ⟨P, hP⟩ := hker
  have hinj : (L.prod P).ker = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun x hx => ?_
    have h2 : P x = 0 := congrArg Prod.snd hx
    have h3 := hP ⟨x, LinearMap.mem_ker.2 (congrArg Prod.fst hx : L x = 0)⟩
    rw [h2] at h3
    exact (congrArg Subtype.val h3).symm
  have hsurj : (L.prod P).range = ⊤ := by
    refine LinearMap.range_eq_top.2 fun p => ?_
    obtain ⟨x, hx⟩ := LinearMap.range_eq_top.1 hL p.1
    have h1 : L (P x : X) = 0 := (P x).2
    have h2 : L (p.2 : X) = 0 := p.2.2
    refine ⟨x - (P x : X) + (p.2 : X), Prod.ext ?_ ?_⟩
    · change L (x - (P x : X) + (p.2 : X)) = p.1
      simp [map_sub, h1, h2]
      exact hx
    · change P (x - (P x : X) + (p.2 : X)) = p.2
      simp [hP]
  refine ⟨ContinuousLinearEquiv.ofBijective (L.prod P) hinj hsurj, fun x => rfl, fun k => ?_⟩
  exact Prod.ext k.2 (hP k)

/-- **Straightening of a submersion.**  Near a point at which the derivative is surjective with
complemented kernel, the map is the first projection in coordinates of class `C^r`; its
derivative is surjective at every point of the chart. -/
theorem exists_straightening {r : WithTop ℕ∞} (hr : r ≠ 0) {U : Set X} (hU : IsOpen U)
    {g : X → Z} (hg : ContDiffOn ℝ r g U) {a : X} (ha : a ∈ U)
    (hsurj : (fderiv ℝ g a).range = ⊤) (hker : (fderiv ℝ g a).ker.ClosedComplemented) :
    ∃ Φ : OpenPartialHomeomorph X (Z × (fderiv ℝ g a).ker),
      a ∈ Φ.source ∧ Φ.source ⊆ U ∧ ContDiffOn ℝ r Φ Φ.source ∧
      ContDiffOn ℝ r Φ.symm Φ.target ∧ (∀ x ∈ Φ.source, (Φ x).1 = g x) ∧ Φ a = (g a, 0) ∧
      ∀ x ∈ Φ.source, Function.Surjective (fderiv ℝ g x) := by
  set L := fderiv ℝ g a with hLdef
  obtain ⟨e, he₁, -⟩ := exists_kerProdEquiv L hsurj hker
  let Q : X →L[ℝ] L.ker := (ContinuousLinearMap.snd ℝ Z L.ker).comp (e : X →L[ℝ] Z × L.ker)
  let Ψ : X → Z × L.ker := fun z => (g z, Q (z - a))
  have hd : ∀ z ∈ U, HasFDerivAt Ψ ((fderiv ℝ g z).prod Q) z := fun z hz =>
    ((hg.contDiffAt (hU.mem_nhds hz)).differentiableAt hr).hasFDerivAt.prodMk
      (by simpa [Function.comp_def] using! Q.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const a))
  have hc : ∀ z ∈ U, ContDiffAt ℝ r Ψ z := fun z hz =>
    (hg.contDiffAt (hU.mem_nhds hz)).prodMk
      (Q.contDiff.contDiffAt.comp z (contDiffAt_id.sub contDiffAt_const))
  have hLQ : (e : X →L[ℝ] Z × L.ker) = L.prod Q :=
    ContinuousLinearMap.ext fun x => Prod.ext (he₁ x) rfl
  have hd₀ : HasFDerivAt Ψ (e : X →L[ℝ] Z × L.ker) a := hLQ ▸ hd a ha
  obtain ⟨Φ, haΦ, hΦU, hΦ, hΦc, hΦs, hinv⟩ :=
    exists_localChart hr hU (fun z hz => (hc z hz).contDiffWithinAt) ha hd₀
  refine ⟨Φ, haΦ, hΦU, hΦc, hΦs, fun x _ => congrArg Prod.fst (hΦ x), ?_, fun x hx y => ?_⟩
  · rw [hΦ]
    change (g a, Q (a - a)) = (g a, 0)
    rw [sub_self, map_zero]
  · obtain ⟨e', he'⟩ := hinv x hx
    obtain ⟨v, hv⟩ := e'.surjective (y, 0)
    refine ⟨v, ?_⟩
    have h : (e' : X →L[ℝ] Z × L.ker) v = ((fderiv ℝ g x).prod Q) v := by
      rw [he'.unique (hd x (hΦU hx))]
    exact (congrArg Prod.fst h).symm.trans (congrArg Prod.fst hv)

end FloerAnalysis
