/-
The local normal form of a map with Fredholm derivative.
-/
import Canon.Lemmas.FloerAnalysis.SS.Straightening
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic

/-!
# Local normal form of Fredholm maps

Let `f` be of class `C^r`, `r ≠ 0`, on an open subset of a Banach space `X`, with values in a
Banach space `Y`, and let its derivative `T` at a point be Fredholm.  In coordinates that
straighten the projection of `f` to the range of `T`, the map reads `(y, k) ↦ (y, h (y, k))` with
values in the range of `T` and a complement of finite dimension, so that everything about critical
points reduces to the family of maps `h (y, ·)` between spaces of finite dimension
(`FloerAnalysis.exists_fredholm_normalForm`).

## Main results

* `FloerAnalysis.exists_fredholm_normalForm`: the normal form and its critical points.
-/

open Set Filter Function Module ContinuousLinearMap
open scoped Topology ContDiff

namespace FloerAnalysis

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- **Normal form of a map with Fredholm derivative.**  Near a point at which the derivative of
`f` is Fredholm there are `C^r` coordinates `(y, k)`, `k` in the kernel, in which `f` is
`(y, k) ↦ (y, h (y, k))`, the value being split along the range and a complement `C` of finite
dimension; the critical points of `f` are those of the maps `h (y, ·)`. -/
theorem exists_fredholm_normalForm {U : Set X} (hU : IsOpen U) {f : X → Y} {r : ℕ∞ω} (hr : r ≠ 0)
    (hf : ContDiffOn ℝ r f U) {a : X} (ha : a ∈ U) {T : X →L[ℝ] Y} (hTf : HasFDerivAt f T a)
    (hT : T.IsFredholm) :
    ∃ (K : Submodule ℝ X) (C : Submodule ℝ Y) (_ : FiniteDimensional ℝ C)
      (σ : Y ≃L[ℝ] T.range × C) (Φ : OpenPartialHomeomorph X (T.range × K))
      (h : T.range × K → C),
      K = T.ker ∧ finrank ℝ C = finrank ℝ (Y ⧸ T.range) ∧ a ∈ Φ.source ∧ Φ.source ⊆ U ∧
      ContDiffOn ℝ r h Φ.target ∧ ContDiffOn ℝ r Φ Φ.source ∧ ContDiffOn ℝ r Φ.symm Φ.target ∧
      (∀ x ∈ Φ.source, σ (f x) = ((Φ x).1, h (Φ x))) ∧
      ∀ x ∈ Φ.source, (Surjective (fderiv ℝ f x) ↔
        Surjective (fderiv ℝ (fun k => h ((Φ x).1, k)) (Φ x).2)) := by
  obtain ⟨p, hp⟩ := hT.closedComplemented_range
  let C : Submodule ℝ Y := p.ker
  have hcompl : IsCompl T.range C := LinearMap.isCompl_of_proj hp
  have : FiniteDimensional ℝ (Y ⧸ T.range) := hT.finite_coker
  have hC : FiniteDimensional ℝ C :=
    LinearEquiv.finiteDimensional (T.range.quotientEquivOfIsCompl C hcompl)
  let q : Y →L[ℝ] C :=
    (ContinuousLinearMap.id ℝ Y - T.range.subtypeL ∘L p).codRestrict C fun y => by
      show p (y - p y) = 0
      rw [map_sub, hp, sub_self]
  have hq : ∀ y, (q y : Y) = y - p y := fun y => rfl
  let σ : Y ≃L[ℝ] T.range × C := ContinuousLinearEquiv.equivOfInverse (p.prod q)
    (T.range.subtypeL.coprod C.subtypeL)
    (fun y => by
      show (p y : Y) + (q y : Y) = y
      rw [hq]
      abel)
    (fun z => by
      obtain ⟨y, c⟩ := z
      have h1 : p ((y : Y) + (c : Y)) = y := by
        rw [map_add, hp, show p c = 0 from c.2, add_zero]
      refine Prod.ext h1 (Subtype.ext ?_)
      show (q ((y : Y) + (c : Y)) : Y) = c
      rw [hq, h1]
      abel)
  have hg : ContDiffOn ℝ r (fun x => p (f x)) U := p.contDiff.comp_contDiffOn hf
  have hga : fderiv ℝ (fun x => p (f x)) a = p ∘L T := (p.hasFDerivAt.comp a hTf).fderiv
  have hK : (fderiv ℝ (fun x => p (f x)) a).ker = T.ker := by
    ext x
    rw [hga]
    show p (T x) = 0 ↔ T x = 0
    rw [hp ⟨T x, x, rfl⟩]
    exact ⟨congrArg Subtype.val, fun h => Subtype.ext h⟩
  have hsurj : (fderiv ℝ (fun x => p (f x)) a).range = ⊤ := by
    rw [hga]
    refine LinearMap.range_eq_top.2 fun y => ?_
    obtain ⟨_, x, rfl⟩ := y
    exact ⟨x, hp ⟨T x, x, rfl⟩⟩
  have : CompleteSpace T.range := hT.isClosed_range.completeSpace_coe
  obtain ⟨K, hKT, Φ, haΦ, hΦU, hΦc, hΦs, hΦ⟩ :
      ∃ K : Submodule ℝ X, K = T.ker ∧ ∃ Φ : OpenPartialHomeomorph X (T.range × K),
        a ∈ Φ.source ∧ Φ.source ⊆ U ∧ ContDiffOn ℝ r Φ Φ.source ∧
        ContDiffOn ℝ r Φ.symm Φ.target ∧ ∀ x ∈ Φ.source, (Φ x).1 = p (f x) := by
    obtain ⟨Φ, h₁, h₂, h₃, h₄, h₅, -, -⟩ :=
      exists_straightening hr hU hg ha hsurj (hK ▸ hT.closedComplemented_ker)
    exact ⟨_, hK, Φ, h₁, h₂, h₃, h₄, h₅⟩
  let h : T.range × K → C := fun z => q (f (Φ.symm z))
  have hh : ContDiffOn ℝ r h Φ.target :=
    q.contDiff.comp_contDiffOn (hf.comp hΦs fun z hz => hΦU (Φ.map_target hz))
  have hnf : ∀ x ∈ Φ.source, σ (f x) = ((Φ x).1, h (Φ x)) := fun x hx => by
    show (p (f x), q (f x)) = _
    simp only [h]
    rw [Φ.left_inv hx, hΦ x hx]
  refine ⟨K, C, hC, σ, Φ, h, hKT, (T.range.quotientEquivOfIsCompl C hcompl).symm.finrank_eq,
    haΦ, hΦU, hh, hΦc, hΦs, hnf, fun x hx => ?_⟩
  set z := Φ x with hz
  have hzt : z ∈ Φ.target := Φ.map_source hx
  have hd : HasFDerivAt h (fderiv ℝ h z) z :=
    ((hh.differentiableOn hr).differentiableAt (Φ.open_target.mem_nhds hzt)).hasFDerivAt
  set D := fderiv ℝ h z with hD
  set G : T.range × K →L[ℝ] T.range × C := (ContinuousLinearMap.fst ℝ _ _).prod D with hG
  have hgG : HasFDerivAt (fun w : T.range × K => (w.1, h w)) G z := hasFDerivAt_fst.prodMk hd
  have hfx : HasFDerivAt f (fderiv ℝ f x) x :=
    ((hf.differentiableOn hr).differentiableAt (hU.mem_nhds (hΦU hx))).hasFDerivAt
  have hσf : HasFDerivAt (fun x => σ (f x)) ((σ : Y →L[ℝ] T.range × C) ∘L fderiv ℝ f x) x :=
    σ.hasFDerivAt.comp x hfx
  have hΦx : HasFDerivAt Φ (fderiv ℝ Φ x) x :=
    ((hΦc.differentiableOn hr).differentiableAt (Φ.open_source.mem_nhds hx)).hasFDerivAt
  have hΦz : HasFDerivAt Φ.symm (fderiv ℝ Φ.symm z) z :=
    ((hΦs.differentiableOn hr).differentiableAt (Φ.open_target.mem_nhds hzt)).hasFDerivAt
  have e1 : (σ : Y →L[ℝ] T.range × C) ∘L fderiv ℝ f x = G ∘L fderiv ℝ Φ x :=
    hσf.unique ((hgG.comp x hΦx).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Φ.open_source.mem_nhds hx) fun w hw => hnf w hw))
  have e2 : G = ((σ : Y →L[ℝ] T.range × C) ∘L fderiv ℝ f x) ∘L fderiv ℝ Φ.symm z := by
    have hσf' : HasFDerivAt (fun x => σ (f x)) ((σ : Y →L[ℝ] T.range × C) ∘L fderiv ℝ f x)
        (Φ.symm z) := by rwa [hz, Φ.left_inv hx]
    refine hgG.unique ((hσf'.comp z hΦz).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Φ.open_target.mem_nhds hzt) fun w hw => ?_))
    show (w.1, h w) = σ (f (Φ.symm w))
    rw [hnf _ (Φ.map_target hw), Φ.right_inv hw]
  have hfib : fderiv ℝ (fun k => h (z.1, k)) z.2 = D ∘L .inr ℝ T.range K := by
    have hd' : HasFDerivAt h D (z.1, z.2) := hd
    exact (hd'.comp z.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)).fderiv
  rw [hfib]
  constructor
  · intro hs c
    obtain ⟨u, hu⟩ := hs (σ.symm (0, c))
    have hGu : G (fderiv ℝ Φ x u) = (0, c) := by
      rw [← ContinuousLinearMap.comp_apply, ← e1]
      show σ (fderiv ℝ f x u) = _
      rw [hu, σ.apply_symm_apply]
    have h1 : (fderiv ℝ Φ x u).1 = 0 := congrArg Prod.fst hGu
    refine ⟨(fderiv ℝ Φ x u).2, ?_⟩
    show D (0, (fderiv ℝ Φ x u).2) = c
    rw [← h1]
    exact congrArg Prod.snd hGu
  · intro hs y
    obtain ⟨w, hw⟩ := hs ((σ y).2 - D ((σ y).1, 0))
    have hw' : D (0, w) = (σ y).2 - D ((σ y).1, 0) := hw
    refine ⟨fderiv ℝ Φ.symm z ((σ y).1, w), σ.injective ?_⟩
    have hGy : G ((σ y).1, w) = σ y := by
      refine Prod.ext rfl ?_
      show D ((σ y).1, w) = (σ y).2
      rw [show (((σ y).1, w) : T.range × K) = ((σ y).1, 0) + (0, w) by simp, map_add, hw']
      abel
    rw [e2] at hGy
    exact hGy

end FloerAnalysis
