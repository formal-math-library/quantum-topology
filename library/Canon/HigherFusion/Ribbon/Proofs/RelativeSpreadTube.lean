/-
Spread tubes around families of framed curves, relative to the face hyperplanes.
-/
import Canon.HigherFusion.Ribbon.Proofs.NormalFunction
import Canon.HigherFusion.Ribbon.Proofs.BoxExtension
import Canon.Lemmas.HigherFusion.Ribbon.SpreadExtension

/-!
# Spread tubes relative to the faces

A family of curves with a continuous normal field, and on each face hyperplane of the parameters
a spread tube around it, compatible on the intersections, lie in a spread tube that restricts to
the given ones exactly.

## Main results

* `HigherFusion.exists_isSpreadTube_relative`
-/

open scoped ContDiff Topology
open Set Filter HigherBord

noncomputable section

namespace HigherFusion

variable {J : Cell} {M : Set (SpacePoint J.dim)}
  {ν : SpacePoint J.dim → (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ}

/-- The face hyperplanes of the parameters form a closed set. -/
theorem isClosed_setOf_exists_eq_zero (l : ℕ) :
    IsClosed {s : ExtSimplex l | ∃ j, s.1 j = 0} := by
  simp only [ofPred_exists]
  exact isClosed_iUnion_of_finite fun j =>
    isClosed_eq ((continuous_apply j).comp' continuous_subtype_val) continuous_const

/-- **Spread tubes relative to the faces.**  A family of curves with a continuous normal field,
with compatible spread tubes on the face hyperplanes whose centres it is and whose derivatives
are aligned with the field along it, is the centre of a spread tube, aligned with the field, which
on every hyperplane is the given one. -/
theorem exists_isSpreadTube_relative (hν : Ribbon.IsNormalField M ν)
    (hM : IsFamily 1 J.I {t : Total 0 3 J.dim | t.2 ∈ M}) (hMt : M ⊆ J.tubeSpace)
    (d : Ribbon.FaceFunctions M ν) (hφ₀ : ∀ j x, x ∉ d.W j → x.2.1 j = 0 → d.φ j x = 0)
    (δ : Fin (J.dim + 1) → SpacePoint J.dim → ℝ)
    (hδ : ∀ j, ContDiffOn ℝ ∞ (fun v => δ j (spaceRetract v))
      (spaceRetract ⁻¹' boxFamily J.I))
    (hδδ : ∀ i j x, x.2.1 i = 0 → x.2.1 j = 0 → δ i x = δ j x)
    (hclosed : ∀ j, ∀ x ∈ boxFamily J.I,
      x ∈ closure {y ∈ d.W j | ‖d.φ j y‖ ≤ Real.exp (δ j y)} →
        x ∈ d.W j ∧ ‖d.φ j x‖ ≤ Real.exp (δ j x))
    (honto : ∀ j, ∀ x ∈ d.W j, ‖d.φ j x‖ ≤ Real.exp (δ j x) → ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ w : Fin 2 → ℝ, ∃ v, sliceDeriv (d.φ j) x v - (t * sliceDeriv (δ j) x v) • d.φ j x = w ∧
        (J.InSlab 2 x → v 2 = 0)) :
    ∃ W φ δ', IsSpreadTube J W φ δ' ∧ (∀ x, x ∈ M ↔ x ∈ W ∧ φ x = 0) ∧
      (∀ x ∈ M, AreAligned (sliceDeriv φ x) (ν x)) ∧
      ∀ j x, x.2.1 j = 0 → (x ∈ W ↔ x ∈ d.W j) ∧ φ x = d.φ j x ∧ δ' x = δ j x := by
  classical
  obtain ⟨O, φ, hO, hOt, hMO, hφ, hzero, hal, hsub, hface⟩ := d.exists_normalFunction hν hM hMt
  obtain ⟨D, hD, hDδ⟩ := exists_boxExtension δ hδ fun i j x _ => hδδ i j x
  let δ₀ : SpacePoint J.dim → ℝ := fun x => if x ∈ boxFamily J.I then D x else
    if h : ∃ j, x.2.1 j = 0 then δ h.choose x else 0
  have hδ₀ : ∀ j x, x.2.1 j = 0 → δ₀ x = δ j x := fun j x hj => by
    have he : ∃ j, x.2.1 j = 0 := ⟨j, hj⟩
    by_cases hx : x ∈ boxFamily J.I
    · simp only [δ₀, if_pos hx, hDδ j x hx hj]
    · simp only [δ₀, if_neg hx, dif_pos he, hδδ _ j x he.choose_spec hj]
  have hδ₀s : ContDiffOn ℝ ∞ (fun v => δ₀ (spaceRetract v))
      (spaceRetract ⁻¹' boxFamily J.I) :=
    hD.congr fun v hv => if_pos (show spaceRetract v ∈ boxFamily J.I from hv)
  have hWj : ∀ j x, x.2.1 j = 0 → (x ∈ O ↔ x ∈ d.W j) := fun j x hj =>
    ⟨fun h => (hface j).1.subset ⟨h, hj⟩, fun h => ((hface j).1.symm.subset h).1⟩
  have hφj : ∀ j x, x.2.1 j = 0 → x ∈ O → φ x = d.φ j x := fun j x hj hx =>
    (hface j).2 ((hWj j x hj).1 hx)
  have hsl : ∀ j x, x.2.1 j = 0 → x ∈ O → sliceDeriv φ x = sliceDeriv (d.φ j) x ∧
      sliceDeriv δ₀ x = sliceDeriv (δ j) x := fun j x hj hx => by
    refine ⟨Filter.EventuallyEq.fderiv_eq ?_, Filter.EventuallyEq.fderiv_eq
      (Eventually.of_forall fun y => hδ₀ j (y, x.2) hj)⟩
    filter_upwards [(hO.preimage (continuous_id.prodMk continuous_const)).mem_nhds
      (show x.1 ∈ (fun y => (y, x.2)) ⁻¹' O from hx)] with y hy
    exact hφj j (y, x.2) hj hy
  obtain ⟨W, δ', hW, hWO, hMW, hWS, hW0, hδ'⟩ := exists_isSpreadTube_extension
    (isClosed_setOf_exists_eq_zero J.dim) hO hOt hMO hφ hδ₀s
    (fun x hx hcl => hM.mem_of_mem_closure (x := ((0 : Fin 0 → ℝ), x))
      ((isClosed_closure.preimage (by fun_prop : Continuous fun y : SpacePoint J.dim =>
        ((0 : Fin 0 → ℝ), y))).closure_subset_iff.2 (fun y hy => subset_closure hy) hcl) hx)
    (fun x hx => (hzero x (hMO hx)).2 hx)
    (fun x hx => Filter.eventually_of_mem (hO.mem_nhds (hMO hx)) fun y hy => (hzero y hy).1)
    (fun x hx w => by
      by_cases hs : J.InSlab 2 x
      · obtain ⟨v, hv, hv'⟩ := (hsub x hx).2 hs w
        exact ⟨v, hv', fun _ => hv⟩
      · obtain ⟨v, hv⟩ := (hsub x hx).1 w
        exact ⟨v, hv, fun h => absurd h hs⟩)
    (fun x hx hcl => by
      have hU : {y | y ∈ O ∧ y.2 ∈ {s : ExtSimplex J.dim | ∃ j, s.1 j = 0} ∧
          ‖φ y‖ ≤ Real.exp (δ₀ y)} ⊆
          ⋃ j, {y ∈ d.W j | ‖d.φ j y‖ ≤ Real.exp (δ j y)} := fun y hy => by
        obtain ⟨hyO, ⟨j, hj⟩, hle⟩ := hy
        rw [hφj j y hj hyO, hδ₀ j y hj] at hle
        exact mem_iUnion.2 ⟨j, (hWj j y hj).1 hyO, hle⟩
      have := closure_mono hU hcl
      rw [closure_iUnion_of_finite] at this
      obtain ⟨j, hj⟩ := mem_iUnion.1 this
      obtain ⟨hxW, hle⟩ := hclosed j x hx hj
      obtain ⟨hxO, hxj⟩ := (hface j).1.symm.subset hxW
      exact ⟨hxO, by rwa [hφj j x hxj hxO, hδ₀ j x hxj]⟩)
    (fun x hx _ h0 => (hzero x hx).1 h0)
    (fun x hx hS hle t ht w => by
      obtain ⟨j, hj⟩ := hS
      obtain ⟨h1, h2⟩ := hsl j x hj hx
      rw [hφj j x hj hx, hδ₀ j x hj] at hle
      rw [h1, h2, hφj j x hj hx]
      exact honto j x ((hWj j x hj).1 hx) hle t ht w)
  have hsl' : ∀ x ∈ W, sliceDeriv (W.indicator φ) x = sliceDeriv φ x := fun x hx => by
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [(hW.isOpen.preimage (continuous_id.prodMk continuous_const)).mem_nhds
      (show x.1 ∈ (fun y => (y, x.2)) ⁻¹' W from hx)] with y hy
    exact indicator_of_mem (s := W) (a := (y, x.2)) hy φ
  refine ⟨W, W.indicator φ, δ', hW, fun x => ⟨fun hx => ⟨hMW hx, ?_⟩, fun ⟨hx, h0⟩ => ?_⟩,
    fun x hx => (hsl' x (hMW hx)).symm ▸ hal x hx, fun j x hj => ?_⟩
  · rw [indicator_of_mem (hMW hx)]
    exact (hzero x (hMO hx)).2 hx
  · rw [indicator_of_mem hx] at h0
    exact hW0 x hx h0
  · have hS : x.2 ∈ {s : ExtSimplex J.dim | ∃ j, s.1 j = 0} := ⟨j, hj⟩
    refine ⟨⟨fun h => (hWj j x hj).1 (hWO h), fun h => hWS x ((hWj j x hj).2 h) hS⟩, ?_,
      (hδ' x hS).trans (hδ₀ j x hj)⟩
    by_cases hx : x ∈ W
    · rw [indicator_of_mem hx]
      exact hφj j x hj (hWO hx)
    · rw [indicator_of_notMem hx,
        hφ₀ j x (fun h => hx (hWS x ((hWj j x hj).2 h) hS)) hj]

end HigherFusion
