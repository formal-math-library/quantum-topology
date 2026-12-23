/-
Isotopies of the chart domains of an atlas of star charts pushed to the manifold.
-/
import Canon.Bridge.Proofs.Clasper.Polar.Support
import Canon.Lemmas.Clasper.EdgeTree
import Canon.Lemmas.Clasper.TreeSurgery.SupportedIsotopy
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.SupportedDiffeomorph

/-!
# Isotopies of chart domains pushed through an atlas

The images of the support regions `Clasper.Polar.supportRegion` of the chart domains of an atlas of
star charts are disjoint and miss the set which the atlas avoids, and each chart is injective on
its support region.  So isotopies supported there give one isotopy of the manifold which reads in
each chart as the given one.

## Main results

* `Clasper.IsAtlas.eq_of_mem_supportRegion`: injectivity on the support regions.
* `Clasper.IsAtlas.notMem_of_mem_supportRegion`: they miss the set avoided by the atlas.
* `Clasper.IsAtlas.exists_pushed`: the isotopy of the manifold.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Clasper.IsAtlas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}
  {nl nd nn ne : ℕ} {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
  {edge : Fin ne → Set M} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {twist : Fin ne → Bool} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

open Polar (supportRegion)

/-- Points of two support regions have the same image only if they are the same point of the same
chart. -/
theorem eq_of_mem_supportRegion (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    {c c' : Fin nl ⊕ Fin nd ⊕ Fin nn} {p p' : ℝ × ℂ}
    (hp : p ∈ supportRegion (chartDomain c)) (hp' : p' ∈ supportRegion (chartDomain c'))
    (he : χ c p = χ c' p') : c = c' ∧ p = p' := by
  rcases (h.2.2.2.2.2.2.1 c c' p p' hp.1.1.1 hp'.1.1.1).1 he with
    h0 | ⟨x, y, -, -, -, -, q, hq, rfl, rfl⟩
  · exact h0
  exfalso
  set b := twist (ends x).1
  rcases le_or_gt (13 / 5) q.2.re with hre | hre
  · obtain ⟨t, w, hw, rfl⟩ := Polar.exists_eq_stdTube_of_mem_supportRegion hp hq hre
    exact Polar.slotRot_stdFlip_stdTube_notMem_supportRegion _ _ t hw.le hp'
  · have hq' := stdOverlap_stdFlip_mem b hq
    have hre' : 13 / 5 ≤ (stdFlip b q).2.re := by
      cases b <;> simp [stdFlip] <;> linarith
    obtain ⟨t, w, hw, hqt⟩ := Polar.exists_eq_stdTube_of_mem_supportRegion hp' hq' hre'
    rw [← stdFlip_stdFlip b q, hqt] at hp
    exact Polar.slotRot_stdFlip_stdTube_notMem_supportRegion _ _ t hw.le hp

/-- The images of the support regions miss the set which the atlas avoids. -/
theorem notMem_of_mem_supportRegion (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    {c : Fin nl ⊕ Fin nd ⊕ Fin nn} {p : ℝ × ℂ} (hp : p ∈ supportRegion (chartDomain c)) :
    χ c p ∉ γ := by
  rcases c with l | d | v
  · exact h.2.2.2.2.2.2.2.1 l p hp.1.1.1
  · obtain ⟨F, hF, hγ⟩ := h.2.2.2.2.2.2.2.2.2 d
    exact fun hg => (hF _ ((hγ p hp.1.1.1).1 hg)).not_gt hp.1.1.2
  · exact h.2.2.2.2.2.2.2.2.1 v p hp.1.1.1

/-- A star chart preserves orientation on its domain, and so has bijective differentials. -/
theorem bijective_mfderiv (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (c : Fin nl ⊕ Fin nd ⊕ Fin nn) {p : ℝ × ℂ} (hp : p ∈ chartDomain c) :
    Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) I (χ c) p) := by
  obtain ⟨A, hA, -⟩ := (h.2.1 c p hp).2
  have e : ⇑(mfderiv 𝓘(ℝ, ℝ × ℂ) I (χ c) p) = A := funext fun v => (hA v).symm
  exact e ▸ A.bijective

/-- An isotopy of one chart domain supported in its support region, pushed to the manifold. -/
theorem exists_pushed_one [T2Space M] [CompleteSpace E] [IsManifold I ∞ M]
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (c : Fin nl ⊕ Fin nd ⊕ Fin nn) (ψ : SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ))
    (hψ : ψ.support ⊆ supportRegion (chartDomain c))
    (hor : ∀ o' : Manifold.Orientation 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ), o'.Preserves o' (ψ.diffeo 1)) :
    ∃ Ψ : SupportedIsotopy I M, Ψ.support = χ c '' ψ.support ∧ o.Preserves o (Ψ.diffeo 1) ∧
      ∀ p ∈ supportRegion (chartDomain c), Ψ.toFun 1 (χ c p) = χ c (ψ.toFun 1 p) := by
  set O := supportRegion (chartDomain c)
  have hO : IsOpen O := Polar.isOpen_supportRegion (isOpen_chartDomain c)
  have hOD : O ⊆ chartDomain c := fun p hp => hp.1.1.1
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) I ∞ (χ c) O := (h.1 c).mono hOD
  obtain ⟨Ψ, hsupp, happ, -⟩ := ψ.exists_push hO
    (fun p _ => BoundarylessManifold.isInteriorPoint) hsm
    (fun p hp q hq he => (h.eq_of_mem_supportRegion hp hq he).2)
    (fun p hp => h.bijective_mfderiv c (hOD hp)) hψ
  refine ⟨Ψ, hsupp, fun x => ?_, happ 1⟩
  by_cases hx : x ∈ χ c '' O
  · obtain ⟨p, hp, rfl⟩ := hx
    have hψp : ψ.toFun 1 p ∈ O := by
      by_cases hs : p ∈ ψ.support
      · exact hψ (ψ.mapsTo_support 1 hs)
      · rwa [ψ.fixed 1 p hs]
    have hd : ∀ q ∈ O, MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) I (χ c) q := fun q hq =>
      (hsm.contMDiffAt (hO.mem_nhds hq)).mdifferentiableAt (by simp)
    have hd' : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (ψ.diffeo 1) p :=
      (ψ.diffeo 1).mdifferentiable (by simp) p
    refine Manifold.Orientation.PreservesAt.of_comp_right (h.2.1 c p (hOD hp)).2 ?_
      ((Ψ.diffeo 1).mdifferentiable (by simp) _) (hd p hp)
    refine (Manifold.Orientation.PreservesAt.comp (h.2.1 c _ (hOD hψp)).2 (hor _ p)
      (hd _ hψp) hd').congr_of_eventuallyEq ?_
    filter_upwards [hO.mem_nhds hp] with q hq
    exact (happ 1 q hq).symm
  · have hx' : x ∉ Ψ.support := fun hs => hx (image_mono hψ (hsupp ▸ hs))
    exact o.preservesAt_of_eventuallyEq_id (Filter.eventually_of_mem
      (Ψ.isCompact_support.isClosed.isOpen_compl.mem_nhds hx') fun y hy => Ψ.fixed 1 y hy)

/-- Isotopies of the chart domains supported in the support regions give an isotopy of the
manifold which reads as them in the charts. -/
theorem exists_pushed [T2Space M] [CompleteSpace E] [IsManifold I ∞ M]
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (ψ : Fin nl ⊕ Fin nd ⊕ Fin nn → SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ))
    (hψ : ∀ c, (ψ c).support ⊆ supportRegion (chartDomain c))
    (hor : ∀ c, ∀ o' : Manifold.Orientation 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ),
      o'.Preserves o' ((ψ c).diffeo 1)) :
    ∃ Ψ : SupportedIsotopy I M, Ψ.support ⊆ ⋃ c, χ c '' (ψ c).support ∧
      o.Preserves o (Ψ.diffeo 1) ∧
      ∀ c, ∀ p ∈ supportRegion (chartDomain c), Ψ.toFun 1 (χ c p) = χ c ((ψ c).toFun 1 p) := by
  classical
  suffices H : ∀ s : Finset (Fin nl ⊕ Fin nd ⊕ Fin nn), ∃ Ψ : SupportedIsotopy I M,
      Ψ.support ⊆ (⋃ c ∈ s, χ c '' (ψ c).support) ∧ o.Preserves o (Ψ.diffeo 1) ∧
      ∀ c, ∀ p ∈ supportRegion (chartDomain c),
        Ψ.toFun 1 (χ c p) = χ c (if c ∈ s then (ψ c).toFun 1 p else p) by
    obtain ⟨Ψ, h1, h2, h3⟩ := H Finset.univ
    exact ⟨Ψ, by simpa using h1, h2, fun c p hp => by simpa using h3 c p hp⟩
  intro s
  induction s using Finset.induction with
  | empty =>
    exact ⟨SupportedIsotopy.refl, fun _ hx => hx.elim, fun x => o.preservesAt_id x,
      fun c p _ => by simp [SupportedIsotopy.refl]⟩
  | insert b s hb ih =>
    obtain ⟨Ψ, h1, h2, h3⟩ := ih
    obtain ⟨Φ, hΦ, hΦor, hΦapp⟩ := h.exists_pushed_one b (ψ b) (hψ b) (hor b)
    refine ⟨Ψ.trans Φ, ?_, fun x => ?_, fun c p hp => ?_⟩
    · rw [SupportedIsotopy.trans_support, hΦ, Finset.set_biUnion_insert]
      exact union_subset (h1.trans subset_union_right) subset_union_left
    · refine (Manifold.Orientation.PreservesAt.comp (hΦor (Ψ.toFun 1 x)) (h2 x)
        ((Φ.diffeo 1).mdifferentiable (by simp) _)
        ((Ψ.diffeo 1).mdifferentiable (by simp) _)).congr_of_eventuallyEq ?_
      exact Filter.Eventually.of_forall fun y => by simp
    · rw [SupportedIsotopy.trans_toFun, h3 c p hp]
      have hq : (if c ∈ s then (ψ c).toFun 1 p else p) ∈ supportRegion (chartDomain c) := by
        split
        · by_cases hs : p ∈ (ψ c).support
          · exact hψ c ((ψ c).mapsTo_support 1 hs)
          · rwa [(ψ c).fixed 1 p hs]
        · exact hp
      by_cases hcb : c = b
      · subst hcb
        simp only [if_neg hb, Finset.mem_insert, true_or, if_true]
        exact hΦapp p hp
      · have : (c ∈ insert b s) ↔ c ∈ s := by simp [hcb]
        simp only [this]
        refine Φ.fixed 1 _ fun hx => ?_
        rw [hΦ] at hx
        obtain ⟨q, hqs, he⟩ := hx
        exact hcb (h.eq_of_mem_supportRegion (hψ b hqs) hq he).1.symm

end Clasper.IsAtlas
