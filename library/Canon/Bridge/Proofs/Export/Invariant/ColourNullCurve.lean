/-
The colour `r - 1` skein of an interior curve of any surface vanishes in every embedding into space.
-/
import Canon.Bridge.Proofs.Export.Skein.SpaceThreading
import Canon.Lemmas.QuantumRep.CableRadical
import Canon.Other.Proofs.Lemmas.Skein.Slide.RoundVanishing
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# The colour `r - 1` of an interior curve, in every embedding into space

The powers of a curve are the cables of one vertical band.  An embedding into space beside a
link carries the polynomial in the curve to a threading of the union of two families of bands, in
which one band has the colour `r - 1`; such threaded brackets are zero at a `4r`-th root of
unity.  The surface may have a boundary and any model with corners.

## Main results

* `Export.threadFamily_colour_eq_zero`: threadings in space with the colour `r - 1` on a band.
* `Export.unionRight_aeval_curveClass_range_eq_zero`: the curve.
-/

open Set Function Polynomial
open scoped Manifold ContDiff

noncomputable section

namespace Export

variable {R : Type*} [CommRing R] {A : Rˣ}

/-- At a `4r`-th root of unity a threading of bands of space with `S_{r-1}` on some band is
zero. -/
theorem threadFamily_colour_eq_zero
    (hreg : ∀ x : R, (((A ^ (2 : ℤ) : Rˣ) : R) - ((A ^ (-2 : ℤ) : Rˣ) : R)) * x = 0 → x = 0)
    {r : ℕ} (hr : 1 ≤ r) (hA : A ^ (4 * r) = 1) (hrr : ∀ x : R, (r : R) * x = 0 → x = 0)
    {n : ℕ} {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hb : Skein.IsBandFamily (𝓡 3) b)
    (P : Fin n → R[X]) (i : Fin n) (hP : P i = Chebyshev.S R ((r : ℤ) - 1)) :
    Skein.threadFamily (Manifold.Orientation.euclidean 3) A P b = 0 := by
  refine (Skein.SkeinModule.bracketEquiv A).injective ?_
  rw [bracketEquiv_threadFamily A hb, map_zero]
  exact (Canon.Skein.SpaceBracket.spaceBracket_threadEach A (Canon.bandCoreLink hb) P).symm.trans
    (Canon.Skein.SpaceBracket.spaceBracket_threadEach_colour_eq_zero hreg hr hA hrr
      (Canon.bandCoreLink hb) i P hP)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {o : Manifold.Orientation I F}

/-- At a `4r`-th root of unity `S_{r-1}` of an interior simple closed curve vanishes in every
embedding of the thickened surface into space, beside every framed link outside it. -/
theorem unionRight_aeval_curveClass_range_eq_zero
    (hreg : ∀ x : R, (((A ^ (2 : ℤ) : Rˣ) : R) - ((A ^ (-2 : ℤ) : Rˣ) : R)) * x = 0 → x = 0)
    {r : ℕ} (hr : 1 ≤ r) (hA : A ^ (4 * r) = 1) (hrr : ∀ x : R, (r : R) * x = 0 → x = 0)
    {γ : ℝ → F} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (hγp : Periodic γ 1)
    (himm : ∀ t, mfderiv 𝓘(ℝ, ℝ) I γ t ≠ 0) (hinj : ∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k)
    (hint : ∀ t, I.IsInteriorPoint (γ t))
    {j : F × ℝ → EuclideanSpace ℝ (Fin 3)} (hj : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ j)
    (hji : Injective j)
    (ho : (Skein.thickenedOrientation o).Preserves (Manifold.Orientation.euclidean 3) j)
    (L' : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (hL' : Disjoint (range j) (L' : Set (EuclideanSpace ℝ (Fin 3)))) :
    Skein.SkeinModule.unionRight (Skein.thickenedOrientation o)
      (Manifold.Orientation.euclidean 3) R A j L'
      (aeval (Skein.curveClass o R A (range γ) : Skein.SkeinAlgebra o R A)
        (Chebyshev.S R ((r : ℤ) - 1))) = 0 := by
  cases subsingleton_or_nontrivial R
  · have := Module.subsingleton R
      (Skein.SkeinModule (Manifold.Orientation.euclidean 3) R A)
    exact Subsingleton.elim _ _
  set S := Chebyshev.S R ((r : ℤ) - 1) with hS
  obtain ⟨m, c, hc, hL'c⟩ := L'.exists_bands
  have hL'c : (L' : Set (EuclideanSpace ℝ (Fin 3))) = Skein.bandSet c := hL'c
  set b : Fin 1 → ℝ × ℝ → F × ℝ := fun _ => Skein.verticalBand γ (fun _ => 0) 1
  have hb : Skein.IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b :=
    (Skein.isBandFamily_verticalBand_standard hγ hγp himm hinj hint).1
  set B : Fin (1 + m) → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
    Fin.append (fun i p => j (b i p)) c with hBdef
  have hB : Skein.IsBandFamily (𝓡 3) B := (hb.comp_append hj hji ho hc (hL'c ▸ hL')).1
  have hterm : ∀ k : ℕ, Skein.SkeinModule.unionRight (Skein.thickenedOrientation o)
      (Manifold.Orientation.euclidean 3) R A j L'
      ((Skein.curveClass o R A (range γ) : Skein.SkeinAlgebra o R A) ^ k) =
      Skein.SkeinModule.mk _ R A
        (Skein.cable (𝓡 3) B (Fin.append (fun _ : Fin 1 => k) fun _ => 1)) := fun k => by
    rw [← Skein.mk_cable_verticalBand_eq_pow o R A hγ hγp himm hinj hint k,
      Skein.SkeinModule.unionRight_mk hj hji ho hL']
    refine congrArg _ (Skein.FramedLink.ext ?_)
    rw [Skein.FramedLink.coe_map_union hj hji ho _ hL',
      Skein.coe_cable_eq_bandSet_cableBands hb, Skein.coe_cable_eq_bandSet_cableBands hB,
      hBdef, Skein.bandSet_cableBands_append, Skein.bandSet_cableBands_comp j b]
    rw [funext fun i => Fin.append_left (fun _ : Fin 1 => k) (fun _ : Fin m => 1) i,
      funext fun i => Fin.append_right (fun _ : Fin 1 => k) (fun _ : Fin m => 1) i]
    rw [← Skein.coe_cable_eq_bandSet_cableBands hc (fun _ => 1), Skein.coe_cable_one hc, hL'c]
  rw [aeval_eq_sum_range]
  refine ((map_sum _ _ _).trans (Finset.sum_congr rfl fun k _ =>
    (LinearMap.map_smul _ _ _).trans (congrArg _ (hterm k)))).trans (Eq.trans ?_ (threadFamily_colour_eq_zero hreg hr hA hrr hB
    (Fin.append (fun _ : Fin 1 => S) fun _ => X) (Fin.castAdd m 0) (Fin.append_left _ _ 0)))
  rw [Skein.threadFamily, ← Finset.sum_filter_of_ne (p := fun k => k ∈ S.support) fun k _ h =>
    mem_support_iff.2 fun h0 => h (by rw [h0, zero_smul])]
  refine Finset.sum_bij (fun k _ => Fin.append (fun _ : Fin 1 => k) fun _ => 1)
    (fun k hk => ?_) (fun k _ k' _ h => ?_) (fun κ hκ => ?_) fun k _ => ?_
  · refine Fintype.mem_piFinset.2 fun i => ?_
    induction i using Fin.addCases with
    | left i => simpa using (Finset.mem_filter.1 hk).2
    | right i => simp [support_X]
  · simpa using congrFun h (Fin.castAdd m 0)
  · rw [Fintype.mem_piFinset] at hκ
    have h0 := hκ (Fin.castAdd m 0)
    rw [Fin.append_left] at h0
    refine ⟨κ (Fin.castAdd m 0), Finset.mem_filter.2 ⟨Finset.mem_range_succ_iff.2
      (le_natDegree_of_mem_supp _ h0), h0⟩, funext fun i => ?_⟩
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left, Subsingleton.elim i 0]
    | right i =>
      have h := hκ (Fin.natAdd 1 i)
      rw [Fin.append_right, support_X, Finset.mem_singleton] at h
      rw [Fin.append_right, h]
  · rw [Fin.prod_univ_add]
    simp

end Export

end
