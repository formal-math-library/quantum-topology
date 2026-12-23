/-
The pieces of a world sheet cut along an interval are local diffeomorphisms.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CutPieces
import Canon.Lemmas.DefectTQFT.FRS.FlatDisc

/-!
# The pieces of a world sheet cut along an interval

The rest of the sheet and the two half-discs, read on the flat disc, are local diffeomorphisms
onto open parts of the cut sheet.

## Main results

* `DefectTQFT.FRS.IntervalCut.isLocalDiffeomorphAt_rest`,
  `DefectTQFT.FRS.IntervalCut.isLocalDiffeomorphAt_cap`: the pieces.
-/

open CategoryTheory Set Function
open DefectTQFT.FlatDisc
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A} {f : ℝ × ℝ → X.carrier} {ε : ℝ} {M N : Mod C A}
  {U U' : C} {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}

/-- The interval that is cut is closed. -/
theorem IsIntervalCollar.isClosed_interval (hf : IsIntervalCollar X f ε M N) :
    IsClosed (f '' chord) := by
  have hsub : chord ⊆ discStrip ε := fun p hp =>
    ⟨hp.1, by rw [hp.2, abs_zero]; exact hf.width.1⟩
  have hcpt : IsCompact chord := by
    refine Metric.isCompact_of_isClosed_isBounded ?_
      ((Metric.isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := 1)).subset fun p hp => ?_)
    · exact IsClosed.inter (isClosed_le (by fun_prop) continuous_const)
        (isClosed_eq (by fun_prop) continuous_const)
    · obtain ⟨h1, -⟩ := hp
      have h1' : p.1 ^ 2 + p.2 ^ 2 ≤ 1 := h1
      simp only [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs, sup_le_iff]
      refine ⟨?_, ?_⟩ <;> rw [← sq_le_one_iff_abs_le_one] <;> nlinarith
  exact (hcpt.image_of_continuousOn (hf.contMDiffOn.continuousOn.mono hsub)).isClosed

/-- The points of the disc in a half-disc are a neighbourhood of each of them. -/
theorem eventually_mem_discCap (b : Bool) {p : ℝ × ℝ} (hp : p ∈ discCap ε b) :
    ∀ᶠ x in 𝓝 (flatPt p), flatCoord x ∈ discCap ε b := by
  have ho : IsOpen (flatCoord ⁻¹' {q | -ε < side b * q.2}) :=
    (isOpen_lt continuous_const (by fun_prop)).preimage contMDiff_flatCoord.continuous
  exact Filter.mem_of_superset
    (ho.mem_nhds (show -ε < side b * (flatCoord (flatPt p)).2 by
      rw [flatCoord_flatPt hp.1]; exact hp.2))
    fun x hx => ⟨flatCoord_mem x, hx⟩

namespace IntervalCut

variable (Y : IntervalCut X f ε M N U U' ψ ψ')

/-- The rest is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_rest (hf : IsIntervalCollar X f ε M N) {x : X.carrier}
    (hx : x ∉ f '' chord) : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ Y.rest x := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv_on hf.isClosed_interval.isOpen_compl
    hx (fun y hy => (Y.rest_smooth y hy).1) ?_ fun y hy hb => ((Y.rest_smooth y hy).2.2).2 hb
  obtain ⟨A, hA, -⟩ := (Y.rest_smooth x hx).2.1
  exact (funext hA : ⇑A = _) ▸ A.bijective

/-- A half-disc is smooth where it is used, read on the flat disc. -/
theorem contMDiffOn_cap (b : Bool) :
    ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ (Y.cap b ∘ flatCoord) (flatCoord ⁻¹' discCap ε b) :=
  (Y.cap_smooth b).comp contMDiff_flatCoord.contMDiffOn Subset.rfl

/-- The differential of a half-disc. -/
theorem mfderiv_cap (b : Bool) {p : ℝ × ℝ} (hp : p ∈ discCap ε b)
    (a : TangentSpace (𝓡∂ 2) (flatPt p)) :
    (mfderiv (𝓡∂ 2) (𝓡∂ 2) (Y.cap b ∘ flatCoord) (flatPt p) a : EuclideanSpace ℝ (Fin 2)) =
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (Y.cap b) (discCap ε b) p (flatDeriv a) := by
  have hx := flatCoord_flatPt hp.1
  obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1 (eventually_mem_discCap b hp)
  have hd : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (Y.cap b) (discCap ε b)
      (flatCoord (flatPt p)) := by
    rw [hx]
    exact (Y.cap_smooth b p hp).mdifferentiableWithinAt (by simp)
  have h := mfderivWithin_comp (flatPt p) hd
    ((contMDiff_flatCoord.mdifferentiable (by simp) _).mdifferentiableWithinAt (s := V))
    (fun y hy => hV y hy) (hVo.uniqueMDiffWithinAt hxV)
  rw [mfderivWithin_of_isOpen hVo hxV, mfderivWithin_of_isOpen hVo hxV] at h
  refine (DFunLike.congr_fun h a).trans ?_
  rw [hx]
  rfl

/-- A half-disc, read on the flat disc, is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_cap (b : Bool) {p : ℝ × ℝ} (hp : p ∈ discCap ε b) :
    IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (Y.cap b ∘ flatCoord) (flatPt p) := by
  obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1 (eventually_mem_discCap b hp)
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv_on hVo hxV
    (fun y hy => ((Y.contMDiffOn_cap b).mono hV).contMDiffAt (hVo.mem_nhds hy)) ?_
    fun y hy hyb => ((Y.cap_positive b _ (hV y hy)).1).2 ((mem_boundary_iff y).1 hyb)
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡∂ 2) (𝓡∂ 2) (Y.cap b ∘ flatCoord) (flatPt p)
  have hlift : ∀ v : ℝ × ℝ, ∃ a, L a =
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (Y.cap b) (discCap ε b) p v := fun v =>
    ⟨_, (Y.mfderiv_cap b hp _).trans (congrArg _ (flatDeriv_mfderivWithin hp.1
      (O := {q | -ε < side b * q.2}) (isOpen_lt continuous_const (by fun_prop)) hp.2 v))⟩
  obtain ⟨β, hβ, -⟩ := (Y.cap_positive b p hp).2 (0, 1) (1, 0) (by norm_num)
  have hsub : Submodule.span ℝ (range β) ≤
      (L.toLinearMap.range : Submodule ℝ (TangentSpace (𝓡∂ 2) (Y.cap b p))) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨l, rfl⟩
    rw [hβ]
    generalize Fin.cast _ l = l'
    fin_cases l'
    exacts [hlift _, hlift _]
  have hsurj : Surjective L := fun y => by
    obtain ⟨z, hz⟩ := hsub (β.mem_span (show TangentSpace (𝓡∂ 2) (Y.cap b p) from y))
    exact ⟨z, hz⟩
  exact ⟨(LinearMap.injective_iff_surjective (f := L.toLinearMap)).2 hsurj, hsurj⟩

end IntervalCut

end DefectTQFT.FRS

end
