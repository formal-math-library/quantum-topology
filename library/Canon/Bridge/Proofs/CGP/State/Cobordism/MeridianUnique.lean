/-
The meridian class of a strand in a manifold with boundary.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Graph.InteriorStrand
import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Chart
import Mathlib.Order.Interval.Set.IsoIoo

/-!
# A strand inside a manifold with boundary has one meridian class

Where the inner parameters of a strand go to interior points of the manifold, each of them is the
centre of a small copy of space with the strand as its axis.  Hence any two meridians of the
strand are homologous in the complement of the graph.

## Main results

* `Canon.EmbeddedRibbonGraph.exists_meridianChart_of_mem_interior`
* `Canon.EmbeddedRibbonGraph.loopHomologyClass_meridian_eq_of_interior`
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Canon.EmbeddedRibbonGraph

universe u v

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace H F] [IsManifold I ∞ F]
  (T : EmbeddedRibbonGraph κ Coupon I F)

/-- About an inner point of a strand in the interior there is a copy of space with the strand as
its axis, centred at the point. -/
theorem exists_meridianChart_of_mem_interior (L : E ≃L[ℝ] E3) (o : ManifoldOrientation I F)
    {e : T.Strand} {t : ℝ} (ht : t ∈ interior (T.domain e)) (hint : T.curve e t ∈ I.interior F) :
    ∃ φ s, IsMeridianChart o T.image (T.curve e) φ s ∧ s 0 = t ∧
      ∀ z, s z ∈ interior (T.domain e) := by
  have : IsManifold I 1 F := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨X, _, _, _, _, o₀, ι, hι, he, hr, hιo⟩ := exists_interiorModel_of_equiv L o
  obtain ⟨φ, s, hl, hi, ho, hK, hs, hsc, hs1, ha⟩ :=
    T.exists_strandBox_preimage hι he o₀ ht (hr.symm ▸ hint)
  set v : E3 := !₂[1, 0, 1]
  let shift : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3 :=
    { toEquiv := Equiv.addRight v
      contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
      contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff }
  have hshift : IsOrientationPreserving (standardOrientation 3) (standardOrientation 3)
      fun x : E3 => x + v := fun y => by
    show PreservesOrientation _ (euclideanOrientation 3) (euclideanOrientation 3)
    rw [preservesOrientation_self_iff_det_pos, differential, mfderiv_eq_fderiv,
      (show HasFDerivAt (fun x : E3 => x + v) (ContinuousLinearMap.id ℝ E3) y from
        (hasFDerivAt_id y).add_const v).fderiv]
    show 0 < LinearMap.det (LinearMap.id : E3 →ₗ[ℝ] E3)
    simp
  refine ⟨(ι ∘ φ) ∘ fun x => x + v, fun z => s (z + 1),
    { localDiffeomorph := fun x =>
        ((shift.isLocalDiffeomorph x).comp (K := 𝓡 3) (P := X) (hl _)).comp (K := I) (P := F)
          (hι _)
      injective := (he.injective.comp hi).comp fun x y h => add_right_cancel h
      oriented := (hιo.comp ho (hι.contMDiff.mdifferentiable (by simp))
        fun x => (hl x).mdifferentiableAt (by simp)).comp hshift
          ((hι.contMDiff.comp fun x => (hl x).contMDiffAt).mdifferentiable (by simp))
          (shift.mdifferentiable (by simp))
      mem_iff := fun x => (hK _).trans (by simp [v])
      strictMono := hs.comp fun z z' h => by linarith
      continuous_param := hsc.comp (continuous_id.add continuous_const)
      axis := fun z => Eq.trans (congrArg (ι ∘ φ) (by ext k; fin_cases k <;> simp [v]))
        (ha (z + 1)).2.1 }, by simp [hs1], fun z => (ha _).1⟩

/-- **Any two meridians of a strand inside are homologous.** -/
theorem loopHomologyClass_meridian_eq_of_interior (L : E ≃L[ℝ] E3) {o : ManifoldOrientation I F}
    {e : T.Strand} (hint : ∀ t ∈ interior (T.domain e), T.curve e t ∈ I.interior F)
    {μ μ' : C(Circle, ↥T.imageᶜ)}
    (h : IsMeridianLoop o T.image (T.curve e) (T.domain e) μ)
    (h' : IsMeridianLoop o T.image (T.curve e) (T.domain e) μ') :
    loopHomologyClass μ = loopHomologyClass μ' := by
  rcases e with i | i
  · refine IsMeridianLoop.loopHomologyClass_eq
      (fun t t' e => (T.isFramedLinkBand.injective i i t t' e).2) (fun t => ?_) h h'
    obtain ⟨φ, s, hφ, hs0, -⟩ := T.exists_meridianChart_of_mem_interior L o (e := .inl i) (t := t)
      (by simp [domain]) (hint t (by simp [domain]))
    exact ⟨φ, s, hφ, hs0⟩
  · -- the inner parameters of an arc as a line
    let ψ : ℝ ≃o Ioo (-1 : ℝ) 1 := orderIsoIooNegOneOne ℝ
    let u : ℝ → ℝ := fun x => ((ψ x : ℝ) + 1) / 2
    let w : Ioo (0 : ℝ) 1 → ℝ := fun q =>
      ψ.symm ⟨2 * (q : ℝ) - 1, by linarith [q.2.1], by linarith [q.2.2]⟩
    have hu : ∀ x, u x ∈ Ioo (0 : ℝ) 1 := fun x => by
      show ((ψ x : ℝ) + 1) / 2 ∈ Ioo (0 : ℝ) 1
      exact ⟨by linarith [(ψ x).2.1], by linarith [(ψ x).2.2]⟩
    have hum : StrictMono u := fun x y hxy => by
      have := Subtype.coe_lt_coe.2 (ψ.strictMono hxy)
      show ((ψ x : ℝ) + 1) / 2 < ((ψ y : ℝ) + 1) / 2
      linarith
    have huw : ∀ q : Ioo (0 : ℝ) 1, u (w q) = q := fun q => by simp [u, w]
    have hwm : StrictMono w := fun q q' hq => ψ.symm.strictMono (Subtype.mk_lt_mk.2 (by
      have := Subtype.coe_lt_coe.2 hq
      linarith))
    have hwc : Continuous w := ψ.symm.continuous.comp (by fun_prop)
    let a : ℝ → F := fun x => T.curve (.inr i) (u x)
    have hconv : ∀ {μ : C(Circle, ↥T.imageᶜ)},
        IsMeridianLoop o T.image (T.curve (.inr i)) (T.domain (.inr i)) μ →
          IsMeridianLoop o T.image a univ μ := by
      rintro μ ⟨φ, h1, h2, h3, h4, ⟨s, hs, hsc, ha⟩, h6⟩
      have hsu : ∀ z, s z ∈ Ioo (0 : ℝ) 1 := fun z =>
        ⟨lt_of_le_of_lt (ha (z - 1)).1.1 (hs (by linarith)),
          lt_of_lt_of_le (hs (by linarith)) (ha (z + 1)).1.2⟩
      refine ⟨φ, h1, h2, h3, h4, ⟨fun z => w ⟨s z, hsu z⟩,
        fun z z' hz => hwm (Subtype.mk_lt_mk.2 (hs hz)), hwc.comp (hsc.subtype_mk _),
        fun z => ⟨mem_univ _, ?_⟩⟩, h6⟩
      show φ _ = T.curve _ (u _)
      rw [huw]
      exact (ha z).2
    refine IsMeridianLoop.loopHomologyClass_eq (a := a) (fun t t' e => ⟨0, ?_⟩) (fun x => ?_)
      (hconv h) (hconv h')
    · have := congrArg Prod.snd (T.injOn_edge (x₁ := (i, u t)) (x₂ := (i, u t'))
        (Ioo_subset_Icc_self (hu t)) (Ioo_subset_Icc_self (hu t')) e)
      simpa using (hum.injective this).symm
    · have hx : u x ∈ interior (T.domain (.inr i)) := by simpa [domain] using hu x
      obtain ⟨φ, s, hφ, hs0, hs'⟩ :=
        T.exists_meridianChart_of_mem_interior L o hx (hint _ hx)
      have hsu : ∀ z, s z ∈ Ioo (0 : ℝ) 1 := fun z => by simpa [domain] using hs' z
      refine ⟨φ, fun z => w ⟨s z, hsu z⟩,
        ⟨hφ.localDiffeomorph, hφ.injective, hφ.oriented, hφ.mem_iff,
          fun z z' hz => hwm (Subtype.mk_lt_mk.2 (hφ.strictMono hz)),
          hwc.comp (hφ.continuous_param.subtype_mk _), fun z => ?_⟩, ?_⟩
      · show φ _ = T.curve _ (u _)
        rw [huw]
        exact hφ.axis z
      · refine hum.injective ?_
        rw [huw]
        exact hs0

end Canon.EmbeddedRibbonGraph

end
