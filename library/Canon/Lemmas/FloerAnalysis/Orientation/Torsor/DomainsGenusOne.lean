/-
Constant domains on a torus.
-/
import Canon.HeegaardFloer.Invariance
import Canon.Lemmas.FloerAnalysis.CLS.DomainDetermines.Diagram
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic

/-!
# In genus one no class has the surface as domain

A class from a generator to itself with constant domain has a representative with constant
boundary.  On a torus a disk with constant boundary contracts, so the class is the constant one
and the constant is zero.

## Main results

* `FloerAnalysis.Orientation.eq_zero_of_isDomain_const_of_torus`: on a surface of genus one.
* `FloerAnalysis.Orientation.eq_zero_of_isDomain_const`: on a diagram with analytic data.
-/

open scoped Manifold ContDiff
open Set Metric HeegaardFloer HeegaardFloer.WhitneyPath

noncomputable section

namespace FloerAnalysis.Orientation

/-- On a surface of genus one with one curve of each kind, the only constant domain of a class
from a generator to itself is zero. -/
theorem eq_zero_of_isDomain_const_of_torus {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} (hS : Surface.IsOfType S 1 0 0) (hd : d = 1)
    {a b : Fin d → Circle → S} (ha : CurveFamily.IsCurveFamily a)
    (hb : CurveFamily.IsCurveFamily b) (hab : CurveFamily.Crosses a b)
    {x : SymmetricProductSpace S d} (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x} {f : S → ℤ}
    (hf : IsDomain (range ∘ a) (range ∘ b) φ f) {c : ℤ}
    (hc : ∀ p ∈ offCurves (range ∘ a) (range ∘ b), f p = c) {o : S}
    (ho : o ∈ offCurves (range ∘ a) (range ∘ b)) : c = 0 := by
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep φ
  obtain ⟨v, hv, huv, hbd⟩ := DomainDetermines.exists_homotopicWith_boundary_const ha hb hab hu
    (n := c) fun w hwa hwb => by
      have h := hasWindingAt_of_isDomain hu hf (w := w) hwa hwb
      have hw : w ∈ offCurves (range ∘ a) (range ∘ b) := by
        simp only [offCurves, curveUnion, mem_compl_iff, mem_union, mem_iUnion, not_or,
          not_exists]
        exact ⟨hwa, hwb⟩
      rwa [hc w hw] at h
  obtain ⟨-, hvc⟩ := CLS.homotopicWith_of_homotopicRel hv
    (DomainDetermines.homotopicRel_const_of_genus_one hS hd v hbd)
  have e : (Quot.mk _ ⟨u, hu⟩ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x) =
      (classEquiv hx hx).symm (Path.Homotopic.Quotient.refl _) :=
    (Quot.sound huv :
      (Quot.mk _ ⟨u, hu⟩ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x) =
        Quot.mk _ ⟨v, hv⟩).trans (Quot.sound (by
      rwa [show (toDisk (Path.refl (constArc x hx))).1 = ContinuousMap.const _ x from
        ContinuousMap.ext fun w => rfl]))
  rw [e] at hf
  have h2 := isDomain_juxtapose hx hx hx hf hf
  rw [(juxtapose_refl hx hx _).1] at h2
  have h3 := h2.eqOn hf ho
  simp only [Pi.add_apply, hc o ho] at h3
  linarith

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- In genus one a class from a generator to itself whose domain is constant off the circles has
domain zero there. -/
theorem eq_zero_of_isDomain_const (D : AnalyticDiagram o) (hg : D.genus = 1) {x : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) x}
    {f : D.Surface → ℤ} (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f) {c : ℤ}
    (hc : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f p = c) : c = 0 := by
  have hd : 0 < D.genus + 1 - 1 := by omega
  let P := AnalyticBridge.pointed D hd
  obtain ⟨ha, hb, hab⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram
    (a := D.lower) (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  obtain ⟨o', hoa, hob⟩ := DomainDetermines.exists_mem_offCurves ha hb hab (⟨0, hd⟩ : Fin (D.genus + 1 - 1))
  refine eq_zero_of_isDomain_const_of_torus (hg ▸ P.isOfType) (by omega) ha hb hab x.2 hf hc
    (o := o') ?_
  simp only [offCurves, curveUnion, mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists]
  exact ⟨hoa, hob⟩

end FloerAnalysis.Orientation
