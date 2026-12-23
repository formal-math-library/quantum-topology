/-
Characters of the classes of disks of a diagram with analytic data.
-/
import Canon.HeegaardFloer.IntegralHomology
import Canon.Lemmas.FloerAnalysis.CLS.Periodic
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.DomainsCharacter
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.DomainsGlue
import Canon.Lemmas.HeegaardFloer.DiagramClasses

/-!
# Characters of classes

A multiplicative sign on periodic domains gives a sign for every class of Whitney disks, through
its domain.  It multiplies on glued representatives and does not see sums with spheres, so it is
one by which coherent systems of orientations can be twisted.

## Main results

* `FloerAnalysis.Orientation.exists_class_character`: the sign on classes.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer Manifold3

noncomputable section

namespace FloerAnalysis.Orientation

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o)

/-- Off the circles in either notation. -/
theorem offCurves_eq_diff : offCurves (range ∘ D.lower) (range ∘ D.upper) =
    univ \ (circleSet D.lower ∪ circleSet D.upper) :=
  compl_eq_univ_sdiff _

/-- A multiplicative sign on periodic domains extends to a sign of all classes that multiplies
on glued representatives, does not see sums with spheres and is the given one on a class whose
domain is periodic up to a constant. -/
theorem exists_class_character (g : (D.Surface → ℤ) → ℤˣ)
    (hmul : ∀ P Q, IsPeriodicDomain univ (circleSet D.lower) (circleSet D.upper) {D.basepoint} P →
      IsPeriodicDomain univ (circleSet D.lower) (circleSet D.upper) {D.basepoint} Q →
        g (P + Q) = g P * g Q)
    (hcongr : ∀ P Q,
      IsPeriodicDomain univ (circleSet D.lower) (circleSet D.upper) {D.basepoint} P →
      IsPeriodicDomain univ (circleSet D.lower) (circleSet D.upper) {D.basepoint} Q →
        EqOn P Q (univ \ (circleSet D.lower ∪ circleSet D.upper)) → g P = g Q) :
    ∃ χ : ∀ ⦃x y : D.Generator⦄, WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : D.SymProduct) y → ℤˣ,
      (∀ ⦃x y z : D.Generator⦄
        (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y)
        (φ' : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (y : D.SymProduct) z)
        (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) z)
        (r r' : StripRep (D.genus + 1 - 1) D.SymProduct) (R T : ℝ), r.IsOver φ → r'.IsOver φ' →
          r.IsStaticBeyond R → r'.IsStaticBeyond R →
          (∀ s ∈ Icc (0 : ℝ) 1, r.frame (s, |R|) = r'.frame (s, -|R|)) →
          |R| ≤ T → (r.glue r' T).IsOver ψ → χ ψ = χ φ * χ φ') ∧
      (∀ ⦃x y : D.Generator⦄
        (φ φ' : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          (x : D.SymProduct) y)
        (J : D.StructurePath) (r r' : StripRep (D.genus + 1 - 1) D.SymProduct) (n : ℕ)
        (M : ℝ × ℝ → (Fin (D.genus + 1 - 1) → ℂ) →L[ℝ] (Fin (D.genus + 1 - 1) → ℂ))
        (p : Fin n → ℝ × ℝ) (v : Fin n → (Fin (D.genus + 1 - 1) → ℂ) →L[ℝ] ℂ),
          r.IsOver φ → r'.IsOver φ' → r.IsSphereSum J r' M p v → χ φ' = χ φ) ∧
      ∀ ⦃x y : D.Generator⦄
        (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y)
        (f P : D.Surface → ℤ) (c : ℤ), IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
          IsPeriodicDomain univ (circleSet D.lower) (circleSet D.upper) {D.basepoint} P →
          (∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f q = P q + c) → χ φ = g P := by
  obtain ⟨ha, hb, hab⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram
    (a := D.lower) (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  have hC := D.isDiagram.complexStructure
  have : PreconnectedSpace D.Surface := by
    refine ⟨hC.isEmbedding.isInducing.isPreconnected_image.1 ?_⟩
    rw [image_univ, hC.range_eq]
    exact D.isDiagram.isPointed.isHeegaardSplitting.isConnected_inter.isPreconnected
  have : T2Space D.Surface := hC.isEmbedding.t2Space
  have hz : D.basepoint ∈ univ \ (circleSet D.lower ∪ circleSet D.upper) := by
    refine ⟨mem_univ _, fun h => (D.isDiagram.isPointed.basepoint_mem 0).2 ?_⟩
    rcases h with h | h <;> obtain ⟨i, c, hc⟩ := mem_iUnion.1 h
    · exact Or.inl (mem_iUnion.2 ⟨i, c, congrArg D.inclusion hc⟩)
    · exact Or.inr (mem_iUnion.2 ⟨i, c, congrArg D.inclusion hc⟩)
  obtain ⟨G, hGm, hGc, hG1, hGg⟩ := exists_domain_character hz g hmul hcongr
  have hval : ∀ {x y : D.Generator}
      {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y}
      {f f' : D.Surface → ℤ}, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f' → G f = G f' := fun hf hf' =>
    hGc _ _ (by rw [← offCurves_eq_diff]; exact hf.eqOn hf')
  have hconst : ∀ (f h : D.Surface → ℤ) (c : ℤ),
      (∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f q = h q + c) → G f = G h := by
    intro f h c e
    rw [hGc f (h + fun _ => c) (by rw [← offCurves_eq_diff]; exact fun q hq => e q hq), hGm,
      hG1, mul_one]
  choose dom hdom using fun (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y) =>
      exists_isDomain φ
  refine ⟨fun x y φ => G (dom x y φ), fun x y z φ φ' ψ r r' R T hr hr' hs hs' _ hT hψ => ?_,
    fun x y φ φ' J r r' n N p v hr hr' hss => ?_, fun x y φ f P c hf hP he => ?_⟩
  · show G _ = G _ * G _
    rw [← hGm]
    exact hval (hdom _ _ _)
      (isDomain_add_of_isOver_glue x.2 y.2 z.2 hr hr' hs hs' hT hψ (hdom _ _ φ) (hdom _ _ φ'))
  · obtain ⟨c, hc⟩ := exists_eq_add_const_of_isSphereSum ha hb hab hr hr' hss (hdom _ _ φ)
      (hdom _ _ φ')
    exact hconst _ _ c hc
  · show G _ = g P
    rw [hval (hdom _ _ φ) hf, hconst f P c he, hGg P hP]

end FloerAnalysis.Orientation
