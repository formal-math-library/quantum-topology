/-
The counts of a winding triple at paths and a family with regular moduli.
-/
import Canon.Lemmas.FloerAnalysis.HS.SmallTranslateIso
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.WindingFinite
import Canon.Lemmas.FloerAnalysis.SURG.WindingEnds
import Canon.Lemmas.FloerAnalysis.SURG.WindingRelation
import Canon.Lemmas.FloerAnalysis.TRI.Assembly

/-!
# The selected counts of a winding triple

At paths with finitely many counted discs and a family over the triangle whose classes of index
zero are finite and whose broken configurations of index one are evenly many, for either
basepoint, the counts of the two winding triples have all properties that the hook of a middle
class needs.  Every holomorphic triangle of the triple has a non-negative domain.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.hasPositiveDomain_of_mem_triangleModuli`: the domain.
* `FloerAnalysis.Surgery.WindingFrame.hasSelectedCounts_of_ends`: the counts.
-/

noncomputable section

open scoped Manifold ContDiff Real
open HeegaardFloer Set Function

namespace FloerAnalysis.Surgery.WindingFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {F : WindingFrame S d} {a b : ℕ} (Δ : MultiAnalyticData (F.tripleW a b))
  {J : Fin 3 → Fin 3 → (F.tripleW a b).PathOn} {T : ℝ} {K : (F.tripleW a b).FamilyOn}
  (hfam : IsTriangleFamily (range ∘ (F.tripleW a b).curve 0) (range ∘ (F.tripleW a b).curve 1)
    (range ∘ (F.tripleW a b).curve 2) Δ.marked Δ.nearDiagonal Δ.metric (J 0 1) (J 1 2) (J 0 2) T K)

include hfam in
/-- A holomorphic triangle of the winding triple has a non-negative domain. -/
theorem hasPositiveDomain_of_mem_triangleModuli (x : (F.tripleW a b).Generator 0 1)
    (y : (F.tripleW a b).Generator 1 2) (v : (F.tripleW a b).Generator 0 2)
    (ψ : (F.tripleW a b).TriClass x y v)
    (h : Nonempty ((F.tripleW a b).ModuliPoints K x y v ψ)) : F.HasPositiveDomain a b ψ := by
  obtain ⟨⟨u, hu⟩⟩ := h
  obtain ⟨f, hf, hnn, hm⟩ := HS.exists_nonneg_domain_of_mem_triangleModuli Δ hfam hu
  refine ⟨f, hf, hnn, fun p h₁ h₂ h₃ => (hm p ?_ ?_ ?_ _).2 rfl⟩
  · exact fun h => (mem_iUnion.1 h).elim h₁
  · exact fun h => (mem_iUnion.1 h).elim h₂
  · exact fun h => (mem_iUnion.1 h).elim h₃

variable (hadm : ((F.tripleZ a b).pair 0 1 (by decide)).IsAdmissible)
  (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J 0 1))
  (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J 1 2))
  (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J 0 2))
  (A : (F.tripleW a b).Generator 0 2 → ℤ) (t : ℤ)

include hfam hadm hab hbc hac in
/-- The counted triangles of both selections are finitely many when each class of index zero that
avoids a basepoint has finitely many. -/
theorem finite_selected_triangles (hz : F.zPoint ∈ Δ.marked)
    (hW : MultiAnalyticData.HasEvenBreakings (D := F.tripleW a b) J 0 1 2 K)
    (hZ : MultiAnalyticData.HasEvenBreakings (D := F.tripleZ a b) J 0 1 2 K) :
    (∀ x y v, Finite ((F.tripleW a b).TrianglePoints (F.columnSelection a b A t) 0
      ((F.tripleW a b).ModuliPoints K) x y v)) ∧
    ∀ x y v, Finite ((F.tripleZ a b).TrianglePoints (F.rowSelection a b A t) 0
      ((F.tripleZ a b).ModuliPoints K) x y v) := by
  have : CompactSpace (SymmetricProductSpace (F.tripleW a b).Surface (F.tripleW a b).d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨G⟩ := exists_riemannianMetric
    (M := SymmetricProductSpace (F.tripleW a b).Surface (F.tripleW a b).d)
    (E := Fin (F.tripleW a b).d → ℂ)
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  refine ⟨fun x y v => ?_, fun x y v => ?_⟩
  · obtain ⟨M, hM⟩ :=
      F.exists_multiplicity_bound_triangle hadm Δ h01 h12 h02 x y v 0 (t - A v)
    refine Δ.finite_trianglePoints x y v
      ⟨M, fun ψ hψ hS => hM ψ hψ ((hψ ⟨0, one_pos⟩ 0).2 rfl) hS⟩
      (fun ψ h => Δ.multiplicity_nonneg_of_trianglePoint hfam ψ h)
      (fun n => (Δ.finite_triangleClasses G h01 h12 h02 hab hbc hac hfam x y v n).subset
        fun ψ h => ⟨h.1, h.2.2.2.1, h.2.2.2.2⟩)
      fun ψ hw hμ _ => hW.1 x y v ψ hw hμ
  · obtain ⟨M, hM⟩ :=
      F.exists_multiplicity_bound_triangle hadm (F.zData Δ hz) h01 h12 h02 x y v (A v - t) 0
    refine (F.zData Δ hz).finite_trianglePoints x y v
      ⟨M, fun ψ hψ hS => hM ψ hψ hS ((hψ ⟨0, one_pos⟩ 0).2 rfl)⟩
      (fun ψ h => (F.zData Δ hz).multiplicity_nonneg_of_trianglePoint hfam ψ h)
      (fun n => ((F.zData Δ hz).finite_triangleClasses G h01 h12 h02 hab hbc hac hfam
        x y v n).subset fun ψ h => ⟨h.1, h.2.2.2.1, h.2.2.2.2⟩)
      fun ψ hw hμ _ => hZ.1 x y v ψ hw hμ

variable {Hb H : Fin d → ℝ → ℝ}

include hfam hadm hab hbc hac in
/-- **The counts of a winding triple.**  Finitely many discs of index one of the knot's diagram
and of each class of the other two pairs, a family with finite classes and even ends for either
basepoint, and the cycle give all properties of `HasSelectedCounts` for every class `t`. -/
theorem hasSelectedCounts_of_ends (hz : F.zPoint ∈ Δ.marked)
    (hWd : IsWindingData (F.band F.μ) F.lower F.core F.longFamily
      (F.level F.μ) F.μ F.s₀ (fun _ => id) F.map Hb H)
    (hknot : ∀ x y : (F.tripleW a b).Generator 0 2, Finite (MinusDifferential.IndexOneDiscs
      SymmetricProductSpace.mk (range ∘ (F.tripleW a b).curve 0) (range ∘ (F.tripleW a b).curve 2)
      (J 0 2) x.1 y.1))
    (hfab : ∀ (x y : (F.tripleW a b).Generator 0 1) (φ : (F.tripleW a b).DiscClass x y),
      IsWFree (range ∘ (F.tripleW a b).curve 0) (range ∘ (F.tripleW a b).curve 1)
        (F.tripleW a b).w φ →
      IsMaslovIndex (range ∘ (F.tripleW a b).curve 0) (range ∘ (F.tripleW a b).curve 1) φ 1 →
      (unparametrizedModuli 𝓘(ℝ, Fin (F.tripleW a b).d → ℂ) (J 0 1)
        (torus (range ∘ (F.tripleW a b).curve 0)) (torus (range ∘ (F.tripleW a b).curve 1))
        x.1 y.1 φ).Finite)
    (hfbc : ∀ (x y : (F.tripleW a b).Generator 1 2) (φ : (F.tripleW a b).DiscClass x y),
      IsWFree (range ∘ (F.tripleW a b).curve 1) (range ∘ (F.tripleW a b).curve 2)
        (F.tripleW a b).w φ →
      IsMaslovIndex (range ∘ (F.tripleW a b).curve 1) (range ∘ (F.tripleW a b).curve 2) φ 1 →
      (unparametrizedModuli 𝓘(ℝ, Fin (F.tripleW a b).d → ℂ) (J 1 2)
        (torus (range ∘ (F.tripleW a b).curve 1)) (torus (range ∘ (F.tripleW a b).curve 2))
        x.1 y.1 φ).Finite)
    (hW : MultiAnalyticData.HasEvenBreakings (D := F.tripleW a b) J 0 1 2 K)
    (hZ : MultiAnalyticData.HasEvenBreakings (D := F.tripleZ a b) J 0 1 2 K)
    (hcyc : ((F.tripleW a b).pair 1 2 (by decide)).hatDifferential (J 1 2)
          (Finsupp.single (F.thetaGenerator a b) 1) = 0 ∧
        ((F.tripleZ a b).pair 1 2 (by decide)).hatDifferential (J 1 2)
          (Finsupp.single (F.thetaGenerator a b) 1) = 0) :
    F.HasSelectedCounts a b (fun v => F.coreGrading Hb v.1) t (J 0 1) (J 1 2) (J 0 2)
      ((F.tripleW a b).ModuliPoints K) (F.thetaGenerator a b) where
  level := level_coreGrading hWd
  level_theta := level_theta_eq hWd
  finite_knot := hknot
  nonneg_knot := nonneg_knot_discs Δ hac
  nonneg := nonneg_triangles Δ hfam
  finite_discs := finite_winding_discs Δ hadm hab hbc (level_theta_eq hWd) hfab hfbc
  finite_triangles :=
    finite_selected_triangles Δ hfam hadm hab hbc hac (fun v => F.coreGrading Hb v.1) t hz hW hZ
  even_column := even_column_of_ends (level_coreGrading hWd) (level_theta_eq hWd) hW.2
  even_row := even_row_of_ends (level_coreGrading hWd) (level_theta_eq hWd) hZ.2
  cycle := hcyc

end FloerAnalysis.Surgery.WindingFrame
