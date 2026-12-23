/-
An isolated generator of a balanced diagram makes the homology modulo two non-zero.
-/
import Canon.Lemmas.FloerAnalysis.CLS.IndexShift
import Canon.Lemmas.FloerAnalysis.IND.DiagramIndexFormula
import Canon.Lemmas.Sutured.CappedDiagram.ClassTransfer
import Canon.Lemmas.Sutured.ClassDomains
import Canon.Lemmas.Sutured.CountedNonneg
import Canon.Lemmas.Sutured.GenericPaths
import Canon.Sutured.FloerModTwo

/-!
# Isolated generators

A generator is isolated when every class from it or to it with non-negative domain, zero in the
outer regions, has domain zero.  Classes with domain zero have index zero, and counted classes
with discs have non-negative domains, so no disc is counted at an isolated generator.  It is then
a cycle and no boundary for every path, so the homology modulo two is not zero.

## Main results

* `FarFloer.Sutured.index_eq_zero_of_domain_eq_zero`: the index of a zero domain.
* `FarFloer.Sutured.diskCount_eq_zero_of_domains`: no counts without non-negative domains.
* `FarFloer.Sutured.IsIsolatedGenerator`: the notion.
* `FarFloer.Sutured.IsIsolatedGenerator.diskCount_eq_zero`: it has no counted discs.
* `FarFloer.Sutured.IsIsolatedGenerator.nontrivial_homologyModTwo`: non-vanishing.
-/

open Set HeegaardFloer FloerAnalysis Sutured
open Manifold3 (circleSet)
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} [Nonempty D.Surface]

/-- **A class whose domain is zero has index zero.** -/
theorem index_eq_zero_of_domain_eq_zero {x y : D.Generator} {f : D.Surface → ℤ} {μ : ℤ}
    (hf : D.IsClassDomain x y f μ) (h0 : ∀ p ∉ circleSet D.lower ∪ circleSet D.upper, f p = 0) :
    μ = 0 := by
  obtain ⟨φ, hφ, hμ, -⟩ := hf
  obtain ⟨u, hu, rfl, hμu⟩ := hμ
  obtain ⟨L, hL, huL⟩ := BalancedDiagram.exists_compact_points u
  obtain ⟨C⟩ := D.exists_capping hL
  obtain ⟨ψ, g, hμ', hg, hgf⟩ := C.exists_class_image hu
    (fun z p hp => C.subset_source (huL z p hp)) hμu hφ
  have hzero : EqOn g 0 (offCurves (range ∘ C.lower) (range ∘ C.upper)) := by
    intro q hq
    rw [hgf q hq]
    by_cases hqt : q ∈ C.map.target
    · obtain ⟨p, hp, rfl⟩ : ∃ p ∈ C.map.source, C.map p = q :=
        ⟨_, C.map.map_target hqt, C.map.right_inv hqt⟩
      rw [C.extend_map f hp]
      exact h0 p ((Sheet.mem_offCurves_iff C.carriesCurves hp).2 hq)
    · exact C.extend_of_notMem f hqt
  have hsa : ∀ {c : Fin D.size → Circle → C.Closed},
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i)) → ∀ k,
        ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c k (Circle.exp θ) := fun hc k => by
    have := SmoothEmbedding.isManifold_real C.Closed
    exact (SmoothEmbedding.contMDiff_and_deriv_ne_zero_of_isSmoothEmbedding_comp
      (ι := (id : C.Closed → C.Closed)) Topology.IsEmbedding.id contMDiff_id
      (fun x => by rw [mfderiv_id]; exact Function.injective_id) (fun _ => rfl) (hc k)).1
  have ha := C.isCurveFamily_lower'
  have hb := C.isCurveFamily_upper'
  have hab : CurveFamily.Crosses C.lower C.upper := fun i j s t h => C.transverse i j s t h
  obtain ⟨σ, Z, sgn, η, hσ, hsz, hsgn, hσa, hη, hσb, hηX, -⟩ :=
    RegionIndex.exists_quarticSection ha hb hab (hsa C.lower_isSmoothEmbedding)
      (hsa C.upper_isSmoothEmbedding)
  have hidx := IND.index_eq_sum_of_section ha hb hab hσ hsz hsgn hσa
    (fun k => hη.comp (hb.continuous k)) hσb hηX (C.generatorEquiv x).2 (C.generatorEquiv y).2
    hμ' hg
  have hpoint : ∀ s, pointMeasure (range ∘ C.lower) (range ∘ C.upper) g s = 0 := fun s => by
    rw [pointMeasure_congr hzero s]
    have h0' : pointMeasureAt (range ∘ C.lower) (range ∘ C.upper) (0 : C.Closed → ℤ) = fun _ => 0 :=
      funext fun p => by simp [pointMeasureAt]
    simp [pointMeasure, h0']
  have hsum : ∑ q ∈ Z, sgn q * g q = 0 := Finset.sum_eq_zero fun q hq => by
    rw [hzero (IND.zeros_subset_offCurves ha hb hsz hσa hσb hq), Pi.zero_apply, mul_zero]
  rw [hsum, hpoint, hpoint] at hidx
  simpa using hidx

variable (D) in
/-- The generator is isolated: a non-negative domain of a class from it or to it that is zero in
the outer regions is zero. -/
def IsIsolatedGenerator (x : D.Generator) : Prop :=
  ∀ (y : D.Generator) (f : D.Surface → ℤ) (μ : ℤ),
    D.IsClassDomain x y f μ ∨ D.IsClassDomain y x f μ →
      (∀ p ∉ circleSet D.lower ∪ circleSet D.upper, 0 ≤ f p) →
        ∀ p ∉ circleSet D.lower ∪ circleSet D.upper, f p = 0

/-- No disc is counted between two generators without a non-negative domain other than zero. -/
theorem diskCount_eq_zero_of_domains {a b : D.Generator}
    (h : ∀ (f : D.Surface → ℤ) (μ : ℤ), D.IsClassDomain a b f μ →
      (∀ p ∉ circleSet D.lower ∪ circleSet D.upper, 0 ≤ f p) →
        ∀ p ∉ circleSet D.lower ∪ circleSet D.upper, f p = 0)
    {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)} (J : T.Path) :
    diskCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) J.1
      (a : D.SymProduct) (b : D.SymProduct) (D.IsCounted a b) = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun φ => ?_
  split_ifs with hφ
  swap
  · rfl
  rw [show (unparametrizedModuli 𝓘(ℝ, Fin D.size → ℂ) J.1
      (torus.model SymmetricProductSpace.mk (range ∘ D.lower))
      (torus.model SymmetricProductSpace.mk (range ∘ D.upper)) (a : D.SymProduct)
      (b : D.SymProduct) φ) = ∅ from ?_, ncard_empty, Nat.cast_zero]
  refine eq_empty_of_forall_notMem fun u hu => ?_
  obtain ⟨f, hf, hcl⟩ := hφ.2.exists_isClassDomain
  exact one_ne_zero (index_eq_zero_of_domain_eq_zero hcl
    (h f 1 hcl fun p hp => D.domain_nonneg J ⟨u, hu⟩ hf hp))

variable {x : D.Generator}

/-- At an isolated generator no disc is counted, for any path. -/
theorem IsIsolatedGenerator.diskCount_eq_zero (hx : IsIsolatedGenerator D x)
    {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)} (J : T.Path) (y : D.Generator) :
    diskCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) J.1
        (x : D.SymProduct) (y : D.SymProduct) (D.IsCounted x y) = 0 ∧
      diskCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) J.1
        (y : D.SymProduct) (x : D.SymProduct) (D.IsCounted y x) = 0 :=
  ⟨diskCount_eq_zero_of_domains (fun f μ hf => hx y f μ (.inl hf)) J,
    diskCount_eq_zero_of_domains (fun f μ hf => hx y f μ (.inr hf)) J⟩

/-- **An isolated generator makes the homology modulo two non-zero**, for every path. -/
theorem IsIsolatedGenerator.nontrivial_homologyModTwo (hx : IsIsolatedGenerator D x)
    (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)) (J : T.Path) :
    Nontrivial (D.homologyModTwo T J) := by
  classical
  unfold BalancedDiagram.homologyModTwo differentialHomology
  set δ := Finsupp.linearCombination (ZMod 2) fun z : D.Generator => ∑ᶠ w : D.Generator,
    Finsupp.single w (diskCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) J.1
      (z : D.SymProduct) (w : D.SymProduct) (D.IsCounted z w))
  have hker : δ (Finsupp.single x 1) = 0 := by
    rw [Finsupp.linearCombination_single, one_smul]
    exact finsum_eq_zero_of_forall_eq_zero fun w => by
      rw [(hx.diskCount_eq_zero J w).1, Finsupp.single_zero]
  have hrange : ∀ v, δ v x = 0 := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => simp [map_add, hv, hw]
    | single z r =>
      rw [Finsupp.linearCombination_single, Finsupp.smul_apply]
      suffices h : ∀ g : D.Generator → (D.Generator →₀ ZMod 2), (∀ w, g w x = 0) →
          (∑ᶠ w, g w) x = 0 by
        rw [h _ fun w => ?_, smul_zero]
        by_cases hw : w = x
        · rw [hw, Finsupp.single_eq_same]
          exact (hx.diskCount_eq_zero J z).2
        · exact Finsupp.single_eq_of_ne (Ne.symm hw)
      intro g hg
      by_cases hfin : (Function.support g).Finite
      · rw [finsum_eq_sum g hfin, Finsupp.finsetSum_apply]
        exact Finset.sum_eq_zero fun w _ => hg w
      · rw [finsum_of_infinite_support hfin, Finsupp.zero_apply]
  refine Submodule.Quotient.nontrivial_iff.2 fun htop => ?_
  have hmem : (⟨Finsupp.single x 1, hker⟩ : LinearMap.ker δ) ∈
      (LinearMap.range δ).comap (LinearMap.ker δ).subtype := htop ▸ Submodule.mem_top
  obtain ⟨v, hv⟩ := hmem
  have := congrArg (fun w => w x) hv
  simp only [Submodule.coe_subtype, hrange, Finsupp.single_eq_same] at this
  exact zero_ne_one this

end FarFloer.Sutured

end
