/-
Torsion generators are the generators of the torsion Spin^c structures.
-/
import Canon.FloerAnalysis.Naturality.TopGenerator
import Canon.HeegaardFloer.TorsionStructure
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.Counting
import Canon.Lemmas.HeegaardFloer.GenusZeroPlusDegree

/-!
# Torsion generators

A torsion generator is recognised by the indices and multiplicities of the classes of discs that
lead from it to itself.  On a diagram of a closed oriented three-manifold these are the generators
whose `Spin^c` structure has torsion first Chern class.

## Main results

* `Checks.TorsionGenerator.hasTorsionChernClass_of_isTorsionAt`: the structure of a generator all
  of whose classes to itself have degree zero.
* `Checks.TorsionGenerator.isTorsionGenerator_iff`: the two readings agree.
-/

open scoped Manifold ContDiff Real
open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerTheory.AbsoluteGrading FloerTheory.TorsionNonvanishing
open FloerAnalysis.AnalyticBridge (pointed)

noncomputable section

namespace Checks.TorsionGenerator

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}

/-- **The structure of a generator all of whose classes to itself have degree zero** has torsion
first Chern class: every map to the circle is dual to a periodic domain. -/
theorem hasTorsionChernClass_of_isTorsionAt (D : AnalyticDiagram o) (hd : 0 < D.genus + 1 - 1)
    {x : D.Generator} (hx : x ∈ D.spinGenerators s) (ht : IsTorsionAt (pointed D hd) x) :
    HasTorsionChernClass o s := by
  intro e he u hu θ ho hus hu' hθ hθ1
  have hD := D.isDiagram.isPointed
  have hι := D.isDiagram.complexStructure
  have hinj := hι.isEmbedding.injective
  let c : C(Y, Circle) :=
    ⟨fun p => ⟨θ p, mem_sphere_zero_iff_norm.2 (hθ1 p)⟩, hθ.continuous.subtype_mk _⟩
  obtain ⟨φ, hφ, hφd⟩ := Orientation.exists_isPeriodicDomain_isDual o hD c
  have hQ : Manifold3.IsPeriodicDomain univ (⋃ k, range (D.lower k)) (⋃ k, range (D.upper k))
      {D.basepoint} (φ ∘ D.inclusion) := by
    refine Manifold3.IsPeriodicDomain.comp hι.isEmbedding ?_
    simp only [image_univ, hι.range_eq, image_singleton, image_iUnion, ← range_comp]
    exact hφ
  have hK := hasChernPairing_zero_of_isTorsionAt D hd ht hx hQ
  obtain ⟨k, hk⟩ := SpinAdmissible.exists_int_two_mul_degree o he ho hθ hθ1 hu' hu.2.1
  have hdual : HasChernPairing.IsDual D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) (extend D.inclusion (φ ∘ D.inclusion) 0) θ := by
    refine Orientation.isDual_congr hφd fun y hy => ?_
    obtain ⟨z, rfl⟩ := hι.range_eq.superset hy.1
    exact hinj.extend_apply _ _ _
  have h0 : k = 0 := SpinAdmissible.hasChernPairing_unique hD
    ⟨e, he, u, hu, θ, ho, hus, hu', hθ, hθ1, hdual, hk⟩ hK
  subst h0
  simpa using hk.symm

omit [CompactSpace Y] in
/-- Torsion generators in terms of relative degrees. -/
theorem isTorsionGenerator_iff_isTorsionAt (D : AnalyticDiagram o) (hd : 0 < D.genus + 1 - 1)
    (x : D.Generator) :
    IsTorsionGenerator (range ∘ D.lower) (range ∘ D.upper) D.basepoint x ↔
      IsTorsionAt (pointed D hd) x := by
  constructor
  · rintro h _ ⟨φ, μ, n, hμ, hn, rfl⟩
    have := h φ μ (n 0) hμ (hn 0)
    simp [maslovDifference, this]
  · intro h φ μ n hμ hn
    have := h _ ⟨φ, μ, fun _ => n, hμ, fun _ => hn, rfl⟩
    simp [maslovDifference] at this
    omega

/-- A manifold with a diagram without circles has only torsion structures. -/
theorem hasTorsionChernClass_of_genus_eq_zero (D : AnalyticDiagram o) (hg : D.genus = 0) :
    HasTorsionChernClass o s := by
  intro e he u hu θ ho hus hu' hθ hθ1
  have hD := D.isDiagram.isPointed
  have hE : IsEmpty (Fin (D.genus + 1 - 1)) := ⟨fun i => absurd i.isLt (by omega)⟩
  have hc : ∀ γ : Fin (D.genus + 1 - 1) → Circle → Y, Manifold3.circleSet γ = ∅ := fun γ =>
    iUnion_of_empty _
  let c : C(Y, Circle) :=
    ⟨fun p => ⟨θ p, mem_sphere_zero_iff_norm.2 (hθ1 p)⟩, hθ.continuous.subtype_mk _⟩
  obtain ⟨φ, hφ, hd⟩ := Orientation.exists_isPeriodicDomain_isDual o hD c
  -- the surface is connected, so the domain is zero
  obtain ⟨eS⟩ := hD.isHeegaardSplitting.nonempty_homeomorph_inter_standard
  have hS : IsPreconnected (D.lowerBody ∩ D.upperBody) := by
    have := (Surface.isOfType_of_homeomorph_standard eS).connectedSpace
    exact isPreconnected_iff_preconnectedSpace.2 inferInstance
  have hφ0 : ∀ y ∈ D.lowerBody ∩ D.upperBody, φ y = 0 := fun y hy => by
    have hw : D.inclusion D.basepoint ∈ D.lowerBody ∩ D.upperBody :=
      D.isDiagram.complexStructure.range_eq.subset (mem_range_self _)
    have h := hφ.1 (D.inclusion D.basepoint) (by simpa [hc] using hw) y (by
      simpa [hc, hS.connectedComponentIn hw] using hy)
    rw [h, hφ.2.1 _ rfl]
  obtain ⟨F₁, F₂, -, -, hF₁, hF₂, -⟩ := id hd
  obtain ⟨f, hf, hfθ⟩ := SpinAdmissible.exists_lift_of_isDual hD hθ.continuous
    (continuous_const (y := (1 : ℂ))) hθ1 (fun _ => norm_one) hd
    ⟨F₁, F₂, 0, 0, hF₁, hF₂, continuousOn_const, continuousOn_const, fun y _ => by simp,
      fun y _ => by simp, fun y hy => by simp [hφ0 y hy.1]⟩
  obtain rfl : θ = fun x => Complex.exp (2 * π * f x * Complex.I) :=
    funext fun x => by rw [hfθ x, one_mul]
  exact SeibergWitten.degree_exp_eq_zero o he ho (Manifold.contMDiff_of_contMDiff_exp (𝓡 3) hf hθ)
    hθ hu' hu.2.1

omit [CompactSpace Y] in
/-- Without circles every generator is a torsion generator. -/
theorem isTorsionGenerator_of_genus_eq_zero (D : AnalyticDiagram o) (hg : D.genus = 0)
    (x : D.Generator) :
    IsTorsionGenerator (range ∘ D.lower) (range ∘ D.upper) D.basepoint x := by
  obtain ⟨g, H₁, H₂, S, ι, α, β, z, hdg, B, V, η, h₁, h₂, h₃, h₄, h₅⟩ := D
  dsimp only at hg
  subst hg
  intro φ μ n hμ hn
  have key := SphereDiagram.index_eq_zero_and_multiplicity_eq_zero (S := S) _ _ z φ
  rw [key.1 μ hμ, key.2 n hn, mul_zero]

/-- **Torsion generators are the generators of torsion structures**: on a diagram of a closed
oriented three-manifold every class from a generator to itself has Maslov index twice its
multiplicity at the basepoint exactly when the first Chern class of the `Spin^c` structure of the
generator is torsion. -/
theorem isTorsionGenerator_iff (D : AnalyticDiagram o) {x : D.Generator}
    (hx : x ∈ D.spinGenerators s) :
    IsTorsionGenerator (range ∘ D.lower) (range ∘ D.upper) D.basepoint x ↔
      HasTorsionChernClass o s := by
  rcases Nat.eq_zero_or_pos D.genus with hg | hg
  · exact iff_of_true (isTorsionGenerator_of_genus_eq_zero D hg x)
      (hasTorsionChernClass_of_genus_eq_zero D hg)
  have hd : 0 < D.genus + 1 - 1 := by omega
  rw [isTorsionGenerator_iff_isTorsionAt D hd]
  exact ⟨hasTorsionChernClass_of_isTorsionAt D hd hx,
    fun hs => isTorsionAt_of_mem_spinGenerators hs D hd hx⟩

end Checks.TorsionGenerator

end
