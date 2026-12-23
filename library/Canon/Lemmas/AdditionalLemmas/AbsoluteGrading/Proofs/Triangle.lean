/-
From a generator with torsion to a diagram of a rational homology sphere.
-/
import Canon.Lemmas.AdditionalLemmas.AbsoluteGrading.Construction
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Invariant.Proofs.Torsion
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Stabilisation.Proofs.Step
import Canon.Lemmas.FloerTheory.GradingAgreement.Proofs.PairStep
import Canon.Lemmas.FloerTheory.GradingAgreement.Proofs.Realisation
import Canon.Lemmas.FloerTheory.GradingAgreement.Proofs.Spread

/-!
# A triangle to a rational homology sphere

Let `x` be a generator of a diagram `D` in a structure with torsion first Chern class.  The upper
system of `D` has a dual one that meets the lower system with non-singular intersection numbers.
The new pair of systems gives a diagram of a rational homology sphere, the triple belongs to a
cobordism of two-handles, and a class of its triangles leads from `x` to a generator of the new
diagram.

## Main results

* `AdditionalLemmas.AbsoluteGrading.exists_hasTriangleDegree`: a triangle to a rational homology sphere.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer FloerAnalysis Manifold3
open FloerTheory.AbsoluteGrading FloerTheory.GradingAgreement FloerTheory.GradingDefect

noncomputable section

namespace AdditionalLemmas.AbsoluteGrading

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- **A triangle to a rational homology sphere** from a generator of a structure with torsion first
Chern class. -/
theorem exists_hasTriangleDegree (D : AnalyticDiagram o) (hg : 0 < D.genus)
    {s : Manifold.VectorFieldClass (𝓡 3) Y} (hs : HasTorsionChernClass o s) {x : D.Generator}
    (hx : x ∈ D.spinGenerators s) :
    ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : T2Space Z) (_ : CompactSpace Z)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z) (_ : IsManifold (𝓡 3) ∞ Z)
      (oZ : Manifold.Orientation (𝓡 3) Z) (E : AnalyticDiagram oZ)
      (t : Manifold.VectorFieldClass (𝓡 3) Z) (y : E.Generator) (q : ℚ),
      IsRationalHomologySphere (𝓡 3) Z ∧ 0 < E.genus ∧ y ∈ E.spinGenerators t ∧
        HasTriangleDegree D E x y q := by
  obtain ⟨hS, ha, hb, hab⟩ := isAttachingFamily_diagram D
  have : CompactSpace D.Surface := hS.compactSpace
  have hd : 0 < D.genus + 1 - 1 := by omega
  -- the dual system
  obtain ⟨c, hc, hdual, hdis, hadm⟩ := exists_dual_partner hS hb (F := fun _ : Unit => D.lower)
    (fun _ => ha) (fun _ => isTransversePair_comm hab) (finite_circleSet_inter ha hb hab)
  have hac := (hadm ()).symm
  have hT : IsPointedTriple D.lower D.upper c D.basepoint :=
    ⟨hS, ha, hb, hc, hab, hac.transverse, hdual.transverse, disjoint_iff_inter_eq_empty.1 hdis⟩
  -- the diagram of the outer pair
  obtain ⟨Z, _, _, _, _, _, _, oZ, E₀, hZ, hgen, u, hu, hul, huu, huz⟩ :=
    hac.exists_realisation hS (Or.inl rfl)
  obtain ⟨T, _, _, _, _, φ, hφ, hsphere⟩ := exists_diffeomorph_generic_of_isOfType hS
    (finite_circleSet_inter ha hc hac.transverse)
  have hE : IsRelocation (g := D.genus) E₀ (φ.symm.trans u) (fun i => φ ∘ D.lower i)
      (fun i => φ ∘ c i) (φ D.basepoint) :=
    { genus_eq := hgen
      det_pos := fun x => BP.det_mfderiv_comp_pos (f := φ.symm) (g := u)
        (φ.symm.mdifferentiable (by simp) x) (u.mdifferentiable (by simp) _)
        (BP.det_mfderiv_symm_pos φ hφ x) (by simpa using hu _)
      lower_isSmoothEmbedding := fun i => isSmoothEmbedding_comp_surfaceDiffeomorph φ (ha.1 i)
      upper_isSmoothEmbedding := fun i => isSmoothEmbedding_comp_surfaceDiffeomorph φ (hc.1 i)
      lower_range := by simpa [comp_def] using hul
      upper_range := by simpa [comp_def] using huu
      basepoint_eq := by simpa using huz
      sphere_eq_const := hsphere D.lower c ha.2.1 fun i j p hp =>
        ⟨mem_iUnion.2 ⟨i, hp.1⟩, mem_iUnion.2 ⟨j, hp.2⟩⟩ }
  -- a generator of it and its structure
  obtain ⟨v, hva, p, hp, rfl⟩ := exists_mem_torus_of_det_ne_zero hac.det_ne_zero
  obtain ⟨q, hq, hqp⟩ := hva
  obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff q p).1 hqp
  let y : hE.diagram.Generator := ⟨SymmetricProductSpace.mk (φ ∘ p),
    ⟨φ ∘ q, fun i => by
      obtain ⟨t, ht⟩ := hq i
      exact ⟨t, congrArg φ ht⟩, (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨σ, by
        rw [comp_assoc, hσ]⟩⟩,
    ⟨φ ∘ p, fun i => by
      obtain ⟨t, ht⟩ := hp i
      exact ⟨t, congrArg φ ht⟩, rfl⟩⟩
  obtain ⟨t, ht, -⟩ := SpinClass.existsUnique_mem_spinGenerators hE.diagram y
  -- the class of triangles
  obtain ⟨θ, ψ, F, r, h2, htop, hF, hr⟩ := exists_dualShift hd hT hdual x.2
    ⟨⟨q, hq, hqp⟩, p, hp, rfl⟩ fun θ hθ ψ =>
      exists_chernSquare_of_isTorsionAt (E := AnalyticBridge.pointed D hd) (m := (0 : Fin 1)) rfl hd
        hT hdual hac.det_ne_zero (isTorsionAt_of_mem_spinGenerators hs D hd hx) hθ ψ
  exact ⟨Z, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, oZ,
    hE.diagram, t, y, _, hZ, hg, ht, φ, rfl, c, _, θ, p, ψ, r, F, ⟨hφ, rfl, rfl⟩,
    fun i u => (φ.symm_apply_apply _).symm, rfl, h2, htop, hF, hr, rfl⟩

end AdditionalLemmas.AbsoluteGrading

end
