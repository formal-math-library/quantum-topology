/-
From a diagram of a rational homology sphere to a generator with torsion.
-/
import Canon.Lemmas.AdditionalLemmas.AbsoluteGrading.Proofs.Triangle

/-!
# A triangle from a rational homology sphere

Let `x` be a generator of a diagram `D` in a structure with torsion first Chern class.  The upper
system of `D` has a dual one that meets the lower system with non-singular intersection numbers.
The lower and the dual system give a diagram of a rational homology sphere, and the two-handles
that lead from it to `D` have a class of triangles which ends at `x`.

## Main results

* `AdditionalLemmas.AbsoluteGrading.exists_hasTriangleDegree_from`: a triangle from a rational homology
  sphere.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer FloerAnalysis Manifold3
open FloerTheory.AbsoluteGrading FloerTheory.GradingAgreement FloerTheory.GradingDefect

noncomputable section

namespace AdditionalLemmas.AbsoluteGrading

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- **A triangle from a rational homology sphere** to a given generator of a structure with torsion
first Chern class. -/
theorem exists_hasTriangleDegree_from (D : AnalyticDiagram o) (hg : 0 < D.genus)
    {s : Manifold.VectorFieldClass (𝓡 3) Y} (hs : HasTorsionChernClass o s) {x : D.Generator}
    (hx : x ∈ D.spinGenerators s) :
    ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : T2Space Z) (_ : CompactSpace Z)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z) (_ : IsManifold (𝓡 3) ∞ Z)
      (oZ : Manifold.Orientation (𝓡 3) Z) (E : AnalyticDiagram oZ)
      (t : Manifold.VectorFieldClass (𝓡 3) Z) (y : E.Generator) (q : ℚ),
      IsRationalHomologySphere (𝓡 3) Z ∧ 0 < E.genus ∧ y ∈ E.spinGenerators t ∧
        HasTriangleDegree E D y x q := by
  obtain ⟨hS, ha, hb, hab⟩ := isAttachingFamily_diagram D
  have : CompactSpace D.Surface := hS.compactSpace
  have hd : 0 < D.genus + 1 - 1 := by omega
  -- the dual system
  obtain ⟨c, hc, hdual, hdis, hadm⟩ := exists_dual_partner hS hb (F := fun _ : Unit => D.lower)
    (fun _ => ha) (fun _ => isTransversePair_comm hab) (finite_circleSet_inter ha hb hab)
  have hac := (hadm ()).symm
  -- the diagrams of both pairs on one surface
  obtain ⟨Z, _, _, _, _, _, _, oZ, E₀, hZ, hgen, u, hu, hul, huu, huz⟩ :=
    hac.exists_realisation hS (Or.inl rfl)
  obtain ⟨T, _, _, _, _, φ, hφ, hsphere⟩ := exists_diffeomorph_generic_of_isOfType hS
    ((finite_circleSet_inter ha hb hab).union (finite_circleSet_inter ha hc hac.transverse))
  have hφ' := BP.det_mfderiv_symm_pos φ hφ
  have hD : IsRelocation (g := D.genus) D φ.symm (fun i => φ ∘ D.lower i)
      (fun i => φ ∘ D.upper i) (φ D.basepoint) :=
    { genus_eq := rfl
      det_pos := hφ'
      lower_isSmoothEmbedding := fun i => isSmoothEmbedding_comp_surfaceDiffeomorph φ (ha.1 i)
      upper_isSmoothEmbedding := fun i => isSmoothEmbedding_comp_surfaceDiffeomorph φ (hb.1 i)
      lower_range := by simp [comp_def]
      upper_range := by simp [comp_def]
      basepoint_eq := φ.symm_apply_apply _
      sphere_eq_const := hsphere D.lower D.upper ha.2.1 fun i j p hp =>
        Or.inl ⟨mem_iUnion.2 ⟨i, hp.1⟩, mem_iUnion.2 ⟨j, hp.2⟩⟩ }
  have hE : IsRelocation (g := D.genus) E₀ (φ.symm.trans u) (fun i => φ ∘ D.lower i)
      (fun i => φ ∘ c i) (φ D.basepoint) :=
    { genus_eq := hgen
      det_pos := fun x => BP.det_mfderiv_comp_pos (f := φ.symm) (g := u)
        (φ.symm.mdifferentiable (by simp) x) (u.mdifferentiable (by simp) _) (hφ' x)
        (by simpa using hu _)
      lower_isSmoothEmbedding := fun i => isSmoothEmbedding_comp_surfaceDiffeomorph φ (ha.1 i)
      upper_isSmoothEmbedding := fun i => isSmoothEmbedding_comp_surfaceDiffeomorph φ (hc.1 i)
      lower_range := by simpa [comp_def] using hul
      upper_range := by simpa [comp_def] using huu
      basepoint_eq := by simpa using huz
      sphere_eq_const := hsphere D.lower c ha.2.1 fun i j p hp =>
        Or.inr ⟨mem_iUnion.2 ⟨i, hp.1⟩, mem_iUnion.2 ⟨j, hp.2⟩⟩ }
  -- the generators
  obtain ⟨⟨p, -, hp⟩, -⟩ := x.2
  obtain ⟨⟨_, hx'⟩, rfl, hxs⟩ := hD.exists_mem_spinGenerators hx (p := φ ∘ p) (π := Equiv.refl _)
    (by simpa using hp)
  obtain ⟨-, hA, hB, hAB⟩ := isAttachingFamily_diagram hD.diagram
  obtain ⟨hT, -, hC, hAC⟩ := isAttachingFamily_diagram hE.diagram
  have hdet := (isRationalHomologySphere_iff_det_ne_zero hE.diagram rfl (Homeomorph.refl T) hA hC
    hAC (fun _ => rfl) fun _ => rfl).1 hZ
  obtain ⟨v, hv⟩ := exists_mem_torus_of_det_ne_zero hdet
  let y : hE.diagram.Generator := ⟨v, hv⟩
  obtain ⟨t, ht, -⟩ := SpinClass.existsUnique_mem_spinGenerators hE.diagram y
  -- the triple
  have hdual' := (hdual.diffeomorph_comp (fun i => (hb.1 i).contMDiff)
    (fun i => (hc.1 i).contMDiff) φ).symm
  have h3 : IsPointedTriple (fun i => φ ∘ D.lower i) (fun i => φ ∘ c i) (fun i => φ ∘ D.upper i)
      (φ D.basepoint) := ⟨hT, hA, hC, hB, hAC, hAB, hdual'.transverse, by
    rw [HS.circleSet_diffeomorph_comp, HS.circleSet_diffeomorph_comp,
      HS.circleSet_diffeomorph_comp, ← image_inter (f := ⇑φ) φ.injective,
      ← image_inter (f := ⇑φ) φ.injective, inter_right_comm, disjoint_iff_inter_eq_empty.1 hdis,
      image_empty]⟩
  -- the class of triangles
  obtain ⟨θ, ψ, F, r, h2, htop, hF, hr⟩ := exists_dualShift hd h3 hdual' hv hx' fun θ _ ψ =>
    exists_chernSquare_of_far h3 hd hdual' hdet hx' (fun γ μ n hμ hn => by
      have h := isTorsionAt_of_mem_spinGenerators hs hD.diagram hd hxs (μ - 2 * n)
        ⟨γ, μ, fun _ => n, hμ, fun _ => hn, by simp [maslovDifference]⟩
      omega) ψ
  exact ⟨Z, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, oZ,
    hE.diagram, t, y, _, hZ, hg, ht, φ.symm, rfl, _, _, θ, _, ψ, r, F,
    ⟨hφ', hD.lower_range, hD.basepoint_eq⟩, fun _ _ => rfl, by simpa using hp, h2, htop, hF, hr,
    rfl⟩

end AdditionalLemmas.AbsoluteGrading

end
