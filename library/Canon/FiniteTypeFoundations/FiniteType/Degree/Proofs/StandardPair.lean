/-
The pair of the cap of genus three and its surgery along the standard Y-graph.
-/
import Canon.FiniteTypeFoundations.Cobordism.Composition
import Canon.Lemmas.Clasper.RestrictOpens
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.StandardPair.CapPiece
import Canon.Lemmas.FiniteTypeFoundations.Topology.SurgeryExists
import Canon.Lemmas.FiniteTypeFoundations.Topology.YSurgeryLagrangian

/-!
# The standard pair

The flat Y-clasper, read in the cap of genus three through the placement of the handlebody, is a
Y-graph whose three leaves run once round the three handles.  The cap and the result of the
surgery along it are the two Lagrangian classes `pairE` and `pairY` through which surgeries along
Y-graphs factor.

## Main definitions and results

* `FiniteTypeFoundations.standardTube`: the six solid tori, in the piece `capPiece` of the cap.
* `FiniteTypeFoundations.exists_standardClasper`: they belong to a Y-graph.
* `FiniteTypeFoundations.pairCobordism`, `FiniteTypeFoundations.pairE`,
  `FiniteTypeFoundations.pairY`: the pair.
-/

open Set Clasper TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace FiniteTypeFoundations

/-- The reading in space preserves orientation. -/
theorem preservesAt_toSpace (x : ℝ × ℂ) :
    stdOr.PreservesAt (Manifold.Orientation.euclidean 3) toSpace x := by
  have h : (0 : ℝ) < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      (fun i => toSpace (Manifold3.realComplexBasis i)) := by
    rw [Module.Basis.det_apply, Matrix.det_fin_three]
    simp [Module.Basis.toMatrix_apply, Manifold3.realComplexBasis_zero,
      Manifold3.realComplexBasis_one, Manifold3.realComplexBasis_two]
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3)
    Manifold3.finrank_real_prod_complex finrank_euclideanSpace_fin Manifold3.realComplexBasis
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis Manifold3.stdOrientationRealComplex_eq
    (Module.Basis.orientation_reindex _ _).symm (lt_of_lt_of_eq h (congrArg _ (funext fun i => ?_)))
  rw [mfderiv_eq_fderiv, toSpace.fderiv]
  rfl

/-- The region of the handlebody has a point. -/
instance : Nonempty handlebodyRegion :=
  ⟨⟨_, !₂[0, 0, -1 / 2], lowerBoxInterior_subset_interior (by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> norm_num), rfl⟩⟩

/-- A point of the image of the inside of the handlebody lies in the region. -/
theorem toSpace_mem_handlebodyRegion {x : ℝ × ℂ}
    (hx : x ∈ handlebodyPlacement '' interior (standardHandlebody 3)) :
    toSpace x ∈ handlebodyRegion := by
  obtain ⟨q, hq, rfl⟩ := hx
  exact ⟨q, hq, rfl⟩

/-- **A standard solid torus**: that of the flat Y-clasper at the node (`c.1 = false`) or round
the leaf (`c.1 = true`) at the slot `c.2`, in the piece of the cap. -/
def standardTube (c : Bool × Fin 3) : ℝ × ℂ → capPiece.space.carrier :=
  opensLift handlebodyRegion (toSpace ∘ flatYTube c)

/-- **The standard solid tori belong to a Y-graph** of the piece of the cap. -/
theorem exists_standardClasper :
    ∃ (G : GraphClasper capPiece.space.orientation (∅ : Set capPiece.space.carrier))
      (U : Set capPiece.space.carrier) (σ : Fin G.numEdges × Bool ≃ Bool × Fin 3),
      G.IsYGraph ∧ G.IsSurgeryTube U fun x => standardTube (σ x) := by
  obtain ⟨S, hinj, hsm, hor, hmaps, hfix⟩ := exists_handlebodySqueeze
  have hsub := flatYDomain_subset_flatYPunctured
  have hmem : ∀ y ∈ flatYDomain, (toSpace ∘ S) y ∈ handlebodyRegion := fun y hy =>
    toSpace_mem_handlebodyRegion (hmaps (hsub hy))
  have hts : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ toSpace := toSpace.contDiff.contMDiff
  have hg : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (toSpace ∘ S) flatYDomain :=
    hts.comp_contMDiffOn (hsm.mono hsub)
  obtain ⟨G, σ, hY, hκ⟩ := exists_isYGraph_isSurgeryTube
    (o := capPiece.space.orientation) (J := opensLift handlebodyRegion (toSpace ∘ S))
    (fun a ha b hb e => hinj (hsub ha) (hsub hb) (toSpace.injective
      ((coe_opensLift (hmem a ha)).symm.trans
        ((congrArg Subtype.val e).trans (coe_opensLift (hmem b hb))))))
    (contMDiffOn_opensLift hg hmem) fun y hy =>
      preservesAt_opensLift isOpen_flatYDomain hy hg hmem
        ((preservesAt_toSpace (S y)).comp (hor y (hsub hy))
          (hts.mdifferentiableAt (by simp))
          ((hsm.contMDiffAt (isOpen_flatYPunctured.mem_nhds (hsub hy))).mdifferentiableAt
            (by simp)))
  have e : (fun x => standardTube (σ x)) =
      fun x => opensLift handlebodyRegion (toSpace ∘ S) ∘ flatYTube (σ x) :=
    funext fun x => funext fun q => congrArg
      (fun z => Function.invFun (Subtype.val : handlebodyRegion → Space) (toSpace z))
      (hfix (flatYTube_mem_flatYTubeRegion (σ x) q)).symm
  exact ⟨G, opensLift handlebodyRegion (toSpace ∘ S) '' flatYDomain, σ, hY, e ▸ hκ⟩

/-- The standard solid tori are framed solid tori. -/
theorem isFramedTubes_standardTube :
    IsFramedTubes capPiece.space.orientation standardTube := by
  obtain ⟨G, U, σ, -, hκ⟩ := exists_standardClasper
  obtain ⟨-, hc, hor, hinj⟩ := hκ.isFramedTubes
  have e : ∀ c, standardTube c = standardTube (σ (σ.symm c)) := fun c =>
    congrArg standardTube (σ.apply_symm_apply c).symm
  refine ⟨inferInstance, fun c => e c ▸ hc (σ.symm c), fun c q hq => e c ▸ hor (σ.symm c) q hq,
    fun c c' q hq q' hq' => ?_⟩
  rw [e c, e c', hinj (σ.symm c) (σ.symm c') q hq q' hq', σ.symm.injective.eq_iff]

/-- **The cobordism of the pair**: the cap reglued along the standard solid tori. -/
def pairCobordism : Cobordism 3 0 :=
  (capCobordism.exists_isSurgeryAlong capPiece isFramedTubes_standardTube).choose

theorem isSurgeryAlong_pairCobordism :
    capCobordism.IsSurgeryAlong capPiece standardTube pairCobordism :=
  (capCobordism.exists_isSurgeryAlong capPiece isFramedTubes_standardTube).choose_spec

/-- It is the result of surgery along a Y-graph of the cap. -/
theorem isYGraphSurgery_pairCobordism : capCobordism.IsYGraphSurgery pairCobordism := by
  obtain ⟨G, U, σ, hY, hκ⟩ := exists_standardClasper
  exact ⟨capPiece, G, hY, U, _, hκ, isSurgeryAlong_pairCobordism.reindex σ⟩

theorem isLagrangian_pairCobordism : pairCobordism.IsLagrangian :=
  isYGraphSurgery_pairCobordism.isLagrangian isLagrangian_capCobordism

/-- The first class of the pair: the cap of genus three. -/
def pairE : LagrangianClass 3 0 := LagrangianClass.mk capCobordism isLagrangian_capCobordism

/-- The second class of the pair: the cap reglued along the standard Y-graph. -/
def pairY : LagrangianClass 3 0 := LagrangianClass.mk pairCobordism isLagrangian_pairCobordism

end FiniteTypeFoundations

end
