import Canon.HigherCat.SingularAction
import Canon.Lemmas.CobordismGeneral.GeneralLinear.Basic
import Canon.Lemmas.CobordismGeneral.GeneralLinear.ConstantStructure
import Canon.Lemmas.Topology.VectorBundleSum
import Mathlib.Topology.UnitInterval

/-!
# Scaling structures on trivial families to constant ones

The structures on a trivial family `ℝ^n × U → U` with a contraction of `U` to a point `u₀` deform,
equivariantly for the general linear group, to the constant structures of their values at
`(0, u₀)`, by scaling the coordinate of the fibre.

## Main definitions

* `CobordismGeneral.frameStructureMap U`: the constant structures of frames, as a continuous map.
* `CobordismGeneral.scaleStructure c`: the deformation along a homotopy `c` of the parameters.

## Main results

* `CobordismGeneral.continuous_familyStructure`: continuity of a family of structures.
* `CobordismGeneral.frameStructure_smul`: the constant structures of frames are equivariant along
  the inclusion of the orthogonal group in the general linear group.
* `CobordismGeneral.familyStructure_smul_left_injective`: the general linear group acts freely.
* `CobordismGeneral.scaleStructure_smul`, `CobordismGeneral.scaleStructure_zero`,
  `CobordismGeneral.scaleStructure_one`: the deformation is equivariant, from the constant
  structure of the value at `(0, u₀)` to the identity.
-/

open Bundle HigherBord CategoryTheory HigherCat
open scoped unitInterval

namespace CobordismGeneral

variable {X : Type} [TopologicalSpace X] {n : ℕ} {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  {U : Type} [TopologicalSpace U]

section Continuity

/-- A family of structures is continuous when the values of their maps of total spaces depend
continuously on the parameter and the tangent vector together. -/
theorem continuous_familyStructure {Y : Type*} [TopologicalSpace Y]
    {f : Y → FamilyStructure n E U}
    (h : Continuous fun q : Y × ((EuclideanSpace ℝ (Fin n) × U) × EuclideanSpace ℝ (Fin n)) =>
      (f q.1).toContinuousMap q.2) :
    Continuous f :=
  continuous_induced_rng.2 (ContinuousMap.continuous_of_continuous_uncurry _ h)

/-- The base point and the image of a tangent vector of a structure at a point depend
continuously on the structure. -/
theorem continuous_familyStructure_apply (q : EuclideanSpace ℝ (Fin n) × U)
    (w : EuclideanSpace ℝ (Fin n)) :
    Continuous fun Φ : FamilyStructure n E U =>
      (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (Φ.base q) (Φ.triv q w) :
        TotalSpace (EuclideanSpace ℝ (Fin n)) E) := by
  have h : Continuous (FamilyStructure.toContinuousMap : FamilyStructure n E U → _) :=
    continuous_induced_dom
  exact (ContinuousEvalConst.continuous_eval_const (q, w)).comp h

end Continuity

section Action

/-- The general linear group acts freely on the structures on a nonempty family. -/
theorem familyStructure_smul_left_injective [Nonempty U] (Φ : FamilyStructure n E U) :
    Function.Injective fun g : Matrix.GeneralLinearGroup (Fin n) ℝ => g • Φ := by
  intro g g' e
  obtain ⟨u⟩ := ‹Nonempty U›
  refine inv_injective (Units.ext (Matrix.toLpLin 2 2 |>.injective (LinearMap.ext fun w => ?_)))
  have e' : (g • Φ).toContinuousMap ((0, u), w) = (g' • Φ).toContinuousMap ((0, u), w) :=
    DFunLike.congr_fun (congrArg FamilyStructure.toContinuousMap e) ((0, u), w)
  change Φ.toContinuousMap ((generalLinearEquiv g⁻¹ 0, u), generalLinearEquiv g⁻¹ w) =
    Φ.toContinuousMap ((generalLinearEquiv g'⁻¹ 0, u), generalLinearEquiv g'⁻¹ w) at e'
  rw [map_zero, map_zero] at e'
  exact (Φ.triv (0, u)).injective (TotalSpace.mk_injective _ e')

/-- The simplices of the general linear group act freely on those of the structures on a
nonempty family. -/
theorem smulApp_familyStructure_injective [Nonempty U] [LocallyCompactSpace U]
    (c : SimplexCategoryᵒᵖ)
    (p : (ContinuousMap.yonedaPresheaf extSimplexTop (FamilyStructure n E U)).obj c) :
    Function.Injective fun g : (ContinuousMap.yonedaPresheaf extSimplexTop
        (Matrix.GeneralLinearGroup (Fin n) ℝ)).obj c =>
      smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))
        (ContinuousMap.yonedaPresheaf extSimplexTop (FamilyStructure n E U)) g p := by
  intro g g' e
  let a : C(ExtSimplex c.unop.len, Matrix.GeneralLinearGroup (Fin n) ℝ) := g
  let a' : C(ExtSimplex c.unop.len, Matrix.GeneralLinearGroup (Fin n) ℝ) := g'
  let q : C(ExtSimplex c.unop.len, FamilyStructure n E U) := p
  refine ContinuousMap.ext fun s => ?_
  have es : a s • q s = a' s • q s :=
    congrArg (fun f : C(ExtSimplex c.unop.len, FamilyStructure n E U) => f s) e
  exact familyStructure_smul_left_injective (q s) es

variable [FiberBundle (EuclideanSpace ℝ (Fin n)) E]

/-- A matrix takes a constant structure to the constant structure precomposed with its
inverse. -/
theorem smul_constStructure (g : Matrix.GeneralLinearGroup (Fin n) ℝ) (x : X)
    (L : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] E x) :
    g • constStructure U x L = constStructure U x ((generalLinearEquiv g⁻¹).trans L) :=
  FamilyStructure.toContinuousMap_injective rfl

/-- The constant structure of a frame sends a tangent vector to the combination of the vectors
of the frame with its coordinates. -/
theorem frameStructure_toContinuousMap_apply (p : OrthonormalFrameB n E)
    (z : (EuclideanSpace ℝ (Fin n) × U) × EuclideanSpace ℝ (Fin n)) :
    (frameStructure U p).toContinuousMap z =
      TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) p.proj (∑ i, z.2 i • p.basis i) :=
  congrArg (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) p.proj) (p.basis.sum_repr_symm z.2).symm

/-- The constant structures of frames carry the action of an orthogonal matrix to that of the
same invertible matrix. -/
theorem frameStructure_smul (h : Matrix.orthogonalGroup (Fin n) ℝ)
    (p : OrthonormalFrameB n E) :
    frameStructure U (h • p) = orthogonalToGLHom n h • frameStructure U p := by
  refine FamilyStructure.toContinuousMap_injective (ContinuousMap.ext fun z => ?_)
  change _ = (frameStructure U p).toContinuousMap
    ((generalLinearEquiv (orthogonalToGLHom n h)⁻¹ z.1.1, z.1.2),
      generalLinearEquiv (orthogonalToGLHom n h)⁻¹ z.2)
  rw [frameStructure_toContinuousMap_apply, frameStructure_toContinuousMap_apply]
  refine congrArg (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) p.proj)
    ((sum_smul_rotateBasis h p.basis fun i => z.2 i).trans ?_)
  exact Finset.sum_congr rfl fun i _ => congrArg (· • p.basis i) rfl

variable [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

variable (U) in
/-- The constant structures of orthonormal frames, as a continuous map. -/
noncomputable def frameStructureMap : C(OrthonormalFrameB n E, FamilyStructure n E U) :=
  ⟨frameStructure U, continuous_familyStructure <| by
    have h := continuous_totalSpace_sum_smul (F := EuclideanSpace ℝ (Fin n)) (E := E)
      (Y := OrthonormalFrameB n E ×
        ((EuclideanSpace ℝ (Fin n) × U) × EuclideanSpace ℝ (Fin n)))
      (Finset.univ : Finset (Fin n)) (f := fun q => q.1.proj)
      (OrthonormalFrameB.continuous_proj.comp continuous_fst)
      (c := fun i q => q.2.2 i) (v := fun i q => q.1.basis i)
      (fun i _ => (PiLp.continuous_apply 2 _ i).comp (continuous_snd.comp continuous_snd))
      (fun i _ => (OrthonormalFrameB.continuous_basis_apply i).comp continuous_fst)
    exact h.congr fun q => (frameStructure_toContinuousMap_apply q.1 q.2).symm⟩

variable (U) in
/-- The map of simplices of the constant structures of frames is semilinear along the inclusion
of the orthogonal group in the general linear group. -/
theorem isSemilinear_frameStructureMap [LocallyCompactSpace U] :
    IsSemilinear (orthogonalToGL n)
      (extSing.map (frameStructureMap U : C(OrthonormalFrameB n E, FamilyStructure n E U))) :=
  fun _ _ _ => ContinuousMap.ext fun _ => frameStructure_smul _ _

end Action

section Scaling

variable [LocallyCompactSpace U]

/-- The deformation of the structures along a homotopy `c` of the parameters: at time `t` a
structure is pulled back along `(v, u) ↦ (t v, c (t, u))`, the tangent vectors being kept. -/
noncomputable def scaleStructure (c : C(I × U, U)) :
    C(I × FamilyStructure n E U, FamilyStructure n E U) where
  toFun q :=
    ⟨⟨⟨fun p => q.2.base ((q.1 : ℝ) • p.1, c (q.1, p.2)),
        q.2.base.continuous.comp (((continuous_fst).const_smul (q.1 : ℝ)).prodMk
          (c.continuous.comp (continuous_const.prodMk continuous_snd)))⟩,
      fun p => q.2.triv ((q.1 : ℝ) • p.1, c (q.1, p.2))⟩,
      isInducing_graph_comp q.2.2 (((continuous_fst).const_smul (q.1 : ℝ)).prodMk
        (c.continuous.comp (continuous_const.prodMk continuous_snd)))⟩
  continuous_toFun := by
    refine continuous_familyStructure ?_
    have hev : Continuous fun q : FamilyStructure n E U ×
        ((EuclideanSpace ℝ (Fin n) × U) × EuclideanSpace ℝ (Fin n)) =>
        q.1.toContinuousMap q.2 := by
      have h : Continuous (FamilyStructure.toContinuousMap : FamilyStructure n E U → _) :=
        continuous_induced_dom
      exact ContinuousEval.continuous_eval.comp ((h.comp continuous_fst).prodMk continuous_snd)
    have hκ : Continuous fun q : (I × FamilyStructure n E U) ×
        ((EuclideanSpace ℝ (Fin n) × U) × EuclideanSpace ℝ (Fin n)) =>
        (q.1.2, (((q.1.1 : ℝ) • q.2.1.1, c (q.1.1, q.2.1.2)), q.2.2)) := by fun_prop
    exact hev.comp hκ

/-- The deformation pulls a structure back along the scaled parameters. -/
theorem scaleStructure_toContinuousMap_apply (c : C(I × U, U)) (t : I)
    (Φ : FamilyStructure n E U)
    (z : (EuclideanSpace ℝ (Fin n) × U) × EuclideanSpace ℝ (Fin n)) :
    (scaleStructure c (t, Φ)).toContinuousMap z =
      Φ.toContinuousMap (((t : ℝ) • z.1.1, c (t, z.1.2)), z.2) :=
  rfl

/-- The deformation commutes with the general linear group. -/
theorem scaleStructure_smul (c : C(I × U, U)) (t : I)
    (g : Matrix.GeneralLinearGroup (Fin n) ℝ) (Φ : FamilyStructure n E U) :
    scaleStructure c (t, g • Φ) = g • scaleStructure c (t, Φ) := by
  refine FamilyStructure.toContinuousMap_injective (ContinuousMap.ext fun z => ?_)
  change Φ.toContinuousMap ((generalLinearEquiv g⁻¹ ((t : ℝ) • z.1.1), c (t, z.1.2)),
      generalLinearEquiv g⁻¹ z.2) =
    Φ.toContinuousMap (((t : ℝ) • generalLinearEquiv g⁻¹ z.1.1, c (t, z.1.2)),
      generalLinearEquiv g⁻¹ z.2)
  rw [map_smul]

/-- At time one the deformation is the identity, when the homotopy of the parameters is. -/
theorem scaleStructure_one {c : C(I × U, U)} (hc : ∀ u, c (1, u) = u)
    (Φ : FamilyStructure n E U) : scaleStructure c (1, Φ) = Φ := by
  refine FamilyStructure.toContinuousMap_injective (ContinuousMap.ext fun z => ?_)
  rw [scaleStructure_toContinuousMap_apply, hc, Set.Icc.coe_one, one_smul]

/-- At time zero the deformation gives the constant structure of the value at `(0, u₀)`, when
the homotopy of the parameters is constant at `u₀` there. -/
theorem scaleStructure_zero [FiberBundle (EuclideanSpace ℝ (Fin n)) E] {c : C(I × U, U)}
    {u₀ : U} (hc : ∀ u, c (0, u) = u₀) (Φ : FamilyStructure n E U) :
    scaleStructure c (0, Φ) = constStructure U (Φ.base (0, u₀)) (Φ.triv (0, u₀)) := by
  refine FamilyStructure.toContinuousMap_injective (ContinuousMap.ext fun z => ?_)
  rw [scaleStructure_toContinuousMap_apply, hc, Set.Icc.coe_zero, zero_smul]
  rfl

end Scaling

end CobordismGeneral
