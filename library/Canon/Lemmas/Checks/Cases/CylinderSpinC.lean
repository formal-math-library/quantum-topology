/-
The cylinder over a rational homology sphere is a rational homology cobordism with a Spin^c
structure over every class of vector fields.
-/
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.Bordism.SphereLagrangian
import Canon.Lemmas.Checks.UncollaredBordism
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Geometry.PairClass
import Canon.Lemmas.FloerAnalysis.EN.RiemannianMetric
import Canon.Lemmas.HeegaardFloer.SphereRationalHomology
import Canon.Lemmas.Manifold.FramingOrientation
import Canon.Lemmas.Manifold.QuaternionFrame
import Canon.Lemmas.Skein.SurfaceChart
import Canon.Lemmas.SpinTQFT.Rigid.ProductFrame

/-!
# Cylinders as rational homology cobordisms

A vector field without zeros on a closed oriented three-manifold `M` and the unit field of the
segment span a plane field of the cylinder `[0, 1] × M`.  The almost complex structure that turns
the second into the first has the field as its positive normal along every slice.  So every class
of fields on `M` is the restriction of one `Spin^c` structure of the cylinder to both ends.  The
hypotheses on a cobordism in the invariance of correction terms
(`FloerAnalysis.correctionTerm_eq_of_rationalHomologyCobordism`) are met by the cylinder over the
three-sphere, all at once.

## Main results

* `Checks.CylinderSpinC.exists_restrictsTo`: the structures of the cylinder.
* `Checks.CylinderSpinC.isRationalHomologyCobordism`: the cylinder over a connected manifold.
* `Checks.CylinderSpinC.exists_case`: the three-sphere.
-/

open Set Module Manifold FloerAnalysis BordismB
open FloerTheory.NegativeDefinite.SpinC
open CategoryTheory AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace Checks.CylinderSpinC

variable (M : BordismB.ClosedOrientedManifold 3)

/-- The differential of the identity of the product `[0, 1] × M`, onto the cylinder. -/
def lift (p : Icc (0 : ℝ) 1 × M.carrier) :
    EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) (cylinderDiffeomorph M).symm p

/-- The vectors `(a, v)` of the product `[0, 1] × M` as a field of the cylinder. -/
def field (a : ∀ t : Icc (0 : ℝ) 1, TangentSpace (𝓡∂ 1) t)
    (v : ∀ y : M.carrier, TangentSpace (𝓡 3) y) (x : (cylinder M).carrier) :
    TangentSpace (𝓡∂ 4) x :=
  lift M (cylinderDiffeomorph M x)
    (a (cylinderDiffeomorph M x).1, v (cylinderDiffeomorph M x).2)

variable {M}

/-- Continuous fields give a continuous field. -/
theorem continuous_field {a : ∀ t : Icc (0 : ℝ) 1, TangentSpace (𝓡∂ 1) t}
    {v : ∀ y : M.carrier, TangentSpace (𝓡 3) y}
    (ha : Continuous fun t => (⟨t, a t⟩ : TangentBundle (𝓡∂ 1) (Icc (0 : ℝ) 1)))
    (hv : Continuous fun y => (⟨y, v y⟩ : TangentBundle (𝓡 3) M.carrier)) :
    Continuous fun x => (⟨x, field M a v x⟩ : TangentBundle (𝓡∂ 4) (cylinder M).carrier) := by
  have h : Continuous fun x : (cylinder M).carrier =>
      (equivTangentBundleProd (𝓡∂ 1) (Icc (0 : ℝ) 1) (𝓡 3) M.carrier).symm
        ((⟨(cylinderDiffeomorph M x).1, a (cylinderDiffeomorph M x).1⟩ :
          TangentBundle (𝓡∂ 1) (Icc (0 : ℝ) 1)),
        (⟨(cylinderDiffeomorph M x).2, v (cylinderDiffeomorph M x).2⟩ :
          TangentBundle (𝓡 3) M.carrier)) :=
    (contMDiff_equivTangentBundleProd_symm (n := ∞)).continuous.comp
      ((ha.comp (continuous_fst.comp (cylinderDiffeomorph M).continuous)).prodMk
        (hv.comp (continuous_snd.comp (cylinderDiffeomorph M).continuous)))
  exact ((cylinderDiffeomorph M).symm.contMDiff.continuous_tangentMap (by simp)).comp h

/-- The differential of the identity of the product is injective. -/
theorem injective_lift (p : Icc (0 : ℝ) 1 × M.carrier) : Function.Injective (lift M p) :=
  (((cylinderDiffeomorph M).symm.isLocalDiffeomorph p).bijective_mfderiv (by simp)).1

/-- The unit field of the segment has no zero. -/
theorem one_ne_zero_icc (t : Icc (0 : ℝ) 1) : (1 : TangentSpace (𝓡∂ 1) t) ≠ 0 := fun h => by
  have := congrArg (mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) t) h
  rw [mfderiv_subtypeVal_Icc_one, map_zero] at this
  exact one_ne_zero (α := ℝ) this

/-- A vector of the segment and a vector of `M` are independent. -/
theorem linearIndependent_lift (p : Icc (0 : ℝ) 1 × M.carrier) {u : EuclideanSpace ℝ (Fin 1)}
    {w : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0) (hw : w ≠ 0) :
    LinearIndependent ℝ ![lift M p (u, 0), lift M p (0, w)] := by
  refine LinearIndependent.pair_iff.2 fun s t h => ?_
  rw [← map_smul, ← map_smul, ← map_add] at h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (injective_lift p (h.trans (map_zero _).symm))
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, zero_add, Prod.fst_zero,
    Prod.snd_zero] at h1 h2
  exact ⟨(smul_eq_zero.1 h1).resolve_right hu, (smul_eq_zero.1 h2).resolve_right hw⟩

/-- The unit field of the segment and a field of `M` without zeros are independent. -/
def fields (v : ∀ y : M.carrier, TangentSpace (𝓡 3) y)
    (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v) :
    IndependentFields (cylinder M).carrier where
  points := ∅
  isInterior _ h := absurd h (Finset.notMem_empty _)
  fst := field M (fun _ => 1) 0
  snd := field M 0 v
  continuousOn_fst := (continuous_field Models.Interval.continuous_unitField
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 3) : M.carrier → Type _)
      (IB := 𝓡 3) (n := 0)).continuous).continuousOn
  continuousOn_snd := (continuous_field
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡∂ 1) : Icc (0 : ℝ) 1 → Type _)
      (IB := 𝓡∂ 1) (n := 0)).continuous hv.1).continuousOn
  independent _ _ := linearIndependent_lift _ (one_ne_zero_icc _) (hv.2.1 _)

/-- The orientation of the second factor, from that of a basis of the product. -/
theorem orientation_eq_of_map {E F G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {m n k : ℕ} (hE : finrank ℝ E = m) (hF : finrank ℝ F = n) (hG : finrank ℝ G = k)
    (hk : m + n = k) (hn : finrank ℝ (E × F) = finrank ℝ G) (c : Basis (Fin m) ℝ E)
    (b : Basis (Fin n) ℝ F)
    (L : (E × F) ≃ₗ[ℝ] G) {oF : Orientation ℝ F (Fin (finrank ℝ F))}
    {oG : Orientation ℝ G (Fin (finrank ℝ G))}
    (h : Orientation.reindex ℝ G (finCongr hn) (Orientation.map _ L
      (Orientation.prod (c.reindex (finCongr hE.symm)).orientation oF)) = oG)
    (hB : (((((c.prod b).reindex finSumFinEquiv).map L).reindex (finCongr hk)).reindex
      (finCongr hG.symm)).orientation = oG) :
    (b.reindex (finCongr hF.symm)).orientation = oF := by
  have hp : finrank ℝ (E × F) = m + n := by rw [Module.finrank_prod, hE, hF]
  have e : (((((c.prod b).reindex finSumFinEquiv).map L).reindex (finCongr hk)).reindex
      (finCongr hG.symm)) = ((((c.prod b).reindex finSumFinEquiv).reindex
        (finCongr hp.symm)).map L).reindex (finCongr hn) := by
    refine Basis.eq_of_apply_eq fun i => ?_
    simp only [Basis.reindex_apply, Basis.map_apply]
    rfl
  rw [e, Basis.orientation_reindex, Basis.orientation_map,
    ← Orientation.prod_orientation_reindex_finSumFinEquiv hE hF hp, ← h] at hB
  exact Orientation.eq_of_prod_eq_prod ((Orientation.map _ L).injective
    ((Orientation.reindex ℝ G (finCongr hn)).injective hB))

/-- The vectors of the image of a product basis. -/
theorem map_prod_apply {E F G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] [AddCommGroup G] [Module ℝ G] {m n : ℕ} (c : Basis (Fin m) ℝ E)
    (b : Basis (Fin n) ℝ F) (L : (E × F) ≃ₗ[ℝ] G) :
    (∀ i, ((((c.prod b).reindex finSumFinEquiv).map L).reindex (finCongr rfl))
        (finSumFinEquiv (Sum.inl i)) = L (c i, 0)) ∧
      ∀ i, ((((c.prod b).reindex finSumFinEquiv).map L).reindex (finCongr rfl))
        (finSumFinEquiv (Sum.inr i)) = L (0, b i) := by
  constructor <;> intro i <;>
  simp only [finCongr_refl, Basis.reindex_refl, Basis.map_apply, Basis.reindex_apply,
    Equiv.symm_apply_apply, Basis.prod_apply, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
    LinearMap.coe_inl, LinearMap.coe_inr]

/-- The slice of the cylinder at the time `t`. -/
def slice (M : BordismB.ClosedOrientedManifold 3) (t : Icc (0 : ℝ) 1) (y : M.carrier) :
    (cylinder M).carrier :=
  (cylinderDiffeomorph M).symm (t, y)

/-- The differential of a slice. -/
theorem mfderiv_slice (t : Icc (0 : ℝ) 1) (y : M.carrier) (w : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) (𝓡∂ 4) (slice M t) y w = lift M (t, y) (0, w) := by
  have h := ((cylinderDiffeomorph M).symm.mdifferentiable (by simp) (t, y)).hasMFDerivAt.comp y
    ((hasMFDerivAt_const t y).prodMk (hasMFDerivAt_id y))
  rw [show slice M t = (cylinderDiffeomorph M).symm ∘ fun y => (t, y) from rfl, h.mfderiv]
  rfl

variable (g : Metric4 (cylinder M).carrier)

/-- **Along every slice the field is the positive normal of the structure.** -/
theorem isPositiveNormal_slice (v : ∀ y : M.carrier, TangentSpace (𝓡 3) y)
    (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v) (t : Icc (0 : ℝ) 1) :
    IsPositiveNormal M.orientation (slice M t)
      (pairOfFields (cylinder M).orientation g (fields v hv)).J v := by
  intro y
  set S := pairOfFields (cylinder M).orientation g (fields v hv)
  let u : EuclideanSpace ℝ (Fin 1) := (1 : TangentSpace (𝓡∂ 1) t)
  have hJ : S.J (slice M t y) (lift M (t, y) (u, 0)) = lift M (t, y) (0, v y) :=
    pairOfFields_J_fst (F := fields v hv) (x := slice M t y) (Finset.notMem_empty _)
  have hS := S.isAlmostComplex.2 0 (left_mem_Icc.2 zero_le_one) (slice M t y)
    (Finset.notMem_empty _)
  refine ⟨fun w hw => ?_, fun b hb0 hb => ?_⟩
  · have h : lift M (t, y) (-(u, 0)) = lift M (t, y) (0, w) := by
      rw [map_neg]
      exact (hS.1 _).symm.trans ((congrArg (S.J (slice M t y)) (hJ.trans
        (mfderiv_slice t y (v y)).symm)).trans (hw.trans (mfderiv_slice t y w)))
    exact one_ne_zero_icc t (neg_eq_zero.1 (congrArg Prod.fst (injective_lift _ h)))
  · obtain ⟨A, hA, hAo⟩ := preserves_cylinderDiffeomorph_symm M (t, y)
    obtain ⟨c, hc, hct⟩ := (Manifold.unitFrame t).2
    let c₁ : Basis (Fin 1) ℝ (EuclideanSpace ℝ (Fin 1)) :=
      Basis.reindex c (finCongr finrank_euclideanSpace_fin)
    let L : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3)) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin 4) := A
    let B : Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)) :=
      (((c₁.prod (b : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))).reindex
        finSumFinEquiv).map L).reindex (finCongr rfl)
    have hc₁ : c₁ 0 = u :=
      (Basis.reindex_apply _ _ _).trans (eq_of_heq (Bundle.TotalSpace.mk.inj (hct _)).2).symm
    have hB := map_prod_apply c₁ (b : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) L
    have hB0 : B 0 = lift M (t, y) (u, 0) := (hB.1 0).trans ((hA _).trans (by
      rw [hc₁]
      rfl))
    have hBs : ∀ i : Fin 3, B i.succ = lift M (t, y) (0, b i) := fun i =>
      (congrArg B (Fin.ext (Nat.add_comm _ _))).trans ((hB.2 i).trans (hA _))
    have ho := hS.2 B ((hBs 0).trans ((congrArg (fun w : EuclideanSpace ℝ (Fin 3) =>
      lift M (t, y) (0, w)) hb0).trans (hJ.symm.trans (congrArg (S.J (slice M t y)) hB0.symm))))
      ((hBs 2).trans ((mfderiv_slice t y (b 2)).symm.trans (hb.symm.trans
        (congrArg (S.J (slice M t y)) ((mfderiv_slice t y (b 1)).trans (hBs 1).symm)))))
    have hco : (c₁.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
        (Orientation.icc (0 : ℝ) 1).toFun t := by
      refine Eq.trans (congrArg Basis.orientation (Basis.eq_of_apply_eq fun i => ?_)) hc
      exact (Basis.reindex_apply _ _ _).trans (Basis.reindex_apply _ _ _)
    exact orientation_eq_of_map finrank_euclideanSpace_fin finrank_euclideanSpace_fin
      finrank_euclideanSpace_fin rfl L.finrank_eq c₁ b L (Eq.trans (congrArg (fun o =>
        Orientation.reindex ℝ _ (finCongr L.finrank_eq) (Orientation.map _ L
          (Orientation.prod o (M.orientation.toFun y)))) hco) hAo) ho

/-- The ends of the cylinder are slices. -/
theorem coe_inEnd : ⇑(cylinder M).inEnd = slice M 0 := funext fun y => inEnd_cylinder_apply M y

/-- The outgoing end is a slice as well. -/
theorem coe_outEnd : ⇑(cylinder M).outEnd = slice M 1 := funext fun y => outEnd_cylinder_apply M y

/-- **Every class of fields of `M` is the restriction of one structure of the cylinder to both of
its ends.** -/
theorem exists_restrictsTo (t : VectorFieldClass (𝓡 3) M.carrier) :
    ∃ s : SpinCStructure (cylinder M).orientation,
      RestrictsTo M.orientation (cylinder M).inEnd s t ∧
        RestrictsTo M.orientation (cylinder M).outEnd s t := by
  obtain ⟨⟨v, hv⟩, rfl⟩ := Quotient.exists_rep t
  obtain ⟨g⟩ := exists_riemannianMetric_of_modelWithCorners (I := 𝓡∂ 4)
    (M := (cylinder M).carrier)
  refine ⟨(pairOfFields (cylinder M).orientation g (fields v hv)).spinC,
    ⟨⟨(cylinder M).contMDiff_inEnd, ?_, (cylinder M).injective_mfderiv_inEnd, fun y => ?_⟩,
      _, rfl, v, hv, ?_, rfl⟩,
    ⟨⟨(cylinder M).contMDiff_outEnd, ?_, (cylinder M).injective_mfderiv_outEnd, fun y => ?_⟩,
      _, rfl, v, hv, ?_, rfl⟩⟩
  · exact (cylinder M).isClosedEmbedding_inCollar_zero
  · exact (cylinder M).range_sumElim_ends ▸ ⟨Sum.inl y, rfl⟩
  · exact coe_inEnd (M := M) ▸ isPositiveNormal_slice g v hv 0
  · exact (cylinder M).isClosedEmbedding_outCollar_zero
  · exact (cylinder M).range_sumElim_ends ▸ ⟨Sum.inr y, rfl⟩
  · exact coe_outEnd (M := M) ▸ isPositiveNormal_slice g v hv 1

variable (M)

/-- The cylinder is homotopy equivalent to each of its ends. -/
def endEquiv (i : C(M.carrier, (cylinder M).carrier)) (h : i.Homotopic (cylinder M).inEnd) :
    ContinuousMap.HomotopyEquiv M.carrier (cylinder M).carrier where
  toFun := i
  invFun := cylinderProj M
  left_inv := by
    have := (ContinuousMap.Homotopic.refl (cylinderProj M)).comp h
    rwa [cylinderProj_comp_inEnd] at this
  right_inv := (h.comp (ContinuousMap.Homotopic.refl (cylinderProj M))).trans
    (homotopic_inEnd_comp_cylinderProj M)

/-- The ends as one map. -/
def ends : C(M.carrier ⊕ M.carrier, (cylinder M).carrier) :=
  ⟨Sum.elim (cylinder M).inEnd (cylinder M).outEnd,
    (cylinder M).inEnd.continuous.sumElim (cylinder M).outEnd.continuous⟩

/-- **The cylinder over a connected manifold is a rational homology cobordism**, with a structure
over any class of fields at both ends. -/
theorem isRationalHomologyCobordism [ConnectedSpace M.carrier]
    (t : VectorFieldClass (𝓡 3) M.carrier) :
    ConnectedSpace (cylinder M).carrier ∧
      IsOrientedCobordism M.orientation M.orientation (cylinder M).orientation (ends M) ∧
      (∀ n, IsIso (((singularHomologyFunctor (ModuleCat ℚ) n).obj (ModuleCat.of ℚ ℚ)).map
        (TopCat.ofHom ((ends M).comp ⟨Sum.inl, continuous_inl⟩)))) ∧
      (∀ n, IsIso (((singularHomologyFunctor (ModuleCat ℚ) n).obj (ModuleCat.of ℚ ℚ)).map
        (TopCat.ofHom ((ends M).comp ⟨Sum.inr, continuous_inr⟩)))) ∧
      ∃ s : SpinCStructure (cylinder M).orientation,
        RestrictsTo M.orientation (ends M ∘ Sum.inl) s t ∧
          RestrictsTo M.orientation (ends M ∘ Sum.inr) s t := by
  refine ⟨?_, Checks.isOrientedCobordism_ends _, fun n => ?_, fun n => ?_, exists_restrictsTo t⟩
  · exact (cylinderDiffeomorph M).symm.surjective.connectedSpace
      (cylinderDiffeomorph M).symm.continuous
  · exact (singularHomologyIsoOfHomotopyEquiv (ModuleCat.of ℚ ℚ) n
      (endEquiv M (cylinder M).inEnd (.refl _))).isIso_hom
  · exact (singularHomologyIsoOfHomotopyEquiv (ModuleCat.of ℚ ℚ) n
      (endEquiv M (cylinder M).outEnd (homotopic_inEnd_outEnd_cylinder M).symm)).isIso_hom

/-- **The three-sphere**: a rational homology sphere with a class of fields, so its cylinder is a
cobordism as in `Checks.CylinderSpinC.isRationalHomologyCobordism`. -/
theorem exists_case :
    Manifold3.IsRationalHomologySphere (𝓡 3) (ClosedOrientedManifold.sphere 3).carrier ∧
      Nonempty (VectorFieldClass (𝓡 3) (ClosedOrientedManifold.sphere 3).carrier) := by
  have h0 : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Manifold.quatFrame x (EuclideanSpace.single 0 1) ≠ 0 := fun x =>
    (Manifold.quatFrame x).map_ne_zero_iff.2 (by simp)
  refine ⟨isRationalHomologySphere_of_homeomorph_sphere (Homeomorph.refl _),
    ⟨.mk (fun x => Manifold.quatFrame x (EuclideanSpace.single 0 1)) ⟨?_, h0, fun x hx => ?_⟩⟩⟩
  · exact Manifold.continuous_quatFrame.comp (continuous_id.prodMk continuous_const)
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx.elim

end Checks.CylinderSpinC
