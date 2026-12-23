import Canon.DerivedGeometry.DG.AtiyahNaturality
import Canon.Lemmas.DerivedGeometry.DG.HochschildCohomology
import Canon.Lemmas.DerivedGeometry.DGHom.TensorQuasiIso
import Canon.Lemmas.DerivedGeometry.DGModule.Resolution
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Differentials.HomotopyInverse

/-!
# The Hochschild class of a tangent vector acts as the contracted Atiyah class

The transform of a semifree module `F` by a resolution `P` of the diagonal is quasi-isomorphic to
`F`.  On it the Hochschild class of a class `ξ` of maps from the differentials to `R` is the
contraction of the Atiyah class of `F` with `ξ`: both come from a graded lift to the jets of `F`,
and two such lifts have homotopic boundaries.

## Main results

* `DerivedGeometry.DG.DiagonalResolution.nonempty`: the diagonal has a resolution.
* `DerivedGeometry.DG.DiagonalResolution.isQuasiIsoMap_transform`: `P ⊗_R F → F` is a
  quasi-isomorphism.
* `DerivedGeometry.DG.DiagonalResolution.contractAtiyah_comp_transform`: the comparison.
-/

universe u

open CategoryTheory DerivedGeometry.DGModule

namespace DerivedGeometry.DG

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} (F : SemifreeModule R.obj)

/-- The differential of the transform of the diagonal. -/
theorem diagonalTransform_d (x : F.basis →₀ R.obj.carrier) :
    (show F.basis →₀ R.obj.carrier from F.toDGModule.d x) =
      (show F.basis →₀ R.obj.carrier from (kernelTransform F (diagonalModule R)).d x) :=
  (homCycles_zero_d (diagonalTransform F) x).symm

/-- The transform of the first neighbourhood has the differential of the jets. -/
theorem neighbourhoodTransform_d (x : F.basis →₀ (firstNeighbourhood R).obj.carrier) :
    (show F.basis →₀ (firstNeighbourhood R).obj.carrier from
      (kernelTransform F (neighbourhoodSheaf R)).d x) = (jets F).d x := by
  let S := (firstNeighbourhood R).obj
  let D : (F.basis →₀ S.carrier) →+ (F.basis →₀ S.carrier) :=
    (kernelTransform F (neighbourhoodSheaf R)).d
  let D' : (F.basis →₀ S.carrier) →+ (F.basis →₀ S.carrier) := (jets F).d
  change D x = D' x
  induction x using tensor_induction_on (N := DGModule.self S) (R := firstNeighbourhood R)
    (F := F.baseChange (derivationSection R).hom) with
  | zero => exact (map_zero D).trans (map_zero D').symm
  | add x y hx hy =>
    exact (map_add D x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add D' x y).symm)
  | single i m c hc =>
    let i : F.basis := i
    let c : S.carrier := c
    have hc : c ∈ S.deg m := hc
    let y : F.basis →₀ S.carrier := (neighbourhoodSheaf R).rightMulVec m c
      ((F.baseChange (CommDGAlgCat.tensorRight R R).hom).differential i)
    let δ : F.basis →₀ S.carrier := (F.baseChange (derivationSection R).hom).differential i
    have h1 : D (Finsupp.single i c) = Finsupp.single i (S.d c) + (m.negOnePow : ℤ) • y :=
      tensorDiff_single (N := neighbourhoodSheaf R)
        (F := F.baseChange (CommDGAlgCat.tensorRight R R).hom) i hc
    have h2 : D' (Finsupp.single i c) = Finsupp.single i (S.d c) + Twist.twist S c • δ :=
      SemifreeModule.extendD_single _ i c
    refine h1.trans (Eq.trans ?_ h2.symm)
    congr 1
    refine Finsupp.ext fun j => ?_
    change (m.negOnePow : ℤ) • ((toNeighbourhood R).hom.toAlgHom
      (Twist.twistPow (CommDGAlgCat.tensor R R).obj m
        ((CommDGAlgCat.tensorRight R R).hom.toAlgHom (F.differential i j))) * c) =
        Twist.twist S c * δ j
    rw [Twist.twist_apply hc, smul_mul_assoc,
      Twist.mul_eq_twistPow_mul (R := firstNeighbourhood R) hc, SemifreeModule.twistPow_map]
    rfl

/-- A graded map to the transform of the neighbourhood, as one to the jets. -/
theorem mem_gradedHom_jets {M : DGModule R.obj} {n : ℤ}
    {f : M.carrier →+ (F.basis →₀ (firstNeighbourhood R).obj.carrier)}
    (hf : f ∈ gradedHom M (kernelTransform F (neighbourhoodSheaf R)) n) :
    f ∈ gradedHom M (jets F) n :=
  ⟨fun hx => hf.1 hx, fun ha x => hf.2 ha x⟩

theorem homD_jets {M : DGModule R.obj} (n : ℤ)
    (f : M.carrier →+ (F.basis →₀ (firstNeighbourhood R).obj.carrier)) :
    homD M (jets F) n f = homD M (kernelTransform F (neighbourhoodSheaf R)) n f :=
  AddMonoidHom.ext fun x => congrArg (fun z : F.basis →₀ (firstNeighbourhood R).obj.carrier =>
    z - (n.negOnePow : ℤ) • f (M.d x)) (neighbourhoodTransform_d F (f x)).symm

/-- The functor of a kernel respects composition. -/
theorem kernelClass_homComp {L M N : DGModule (CommDGAlgCat.tensor R R).obj} {m n l : ℤ}
    (h : n + m = l) (g : homHomology M N m) (f : homHomology L M n) :
    kernelClass F (homComp h g f) = homComp h (kernelClass F g) (kernelClass F f) := by
  obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective g
  obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective f
  exact congrArg homClass (Subtype.ext (AddMonoidHom.ext fun x => Finsupp.ext fun i => rfl))

namespace DiagonalResolution

variable (P : DiagonalResolution R)

/-- **The transform of a module by a resolution of the diagonal is quasi-isomorphic to it.** -/
theorem isQuasiIsoMap_transform : IsQuasiIsoMap (P.transform F) := by
  intro n z hz w hw hwz
  obtain ⟨v, hv, h, hh, hd, hd'⟩ := P.isQuasiIsoMap.tensor
    (F := F.baseChange (CommDGAlgCat.tensorRight R R).hom) n z hz w hw
    ((diagonalTransform_d F w).symm.trans hwz)
  exact ⟨v, hv, h, hh, hd, (diagonalTransform_d F h).trans hd'⟩

variable (R) in
/-- The diagonal has a resolution. -/
theorem nonempty : Nonempty (DiagonalResolution R) := by
  obtain ⟨M, f, hf⟩ := DGModule.exists_semifree_resolution (diagonalModule R)
  refine ⟨⟨M, ⟨f.toLinearMap.toAddMonoidHom, SemifreeModule.mem_homCycles_of_hom f⟩,
    fun n z hz w hw hwz => ?_⟩⟩
  obtain ⟨v, hv, hvw⟩ := hf.1 (n + 1) w hw
  obtain ⟨u, hu, hu0, hdu⟩ := hf.2 n (z - M.toDGModule.d v)
    (sub_mem hz.1 (by simpa using M.toDGModule.d_mem hv))
    (by rw [map_sub, f.map_d, hvw, hwz]; exact sub_self _)
    (by rw [map_sub, M.toDGModule.d_d, sub_zero]; exact hz.2)
  refine ⟨v + u, add_mem hv hu, 0, zero_mem _, by rw [map_add, hdu, add_sub_cancel], ?_⟩
  have h : f.toLinearMap (v + u) = w := by rw [map_add, hvw, hu0, add_zero]
  exact (map_zero _).trans (sub_eq_zero.2 h).symm

/-- The transform of the graded lift, with values in the jets. -/
noncomputable def jetLift : (kernelTransform F P.module.toDGModule).carrier →+ (jets F).carrier :=
  tensorMap (F.baseChange (CommDGAlgCat.tensorRight R R).hom) P.lift

theorem jetLift_mem : P.jetLift F ∈ gradedHom (kernelTransform F P.module.toDGModule) (jets F) 0 :=
  mem_gradedHom_jets F
    ⟨(tensorMap_mem_gradedHom (F.baseChange (CommDGAlgCat.tensorRight R R).hom) P.lift_mem).1,
      fun ha => (tensorMap_mem_gradedHom (F.baseChange (CommDGAlgCat.tensorRight R R).hom)
        P.lift_mem).2 ((CommDGAlgCat.tensorLeft R R).hom.map_mem ha)⟩

theorem projectionMap_comp_jetLift : (projectionMap F).comp (P.jetLift F) = (P.transform F).1 :=
  AddMonoidHom.ext fun (x : F.basis →₀ P.module.toDGModule.carrier) => Finsupp.ext fun i =>
    DFunLike.congr_fun P.neighbourhoodProjection_comp_lift (x i)

/-- The transform of the boundary of the first neighbourhood. -/
noncomputable def conormalTransform : (kernelTransform F P.module.toDGModule).carrier →+
    ((differentials R).tensorSemifree F).carrier :=
  tensorMap (F.baseChange (CommDGAlgCat.tensorRight R R).hom) P.conormalBoundary

theorem homD_jetLift : homD (kernelTransform F P.module.toDGModule) (jets F) 0 (P.jetLift F) =
    (inclusionMap F).comp (P.conormalTransform F) := by
  refine (homD_jets F 0 (P.jetLift F)).trans ?_
  refine (homD_tensorMap (F.baseChange (CommDGAlgCat.tensorRight R R).hom) P.lift_mem).trans ?_
  exact AddMonoidHom.ext fun (x : F.basis →₀ P.module.toDGModule.carrier) => Finsupp.ext fun i =>
    (DFunLike.congr_fun P.conormalInclusion_comp_conormalBoundary (x i)).symm

/-- Two graded lifts to the jets have homotopic boundaries. -/
theorem conormalTransform_sub_mem :
    P.conormalTransform F - (boundaryMap F).comp (P.transform F).1 ∈
      homBoundaries (kernelTransform F P.module.toDGModule) ((differentials R).tensorSemifree F)
        (-1) := by
  let u := P.jetLift F - (sectionMap F).comp (P.transform F).1
  have hu : u ∈ gradedHom (kernelTransform F P.module.toDGModule) (jets F) 0 := by
    refine sub_mem (P.jetLift_mem F) ?_
    simpa using comp_mem_gradedHom (sectionMap_mem F) (P.transform F).2.1
  have hp : (projectionMap F).comp u = 0 := by
    rw [AddMonoidHom.comp_sub, projectionMap_comp_jetLift, ← AddMonoidHom.comp_assoc,
      projectionMap_comp_sectionMap]
    exact sub_self _
  refine ⟨retract u, retract_mem hu hp, AddMonoidHom.ext fun x => inclusionMap_injective F ?_⟩
  have h1 := homD_comp (M := kernelTransform F P.module.toDGModule) (P := jets F) 0 0
    (sectionMap F) (P.transform F).1
  rw [show homD _ _ 0 (P.transform F).1 = 0 from (P.transform F).2.2, AddMonoidHom.comp_zero,
    smul_zero, add_zero, ← inclusionMap_comp_boundaryMap, add_zero] at h1
  refine (DFunLike.congr_fun (inclusionMap_comp_homD (n := 0) hp) x).trans ?_
  rw [map_sub, homD_jetLift, h1]
  simp only [AddMonoidHom.sub_apply, AddMonoidHom.coe_comp, Function.comp_apply, map_sub]

/-- The transform of the resolution is that of its map to the diagonal. -/
theorem homClass_transform : homClass (P.transform F) =
    homComp (add_zero 0) (homClass (diagonalTransform F)) (kernelClass F (homClass P.map)) :=
  rfl

/-- A class of the tangent complex, read on the resolution. -/
theorem homComp_tangentClass {n l : ℤ} (h : -1 + n = l)
    (ξ : homHomology (differentials R) (DGModule.self R.obj) n) :
    homComp (add_zero l) (homClass P.map) (P.tangentClass h ξ) =
      homComp h (restrictClass (multiplication R) ξ) P.conormalClass :=
  (AddEquiv.ofBijective _
    (SemifreeModule.homComp_bijective P.isQuasiIsoMap l)).apply_symm_apply _

/-- **The Hochschild class of a class of the tangent complex acts on a module as the contraction of
its Atiyah class.** -/
theorem contractAtiyah_comp_transform {q : ℕ} (h : -1 + -(q : ℤ) = -(q + 1 : ℕ))
    (ξ : homHomology (differentials R) (DGModule.self R.obj) (-q)) :
    homComp (zero_add (-(q + 1 : ℕ) : ℤ)) (contractAtiyah F ξ) (homClass (P.transform F)) =
      homComp (add_zero (-(q + 1 : ℕ) : ℤ)) (homClass (P.transform F))
        (kernelClass F (P.tangentClass h ξ)) := by
  have h1 : homComp (add_zero (-(q + 1 : ℕ) : ℤ)) (homClass (P.transform F))
      (kernelClass F (P.tangentClass h ξ)) = homComp (add_zero (-(q + 1 : ℕ) : ℤ))
        (homClass (diagonalTransform F))
        (kernelClass F (homComp h (restrictClass (multiplication R) ξ) P.conormalClass)) := by
    rw [← homComp_tangentClass, kernelClass_homComp, homClass_transform]
    exact (homComp_assoc _ _ _ _ _ _ _).symm
  rw [h1]
  obtain ⟨ξ, rfl⟩ := QuotientAddGroup.mk_surjective ξ
  refine (QuotientAddGroup.eq_iff_sub_mem.2 ?_).symm
  have hc : contraction F ξ.1 ∈
      homCycles ((differentials R).tensorSemifree F) F.toDGModule (-q) := by
    refine comp_mem_homCycles (add_zero (-q : ℤ)) (selfTensor F).2
      ⟨tensorMap_mem_gradedHom F ξ.2.1, ?_⟩
    change homD _ _ (-q : ℤ) (tensorMap F ξ.1) = 0
    rw [homD_tensorMap F ξ.2.1, show homD _ _ (-q : ℤ) ξ.1 = 0 from ξ.2.2]
    exact AddMonoidHom.ext fun _ => Finsupp.ext fun _ => rfl
  have h2 := comp_boundary_right (P := F.toDGModule) h hc (P.conormalTransform_sub_mem F)
  rw [AddMonoidHom.comp_sub, ← show ((diagonalTransform F).1.comp (tensorMap
    (F.baseChange (CommDGAlgCat.tensorRight R R).hom)
      ((show (conormalSheaf R).carrier →+ (diagonalModule R).carrier from ξ.1).comp
        P.conormalBoundary)) : (kernelTransform F P.module.toDGModule).carrier →+ _) =
      (contraction F ξ.1).comp (P.conormalTransform F) from
    AddMonoidHom.ext fun x => Finsupp.ext fun i => rfl] at h2
  exact AddSubgroup.mem_addSubgroupOf.2 h2

end DiagonalResolution

end DerivedGeometry.DG
