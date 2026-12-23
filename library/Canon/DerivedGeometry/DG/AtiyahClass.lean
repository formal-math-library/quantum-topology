import Canon.DerivedGeometry.DG.Differentials
import Canon.DerivedGeometry.DG.ModuleTensor

/-!
# The Atiyah class of a semifree dg module

For a semifree dg module `F` over a commutative dg algebra `R`, the module of jets is the base
change of `F` into the first neighbourhood of the diagonal, along `a ↦ 1 ⊗ a`, restricted along the
zero section `a ↦ a ⊗ 1`. It is an extension of `F` by `Ω ⊗_R F`, with `Ω` the differentials of `R`,
and the Atiyah class is the boundary of this extension. Its contraction with a class of maps
`Ω → R[q]` is a class of maps `F → F[q + 1]`. For `q = 0` this is the contraction with a vector
field, and for `q = 1` the action of degree two that defines singular supports.

## Main definitions

* `DerivedGeometry.DG.jets F`, with `jetInclusion F` and `jetProjection F`;
* `DerivedGeometry.DG.atiyahClass F`;
* `DerivedGeometry.DG.contractAtiyah F ξ`.
-/

universe u v

open CategoryTheory DirectSum DerivedGeometry.DGModule

namespace DerivedGeometry.DG

variable {k : Type v} [CommRing k] {R : CommDGAlgCat.{u} k} (F : SemifreeModule R.obj)

/-- The *jets* of a semifree module `F`: its base change along `a ↦ 1 ⊗ a` into the first
neighbourhood of the diagonal, restricted along the zero section `a ↦ a ⊗ 1`. They extend `F` by
`Ω ⊗ F`. The action that the convention speaks of is that of the classes of maps `Ω → R[1]`, by
contraction with the class of this extension (`contractAtiyah`).

See more: kapranov-rozansky-witten-invariants p.2
Convention: an elementary form of the action of HH^2 on modules through the cotangent complex; Arinkin-Gaitsgory obtain it from Hochschild cochains; the modules are semifree over a commutative dg algebra, where the cited source has vector bundles on a manifold. -/
noncomputable def jets : DGModule R.obj :=
  (F.baseChange (derivationSection R).hom).toDGModule.restrictScalars (zeroSection R).hom

/-- The retraction `q ↦ q - s (ε q)` of the first neighbourhood onto the differentials, for the
zero section `s` and the augmentation `ε`. -/
noncomputable def retraction :
    (firstNeighbourhood R).obj.carrier →+ (differentials R).carrier :=
  AddMonoidHom.mk'
    (fun q => ⟨q - (zeroSection R).hom.toAlgHom ((augmentation R).hom.toAlgHom q), by
      change (augmentation R).hom.toAlgHom
        (q - (zeroSection R).hom.toAlgHom ((augmentation R).hom.toAlgHom q)) = 0
      rw [map_sub, sub_eq_zero]
      exact (congrArg (fun φ : R ⟶ R => φ.hom.toAlgHom ((augmentation R).hom.toAlgHom q))
        (augmentation_zeroSection R)).symm⟩)
    fun p q => Subtype.ext (by
      change _ = (p - (zeroSection R).hom.toAlgHom ((augmentation R).hom.toAlgHom p)) +
        (q - (zeroSection R).hom.toAlgHom ((augmentation R).hom.toAlgHom q))
      simp only [map_add]
      abel)

lemma augmentation_zeroSection_apply (a : R.obj.carrier) :
    (augmentation R).hom.toAlgHom ((zeroSection R).hom.toAlgHom a) = a :=
  congrArg (fun φ : R ⟶ R => φ.hom.toAlgHom a) (augmentation_zeroSection R)

lemma augmentation_derivationSection_apply (a : R.obj.carrier) :
    (augmentation R).hom.toAlgHom ((derivationSection R).hom.toAlgHom a) = a :=
  congrArg (fun φ : R ⟶ R => φ.hom.toAlgHom a) (augmentation_derivationSection R)

/-- The projection of the jets to `F`, on elements. -/
noncomputable def projectionMap : (jets F).carrier →+ F.toDGModule.carrier :=
  Finsupp.mapRange.addMonoidHom (augmentation R).hom.toAlgHom.toLinearMap.toAddMonoidHom

/-- The section of the projection that is the zero section on each generator. -/
noncomputable def sectionMap : F.toDGModule.carrier →+ (jets F).carrier :=
  Finsupp.mapRange.addMonoidHom (zeroSection R).hom.toAlgHom.toLinearMap.toAddMonoidHom

/-- The inclusion of `Ω ⊗ F` in the jets, on elements. -/
noncomputable def inclusionMap :
    ((differentials R).tensorSemifree F).carrier →+ (jets F).carrier :=
  Finsupp.mapRange.addMonoidHom
    (DGModule.kernelSubmodule (augmentationCycle R)).subtype.toAddMonoidHom

lemma sectionMap_mem : sectionMap F ∈ gradedHom F.toDGModule (jets F) 0 := by
  refine ⟨fun {m} (x : F.basis →₀ R.obj.carrier) hx i => ?_,
    fun {e a} _ (x : F.basis →₀ R.obj.carrier) => ?_⟩
  · rw [add_zero]
    exact (zeroSection R).hom.map_mem (hx i)
  · rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
    exact Finsupp.ext fun i => map_mul (zeroSection R).hom.toAlgHom a (x i)

/-- The projection is a map of dg modules. -/
lemma projectionMap_mem : projectionMap F ∈ homCycles (jets F) F.toDGModule 0 := by
  refine ⟨⟨fun {m} (x : F.basis →₀ (firstNeighbourhood R).obj.carrier) hx i => ?_,
    fun {e a} _ (x : F.basis →₀ (firstNeighbourhood R).obj.carrier) => ?_⟩, ?_⟩
  · rw [add_zero]
    exact (augmentation R).hom.map_mem (hx i)
  · rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
    refine Finsupp.ext fun i => ?_
    change (augmentation R).hom.toAlgHom ((zeroSection R).hom.toAlgHom a * x i) =
      a * (augmentation R).hom.toAlgHom (x i)
    rw [map_mul, augmentation_zeroSection_apply]
  · change homD (jets F) F.toDGModule 0 (projectionMap F) = 0
    refine AddMonoidHom.ext fun (x : F.basis →₀ (firstNeighbourhood R).obj.carrier) => ?_
    let δ : F.basis → (F.basis →₀ (firstNeighbourhood R).obj.carrier) :=
      (F.baseChange (derivationSection R).hom).differential
    let ε := (augmentation R).hom
    have h : (fun i => (δ i).mapRange ε.toAlgHom (map_zero _)) = F.differential := funext fun i =>
      Finsupp.ext fun j => augmentation_derivationSection_apply (F.differential i j)
    change SemifreeModule.extendD R.obj F.differential
        (x.mapRange ε.toAlgHom (map_zero _) : F.basis →₀ R.obj.carrier) -
      ((0 : ℤ).negOnePow : ℤ) •
        ((SemifreeModule.extendD (firstNeighbourhood R).obj δ x).mapRange ε.toAlgHom (map_zero _) :
          F.basis →₀ R.obj.carrier) = 0
    rw [Int.negOnePow_zero, Units.val_one, one_smul, sub_eq_zero, ← h]
    exact SemifreeModule.extendD_mapRange ε δ x

/-- On an element killed by the augmentation, right multiplication by the derivation section is
the Koszul-signed left multiplication by the zero section. -/
lemma twist_mul_derivationSection (r : R.obj.carrier) {m : ℤ}
    {v : (firstNeighbourhood R).obj.carrier} (hv : v ∈ (firstNeighbourhood R).obj.deg m)
    (h0 : (augmentation R).hom.toAlgHom v = 0) :
    Twist.twist (firstNeighbourhood R).obj v * (derivationSection R).hom.toAlgHom r =
      (m.negOnePow : ℤ) • ((zeroSection R).hom.toAlgHom (Twist.twistPow R.obj m r) * v) := by
  have hmul : v * (derivationSection R).hom.toAlgHom r =
      v * (zeroSection R).hom.toAlgHom r := by
    rw [← sub_eq_zero, ← mul_sub]
    obtain ⟨x, hx⟩ := DGQuotient.mk_surjective (I := diagonalSquare R) v
    have hx0 : mulHom R x = 0 := by
      rw [← hx] at h0
      exact h0
    rw [← hx]
    refine (map_mul (DGQuotient.mk (CommDGAlgCat.tensor R R).obj (diagonalSquare R)) x
      ((CommDGAlgCat.tensorRight R R).hom.toAlgHom r -
        (CommDGAlgCat.tensorLeft R R).hom.toAlgHom r)).symm.trans
      (DGQuotient.mk_eq_zero.2 (mul_mem_diagonalSquare R hx0 ?_))
    rw [map_sub, sub_eq_zero]
    exact (one_mul r).trans (mul_one r).symm
  have hz : ∀ a : R.obj.carrier,
      Twist.twistPow (firstNeighbourhood R).obj m ((zeroSection R).hom.toAlgHom a) =
        (zeroSection R).hom.toAlgHom (Twist.twistPow R.obj m a) := fun a => by
    induction a using DirectSum.Decomposition.inductionOn R.obj.deg with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | @homogeneous e a =>
      rw [Twist.twistPow_apply m a.2, Twist.twistPow_apply m ((zeroSection R).hom.map_mem a.2),
        map_zsmul]
  rw [Twist.twist_apply hv, smul_mul_assoc, hmul, ← hz]
  exact congrArg _ (Twist.mul_eq_twistPow_mul (R := firstNeighbourhood R) hv _)

/-- The inclusion is a map of dg modules. -/
lemma inclusionMap_mem :
    inclusionMap F ∈ homCycles ((differentials R).tensorSemifree F) (jets F) 0 := by
  refine ⟨⟨fun {m} (x : F.basis →₀ (differentials R).carrier) hx i => ?_,
    fun {e a} _ (x : F.basis →₀ (differentials R).carrier) => ?_⟩, ?_⟩
  · rw [add_zero]
    exact hx i
  · rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
    exact Finsupp.ext fun i => rfl
  · change homD ((differentials R).tensorSemifree F) (jets F) 0 (inclusionMap F) = 0
    let L : (F.basis →₀ (differentials R).carrier) →+
        (F.basis →₀ (firstNeighbourhood R).obj.carrier) :=
      homD ((differentials R).tensorSemifree F) (jets F) 0 (inclusionMap F)
    suffices H : ∀ x, L x = 0 from AddMonoidHom.ext H
    intro x
    induction x using tensor_induction_on with
    | zero => exact map_zero L
    | add x y hx hy => rw [map_add, hx, hy, add_zero]
    | single i m c hc =>
      let S := (firstNeighbourhood R).obj
      let v : S.carrier := c.1
      have hv : v ∈ S.deg m := hc
      let δ : F.basis → (F.basis →₀ S.carrier) :=
        (F.baseChange (derivationSection R).hom).differential
      let T : (F.basis →₀ (differentials R).carrier) →+ (F.basis →₀ S.carrier) := inclusionMap F
      change SemifreeModule.extendD S δ
          (T (Finsupp.single i c)) -
        ((0 : ℤ).negOnePow : ℤ) • T ((differentials R).tensorDiff F (Finsupp.single i c)) = 0
      have hT : T (Finsupp.single i c) = Finsupp.single i v :=
        Finsupp.mapRange_single (hf := rfl) ..
      have hT' : T (Finsupp.single i ((differentials R).d c)) = Finsupp.single i (S.d v) :=
        Finsupp.mapRange_single (hf := rfl) ..
      rw [Int.negOnePow_zero, Units.val_one, one_smul, sub_eq_zero, hT,
        SemifreeModule.extendD_single, tensorDiff_single i hc, map_add, hT']
      exact congrArg _ (Finsupp.ext fun j => twist_mul_derivationSection _ hv c.2)

/-- The inclusion of `Ω ⊗ F` in the jets, as a cycle: a tensor is carried to the same sum over
the generators, with coefficients read in the first neighbourhood of the diagonal. As for the jets,
`F` is a semifree module over any commutative dg algebra, where the source has a vector bundle on a
complex manifold.

See more: kapranov-rozansky-witten-invariants p.2
Convention: with the projection of the jets it forms the extension (1.1.1) whose boundary is the Atiyah class. -/
noncomputable def jetInclusion : homCycles ((differentials R).tensorSemifree F) (jets F) 0 :=
  ⟨inclusionMap F, inclusionMap_mem F⟩

/-- The projection of the jets to `F`, as a cycle: the augmentation of the first neighbourhood
applied to the coefficient of each generator. As for the jets, `F` is a semifree module over any
commutative dg algebra, where the source has a vector bundle on a complex manifold.

See more: kapranov-rozansky-witten-invariants p.2
Convention: its kernel is the image of the inclusion of Ω ⊗ F, as in the exact sequence (1.1.1). -/
noncomputable def jetProjection : homCycles (jets F) F.toDGModule 0 :=
  ⟨projectionMap F, projectionMap_mem F⟩

lemma inclusionMap_injective : Function.Injective (inclusionMap F) :=
  Finsupp.mapRange_injective _ (map_zero _) Subtype.val_injective

lemma projectionMap_comp_sectionMap :
    (projectionMap F).comp (sectionMap F) = AddMonoidHom.id F.toDGModule.carrier :=
  AddMonoidHom.ext fun (x : F.basis →₀ R.obj.carrier) =>
    Finsupp.ext fun i => augmentation_zeroSection_apply (x i)

/-- The boundary of the extension on elements: the differential of the section, retracted to
`Ω ⊗ F`. -/
noncomputable def boundaryMap :
    F.toDGModule.carrier →+ ((differentials R).tensorSemifree F).carrier :=
  (Finsupp.mapRange.addMonoidHom (retraction (R := R))).comp
    (homD F.toDGModule (jets F) 0 (sectionMap F))

lemma inclusionMap_comp_boundaryMap :
    (inclusionMap F).comp (boundaryMap F) = homD F.toDGModule (jets F) 0 (sectionMap F) := by
  have h : (projectionMap F).comp (homD F.toDGModule (jets F) 0 (sectionMap F)) = 0 := by
    have h1 := homD_comp (M := F.toDGModule) (P := F.toDGModule) 0 0 (projectionMap F) (sectionMap F)
    have hp : homD (jets F) F.toDGModule 0 (projectionMap F) = 0 := (projectionMap_mem F).2
    rw [hp, projectionMap_comp_sectionMap, add_zero, AddMonoidHom.zero_comp, Int.negOnePow_zero,
      Units.val_one, one_smul, zero_add] at h1
    rw [← h1]
    ext x
    simp
  refine AddMonoidHom.ext fun x => ?_
  let y : F.basis →₀ (firstNeighbourhood R).obj.carrier :=
    homD F.toDGModule (jets F) 0 (sectionMap F) x
  let P : (F.basis →₀ (firstNeighbourhood R).obj.carrier) →+ (F.basis →₀ R.obj.carrier) :=
    projectionMap F
  have hP : P y = 0 := DFunLike.congr_fun h x
  have hy : ∀ i, (augmentation R).hom.toAlgHom (y i) = 0 := fun i => DFunLike.congr_fun hP i
  refine Finsupp.ext fun i => ?_
  change y i - (zeroSection R).hom.toAlgHom ((augmentation R).hom.toAlgHom (y i)) = y i
  rw [hy i, map_zero, sub_zero]

lemma boundaryMap_mem :
    boundaryMap F ∈ homCycles F.toDGModule ((differentials R).tensorSemifree F) (-1) := by
  have hD : homD F.toDGModule (jets F) 0 (sectionMap F) ∈ gradedHom F.toDGModule (jets F) (0 - 1) :=
    homD_mem _ _ (sectionMap_mem F)
  have e : ∀ x, inclusionMap F (boundaryMap F x) =
      homD F.toDGModule (jets F) 0 (sectionMap F) x :=
    fun x => DFunLike.congr_fun (inclusionMap_comp_boundaryMap F) x
  refine ⟨⟨fun {m x} hx => ?_, fun {n a} ha x => inclusionMap_injective F ?_⟩, ?_⟩
  · have h := hD.1 hx
    rw [← e x, zero_sub] at h
    exact h
  · rw [e, map_zsmul, (inclusionMap_mem F).1.2 ha, zero_mul, Int.negOnePow_zero, Units.val_one,
      one_smul, e, hD.2 ha, zero_sub]
  · change homD F.toDGModule _ (-1) (boundaryMap F) = 0
    refine AddMonoidHom.ext fun x => inclusionMap_injective F ?_
    have hi : homD ((differentials R).tensorSemifree F) (jets F) 0 (inclusionMap F) = 0 :=
      (inclusionMap_mem F).2
    have h1 := homD_comp (M := F.toDGModule) (P := jets F) 0 (-1) (inclusionMap F) (boundaryMap F)
    rw [hi, inclusionMap_comp_boundaryMap, add_zero, AddMonoidHom.zero_comp, Int.negOnePow_zero,
      Units.val_one, one_smul, zero_add, ← zero_sub (1 : ℤ), homD_homD] at h1
    rw [AddMonoidHom.zero_apply, map_zero]
    exact (DFunLike.congr_fun h1 x).symm

/-- The *Atiyah class* of a semifree module `F`: the class in `Ext¹(F, Ω ⊗ F)` of the extension of
`F` by `Ω ⊗ F` formed by the jets, given by its boundary `F → Ω ⊗ F[1]`. The dg algebra may be one
over any commutative ring.

See more: kapranov-rozansky-witten-invariants p.2
Convention: for a semifree module over any commutative dg algebra R over any ring, where the source has a bundle on a complex manifold: R stands for the functions, smoothness and characteristic 0 are not used; extension class (1.1.2), its boundary `d s - s d` for s the zero section on the generators; any s gives this class. -/
noncomputable def atiyahClass :
    homHomology F.toDGModule ((differentials R).tensorSemifree F) (-1) :=
  homClass ⟨boundaryMap F, boundaryMap_mem F⟩

/-- The canonical map `R ⊗_R F → F`, the identity on each generator. -/
noncomputable def selfTensor :
    homCycles ((DGModule.self R.obj).tensorSemifree F) F.toDGModule 0 :=
  ⟨AddMonoidHom.id (F.basis →₀ R.obj.carrier),
    ⟨fun hx => by rw [add_zero]; exact hx,
      fun _ x => by rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]; rfl⟩, by
    let L : (F.basis →₀ R.obj.carrier) →+ (F.basis →₀ R.obj.carrier) :=
      homD ((DGModule.self R.obj).tensorSemifree F) F.toDGModule 0
        (AddMonoidHom.id (F.basis →₀ R.obj.carrier))
    suffices H : ∀ x, L x = 0 from AddMonoidHom.ext H
    intro x
    induction x using tensor_induction_on (N := DGModule.self R.obj) with
    | zero => exact map_zero L
    | add x y hx hy => exact (map_add L x y).trans ((congrArg₂ (· + ·) hx hy).trans (add_zero _))
    | single i m c hc =>
      let r : R.obj.carrier := c
      have hr : r ∈ R.obj.deg m := hc
      let D : (F.basis →₀ R.obj.carrier) →+ (F.basis →₀ R.obj.carrier) :=
        (DGModule.self R.obj).tensorDiff F
      change SemifreeModule.extendD R.obj F.differential (Finsupp.single i r) -
        ((0 : ℤ).negOnePow : ℤ) • D (Finsupp.single i r) = 0
      rw [Int.negOnePow_zero, Units.val_one, one_smul, sub_eq_zero, SemifreeModule.extendD_single,
        show D (Finsupp.single i r) = _ from tensorDiff_single i hc]
      refine congrArg (Finsupp.single i (R.obj.d r) + ·) (Finsupp.ext fun j => ?_)
      change Twist.twist R.obj r * F.differential i j =
        (m.negOnePow : ℤ) • (Twist.twistPow R.obj m (F.differential i j) * r)
      rw [Twist.twist_apply hr, smul_mul_assoc, Twist.mul_eq_twistPow_mul hr]⟩

/-- The contraction `(ξ ⊗ 1) a_F` of the Atiyah class of a semifree module `F` with a class `ξ` of
maps `Ω → R[q]`, as a class of maps `F → F[q + 1]`. For `q = 0` the class `ξ` is a vector field and
its contraction lies in `Ext¹(F, F)`. The dg algebra may be one over any commutative ring.

See more: moore-segal-dbranes-ktheory-2d-tft p.45; arinkin-gaitsgory-singular-support p.33; arinkin-gaitsgory-singular-support p.34
Convention: the source's `e_ξ = ι_ξ a_E`, no further sign; of the exterior powers of the tangent bundle the case `p = 1`; semifree modules over a commutative dg algebra over any ring, not bundles on a manifold; degree `q` is `-q` in homology; for `q = 1` an elementary form of the Hochschild action of Arinkin and Gaitsgory. -/
noncomputable def contractAtiyah {q : ℕ} :
    homHomology (differentials R) (DGModule.self R.obj) (-q) →+
      homHomology F.toDGModule F.toDGModule (-(q + 1 : ℕ)) :=
  ((homComp (show (-1 : ℤ) + -q = -(q + 1 : ℕ) by push_cast; ring)).flip (atiyahClass F)).comp
    ((homComp (add_zero (-q : ℤ)) (homClass (selfTensor F))).comp (tensorHom F (-q)))

end DerivedGeometry.DG
