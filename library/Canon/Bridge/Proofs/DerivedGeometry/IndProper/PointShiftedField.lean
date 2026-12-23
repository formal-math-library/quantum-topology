import Canon.Bridge.Proofs.DerivedGeometry.IndProper.PointScalars
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Bridge.Proofs.DerivedGeometry.ModuleShift
import Canon.Bridge.Proofs.DerivedGeometry.ModuleUnitGenerated
import Canon.Lemmas.DerivedGeometry.DGModule.GroundDualHomotopy
import Canon.Lemmas.DerivedGeometry.PointCohomology.Evaluation
import Canon.Lemmas.InfinityCat.RightOrthogonalEquivalence
import Canon.Lemmas.InfinityCat.Stable.Additive.Preadditive
import Canon.Lemmas.InfinityCat.Stable.ShiftObjects

/-!
# The shifts of the field among D-modules on the point

A D-module on the point with value the field has as its shift by `n` one with value the field
shifted by `n`, and the endomorphisms of such a D-module are the scalars.

## Main results

* `DerivedGeometry.Prestack.exists_isShiftedField`: existence.
* `DerivedGeometry.Prestack.isShiftedField_shift`: shifting.
* `DerivedGeometry.Prestack.bijective_hoScalar`: the endomorphisms of a shift of the field.
* `DerivedGeometry.Prestack.exists_ringEquiv_end`: the same among D-modules on the point.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k]

/-- Every shift of the field is the value of a D-module on the point. -/
theorem exists_isShiftedField (n : ℤ) :
    ∃ u : hoFunctor.obj (QCoh (deRham (point k)) : SSet.{u + 1}), IsShiftedField n u := by
  obtain ⟨x, hx⟩ := exists_underlyingEvaluation_eq (deRham (point k))
    (isStronglyInitial_deRham_point (groundDeRhamPoint k) rfl)
    (moduleObject (GroundModules.ground k) ((SemifreeModule.unit (groundAlgebra k).obj).shift n))
  exact ⟨hoObj x, ⟨eqToIso (congrArg hoObj hx)⟩⟩

section Shift

variable [HasShift (hoFunctor.obj (moduleCategory (GroundModules.ground k))) ℤ]

/-- The shift by `n` of the field in the homotopy category of modules. -/
theorem nonempty_shift_field_iso
    (φ : InfinityFoundations.SuspensionIso (moduleCategory (GroundModules.ground k))
      (shiftFunctor (hoFunctor.obj (moduleCategory (GroundModules.ground k))) (1 : ℤ))) (n : ℤ) :
    Nonempty ((hoObj (moduleObject (GroundModules.ground k)
        ((SemifreeModule.unit (groundAlgebra k).obj).shift 0)))⟦n⟧ ≅
      hoObj (moduleObject (GroundModules.ground k)
        ((SemifreeModule.unit (groundAlgebra k).obj).shift n))) := by
  let A := SemifreeModule.unit (groundAlgebra k).obj
  induction n using Int.induction_on with
  | zero => exact ⟨(shiftFunctorZero _ ℤ).app _⟩
  | succ m hm =>
    obtain ⟨e⟩ := hm
    obtain ⟨a⟩ := nonempty_shift_one_iso φ (A.shift m)
    obtain ⟨b⟩ := nonempty_shift_add_iso (R := GroundModules.ground k) A m 1
    exact ⟨(shiftFunctorAdd' _ (m : ℤ) 1 _ rfl).app _ ≪≫ (shiftFunctor _ (1 : ℤ)).mapIso e ≪≫
      a ≪≫ b⟩
  | pred m hm =>
    obtain ⟨e⟩ := hm
    obtain ⟨a⟩ := nonempty_shift_neg_one_iso φ (A.shift (-m))
    obtain ⟨b⟩ := nonempty_shift_add_iso (R := GroundModules.ground k) A (-m) (-1)
    exact ⟨(shiftFunctorAdd' _ (-m : ℤ) (-1) _ rfl).app _ ≪≫ (shiftFunctor _ (-1 : ℤ)).mapIso e ≪≫
      a ≪≫ b⟩

end Shift

/-- **The shift by `n` of a D-module with value the field has value the field shifted by `n`.** -/
theorem isShiftedField_shift {u₀ : hoFunctor.obj (QCoh (deRham (point k)) : SSet.{u + 1})}
    (h₀ : IsShiftedField 0 u₀) (n : ℤ) :
    letI := suspensionHasShift (isStableCategory_qcoh (deRham (point k)))
    IsShiftedField n (u₀⟦n⟧) := by
  have hQ := isStableCategory_qcoh (deRham (point k))
  have hR := isStableCategory_moduleCategory (GroundModules.ground k)
  have := hQ.quasicategory
  have : Quasicategory (underlying (modProj ((dgPoints.algebra (deRham (point k))).app _
      (groundDeRhamPoint k))) : SSet.{u + 1}) := hR.quasicategory
  have : Quasicategory (moduleCategory (GroundModules.ground k)) := hR.quasicategory
  let := suspensionHasShift hQ
  let := suspensionHasShift hR
  obtain ⟨v, rfl⟩ : ∃ v, hoObj v = u₀ := ⟨u₀.as.as, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, hoObj w = (hoObj v)⟦n⟧ := ⟨((hoObj v)⟦n⟧).as.as, rfl⟩
  have h := IsShift.map (fun _ _ => IsEquivalence.isSuspension_app
      (isEquivalence_underlyingEvaluation_groundDeRhamPoint k))
    ((isShift_iff (suspensionShiftIso hQ) hQ n v w).2 ⟨eqToIso hw.symm⟩)
  obtain ⟨a⟩ := (isShift_iff (suspensionShiftIso hR) hR n _ _).1 h
  obtain ⟨e⟩ := h₀
  obtain ⟨b⟩ := nonempty_shift_field_iso (suspensionShiftIso hR) n
  rw [← hw]
  exact ⟨a.symm ≪≫ (shiftFunctor _ n).mapIso e ≪≫ b⟩

/-- **The endomorphisms of a shift of the field are the scalars.** -/
theorem bijective_hoScalar {n : ℤ} {Q : hoFunctor.obj (moduleCategory (GroundModules.ground k))}
    (e : Q ≅ hoObj (moduleObject (GroundModules.ground k)
      ((SemifreeModule.unit (groundAlgebra k).obj).shift n))) :
    Function.Bijective fun c : k => hoScalar c Q := by
  let N := (SemifreeModule.unit (groundAlgebra k).obj).shift n
  let P : hoFunctor.obj (moduleCategory (GroundModules.ground k)) :=
    hoObj (moduleObject (GroundModules.ground k) N)
  suffices h : Function.Bijective fun c : k => hoScalar c P by
    have hc (c : k) : hoScalar c Q = (e.homCongr e).symm (hoScalar c P) := by
      refine ((e.homCongr e).symm_apply_eq.2 ?_).symm
      rw [Iso.homCongr_apply, ← scalarEnd_naturality, e.inv_hom_id_assoc]
    exact (funext hc : (fun c : k => hoScalar c Q) = _) ▸ (e.homCongr e).symm.bijective.comp h
  let : Module k (N.toDGModule.homology n) :=
    Module.compHom _ (algebraMap k (CommDGAlgCat.zeroHomology (groundAlgebra k)))
  have hsmul : ∀ (c : k) (z : N.toDGModule.homology n),
      c • z = algebraMap k (CommDGAlgCat.zeroHomology (groundAlgebra k)) c • z := fun _ _ => rfl
  let F := GroundDual.homFunctional N.toDGModule n hsmul
  let l := F (DGModule.homId N.toDGModule)
  have hl : Function.Bijective l := by
    refine ⟨(injective_iff_map_eq_zero l).2 fun z hz => ?_, fun c => ?_⟩
    · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
      change GroundDual.coef n x.1 = 0 at hz
      have hx : x = 0 := Subtype.ext ((GroundDual.mult_coef n x.1).symm.trans
        ((congrArg (GroundDual.mult n) hz).trans (Finsupp.single_zero _)))
      rw [hx]
      rfl
    · exact ⟨QuotientAddGroup.mk (⟨GroundDual.mult n c, GroundDual.mult_mem n c,
        GroundDual.d_eq_zero n _⟩ : N.toDGModule.cycles n), Finsupp.single_eq_same⟩
  obtain ⟨z, hz⟩ := hl.2 1
  have key (c : k) : F (algebraMap k (CommDGAlgCat.zeroHomology (groundAlgebra k)) c •
      DGModule.homId N.toDGModule) = c • l :=
    GroundDual.homFunctional_smul _ n hsmul c _
  have hb : Function.Bijective fun c : k =>
      algebraMap k (CommDGAlgCat.zeroHomology (groundAlgebra k)) c •
        DGModule.homId N.toDGModule := by
    refine ⟨fun c c' h => ?_, fun y => ⟨F y z,
      (GroundDual.homFunctional_bijective N.toDGModule n hsmul).1 ((key _).trans
        (LinearMap.ext fun w => ?_))⟩⟩
    · have h' := LinearMap.congr_fun ((key c).symm.trans ((congrArg F h).trans (key c'))) z
      simpa [hz] using h'
    · have hw : w = l w • z := hl.1 (by rw [map_smul, hz, smul_eq_mul, mul_one])
      rw [LinearMap.smul_apply, smul_eq_mul]
      conv_rhs => rw [hw, map_smul, smul_eq_mul]
      exact mul_comm _ _
  exact (funext fun c => scalarEnd_moduleObject _ : (fun c : k => hoScalar c P) = _) ▸
    hoClass_bijective.comp hb

/-- **The endomorphisms of a D-module on the point with value a shift of the field are the
scalars**, as rings. -/
theorem exists_ringEquiv_end {n : ℤ} {u : hoFunctor.obj (QCoh (deRham (point k)) : SSet.{u + 1})}
    (hu : IsShiftedField n u) :
    letI := hoPreadditive (isStableCategory_qcoh (deRham (point k)))
    ∃ σ : k ≃+* End u, ∀ c, (hoEvaluation k).map (σ c) = hoScalar c _ := by
  have hQ := isStableCategory_qcoh (deRham (point k))
  have hR := isStableCategory_moduleCategory (GroundModules.ground k)
  let := hoPreadditive hQ
  let := hoPreadditive hR
  have : HasFiniteBiproducts (hoFunctor.obj (QCoh (deRham (point k)) : SSet.{u + 1})) :=
    hasFiniteBiproducts_hoFunctor hQ
  have : HasFiniteBiproducts (hoFunctor.obj (moduleCategory (GroundModules.ground k))) :=
    hasFiniteBiproducts_hoFunctor hR
  have := hasBinaryBiproducts_of_finite_biproducts
    (hoFunctor.obj (QCoh (deRham (point k)) : SSet.{u + 1}))
  have := hasBinaryBiproducts_of_finite_biproducts
    (hoFunctor.obj (moduleCategory (GroundModules.ground k)))
  have : (hoEvaluation k).IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_underlyingEvaluation_groundDeRhamPoint k)
  have := preservesBinaryBiproducts_of_preservesBinaryProducts (hoEvaluation k)
  have : (hoEvaluation k).Additive := Functor.additive_of_preservesBinaryBiproducts _
  obtain ⟨e⟩ := hu
  let X := (hoEvaluation k).obj u
  let S : k →+* CatCenter (hoFunctor.obj (moduleCategory (GroundModules.ground k))) :=
    (scalarCenter (GroundModules.ground k)).comp
      (algebraMap k (CommDGAlgCat.zeroHomology (groundAlgebra k)))
  let ρ : k →+* End X :=
    { toFun := fun c => hoScalar c X
      map_one' := NatTrans.congr_app S.map_one X
      map_mul' := fun c c' => NatTrans.congr_app (S.map_mul c c') X
      map_zero' := NatTrans.congr_app S.map_zero X
      map_add' := fun c c' => NatTrans.congr_app (S.map_add c c') X }
  let θ : End u →+* End X :=
    { (hoEvaluation k).mapEnd u with
      map_zero' := (hoEvaluation k).map_zero u u
      map_add' := fun f g => (hoEvaluation k).map_add (f := f) (g := g) }
  have hθ : Function.Bijective θ :=
    (Functor.FullyFaithful.ofFullyFaithful (hoEvaluation k)).homEquiv.bijective
  have hρ : Function.Bijective ρ := bijective_hoScalar e
  let σ : k ≃+* End u :=
    (RingEquiv.ofBijective ρ hρ).trans (RingEquiv.ofBijective θ hθ).symm
  refine ⟨σ, fun c => ?_⟩
  change θ ((RingEquiv.ofBijective θ hθ).symm (ρ c)) = ρ c
  exact (RingEquiv.ofBijective θ hθ).apply_symm_apply (ρ c)

end DerivedGeometry.Prestack

end
