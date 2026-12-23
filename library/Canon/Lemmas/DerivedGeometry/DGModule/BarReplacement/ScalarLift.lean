import Canon.Lemmas.DerivedGeometry.Cells.Semifree
import Canon.Lemmas.DerivedGeometry.DGModule.BarReplacement.Along

/-!
# The sections of the replacements are natural over the ground ring

In a contracted resolution an element with scalar coefficients whose boundary has scalar
coefficients is the section of its image.  So the sections commute with the scalars and with the
lifts of multilinear maps, and a map of tuples out of modules over the ground ring lifts to the
semifree replacements, naturally in both tuples.

## Main definitions and results

* `DerivedGeometry.ContractedResolution.sec_eq_of_mem`,
  `DerivedGeometry.ContractedResolution.IsLift.toFun_sec`;
* `DerivedGeometry.ModuleTuple.liftScalar π u`, with `liftScalar_comp`, `comp_liftScalar`.
-/

universe u v

open CategoryTheory InfinityCat DerivedGeometry.Koszul

namespace DerivedGeometry

namespace ContractedResolution

section Sec

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k} {M : DGModule A}
  (R : ContractedResolution M)

/-- An element with scalar coefficients and such a boundary is the section of its image. -/
theorem sec_eq_of_mem {z : R.Q.toDGModule.carrier} (hz : z ∈ R.Q.scalarSpan)
    (hdz : R.Q.toDGModule.d z ∈ R.Q.scalarSpan) : R.sec (R.map.toLinearMap z) = z := by
  have h := R.d_homotopy z
  rw [R.homotopy_eq_zero hz, map_zero, R.homotopy_eq_zero hdz, add_zero] at h
  exact (sub_eq_zero.1 h.symm).symm

/-- The section commutes with the scalars. -/
theorem sec_algebraMap_smul (c : k) (x : M.carrier) :
    R.sec (algebraMap k A.carrier c • x) = algebraMap k A.carrier c • R.sec x := by
  refine Eq.trans ?_ (R.sec_eq_of_mem (z := algebraMap k A.carrier c • R.sec x)
    (R.Q.algebraMap_smul_mem_scalarSpan c (R.sec_mem_scalarSpan x)) ?_)
  · rw [R.map.toLinearMap.map_smul, R.map_sec]
  · rw [R.Q.toDGModule.d_smul _ (SetLike.algebraMap_mem_graded A.deg c), d_algebraMap_eq_zero,
      zero_smul, zero_add, Int.negOnePow_zero, Units.val_one, one_smul, R.d_sec]
    exact R.Q.algebraMap_smul_mem_scalarSpan c (R.sec_mem_scalarSpan _)

/-- The section of a homogeneous element. -/
noncomputable def secHomog (x : M.Homog) : R.Q.toDGModule.Homog :=
  ⟨x.degree, R.sec x.val, R.sec_mem x.mem⟩

end Sec

variable {k : Type v} [CommRing k] {A B : CommDGAlgCat.{u} k} {p : ℕ}
  {M : Fin p → DGModule A.obj} {N : DGModule B.obj} {φ : A.obj ⟶ B.obj} {S : Finset (Fin p)}
  {R : ∀ a, ContractedResolution (M a)} {R' : ContractedResolution N}
  {f : MultilinearMap φ M S N}
  {g : MultilinearMap φ (fun a => (R a).Q.toDGModule) S R'.Q.toDGModule}

/-- A lift commutes with the sections. -/
theorem IsLift.toFun_sec (hg : IsLift R R' f g) (x : ∀ a, (M a).Homog) :
    g.toFun (fun a => (R a).secHomog (x a)) = R'.sec (f.toFun x) := by
  have hmem : ∀ y : ∀ a, (R a).Q.toDGModule.Homog, (∀ a ∈ S, (y a).val ∈ (R a).Q.scalarSpan) →
      g.toFun y ∈ R'.Q.scalarSpan := fun y hy =>
    g.mem_of_mem_scalarSpan (M := fun a => (R a).Q) R'.Q.scalarSpan
      (fun c _ hv => R'.Q.algebraMap_smul_mem_scalarSpan c hv) hg.gen_mem y hy
  refine (R'.sec_eq_of_mem (hmem _ fun a _ => (R a).sec_mem_scalarSpan _) ?_).symm.trans ?_
  · rw [g.d_apply']
    refine sum_mem fun a _ => zsmul_mem (hmem _ fun b _ => ?_) _
    rcases eq_or_ne b a with rfl | h
    · rw [DGModule.slot, Function.update_self]
      show (R b).Q.toDGModule.d ((R b).sec (x b).val) ∈ _
      rw [(R b).d_sec]
      exact (R b).sec_mem_scalarSpan _
    · rw [DGModule.slot, Function.update_of_ne h]
      exact (R b).sec_mem_scalarSpan _
  · rw [hg.map_apply]
    exact congrArg R'.sec (congrArg f.toFun (funext fun a =>
      DGModule.Homog.ext rfl ((R a).map_sec _)))

end ContractedResolution

namespace ModuleTuple

variable {k : Type u} [Field k] {F : CommDGAlgCat.{u} k ⥤ CommDGAlgCat.{u} k}
  (π : F ⟶ 𝟭 (CommDGAlgCat.{u} k)) {n : FinPtd.{u}}
  {M : Fin n.card → DGModule (groundAlgebra k).obj} {X Y : ModuleTuple.{u} k}

variable (u : (⟨groundAlgebra k, n, M⟩ : ModuleTuple.{u} k) ⟶ X)

/-- A map out of modules over the ground ring, followed by the sections, as a map to the
replacements. -/
noncomputable def liftScalar :
    (⟨groundAlgebra k, n, M⟩ : ModuleTuple.{u} k) ⟶ replacementObj (restrictObj π X) where
  algHom := fromGround (F.obj X.alg)
  indexHom := u.indexHom
  maps j :=
    { toFun := fun x => (memberResolution (restrictObj π X) j).sec ((u.maps j).toFun x)
      mem' := fun x => (memberResolution (restrictObj π X) j).sec_mem ((u.maps j).mem' x)
      congr' := fun h => congrArg _ ((u.maps j).congr' h)
      map_add' := fun {a} ha x n v w hv hw =>
        (congrArg _ ((u.maps j).map_add' ha x v w hv hw)).trans (map_add _ _ _)
      map_smul' := fun {a} ha x e r hr => by
        refine (congrArg _ ((u.maps j).map_smul' ha x r hr)).trans ?_
        refine (map_zsmul _ _ _).trans (congrArg _ ?_)
        have hr' : algebraMap k (groundAlgebra k).obj.carrier r = r := rfl
        have hF : (fromGround (F.obj X.alg)).hom.toAlgHom r =
            algebraMap k (F.obj X.alg).obj.carrier r :=
          (congrArg _ hr'.symm).trans ((fromGround (F.obj X.alg)).hom.toAlgHom.commutes r)
        rw [hF]
        refine Eq.trans (congrArg _ ?_)
          ((memberResolution (restrictObj π X) j).sec_algebraMap_smul r _)
        refine congrArg (fun c : X.alg.obj.carrier => c • (u.maps j).toFun x) ?_
        rw [← hF]
        exact congrArg (fun q : groundAlgebra k ⟶ X.alg => q.hom.toAlgHom r)
          (groundAlgebra_hom_ext u.algHom (fromGround (F.obj X.alg) ≫ π.app X.alg))
      d_apply' := fun x => by
        refine ((memberResolution (restrictObj π X) j).d_sec _).trans ?_
        refine (congrArg _ ((u.maps j).d_apply' x)).trans ((map_sum _ _ _).trans ?_)
        exact Finset.sum_congr rfl fun a _ => map_zsmul _ _ _ }

/-- The lift is natural in the tuple of targets. -/
theorem liftScalar_comp (f : X ⟶ Y) :
    liftScalar π u ≫ (replacementAlong π).map f = liftScalar π (u ≫ f) := by
  refine Hom.ext (groundAlgebra_hom_ext _ _) rfl fun l x => ?_
  show ((crossing u.indexHom _ _).negOnePow : ℤ) •
      ((replacementHom (restrictHom π f)).maps l).toFun
        (fun j => (memberResolution (restrictObj π X) j).secHomog
          ⟨(MultilinearMap.values u.maps x j).degree, (MultilinearMap.values u.maps x j).val,
            (MultilinearMap.values u.maps x j).mem⟩) =
    (memberResolution (restrictObj π Y) l).sec (((crossing u.indexHom _ _).negOnePow : ℤ) •
      (f.maps l).toFun (MultilinearMap.values u.maps x))
  refine (congrArg _ ((isLift_replacementHom (restrictHom π f) l).toFun_sec _)).trans
    (map_zsmul (memberResolution (restrictObj π Y) l).sec _ _).symm

/-- The lift is natural in the modules over the ground ring. -/
theorem comp_liftScalar {m : FinPtd.{u}} {N : Fin m.card → DGModule (groundAlgebra k).obj}
    (t : (⟨groundAlgebra k, m, N⟩ : ModuleTuple.{u} k) ⟶ ⟨groundAlgebra k, n, M⟩) :
    t ≫ liftScalar π u = liftScalar π (t ≫ u) :=
  Hom.ext (groundAlgebra_hom_ext _ _) rfl fun l _ =>
    (map_zsmul (memberResolution (restrictObj π X) l).sec _ _).symm

end ModuleTuple

end DerivedGeometry
