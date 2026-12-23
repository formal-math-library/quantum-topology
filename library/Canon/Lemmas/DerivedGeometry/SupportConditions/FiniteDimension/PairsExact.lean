/-
Exactness of the simplices of the stabiliser over pairs of points.
-/
import Canon.Lemmas.DerivedGeometry.SupportConditions.FiniteDimension.Amitsur
import Canon.Lemmas.DerivedGeometry.SupportConditions.FiniteDimension.PairsOverPoint

/-!
# Amitsur exactness over pairs of points

The rings of simplices of the stabiliser seen from a further point form a module valued functor
over the ring of pairs of points. When the arrows are faithfully flat over the pairs of points,
the cochains of this functor tensored with any module `N` are a resolution of `N`.
-/

open CategoryTheory Limits MonoidalCategory Opposite

universe u

namespace DerivedGeometry.SupportConditions

open FintypeCat

variable (U : FintypeCat.{0} ⥤ CommRingCat.{u})

/-- The ring of pairs of points over the invariants. -/
noncomputable abbrev pointPairs : CommRingCat.{u} :=
  (pairs U).obj (of PEmpty.{1})

/-- The rings `pairs U T` as modules over pairs of points. -/
noncomputable def pairsModule : FintypeCat.{0} ⥤ ModuleCat.{u} (pointPairs U) where
  obj T := (ModuleCat.restrictScalars ((pairs U).map (emptyTo T)).hom).obj
    (ModuleCat.of ((pairs U).obj T) ((pairs U).obj T))
  map {S T} f := ModuleCat.ofHom
    (X := (ModuleCat.restrictScalars ((pairs U).map (emptyTo S)).hom).obj
      (ModuleCat.of ((pairs U).obj S) ((pairs U).obj S)))
    (Y := (ModuleCat.restrictScalars ((pairs U).map (emptyTo T)).hom).obj
      (ModuleCat.of ((pairs U).obj T) ((pairs U).obj T)))
    { toFun := fun x ↦ ((pairs U).map f).hom x
      map_add' := map_add ((pairs U).map f).hom
      map_smul' := fun r x ↦ by
        let x' : (pairs U).obj S := x
        change ((pairs U).map f).hom (((pairs U).map (emptyTo S)).hom r * x') =
          ((pairs U).map (emptyTo T)).hom r * ((pairs U).map f).hom x'
        rw [map_mul, ← emptyTo_comp f, Functor.map_comp]
        rfl }
  map_id T := ModuleCat.hom_ext (LinearMap.ext fun x ↦ congr($((pairs U).map_id T) x))
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext fun x ↦ congr($((pairs U).map_comp f g) x))

/-- Multiply the value at an added point with the value elsewhere. -/
noncomputable def pairsMul (T : FintypeCat.{0}) :
    (pairsModule U).obj point ⊗ (pairsModule U).obj T ⟶
      (pairsModule U).obj ((appendRight point).obj T) :=
  let f := ((pairsModule U).map (inrHom T point)).hom
  let g := ((pairsModule U).map (inlHom T point)).hom
  let μ : (pairsModule U).obj point → (pairsModule U).obj T →
      (pairsModule U).obj ((appendRight point).obj T) := fun a x ↦
    (((pairs U).map (inrHom T point)).hom a * ((pairs U).map (inlHom T point)).hom x :
      (pairs U).obj ((appendRight point).obj T))
  ModuleCat.ofHom (Y := (pairsModule U).obj ((appendRight point).obj T)) <|
    TensorProduct.lift (M := (pairsModule U).obj point) (N := (pairsModule U).obj T)
      (P₂ := (pairsModule U).obj ((appendRight point).obj T)) <|
    LinearMap.mk₂ (pointPairs U) (Pₗ := (pairsModule U).obj ((appendRight point).obj T)) μ
      (fun a a' x ↦ (congrArg (fun y : (pairs U).obj _ ↦ y * ((pairs U).map (inlHom T point)).hom x)
        (map_add f a a')).trans (add_mul (R := (pairs U).obj _) _ _ _))
      (fun c a x ↦ (congrArg (fun y : (pairs U).obj _ ↦ y * ((pairs U).map (inlHom T point)).hom x)
        (map_smul f c a)).trans (mul_assoc (G := (pairs U).obj _) _ _ _))
      (fun a x x' ↦ (congrArg (fun y : (pairs U).obj _ ↦ ((pairs U).map (inrHom T point)).hom a * y)
        (map_add g x x')).trans (mul_add (R := (pairs U).obj _) _ _ _))
      (fun c a x ↦ (congrArg (fun y : (pairs U).obj _ ↦ ((pairs U).map (inrHom T point)).hom a * y)
        (map_smul g c x)).trans (mul_left_comm (G := (pairs U).obj _) _ _ _))

/-- The value of `pairsMul` on a pure tensor. -/
theorem pairsMul_tmul (T : FintypeCat.{0}) (a : (pairs U).obj point) (x : (pairs U).obj T) :
    (pairsMul U T).hom ((show (pairsModule U).obj point from a) ⊗ₜ
      (show (pairsModule U).obj T from x)) =
      ((pairs U).map (inrHom T point)).hom a * ((pairs U).map (inlHom T point)).hom x :=
  rfl

variable {U}

/-- Adding a point is tensoring with arrows over pairs of points. -/
theorem IsGroupoidNerve.bijective_pairsMul (hU : IsGroupoidNerve U) (T : FintypeCat.{0}) :
    Function.Bijective (pairsMul U T).hom := by
  let := ((pairs U).map (emptyTo point)).hom.toAlgebra
  let := ((pairs U).map (emptyTo T)).hom.toAlgebra
  let h := (CommRingCat.isPushout_tensorProduct (pointPairs U) ((pairs U).obj point)
    ((pairs U).obj T)).isoIsPushout _ _ (hU.isPushout_pairs T).flip
  have hl := (CommRingCat.isPushout_tensorProduct (pointPairs U) ((pairs U).obj point)
    ((pairs U).obj T)).inl_isoIsPushout_hom _ _ (hU.isPushout_pairs T).flip
  have hr := (CommRingCat.isPushout_tensorProduct (pointPairs U) ((pairs U).obj point)
    ((pairs U).obj T)).inr_isoIsPushout_hom _ _ (hU.isPushout_pairs T).flip
  have key : ∀ z, (pairsMul U T).hom z = h.hom.hom z := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => exact (map_zero (pairsMul U T).hom).trans (map_zero h.hom.hom).symm
    | add x y hx hy =>
      exact (map_add (pairsMul U T).hom x y).trans ((congrArg₂ (· + ·) hx hy).trans
        (map_add h.hom.hom x y).symm)
    | tmul a x =>
      let a' : (pairs U).obj point := a
      let x' : (pairs U).obj T := x
      refine (pairsMul_tmul U T a' x').trans (Eq.trans (congrArg₂ (· * ·) congr($hl a').symm
        congr($hr x').symm) ((map_mul h.hom.hom (a' ⊗ₜ[pointPairs U] (1 : (pairs U).obj T))
          ((1 : (pairs U).obj point) ⊗ₜ[pointPairs U] x')).symm.trans ?_))
      exact congrArg h.hom.hom (by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]; rfl)
  rw [funext key]
  exact ConcreteCategory.bijective_of_isIso h.hom

/-- Adding a point to a simplex is base change to arrows. -/
noncomputable def IsGroupoidNerve.pairsModuleAppendIso (hU : IsGroupoidNerve U) :
    appendRight point ⋙ pairsModule U ≅
      pairsModule U ⋙ tensorLeft ((pairsModule U).obj point) :=
  (NatIso.ofComponents (fun T ↦
      (LinearEquiv.ofBijective (pairsMul U T).hom (hU.bijective_pairsMul T)).toModuleIso)
    fun {S T} f ↦ by
      refine ModuleCat.MonoidalCategory.tensor_ext fun a x ↦ ?_
      let a' : (pairs U).obj point := a
      let x' : (pairs U).obj S := x
      refine (pairsMul_tmul U T a' (((pairs U).map f).hom x')).trans (Eq.trans ?_
        (congrArg ((pairs U).map ((appendRight point).map f)).hom
          (pairsMul_tmul U S a' x')).symm)
      refine Eq.trans ?_ (map_mul ((pairs U).map ((appendRight point).map f)).hom _ _).symm
      refine congrArg₂ (· * ·) ?_ ?_
      · refine Eq.trans ?_ congr($((pairs U).map_comp (inrHom S point)
          ((appendRight point).map f)) a')
        rfl
      · exact congr($((pairs U).map_comp f (inlHom T point)) x').symm.trans
          congr($((pairs U).map_comp (inlHom S point) ((appendRight point).map f)) x')).symm

variable (U) (N : ModuleCat.{u} (pointPairs U))

/-- The functor of simplices of the stabiliser, tensored with a module on pairs of points. -/
noncomputable abbrev pairsValue : FintypeCat.{0} ⥤ ModuleCat.{u} (pointPairs U) :=
  pairsModule U ⋙ tensorRight N

/-- The augmentation of the simplices of the stabiliser. -/
noncomputable def pairsAugmentation : N ⟶ (pairsValue U N).obj (of (Fin 1)) :=
  ModuleCat.ofHom (TensorProduct.mk (pointPairs U) ((pairsModule U).obj (of (Fin 1))) N
    (show (pairsModule U).obj (of (Fin 1)) from (1 : (pairs U).obj (of (Fin 1)))))

/-- The augmentation lands in the cocycles. -/
theorem pairsAugmentation_d :
    pairsAugmentation U N ≫ (FintypeCat.cochains.obj (pairsValue U N)).d 0 1 = 0 := by
  have h : ∀ i : Fin 2, pairsAugmentation U N ≫
      (pairsValue U N).map (homMk (Fin.succAbove i) : of (Fin 1) ⟶ of (Fin 2)) =
      ModuleCat.ofHom (TensorProduct.mk (pointPairs U) ((pairsModule U).obj (of (Fin 2))) N
        (show (pairsModule U).obj (of (Fin 2)) from (1 : (pairs U).obj (of (Fin 2))))) :=
    fun i ↦ ModuleCat.hom_ext (LinearMap.ext fun n ↦
      congrArg (fun c : (pairsModule U).obj (of (Fin 2)) ↦ c ⊗ₜ[pointPairs U] n)
        (map_one ((pairs U).map (homMk (Fin.succAbove i) : of (Fin 1) ⟶ of (Fin 2))).hom))
  rw [cochains_obj_d]
  refine (congrArg (pairsAugmentation U N ≫ ·) (Fin.sum_univ_two _)).trans ?_
  refine (Preadditive.comp_add _ _ _ _ _ _).trans ?_
  refine (congrArg₂ (· + ·) ((Preadditive.comp_zsmul _ _ _).trans (congrArg (_ • ·) (h 0)))
    ((Preadditive.comp_zsmul _ _ _).trans (congrArg (_ • ·) (h 1)))).trans ?_
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]
  refine (congrArg₂ (· + ·) (one_zsmul _) (neg_one_zsmul _)).trans ?_
  exact add_neg_cancel _

variable {U}

/-- On simplices, adding a point to the tensored simplices is base change to arrows. -/
noncomputable def IsGroupoidNerve.pairsValueAppendIso (hU : IsGroupoidNerve U) :
    ofSimplex ⋙ appendRight point ⋙ pairsValue U N ≅
      ofSimplex ⋙ pairsValue U N ⋙ tensorLeft ((pairsModule U).obj point) :=
  Functor.isoWhiskerLeft ofSimplex
    (Functor.isoWhiskerRight hU.pairsModuleAppendIso (tensorRight N) ≪≫
      NatIso.ofComponents (fun T ↦ α_ ((pairsModule U).obj point) ((pairsModule U).obj T) N)
        fun f ↦ associator_naturality_middle _ ((pairsModule U).map f) _)

section

variable (hU : IsGroupoidNerve U)
  (hff : ((pairs U).map (emptyTo point)).hom.FaithfullyFlat)

include hU hff

/-- Simplices of the stabiliser over pairs of points have no higher cohomology. -/
theorem IsGroupoidNerve.isZero_homology_pairsValue {n : ℕ} (hn : 1 ≤ n) :
    IsZero ((FintypeCat.cochains.obj (pairsValue U N)).homology n) := by
  let := ((pairs U).map (emptyTo point)).hom.toAlgebra
  have : Module.FaithfullyFlat (pointPairs U) ((pairs U).obj point) := hff
  exact FintypeCat.isZero_homology_cochains_of_faithfullyFlat
    (P := pointPairs U) (G := (pairs U).obj point) (F := pairsValue U N)
    (hU.pairsValueAppendIso N) hn

/-- The zeroth cohomology of the simplices of the stabiliser is the module. -/
theorem IsGroupoidNerve.mono_and_exact_pairsAugmentation :
    Mono (pairsAugmentation U N) ∧
      (ShortComplex.mk (X₂ := (pairsValue U N).obj (of (Fin 1))) (pairsAugmentation U N)
        ((FintypeCat.cochains.obj (pairsValue U N)).d 0 1 :
          (pairsValue U N).obj (of (Fin 1)) ⟶ (pairsValue U N).obj (of (Fin 2)))
        (pairsAugmentation_d U N)).Exact := by
  let := ((pairs U).map (emptyTo point)).hom.toAlgebra
  have : Module.FaithfullyFlat (pointPairs U) ((pairs U).obj point) := hff
  refine FintypeCat.mono_and_exact_of_faithfullyFlat
    (P := pointPairs U) (G := (pairs U).obj point) (F := pairsValue U N)
    (hU.pairsValueAppendIso N)
    (pairsAugmentation U N) (pairsAugmentation_d U N) (Iso.refl _) ?_
  refine ModuleCat.MonoidalCategory.tensor_ext fun a m ↦ ?_
  let a' : (pairs U).obj point := a
  refine congrArg (fun c : (pairsModule U).obj ((appendRight point).obj (of (Fin 1))) ↦
    c ⊗ₜ[pointPairs U] m) ?_
  refine (pairsMul_tmul U (of (Fin 1)) a' 1).trans ?_
  exact (congrArg (((pairs U).map (inrHom (of (Fin 1)) point)).hom a' * ·)
    (map_one ((pairs U).map (inlHom (of (Fin 1)) point)).hom)).trans (mul_one _)

end

end DerivedGeometry.SupportConditions
