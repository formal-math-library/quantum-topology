/-
Exactness of the descent complex of a change of objects near the image of the marked arrows.
-/
import Canon.Lemmas.DerivedGeometry.SupportConditions.FiniteDimension.AtPoint
import Canon.Lemmas.DerivedGeometry.SupportConditions.FiniteDimension.BaseChangeCochains
import Canon.Lemmas.DerivedGeometry.SupportConditions.FiniteDimension.CartesianPoint
import Canon.Lemmas.DerivedGeometry.SupportConditions.FiniteDimension.Devissage

/-!
# The descent complex near the image

For a flat change of objects `p : U ⟶ W` of a nerve and a cartesian module `M`, the descent
complex of `M` is, at the point, the cochain complex of the base changes of the value of `M` to
the marked nerve. Hence kernel, cokernel and higher homology vanish near the primes in the image
of the marked arrows, and the homology vanishes above a bound in terms of the heights alone.
-/

open CategoryTheory Limits Opposite FintypeCat

universe u

namespace DerivedGeometry.SupportConditions.NerveModule

open ChangeOfRings ModuleCat

variable {U W : FintypeCat.{0} ⥤ CommRingCat.{u}} (p : U ⟶ W) {M : NerveModule U}

/-- The objects mapping to the marked nerve, as a natural transformation. -/
noncomputable def markedBaseNat :
    (Functor.const FintypeCat.{0}).obj (U.obj point) ⟶ markedNerve p where
  app T := markedBase p T
  naturality _ _ f := (Category.id_comp _).trans (markedBase_map p f).symm

variable (hM : IsCartesian M)

/-- The transition maps on the marked nerve match those of the base changes. -/
theorem liftAddHom_baseChangeMap {S T : FintypeCat.{0}} (s : S) (t : T) (f : S ⟶ T)
    (z : (extendScalars (markedBase p S).hom).obj ((eval U point).obj M)) :
    liftAddHom (pointToMarkedHom p hM t)
      (baseChangeMap (markedBaseNat p) ((eval U point).obj M) f z) =
      markedValueMap p M f (liftAddHom (pointToMarkedHom p hM s) z) := by
  refine DFunLike.congr_fun (show (liftAddHom (pointToMarkedHom p hM t)).comp
      (baseChangeMap (markedBaseNat p) ((eval U point).obj M) f) =
      (markedValueMap p M f).comp (liftAddHom (pointToMarkedHom p hM s)) from
    extendScalars_addHom_ext fun v n ↦ ?_) z
  refine (congrArg (liftAddHom (pointToMarkedHom p hM t))
    (baseChangeMap_tmul (markedBaseNat p) _ f v n)).trans ((liftAddHom_tmul _ _ n).trans (Eq.trans ?_
      ((congrArg (markedValueMap p M f) (liftAddHom_tmul (pointToMarkedHom p hM s) v n)).trans
        (extendSquareAddHom_smul _ _ v (pointToMarked p hM s n))).symm))
  exact congrArg (fun y : markedValue p M T ↦ markedMap p f v • y)
    (markedValueMap_pointToMarked p hM s t f n).symm

/-- The base change to the marked nerve as the push forward at the point. -/
noncomputable def baseChangePushEquiv {T : FintypeCat.{0}} (t : T) :
    (baseChangeFunctor (markedBaseNat p) ((eval U point).obj M)).obj T ≅
      (eval U point).obj ((pushFunctor ((restrictAlong p).obj (extendAlong p M))).obj T) :=
  let E := AddEquiv.ofBijective _ (bijective_toMarkedValue p M T)
  let L := AddEquiv.ofBijective _ (bijective_liftAddHom_pointToMarked p hM t)
  let e : (baseChangeFunctor (markedBaseNat p) ((eval U point).obj M)).obj T ≃+
      (eval U point).obj ((pushFunctor ((restrictAlong p).obj (extendAlong p M))).obj T) :=
    L.trans E.symm
  let src : ModuleCat.{u} (U.obj point) :=
    (baseChangeFunctor (markedBaseNat p) ((eval U point).obj M)).obj T
  let tgt : ModuleCat.{u} (U.obj point) :=
    (eval U point).obj ((pushFunctor ((restrictAlong p).obj (extendAlong p M))).obj T)
  let e' : src ≃ₗ[U.obj point] tgt :=
    { e with
      map_smul' := fun a z ↦ E.injective <| by
        refine (E.apply_symm_apply _).trans (Eq.trans ?_
          (extendSquareAddHom_smul (isPushout_marked p T).w _
            (U.map (inlHom point T) a) (E.symm (L z))).symm)
        refine (liftAddHom_smul (pointToMarkedHom p hM t) (markedBase p T a) z).trans ?_
        exact congrArg (fun y : markedValue p M T ↦ markedBase p T a • y)
          (E.apply_symm_apply (L z)).symm }
  e'.toModuleIso

/-- The comparison is inverse to the comparison with the marked nerve. -/
theorem toMarkedValue_baseChangePushEquiv {T : FintypeCat.{0}} (t : T)
    (z : (baseChangeFunctor (markedBaseNat p) ((eval U point).obj M)).obj T) :
    toMarkedValue p M T ((baseChangePushEquiv p hM t).hom z) =
      liftAddHom (pointToMarkedHom p hM t) z :=
  (AddEquiv.ofBijective _ (bijective_toMarkedValue p M T)).apply_symm_apply _

/-- The descent complex at the point is the cochain complex of the base changes. -/
noncomputable def baseChangeCochainsIso :
    FintypeCat.cochains.obj (baseChangeFunctor (markedBaseNat p) ((eval U point).obj M)) ≅
      FintypeCat.cochains.obj
        (pushFunctor ((restrictAlong p).obj (extendAlong p M)) ⋙ eval U point) :=
  (AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{u} (U.obj point))).mapIso
    (NatIso.ofComponents (fun n ↦ baseChangePushEquiv p hM (T := ofSimplex.obj n) (0 : Fin (n.len + 1)))
      fun {m n} f ↦ ModuleCat.hom_ext <| LinearMap.ext fun z ↦
        (bijective_toMarkedValue p M (ofSimplex.obj n)).injective <| by
          refine (toMarkedValue_baseChangePushEquiv p hM (T := ofSimplex.obj n) (0 : Fin (n.len + 1))
            _).trans ((liftAddHom_baseChangeMap p hM (S := ofSimplex.obj m) (T := ofSimplex.obj n)
              (0 : Fin (m.len + 1)) (0 : Fin (n.len + 1)) (ofSimplex.map f) z).trans ?_)
          refine Eq.trans ?_ (toMarkedValue_naturality p M (ofSimplex.map f) _).symm
          exact congrArg (markedValueMap p M (ofSimplex.map f))
            (toMarkedValue_baseChangePushEquiv p hM (T := ofSimplex.obj m) (0 : Fin (m.len + 1)) z).symm)

/-- The homology of the descent complex at the point. -/
noncomputable def evalHomologyIso (j : ℕ) :
    (eval U point).obj ((pushComplex ((restrictAlong p).obj (extendAlong p M))).homology j) ≅
      (FintypeCat.cochains.obj
        (baseChangeFunctor (markedBaseNat p) ((eval U point).obj M))).homology j :=
  (((pushComplex ((restrictAlong p).obj (extendAlong p M))).sc j).mapHomologyIso
      (eval U point)).symm ≪≫
    (HomologicalComplex.homologyFunctor _ _ j).mapIso
      (mapCochainsIso (eval U point) _ ≪≫ (baseChangeCochainsIso p hM).symm)

/-- The augmentation is the map to the push forward from one point. -/
theorem baseChangePushEquiv_augmentation (n : (eval U point).obj M) :
    (baseChangePushEquiv p hM (T := of (Fin 1)) (0 : Fin 1)).hom
        (baseChangeAugmentation (markedBaseNat p) _ n) =
      (eval U point).map (toPushZero hM (extendAlongHom p M)) n := by
  refine (bijective_toMarkedValue p M (of (Fin 1))).injective ?_
  refine (toMarkedValue_baseChangePushEquiv p hM (T := of (Fin 1)) (0 : Fin 1) _).trans ?_
  exact ((liftAddHom_tmul (pointToMarkedHom p hM (T := of (Fin 1)) (0 : Fin 1)) 1 n).trans
    (one_smul _ _))

variable {p}
variable (hp : IsVertexwise p) (hU : IsGroupoidNerve U) (hflat : ∀ T, (p.app T).hom.Flat)
include hp hU hflat hM

/-- The higher homology of the descent complex vanishes near the image. -/
theorem exists_notMem_smul_homology_eval_eq_zero (P : Ideal ((markedNerve p).obj point)) [P.IsPrime]
    {j : ℕ} (hj : 1 ≤ j)
    (x : (eval U point).obj ((pushComplex ((restrictAlong p).obj (extendAlong p M))).homology j)) :
    ∃ a ∉ P.comap (baseHom (markedBaseNat p) point).hom, a • x = 0 := by
  obtain ⟨a, ha, h⟩ := exists_notMem_smul_homology_baseChange_eq_zero (η := markedBaseNat p)
    ((eval U point).obj M) (hp.isPushout_markedNerve hU) (flat_markedBase p hU hflat point) P hj
    ((evalHomologyIso p hM j).hom x)
  refine ⟨a, ha, (evalHomologyIso p hM j).toLinearEquiv.injective ?_⟩
  rw [map_smul, map_zero]
  exact h

/-- The kernel of the map to the descent complex vanishes near the image. -/
theorem exists_notMem_smul_kernel_eq_zero (P : Ideal ((markedNerve p).obj point)) [P.IsPrime]
    (x : (eval U point).obj (kernel (toPushCycles hM (extendAlongHom p M)))) :
    ∃ a ∉ P.comap (baseHom (markedBaseNat p) point).hom, a • x = 0 := by
  let y := (eval U point).map (kernel.ι (toPushCycles hM (extendAlongHom p M))) x
  have hy : (eval U point).map (toPushZero hM (extendAlongHom p M)) y = 0 := by
    rw [← show toPushCycles hM (extendAlongHom p M) ≫ HomologicalComplex.iCycles _ 0 =
      toPushZero hM (extendAlongHom p M) from HomologicalComplex.liftCycles_i _ _ _ _ _,
      Functor.map_comp, ConcreteCategory.comp_apply, eval_kernel_ι, map_zero]
  obtain ⟨a, ha, h⟩ := (exists_notMem_smul_mem_range_baseChangeAugmentation (η := markedBaseNat p)
    ((eval U point).obj M) (hp.isPushout_markedNerve hU) (flat_markedBase p hU hflat point) P).1 y
    ((baseChangePushEquiv p hM (T := of (Fin 1)) (0 : Fin 1)).toLinearEquiv.injective
      (((baseChangePushEquiv_augmentation p hM y).trans hy).trans (map_zero _).symm))
  refine ⟨a, ha, injective_eval_map (kernel.ι (toPushCycles hM (extendAlongHom p M))) point ?_⟩
  rw [map_smul, map_zero]
  exact h

/-- The cokernel of the map to the zero cycles of the descent complex vanishes near the image. -/
theorem exists_notMem_smul_cokernel_eq_zero (P : Ideal ((markedNerve p).obj point)) [P.IsPrime]
    (x : (eval U point).obj (cokernel (toPushCycles hM (extendAlongHom p M)))) :
    ∃ a ∉ P.comap (baseHom (markedBaseNat p) point).hom, a • x = 0 := by
  let Q := (restrictAlong p).obj (extendAlong p M)
  let B := baseChangeFunctor (markedBaseNat p) ((eval U point).obj M)
  let κ := toPushCycles hM (extendAlongHom p M)
  let i : (pushComplex Q).cycles 0 ⟶ (pushComplex Q).X 0 := (pushComplex Q).iCycles 0
  obtain ⟨c, rfl⟩ := surjective_eval_cokernel_π κ point x
  let z := (eval U point).map i c
  let Φ := (baseChangeCochainsIso p hM).inv.f 0
  let z₀ : (eval U point).obj ((pushFunctor Q).obj (of (Fin 1))) := z
  have hz : ((FintypeCat.cochains.obj B).d 0 1).hom (Φ z₀) = 0 := by
    have h₁ := congr($((baseChangeCochainsIso p hM).inv.comm 0 1) z₀)
    refine h₁.trans ((congrArg ((baseChangeCochainsIso p hM).inv.f 1) ?_).trans (map_zero _))
    have h₂ := congr($(((mapCochainsIso (eval U point) (pushFunctor Q)).hom.comm 0 1)) z₀)
    refine h₂.trans ?_
    change (eval U point).map ((pushComplex Q).d 0 1) ((eval U point).map i c) = 0
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, HomologicalComplex.iCycles_d,
      Functor.map_zero]
    rfl
  obtain ⟨a, ha, n, hn⟩ := (exists_notMem_smul_mem_range_baseChangeAugmentation
    (η := markedBaseNat p) ((eval U point).obj M) (hp.isPushout_markedNerve hU)
    (flat_markedBase p hU hflat point) P).2 (Φ z₀) hz
  refine ⟨a, ha, ?_⟩
  have key : (eval U point).map κ n = a • c := injective_eval_map i point <| by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp,
      show κ ≫ i = toPushZero hM (extendAlongHom p M) from
        HomologicalComplex.liftCycles_i _ _ _ _ _, map_smul]
    refine (baseChangePushEquiv_augmentation p hM n).symm.trans ?_
    refine (congrArg (baseChangePushEquiv p hM (T := of (Fin 1)) (0 : Fin 1)).hom hn).trans ?_
    refine ((baseChangePushEquiv p hM (T := of (Fin 1)) (0 : Fin 1)).hom.hom.map_smul a _).trans
      (congrArg (fun w : (eval U point).obj ((pushFunctor Q).obj (of (Fin 1))) ↦ a • w) ?_)
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (HomologicalComplex.congr_hom (baseChangeCochainsIso p hM).inv_hom_id 0)) z₀
  rw [← map_smul, ← key, ← ConcreteCategory.comp_apply, ← Functor.map_comp, cokernel.condition,
    Functor.map_zero]
  rfl

/-- The homology of the descent complex has no cochains above a bound given by the heights. -/
theorem isZero_cochains_homology_pushComplex_of_height_le [IsNoetherianRing (U.obj point)] {n : ℕ}
    (hn : ∀ q : Ideal (U.obj point), q.IsPrime → q.height ≤ n) {j : ℕ} (hj : n ^ 2 + 1 ≤ j) :
    IsZero ((cochains U).obj
      ((pushComplex ((restrictAlong p).obj (extendAlong p M))).homology j)) := by
  have hH : IsCartesian ((pushComplex ((restrictAlong p).obj (extendAlong p M))).homology j) :=
    IsCartesian.homology hU (pushComplex ((restrictAlong p).obj (extendAlong p M))) (fun i ↦ by
      have h : IsCartesian ((pushFunctor ((restrictAlong p).obj (extendAlong p M))).obj
          (of (Fin (i + 1)))) :=
        isCartesian_push (of (Fin (i + 1)))
          ((eval U (of (Fin (i + 1)))).obj ((restrictAlong p).obj (extendAlong p M))) hU
      exact h) j
  have h0 : Subsingleton ((eval U point).obj
      ((pushComplex ((restrictAlong p).obj (extendAlong p M))).homology j)) :=
    ModuleCat.subsingleton_of_isZero
      ((isZero_homology_baseChange_of_height_le (η := markedBaseNat p) ((eval U point).obj M)
        (hp.isPushout_markedNerve hU) (flat_markedBase p hU hflat point) hn hj).of_iso
          (evalHomologyIso p hM j))
  exact hH.isZero_cochains (@AddCommGrpCat.isZero_of_subsingleton _ h0)

end DerivedGeometry.SupportConditions.NerveModule
