/-
Vanishing of cohomology by descent along push forwards.
-/
import Canon.Lemmas.DerivedGeometry.SupportConditions.FiniteDimension.Push
import Canon.Lemmas.Homology.ComplexOfComplexes

/-!
# Descent along push forwards

For a module `Q` over a nerve the push forwards from `1, 2, …` points form a complex of acyclic
modules, whose complex of zeroth cohomologies is the cochain complex of `Q`. If a module maps to
its zero cycles, bounds on the cohomology of kernel, cokernel and homology modules and on the
cochains of `Q` therefore bound the cohomology of that module.
-/

open CategoryTheory Limits Opposite FintypeCat

universe u

namespace DerivedGeometry.SupportConditions.NerveModule

open ChangeOfRings ModuleCat

variable {U : FintypeCat.{0} ⥤ CommRingCat.{u}}

section Base

variable {T : FintypeCat.{0}} (Q : ModuleCat.{u} (U.obj T))

variable (T) in
/-- The trivial extension of scalars does nothing. -/
noncomputable def baseEquiv : Extend (𝟙 T) Q ≃+ Q :=
  let g := ((extendRestrictScalarsAdj (U.map (𝟙 T)).hom).homEquiv Q Q).symm (idSemilinear U T Q)
  have hg : ∀ q, g.hom (extendUnitAddHom (U.map (𝟙 T)) Q q) = q := fun q ↦
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (((extendRestrictScalarsAdj (U.map (𝟙 T)).hom).homEquiv_unit Q Q g).symm.trans
        (((extendRestrictScalarsAdj (U.map (𝟙 T)).hom).homEquiv Q Q).apply_symm_apply
          (idSemilinear U T Q)))) q
  { toFun := g.hom
    invFun := extendUnitAddHom (U.map (𝟙 T)) Q
    left_inv := fun z ↦ DFunLike.congr_fun
      (show (extendUnitAddHom (U.map (𝟙 T)) Q).comp g.hom.toAddMonoidHom = AddMonoidHom.id _ from
        extendScalars_addHom_ext fun a q ↦ by
          refine (congrArg (fun z ↦ extendUnitAddHom (U.map (𝟙 T)) Q (g.hom z))
            (tmul_eq_smul_extendUnitAddHom (U.map (𝟙 T)) Q a q)).trans ?_
          refine (congrArg (extendUnitAddHom (U.map (𝟙 T)) Q)
            ((g.hom.map_smul a (extendUnitAddHom (U.map (𝟙 T)) Q q)).trans
              (congrArg (fun y : Q ↦ a • y) (hg q)))).trans ?_
          refine (extendUnitAddHom_smul (U.map (𝟙 T)) Q a q).trans (Eq.trans ?_
            (tmul_eq_smul_extendUnitAddHom (U.map (𝟙 T)) Q a q).symm)
          exact congrArg (fun c : U.obj T ↦ c • extendUnitAddHom (U.map (𝟙 T)) Q q)
            (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (U.map_id T)) a)) z
    right_inv := hg
    map_add' := map_add _ }

end Base

variable (Q : NerveModule U)

/-- The push forwards of the values of a module from all simplices. -/
noncomputable abbrev pushComplex : CochainComplex (NerveModule U) ℕ :=
  FintypeCat.cochains.obj (pushFunctor Q)

instance : PreservesFiniteLimits (cochains U) where
  preservesFiniteLimits J _ _ := HomologicalComplex.preservesLimitsOfShape_of_eval _ fun n ↦
    inferInstanceAs (PreservesLimitsOfShape J (PresheafOfModules.toPresheaf.{u} _ ⋙
      (evaluation _ AddCommGrpCat.{u}).obj (op (op (of (Fin (n + 1)))))))

instance : PreservesFiniteColimits (cochains U) where
  preservesFiniteColimits J _ _ := HomologicalComplex.preservesColimitsOfShape_of_eval _ fun n ↦
    inferInstanceAs (PreservesColimitsOfShape J (PresheafOfModules.toPresheaf.{u} _ ⋙
      (evaluation _ AddCommGrpCat.{u}).obj (op (op (of (Fin (n + 1)))))))

instance : (cochains U).Additive where
  map_add := HomologicalComplex.hom_ext _ _ fun _ ↦ rfl

/-- The value of a module as the value of its push forward at the base. -/
noncomputable def baseIso (T : FintypeCat.{0}) :
    ((underlying U).obj Q).obj T ≅ (pushUnder U T ((eval U T).obj Q)).obj (Under.mk (𝟙 T)) where
  hom := AddCommGrpCat.ofHom (baseEquiv T ((eval U T).obj Q)).symm.toAddMonoidHom
  inv := AddCommGrpCat.ofHom (baseEquiv T ((eval U T).obj Q)).toAddMonoidHom
  hom_inv_id := AddCommGrpCat.hom_ext
    (AddMonoidHom.ext fun q ↦ (baseEquiv T ((eval U T).obj Q)).apply_symm_apply q)
  inv_hom_id := AddCommGrpCat.hom_ext
    (AddMonoidHom.ext fun z ↦ (baseEquiv T ((eval U T).obj Q)).symm_apply_apply z)

/-- Zeroth cohomology of the push forward from a nonempty set is the value there. -/
noncomputable def homologyZeroPushIso {T : FintypeCat.{0}} (t : T) :
    ((underlying U).obj Q).obj T ≅ ((cochains U).obj ((pushFunctor Q).obj T)).homology 0 :=
  baseIso Q T ≪≫ homologyZeroIso t (pushUnder U T ((eval U T).obj Q)) ≪≫
    (HomologicalComplex.homologyFunctor AddCommGrpCat.{u} _ 0).mapIso
      (FintypeCat.cochains.mapIso (underlyingPushIso U T ((eval U T).obj Q)).symm)

/-- `homologyZeroPushIso` is natural in the set. -/
theorem homologyZeroPushIso_naturality {T T' : FintypeCat.{0}} (t : T) (t' : T') (h : T ⟶ T') :
    ((underlying U).obj Q).map h ≫ (homologyZeroPushIso Q t').hom =
      (homologyZeroPushIso Q t).hom ≫
        HomologicalComplex.homologyMap ((cochains U).map ((pushFunctor Q).map h)) 0 := by
  let φ : appendUnder T ⋙ pushUnder U T ((eval U T).obj Q) ⟶
      appendUnder T' ⋙ pushUnder U T' ((eval U T').obj Q) :=
    { app := fun S ↦ AddCommGrpCat.ofHom (pushMapApp h ((restriction U h).app Q) S)
      naturality := fun _ _ f ↦
        AddCommGrpCat.hom_ext (pushMapApp_naturality h ((restriction U h).app Q) f) }
  let ψ : (pushUnder U T ((eval U T).obj Q)).obj (Under.mk (𝟙 T)) ⟶
      (pushUnder U T' ((eval U T').obj Q)).obj (Under.mk (𝟙 T')) :=
    AddCommGrpCat.ofHom (pushHom h h ((Category.id_comp h).trans (Category.comp_id h).symm)
      ((restriction U h).app Q))
  have hψ : augmentation (pushUnder U T ((eval U T).obj Q)) ≫ φ.app (of (Fin 1)) =
      ψ ≫ augmentation (pushUnder U T' ((eval U T').obj Q)) := by
    refine AddCommGrpCat.hom_ext (extendScalars_addHom_ext fun a q ↦ ?_)
    refine (congrArg (pushMapApp h ((restriction U h).app Q) (of (Fin 1)))
      (pushUnderMap_tmul ((eval U T).obj Q) (inrUnder (of (Fin 1)) T) a q)).trans
      ((pushMapApp_tmul h ((restriction U h).app Q) (of (Fin 1))
        (U.map (inrHom (of (Fin 1)) T) a) q).trans (Eq.trans ?_
        ((pushUnderMap_tmul ((eval U T').obj Q) (inrUnder (of (Fin 1)) T') (U.map h a)
          (transition Q h q)).symm.trans
          (congrArg (pushUnderMap ((eval U T').obj Q) (inrUnder (of (Fin 1)) T'))
            (pushHom_tmul h h ((Category.id_comp h).trans (Category.comp_id h).symm)
              ((restriction U h).app Q) a q).symm))))
    refine congrArg (fun c : U.obj ((appendRight T').obj (of (Fin 1))) ↦
      c ⊗ₜ[U.obj T',(U.map (inrHom (of (Fin 1)) T')).hom] transition Q h q) ?_
    change (U.map (inrHom (of (Fin 1)) T) ≫ U.map (appendMap h (of (Fin 1)))) a =
      (U.map h ≫ U.map (inrHom (of (Fin 1)) T')) a
    rw [← U.map_comp, ← U.map_comp]
    rfl
  have h₁ : ((underlying U).obj Q).map h ≫ (baseIso Q T').hom = (baseIso Q T).hom ≫ ψ := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun (q : (eval U T).obj Q) ↦ ?_)
    refine Eq.trans ?_ (pushHom_tmul h h ((Category.id_comp h).trans (Category.comp_id h).symm)
      ((restriction U h).app Q) (1 : U.obj T) q).symm
    exact congrArg (fun c : U.obj T' ↦ c ⊗ₜ[U.obj T',(U.map (𝟙 T')).hom] transition Q h q)
      (map_one (U.map h).hom).symm
  have h₂ := homologyZeroIso_naturality t t' φ ψ hψ
  have h₃ : FintypeCat.cochains.map φ ≫
      FintypeCat.cochains.map (underlyingPushIso U T' ((eval U T').obj Q)).inv =
      FintypeCat.cochains.map (underlyingPushIso U T ((eval U T).obj Q)).inv ≫
        (cochains U).map ((pushFunctor Q).map h) := by
    refine (FintypeCat.cochains.map_comp _ _).symm.trans (Eq.trans ?_
      (FintypeCat.cochains.map_comp _ _))
    exact congrArg FintypeCat.cochains.map (NatTrans.ext (funext fun S ↦
      (Category.comp_id _).trans (Category.id_comp _).symm))
  simp only [homologyZeroPushIso, Iso.trans_hom, Category.assoc]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
    ((Category.assoc _ _ _).trans (congrArg ((baseIso Q T).hom ≫ ·) ?_)))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂.symm).trans
    ((Category.assoc _ _ _).trans ((congrArg ((homologyZeroIso t _).hom ≫ ·) ?_).trans
      (Category.assoc _ _ _).symm)))
  refine (HomologicalComplex.homologyMap_comp _ _ _).symm.trans
    ((congrArg (HomologicalComplex.homologyMap · 0) h₃).trans ?_)
  exact HomologicalComplex.homologyMap_comp _ _ _

/-- The complex of zeroth cohomologies of the push forwards is the cochain complex. -/
noncomputable def homologyZeroPushComplexIso :
    ((HomologicalComplex.homologyFunctor AddCommGrpCat.{u} (ComplexShape.up ℕ) 0).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj
        (((cochains U).mapHomologicalComplex (ComplexShape.up ℕ)).obj (pushComplex Q)) ≅
      (cochains U).obj Q :=
  ((HomologicalComplex.homologyFunctor AddCommGrpCat.{u} (ComplexShape.up ℕ) 0).mapHomologicalComplex
      (ComplexShape.up ℕ)).mapIso (mapCochainsIso (cochains U) (pushFunctor Q)) ≪≫
    mapCochainsIso _ _ ≪≫
    (AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{u}).mapIso
      (show ofSimplex ⋙ ((pushFunctor Q ⋙ cochains U) ⋙
          HomologicalComplex.homologyFunctor AddCommGrpCat.{u} (ComplexShape.up ℕ) 0) ≅
          ofSimplex ⋙ (underlying U).obj Q from
        (NatIso.ofComponents (F := ofSimplex ⋙ (underlying U).obj Q)
          (G := ofSimplex ⋙ ((pushFunctor Q ⋙ cochains U) ⋙
            HomologicalComplex.homologyFunctor AddCommGrpCat.{u} (ComplexShape.up ℕ) 0))
          (fun n ↦ homologyZeroPushIso Q (T := ofSimplex.obj n) (0 : Fin (n.len + 1)))
          fun f ↦ homologyZeroPushIso_naturality Q _ _ (ofSimplex.map f)).symm)

variable {Q}

/-- Descent along push forwards bounds cohomology. -/
theorem isZero_homology_cochains_of_descent {M : NerveModule U}
    (ε : M ⟶ (pushComplex Q).cycles 0) {N r c : ℕ}
    (hker : ∀ i, N < i → IsZero (((cochains U).obj (kernel ε)).homology i))
    (hcoker : ∀ i, N < i → IsZero (((cochains U).obj (cokernel ε)).homology i))
    (hhom : ∀ j i, N < i →
      IsZero (((cochains U).obj ((pushComplex Q).homology (j + 1))).homology i))
    (hzero : ∀ j, r ≤ j → IsZero ((cochains U).obj ((pushComplex Q).homology j)))
    (hQ : ∀ j, c < j → IsZero (((cochains U).obj Q).homology j))
    (i : ℕ) (hi : N + max r c + 1 < i) : IsZero (((cochains U).obj M).homology i) := by
  let E := ((cochains U).mapHomologicalComplex (ComplexShape.up ℕ)).obj (pushComplex Q)
  let e : E.cycles 0 ≅ (cochains U).obj ((pushComplex Q).cycles 0) :=
    ((pushComplex Q).sc 0).mapCyclesIso (cochains U)
  let eH : ∀ j, E.homology j ≅ (cochains U).obj ((pushComplex Q).homology j) := fun j ↦
    ((pushComplex Q).sc j).mapHomologyIso (cochains U)
  refine CochainComplex.isZero_homology_of_map_cycles (E := E) (N := N) (r := r) (c := c)
    ((cochains U).map ε ≫ e.inv) ?_ ?_ ?_ ?_ ?_ ?_ i hi
  · exact fun i hi ↦ (hker i hi).of_iso ((HomologicalComplex.homologyFunctor _ _ i).mapIso
      (kernelCompMono _ _ ≪≫ (PreservesKernel.iso (cochains U) ε).symm))
  · exact fun i hi ↦ (hcoker i hi).of_iso ((HomologicalComplex.homologyFunctor _ _ i).mapIso
      (cokernelCompIsIso _ _ ≪≫ (PreservesCokernel.iso (cochains U) ε).symm))
  · exact fun j i hi ↦ isZero_homology_cochains_push U (of (Fin (j + 1))) (0 : Fin (j + 1)) _ hi
  · exact fun j i hi ↦ (hhom j i hi).of_iso
      ((HomologicalComplex.homologyFunctor _ _ i).mapIso (eH (j + 1)))
  · exact fun j hj ↦ (hzero j hj).of_iso (eH j)
  · exact fun j hj ↦ (hQ j hj).of_iso
      ((HomologicalComplex.homologyFunctor _ _ j).mapIso (homologyZeroPushComplexIso Q))

end DerivedGeometry.SupportConditions.NerveModule
