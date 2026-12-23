/-
The bar complex of a pullback, open by open.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.Pullback
import Canon.Lemmas.Algebra.Homology.TensorBaseChange
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.Cover
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Resolution
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# The bar complex of a pullback, open by open

At an open `U` of the source of an equivariant morphism `φ`, with `V = φ.base U`, the sum of the
weights of the bar complex of a module is the extension of scalars from the functions on `V` to
those on `U` of the sum of the weights of the resolution of the module by free modules.  Thus
derived pullbacks are derived extensions of scalars, open by open.

## Main results

* `AlgebraicGeometry.GradedRingDiagram.BarOpen.barIso`
-/

open CategoryTheory CategoryTheory.Linear DirectSum TensorProduct

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram.BarOpen

open CategoryTheory.Linear.RightModule

/-- A function on the smaller ring moves across a tensor product. -/
theorem mul_tmul_eq {S R N : Type} [CommRing S] [CommRing R] (f : S →+* R) [AddCommGroup N]
    [Module S N] (s : S) (r : R) (n : N) :
    letI := f.toAlgebra
    (f s * r) ⊗ₜ[S] n = r ⊗ₜ[S] (s • n) :=
  letI := f.toAlgebra
  TensorProduct.smul_tmul s r n

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q} (φ : Map X Y) (U : P) (M : Y.Modules)

/-- The unit as an element of the bimodule. -/
def one (e : ℤ) : φ.homTo (⟨φ.base U, e⟩ : Y.Site) (⟨U, e⟩ : X.Site) :=
  ⟨1, by
    refine ⟨?_, fun h => absurd le_rfl h⟩
    show (1 : X.ring U) ∈ X.piece U (e - e)
    rw [sub_self]
    exact one_mem_piece U⟩

/-- A section on `φ.base U` pulled back to `U`, as an element of `⨁ A, M A ⊗ K A`. -/
def gen (e : ℤ) : M.obj.obj (⟨φ.base U, e⟩ : Y.Site) →ₗ[ℂ]
    ((bimoduleSum φ.bimodule).obj M).obj.obj (⟨U, e⟩ : X.Site) :=
  incl (fun A => φ.bimodule.obj (Opposite.op A)) M ⟨φ.base U, e⟩ ⟨U, e⟩ ∘ₗ
    (TensorProduct.mk ℂ _ _).flip (one φ U e)

/-- The pullback of a morphism into `φ.base U`. -/
def pullHom {A : Y.Site} {e : ℤ} (g : A ⟶ (⟨φ.base U, e⟩ : Y.Site)) :
    φ.homTo A (⟨U, e⟩ : X.Site) :=
  (φ.bimodule.map g.op).hom.app (⟨U, e⟩ : X.Site) (one φ U e)

theorem pullHom_coe {A : Y.Site} {e : ℤ} (g : A ⟶ (⟨φ.base U, e⟩ : Y.Site)) :
    (pullHom φ U g).1 = φ.app U g.1 := by
  show φ.pullFun g U * 1 = _
  rw [mul_one, φ.pullFun_of_le g (le_refl _), Y.res_self]

/-- Sections of the free cover on `φ.base U` pulled back to `U`. -/
def pull : Tot ((freeCover ℂ Y.Site).obj M) (φ.base U) →ₗ[ℂ]
    Tot ((bimoduleSum φ.bimodule).obj M) U := by
  classical
  exact DirectSum.toModule ℂ ℤ _ fun e => totOf _ U e ∘ₗ
    ((bimoduleAct φ.bimodule).app M |>.hom.app (⟨U, e⟩ : X.Site)).hom ∘ₗ
      gen φ U ((freeCover ℂ Y.Site).obj M) e

theorem pull_totOf (e : ℤ) (z : ((freeCover ℂ Y.Site).obj M).obj.obj (⟨φ.base U, e⟩ : Y.Site)) :
    pull φ U M (totOf _ _ e z) = totOf _ U e
      (((bimoduleAct φ.bimodule).app M).hom.app (⟨U, e⟩ : X.Site)
        (gen φ U ((freeCover ℂ Y.Site).obj M) e z)) := by
  classical
  exact DirectSum.toModule_lof _ _ _

theorem pull_incl {e : ℤ} (A : Y.Site) (x : M.obj.obj A)
    (g : A ⟶ (⟨φ.base U, e⟩ : Y.Site)) :
    pull φ U M (totOf _ _ e (incl (corep ℂ) M A ⟨φ.base U, e⟩ (x ⊗ₜ g))) =
      totOf _ U e (incl (fun A => φ.bimodule.obj (Opposite.op A)) M A ⟨U, e⟩
        (x ⊗ₜ pullHom φ U g)) :=
  (pull_totOf φ U M e _).trans
    (congrArg _ (bimoduleAct_app_incl φ.bimodule M A ⟨φ.base U, e⟩ ⟨U, e⟩ x g (one φ U e)))

theorem pull_smul (s : Y.ring (φ.base U))
    (z : Tot ((freeCover ℂ Y.Site).obj M) (φ.base U)) :
    pull φ U M (s • z) = φ.app U s • pull φ U M z := by
  induction s using piece_induction with
  | hadd a b ha hb => simp only [add_smul, map_add, ha, hb]
  | hpiece i a ha =>
    classical
    have key : pull φ U M ∘ₗ act ((freeCover ℂ Y.Site).obj M) (φ.base U) a =
        act ((bimoduleSum φ.bimodule).obj M) U (φ.app U a) ∘ₗ pull φ U M := by
      refine DirectSum.linearMap_ext ℂ fun e => DirectSum.linearMap_ext ℂ fun A =>
        TensorProduct.ext' fun x g => ?_
      show pull φ U M (a • totOf _ _ e (incl (corep ℂ) M A ⟨φ.base U, e⟩ (x ⊗ₜ g))) =
        φ.app U a • pull φ U M (totOf _ _ e (incl (corep ℂ) M A ⟨φ.base U, e⟩ (x ⊗ₜ g)))
      refine (congrArg (pull φ U M) ((smul_totOf rfl ha _).trans (congrArg (totOf _ _ (e + i))
        (familySum_map_incl (corep ℂ) M A _ x g)))).trans ((pull_incl φ U M A x _).trans ?_)
      refine Eq.trans ?_ ((congrArg (φ.app U a • ·) (pull_incl φ U M A x g)).trans
        ((smul_totOf rfl (φ.app_mem_piece ha) _).trans (congrArg (totOf _ _ (e + i))
          (familySum_map_incl _ M A _ x _)))).symm
      refine congrArg (fun y => totOf _ U (e + i)
        (incl (fun A => φ.bimodule.obj (Opposite.op A)) M A ⟨U, e + i⟩ (x ⊗ₜ y))) (Subtype.ext ?_)
      refine (pullHom_coe φ U _).trans ?_
      show φ.app U _ = Map.resMul (B := (⟨U, e⟩ : X.Site)) (B' := (⟨U, e + i⟩ : X.Site)) _ (pullHom φ U g).1
      rw [Map.resMul_apply _ (le_refl U), X.res_self]
      refine Eq.trans ?_ (congrArg (· * _) (pullHom_coe φ U g)).symm
      refine Eq.trans (congrArg (φ.app U) (Site.comp_coe_eq (B := (⟨φ.base U, e⟩ : Y.Site))
        (D := (⟨φ.base U, e + i⟩ : Y.Site)) g _ (le_refl _))) ?_
      rw [map_mul, Y.res_self]
      rfl
    exact LinearMap.congr_fun key z

/-- The pullback of sections as a map over the functions on `φ.base U`. -/
def pullMap : (totFunctor (φ.base U)).obj ((freeCover ℂ Y.Site).obj M) ⟶
    (ModuleCat.restrictScalars (φ.app U).toRingHom).obj
      ((totFunctor U).obj ((bimoduleSum φ.bimodule).obj M)) :=
  ModuleCat.ofHom (Y := (ModuleCat.restrictScalars (φ.app U).toRingHom).obj
      ((totFunctor U).obj ((bimoduleSum φ.bimodule).obj M)))
    { toFun := pull φ U M
      map_add' := map_add _
      map_smul' := pull_smul φ U M }

/-- The comparison at one module. -/
def compareHom :
    (ModuleCat.extendScalars (φ.app U).toRingHom).obj
        ((totFunctor (φ.base U)).obj ((freeCover ℂ Y.Site).obj M)) ⟶
      (totFunctor U).obj ((bimoduleSum φ.bimodule).obj M) :=
  ((ModuleCat.extendRestrictScalarsAdj (φ.app U).toRingHom).homEquiv _ _).symm (pullMap φ U M)

theorem compareHom_tmul (r : X.ring U) (z : Tot ((freeCover ℂ Y.Site).obj M) (φ.base U)) :
    letI := (φ.app U).toRingHom.toAlgebra
    compareHom φ U M (show (ModuleCat.extendScalars (φ.app U).toRingHom).obj
        ((totFunctor (φ.base U)).obj ((freeCover ℂ Y.Site).obj M)) from r ⊗ₜ[Y.ring (φ.base U)] z) =
      r • pull φ U M z :=
  rfl

open scoped Classical in
/-- The inverse of the comparison. -/
def back : Tot ((bimoduleSum φ.bimodule).obj M) U →+
    (ModuleCat.extendScalars (φ.app U).toRingHom).obj
      ((totFunctor (φ.base U)).obj ((freeCover ℂ Y.Site).obj M)) :=
  letI := (φ.app U).toRingHom.toAlgebra
  haveI : IsScalarTower ℂ (Y.ring (φ.base U)) (X.ring U) :=
    IsScalarTower.of_algebraMap_eq fun c => ((φ.app U).commutes c).symm
  show Tot ((bimoduleSum φ.bimodule).obj M) U →+
      X.ring U ⊗[Y.ring (φ.base U)] Tot ((freeCover ℂ Y.Site).obj M) (φ.base U) from
    (DirectSum.toModule ℂ ℤ _ fun d => DirectSum.toModule ℂ Y.Site _ fun A =>
      if h : A.pos ≤ φ.base U then
        TensorProduct.lift (LinearMap.mk₂ ℂ
          (fun (x : M.obj.obj A) (y : φ.homTo A (⟨U, d⟩ : X.Site)) =>
            y.1 ⊗ₜ[Y.ring (φ.base U)]
              ((totOf ((freeCover ℂ Y.Site).obj M) (φ.base U) A.wt ∘ₗ
                incl (corep ℂ) M A ⟨φ.base U, A.wt⟩) ∘ₗ
                  (TensorProduct.mk ℂ _ _).flip (toOpen (φ.base U) h)) x)
          (fun x x' y => by rw [map_add, TensorProduct.tmul_add])
          (fun c x y => by rw [map_smul, TensorProduct.tmul_smul])
          (fun x y y' => by rw [Submodule.coe_add, TensorProduct.add_tmul])
          (fun c x y => by rw [Submodule.coe_smul, TensorProduct.smul_tmul']))
      else 0).toAddMonoidHom

theorem back_incl (d : ℤ) (A : Y.Site) (h : A.pos ≤ φ.base U) (x : M.obj.obj A)
    (y : φ.homTo A (⟨U, d⟩ : X.Site)) :
    back φ U M (totOf _ U d (incl (fun A => φ.bimodule.obj (Opposite.op A)) M A ⟨U, d⟩ (x ⊗ₜ y))) =
      letI := (φ.app U).toRingHom.toAlgebra
      (show (ModuleCat.extendScalars (φ.app U).toRingHom).obj
          ((totFunctor (φ.base U)).obj ((freeCover ℂ Y.Site).obj M)) from
        y.1 ⊗ₜ[Y.ring (φ.base U)] totOf _ (φ.base U) A.wt
          (incl (corep ℂ) M A ⟨φ.base U, A.wt⟩ (x ⊗ₜ toOpen (φ.base U) h))) := by
  classical
  let := (φ.app U).toRingHom.toAlgebra
  have : IsScalarTower ℂ (Y.ring (φ.base U)) (X.ring U) :=
    IsScalarTower.of_algebraMap_eq fun c => ((φ.app U).commutes c).symm
  refine (DirectSum.toModule_lof (R := ℂ)
    (N := X.ring U ⊗[Y.ring (φ.base U)] Tot ((freeCover ℂ Y.Site).obj M) (φ.base U)) d _).trans
      ((DirectSum.toModule_lof (R := ℂ)
        (N := X.ring U ⊗[Y.ring (φ.base U)] Tot ((freeCover ℂ Y.Site).obj M) (φ.base U)) A _).trans
          ?_)
  rw [dif_pos h]
  rfl

/-- A section of the free cover on an open is a multiple of the restricted one. -/
theorem smul_totOf_toOpen {e : ℤ} (A : Y.Site) (h : A.pos ≤ φ.base U) (x : M.obj.obj A)
    (g : A ⟶ (⟨φ.base U, e⟩ : Y.Site)) :
    g.1 • totOf ((freeCover ℂ Y.Site).obj M) (φ.base U) A.wt
        (incl (corep ℂ) M A ⟨φ.base U, A.wt⟩ (x ⊗ₜ toOpen (φ.base U) h)) =
      totOf _ _ e (incl (corep ℂ) M A ⟨φ.base U, e⟩ (x ⊗ₜ g)) := by
  refine (smul_totOf (show A.wt + (e - A.wt) = e by ring) g.2.1 _).trans ?_
  refine congrArg (totOf _ _ e) ?_
  refine (familySum_map_incl (corep ℂ) M A _ x _).trans ?_
  refine congrArg (fun g' => incl (corep ℂ) M A ⟨φ.base U, e⟩ (x ⊗ₜ g')) (Subtype.ext ?_)
  exact (toOpen_comp_coe (φ.base U) h (Site.homMk le_rfl _)).trans (Subtype.coe_mk g.1 _)

theorem compareHom_back (z : Tot ((bimoduleSum φ.bimodule).obj M) U) :
    compareHom φ U M (back φ U M z) = z := by
  classical
  have key : ((compareHom φ U M).hom.toAddMonoidHom.comp (back φ U M)) =
      AddMonoidHom.id (Tot ((bimoduleSum φ.bimodule).obj M) U) := by
    refine DirectSum.addHom_ext' fun d => DirectSum.addHom_ext' fun A => AddMonoidHom.ext fun t => ?_
    induction t using TensorProduct.induction_on with
    | zero => exact (map_zero _).trans (map_zero _).symm
    | add t t' ht ht' =>
      exact (map_add _ _ _).trans ((congrArg₂ (· + ·) ht ht').trans (map_add _ _ _).symm)
    | tmul x y =>
      show compareHom φ U M (back φ U M (totOf _ U d
          (incl (fun A => φ.bimodule.obj (Opposite.op A)) M A (⟨U, d⟩ : X.Site) (x ⊗ₜ y)))) =
        totOf _ U d
          (incl (fun A => φ.bimodule.obj (Opposite.op A)) M A (⟨U, d⟩ : X.Site) (x ⊗ₜ y))
      by_cases h : A.pos ≤ φ.base U
      · refine (congrArg (compareHom φ U M) (back_incl φ U M d A h x y)).trans
          ((compareHom_tmul φ U M _ _).trans ?_)
        refine (congrArg (y.1 • ·) (pull_incl φ U M A x _)).trans
          ((smul_totOf (show A.wt + (d - A.wt) = d by ring) y.2.1 _).trans ?_)
        refine congrArg (totOf _ U d) ((familySum_map_incl _ M A _ x _).trans ?_)
        refine congrArg (fun y' : φ.homTo A (⟨U, d⟩ : X.Site) =>
          incl (fun A => φ.bimodule.obj (Opposite.op A)) M A (⟨U, d⟩ : X.Site) (x ⊗ₜ y'))
            (Subtype.ext ?_)
        show Map.resMul _ (pullHom φ U (toOpen (φ.base U) h)).1 = _
        rw [Map.resMul_apply _ (le_refl U), pullHom_coe, toOpen_coe, map_one, map_one, one_mul]
        rfl
      · have hz : totOf ((bimoduleSum φ.bimodule).obj M) U d
            (incl (fun A => φ.bimodule.obj (Opposite.op A)) M A (⟨U, d⟩ : X.Site) (x ⊗ₜ y)) = 0 := by
          rw [show y = 0 from Subtype.ext (y.2.2 h)]
          exact ((totOf ((bimoduleSum φ.bimodule).obj M) U d) ∘ₗ
            incl (fun A => φ.bimodule.obj (Opposite.op A)) M A (⟨U, d⟩ : X.Site) ∘ₗ
              TensorProduct.mk ℂ _ (φ.homTo A (⟨U, d⟩ : X.Site)) x).map_zero
        refine (congrArg (fun v => compareHom φ U M (back φ U M v)) hz).trans (Eq.trans ?_ hz.symm)
        exact (congrArg (compareHom φ U M) (map_zero _)).trans (map_zero _)
  exact DFunLike.congr_fun key z

theorem back_compareHom
    (w : (ModuleCat.extendScalars (φ.app U).toRingHom).obj
      ((totFunctor (φ.base U)).obj ((freeCover ℂ Y.Site).obj M))) :
    back φ U M (compareHom φ U M w) = w := by
  classical
  let := (φ.app U).toRingHom.toAlgebra
  change X.ring U ⊗[Y.ring (φ.base U)] Tot ((freeCover ℂ Y.Site).obj M) (φ.base U) at w
  induction w using TensorProduct.induction_on with
  | zero => exact (congrArg _ (map_zero _)).trans (map_zero _)
  | add w w' hw hw' =>
    exact (congrArg _ (map_add _ _ _)).trans ((map_add _ _ _).trans (congrArg₂ (· + ·) hw hw'))
  | tmul r z =>
    let L : Tot ((freeCover ℂ Y.Site).obj M) (φ.base U) →+
        (ModuleCat.extendScalars (φ.app U).toRingHom).obj
          ((totFunctor (φ.base U)).obj ((freeCover ℂ Y.Site).obj M)) :=
      show Tot ((freeCover ℂ Y.Site).obj M) (φ.base U) →+
          X.ring U ⊗[Y.ring (φ.base U)] Tot ((freeCover ℂ Y.Site).obj M) (φ.base U) from
        (TensorProduct.mk (Y.ring (φ.base U)) (X.ring U)
          (Tot ((freeCover ℂ Y.Site).obj M) (φ.base U)) r).toAddMonoidHom
    have key : (back φ U M).comp ((compareHom φ U M).hom.toAddMonoidHom.comp L) = L := by
      refine DirectSum.addHom_ext' fun e => DirectSum.addHom_ext' fun A =>
        AddMonoidHom.ext fun t => ?_
      induction t using TensorProduct.induction_on with
      | zero => exact (map_zero _).trans (map_zero _).symm
      | add t t' ht ht' =>
        exact (map_add _ _ _).trans ((congrArg₂ (· + ·) ht ht').trans (map_add _ _ _).symm)
      | tmul x g =>
        change A ⟶ (⟨φ.base U, e⟩ : Y.Site) at g
        show back φ U M (compareHom φ U M
            (r ⊗ₜ[Y.ring (φ.base U)] totOf _ _ e (incl (corep ℂ) M A _ (x ⊗ₜ g)))) =
          r ⊗ₜ[Y.ring (φ.base U)] totOf _ _ e (incl (corep ℂ) M A _ (x ⊗ₜ g))
        by_cases h : A.pos ≤ φ.base U
        · refine (congrArg (back φ U M) ((compareHom_tmul φ U M r _).trans
            (congrArg (r • ·) (pull_incl φ U M A x g)))).trans ?_
          induction r using piece_induction with
          | hadd a b ha hb =>
            refine (congrArg (back φ U M) (add_smul a b _)).trans ((map_add _ _ _).trans
              ((congrArg₂ (· + ·) ha hb).trans ?_))
            exact (TensorProduct.add_tmul a b _).symm
          | hpiece i a ha =>
            refine (congrArg (back φ U M) ((smul_totOf rfl ha _).trans (congrArg (totOf _ _ (e + i))
              (familySum_map_incl _ M A _ x _)))).trans ((back_incl φ U M (e + i) A h x _).trans ?_)
            rw [← smul_totOf_toOpen φ U M A h x g]
            refine Eq.trans ?_ (mul_tmul_eq (N := Tot ((freeCover ℂ Y.Site).obj M) (φ.base U))
              (φ.app U).toRingHom (show Y.ring (φ.base U) from g.1) a _)
            refine congrArg (· ⊗ₜ[Y.ring (φ.base U)] _) ?_
            show Map.resMul (B := (⟨U, e⟩ : X.Site)) (B' := (⟨U, e + i⟩ : X.Site)) _ (pullHom φ U g).1 =
              φ.app U g.1 * a
            rw [Map.resMul_apply _ (le_refl U), X.res_self]
            exact congrArg (· * a) (pullHom_coe φ U g)
        · have hz : totOf ((freeCover ℂ Y.Site).obj M) (φ.base U) e
              (incl (corep ℂ) M A (⟨φ.base U, e⟩ : Y.Site) (x ⊗ₜ g)) = 0 := by
            rw [show g = 0 from Subtype.ext (g.2.2 h)]
            exact ((totOf ((freeCover ℂ Y.Site).obj M) (φ.base U) e) ∘ₗ
              incl (corep ℂ) M A (⟨φ.base U, e⟩ : Y.Site) ∘ₗ
                TensorProduct.mk ℂ _ (A ⟶ (⟨φ.base U, e⟩ : Y.Site)) x).map_zero
          refine (congrArg (fun v => back φ U M (compareHom φ U M (L v))) hz).trans
            (Eq.trans ?_ (congrArg L hz).symm)
          exact ((congrArg (fun v => back φ U M (compareHom φ U M v)) (map_zero L)).trans
            ((congrArg (back φ U M) (map_zero _)).trans (map_zero _))).trans (map_zero L).symm
    exact DFunLike.congr_fun key z

/-- **The comparison is bijective.** -/
instance : IsIso (compareHom φ U M) :=
  (ConcreteCategory.isIso_iff_bijective _).2
    ⟨Function.LeftInverse.injective (back_compareHom φ U M),
      Function.RightInverse.surjective (compareHom_back φ U M)⟩

theorem pullMap_naturality {M N : Y.Modules} (ψ : M ⟶ N) :
    (totFunctor (φ.base U)).map ((freeCover ℂ Y.Site).map ψ) ≫ pullMap φ U N =
      pullMap φ U M ≫ (ModuleCat.restrictScalars (φ.app U).toRingHom).map
        ((totFunctor U).map ((bimoduleSum φ.bimodule).map ψ)) := by
  classical
  refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
  induction (show Tot ((freeCover ℂ Y.Site).obj M) (φ.base U) from z) using DirectSum.induction_on
    with
  | zero => exact (map_zero _).trans (map_zero _).symm
  | add z z' hz hz' => exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hz hz').trans
      (map_add _ _ _).symm)
  | of e w =>
    show pull φ U N (totMapLin _ _ (totOf _ _ e w)) =
      totMapLin U _ (pull φ U M (totOf _ _ e w))
    rw [totMapLin_totOf, pull_totOf, pull_totOf, totMapLin_totOf]
    refine congrArg (totOf _ U e) ?_
    refine Eq.trans (congrArg (((bimoduleAct φ.bimodule).app N).hom.app _)
      (familySum_map_app_incl _ ((freeCover ℂ Y.Site).map ψ) _ _ w _).symm) ?_
    exact ConcreteCategory.congr_hom
      (congrArg (fun η => η.hom.app (⟨U, e⟩ : X.Site)) ((bimoduleAct φ.bimodule).naturality ψ))
      (gen φ U ((freeCover ℂ Y.Site).obj M) e w)

theorem pullMap_counit (M : Y.Modules) :
    (totFunctor (φ.base U)).map ((freeCounit ℂ Y.Site).app ((freeCover ℂ Y.Site).obj M)) ≫
        pullMap φ U M =
      pullMap φ U ((freeCover ℂ Y.Site).obj M) ≫
        (ModuleCat.restrictScalars (φ.app U).toRingHom).map
          ((totFunctor U).map (actMap φ.bimodule M)) := by
  classical
  refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
  induction (show Tot ((freeCover ℂ Y.Site).obj ((freeCover ℂ Y.Site).obj M)) (φ.base U) from z)
    using DirectSum.induction_on with
  | zero => exact (map_zero _).trans (map_zero _).symm
  | add z z' hz hz' => exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hz hz').trans
      (map_add _ _ _).symm)
  | of e w =>
    show pull φ U M (totMapLin _ _ (totOf _ _ e w)) =
      totMapLin U _ (pull φ U _ (totOf _ _ e w))
    rw [totMapLin_totOf, pull_totOf, pull_totOf, totMapLin_totOf]
    refine congrArg (totOf _ U e) ?_
    refine Eq.trans (congrArg (((bimoduleAct φ.bimodule).app M).hom.app _)
      (familySum_map_app_incl _ ((freeCounit ℂ Y.Site).app ((freeCover ℂ Y.Site).obj M))
        _ _ w _).symm) ?_
    exact (ConcreteCategory.congr_hom
      (congrArg (fun η => η.hom.app (⟨U, e⟩ : X.Site)) (bimoduleAct_assoc φ.bimodule M))
      (gen φ U ((freeCover ℂ Y.Site).obj ((freeCover ℂ Y.Site).obj M)) e w)).symm

/-- The sum of the weights at `U` of `⨁ A, - A ⊗ K A` is the extension of scalars of the free
cover. -/
def compareIso : freeCover ℂ Y.Site ⋙ totFunctor (φ.base U) ⋙
      ModuleCat.extendScalars (φ.app U).toRingHom ≅
    bimoduleSum φ.bimodule ⋙ totFunctor U :=
  NatIso.ofComponents (fun M => asIso (compareHom φ U M)) fun {M N} ψ => by
    refine (((ModuleCat.extendRestrictScalarsAdj _).homEquiv_naturality_left_symm _ _).symm.trans
      ((congrArg _ (pullMap_naturality φ U ψ)).trans
        ((ModuleCat.extendRestrictScalarsAdj _).homEquiv_naturality_right_symm _ _)))

/-- **The bar complex at an open** is the extension of scalars of the resolution. -/
def barIso (M : Y.Modules) :
    ((ModuleCat.extendScalars (φ.app U).toRingHom).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (totResolution M (φ.base U)) ≅
      ((totFunctor U).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((bar φ.bimodule).obj M) :=
  mapBarIso φ.bimodule (totFunctor (φ.base U) ⋙ ModuleCat.extendScalars (φ.app U).toRingHom)
    (totFunctor U) (compareIso φ U) (fun M =>
      ((ModuleCat.extendRestrictScalarsAdj _).homEquiv_naturality_left_symm _ _).symm.trans
        ((congrArg _ (pullMap_counit φ U M)).trans
          ((ModuleCat.extendRestrictScalarsAdj _).homEquiv_naturality_right_symm _ _))) M

variable {U} {U' : P} (h : U ≤ U')

/-- The unit restricted. -/
theorem one_res {V V' : Q} (hV : V ≤ V') (e : ℤ) :
    ((homComponent (X := Y) hV e e 1).1 : Y.ring V') = 1 :=
  homComponent_coe hV (by rw [sub_self]; exact one_mem_piece _)

/-- Restriction of an element of weight `d`. -/
theorem totRes_totOf {P' : Type} [Preorder P'] {Z : GradedRingDiagram P'} (N : Z.Modules)
    {U U' : P'} (h : U ≤ U') (d : ℤ)
    (x : N.obj.obj (⟨U, d⟩ : Z.Site)) :
    totRes N h (totOf N U d x) = totOf N U' d (N.obj.map (homComponent h d d 1) x) :=
  DirectSum.toModule_lof ℂ d _

/-- Pullbacks of restricted morphisms. -/
theorem pullHom_res {A : Y.Site} {e : ℤ} (g : A ⟶ (⟨φ.base U, e⟩ : Y.Site)) :
    pullHom φ U' (g ≫ homComponent (φ.base_monotone h) e e 1) =
      (φ.bimodule.obj (Opposite.op A)).obj.map (homComponent h e e 1) (pullHom φ U g) := by
  refine Subtype.ext ((pullHom_coe φ U' _).trans ?_)
  have hg : (g ≫ homComponent (φ.base_monotone h) e e 1).1 =
      Y.res (φ.base_monotone h) g.1 := by
    refine (Site.comp_coe_eq (B := (⟨φ.base U, e⟩ : Y.Site))
      (D := (⟨φ.base U', e⟩ : Y.Site)) g _ (φ.base_monotone h)).trans ?_
    exact (congrArg (_ * ·) (one_res (φ.base_monotone h) e)).trans (mul_one _)
  show φ.app U' _ = Map.resMul (B := (⟨U, e⟩ : X.Site)) (B' := (⟨U', e⟩ : X.Site))
    (homComponent h e e 1) (pullHom φ U g).1
  rw [Map.resMul_apply _ h, hg, ← φ.natural h]
  refine Eq.trans ?_ (congrArg₂ (fun v w => X.res h v * w) (pullHom_coe φ U g)
    (homComponent_coe h (by rw [sub_self]; exact one_mem_piece _))).symm
  exact (mul_one _).symm

/-- Pulling back commutes with restriction. -/
theorem pull_totRes (z : Tot ((freeCover ℂ Y.Site).obj M) (φ.base U)) :
    pull φ U' M (totRes _ (φ.base_monotone h) z) = totRes _ h (pull φ U M z) := by
  classical
  have key : (pull φ U' M).toAddMonoidHom.comp
      (totRes ((freeCover ℂ Y.Site).obj M) (φ.base_monotone h)).toAddMonoidHom =
      (totRes ((bimoduleSum φ.bimodule).obj M) h).toAddMonoidHom.comp
        (pull φ U M).toAddMonoidHom := by
    refine DirectSum.addHom_ext' fun e => DirectSum.addHom_ext' fun A => AddMonoidHom.ext fun t => ?_
    induction t using TensorProduct.induction_on with
    | zero => exact (map_zero _).trans (map_zero _).symm
    | add t t' ht ht' =>
      exact (map_add _ _ _).trans ((congrArg₂ (· + ·) ht ht').trans (map_add _ _ _).symm)
    | tmul x g =>
      change A ⟶ (⟨φ.base U, e⟩ : Y.Site) at g
      show pull φ U' M (totRes _ (φ.base_monotone h)
          (totOf _ _ e (incl (corep ℂ) M A ⟨φ.base U, e⟩ (x ⊗ₜ g)))) =
        totRes _ h (pull φ U M (totOf _ _ e (incl (corep ℂ) M A ⟨φ.base U, e⟩ (x ⊗ₜ g))))
      refine (congrArg (pull φ U' M) (totRes_totOf _ _ e _)).trans (Eq.trans ?_
        ((congrArg (totRes _ h) (pull_incl φ U M A x g)).trans (totRes_totOf _ h e _)).symm)
      refine (congrArg (fun v => pull φ U' M (totOf _ _ e v))
        (familySum_map_incl (corep ℂ) M A _ x g)).trans ((pull_incl φ U' M A x _).trans
          (Eq.trans ?_ (congrArg (totOf _ _ e) (familySum_map_incl _ M A _ x _)).symm))
      exact congrArg (fun y : φ.homTo A (⟨U', e⟩ : X.Site) => totOf _ U' e
        (incl (fun A => φ.bimodule.obj (Opposite.op A)) M A (⟨U', e⟩ : X.Site) (x ⊗ₜ y)))
          (pullHom_res φ h g)
  exact DFunLike.congr_fun key z

/-- The comparison commutes with restriction. -/
theorem compareHom_totRes (r : X.ring U) (z : Tot ((freeCover ℂ Y.Site).obj M) (φ.base U)) :
    letI := (φ.app U).toRingHom.toAlgebra
    letI := (φ.app U').toRingHom.toAlgebra
    compareHom φ U' M (show (ModuleCat.extendScalars (φ.app U').toRingHom).obj
        ((totFunctor (φ.base U')).obj ((freeCover ℂ Y.Site).obj M)) from
      X.res h r ⊗ₜ[Y.ring (φ.base U')] totRes _ (φ.base_monotone h) z) =
    totRes _ h (compareHom φ U M (show (ModuleCat.extendScalars (φ.app U).toRingHom).obj
        ((totFunctor (φ.base U)).obj ((freeCover ℂ Y.Site).obj M)) from
      r ⊗ₜ[Y.ring (φ.base U)] z)) := by
  refine (compareHom_tmul φ U' M _ _).trans (Eq.trans ?_
    (congrArg (totRes _ h) (compareHom_tmul φ U M r z)).symm)
  refine Eq.trans ?_ ((totRes _ h).map_smulₛₗ r _).symm
  exact congrArg (X.res h r • ·) (pull_totRes φ M h z)

theorem barIso_hom_f_negSucc (U : P) (n : ℕ) :
    (barIso φ U M).hom.f (Int.negSucc n) =
      compareHom φ U (AugmentedResolution.power (freeCover ℂ Y.Site) M (n + 1)) :=
  rfl

theorem barIso_hom_f_zero (U : P) :
    (barIso φ U M).hom.f 0 = compareHom φ U (AugmentedResolution.power (freeCover ℂ Y.Site) M 0) :=
  rfl

/-- **The bar complex at an open is compatible with restriction**, degree by degree. -/
theorem barIso_hom_f_totRes (p : ℤ) (r : X.ring U)
    (z : (totResolution M (φ.base U)).X p) :
    letI := (φ.app U).toRingHom.toAlgebra
    letI := (φ.app U').toRingHom.toAlgebra
    (barIso φ U' M).hom.f p (show (ModuleCat.extendScalars (φ.app U').toRingHom).obj
        ((totResolution M (φ.base U')).X p) from
      X.res h r ⊗ₜ[Y.ring (φ.base U')] ((totResolutionRes M (φ.base_monotone h)).f p).hom z) =
    totRes _ h ((barIso φ U M).hom.f p (show (ModuleCat.extendScalars (φ.app U).toRingHom).obj
        ((totResolution M (φ.base U)).X p) from r ⊗ₜ[Y.ring (φ.base U)] z)) := by
  match p with
  | Int.negSucc n =>
    rw [barIso_hom_f_negSucc, barIso_hom_f_negSucc]
    exact compareHom_totRes φ (AugmentedResolution.power (freeCover ℂ Y.Site) M (n + 1)) h r z
  | Int.ofNat 0 =>
    erw [barIso_hom_f_zero, barIso_hom_f_zero]
    exact compareHom_totRes φ (AugmentedResolution.power (freeCover ℂ Y.Site) M 0) h r z
  | Int.ofNat (m + 1) =>
    have := ModuleCat.subsingleton_of_isZero ((totFunctor (X := X) U').map_isZero
      (Limits.isZero_zero X.Modules))
    exact this.elim _ _

end AlgebraicGeometry.GradedRingDiagram.BarOpen
