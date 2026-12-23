import Canon.CategoryTheory.Monoidal.FibreFunctor
import Canon.LanglandsStatement.CompactSupportDeRham
import Canon.Lemmas.ClassicalLanglands.DeRham.ComponentIdempotent

/-!
# The total de Rham pushforward to the point and the action of de Rham classes

The total pushforward of a D-module to the point is the sum over `e` of the `H^e(X, M)`, graded by
`e`. A class `c` in `Ext^a(O, O)` acts on it by cup product, raising degrees by `a`: on the
components of dimension `n` by composition with the restriction of `c` to the part `O_n` of `O`.

## Main definitions

* `LanglandsStatement.totalPointPushforward`, `LanglandsStatement.totalPointPushforwardGrading`.
* `LanglandsStatement.pointPushforwardCup`: the action of a class.
-/

universe u v w

noncomputable section

open DirectSum

namespace CategoryTheory.Functor

variable {k : Type u} [CommRing k] {C : Type w} [Category.{v} C]
  (H : ℤ → C ⥤ ModuleCat.{u} k)

/-- The direct sum of a family of functors to `k`-modules indexed by the integers. -/
def integerSum : C ⥤ ModuleCat.{u} k where
  obj M := ModuleCat.of k (⨁ e : ℤ, (H e).obj M)
  map f := ModuleCat.ofHom (DirectSum.lmap fun e => ((H e).map f).hom)
  map_id M := ModuleCat.hom_ext (LinearMap.ext fun x => DFinsupp.ext fun e =>
    (DirectSum.lmap_apply _ x e).trans
      (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((H e).map_id M)) (x e)))
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext fun x => DFinsupp.ext fun e => by
    change DirectSum.lmap (fun e => ((H e).map (f ≫ g)).hom) x e =
      DirectSum.lmap (fun e => ((H e).map g).hom) (DirectSum.lmap (fun e => ((H e).map f).hom) x) e
    rw [DirectSum.lmap_apply, DirectSum.lmap_apply, DirectSum.lmap_apply, (H e).map_comp]
    rfl)

/-- The grading of `integerSum H` with the summand `H e` in degree `e`. -/
def integerSumGrading : (integerSum H).Grading ℤ where
  part M e := LinearMap.range (DirectSum.lof k ℤ (fun e => ((H e).obj M : Type u)) e)
  independent M := by
    intro e
    rw [Submodule.disjoint_def]
    rintro _ ⟨x, rfl⟩ hx
    have hle : ⨆ (i) (_ : i ≠ e), LinearMap.range (DirectSum.lof k ℤ
        (fun e => ((H e).obj M : Type u)) i) ≤
        LinearMap.ker (DirectSum.component k ℤ (fun e => ((H e).obj M : Type u)) e) := by
      refine iSup₂_le fun i hi => ?_
      rintro _ ⟨y, rfl⟩
      exact DFinsupp.single_eq_of_ne hi.symm
    have h0 := LinearMap.mem_ker.1 (hle hx)
    exact (congrArg _ ((DirectSum.component.lof_self k (M := fun e => ((H e).obj M : Type u))
      e x).symm.trans h0)).trans (map_zero _)
  iSup_eq_top M := by
    refine eq_top_iff.2 fun x _ => ?_
    induction x using DirectSum.induction_on with
    | zero => exact zero_mem _
    | of e y => exact Submodule.mem_iSup_of_mem e ⟨y, rfl⟩
    | add a b ha hb => exact add_mem (ha trivial) (hb trivial)
  map_mem {M N} f {e _} hx := by
    obtain ⟨y, rfl⟩ := hx
    exact ⟨((H e).map f).hom y, (DirectSum.lmap_lof (fun e => ((H e).map f).hom) e y).symm⟩

variable {H}

/-- The map of sums given by the components of natural maps which raise the index by `a`. -/
def integerSumShiftApp (a : ℤ) (η : ∀ e, H e ⟶ H (e + a)) (M : C) :
    (⨁ e, (H e).obj M) →ₗ[k] ⨁ e, (H e).obj M :=
  DirectSum.toModule k ℤ _ fun e =>
    DirectSum.lof k ℤ (fun e => ((H e).obj M : Type u)) (e + a) ∘ₗ ((η e).app M).hom

theorem integerSumShiftApp_lof (a : ℤ) (η : ∀ e, H e ⟶ H (e + a)) (M : C) (e : ℤ)
    (y : (H e).obj M) :
    integerSumShiftApp a η M (DirectSum.lof k ℤ (fun e => ((H e).obj M : Type u)) e y) =
      DirectSum.lof k ℤ (fun e => ((H e).obj M : Type u)) (e + a) (((η e).app M).hom y) :=
  by
  unfold integerSumShiftApp
  rw [DirectSum.toModule_lof]
  rfl

/-- The natural map of sums given by natural maps which raise the index by `a`. -/
def integerSumShift (a : ℤ) (η : ∀ e, H e ⟶ H (e + a)) : integerSum H ⟶ integerSum H where
  app M := ModuleCat.ofHom (integerSumShiftApp a η M)
  naturality M N f := ModuleCat.hom_ext (DirectSum.linearMap_ext k fun e => LinearMap.ext
      fun (y : (H e).obj M) => by
    change integerSumShiftApp a η N (DirectSum.lmap (fun e => ((H e).map f).hom)
        (DirectSum.lof k ℤ (fun e => ((H e).obj M : Type u)) e y)) =
      DirectSum.lmap (fun e => ((H e).map f).hom) (integerSumShiftApp a η M
        (DirectSum.lof k ℤ (fun e => ((H e).obj M : Type u)) e y))
    rw [DirectSum.lmap_lof, integerSumShiftApp_lof, integerSumShiftApp_lof]
    refine Eq.trans ?_ (DirectSum.lmap_lof (fun e => ((H e).map f).hom) _ _).symm
    exact congrArg (DirectSum.lof k ℤ (fun e => ((H e).obj N : Type u)) (e + a))
      (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((η e).naturality f)) y))

end CategoryTheory.Functor

namespace LanglandsStatement

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands
open TopologicalSpace Opposite

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]

/-- The sum over `e` of the cohomologies `H^e(X, M)` of the de Rham pushforward of a left D-module
`M` to the point.

Original citation: Hotta, Takeuchi, Tanisaki, D-modules, perverse sheaves, and representation theory.
See more: standard notion (Mustață, D-modules and singularities (lecture notes, 2023), Example 6.16, Remark
6.53) -/
def totalPointPushforward :
    SheafOfModules.{u} (differentialOperatorSheaf X) ⥤ ModuleCat.{u} k :=
  Functor.integerSum (pointPushforward X)

/-- The grading of the total pushforward to the point, `H^e(X, M)` having degree `e`.

See more: standard textbooks -/
def totalPointPushforwardGrading : (totalPointPushforward X).Grading ℤ :=
  Functor.integerSumGrading (pointPushforward X)

omit [CharZero k] in
theorem dimensionProjection_mem_supportedIn (n : ℕ) (U : X.left.Opens) (s : Γ(X.left, U)) :
    ((dimensionProjection X n).val.app (op U)).hom s ∈
      (supportedInSubmodule (structureModule X) (dimensionLocus X n)).obj (op U) := by
  intro x hxU hxn
  obtain ⟨m, V, hV, hxV, -⟩ := exists_coordinateChart (X := X) hxU
  have hmn : m ≠ n := fun h => hxn (h ▸ (hV hxV).2)
  let := sectionsAlgebra X V
  refine ⟨V, hV.trans inf_le_left, hxV, ?_⟩
  change restrictSections X (hV.trans inf_le_left)
    (restrictSections X le_top (dimensionFunction X n) * s) = (0 : Γ(X.left, V))
  rw [map_mul, restrictSections_restrictSections,
    dimensionFunction_restrict X n (hV.trans inf_le_right), if_neg hmn, zero_mul]

/-- The projection of `O_X` onto its part on the components of dimension `n`. -/
def structureModuleRetraction (n : ℕ) : structureModule X ⟶ structureModuleOfDim X n :=
  ⟨PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom ((((dimensionProjection X n).val.app U).hom.codRestrict
        ((supportedInSubmodule (structureModule X) (dimensionLocus X n)).obj U)
        fun s => dimensionProjection_mem_supportedIn X n U.unop s).toAddMonoidHom)
      naturality := fun U V i => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun s =>
        Subtype.ext (PresheafOfModules.naturality_apply (dimensionProjection X n).val i s)) }
    (fun U P s => Subtype.ext (((dimensionProjection X n).val.app U).hom.map_smul P s))⟩

/-- The restriction of a class of `O_X` to the part on the components of dimension `n`. -/
def classOfDim {a : ℕ} (c : Ext (structureModule X) (structureModule X) a) (n : ℕ) :
    Ext (structureModuleOfDim X n) (structureModuleOfDim X n) a :=
  (Ext.mk₀ (sectionsSupportedInι (structureModule X) (dimensionLocus X n))).comp
    (c.comp (Ext.mk₀ (structureModuleRetraction X n)) (add_zero a)) (zero_add a)

/-- Composition with a class from the left in integer degrees. -/
def cupInDegree {a : ℕ} {O : SheafOfModules.{u} (differentialOperatorSheaf X)} (c : Ext O O a)
    (i j : ℤ) (h : i + a = j) (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    IntExt O M i →ₗ[k] IntExt O M j :=
  LinearMap.pi fun m =>
    if hm : a ≤ m.1 then
      c.precompOfLinear k M (Nat.add_sub_of_le hm) ∘ₗ
        LinearMap.proj (⟨m.1 - a, by have := m.2; omega⟩ : { l : ℕ // (l : ℤ) = i })
    else 0

omit [CharZero k] [Smooth X.hom] in
theorem cupInDegree_postcomp {a : ℕ} {O : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (c : Ext O O a) (i j : ℤ) (h : i + a = j)
    {M N : SheafOfModules.{u} (differentialOperatorSheaf X)} (f : M ⟶ N) (x : IntExt O M i) :
    cupInDegree X c i j h N (IntExt.postcomp (k := k) O f i x) =
      IntExt.postcomp (k := k) O f j (cupInDegree X c i j h M x) := by
  funext m
  simp only [cupInDegree, IntExt.postcomp, LinearMap.pi_apply, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with hm
  · exact (Ext.comp_assoc_of_third_deg_zero c _ (Ext.mk₀ f) (by dsimp only; omega)).symm
  · simp

/-- The cup product with a class `c` in `Ext^a(O_X, O_X)` on the total pushforward to the point,
raising degrees by `a`: on the components of dimension `n`, composition with the restriction of
`c` to them.

See more: standard textbooks
Convention: the class acts from the left, `c • x` being the Yoneda composite of `c` followed by `x`, with no Koszul sign. -/
def pointPushforwardCup {a : ℕ} (c : Ext (structureModule X) (structureModule X) a) :
    totalPointPushforward X ⟶ totalPointPushforward X :=
  Functor.integerSumShift (a : ℤ) fun e =>
    moduleProductMap fun n =>
      { app := fun M => ModuleCat.ofHom
          (cupInDegree X (classOfDim X c n) ((n : ℤ) + e) ((n : ℤ) + (e + a)) (by omega) M)
        naturality := fun _ _ f => ModuleCat.hom_ext (LinearMap.ext fun x =>
          cupInDegree_postcomp X (classOfDim X c n) ((n : ℤ) + e) ((n : ℤ) + (e + a)) (by omega) f x) }

end LanglandsStatement

end
