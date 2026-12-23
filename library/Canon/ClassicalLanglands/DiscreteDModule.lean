import Canon.DerivedGeometry.DifferentialOperatorSheaf
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Sheaf
import Mathlib.AlgebraicGeometry.Limits

/-!
# D-modules on a discrete set of rational points

For a field `k` and a set `Y`, the disjoint union of copies of `Spec k` indexed by `Y` is a smooth
scheme of dimension zero over `k`.  On each of its points the differential operators are the
scalars, so a sheaf of left modules over its sheaf of differential operators is the same as a
family of vector spaces indexed by `Y`, its fibres.

## Main definitions

* `ClassicalLanglands.discretePoints`: the scheme `∐_Y Spec k`.
* `ClassicalLanglands.fibres`: the fibres of a sheaf of modules over its differential operators.
* `ClassicalLanglands.fibresEquivalence`: taking fibres is an equivalence of categories.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits Opposite TopologicalSpace DerivedGeometry

namespace ClassicalLanglands

variable (k : Type u) [Field k] (Y : Type u)

/-- The disjoint union `∐_Y Spec k` of rational points, as a scheme over `k`. -/
def discretePoints : Over (Spec (CommRingCat.of k)) :=
  Over.mk (Sigma.desc fun _ : Y => 𝟙 (Spec (CommRingCat.of k)))

variable {Y}

/-- The inclusion of the point indexed by `y`. -/
abbrev pointInclusion (y : Y) : Spec (CommRingCat.of k) ⟶ (discretePoints k Y).left :=
  Sigma.ι (fun _ : Y => Spec (CommRingCat.of k)) y

theorem pointInclusion_hom (y : Y) : pointInclusion k y ≫ (discretePoints k Y).hom = 𝟙 _ :=
  Sigma.ι_desc _ y

instance isOpenImmersion_pointInclusion (y : Y) : IsOpenImmersion (pointInclusion k y) :=
  inferInstanceAs (IsOpenImmersion (Sigma.ι (fun _ : Y => Spec (CommRingCat.of k)) y))

/-- The open and closed point indexed by `y`. -/
def component (y : Y) : (discretePoints k Y).left.Opens :=
  (pointInclusion k y).opensRange

theorem mem_component {y : Y} {z : (discretePoints k Y).left} :
    z ∈ component k y ↔ ∃ a, pointInclusion k y a = z :=
  Iff.rfl

theorem exists_mem_component (z : (discretePoints k Y).left) : ∃ y, z ∈ component k y := by
  obtain ⟨⟨y, x⟩, rfl⟩ := (sigmaMk fun _ : Y => Spec (CommRingCat.of k)).surjective z
  exact ⟨y, (mem_component k).2 ⟨x, (sigmaMk_mk (fun _ : Y => Spec (CommRingCat.of k)) y x).symm⟩⟩

theorem component_le_of_mem {y : Y} {z : (discretePoints k Y).left}
    {U : (discretePoints k Y).left.Opens} (hz : z ∈ component k y) (hU : z ∈ U) :
    component k y ≤ U := by
  intro w hw
  obtain ⟨a, rfl⟩ := (mem_component k).1 hw
  obtain ⟨b, rfl⟩ := (mem_component k).1 hz
  rwa [Subsingleton.elim a b]

theorem exists_mem_of_component_le {y : Y} {U : (discretePoints k Y).left.Opens}
    (h : component k y ≤ U) : ∃ z ∈ component k y, z ∈ U :=
  ⟨pointInclusion k y default, (mem_component k).2 ⟨_, rfl⟩, h ((mem_component k).2 ⟨_, rfl⟩)⟩

theorem component_le_component_iff {y y' : Y} : component k y ≤ component k y' ↔ y = y' := by
  refine ⟨fun h => by_contra fun hne => ?_, fun h => h ▸ le_rfl⟩
  obtain ⟨z, hz, hz'⟩ := exists_mem_of_component_le k h
  obtain ⟨a, rfl⟩ := (mem_component k).1 hz
  obtain ⟨b, hb⟩ := (mem_component k).1 hz'
  obtain ⟨e⟩ := (sigmaι_eq_iff (fun _ : Y => Spec (CommRingCat.of k)) _ _ _ _).1 hb
  exact hne rfl

theorem inf_component_of_ne {y y' : Y} (h : y ≠ y') : component k y ⊓ component k y' = ⊥ :=
  eq_bot_iff.2 fun z hz => (h ((component_le_component_iff k).1
    (component_le_of_mem k hz.1 hz.2))).elim

attribute [local instance] sectionsAlgebra

theorem algebraMap_component_bijective (y : Y) :
    Function.Bijective (algebraMap k Γ((discretePoints k Y).left, component k y)) := by
  set f := pointInclusion k y
  have h : component k y = f ''ᵁ ⊤ := (f.image_top_eq_opensRange).symm
  have key : ∀ (U : (discretePoints k Y).left.Opens), U = f ''ᵁ ⊤ →
      Function.Bijective (algebraMap k Γ((discretePoints k Y).left, U)) := by
    rintro U rfl
    have hcomp : ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
        (discretePoints k Y).hom.appLE ⊤ (f ''ᵁ ⊤)
          (le_top.trans_eq (discretePoints k Y).hom.preimage_top.symm)) ≫ (f.appIso ⊤).hom =
        (Scheme.ΓSpecIso (CommRingCat.of k)).inv := by
      have hid : ∀ (g : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of k)) (e : ⊤ ≤ g ⁻¹ᵁ ⊤),
          g = 𝟙 _ → g.appLE ⊤ ⊤ e = 𝟙 _ := by
        rintro g e rfl
        simp [Scheme.Hom.appLE]
        exact (Spec (CommRingCat.of k)).presheaf.map_id _
      rw [f.appIso_hom', Category.assoc, Scheme.Hom.appLE_comp_appLE,
        hid _ _ (pointInclusion_hom k y)]
      exact Category.comp_id _
    have : IsIso ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
        (discretePoints k Y).hom.appLE ⊤ (f ''ᵁ ⊤)
          (le_top.trans_eq (discretePoints k Y).hom.preimage_top.symm)) := by
      have hi := Iso.eq_comp_inv (f.appIso ⊤) |>.2 hcomp
      rw [hi]
      infer_instance
    exact ConcreteCategory.bijective_of_isIso ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
        (discretePoints k Y).hom.appLE ⊤ (f ''ᵁ ⊤)
          (le_top.trans_eq (discretePoints k Y).hom.preimage_top.symm))
  exact key _ h

instance (y : Y) :
    Nonempty (component k y : (discretePoints k Y).left.Opens) :=
  ⟨⟨pointInclusion k y default, (mem_component k).2 ⟨_, rfl⟩⟩⟩

theorem subsingleton_sections_bot :
    Subsingleton Γ((discretePoints k Y).left, ⊥) :=
  ⟨fun s t => (discretePoints k Y).left.sheaf.eq_of_locally_eq'
    (fun i : PEmpty.{u + 1} => i.elim) ⊥ (fun i => i.elim) bot_le s t fun i => i.elim⟩

theorem eq_bot_or_eq_component {y : Y} {V : (discretePoints k Y).left.Opens}
    (h : V ≤ component k y) : V = ⊥ ∨ V = component k y := by
  by_cases hV : ∃ z, z ∈ V
  · obtain ⟨z, hz⟩ := hV
    exact .inr (le_antisymm h (component_le_of_mem k (h hz) hz))
  · exact .inl (eq_bot_iff.2 fun z hz => (hV ⟨z, hz⟩).elim)

/-- The value of a differential operator on a point: it acts there by a scalar. -/
def operatorValue (y : Y) :
    differentialOperatorsOn (discretePoints k Y) (component k y) →+* k where
  toFun P := (Equiv.ofBijective _ (algebraMap_component_bijective k y)).symm
    (P.1 ⟨component k y, le_rfl⟩ 1)
  map_one' := by
    rw [Equiv.symm_apply_eq]
    exact (map_one (algebraMap k _)).symm
  map_zero' := by
    rw [Equiv.symm_apply_eq]
    exact (map_zero (algebraMap k _)).symm
  map_add' P Q := by
    rw [Equiv.symm_apply_eq, Equiv.ofBijective_apply, map_add]
    simp only [← Equiv.ofBijective_apply (algebraMap k _) (algebraMap_component_bijective k y),
      Equiv.apply_symm_apply]
    rfl
  map_mul' P Q := by
    rw [Equiv.symm_apply_eq, Equiv.ofBijective_apply, map_mul]
    set e := Equiv.ofBijective _ (algebraMap_component_bijective k y)
    obtain ⟨b, hb⟩ := e.surjective (Q.1 ⟨component k y, le_rfl⟩ 1)
    obtain ⟨a, ha⟩ := e.surjective (P.1 ⟨component k y, le_rfl⟩ 1)
    rw [← ha, ← hb, e.symm_apply_apply, e.symm_apply_apply]
    change P.1 ⟨component k y, le_rfl⟩ (Q.1 ⟨component k y, le_rfl⟩ 1) = _
    rw [← hb, Equiv.ofBijective_apply, Algebra.algebraMap_eq_smul_one b, map_smul, ← ha,
      Equiv.ofBijective_apply, Algebra.algebraMap_eq_smul_one (R := k)
        (A := Γ((discretePoints k Y).left, component k y)) a, smul_smul, smul_mul_smul_comm,
      mul_comm b a, mul_one]

theorem eq_algebraMap_operatorValue {y : Y}
    (P : differentialOperatorsOn (discretePoints k Y) (component k y)) :
    P = algebraMap k _ (operatorValue k y P) := by
  refine Subtype.ext (funext fun V => LinearMap.ext fun s => ?_)
  obtain ⟨V, hV⟩ := V
  rcases eq_bot_or_eq_component k hV with rfl | rfl
  · exact @Subsingleton.elim _ (subsingleton_sections_bot k) _ _
  · obtain ⟨a, rfl⟩ := (algebraMap_component_bijective k y).2 s
    change P.1 ⟨component k y, le_rfl⟩ (algebraMap k _ a) = operatorValue k y P • algebraMap k _ a
    rw [Algebra.algebraMap_eq_smul_one a, map_smul, smul_comm, Algebra.smul_def (operatorValue k y P),
      mul_one]
    congr 1
    exact ((Equiv.ofBijective _ (algebraMap_component_bijective k y)).apply_symm_apply _).symm

/-- The points of `Y` lying in an open set. -/
abbrev PointsIn (U : (discretePoints k Y).left.Opens) : Type u := {y : Y // component k y ≤ U}

section OfFamily

variable (F : Y → ModuleCat.{u} k)

/-- The scalars by which a differential operator on an open set acts at its points. -/
def scalarsOn (U : (discretePoints k Y).left.Opens) :
    differentialOperatorsOn (discretePoints k Y) U →+* (PointsIn k U → k) :=
  RingHom.pi fun y => (operatorValue k y.1).comp (restrictOperators _ y.2).toRingHom

/-- The action of differential operators on the sections of a family over an open set. -/
@[implicit_reducible]
def familyAction (U : (discretePoints k Y).left.Opens) :
    Module ((differentialOperatorSheaf (discretePoints k Y)).obj.obj (op U))
      (∀ y : PointsIn k U, F y.1) :=
  Module.compHom _ (scalarsOn k U)

/-- A family of vector spaces as a presheaf of modules over the differential operators. -/
def ofFamilyPresheaf :
    PresheafOfModules.{u} (differentialOperatorSheaf (discretePoints k Y)).obj where
  obj U :=
    letI := familyAction k F U.unop
    ModuleCat.of _ (∀ y : PointsIn k U.unop, F y.1)
  map {U V} i :=
    letI := familyAction k F U.unop
    letI := familyAction k F V.unop
    ModuleCat.ofHom
      (Y := (ModuleCat.restrictScalars
        ((differentialOperatorSheaf (discretePoints k Y)).obj.map i).hom).obj
          (ModuleCat.of ((differentialOperatorSheaf (discretePoints k Y)).obj.obj V)
            (∀ y : PointsIn k V.unop, F y.1)))
      { toFun := fun s y => s ⟨y.1, y.2.trans i.unop.le⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  map_id U := by
    let := familyAction k F U.unop
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  map_comp {U V W} f g := by
    let := familyAction k F U.unop
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

/-- Families of vectors at the points of the opens of a covering glue uniquely. -/
theorem existsUnique_family {ι : Type*} (U : ι → (discretePoints k Y).left.Opens)
    (sf : ∀ i, ∀ y : PointsIn k (U i), F y.1)
    (hsf : ∀ i j, (fun y : PointsIn k (U i ⊓ U j) => sf i ⟨y.1, y.2.trans inf_le_left⟩) =
      fun y : PointsIn k (U i ⊓ U j) => sf j ⟨y.1, y.2.trans inf_le_right⟩) :
    ∃! s : ∀ y : PointsIn k (iSup U), F y.1,
      ∀ i, (fun y : PointsIn k (U i) => s ⟨y.1, y.2.trans (le_iSup U i)⟩) = sf i := by
  have hy : ∀ y : PointsIn k (iSup U), ∃ i, component k y.1 ≤ U i := fun y => by
    obtain ⟨z, hz, hzU⟩ := exists_mem_of_component_le k y.2
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hzU
    exact ⟨i, component_le_of_mem k hz hi⟩
  choose idx hidx using hy
  refine ⟨fun y => sf (idx y) ⟨y.1, hidx y⟩, fun i => funext fun y => ?_,
    fun s hs => funext fun y => ?_⟩
  · have hle : component k y.1 ≤ iSup U := y.2.trans (le_iSup U i)
    have hinf : component k y.1 ≤ U (idx ⟨y.1, hle⟩) ⊓ U i :=
      le_inf (hidx ⟨y.1, hle⟩) y.2
    have := congrFun (hsf (idx ⟨y.1, hle⟩) i) ⟨y.1, hinf⟩
    dsimp only at this ⊢
    exact this
  · have := congrFun (hs (idx y)) ⟨y.1, hidx y⟩
    dsimp only at this ⊢
    exact this

/-- A family of vector spaces as a sheaf of modules over the differential operators: its
sections on an open set are the families of vectors at the points of the set. -/
def ofFamily : SheafOfModules.{u} (differentialOperatorSheaf (discretePoints k Y)) where
  val := ofFamilyPresheaf k F
  isSheaf := by
    refine (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing (X := (discretePoints k Y).left.toTopCat)
      _).2 fun ι U sf hsf => ?_
    exact existsUnique_family k F U sf hsf

end OfFamily

variable (Y) in
/-- Families of vector spaces as sheaves of modules over the differential operators,
functorially. -/
def ofFamilyFunctor :
    (Y → ModuleCat.{u} k) ⥤ SheafOfModules.{u} (differentialOperatorSheaf (discretePoints k Y)) where
  obj F := ofFamily k F
  map {F G} φ :=
    ⟨{ app := fun U =>
        letI := familyAction k F U.unop
        letI := familyAction k G U.unop
        ModuleCat.ofHom (R := (differentialOperatorSheaf (discretePoints k Y)).obj.obj U)
          (X := ∀ y : PointsIn k U.unop, F y.1) (Y := ∀ y : PointsIn k U.unop, G y.1)
          { toFun := fun s y => (φ y.1).hom (s y)
            map_add' := fun s t => funext fun y => map_add (φ y.1).hom (s y) (t y)
            map_smul' := fun P s => funext fun y =>
              map_smul (φ y.1).hom (scalarsOn k U.unop P y) (s y) }
       naturality := fun _ => rfl }⟩

/-- The fibre at a point: the sections on the point, as a vector space. -/
def fibre (y : Y) :
    SheafOfModules.{u} (differentialOperatorSheaf (discretePoints k Y)) ⥤ ModuleCat.{u} k :=
  SheafOfModules.evaluation _ (op (component k y)) ⋙
    ModuleCat.restrictScalars
      (algebraMap k (differentialOperatorsOn (discretePoints k Y) (component k y)))

variable (Y) in
/-- The family of the fibres of a sheaf of modules over the differential operators. -/
def fibres :
    SheafOfModules.{u} (differentialOperatorSheaf (discretePoints k Y)) ⥤ (Y → ModuleCat.{u} k) :=
  Functor.pi' fun y => fibre k y

theorem smul_eq_operatorValue_smul
    (M : SheafOfModules.{u} (differentialOperatorSheaf (discretePoints k Y))) {y : Y}
    (P : (differentialOperatorSheaf (discretePoints k Y)).obj.obj (op (component k y)))
    (m : M.val.obj (op (component k y))) :
    P • m = (show M.val.obj (op (component k y)) from
      operatorValue k y P • (show (fibre k y).obj M from m)) :=
  congrArg (fun Q : (differentialOperatorSheaf (discretePoints k Y)).obj.obj
    (op (component k y)) => Q • m) (eq_algebraMap_operatorValue k P)

/-- The restriction of sections to the points of an open set. -/
def toFamily (M : SheafOfModules.{u} (differentialOperatorSheaf (discretePoints k Y))) :
    M ⟶ ofFamily k ((fibres k Y).obj M) :=
  ⟨{ app := fun U =>
      letI := familyAction k ((fibres k Y).obj M) U.unop
      ModuleCat.ofHom (X := M.val.obj U)
        (Y := ∀ y : PointsIn k U.unop, (fibres k Y).obj M y.1)
        { toFun := fun m y => M.val.map (homOfLE y.2).op m
          map_add' := fun s t => funext fun y => map_add (M.val.map (homOfLE y.2).op).hom s t
          map_smul' := fun P s => funext fun y =>
            (M.val.map_smul (homOfLE y.2).op P s).trans
              (smul_eq_operatorValue_smul k M (restrictOperators _ y.2 P) _) }
     naturality := fun {U V} i => ModuleCat.hom_ext (LinearMap.ext fun m => funext fun y =>
      ((M.val.map_comp_apply i (homOfLE y.2).op m).symm.trans
        (M.val.congr_map_apply (Subsingleton.elim _ _) m))) }⟩

theorem subsingleton_obj_bot
    (M : SheafOfModules.{u} (differentialOperatorSheaf (discretePoints k Y))) :
    Subsingleton (M.val.obj (op ⊥)) :=
  ⟨fun s t => TopCat.Sheaf.eq_of_locally_eq' (X := (discretePoints k Y).left.toTopCat)
    ((SheafOfModules.toSheaf _).obj M) (fun i : PEmpty.{u + 1} => i.elim) ⊥ (fun i => i.elim) bot_le s t
    fun i => i.elim⟩

theorem toFamily_app_bijective
    (M : SheafOfModules.{u} (differentialOperatorSheaf (discretePoints k Y)))
    (U : (discretePoints k Y).left.Opens) :
    Function.Bijective fun (m : M.val.obj (op U)) (y : PointsIn k U) =>
      M.val.map (homOfLE y.2).op m := by
  have hcover : U ≤ ⨆ y : PointsIn k U, component k y.1 := fun z hz => by
    obtain ⟨y, hy⟩ := exists_mem_component k z
    exact Opens.mem_iSup.2 ⟨⟨y, component_le_of_mem k hy hz⟩, hy⟩
  refine ⟨fun s t h => ?_, fun f => ?_⟩
  · exact TopCat.Sheaf.eq_of_locally_eq' (X := (discretePoints k Y).left.toTopCat)
      ((SheafOfModules.toSheaf _).obj M) (fun y : PointsIn k U => component k y.1) U
      (fun y => homOfLE y.2) hcover s t (congrFun h)
  · obtain ⟨s, hs, -⟩ := TopCat.Sheaf.existsUnique_gluing' (X := (discretePoints k Y).left.toTopCat)
      ((SheafOfModules.toSheaf _).obj M) (fun y : PointsIn k U => component k y.1) U
      (fun y => homOfLE y.2) hcover f fun i j => by
        by_cases h : i = j
        · subst h; rfl
        · have : Subsingleton (M.val.obj (op (component k i.1 ⊓ component k j.1))) := by
            rw [inf_component_of_ne k fun e => h (Subtype.ext e)]
            exact subsingleton_obj_bot k M
          exact this.elim _ _
    exact ⟨s, funext hs⟩

theorem isIso_toFamily
    (M : SheafOfModules.{u} (differentialOperatorSheaf (discretePoints k Y))) :
    IsIso (toFamily k M) := by
  have : ∀ U, IsIso ((toFamily k M).val.app U) := fun U =>
    (ConcreteCategory.isIso_iff_bijective _).2 (toFamily_app_bijective k M U.unop)
  have hv : IsIso (toFamily k M).val :=
    (PresheafOfModules.isoMk fun U => asIso ((toFamily k M).val.app U)).isIso_hom
  have : IsIso ((SheafOfModules.forget _).map (toFamily k M)) := hv
  exact isIso_of_reflects_iso (toFamily k M) (SheafOfModules.forget _)

/-- The fibre of a family at a point is its member there. -/
def fibreOfFamily (F : Y → ModuleCat.{u} k) (y : Y) : (fibre k y).obj (ofFamily k F) ≅ F y :=
  haveI : ∀ a : PointsIn k (component k y), a = ⟨y, le_rfl⟩ := fun a =>
    Subtype.ext ((component_le_component_iff k).1 a.2)
  LinearEquiv.toModuleIso
    (show ((fibre k y).obj (ofFamily k F) : ModuleCat.{u} k) ≃ₗ[k] F y from
    { toFun := fun s => s ⟨y, le_rfl⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun c s => by
        change scalarsOn k (component k y) (algebraMap k _ c) ⟨y, le_rfl⟩ • s ⟨y, le_rfl⟩ = c • _
        congr 1
        change operatorValue k y (restrictOperators _ le_rfl (algebraMap k _ c)) = c
        rw [AlgHom.commutes]
        exact (Equiv.symm_apply_eq _).2 (Algebra.algebraMap_eq_smul_one c).symm
      invFun := fun v a => this a ▸ v
      left_inv := fun s => funext fun a => by cases this a; rfl
      right_inv := fun v => rfl })

variable (Y) in
/-- Taking fibres is an equivalence between sheaves of modules over the differential operators
of `∐_Y Spec k` and families of vector spaces indexed by `Y`. -/
def fibresEquivalence :
    SheafOfModules.{u} (differentialOperatorSheaf (discretePoints k Y)) ≌ (Y → ModuleCat.{u} k) :=
  CategoryTheory.Equivalence.mk (fibres k Y) (ofFamilyFunctor k Y)
    (NatIso.ofComponents (fun M => @asIso _ _ _ _ (toFamily k M) (isIso_toFamily k M))
      fun {M N} f => SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U =>
        ModuleCat.hom_ext (LinearMap.ext fun m => funext fun y =>
          congrArg (fun φ => φ.hom m) (f.val.naturality (homOfLE y.2).op).symm)))
    (NatIso.ofComponents (fun F => Pi.isoMk fun y => fibreOfFamily k F y)
      fun {F G} φ => funext fun y => by
        ext s
        rfl)

end ClassicalLanglands
