import Canon.Lemmas.ClassicalLanglands.SixOperations.RelativeDeRhamKernels
import Canon.Lemmas.ClassicalLanglands.SixOperations.RelativeDeRhamSheafExt
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.StalkExact
import Mathlib.Algebra.Category.ModuleCat.Stalk

/-!
# Sections killed by commuting operators, in the stalks of an injective resolution

For commuting sections `a` over `U` of a sheaf of rings, regular on the right near every point,
and a complex `I` of injective sheaves of modules, the germs at a point `x ∈ U` of the sections
killed by the `a` form the common kernel of a `KernelTower` on the stalk of `I`. Homomorphisms
from `R_U / ∑ R_U a_l` into `I` have these as stalks, so for a resolution `I` of `M` they have
cohomology in degree `d` only, the quotient of `M_x` by the images of the `a`, whenever the `a`
are a regular sequence on `M_x`.

## Main results

* `SheafRightQuotient.exists_smul_eq_of_injective`: divisibility in injective sheaves.
* `SheafRightQuotient.stalkTower`: the tower of a complex of injective sheaves.
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite

namespace ClassicalLanglands.SixOperations.SheafRightQuotient

open RightQuotient

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) {U : Opens X}
  {d : ℕ} {a : Fin d → R.obj.obj (op U)}
  (hc : ∀ i i', Commute (a i) (a i')) (hreg : IsLocallyRightRegular R a)

include hreg in
theorem isLocallyRightRegular_resElts {W : Opens X} (hW : W ≤ U) :
    IsLocallyRightRegular R (resElts R a hW) := fun i V hV r hr x hx => by
  have e : ∀ {V : Opens X} (hV : V ≤ W),
      resElts R (resElts R a hW) hV = resElts R a (hV.trans hW) :=
    fun hV => funext fun l => resRing_resRing R hW hV (a l)
  rw [e hV] at hr
  obtain ⟨V', h, hxV', h'⟩ := hreg i (hV.trans hW) r hr x hx
  refine ⟨V', h, hxV', ?_⟩
  rwa [e]

include hc hreg in
/-- In an injective sheaf a section killed by the first operators is a multiple by the next one of
such a section. -/
theorem exists_smul_eq_of_injective (I : SheafOfModules.{u} R) [Injective I] (i : Fin d)
    {W : Opens X} (hW : W ≤ U) (s : I.val.obj (op W))
    (hs : ∀ l : Fin d, l < i → resElts R a hW l • s = 0) :
    ∃ t : I.val.obj (op W), resElts R a hW i • t = s ∧
      ∀ l : Fin d, l < i → resElts R a hW l • t = 0 := by
  have hc' := commute_resElts R a hc hW
  have hreg' := isLocallyRightRegular_resElts R hreg hW
  let T := tower R hc' hreg'
  let ev := towerSections R hc' hreg' I
  obtain ⟨f, rfl⟩ := ev.surjective s
  have key : ∀ l, T.endo l 0 ≫ f = 0 ↔ resElts R a hW l • ev f = 0 := fun l => by
    rw [← towerSections_endo R hc' hreg', AddEquiv.map_eq_zero_iff]
  obtain ⟨g, hg⟩ := (T.exists_fromZero_comp_iff f i i.2.le).2 fun l hl => (key l).2 (hs l hl)
  have : Mono (T.endo i i) := (T.shortExact i).mono_f
  refine ⟨ev (T.fromZero i ≫ Injective.factorThru g (T.endo i i)), ?_, fun l hl => ?_⟩
  · refine (towerSections_endo R hc' hreg' I i _).symm.trans (congrArg ev ?_)
    rw [← Category.assoc, T.endo_fromZero, Category.assoc, Injective.comp_factorThru, hg]
  · refine (towerSections_endo R hc' hreg' I l _).symm.trans ?_
    rw [(T.exists_fromZero_comp_iff _ i i.2.le).1 ⟨_, rfl⟩ l hl, map_zero]

variable {x : X} (hx : x ∈ U) (a)

/-- The germ at `x` of one of the sections. -/
abbrev germElt (l : Fin d) : TopCat.Presheaf.stalk (C := RingCat.{u}) R.obj x :=
  (TopCat.Presheaf.germ (C := RingCat.{u}) R.obj U x hx).hom (a l)

variable (M : SheafOfModules.{u} R)

/-- Multiplication by one of the germs on the stalk of a module. -/
def stalkSMul (l : Fin d) :
    (SheafOfModules.stalkAb R x).obj M →+ (SheafOfModules.stalkAb R x).obj M :=
  DistribSMul.toAddMonoidHom ↑(TopCat.Presheaf.stalk M.val.presheaf x) (germElt R a hx l)

theorem stalkSMul_germ (l : Fin d) {W : Opens X} (hW : W ≤ U) (hxW : x ∈ W)
    (s : M.val.obj (op W)) :
    stalkSMul R a hx M l (SheafOfModules.stalkGerm M W x hxW s) =
      SheafOfModules.stalkGerm M W x hxW (resElts R a hW l • s) := by
  refine Eq.trans ?_ (PresheafOfModules.germ_ringCat_smul M.val x W hxW _ s).symm
  refine congrArg (fun (r : TopCat.Presheaf.stalk (C := RingCat.{u}) R.obj x) =>
    r • (show ↑(TopCat.Presheaf.stalk M.val.presheaf x) from
    SheafOfModules.stalkGerm M W x hxW s)) ?_
  exact (TopCat.Presheaf.germ_res_apply (C := RingCat.{u}) R.obj (homOfLE hW) x hxW (a l)).symm

include hx in
theorem exists_germ_le (t : (SheafOfModules.stalkAb R x).obj M) :
    ∃ (W : Opens X) (_ : W ≤ U) (hxW : x ∈ W) (s : M.val.obj (op W)),
      SheafOfModules.stalkGerm M W x hxW s = t := by
  obtain ⟨W, hxW, s, rfl⟩ := SheafOfModules.exists_stalkGerm_eq t
  exact ⟨W ⊓ U, inf_le_right, ⟨hxW, hx⟩,
    (M.val.presheaf.map (homOfLE inf_le_left).op).hom s,
    TopCat.Presheaf.germ_res_apply M.val.presheaf (homOfLE inf_le_left) x ⟨hxW, hx⟩ s⟩

theorem stalkMap_stalkSMul {N : SheafOfModules.{u} R} (g : M ⟶ N) (l : Fin d)
    (t : (SheafOfModules.stalkAb R x).obj M) :
    (SheafOfModules.stalkAb R x).map g (stalkSMul R a hx M l t) =
      stalkSMul R a hx N l ((SheafOfModules.stalkAb R x).map g t) := by
  obtain ⟨W, hW, hxW, s, rfl⟩ := exists_germ_le R hx M t
  rw [stalkSMul_germ R a hx M l hW, SheafOfModules.stalkAb_map_stalkGerm,
    SheafOfModules.stalkAb_map_stalkGerm, stalkSMul_germ R a hx N l hW]
  exact congrArg _ ((g.val.app (op W)).hom.map_smul _ s)

/-- The germs killed by the first `j` of the sections. -/
def killedStalk (j : ℕ) : AddSubgroup ((SheafOfModules.stalkAb R x).obj M) :=
  ⨅ l : {l : Fin d // l.1 < j}, (stalkSMul R a hx M l).ker

theorem mem_killedStalk {j : ℕ} {t : (SheafOfModules.stalkAb R x).obj M} :
    t ∈ killedStalk R a hx M j ↔ ∀ l : Fin d, l.1 < j → stalkSMul R a hx M l t = 0 := by
  simp [killedStalk, AddSubgroup.mem_iInf, Subtype.forall]

theorem killedStalk_succ_le (j : ℕ) : killedStalk R a hx M (j + 1) ≤ killedStalk R a hx M j :=
  fun _ ht => (mem_killedStalk R a hx M).2 fun l hl =>
    (mem_killedStalk R a hx M).1 ht l (hl.trans j.lt_succ_self)

include hc in
theorem stalkSMul_comm (i l : Fin d) (t : (SheafOfModules.stalkAb R x).obj M) :
    stalkSMul R a hx M i (stalkSMul R a hx M l t) =
      stalkSMul R a hx M l (stalkSMul R a hx M i t) :=
  show germElt R a hx i • germElt R a hx l •
      (show ↑(TopCat.Presheaf.stalk M.val.presheaf x) from t) = _ from
    (smul_smul _ _ _).trans ((congrArg (· • _) ((hc i l).map
        (TopCat.Presheaf.germ (C := RingCat.{u}) R.obj U x hx).hom).eq).trans
      (smul_smul _ _ _).symm)

include hc hreg in
/-- Divisibility in the stalk of an injective sheaf. -/
theorem exists_stalkSMul_eq [Injective M] (i : Fin d) {t : (SheafOfModules.stalkAb R x).obj M}
    (ht : t ∈ killedStalk R a hx M i) :
    ∃ t' ∈ killedStalk R a hx M i, stalkSMul R a hx M i t' = t := by
  classical
  obtain ⟨W, hW, hxW, s, rfl⟩ := exists_germ_le R hx M t
  have hloc : ∀ l : {l : Fin d // l < i}, ∃ V : Opens X, x ∈ V ∧ ∃ h : V ≤ W,
      (M.val.presheaf.map (homOfLE h).op).hom (resElts R a hW l • s) = 0 := fun l => by
    have h0 := (mem_killedStalk R a hx M).1 ht l l.2
    rw [stalkSMul_germ R a hx M l hW hxW] at h0
    obtain ⟨V, hxV, j₁, j₂, h⟩ := TopCat.Presheaf.germ_eq M.val.presheaf x hxW hxW
      (resElts R a hW l • s) 0 (h0.trans (map_zero _).symm)
    exact ⟨V, hxV, j₁.le, h.trans (map_zero _)⟩
  choose V hxV hVW hV using hloc
  let W' : Opens X := ⟨(W : Set X) ∩ ⋂ l, (V l : Set X),
    W.2.inter (isOpen_iInter_of_finite fun l => (V l).2)⟩
  have hW'W : W' ≤ W := fun y hy => hy.1
  have hxW' : x ∈ W' := ⟨hxW, Set.mem_iInter.2 hxV⟩
  let s' : M.val.obj (op W') := (M.val.presheaf.map (homOfLE hW'W).op).hom s
  have hkill : ∀ l : Fin d, l < i → resElts R a (hW'W.trans hW) l • s' = 0 := fun l hl => by
    have hle : W' ≤ V ⟨l, hl⟩ := fun y hy => Set.mem_iInter.1 hy.2 ⟨l, hl⟩
    have h := congrArg (M.val.presheaf.map (homOfLE hle).op).hom (hV ⟨l, hl⟩)
    rw [map_zero] at h
    refine Eq.trans ?_ h
    refine Eq.trans ?_ ((ConcreteCategory.congr_hom (M.val.presheaf.map_comp
      (homOfLE (hVW ⟨l, hl⟩)).op (homOfLE hle).op) (resElts R a hW l • s)))
    refine Eq.trans ?_ (M.val.map_smul (homOfLE hW'W).op (resElts R a hW l) s).symm
    exact congrArg (· • s') (resRing_resRing R hW hW'W (a l)).symm
  obtain ⟨t, ht, htk⟩ := exists_smul_eq_of_injective R hc hreg M i (hW'W.trans hW) s' hkill
  refine ⟨SheafOfModules.stalkGerm M W' x hxW' t, (mem_killedStalk R a hx M).2 fun l hl => ?_, ?_⟩
  · rw [stalkSMul_germ R a hx M l (hW'W.trans hW) hxW', htk l hl, map_zero]
  · rw [stalkSMul_germ R a hx M i (hW'W.trans hW) hxW', ht]
    exact TopCat.Presheaf.germ_res_apply M.val.presheaf (homOfLE hW'W) x hxW' s

/-- Multiplication by one of the germs, as a natural transformation of the stalk functor. -/
def stalkSMulNat (l : Fin d) : SheafOfModules.stalkAb R x ⟶ SheafOfModules.stalkAb R x where
  app M := AddCommGrpCat.ofHom (stalkSMul R a hx M l)
  naturality M _ g :=
    AddCommGrpCat.hom_ext (AddMonoidHom.ext fun t => (stalkMap_stalkSMul R a hx M g l t).symm)

variable (I : CochainComplex (SheafOfModules.{u} R) ℤ)

theorem stalkMap_mem_killedStalk (j : ℕ) {M N : SheafOfModules.{u} R} (g : M ⟶ N)
    {t : (SheafOfModules.stalkAb R x).obj M} (ht : t ∈ killedStalk R a hx M j) :
    (SheafOfModules.stalkAb R x).map g t ∈ killedStalk R a hx N j :=
  (mem_killedStalk R a hx N).2 fun l hl => by
    rw [← stalkMap_stalkSMul R a hx M g l t, (mem_killedStalk R a hx M).1 ht l hl, map_zero]

/-- The complex of germs killed by the first `j` of the sections. -/
def killedComplex (j : ℕ) : CochainComplex AddCommGrpCat.{u} ℤ where
  X q := AddCommGrpCat.of (killedStalk R a hx (I.X q) j)
  d q q' := AddCommGrpCat.ofHom
    ((((SheafOfModules.stalkAb R x).map (I.d q q')).hom.comp (AddSubgroup.subtype _)).codRestrict _
      fun t => stalkMap_mem_killedStalk R a hx j (I.d q q') t.2)
  shape q q' h := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun t => Subtype.ext <|
    (ConcreteCategory.congr_hom (congrArg (SheafOfModules.stalkAb R x).map (I.shape q q' h))
      t.1).trans (ConcreteCategory.congr_hom ((SheafOfModules.stalkAb R x).map_zero _ _) t.1)
  d_comp_d' q q' q'' _ _ := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun t => Subtype.ext <|
    (ConcreteCategory.congr_hom (((SheafOfModules.stalkAb R x).map_comp _ _).symm.trans
      (congrArg (SheafOfModules.stalkAb R x).map (I.d_comp_d q q' q''))) t.1).trans
        (ConcreteCategory.congr_hom ((SheafOfModules.stalkAb R x).map_zero _ _) t.1)

include hc in
theorem stalkSMul_mem_killedStalk (M : SheafOfModules.{u} R) (i : Fin d) {j : ℕ}
    {t : (SheafOfModules.stalkAb R x).obj M} (ht : t ∈ killedStalk R a hx M j) :
    stalkSMul R a hx M i t ∈ killedStalk R a hx M j :=
  (mem_killedStalk R a hx M).2 fun l hl => by
    rw [stalkSMul_comm R a hc hx M l i, (mem_killedStalk R a hx M).1 ht l hl, map_zero]

/-- Multiplication by one of the germs on the killed germs. -/
def killedEndo (i : Fin d) (j : ℕ) : killedComplex R a hx I j ⟶ killedComplex R a hx I j where
  f q := AddCommGrpCat.ofHom (((stalkSMul R a hx (I.X q) i).comp
    (AddSubgroup.subtype _)).codRestrict _
      fun t => stalkSMul_mem_killedStalk R a hc hx (I.X q) i t.2)
  comm' q q' _ := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun t => Subtype.ext
    (stalkMap_stalkSMul R a hx (I.X q) (I.d q q') i t.1)

/-- The inclusion of the germs killed by one more section. -/
def killedIncl (j : ℕ) : killedComplex R a hx I (j + 1) ⟶ killedComplex R a hx I j where
  f q := AddCommGrpCat.ofHom (AddSubgroup.inclusion (killedStalk_succ_le R a hx (I.X q) j))
  comm' _ _ _ := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun _ => rfl

theorem killedIncl_endo_self (i : Fin d) :
    killedIncl R a hx I i ≫ killedEndo R a hc hx I i i = 0 :=
  HomologicalComplex.hom_ext _ _ fun q => AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun t =>
    Subtype.ext ((mem_killedStalk R a hx (I.X q)).1 t.2 i i.1.lt_succ_self)

/-- The tower of germs killed by the first sections, in a complex of injective sheaves. -/
def stalkTower (hI : ∀ q, Injective (I.X q)) : KernelTower.{u} d where
  cplx := killedComplex R a hx I
  endo := killedEndo R a hc hx I
  incl := killedIncl R a hx I
  endo_incl _ _ := HomologicalComplex.hom_ext _ _ fun _ => AddCommGrpCat.hom_ext <|
    AddMonoidHom.ext fun _ => rfl
  endo_comm i i' j := HomologicalComplex.hom_ext _ _ fun q => AddCommGrpCat.hom_ext <|
    AddMonoidHom.ext fun t => Subtype.ext (stalkSMul_comm R a hc hx (I.X q) i' i t.1)
  incl_endo_self := killedIncl_endo_self R a hc hx I
  shortExact i := by
    refine (HomologicalComplex.shortExact_iff_degreewise_shortExact _).2 fun q => ?_
    refine
      { exact := (ShortComplex.ab_exact_iff _).2 fun t ht => ⟨⟨t.1, ?_⟩, rfl⟩
        mono_f := (AddCommGrpCat.mono_iff_injective _).2
          (AddSubgroup.inclusion_injective (killedStalk_succ_le R a hx (I.X q) i))
        epi_g := (AddCommGrpCat.epi_iff_surjective _).2 fun t => ?_ }
    · refine (mem_killedStalk R a hx (I.X q)).2 fun l hl => ?_
      rcases Nat.lt_succ_iff_lt_or_eq.1 hl with h | h
      · exact (mem_killedStalk R a hx (I.X q)).1 t.2 l h
      · rw [Fin.ext h]
        exact congrArg Subtype.val ht
    · have := hI q
      obtain ⟨t', ht', h⟩ := exists_stalkSMul_eq R a hc hreg hx (I.X q) i t.2
      exact ⟨⟨t', ht'⟩, Subtype.ext h⟩

theorem killedStalk_zero (M : SheafOfModules.{u} R) : killedStalk R a hx M 0 = ⊤ :=
  eq_top_iff.2 fun _ _ => (mem_killedStalk R a hx M).2 fun _ hl => absurd hl (Nat.not_lt_zero _)

/-- With nothing to kill, all germs. -/
def killedComplexZeroIso :
    ((SheafOfModules.stalkAb R x).mapHomologicalComplex _).obj I ≅ killedComplex R a hx I 0 :=
  HomologicalComplex.Hom.isoOfComponents
    (fun q => (AddEquiv.addSubgroupCongr (killedStalk_zero R a hx (I.X q))).trans
      AddSubgroup.topEquiv |>.symm.toAddCommGrpIso)
    fun _ _ _ => rfl

variable {M} (ε : (HomologicalComplex.single (SheafOfModules.{u} R) (ComplexShape.up ℤ) 0).obj M ⟶
    I)
  [QuasiIso ε]

/-- The stalk of `M` is the cohomology in degree `0` of the stalk of a resolution. -/
def stalkHomologyIso :
    (SheafOfModules.stalkAb R x).obj M ≅ (killedComplex R a hx I 0).homology 0 :=
  (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0
      ((SheafOfModules.stalkAb R x).obj M)).symm ≪≫
    isoOfQuasiIsoAt
      ((HomologicalComplex.singleMapHomologicalComplex (SheafOfModules.stalkAb R x) _ 0).inv.app M ≫
        ((SheafOfModules.stalkAb R x).mapHomologicalComplex _).map ε) 0 ≪≫
    (HomologicalComplex.homologyFunctor _ _ 0).mapIso (killedComplexZeroIso R a hx I)

theorem stalkHomologyIso_hom : (stalkHomologyIso R a hx I ε).hom =
    (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0
      ((SheafOfModules.stalkAb R x).obj M)).inv ≫
    HomologicalComplex.homologyMap
      (((HomologicalComplex.singleMapHomologicalComplex (SheafOfModules.stalkAb R x) _ 0).inv.app
          M ≫
        ((SheafOfModules.stalkAb R x).mapHomologicalComplex _).map ε) ≫
          (killedComplexZeroIso R a hx I).hom) 0 := by
  rw [stalkHomologyIso, HomologicalComplex.homologyMap_comp]
  rfl

/-- The identification carries multiplication by the germs to the endomorphisms of the tower. -/
theorem stalkHomologyIso_natural (l : Fin d) :
    AddCommGrpCat.ofHom (stalkSMul R a hx M l) ≫ (stalkHomologyIso R a hx I ε).hom =
      (stalkHomologyIso R a hx I ε).hom ≫
        HomologicalComplex.homologyMap (killedEndo R a hc hx I l 0) 0 := by
  rw [stalkHomologyIso_hom]
  conv_rhs => rw [Category.assoc, ← HomologicalComplex.homologyMap_comp]
  change (stalkSMulNat R a hx l).app M ≫ _ = _
  have h : ((HomologicalComplex.single AddCommGrpCat.{u} (ComplexShape.up ℤ) 0).map
      ((stalkSMulNat R a hx l).app M)) ≫
      (((HomologicalComplex.singleMapHomologicalComplex (SheafOfModules.stalkAb R x) _ 0).inv.app
          M ≫
        ((SheafOfModules.stalkAb R x).mapHomologicalComplex _).map ε) ≫
          (killedComplexZeroIso R a hx I).hom) =
      (((HomologicalComplex.singleMapHomologicalComplex (SheafOfModules.stalkAb R x) _ 0).inv.app
          M ≫
        ((SheafOfModules.stalkAb R x).mapHomologicalComplex _).map ε) ≫
          (killedComplexZeroIso R a hx I).hom) ≫ killedEndo R a hc hx I l 0 := by
    have hend : (killedComplexZeroIso R a hx I).hom ≫ killedEndo R a hc hx I l 0 =
        (NatTrans.mapHomologicalComplex (stalkSMulNat R a hx l) _).app I ≫
          (killedComplexZeroIso R a hx I).hom := rfl
    simp only [Category.assoc]
    rw [hend, NatTrans.mapHomologicalComplex_naturality_assoc]
    simp only [← Category.assoc]
    congr 2
    refine HomologicalComplex.from_single_hom_ext ?_
    simp only [HomologicalComplex.comp_f, HomologicalComplex.single_map_f_self,
      NatTrans.mapHomologicalComplex_app_f,
      HomologicalComplex.singleMapHomologicalComplex_inv_app_self]
    erw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
      (stalkSMulNat R a hx l).naturality]
    exact Category.id_comp _
  have hs : (stalkSMulNat R a hx l).app M ≫
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 _).inv =
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 _).inv ≫
        HomologicalComplex.homologyMap ((HomologicalComplex.single AddCommGrpCat.{u}
          (ComplexShape.up ℤ) 0).map ((stalkSMulNat R a hx l).app M)) 0 := by
    rw [← cancel_mono (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 _).hom,
      Category.assoc, Category.assoc, HomologicalComplex.singleObjHomologySelfIso_hom_naturality,
      Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← h]
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hs)).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (HomologicalComplex.homologyMap_comp _ _ 0).symm))

/-- The germs of `M` form a regular sequence under the sections. -/
def IsStalkRegular (M : SheafOfModules.{u} R) : Prop :=
  ∀ (i : Fin d) (t : (SheafOfModules.stalkAb R x).obj M),
    stalkSMul R a hx M i t ∈ (⨆ l : {l : Fin d // l.1 < i.1}, (stalkSMul R a hx M l).range) →
      t ∈ ⨆ l : {l : Fin d // l.1 < i.1}, (stalkSMul R a hx M l).range

variable (hI : ∀ q, Injective (I.X q))

theorem stalk_relations (j : ℕ) :
    (stalkTower R a hc hreg hx I hI).relations j =
      (⨆ l : {l : Fin d // l.1 < j}, (stalkSMul R a hx M l).range).map
        (stalkHomologyIso R a hx I ε).hom.hom := by
  rw [AddSubgroup.map_iSup, KernelTower.relations]
  refine iSup_congr fun l => ?_
  rw [AddMonoidHom.map_range]
  ext m
  have hnat := fun t => ConcreteCategory.congr_hom (stalkHomologyIso_natural R a hc hx I ε l.1) t
  constructor
  · rintro ⟨m', rfl⟩
    obtain ⟨t, rfl⟩ :=
      (stalkHomologyIso R a hx I ε).addCommGroupIsoToAddEquiv.surjective m'
    exact ⟨t, hnat t⟩
  · rintro ⟨t, rfl⟩
    exact ⟨(stalkHomologyIso R a hx I ε).hom t, (hnat t).symm⟩

include ε in
theorem stalk_h0 (q : ℤ) (hq : q ≠ 0) (t : (killedComplex R a hx I 0).homology q) : t = 0 :=
  ConcreteCategory.congr_hom
    (((HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℤ) 0
      ((SheafOfModules.stalkAb R x).obj M) q hq).of_iso
      ((isoOfQuasiIsoAt
        ((HomologicalComplex.singleMapHomologicalComplex (SheafOfModules.stalkAb R x) _ 0).inv.app
            M ≫ ((SheafOfModules.stalkAb R x).mapHomologicalComplex _).map ε) q ≪≫
        (HomologicalComplex.homologyFunctor _ _ q).mapIso
          (killedComplexZeroIso R a hx I)).symm)).eq_of_src (𝟙 _) 0) t

include ε in
theorem stalkTower_isRegular (hM : IsStalkRegular R a hx M) :
    (stalkTower R a hc hreg hx I hI).IsRegular := fun i m hm => by
  let e := (stalkHomologyIso R a hx I ε).addCommGroupIsoToAddEquiv
  obtain ⟨t, rfl⟩ := e.surjective m
  rw [stalk_relations R a hc hreg hx I ε hI] at hm ⊢
  obtain ⟨s, hs, hse⟩ := hm
  have h : e (stalkSMul R a hx M i t) =
      HomologicalComplex.homologyMap (killedEndo R a hc hx I i 0) 0 (e t) :=
    ConcreteCategory.congr_hom (stalkHomologyIso_natural R a hc hx I ε i) t
  have hst : s = stalkSMul R a hx M i t := e.injective (hse.trans h.symm)
  exact ⟨t, hM i t (hst ▸ hs), rfl⟩

include ε hc hreg hI in
/-- The germs killed by all the sections have no cohomology away from degree `d`. -/
theorem killedComplex_homology_eq_zero (hM : IsStalkRegular R a hx M) {q : ℤ} (hq : q ≠ d)
    (t : (killedComplex R a hx I d).homology q) : t = 0 :=
  (stalkTower R a hc hreg hx I hI).homology_eq_zero (stalk_h0 R a hx I ε)
    (stalkTower_isRegular R a hc hreg hx I ε hI hM) hq t

/-- The stalk of `M` maps onto the cohomology of the killed germs in degree `d`. -/
def stalkTopMap :
    (SheafOfModules.stalkAb R x).obj M ⟶ (killedComplex R a hx I d).homology (d : ℤ) :=
  (stalkHomologyIso R a hx I ε).hom ≫ (stalkTower R a hc hreg hx I hI).topMap d le_rfl

theorem stalkTopMap_surjective : Function.Surjective (stalkTopMap R a hc hreg hx I ε hI) :=
  ((stalkTower R a hc hreg hx I hI).topMap_surjective (stalk_h0 R a hx I ε)).comp
    (ConcreteCategory.bijective_of_isIso (stalkHomologyIso R a hx I ε).hom).2

/-- Degree `d`: the kernel is spanned by the images of the germs. -/
theorem ker_stalkTopMap : (stalkTopMap R a hc hreg hx I ε hI).hom.ker =
    ⨆ l : {l : Fin d // l.1 < d}, (stalkSMul R a hx M l).range := by
  have h : (stalkTopMap R a hc hreg hx I ε hI).hom.ker =
      ((stalkTower R a hc hreg hx I hI).topMap d le_rfl).hom.ker.comap
        (stalkHomologyIso R a hx I ε).hom.hom := rfl
  rw [h, KernelTower.ker_topMap _ (stalk_h0 R a hx I ε), stalk_relations R a hc hreg hx I ε hI d]
  exact AddSubgroup.comap_map_eq_self_of_injective
    (ConcreteCategory.bijective_of_isIso (stalkHomologyIso R a hx I ε).hom).1 _

end ClassicalLanglands.SixOperations.SheafRightQuotient

end
