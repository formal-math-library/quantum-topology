import Canon.Lemmas.ClassicalLanglands.SixOperations.KashiwaraUnitTower
import Canon.Lemmas.ClassicalLanglands.SixOperations.RelativeDeRhamHomStalk
import Mathlib.Algebra.Category.Grp.Zero

/-!
# Homomorphisms out of a presented bimodule into a sheaf supported on the zero locus

Let a bimodule `T` over `X` be presented near every point by commuting sections `a`, and let each
`a_i` act surjectively on the germs of a sheaf `N` killed by the sections before it, as functions
cutting out a submanifold do on a module supported there. Then `Hom(T, -)` turns an injective
resolution of `N` into a resolution of `Hom(T, N)`: there are no higher homomorphisms from `T`
to `N`.

## Main results

* `SheafRightQuotient.IsStalkCoregular`.
* `SheafRightQuotient.quasiIso_sheafHom_map`, `SheafRightQuotient.exactAt_sheafHom_of_coregular`.
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite

namespace ClassicalLanglands.SixOperations.SheafRightQuotient

open RightQuotient

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) {U : Opens X}
  {d : ℕ} (a : Fin d → R.obj.obj (op U)) {x : X} (hx : x ∈ U)

/-- Each section acts surjectively on the germs of `M` killed by those before it. -/
def IsStalkCoregular (M : SheafOfModules.{u} R) : Prop :=
  ∀ (i : Fin d) (t : (SheafOfModules.stalkAb R x).obj M), t ∈ killedStalk R a hx M i →
    ∃ t' ∈ killedStalk R a hx M i, stalkSMul R a hx M i t' = t

theorem killedStalk_le_zero (M : SheafOfModules.{u} R) (j : ℕ) :
    killedStalk R a hx M j ≤ killedStalk R a hx M 0 :=
  (killedStalk_zero R a hx M).ge.trans' le_top

/-- The inclusion of the killed germs into all germs. -/
def killedInclTo (I : CochainComplex (SheafOfModules.{u} R) ℤ) (j : ℕ) :
    killedComplex R a hx I j ⟶ killedComplex R a hx I 0 where
  f q := AddCommGrpCat.ofHom (AddSubgroup.inclusion (killedStalk_le_zero R a hx (I.X q) j))
  comm' _ _ _ := rfl

variable {a} (hc : ∀ i i', Commute (a i) (a i')) (hreg : IsLocallyRightRegular R a)
  (I : CochainComplex (SheafOfModules.{u} R) ℤ) (hI : ∀ q, Injective (I.X q))

theorem stalkTower_inclTo :
    ∀ j, (stalkTower R a hc hreg hx I hI).inclTo j = killedInclTo R a hx I j
  | 0 => rfl
  | j + 1 => by
    rw [KernelTower.inclTo, stalkTower_inclTo j]
    exact HomologicalComplex.hom_ext _ _ fun _ ↦ AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun _ ↦
      Subtype.ext rfl

variable {M : SheafOfModules.{u} R}
  (ε : (HomologicalComplex.single (SheafOfModules.{u} R) (ComplexShape.up ℤ) 0).obj M ⟶ I)
  [QuasiIso ε]

include ε in
theorem stalkTower_isCoregular (hM : IsStalkCoregular R a hx M) :
    (stalkTower R a hc hreg hx I hI).IsCoregular := fun i m hm ↦ by
  let e := (stalkHomologyIso R a hx I ε).addCommGroupIsoToAddEquiv
  obtain ⟨t, rfl⟩ := e.surjective m
  have h : ∀ (l : Fin d) (s : (SheafOfModules.stalkAb R x).obj M),
      HomologicalComplex.homologyMap (killedEndo R a hc hx I l 0) 0 (e s) =
        e (stalkSMul R a hx M l s) := fun l s ↦
    (ConcreteCategory.congr_hom (stalkHomologyIso_natural R a hc hx I ε l) s).symm
  have ht : t ∈ killedStalk R a hx M i := (mem_killedStalk R a hx M).2 fun l hl ↦
    e.injective ((h l t).symm.trans ((hm l hl).trans (map_zero e).symm))
  obtain ⟨t', ht', htt'⟩ := hM i t ht
  exact ⟨e t', fun l hl ↦ (h l t').trans
    ((congrArg e ((mem_killedStalk R a hx M).1 ht' l hl)).trans (map_zero e)),
    (h i t').trans (congrArg e htt')⟩

/-- At the bottom the killed germs of a resolution resolve those of the module. -/
theorem quasiIso_killedMap_zero : QuasiIso (killedMap R (a := a) hx ε 0) := by
  have h : (killedComplexZeroIso R a hx _).hom ≫ killedMap R (a := a) hx ε 0 =
      ((SheafOfModules.stalkAb R x).mapHomologicalComplex _).map ε ≫
        (killedComplexZeroIso R a hx I).hom := rfl
  have : QuasiIso ((killedComplexZeroIso R a hx _).hom ≫ killedMap R (a := a) hx ε 0) := by
    rw [h]
    infer_instance
  exact quasiIso_of_comp_left (killedComplexZeroIso R a hx _).hom _

section Single

variable (L : CochainComplex (SheafOfModules.{u} R) ℤ)

theorem subsingleton_killedComplex_homology {j : ℕ} {q : ℤ} (hL : IsZero (L.X q))
    (t : (killedComplex R a hx L j).homology q) : t = 0 := by
  have hX : IsZero ((killedComplex R a hx L j).X q) := by
    have : Subsingleton ↥(killedStalk R a hx (L.X q) j) :=
      ⟨fun s s' ↦ Subtype.ext (@Subsingleton.elim _ (AddCommGrpCat.subsingleton_of_isZero
        ((SheafOfModules.stalkAb R x).map_isZero hL)) _ _)⟩
    exact AddCommGrpCat.isZero_of_subsingleton (AddCommGrpCat.of ↥(killedStalk R a hx (L.X q) j))
  exact (AddCommGrpCat.subsingleton_of_isZero (HomologicalComplex.ExactAt.isZero_homology
    (HomologicalComplex.ExactAt.of_isZero hX))).elim t 0

variable (hd : ∀ i j, L.d i j = 0)
include hd

/-- In a complex without differentials the germs killed are the cohomology. -/
def killedHomologyIso (j : ℕ) :
    (killedComplex R a hx L j).X 0 ≅ (killedComplex R a hx L j).homology 0 :=
  have h : ∀ q q', (killedComplex R a hx L j).d q q' = 0 := fun q q' ↦
    AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun t ↦ Subtype.ext <|
      (ConcreteCategory.congr_hom (congrArg (SheafOfModules.stalkAb R x).map (hd q q')) t.1).trans
        (ConcreteCategory.congr_hom ((SheafOfModules.stalkAb R x).map_zero _ _) t.1)
  have := (killedComplex R a hx L j).isIso_iCycles 0 _ rfl (h _ _)
  have := (killedComplex R a hx L j).isIso_homologyπ _ 0 rfl (h _ _)
  (asIso ((killedComplex R a hx L j).iCycles 0)).symm ≪≫
    asIso ((killedComplex R a hx L j).homologyπ 0)

theorem killedHomologyIso_natural {j j' : ℕ}
    (φ : killedComplex R a hx L j ⟶ killedComplex R a hx L j') :
    φ.f 0 ≫ (killedHomologyIso R hx L hd j').hom =
      (killedHomologyIso R hx L hd j).hom ≫ HomologicalComplex.homologyMap φ 0 := by
  simp only [killedHomologyIso, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv]
  rw [Category.assoc, HomologicalComplex.homologyπ_naturality, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ _) ?_
  rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, HomologicalComplex.cyclesMap_i]

theorem homologyMap_killedInclTo (j : ℕ) (t : ↥(killedStalk R a hx (L.X 0) j)) :
    HomologicalComplex.homologyMap (killedInclTo R a hx L j) 0
        ((killedHomologyIso R hx L hd j).hom t) =
      (killedHomologyIso R hx L hd 0).hom
        (AddSubgroup.inclusion (killedStalk_le_zero R a hx (L.X 0) j) t) :=
  (ConcreteCategory.congr_hom
    (killedHomologyIso_natural R hx L hd (killedInclTo R a hx L j)) t).symm

theorem injective_homologyMap_killedInclTo (j : ℕ) :
    Function.Injective (HomologicalComplex.homologyMap (killedInclTo R a hx L j) 0) := by
  let e := (killedHomologyIso R (a := a) hx L hd j).addCommGroupIsoToAddEquiv
  intro s s' h
  obtain ⟨t, rfl⟩ := e.surjective s
  obtain ⟨t', rfl⟩ := e.surjective s'
  have h' := (killedHomologyIso R hx L hd 0).addCommGroupIsoToAddEquiv.injective
    (((homologyMap_killedInclTo R hx L hd j t).symm.trans h).trans
      (homologyMap_killedInclTo R hx L hd j t'))
  exact congrArg e (AddSubgroup.inclusion_injective _ h')

/-- A class at the bottom killed by the sections comes from the killed germs. -/
theorem exists_homologyMap_killedInclTo_eq {j : ℕ} (s : (killedComplex R a hx L 0).homology 0)
    (hs : ∀ l : Fin d, l.1 < j →
      HomologicalComplex.homologyMap (killedEndo R a hc hx L l 0) 0 s = 0) :
    ∃ s', HomologicalComplex.homologyMap (killedInclTo R a hx L j) 0 s' = s := by
  let e := (killedHomologyIso R (a := a) hx L hd 0).addCommGroupIsoToAddEquiv
  obtain ⟨t, rfl⟩ := e.surjective s
  have ht : t.1 ∈ killedStalk R a hx (L.X 0) j := (mem_killedStalk R a hx _).2 fun l hl ↦
    congrArg Subtype.val (e.injective (((ConcreteCategory.congr_hom
      (killedHomologyIso_natural R hx L hd (killedEndo R a hc hx L l 0)) t).trans (hs l hl)).trans
        (map_zero e).symm))
  exact ⟨(killedHomologyIso R hx L hd j).hom ⟨t.1, ht⟩,
    homologyMap_killedInclTo R hx L hd j ⟨t.1, ht⟩⟩

end Single

theorem homologyMap_apply_apply {A B B' C : CochainComplex AddCommGrpCat.{u} ℤ} {f : A ⟶ B}
    {g : B ⟶ C} {f' : A ⟶ B'} {g' : B' ⟶ C} (w : f ≫ g = f' ≫ g') (q : ℤ) (s : A.homology q) :
    HomologicalComplex.homologyMap g q (HomologicalComplex.homologyMap f q s) =
      HomologicalComplex.homologyMap g' q (HomologicalComplex.homologyMap f' q s) := by
  rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.homologyMap_comp, w,
    HomologicalComplex.homologyMap_comp]
  rfl

theorem killedEndo_killedMap {L L' : CochainComplex (SheafOfModules.{u} R) ℤ} (g : L ⟶ L')
    (l : Fin d) (j : ℕ) :
    killedEndo R a hc hx L l j ≫ killedMap R hx g j =
      killedMap R hx g j ≫ killedEndo R a hc hx L' l j :=
  HomologicalComplex.hom_ext _ _ fun q ↦ AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun s ↦
    Subtype.ext (stalkMap_stalkSMul R a hx (L.X q) (g.f q) l s.1)

theorem killedInclTo_killedMap {L L' : CochainComplex (SheafOfModules.{u} R) ℤ} (g : L ⟶ L')
    (j : ℕ) :
    killedMap R (a := a) hx g j ≫ killedInclTo R a hx L' j =
      killedInclTo R a hx L j ≫ killedMap R (a := a) hx g 0 :=
  HomologicalComplex.hom_ext _ _ fun _ ↦ AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun _ ↦
    Subtype.ext rfl

include hc hreg hI ε in
/-- In degree `0` the killed germs of the module are the cohomology of those of the resolution. -/
theorem bijective_homologyMap_killedMap (hM : IsStalkCoregular R a hx M) :
    Function.Bijective (HomologicalComplex.homologyMap (killedMap R (a := a) hx ε d) 0) := by
  have hd : ∀ i j, ((HomologicalComplex.single (SheafOfModules.{u} R)
      (ComplexShape.up ℤ) 0).obj M).d i j = 0 :=
    fun _ _ ↦ rfl
  let T := stalkTower R a hc hreg hx I hI
  have h0 : ∀ q : ℤ, q ≠ 0 → ∀ s : (T.cplx 0).homology q, s = 0 := stalk_h0 R a hx I ε
  have hco := stalkTower_isCoregular R hx hc hreg I hI ε hM
  have := quasiIso_killedMap_zero R (a := a) hx I ε
  have hbot : Function.Bijective
      (HomologicalComplex.homologyMap (killedMap R (a := a) hx ε 0) 0) :=
    ConcreteCategory.bijective_of_isIso _
  have hb : ∀ s, T.bottomMap d (HomologicalComplex.homologyMap (killedMap R hx ε d) 0 s) =
      HomologicalComplex.homologyMap (killedMap R hx ε 0) 0
        (HomologicalComplex.homologyMap (killedInclTo R a hx _ d) 0 s) := fun s ↦ by
    rw [KernelTower.bottomMap, stalkTower_inclTo R hx hc hreg I hI]
    exact homologyMap_apply_apply (killedInclTo_killedMap R hx ε d) 0 s
  refine ⟨fun s s' h ↦ injective_homologyMap_killedInclTo R hx _ hd d
    (hbot.1 (((hb s).symm.trans (congrArg _ h)).trans (hb s'))), fun w ↦ ?_⟩
  obtain ⟨m, hm⟩ := hbot.2 (T.bottomMap d w)
  obtain ⟨s, rfl⟩ := exists_homologyMap_killedInclTo_eq R hx hc _ hd (j := d) m fun l hl ↦ by
    refine hbot.1 (Eq.trans ?_ (map_zero _).symm)
    rw [homologyMap_apply_apply (killedEndo_killedMap R hx hc ε l 0), hm]
    exact (T.range_bottomMap h0 hco le_rfl (T.bottomMap d w)).1 ⟨w, rfl⟩ l hl
  exact ⟨s, T.injective_bottomMap h0 hco le_rfl ((hb s).trans hm)⟩

include hc hreg hI ε in
/-- **The germs killed in a resolution resolve the killed germs.** -/
theorem quasiIso_killedMap (hM : IsStalkCoregular R a hx M) :
    QuasiIso (killedMap R (a := a) hx ε d) := by
  refine ⟨fun q ↦ ?_⟩
  rw [quasiIsoAt_iff_isIso_homologyMap, ConcreteCategory.isIso_iff_bijective]
  by_cases hq : q = 0
  · subst hq
    exact bijective_homologyMap_killedMap R hx hc hreg I hI ε hM
  · have hL : IsZero (((HomologicalComplex.single (SheafOfModules.{u} R)
        (ComplexShape.up ℤ) 0).obj M).X q) :=
      HomologicalComplex.isZero_single_obj_X _ _ _ _ hq
    refine ⟨fun s s' _ ↦ ?_, fun w ↦ ⟨0, ?_⟩⟩
    · rw [subsingleton_killedComplex_homology R hx _ hL s,
        subsingleton_killedComplex_homology R hx _ hL s']
    · rw [map_zero]
      exact ((stalkTower R a hc hreg hx I hI).homology_eq_zero_of_isCoregular
        (stalk_h0 R a hx I ε) (stalkTower_isCoregular R hx hc hreg I hI ε hM) le_rfl hq w).symm

variable {R} {R' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {T : RelativeBimodule (𝟙 X) R.obj R'.obj}

/-- If near every point the germs killed resolve each other, then `Hom(T, -)` preserves the
quasi-isomorphism. -/
theorem quasiIso_sheafHom_map_of_killedMap {K I : CochainComplex (SheafOfModules.{u} R) ℤ}
    (g : K ⟶ I)
    (h : ∀ x : X, ∃ (U : Opens X) (hx : x ∈ U) (e : T.carrier.obj (op U))
      (a : Fin d → R.obj.obj (op U)), IsPresentedBy T e a ∧
        QuasiIso (killedMap R (a := a) hx g d)) :
    QuasiIso ((T.sheafHom.mapHomologicalComplex _).map g) := by
  refine ⟨fun q ↦ ?_⟩
  rw [quasiIsoAt_iff_isIso_homologyMap]
  refine SheafOfModules.isIso_of_stalkAb _ fun x ↦ ?_
  obtain ⟨U, hx, e, a, hT, this⟩ := h x
  have : IsIso ((SheafOfModules.stalkAb R' x).map (HomologicalComplex.homologyMap
      ((T.sheafHom.mapHomologicalComplex _).map g) q) ≫ (hT.homologyStalkIso hx I q).hom) := by
    rw [hT.homologyStalkIso_natural hx _ g q]; infer_instance
  exact IsIso.of_isIso_comp_right _ (hT.homologyStalkIso hx I q).hom

/-- Whether a functor turns a map into a quasi-isomorphism does not depend on the name of the
shape. -/
theorem quasiIso_mapHomologicalComplex_of_heq {A B ι : Type*} [Category* A] [Category* B]
    [Preadditive A] [Preadditive B] [CategoryWithHomology B] (F : A ⥤ B) [F.PreservesZeroMorphisms]
    {c c' : ComplexShape ι} (e : c = c') {K L : HomologicalComplex A c}
    {K' L' : HomologicalComplex A c'} {g : K ⟶ L} {g' : K' ⟶ L'} (hK : HEq K K') (hL : HEq L L')
    (hg : HEq g g') (h : QuasiIso ((F.mapHomologicalComplex c).map g)) :
    QuasiIso ((F.mapHomologicalComplex c').map g') := by
  subst e
  obtain rfl := eq_of_heq hK
  obtain rfl := eq_of_heq hL
  obtain rfl := eq_of_heq hg
  exact h

include hI in
/-- **No higher homomorphisms.** If near every point `T` is presented by commuting sections, regular
on the right, each surjective on the germs of `M` killed by those before it, then `Hom(T, -)`
turns an injective resolution of `M` into a resolution of `Hom(T, M)`. -/
theorem quasiIso_sheafHom_map
    (h : ∀ x : X, ∃ (U : Opens X) (hx : x ∈ U) (e : T.carrier.obj (op U))
      (a : Fin d → R.obj.obj (op U)), IsPresentedBy T e a ∧ (∀ i i', Commute (a i) (a i')) ∧
        IsLocallyRightRegular R a ∧ IsStalkCoregular R a hx M) :
    QuasiIso ((T.sheafHom.mapHomologicalComplex (ComplexShape.up ℤ)).map ε) :=
  quasiIso_mapHomologicalComplex_of_heq T.sheafHom (by rfl) (by rfl) (by rfl) (by rfl) <|
    quasiIso_sheafHom_map_of_killedMap ε fun x ↦
      let ⟨U, hx, e, a, hT, hc, hreg, hM⟩ := h x
      ⟨U, hx, e, a, hT, quasiIso_killedMap R hx hc hreg I hI ε hM⟩

/-- Exactness passes along a quasi-isomorphism. -/
theorem exactAt_of_quasiIso {B ι : Type*} [Category* B] [Preadditive B] [CategoryWithHomology B]
    {c : ComplexShape ι} {K L : HomologicalComplex B c} {f : K ⟶ L} (hf : QuasiIso f) {q : ι}
    (hK : IsZero (K.X q)) : L.ExactAt q :=
  have := hf.quasiIsoAt q
  (exactAt_iff_of_quasiIsoAt f q).1 (HomologicalComplex.ExactAt.of_isZero hK)

include hI ε in
/-- Exactness off degree `0`. -/
theorem exactAt_sheafHom_of_coregular
    (h : ∀ x : X, ∃ (U : Opens X) (hx : x ∈ U) (e : T.carrier.obj (op U))
      (a : Fin d → R.obj.obj (op U)), IsPresentedBy T e a ∧ (∀ i i', Commute (a i) (a i')) ∧
        IsLocallyRightRegular R a ∧ IsStalkCoregular R a hx M)
    {q : ℤ} (hq : q ≠ 0) : ((T.sheafHom.mapHomologicalComplex _).obj I).ExactAt q :=
  exactAt_of_quasiIso
    (quasiIso_sheafHom_map_of_killedMap ε fun x ↦
      let ⟨U, hx, e, a, hT, hc, hreg, hM⟩ := h x
      ⟨U, hx, e, a, hT, quasiIso_killedMap R hx hc hreg I hI ε hM⟩)
    (T.sheafHom.map_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ _ hq))

end ClassicalLanglands.SixOperations.SheafRightQuotient

end
