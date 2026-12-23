import Canon.Lemmas.ClassicalLanglands.SixOperations.RelativeDeRhamHom
import Canon.Lemmas.ClassicalLanglands.SixOperations.RelativeDeRhamStalkMaps
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Homomorphisms out of a presented bimodule into an injective resolution

If a bimodule `T` over `X` is presented on `U` by a section with relations the commuting sections
`a`, the stalks at `x ∈ U` of the sheaf of homomorphisms from `T` into a sheaf `N` are the germs
of `N` killed by the `a`, naturally in `N`. So for an injective resolution `I` of `M` the complex
of sheaves `Hom(T, I)` has the stalks of the killed germs: its cohomology vanishes away from
degree `d` where the `a` are regular on `M_x`.

## Main results

* `SheafRightQuotient.IsPresentedBy.homStalkEquiv`: the stalks.
* `SheafRightQuotient.IsPresentedBy.homologyStalkIso`: the stalks of the cohomology.
* `SheafRightQuotient.exactAt_sheafHom`: exactness away from degree `d`.
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite

namespace ClassicalLanglands

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} (T : RelativeBimodule f S.obj R.obj)

instance : T.sheafHom.Additive where
  map_add {_ _ _ _} := SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun _ ↦
    ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ T.homSections_ext fun _ _ ↦ rfl

end ClassicalLanglands

namespace ClassicalLanglands.SixOperations.SheafRightQuotient

open RightQuotient

variable {X : TopCat.{u}} {R R' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {U : Opens X}
  {d : ℕ} {T : RelativeBimodule (𝟙 X) R.obj R'.obj} {e : T.carrier.obj (op U)}
  {a : Fin d → R.obj.obj (op U)} {x : X} (hx : x ∈ U) (N : SheafOfModules.{u} R)

variable (T e) in
/-- The germ of the value at `e` of a homomorphism. -/
def homEvalGerm : (SheafOfModules.stalkAb R' x).obj (T.sheafHom.obj N) ⟶
    (SheafOfModules.stalkAb R x).obj N :=
  colimit.desc ((OpenNhds.inclusion x).op ⋙ (T.sheafHom.obj N).val.presheaf)
    { pt := (SheafOfModules.stalkAb R x).obj N
      ι :=
        { app := fun W ↦ AddCommGrpCat.ofHom
            ((SheafOfModules.stalkGerm N (W.unop.1 ⊓ U) x ⟨W.unop.2, hx⟩).comp
              ((homEval T e N (inf_le_right : W.unop.1 ⊓ U ≤ U)).comp
                (T.homRestrict N.val (homOfLE inf_le_left))))
          naturality := fun W W' i ↦ AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun φ ↦ by
            have h : W'.unop.1 ⊓ U ≤ W.unop.1 ⊓ U :=
              inf_le_inf_right U ((OpenNhds.inclusion x).map i.unop).le
            let φ' : T.homSections N.val W.unop.1 := φ
            let Z : RelativeBimodule.Inside (𝟙 X) W.unop.1 := ⟨W.unop.1 ⊓ U, inf_le_left⟩
            let Z' : RelativeBimodule.Inside (𝟙 X) W.unop.1 :=
              ⟨W'.unop.1 ⊓ U, h.trans (inf_le_left : W.unop.1 ⊓ U ≤ W.unop.1)⟩
            change SheafOfModules.stalkGerm N (W'.unop.1 ⊓ U) x _
                (φ'.1 Z' (T.res (homOfLE (inf_le_right : W'.unop.1 ⊓ U ≤ U)) e)) =
              SheafOfModules.stalkGerm N (W.unop.1 ⊓ U) x _
                (φ'.1 Z (T.res (homOfLE (inf_le_right : W.unop.1 ⊓ U ≤ U)) e))
            have h' := φ'.2 Z Z' (homOfLE h) (T.res (homOfLE (inf_le_right : _ ≤ U)) e)
            rw [bimoduleRes_res] at h'
            exact (congrArg _ h').trans
              (TopCat.Presheaf.germ_res_apply N.val.presheaf (homOfLE h) x
                ⟨W'.unop.2, hx⟩ _) } }

theorem homEvalGerm_germ {W : Opens X} (hxW : x ∈ W)
    (φ : (T.sheafHom.obj N).val.obj (op W)) :
    homEvalGerm T e hx N (SheafOfModules.stalkGerm (T.sheafHom.obj N) W x hxW φ) =
      SheafOfModules.stalkGerm N (W ⊓ U) x ⟨hxW, hx⟩
        (homEval T e N inf_le_right (T.homRestrict N.val (homOfLE inf_le_left) φ)) :=
  ConcreteCategory.congr_hom
    (colimit.ι_desc (F := (OpenNhds.inclusion x).op ⋙ (T.sheafHom.obj N).val.presheaf) _
      (op (⟨W, hxW⟩ : OpenNhds x))) φ

variable (e) in
theorem homEvalGerm_natural {N' : SheafOfModules.{u} R} (g : N ⟶ N')
    (t : (SheafOfModules.stalkAb R' x).obj (T.sheafHom.obj N)) :
    homEvalGerm T e hx N' ((SheafOfModules.stalkAb R' x).map (T.sheafHom.map g) t) =
      (SheafOfModules.stalkAb R x).map g (homEvalGerm T e hx N t) := by
  obtain ⟨W, hxW, φ, rfl⟩ := SheafOfModules.exists_stalkGerm_eq t
  rw [SheafOfModules.stalkAb_map_stalkGerm, homEvalGerm_germ, homEvalGerm_germ]
  exact (SheafOfModules.stalkAb_map_stalkGerm g (W ⊓ U) x ⟨hxW, hx⟩ _).symm

section Homology

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [CategoryWithHomology C] [CategoryWithHomology D] (F : C ⥤ D) [F.Additive] [F.PreservesHomology]

/-- The image of the homology of a complex is the homology of a complex isomorphic to the image. -/
def mapHomologyIsoOfIso {K : CochainComplex C ℤ} {L : CochainComplex D ℤ}
    (e : (F.mapHomologicalComplex _).obj K ≅ L) (q : ℤ) : F.obj (K.homology q) ≅ L.homology q :=
  ((K.sc q).mapHomologyIso F).symm ≪≫ (HomologicalComplex.homologyFunctor _ _ q).mapIso e

/-- The isomorphism is natural in the complexes. -/
lemma map_homologyMap_comp_mapHomologyIsoOfIso {K K' : CochainComplex C ℤ} (g : K ⟶ K')
    {L L' : CochainComplex D ℤ} (e : (F.mapHomologicalComplex _).obj K ≅ L)
    (e' : (F.mapHomologicalComplex _).obj K' ≅ L') (g' : L ⟶ L')
    (h : (F.mapHomologicalComplex _).map g ≫ e'.hom = e.hom ≫ g') (q : ℤ) :
    F.map (HomologicalComplex.homologyMap g q) ≫ (mapHomologyIsoOfIso F e' q).hom =
      (mapHomologyIsoOfIso F e q).hom ≫ HomologicalComplex.homologyMap g' q := by
  have n := ShortComplex.mapHomologyIso_inv_naturality
    ((HomologicalComplex.shortComplexFunctor _ _ q).map g) F
  refine Eq.trans ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ HomologicalComplex.homologyMap e'.hom q) n)) ?_
  exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    ((HomologicalComplex.homologyMap_comp _ _ q).symm.trans
      ((congrArg (HomologicalComplex.homologyMap · q) h).trans
        (HomologicalComplex.homologyMap_comp _ _ q))))).trans (Category.assoc _ _ _).symm

end Homology

namespace IsPresentedBy

variable (hT : IsPresentedBy T e a)
include hT

theorem homEvalGerm_mem (t : (SheafOfModules.stalkAb R' x).obj (T.sheafHom.obj N)) :
    homEvalGerm T e hx N t ∈ killedStalk R a hx N d := by
  obtain ⟨W, hxW, φ, rfl⟩ := SheafOfModules.exists_stalkGerm_eq t
  rw [homEvalGerm_germ]
  exact (mem_killedStalk_iff_exists_section R a hx N _).2 ⟨W ⊓ U, inf_le_right, ⟨hxW, hx⟩,
    homEval T e N inf_le_right (T.homRestrict N.val (homOfLE inf_le_left) φ),
    fun l _ ↦ (mem_killedSections N _).1 (hT.homEval_mem N _ _) l, rfl⟩

theorem injective_homEvalGerm : Function.Injective (homEvalGerm T e hx N) := by
  refine (injective_iff_map_eq_zero _).2 fun t ht ↦ ?_
  obtain ⟨W, hxW, φ, rfl⟩ := SheafOfModules.exists_stalkGerm_eq t
  rw [homEvalGerm_germ] at ht
  have hxWU : x ∈ W ⊓ U := ⟨hxW, hx⟩
  obtain ⟨V, hxV, i, j, h⟩ := TopCat.Presheaf.germ_eq N.val.presheaf x hxWU hxWU
    (homEval T e N inf_le_right (T.homRestrict N.val (homOfLE inf_le_left) φ)) 0
    (ht.trans (map_zero _).symm)
  rw [map_zero] at h
  have hVW : V ≤ W := i.le.trans inf_le_left
  have hVU : V ≤ U := i.le.trans inf_le_right
  have h0 : T.homRestrict N.val (homOfLE hVW) φ = 0 := by
    refine hT.injective_homEval N hVU (Eq.trans ?_ (map_zero _).symm)
    refine Eq.trans ?_ h
    let φ' : T.homSections N.val W := φ
    let Z : RelativeBimodule.Inside (𝟙 X) W := ⟨W ⊓ U, inf_le_left⟩
    let Z' : RelativeBimodule.Inside (𝟙 X) W := ⟨V, hVW⟩
    change φ'.1 Z' (T.res (homOfLE hVU) e) =
      N.val.map i.op (φ'.1 Z (T.res (homOfLE (inf_le_right : W ⊓ U ≤ U)) e))
    refine Eq.trans ?_ (φ'.2 Z Z' i (T.res (homOfLE (inf_le_right : W ⊓ U ≤ U)) e))
    exact congrArg (φ'.1 Z') (T.res_comp _ i e)
  refine (TopCat.Presheaf.germ_res_apply (T.sheafHom.obj N).val.presheaf (homOfLE hVW) x hxV
    φ).symm.trans ?_
  exact (congrArg _ h0).trans (map_zero _)

theorem exists_homEvalGerm_eq {t : (SheafOfModules.stalkAb R x).obj N}
    (ht : t ∈ killedStalk R a hx N d) : ∃ t', homEvalGerm T e hx N t' = t := by
  obtain ⟨W, hW, hxW, s, hs, rfl⟩ := (mem_killedStalk_iff_exists_section R a hx N t).1 ht
  obtain ⟨φ, hφ⟩ :=
    hT.exists_homEval_eq N hW ((mem_killedSections N hW).2 fun l ↦ hs l l.2)
  refine ⟨SheafOfModules.stalkGerm (T.sheafHom.obj N) W x hxW φ, ?_⟩
  refine (homEvalGerm_germ hx N hxW φ).trans ?_
  rw [← hφ]
  let Z : RelativeBimodule.Inside (𝟙 X) W := ⟨W, le_rfl⟩
  let Z' : RelativeBimodule.Inside (𝟙 X) W := ⟨W ⊓ U, inf_le_left⟩
  change SheafOfModules.stalkGerm N (W ⊓ U) x _
      (φ.1 Z' (T.res (homOfLE (inf_le_right : W ⊓ U ≤ U)) e)) = _
  have h := φ.2 Z Z' (homOfLE inf_le_left) (T.res (homOfLE hW) e)
  rw [bimoduleRes_res] at h
  exact (congrArg _ h).trans (TopCat.Presheaf.germ_res_apply N.val.presheaf
    (homOfLE (inf_le_left : W ⊓ U ≤ W)) x ⟨hxW, hx⟩ _)

/-- The stalk of `Hom(T, N)` at a point of `U`: the germs killed by the sections. -/
def homStalkEquiv :
    (SheafOfModules.stalkAb R' x).obj (T.sheafHom.obj N) ≃+ killedStalk R a hx N d :=
  AddEquiv.ofBijective ((homEvalGerm T e hx N).hom.codRestrict _ (hT.homEvalGerm_mem hx N))
    ⟨fun _ _ h ↦ hT.injective_homEvalGerm hx N (congrArg Subtype.val h),
      fun s ↦ ⟨(hT.exists_homEvalGerm_eq hx N s.2).choose,
        Subtype.ext (hT.exists_homEvalGerm_eq hx N s.2).choose_spec⟩⟩

/-- The stalk of `Hom(T, N)` as an isomorphism. -/
def homStalkIso : (SheafOfModules.stalkAb R' x).obj (T.sheafHom.obj N) ≅
    AddCommGrpCat.of (killedStalk R a hx N d) :=
  (hT.homStalkEquiv hx N).toAddCommGrpIso

variable (I : CochainComplex (SheafOfModules.{u} R) ℤ)

/-- The stalk of the complex `Hom(T, I)`: the complex of killed germs. -/
def homStalkComplexIso :
    ((SheafOfModules.stalkAb R' x).mapHomologicalComplex _).obj
        ((T.sheafHom.mapHomologicalComplex _).obj I) ≅ killedComplex R a hx I d :=
  HomologicalComplex.Hom.isoOfComponents (fun q ↦ hT.homStalkIso hx (I.X q)) fun q q' _ ↦ by
    ext t
    exact Subtype.ext (homEvalGerm_natural e hx (I.X q) (I.d q q') t).symm

/-- The identification is natural in the complex. -/
theorem homStalkComplexIso_natural {I' : CochainComplex (SheafOfModules.{u} R) ℤ} (g : I ⟶ I') :
    ((SheafOfModules.stalkAb R' x).mapHomologicalComplex _).map
        ((T.sheafHom.mapHomologicalComplex _).map g) ≫ (hT.homStalkComplexIso hx I').hom =
      (hT.homStalkComplexIso hx I).hom ≫ killedMap R hx g d :=
  HomologicalComplex.hom_ext _ _ fun i ↦ AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun t ↦
    Subtype.ext (homEvalGerm_natural e hx (I.X i) (g.f i) t)

/-- The stalk of the cohomology of `Hom(T, I)`. -/
def homologyStalkIso (q : ℤ) :
    (SheafOfModules.stalkAb R' x).obj
        (((T.sheafHom.mapHomologicalComplex _).obj I).homology q) ≅
      (killedComplex R a hx I d).homology q :=
  mapHomologyIsoOfIso (SheafOfModules.stalkAb R' x) (hT.homStalkComplexIso hx I) q

/-- The identification of the cohomology is natural in the complex. -/
theorem homologyStalkIso_natural {I' : CochainComplex (SheafOfModules.{u} R) ℤ} (g : I ⟶ I')
    (q : ℤ) :
    (SheafOfModules.stalkAb R' x).map
        (HomologicalComplex.homologyMap ((T.sheafHom.mapHomologicalComplex _).map g) q) ≫
      (hT.homologyStalkIso hx I' q).hom =
    (hT.homologyStalkIso hx I q).hom ≫ HomologicalComplex.homologyMap (killedMap R hx g d) q :=
  map_homologyMap_comp_mapHomologyIsoOfIso (SheafOfModules.stalkAb R' x)
    ((T.sheafHom.mapHomologicalComplex _).map g)
    (hT.homStalkComplexIso hx I) (hT.homStalkComplexIso hx I') (killedMap R hx g d)
    (hT.homStalkComplexIso_natural hx I g) q

end IsPresentedBy

variable {M : SheafOfModules.{u} R}
  {I : CochainComplex (SheafOfModules.{u} R) ℤ} (hI : ∀ q, Injective (I.X q))
  (ε : (HomologicalComplex.single (SheafOfModules.{u} R) (ComplexShape.up ℤ) 0).obj M ⟶ I)
  [QuasiIso ε]

include hI ε in
/-- **Exactness away from degree `d`.** If near every point `T` is presented by commuting sections
that are regular on the right and on the germs of `M`, then `Hom(T, I)` is exact off `d`. -/
theorem exactAt_sheafHom
    (h : ∀ x : X, ∃ (U : Opens X) (hx : x ∈ U) (e : T.carrier.obj (op U))
      (a : Fin d → R.obj.obj (op U)), IsPresentedBy T e a ∧ (∀ i i', Commute (a i) (a i')) ∧
        IsLocallyRightRegular R a ∧ IsStalkRegular R a hx M)
    {q : ℤ} (hq : q ≠ d) : ((T.sheafHom.mapHomologicalComplex _).obj I).ExactAt q := by
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  refine SheafOfModules.isZero_of_stalkAb _ fun x ↦ ?_
  obtain ⟨U, hx, e, a, hT, hc, hreg, hM⟩ := h x
  refine IsZero.of_iso ?_ (hT.homologyStalkIso hx I q)
  rw [IsZero.iff_id_eq_zero]
  ext s
  exact killedComplex_homology_eq_zero R a hc hreg hx I ε hI hM hq s

end ClassicalLanglands.SixOperations.SheafRightQuotient

end
