import Canon.Lemmas.Algebra.Homology.AcyclicAmplitude
import Canon.Lemmas.Algebra.Homology.DerivedCategory.KInjectiveDerivedExact
import Canon.Lemmas.ClassicalLanglands.SixOperations.Biduality.SupportedQuasiIso
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedDualAction
import Canon.Lemmas.ClassicalLanglands.SixOperations.LiftHomology
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenRestriction
import Mathlib.Algebra.Homology.DerivedCategory.KInjective

/-!
# Identifying the cohomology of a lift with its second action

Let `L` lift a local functor `Θ` to modules with two actions and let `G` be another local functor.
A natural comparison, over an open `D`, of `G` with the `j`-th derived functor of `Θ` placed in
degree `a` identifies over `D` a lift `M` of `G W` with the `j`-th cohomology of `L I`, for a
K-injective `I` and a map from `W` into its degree `a` which the comparison inverts. The
identification commutes with the second action: both actions are given by endomorphisms of the
extensions from opens, with which natural maps commute.

## Main results

* `ClassicalLanglands.IsTensorPair.exists_iso_restrict_homology`
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite Limits SheafOfModules

universe w w' u

namespace HomologicalComplex

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [HasZeroMorphisms A]
  [HasZeroMorphisms B] [HasZeroMorphisms C] [CategoryWithHomology A] [CategoryWithHomology B]
  (F : A ⥤ B) [F.PreservesZeroMorphisms] [F.PreservesHomology] (T : B ⥤ C)
  [T.PreservesZeroMorphisms] [T.PreservesHomology]
  {ι : Type*} {c : ComplexShape ι} (i : ι)

/-- The image of a map in homology is the map in homology of the image. -/
private theorem map_homologyMap_eq {S S' : ShortComplex B} (g : S ⟶ S') :
    T.map (ShortComplex.homologyMap g) = (S.mapHomologyIso T).inv ≫
      ShortComplex.homologyMap (T.mapShortComplex.map g) ≫ (S'.mapHomologyIso T).hom :=
  (Iso.inv_hom_id_assoc _ _).symm.trans (congrArg ((S.mapHomologyIso T).inv ≫ ·)
    (ShortComplex.mapHomologyIso_hom_naturality g T).symm)

/-- An exact functor takes the map in homology to an isomorphism if it does so on the terms. -/
private theorem isIso_map_homologyMap {K K' : HomologicalComplex B c} (g : K ⟶ K')
    (h : ∀ n, IsIso (T.map (g.f n))) : IsIso (T.map (homologyMap g i)) := by
  let g' := (shortComplexFunctor _ _ i).map g
  have : IsIso (T.mapShortComplex.map g').τ₁ := h _
  have : IsIso (T.mapShortComplex.map g').τ₂ := h _
  have : IsIso (T.mapShortComplex.map g').τ₃ := h _
  have : IsIso (T.mapShortComplex.map g') := ShortComplex.isIso_of_isIso _
  have : IsIso (ShortComplex.homologyMap (T.mapShortComplex.map g')) := inferInstance
  refine (congrArg IsIso (map_homologyMap_eq T g')).mpr ?_
  exact IsIso.comp_isIso' (Iso.isIso_inv _) (IsIso.comp_isIso' this (Iso.isIso_hom _))

/-- A natural endomorphism that agrees with a map on the terms agrees with it in homology. -/
private theorem app_homology_comp [(F ⋙ T).PreservesHomology] (σ : F ⋙ T ⟶ F ⋙ T)
    (K : HomologicalComplex A c) {K' : HomologicalComplex B c}
    (m : (F.mapHomologicalComplex c).obj K ⟶ K') (g : K' ⟶ K')
    (h : ∀ n, σ.app (K.X n) ≫ T.map (m.f n) = T.map (m.f n) ≫ T.map (g.f n)) :
    σ.app (K.homology i) ≫ T.map (((K.sc i).mapHomologyIso F).inv ≫ homologyMap m i) =
      T.map (((K.sc i).mapHomologyIso F).inv ≫ homologyMap m i) ≫ T.map (homologyMap g i) := by
  let S := K.sc i
  let S' := K'.sc i
  let m' : S.map F ⟶ S' := (shortComplexFunctor _ _ i).map m
  let g' : S' ⟶ S' := (shortComplexFunctor _ _ i).map g
  have hS : S.mapNatTrans σ ≫ T.mapShortComplex.map m' =
      T.mapShortComplex.map m' ≫ T.mapShortComplex.map g' := by
    ext1 <;> exact h _
  have hcomp : (S.mapHomologyIso (F ⋙ T)).inv =
      T.map (S.mapHomologyIso F).inv ≫ ((S.map F).mapHomologyIso T).inv := by
    refine (cancel_mono (S.mapHomologyIso (F ⋙ T)).hom).1 ((Iso.inv_hom_id _).trans ?_)
    refine Eq.trans ?_ (congrArg ((T.map (S.mapHomologyIso F).inv ≫
      ((S.map F).mapHomologyIso T).inv) ≫ ·) (ShortComplex.mapHomologyIso_comp S F T).symm)
    exact (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc _ _))).trans
      ((T.map_comp _ _).symm.trans ((congrArg T.map (Iso.inv_hom_id _)).trans (T.map_id _)))).symm
  have hσ : σ.app S.homology ≫ (S.mapHomologyIso (F ⋙ T)).inv =
      (S.mapHomologyIso (F ⋙ T)).inv ≫ ShortComplex.homologyMap (S.mapNatTrans σ) :=
    (Iso.comp_inv_eq _).2 ((NatTrans.app_homology σ S).trans (Category.assoc _ _ _).symm)
  have aux : ∀ {A₀ A₁ A₂ A₃ A₄ : C} (r : A₀ ⟶ A₀) (a : A₀ ⟶ A₁) (b : A₁ ⟶ A₂)
      (p : A₂ ⟶ A₃) (r' : A₂ ⟶ A₂) (q : A₃ ⟶ A₃) (e : A₃ ≅ A₄),
      r ≫ a ≫ b = (a ≫ b) ≫ r' → r' ≫ p = p ≫ q →
        r ≫ a ≫ b ≫ p ≫ e.hom = (a ≫ b ≫ p ≫ e.hom) ≫ e.inv ≫ q ≫ e.hom :=
    fun r a b p r' q e hr hq => by
      simp only [Category.assoc, Iso.hom_inv_id_assoc] at hr ⊢
      rw [reassoc_of% hr, reassoc_of% hq]
  refine (congrArg (σ.app _ ≫ ·) ((T.map_comp _ _).trans
    (congrArg (_ ≫ ·) (map_homologyMap_eq T m')))).trans (Eq.trans ?_ (congrArg₂ (· ≫ ·)
      ((T.map_comp _ _).trans (congrArg (_ ≫ ·) (map_homologyMap_eq T m')))
      (map_homologyMap_eq T g')).symm)
  exact aux _ _ _ _ _ _ (S'.mapHomologyIso T)
    ((congrArg (σ.app _ ≫ ·) hcomp.symm).trans (hσ.trans (congrArg (· ≫ _) hcomp)))
    ((ShortComplex.homologyMap_comp _ _).symm.trans ((congrArg (fun φ =>
      ShortComplex.homologyMap φ) hS).trans (ShortComplex.homologyMap_comp
        (T.mapShortComplex.map m') (T.mapShortComplex.map g'))))

end HomologicalComplex

/-- A map out of a complex in one degree followed by a map of complexes. -/
theorem HomologicalComplex.mkHomFromSingle_comp {C : Type*} [Category C] [HasZeroMorphisms C]
    [HasZeroObject C] {ι : Type*} [DecidableEq ι] {c : ComplexShape ι}
    {K L : HomologicalComplex C c} {i : ι} {A B : C} (v : A ⟶ K.X i)
    (hv : ∀ k, c.Rel i k → v ≫ K.d i k = 0) (u : K ⟶ L) (f : A ⟶ B) (v' : B ⟶ L.X i)
    (hv' : ∀ k, c.Rel i k → v' ≫ L.d i k = 0) (h : v ≫ u.f i = f ≫ v') :
    HomologicalComplex.mkHomFromSingle v hv ≫ u = (HomologicalComplex.single C c
        i).map f ≫ HomologicalComplex.mkHomFromSingle v' hv' :=
  HomologicalComplex.from_single_hom_ext (by
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, HomologicalComplex.mkHomFromSingle_f,
        HomologicalComplex.mkHomFromSingle_f, HomologicalComplex.single_map_f_self, Category.assoc,
        h]
    simp)

namespace ClassicalLanglands.IsTensorPair

section Lift

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {C' : Type u} [Category.{u} C'] {J' : GrothendieckTopology C'}
  [HasSheafify J' AddCommGrpCat.{u}] [J'.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {R E : Sheaf J RingCat.{u}} {A E' : Sheaf J' RingCat.{u}} {B : Type*} [Category* B]
  {ρ : SheafOfModules.{u} E ⥤ SheafOfModules.{u} R} [ρ.Additive]
  {ρ' : SheafOfModules.{u} E' ⥤ SheafOfModules.{u} A} [ρ'.Additive]
  {L : SheafOfModules.{u} E ⥤ SheafOfModules.{u} E'} [L.Additive]
  {Θ : SheafOfModules.{u} R ⥤ SheafOfModules.{u} A} [Θ.Additive]
  (eL : L ⋙ ρ' ≅ ρ ⋙ Θ) (I : CochainComplex (SheafOfModules.{u} E) ℤ)

/-- The cohomology of the lift of a complex, for the first action. -/
private def homologyIso (hρ' : ρ'.PreservesHomology) (j : ℤ) :
    ρ'.obj (((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj I).homology j) ≅
      ((Θ.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((ρ.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)).homology j :=
  ((((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj I).sc j).mapHomologyIso ρ').symm ≪≫
    (HomologicalComplex.homologyFunctor _ _ j).mapIso
      ((NatIso.mapHomologicalComplex eL (ComplexShape.up ℤ)).app I)

variable [HasDerivedCategory.{w} (SheafOfModules.{u} R)]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} A)]
  [(DerivedCategory.Qh (C := SheafOfModules.{u} R)).IsLeftAdjoint]

variable (Θ) in
/-- The comparison of cohomology with the derived functor on cohomology. -/
private def toDerived (j : ℤ) :
    Θ.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) j ⟶
      DerivedCategory.Q ⋙ DerivedCategory.kInjectiveDerived Θ ⋙
        DerivedCategory.homologyFunctor _ j :=
  Functor.whiskerLeft _ (DerivedCategory.homologyFunctorFactors _ j).inv ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (DerivedCategory.toKInjectiveDerived Θ)
      (DerivedCategory.homologyFunctor _ j) ≫ (Functor.associator _ _ _).hom

/-- It is invertible at K-injective complexes. -/
private theorem isIso_toDerived_app (K : CochainComplex (SheafOfModules.{u} R) ℤ)
    [K.IsKInjective] (j : ℤ) : IsIso ((toDerived Θ j).app K) := by
  have := DerivedCategory.isIso_toKInjectiveDerived_app_of_isKInjective Θ K
  unfold toDerived
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.associator_inv_app,
    Functor.whiskerRight_app, Functor.associator_hom_app]
  infer_instance

variable {G : SheafOfModules.{u} R ⥤ SheafOfModules.{u} A} {T : SheafOfModules.{u} A ⥤ B}
  {M : SheafOfModules.{u} E'} {W : SheafOfModules.{u} E} (eM : ρ'.obj M ≅ G.obj (ρ.obj W))
  {a j : ℤ}
  (ν : G ⋙ T ≅ DerivedCategory.singleFunctor (SheafOfModules.{u} R) a ⋙
    DerivedCategory.kInjectiveDerived Θ ⋙ DerivedCategory.homologyFunctor _ j ⋙ T)
  (hI : CochainComplex.IsKInjective ((ρ.mapHomologicalComplex (ComplexShape.up ℤ)).obj I))
  (j₀ : W ⟶ I.X a) (hj₀ : ∀ b, a + 1 = b → j₀ ≫ I.d a b = 0)

variable (ρ) in
/-- The map of complexes given by a map into one degree, for the first action. -/
private def singleMap :
    (HomologicalComplex.single _ (ComplexShape.up ℤ) a).obj (ρ.obj W) ⟶
      (ρ.mapHomologicalComplex (ComplexShape.up ℤ)).obj I :=
  HomologicalComplex.mkHomFromSingle (ρ.map j₀) fun b hb => by
    exact (ρ.map_comp _ _).symm.trans ((congrArg _ (hj₀ b hb)).trans (Functor.map_zero _ _ _))

private theorem map_comp₅ {C : Type*} [Category C] {C' : Type*} [Category C'] (N : C ⥤ C')
    {M G G' S S' H K L : C} {a : M ⟶ G} {b : N.obj G ⟶ N.obj S} {c : S ⟶ H} {d : H ⟶ K}
    {v : K ⟶ L} {a' : G ⟶ G'} {b' : N.obj G' ⟶ N.obj S'} {w : S ⟶ S'} {m : S' ⟶ L}
    (h₁ : c ≫ d ≫ v = w ≫ m) (h₂ : N.map a' ≫ b' = b ≫ N.map w) :
    (N.map a ≫ b ≫ N.map c ≫ N.map d) ≫ N.map v = N.map (a ≫ a') ≫ b' ≫ N.map m := by
  simp only [Functor.map_comp, Category.assoc, reassoc_of% h₂]
  simp only [← Functor.map_comp, h₁]

include ν hI in
/-- **The identification over an open of a value with the cohomology of a lift**, and the maps
which detect natural endomorphisms on it. -/
private theorem exists_iso_of_lift (hρ' : ρ'.PreservesHomology)
    (hg : IsIso (T.map ((DerivedCategory.homologyFunctor _ j).map
      ((DerivedCategory.kInjectiveDerived Θ).map
        (DerivedCategory.Q.map (singleMap ρ I j₀ hj₀)))))) :
    ∃ χ : T.obj (ρ'.obj M) ≅
        T.obj (ρ'.obj (((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj I).homology j)),
      ∀ (Ex : SheafOfModules.{u} R ⥤ SheafOfModules.{u} R) [Ex.Additive] (u : 𝟭 _ ⟶ Ex)
        (ε : ρ ⋙ Ex ⟶ ρ ⋙ Ex) (_ : CochainComplex.IsKInjective
          ((Ex.mapHomologicalComplex (ComplexShape.up ℤ)).obj
            ((ρ.mapHomologicalComplex (ComplexShape.up ℤ)).obj I))),
        ∃ (Z : SheafOfModules.{u} A)
          (v : ρ'.obj (((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj I).homology j) ⟶ Z)
          (e : Z ⟶ Z) (m : T.obj (G.obj (Ex.obj (ρ.obj W))) ⟶ T.obj Z),
          χ.hom ≫ T.map v = T.map (eM.hom ≫ G.map (u.app (ρ.obj W))) ≫ m ∧
          T.map (G.map (ε.app W)) ≫ m = m ≫ T.map e ∧
          ∀ (S : SheafOfModules.{u} A ⥤ AddCommGrpCat.{u}) [S.Additive] (_ : S.PreservesHomology),
            ((∀ N, IsIso (S.map (Θ.map (u.app (ρ.obj N))))) → IsIso (S.map v)) ∧
            ∀ σ : ρ' ⋙ S ⟶ ρ' ⋙ S, (∀ N, σ.app (L.obj N) ≫
                S.map (eL.hom.app N ≫ Θ.map (u.app (ρ.obj N))) =
                  S.map (eL.hom.app N ≫ Θ.map (u.app (ρ.obj N))) ≫ S.map (Θ.map (ε.app N))) →
              σ.app (((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj I).homology j) ≫ S.map v =
                S.map v ≫ S.map e := by
  let single := HomologicalComplex.single (SheafOfModules.{u} R) (ComplexShape.up ℤ) a
  let ρI := (ρ.mapHomologicalComplex (ComplexShape.up ℤ)).obj I
  let F := DerivedCategory.Q ⋙ DerivedCategory.kInjectiveDerived Θ ⋙
    DerivedCategory.homologyFunctor _ j
  let ζ := toDerived Θ j
  let g := singleMap ρ I j₀ hj₀
  have hg' : IsIso (T.map (F.map g)) := hg
  have : IsIso (ζ.app ρI) := isIso_toDerived_app ρI j
  let e₀ := homologyIso eL I hρ' j
  refine ⟨T.mapIso eM ≪≫ ν.app (ρ.obj W) ≪≫ @asIso _ _ _ _ _ hg' ≪≫
      T.mapIso ((asIso (ζ.app ρI)).symm ≪≫ e₀.symm), fun Ex _ u ε hEx => ?_⟩
  let ρIV := (Ex.mapHomologicalComplex (ComplexShape.up ℤ)).obj ρI
  have : IsIso (ζ.app ρIV) := isIso_toDerived_app ρIV j
  let uK : ρI ⟶ ρIV :=
    { f := fun n => u.app (ρ.obj (I.X n))
      comm' := fun n m _ => (u.naturality (ρ.map (I.d n m))).symm }
  let εK : ρIV ⟶ ρIV :=
    { f := fun n => ε.app (I.X n)
      comm' := fun n m _ => (ε.naturality (I.d n m)).symm }
  let gV : single.obj (Ex.obj (ρ.obj W)) ⟶ ρIV :=
    HomologicalComplex.mkHomFromSingle (Ex.map (ρ.map j₀)) fun b hb => by
      refine (Ex.map_comp _ _).symm.trans ((congrArg Ex.map ?_).trans (Functor.map_zero _ _ _))
      exact (ρ.map_comp _ _).symm.trans ((congrArg ρ.map (hj₀ b hb)).trans (Functor.map_zero _ _ _))
  have hgu : g ≫ uK = single.map (u.app (ρ.obj W)) ≫ gV :=
    HomologicalComplex.mkHomFromSingle_comp _ _ uK _ _ _ (u.naturality (ρ.map j₀))
  have hge : gV ≫ εK = single.map (ε.app W) ≫ gV :=
    HomologicalComplex.mkHomFromSingle_comp _ _ εK _ _ _ (ε.naturality j₀)
  let m := F.map gV ≫ inv (ζ.app ρIV)
  let uH := HomologicalComplex.homologyMap ((Θ.mapHomologicalComplex _).map uK) j
  let εH := HomologicalComplex.homologyMap ((Θ.mapHomologicalComplex _).map εK) j
  have hm : m ≫ εH = F.map (single.map (ε.app W)) ≫ m := by
    have e : inv (ζ.app ρIV) ≫ εH = F.map εK ≫ inv (ζ.app ρIV) :=
      (IsIso.inv_comp_eq _).2 ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (ζ.naturality εK).symm).trans ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (IsIso.hom_inv_id _)).trans (Category.comp_id _))))).symm
    refine (Category.assoc _ _ _).trans ((whisker_eq _ e).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((eq_whisker ((F.map_comp _ _).symm.trans
      ((congrArg F.map hge).trans (F.map_comp _ _))) _).trans (Category.assoc _ _ _))
  have h₅ : F.map g ≫ inv (ζ.app ρI) ≫ uH = F.map (single.map (u.app (ρ.obj W))) ≫ m := by
    have e : inv (ζ.app ρI) ≫ uH = F.map uK ≫ inv (ζ.app ρIV) :=
      (IsIso.inv_comp_eq _).2 ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (ζ.naturality uK).symm).trans ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (IsIso.hom_inv_id _)).trans (Category.comp_id _))))).symm
    exact (whisker_eq _ e).trans ((Category.assoc _ _ _).symm.trans
      ((eq_whisker ((F.map_comp _ _).symm.trans ((congrArg F.map hgu).trans (F.map_comp _ _)))
        _).trans (Category.assoc _ _ _)))
  refine ⟨_, e₀.hom ≫ uH, εH, ν.hom.app (Ex.obj (ρ.obj W)) ≫ T.map m, ?_, ?_, fun S _ _ =>
    ⟨fun hS => ?_, fun σ hσ => ?_⟩⟩
  · refine map_comp₅ T ?_ (ν.hom.naturality (u.app (ρ.obj W)))
    exact (whisker_eq _ ((Category.assoc _ _ _).trans
      (whisker_eq _ (Iso.inv_hom_id_assoc e₀ uH)))).trans h₅
  · refine (Category.assoc _ _ _).symm.trans ((eq_whisker (ν.hom.naturality (ε.app W)) _).trans ?_)
    refine (Category.assoc _ _ _).trans ((whisker_eq _ ?_).trans (Category.assoc _ _ _).symm)
    exact (T.map_comp _ _).symm.trans ((congrArg T.map hm.symm).trans (T.map_comp _ _))
  · exact (congrArg IsIso (S.map_comp _ _)).mpr (IsIso.comp_isIso' (Functor.map_isIso _ _)
      (HomologicalComplex.isIso_map_homologyMap S j ((Θ.mapHomologicalComplex _).map uK)
        fun n => hS _))
  · have : (ρ' ⋙ S).PreservesHomology :=
      Functor.preservesHomology_of_map_exact _ fun c hc => (hc.map ρ').map S
    let ιI := (NatIso.mapHomologicalComplex eL (ComplexShape.up ℤ)).app I
    have key := HomologicalComplex.app_homology_comp ρ' S j σ
      ((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)
      (ιI.hom ≫ (Θ.mapHomologicalComplex _).map uK) ((Θ.mapHomologicalComplex _).map εK)
        fun n => hσ _
    have hv : e₀.hom ≫ uH = _ ≫ HomologicalComplex.homologyMap
        (ιI.hom ≫ (Θ.mapHomologicalComplex _).map uK) j := (Category.assoc _ _ _).trans
      (whisker_eq _ (HomologicalComplex.homologyMap_comp ιI.hom
        ((Θ.mapHomologicalComplex _).map uK) j).symm)
    exact (congrArg (fun φ => σ.app _ ≫ S.map φ) hv).trans
      (key.trans (congrArg (fun φ => S.map φ ≫ S.map _) hv).symm)

end Lift

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {A P' E' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {φ' : A ⟶ E'} {π' : P' ⟶ E'}
  (hcomm : ∀ (W : Opens X) (a : A.obj.obj (op W)) (p : P'.obj.obj (op W)),
    φ'.hom.app (op W) a * π'.hom.app (op W) p = π'.hom.app (op W) p * φ'.hom.app (op W) a)
  (τ : ∀ {U : Opens X} {V : Opens Y}, U ≤ (Opens.map f).obj V →
    R.obj.obj (op V) → P'.obj.obj (op U))
  (hτ : ∀ {U U' : Opens X} {V : Opens Y} (hU : U ≤ (Opens.map f).obj V) (i : U' ≤ U)
    (p : R.obj.obj (op V)), P'.obj.map (homOfLE i).op (τ hU p) = τ (i.trans hU) p)
  (hτgen : ∀ {U : Opens X} (s : P'.obj.obj (op U)) (x : X), x ∈ U →
    ∃ (U' : Opens X) (i : U' ≤ U) (V : Opens Y) (hU' : U' ≤ (Opens.map f).obj V)
      (p : R.obj.obj (op V)), x ∈ U' ∧ P'.obj.map (homOfLE i).op s = τ hU' p)
  {K : Type u} [CommRing K] {cR : ∀ U : Opens Y, K →+* R.obj.obj (op U)}
  {Q : (Opens Y)ᵒᵖ ⥤ RingCat.{u}} {E : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {φ₀ π₀ : R.obj ⟶ Q} {toE : Q ⟶ E.obj} {φ π : R ⟶ E}
  (h : IsTensorPair cR cR φ₀ π₀) (hφ : φ.hom = φ₀ ≫ toE) (hπ : π.hom = π₀ ≫ toE)
  {L : SheafOfModules.{u} E ⥤ SheafOfModules.{u} E'} [L.Additive]
  {Θ : SheafOfModules.{u} R ⥤ SheafOfModules.{u} A} [Θ.Additive] (hΘ : IsLocalAlong f Θ)
  (eL : L ⋙ SheafOfModules.restrictScalars φ' ≅ SheafOfModules.restrictScalars φ ⋙ Θ)
  (heL : ∀ (N : SheafOfModules.{u} E) {U : Opens X} {V : Opens Y}
    (hU : U ≤ (Opens.map f).obj V) (p : R.obj.obj (op V)) (x : (L.obj N).val.obj (op U)),
    (eL.hom.app N).val.app (op U) (π'.hom.app (op U) (τ hU p) • x) =
      (h.moduleAction hφ hπ N).mapEnd hΘ hU p ((eL.hom.app N).val.app (op U) x))
  (I : CochainComplex (SheafOfModules.{u} E) ℤ)

/-- The cohomology of the lift, seen for the first action. -/
def firstHomologyIso (j : ℤ) :
    (SheafOfModules.restrictScalars φ').obj
        (((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj I).homology j) ≅
      ((Θ.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((SheafOfModules.restrictScalars φ).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj I)).homology j :=
  homologyIso eL I (preservesHomology_restrictScalars φ') j

omit [L.Additive] [Θ.Additive] in
include hτ heL in
/-- The germ of a section of the second ring and its endomorphism of the extension from `V`. -/
private theorem secondSMulStalk_comp_extend {U : Opens X} {V : Opens Y}
    (hU : U ≤ (Opens.map f).obj V) (p : R.obj.obj (op V)) {x : X} (hx : x ∈ U)
    (N : SheafOfModules.{u} E) :
    (secondSMulStalk (φ' := φ') (π' := π') (τ hU p) hx).app (L.obj N) ≫
        (stalkAb A x).map (eL.hom.app N ≫
          Θ.map ((extendFromOpenUnit V R).app ((SheafOfModules.restrictScalars φ).obj N))) =
      (stalkAb A x).map (eL.hom.app N ≫
          Θ.map ((extendFromOpenUnit V R).app ((SheafOfModules.restrictScalars φ).obj N))) ≫
        (stalkAb A x).map (Θ.map ((h.moduleAction hφ hπ N).extendEnd p)) := by
  refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun t => ?_)
  obtain ⟨W, hxW, s, rfl⟩ := exists_stalkGerm_eq t
  let W' := W ⊓ U
  have hx' : x ∈ W' := ⟨hxW, hx⟩
  have hW' : W' ≤ (Opens.map f).obj V := inf_le_right.trans hU
  obtain ⟨s', rfl⟩ : ∃ s', s' = s := ⟨s, rfl⟩
  let N' := (SheafOfModules.restrictScalars φ').obj (L.obj N)
  let s₁ : N'.val.obj (op W') := resHom N' (inf_le_left : W' ≤ W) s'
  have hs : stalkGerm N' W' x hx' s₁ = stalkGerm N' W x hxW s' :=
    TopCat.Presheaf.germ_res_apply N'.val.presheaf (homOfLE inf_le_left) x hx' s'
  refine ((congrArg _ hs.symm).trans ?_).trans (congrArg _ hs)
  refine (congrArg _ (secondSMulStalk_germ (φ' := φ') (π' := π') (τ hU p) hx (L.obj N)
    inf_le_right hx' s₁)).trans ?_
  refine (stalkAb_map_stalkGerm _ W' x hx' _).trans ?_
  refine Eq.trans ?_ (congrArg _ (stalkAb_map_stalkGerm _ W' x hx' s₁)).symm
  refine Eq.trans (congrArg _ ?_) (stalkAb_map_stalkGerm _ W' x hx' _).symm
  refine (congrArg ((Θ.map ((extendFromOpenUnit V R).app
    ((SheafOfModules.restrictScalars φ).obj N))).val.app (op W')).hom ?_).trans
      ((h.moduleAction hφ hπ N).unitEquiv_mapEnd hΘ hW' p ((eL.hom.app N).val.app (op W') s₁))
  exact (congrArg (fun r : P'.obj.obj (op W') => (eL.hom.app N).val.app (op W')
    (π'.hom.app (op W') r • (show (L.obj N).val.obj (op W') from s₁)))
      (hτ hU inf_le_right p)).trans (heL N hW' p s₁)

/-- Sections of a module over `E'` are compared by a map which detects them on stalks. -/
private theorem eq_smul_of_stalks {H : SheafOfModules.{u} E'} {Z : SheafOfModules.{u} A}
    (v : (SheafOfModules.restrictScalars φ').obj H ⟶ Z) (e : Z ⟶ Z) {U : Opens X}
    (q : P'.obj.obj (op U)) (key : ∀ x (hx : x ∈ U), IsIso ((stalkAb A x).map v) ∧
      (secondSMulStalk (φ' := φ') (π' := π') q hx).app H ≫ (stalkAb A x).map v =
        (stalkAb A x).map v ≫ (stalkAb A x).map e) (y z : H.val.obj (op U))
    (h : v.val.app (op U) z = e.val.app (op U) (v.val.app (op U) y)) :
    z = π'.hom.app (op U) q • y := by
  have hs : v.val.app (op U) (π'.hom.app (op U) q • y) =
      e.val.app (op U) (v.val.app (op U) y) := by
    refine TopCat.Presheaf.section_ext ⟨_, SheafOfModules.isSheaf _⟩ U _ _ fun x hx => ?_
    refine (stalkAb_map_stalkGerm v U x hx _).symm.trans ?_
    refine Eq.trans ?_ (stalkAb_map_stalkGerm e U x hx _)
    refine Eq.trans ?_ (congrArg _ (stalkAb_map_stalkGerm v U x hx y))
    refine Eq.trans (congrArg _ ?_) (ConcreteCategory.congr_hom (key x hx).2
      (stalkGerm ((SheafOfModules.restrictScalars φ').obj H) U x hx y))
    refine Eq.trans ?_ (secondSMulStalk_germ (φ' := φ') (π' := π') q hx H le_rfl hx y).symm
    rw [Subsingleton.elim (homOfLE (le_refl U)) (𝟙 U)]
    simp
    rfl
  exact TopCat.Presheaf.section_ext ⟨_, H.isSheaf⟩ U _ _ fun x hx =>
    ((ConcreteCategory.isIso_iff_bijective ((stalkAb A x).map v)).1 (key x hx).1).1
      ((stalkAb_map_stalkGerm v U x hx z).trans ((congrArg _ (h.trans hs.symm)).trans
        (stalkAb_map_stalkGerm v U x hx _).symm))

include hτ hτgen in
/-- A map over `D` which commutes with the sections from `Y` commutes with the second action. -/
private theorem app_smul_of_local {M H : SheafOfModules.{u} E'} {D : Opens X}
    (χ : (restrictModules D A).obj ((SheafOfModules.restrictScalars φ').obj M) ⟶
      (restrictModules D A).obj ((SheafOfModules.restrictScalars φ').obj H))
    (key : ∀ (U : Opens ((Opens.toTopCat X).obj D)) (V : Opens Y)
      (hW : (openImage D).obj U ≤ (Opens.map f).obj V) (p : R.obj.obj (op V))
      (x : M.val.obj (op ((openImage D).obj U))),
      (χ.val.app (op U) (π'.hom.app (op ((openImage D).obj U)) (τ hW p) • x) :
          H.val.obj (op ((openImage D).obj U))) =
        π'.hom.app (op ((openImage D).obj U)) (τ hW p) •
          (show H.val.obj (op ((openImage D).obj U)) from χ.val.app (op U) x))
    (U : Opens ((Opens.toTopCat X).obj D)) (s : P'.obj.obj (op ((openImage D).obj U)))
    (x : M.val.obj (op ((openImage D).obj U))) :
    (χ.val.app (op U) (π'.hom.app (op ((openImage D).obj U)) s • x) :
        H.val.obj (op ((openImage D).obj U))) =
      π'.hom.app (op ((openImage D).obj U)) s •
        (show H.val.obj (op ((openImage D).obj U)) from χ.val.app (op U) x) := by
  refine TopCat.Presheaf.section_ext ⟨_, H.isSheaf⟩ _ _ _ fun y hy => ?_
  obtain ⟨U', i, V, hU', p, hyU', hs⟩ := hτgen s y hy
  -- shrink to an open of `D`
  let U₁ : Opens ((Opens.toTopCat X).obj D) := (Opens.map D.inclusion').obj U' ⊓ U
  have h₁ : U₁ ≤ U := inf_le_right
  have h₂ : (openImage D).obj U₁ ≤ U' := fun z hz => by
    obtain ⟨z, ⟨hz, -⟩, rfl⟩ := hz
    exact hz
  have hy₁ : y ∈ (openImage D).obj U₁ := by
    obtain ⟨z, hz, rfl⟩ := hy
    exact ⟨z, ⟨hyU', hz⟩, rfl⟩
  let W₁ := (openImage D).obj U₁
  have hW₁ : W₁ ≤ (Opens.map f).obj V := h₂.trans hU'
  let x₁ : M.val.obj (op W₁) := resHom M ((openImage D).map (homOfLE h₁)).le x
  have hres : ∀ z : M.val.obj (op ((openImage D).obj U)),
      resHom H ((openImage D).map (homOfLE h₁)).le (χ.val.app (op U) z) =
        χ.val.app (op U₁) (resHom M ((openImage D).map (homOfLE h₁)).le z) := fun z =>
    (PresheafOfModules.naturality_apply χ.val (homOfLE h₁).op z).symm
  have hs₁ : P'.obj.map (homOfLE ((openImage D).map (homOfLE h₁)).le).op s = τ hW₁ p := by
    refine Eq.trans ?_ (hτ hU' h₂ p)
    refine Eq.trans ?_ (congrArg (P'.obj.map (homOfLE h₂).op) hs)
    exact ConcreteCategory.congr_hom ((congrArg P'.obj.map (Subsingleton.elim _ _)).trans
      (P'.obj.map_comp (homOfLE i).op (homOfLE h₂).op)) s
  have hsmul : ∀ {N : SheafOfModules.{u} E'} (z : N.val.obj (op ((openImage D).obj U))),
      resHom N ((openImage D).map (homOfLE h₁)).le
          (π'.hom.app (op ((openImage D).obj U)) s • z) =
        π'.hom.app (op W₁) (τ hW₁ p) • resHom N ((openImage D).map (homOfLE h₁)).le z :=
    fun {N} z => (resHom_smul N _ _ z).trans (congrArg (· • _)
      ((NatTrans.naturality_apply π'.hom (homOfLE ((openImage D).map (homOfLE h₁)).le).op
        s).symm.trans (congrArg _ hs₁)))
  have h₃ := (hres (π'.hom.app (op ((openImage D).obj U)) s • x)).trans
    ((congrArg (χ.val.app (op U₁)) (hsmul x)).trans ((key U₁ V hW₁ p x₁).trans
      ((congrArg (π'.hom.app (op W₁) (τ hW₁ p) • ·) (hres x).symm).trans (hsmul _).symm)))
  refine (TopCat.Presheaf.germ_res_apply H.val.presheaf
    ((openImage D).map (homOfLE h₁)) y hy₁ _).symm.trans ?_
  exact (congrArg (stalkGerm H W₁ y hy₁) h₃).trans
    (TopCat.Presheaf.germ_res_apply H.val.presheaf ((openImage D).map (homOfLE h₁)) y hy₁ _)

/-- The second action after a comparison with the values of a local functor. -/
private theorem app_smul_of_comparison {G : SheafOfModules.{u} R ⥤ SheafOfModules.{u} A}
    (hG : IsLocalAlong f G) {M H : SheafOfModules.{u} E'} {N : SheafOfModules.{u} R}
    (b : CommutingAction R N) (eM : (SheafOfModules.restrictScalars φ').obj M ⟶ G.obj N)
    {D : Opens X} (χ : (restrictModules D A).obj ((SheafOfModules.restrictScalars φ').obj M) ⟶
      (restrictModules D A).obj ((SheafOfModules.restrictScalars φ').obj H))
    {U : Opens ((Opens.toTopCat X).obj D)} {V : Opens Y}
    (hW : (openImage D).obj U ≤ (Opens.map f).obj V) (p : R.obj.obj (op V))
    {Z : SheafOfModules.{u} A} (v : (SheafOfModules.restrictScalars φ').obj H ⟶ Z) (e : Z ⟶ Z)
    (m : (restrictModules D A).obj (G.obj ((extendFromOpen V R).obj N)) ⟶
      (restrictModules D A).obj Z)
    (h₁ : χ ≫ (restrictModules D A).map v =
      (restrictModules D A).map (eM ≫ G.map ((extendFromOpenUnit V R).app N)) ≫ m)
    (h₂ : (restrictModules D A).map (G.map (b.extendEnd p)) ≫ m =
      m ≫ (restrictModules D A).map e) (x y : M.val.obj (op ((openImage D).obj U)))
    (hxy : eM.val.app (op ((openImage D).obj U)) y =
      b.mapEnd hG hW p (eM.val.app (op ((openImage D).obj U)) x)) :
    v.val.app (op ((openImage D).obj U)) (χ.val.app (op U) y) =
      e.val.app (op ((openImage D).obj U)) (v.val.app (op ((openImage D).obj U))
        (χ.val.app (op U) x)) := by
  have happ : ∀ z : M.val.obj (op ((openImage D).obj U)),
      v.val.app (op ((openImage D).obj U)) (χ.val.app (op U) z) =
        m.val.app (op U) ((G.map ((extendFromOpenUnit V R).app N)).val.app
          (op ((openImage D).obj U)) (eM.val.app (op ((openImage D).obj U)) z)) := fun z =>
    congrArg (fun F => F.val.app (op U) z) h₁
  refine (happ y).trans (Eq.trans ?_ (congrArg (e.val.app _) (happ x)).symm)
  refine (congrArg (fun z => m.val.app (op U) ((G.map ((extendFromOpenUnit V R).app N)).val.app
    (op ((openImage D).obj U)) z)) hxy).trans ?_
  refine (congrArg (m.val.app (op U)) (b.unitEquiv_mapEnd hG hW p _)).trans ?_
  exact congrArg (fun F => F.val.app (op U) ((G.map ((extendFromOpenUnit V R).app N)).val.app
    (op ((openImage D).obj U)) (eM.val.app (op ((openImage D).obj U)) x))) h₂

/-- The extension from an open keeps K-injective complexes. -/
private theorem isKInjective_extendFromOpen (V : Opens Y)
    (K : CochainComplex (SheafOfModules.{u} R) ℤ) [K.IsKInjective] : CochainComplex.IsKInjective
      (((extendFromOpen V R).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) := by
  have key : ∀ (G : SheafOfModules.{u} R ⥤ SheafOfModules.{u} R) [G.Additive],
      LanglandsStatement.openDirectImage V = G → CochainComplex.IsKInjective
        ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) := fun G _ e => by
    subst e
    exact (LanglandsStatement.openDirectImageAdj (R := R) V).isKInjective_map K
  exact key _ (CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl)

variable [HasDerivedCategory.{w} (SheafOfModules.{u} R)]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} A)]
  [(DerivedCategory.Qh (C := SheafOfModules.{u} R)).IsLeftAdjoint]

variable (Θ) in
/-- The comparison of cohomology with the derived functor on cohomology. -/
def homologyToDerived (j : ℤ) :
    Θ.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) j ⟶
      DerivedCategory.Q ⋙ DerivedCategory.kInjectiveDerived Θ ⋙
        DerivedCategory.homologyFunctor _ j :=
  Functor.whiskerLeft _ (DerivedCategory.homologyFunctorFactors _ j).inv ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (DerivedCategory.toKInjectiveDerived Θ)
      (DerivedCategory.homologyFunctor _ j) ≫ (Functor.associator _ _ _).hom

/-- It is invertible at K-injective complexes. -/
theorem isIso_homologyToDerived_app (J : CochainComplex (SheafOfModules.{u} R) ℤ)
    [J.IsKInjective] (j : ℤ) : IsIso ((homologyToDerived Θ j).app J) := by
  have := DerivedCategory.isIso_toKInjectiveDerived_app_of_isKInjective Θ J
  unfold homologyToDerived
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.associator_inv_app,
    Functor.whiskerRight_app, Functor.associator_hom_app]
  infer_instance

variable {G : SheafOfModules.{u} R ⥤ SheafOfModules.{u} A} (hG : IsLocalAlong f G)
  {M : SheafOfModules.{u} E'} {W : SheafOfModules.{u} E}
  (eM : (SheafOfModules.restrictScalars φ').obj M ≅ G.obj
      ((SheafOfModules.restrictScalars φ).obj W))
  (heM : ∀ {U : Opens X} {V : Opens Y} (hU : U ≤ (Opens.map f).obj V) (p : R.obj.obj (op V))
    (x : M.val.obj (op U)), eM.hom.val.app (op U) (π'.hom.app (op U) (τ hU p) • x) =
      (h.moduleAction hφ hπ W).mapEnd hG hU p (eM.hom.val.app (op U) x))
  {D : Opens X} {a j : ℤ}
  (ν : G ⋙ restrictModules D A ≅ DerivedCategory.singleFunctor (SheafOfModules.{u} R) a ⋙
    DerivedCategory.kInjectiveDerived Θ ⋙ DerivedCategory.homologyFunctor _ j ⋙
      restrictModules D A)
  [hI : CochainComplex.IsKInjective
    (((SheafOfModules.restrictScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)]
  (j₀ : W ⟶ I.X a) (hj₀ : ∀ b, a + 1 = b → j₀ ≫ I.d a b = 0)

variable (φ) in
/-- The map of complexes given by a map into one degree, for the first action. -/
def singleToFirst :
    (HomologicalComplex.single _ (ComplexShape.up ℤ) a).obj
        ((SheafOfModules.restrictScalars φ).obj W) ⟶
      ((SheafOfModules.restrictScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I :=
  HomologicalComplex.mkHomFromSingle ((SheafOfModules.restrictScalars φ).map j₀) fun b hb => by
    exact ((SheafOfModules.restrictScalars φ).map_comp _ _).symm.trans
      ((congrArg _ (hj₀ b hb)).trans (Functor.map_zero _ _ _))

include hcomm hτ hτgen hΘ heL hG heM ν in
/-- **The identification of cohomology with a lift commutes with the second action.** -/
theorem exists_iso_restrict_homology
    (hg : IsIso ((restrictModules D A).map ((DerivedCategory.homologyFunctor _ j).map
      ((DerivedCategory.kInjectiveDerived Θ).map
        (DerivedCategory.Q.map (singleToFirst φ I j₀ hj₀)))))) :
    ∃ χ : (restrictModules D A).obj ((SheafOfModules.restrictScalars φ').obj M) ≅
        (restrictModules D A).obj ((SheafOfModules.restrictScalars φ').obj
          (((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj I).homology j)),
      ∀ (U : Opens ((Opens.toTopCat X).obj D)) (s : P'.obj.obj (op ((openImage D).obj U)))
        (x : M.val.obj (op ((openImage D).obj U))),
        (χ.hom.val.app (op U) (π'.hom.app (op ((openImage D).obj U)) s • x) :
            (((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj I).homology j).val.obj
              (op ((openImage D).obj U))) =
          π'.hom.app (op ((openImage D).obj U)) s •
            (show (((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj I).homology j).val.obj
              (op ((openImage D).obj U)) from χ.hom.val.app (op U) x) := by
  have _ := @hcomm
  obtain ⟨χ, hχ⟩ := exists_iso_of_lift (T := restrictModules D A) eL I eM ν hI j₀ hj₀
    (preservesHomology_restrictScalars φ') hg
  refine ⟨χ, app_smul_of_local τ hτ hτgen χ.hom fun U V hW p x => ?_⟩
  obtain ⟨Z, v, e, m, h₁, h₂, h₃⟩ := hχ (extendFromOpen V R) (extendFromOpenUnit V R)
    { app := fun N => (h.moduleAction hφ hπ N).extendEnd p
      naturality := fun N N' g =>
        ((h.isHom_restrictScalars_map hφ hπ g).extendEnd_comp p).symm }
    (isKInjective_extendFromOpen V _)
  refine eq_smul_of_stalks v e (τ hW p) (fun x hx => ⟨(h₃ (stalkAb A x) inferInstance).1
    fun N => ?_, (h₃ (stalkAb A x) inferInstance).2
      (secondSMulStalk (φ' := φ') (π' := π') (τ hW p) hx) fun N =>
        secondSMulStalk_comp_extend τ hτ h hφ hπ hΘ eL heL hW p hx N⟩) _ _
    (app_smul_of_comparison hG (h.moduleAction hφ hπ W) eM.hom χ.hom hW p v e m h₁ h₂ x _
      (heM hW p x))
  exact (ConcreteCategory.isIso_iff_bijective _).2 (bijective_stalkAb_map_of_app _
    (fun W' hW' => hΘ ((extendFromOpenUnit V R).app _) V
      (fun W'' hW'' => bijective_extendFromOpenUnit_app hW'') W' hW') (hW hx))

end ClassicalLanglands.IsTensorPair

end
