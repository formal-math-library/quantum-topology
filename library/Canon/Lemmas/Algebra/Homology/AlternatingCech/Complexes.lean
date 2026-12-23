import Canon.Lemmas.Algebra.Homology.AlternatingCech.Shift
import Mathlib.Algebra.Homology.Functor
import Mathlib.CategoryTheory.Shift.CommShift

/-!
# The alternating Čech complex of a complex of diagrams

An additive functor `Φ` to diagrams indexed by finite subsets, such as the values on the
intersections of a cover, sends a complex to a diagram of complexes, and so to its total
complex.  This functor on complexes commutes with shifts.

## Main definitions

* `CategoryTheory.AlternatingCech.totalOn`: the functor on complexes.
* the instance `(totalOn Φ hU).CommShift ℤ`.
-/

universe w v v' u u'

open CategoryTheory Limits CochainComplex.HomComplex

noncomputable section

namespace CategoryTheory.AlternatingCech

variable {ι : Type w} [LinearOrder ι] {E : Type u'} [Category.{v'} E] [Preadditive E]
  {A : Type u} [Category.{v} A] [Preadditive A] [HasFiniteProducts A]
  (Φ : E ⥤ Finset ι ⥤ A) [Φ.Additive] {U : Finset (Finset ι)} (hU : IsUpperFamily U)

/-- The diagram of complexes of a complex. -/
abbrev system : CochainComplex E ℤ ⥤ Finset ι ⥤ CochainComplex A ℤ :=
  Φ.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
    HomologicalComplex.complexOfFunctorsToFunctorToComplex

/-- The total complex of the diagram of a complex. -/
abbrev totalOn : CochainComplex E ℤ ⥤ CochainComplex A ℤ :=
  system Φ ⋙ totalFunctor hU

instance : (totalOn Φ hU).Additive where
  map_add {K L f g} := HomologicalComplex.hom_ext _ _ fun n ↦ hom_ext fun s _ q _ ↦ by
    change mapObj U ((system Φ).map (f + g)) n ≫ proj ((system Φ).obj L) U n s q =
      (mapObj U ((system Φ).map f) n + mapObj U ((system Φ).map g) n) ≫
        proj ((system Φ).obj L) U n s q
    rw [Preadditive.add_comp, mapObj_proj, mapObj_proj, mapObj_proj, ← Preadditive.comp_add]
    congr 1
    change (Φ.map (f.f q + g.f q)).app s = (Φ.map (f.f q)).app s + (Φ.map (g.f q)).app s
    rw [Functor.map_add, NatTrans.app_add]

omit [LinearOrder ι] [HasFiniteProducts A] in
lemma system_obj_d (K : CochainComplex E ℤ) (s : Finset ι) (p q : ℤ) :
    (((system Φ).obj K).obj s).d p q = (Φ.map (K.d p q)).app s := rfl

/-- The diagram of a shifted complex is the shifted diagram. -/
def systemShift (n : ℤ) (K : CochainComplex E ℤ) :
    (system Φ).obj (K⟦n⟧) ≅ (system Φ).obj K ⋙ shiftFunctor (CochainComplex A ℤ) n :=
  NatIso.ofComponents
    (fun s ↦ HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _) fun p q _ ↦ by
      change 𝟙 _ ≫ (n.negOnePow • (Φ.map (K.d (p + n) (q + n))).app s) =
        (Φ.map (n.negOnePow • K.d (p + n) (q + n))).app s ≫ 𝟙 _
      rw [Units.smul_def, Units.smul_def, Functor.map_zsmul, NatTrans.app_zsmul]
      exact (Category.id_comp _).trans (Category.comp_id _).symm)
    fun {s t} f ↦ by
      ext p
      exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The degree comparison between the diagram of a shifted complex and that of the complex. -/
def shiftComparison (K : CochainComplex E ℤ) (s : Finset ι) {n p q : ℤ} (h : p + n = q) :
    (((system Φ).obj (K⟦n⟧)).obj s).X p ⟶ (((system Φ).obj K).obj s).X q :=
  (Φ.map (K.XIsoOfEq h).hom).app s

omit [LinearOrder ι] [HasFiniteProducts A] in
lemma map_shift_f_comp_shiftComparison {K L : CochainComplex E ℤ} (f : K ⟶ L) (s : Finset ι)
    {n p q : ℤ} (h : p + n = q) :
    (((system Φ).map (f⟦n⟧' )).app s).f p ≫ shiftComparison Φ L s h =
      shiftComparison Φ K s h ≫ (((system Φ).map f).app s).f q := by
  subst h
  change (Φ.map (f.f (p + n))).app s ≫ (Φ.map (𝟙 _)).app s =
    (Φ.map (𝟙 _)).app s ≫ (Φ.map (f.f (p + n))).app s
  simp

lemma proj_shiftComparison_congr (K : CochainComplex E ℤ) (s : Finset ι) {n m p p' q : ℤ}
    (h : p + n = q) (h' : p' + n = q) :
    proj ((system Φ).obj (K⟦n⟧)) U m s p ≫ shiftComparison Φ K s h =
      proj ((system Φ).obj (K⟦n⟧)) U m s p' ≫ shiftComparison Φ K s h' := by
  obtain rfl : p = p' := by omega
  rfl

lemma comp_totalXIsoOfEq_proj (G : Finset ι ⥤ CochainComplex A ℤ) {n n' : ℤ} (e : n = n')
    {Z : A} (g : Z ⟶ obj G U n) (s : Finset ι) (p : ℤ) :
    (g ≫ (((totalFunctor hU).obj G).XIsoOfEq e).hom) ≫ proj G U n' s p = g ≫ proj G U n s p := by
  subst e
  rw [HomologicalComplex.XIsoOfEq_rfl]
  exact congrArg (· ≫ proj G U n s p) (Category.comp_id g)

/-- The comparison of the functor on complexes with the shift, at one complex. -/
def totalOnShiftIso (n : ℤ) (K : CochainComplex E ℤ) :
    (totalOn Φ hU).obj (K⟦n⟧) ≅ ((totalOn Φ hU).obj K)⟦n⟧ :=
  (totalFunctor hU).mapIso (systemShift Φ n K) ≪≫ shiftIso ((system Φ).obj K) n hU

/-- The typed form of the comparison with the shift in one degree. -/
def totalOnShiftHom (n : ℤ) (K : CochainComplex E ℤ) (m : ℤ) :
    obj ((system Φ).obj (K⟦n⟧)) U m ⟶ obj ((system Φ).obj K) U (m + n) :=
  (totalOnShiftIso Φ hU n K).hom.f m

lemma totalOnShiftHom_proj (n : ℤ) (K : CochainComplex E ℤ) (m : ℤ) (s : Finset ι) (q : ℤ) :
    totalOnShiftHom Φ hU n K m ≫ proj ((system Φ).obj K) U (m + n) s q =
      cochainSign n s • (proj ((system Φ).obj (K⟦n⟧)) U m s (q - n) ≫
        shiftComparison Φ K s (sub_add_cancel q n)) := by
  have h : totalOnShiftHom Φ hU n K m = mapObj U (systemShift Φ n K).hom m ≫
      cochainHom (U := U) (unshiftFamily ((system Φ).obj K) n) m (m + n) rfl := rfl
  rw [h, Category.assoc, cochainHom_proj, Preadditive.comp_zsmul, mapObj_proj_assoc]
  congr 2
  change 𝟙 _ ≫ _ = _
  refine (Category.id_comp _).trans ?_
  change (HomologicalComplex.XIsoOfEq (((system Φ).obj K).obj s) (sub_add_cancel q n)).hom =
    shiftComparison Φ K s (sub_add_cancel q n)
  simp [shiftComparison, HomologicalComplex.XIsoOfEq, eqToHom_map, eqToHom_app]
  rfl

/-- The comparison with the shift, natural in the complex. -/
def totalOnCommShiftIso (n : ℤ) :
    shiftFunctor (CochainComplex E ℤ) n ⋙ totalOn Φ hU ≅
      totalOn Φ hU ⋙ shiftFunctor (CochainComplex A ℤ) n :=
  NatIso.ofComponents (totalOnShiftIso Φ hU n) fun {K L} f ↦ by
    refine HomologicalComplex.hom_ext _ _ fun m ↦ hom_ext fun s _ q _ ↦ ?_
    change (mapObj U ((system Φ).map (f⟦n⟧' )) m ≫ totalOnShiftHom Φ hU n L m) ≫
        proj ((system Φ).obj L) U (m + n) s q =
      (totalOnShiftHom Φ hU n K m ≫ mapObj U ((system Φ).map f) (m + n)) ≫
        proj ((system Φ).obj L) U (m + n) s q
    rw [Category.assoc, totalOnShiftHom_proj, Preadditive.comp_zsmul, mapObj_proj_assoc,
      map_shift_f_comp_shiftComparison, Category.assoc, mapObj_proj]
    refine Eq.trans ?_ (Category.assoc _ _ _)
    rw [totalOnShiftHom_proj, Preadditive.zsmul_comp, Category.assoc]

lemma totalOnCommShiftIso_hom_app_f (n : ℤ) (K : CochainComplex E ℤ) (m : ℤ) :
    ((totalOnCommShiftIso Φ hU n).hom.app K).f m = totalOnShiftHom Φ hU n K m := rfl

instance commShiftTotalOn : (totalOn Φ hU).CommShift ℤ where
  commShiftIso := totalOnCommShiftIso Φ hU
  commShiftIso_zero := by
    ext K : 3
    refine HomologicalComplex.hom_ext _ _ fun m ↦ hom_ext fun s _ q _ ↦ ?_
    rw [Functor.CommShift.isoZero_hom_app]
    change totalOnShiftHom Φ hU 0 K m ≫ proj ((system Φ).obj K) U (m + 0) s q =
      (mapObj U ((system Φ).map ((shiftFunctorZero (CochainComplex E ℤ) ℤ).hom.app K)) m ≫
        ((shiftFunctorZero (CochainComplex A ℤ) ℤ).inv.app ((totalOn Φ hU).obj K)).f m) ≫
          proj ((system Φ).obj K) U (m + 0) s q
    rw [totalOnShiftHom_proj, cochainSign_zero, one_smul,
      CochainComplex.shiftFunctorZero_inv_app_f]
    refine Eq.trans ?_ (comp_totalXIsoOfEq_proj hU ((system Φ).obj K) _ _ s q).symm
    refine Eq.trans ?_
      (mapObj_proj ((system Φ).map ((shiftFunctorZero (CochainComplex E ℤ) ℤ).hom.app K))
        m s q).symm
    refine (proj_shiftComparison_congr Φ K s (sub_add_cancel q 0) (add_zero q)).trans ?_
    refine congrArg (proj _ U m s q ≫ ·) ?_
    change (Φ.map (K.XIsoOfEq (add_zero q)).hom).app s =
      (Φ.map (((shiftFunctorZero (CochainComplex E ℤ) ℤ).hom.app K).f q)).app s
    rw [CochainComplex.shiftFunctorZero_hom_app_f]
    rfl
  commShiftIso_add a b := by
    ext K : 3
    refine HomologicalComplex.hom_ext _ _ fun m ↦ hom_ext fun s _ q _ ↦ ?_
    rw [Functor.CommShift.isoAdd_hom_app]
    change totalOnShiftHom Φ hU (a + b) K m ≫ proj ((system Φ).obj K) U (m + (a + b)) s q =
      (mapObj U ((system Φ).map ((shiftFunctorAdd (CochainComplex E ℤ) a b).hom.app K)) m ≫
        totalOnShiftHom Φ hU b (K⟦a⟧) m ≫ totalOnShiftHom Φ hU a K (m + b) ≫
        ((shiftFunctorAdd (CochainComplex A ℤ) a b).inv.app ((totalOn Φ hU).obj K)).f m) ≫
          proj ((system Φ).obj K) U (m + (a + b)) s q
    rw [totalOnShiftHom_proj, CochainComplex.shiftFunctorAdd_inv_app_f]
    refine Eq.trans ?_ (congrArg (· ≫ proj ((system Φ).obj K) U (m + (a + b)) s q)
      ((congrArg (mapObj U _ m ≫ ·) (Category.assoc _ _ _).symm).trans
        (Category.assoc _ _ _).symm)).symm
    refine Eq.trans ?_ (comp_totalXIsoOfEq_proj hU ((system Φ).obj K) _ _ s q).symm
    rw [Category.assoc, Category.assoc, totalOnShiftHom_proj, Preadditive.comp_zsmul,
      Preadditive.comp_zsmul]
    have h₁ := totalOnShiftHom_proj Φ hU b (K⟦a⟧) m s (q - a)
    have h₂ : ((shiftFunctorAdd (CochainComplex E ℤ) a b).hom.app K).f (q - a - b) ≫
        ((K⟦a⟧).XIsoOfEq (sub_add_cancel (q - a) b)).hom ≫
          (K.XIsoOfEq (sub_add_cancel q a)).hom =
        (K.XIsoOfEq (show q - a - b + (a + b) = q by omega)).hom := by
      simp [CochainComplex.shiftFunctorAdd_hom_app_f, HomologicalComplex.XIsoOfEq]
      erw [eqToHom_trans, eqToHom_trans]
      all_goals exact congrArg K.X (by omega)
    have h₃ : (((system Φ).map ((shiftFunctorAdd (CochainComplex E ℤ) a b).hom.app K)).app s).f
        (q - a - b) ≫ shiftComparison Φ (K⟦a⟧) s (sub_add_cancel (q - a) b) ≫
          shiftComparison Φ K s (sub_add_cancel q a) =
        shiftComparison Φ K s (show q - a - b + (a + b) = q by omega) := by
      change (Φ.map _).app s ≫ (Φ.map _).app s ≫ (Φ.map _).app s = (Φ.map _).app s
      simp only [← NatTrans.comp_app]
      refine Eq.trans ?_ (congrArg (fun g ↦ (Φ.map g).app s) h₂)
      erw [← Functor.map_comp, ← Functor.map_comp]
    rw [← Category.assoc (totalOnShiftHom Φ hU b _ m), h₁, Preadditive.zsmul_comp,
      Preadditive.comp_zsmul, smul_smul, Category.assoc, cochainSign_add]
    congr 1
    refine (proj_shiftComparison_congr Φ K s (sub_add_cancel q (a + b))
      (show q - a - b + (a + b) = q by omega)).trans ?_
    rw [← h₃]
    exact (mapObj_proj_assoc _ m s (q - a - b) _).symm

end CategoryTheory.AlternatingCech
