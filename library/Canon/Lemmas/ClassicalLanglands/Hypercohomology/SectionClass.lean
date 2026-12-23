import Canon.Lemmas.ComplementaryLemmas.Hypercohomology.GlobalClass
import Canon.Lemmas.ClassicalLanglands.DeRham.ExtComparison
import Canon.Lemmas.ClassicalLanglands.Hypercohomology.Flasque
import Mathlib.Algebra.Homology.Double

/-!
# Hypercohomology classes of closed global sections

A global section of degree `n` of a complex of sheaves on which the differential vanishes has a
class in the hypercohomology of degree `n`.

## Main definitions

* `ClassicalLanglands.sheafInDegree`: sheaves as complexes in one degree.
* `ClassicalLanglands.sectionClass`: the class of a closed global section.

## Main results

* `ClassicalLanglands.map_sectionClass`: the classes are natural in the complex.
* `ClassicalLanglands.hypercohomologyδ_sectionClass`: a connecting map takes the class of `z` to
  that of `w` if `z` lifts to a section whose differential is the image of `w`.
* `ClassicalLanglands.bijective_sectionClass_zero`: in degree zero every class is that of one closed
  global section.
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite ComplementaryLemmas.Hypercohomology
  TopCat.SheafComplex

noncomputable section

namespace ClassicalLanglands

variable (R : Type u) [CommRing R] (X : TopCat.{u})

/-- Sheaves as complexes in degree `n`. -/
def sheafInDegree (n : ℤ) : TopCat.Sheaf (ModuleCat.{u} R) X ⥤
    CochainComplex.Plus (TopCat.Sheaf (ModuleCat.{u} R) X) :=
  ObjectProperty.lift _ (HomologicalComplex.single _ (.up ℤ) n) fun F =>
    ⟨n, inferInstanceAs (((CochainComplex.singleFunctor _ n).obj F).IsStrictlyGE n)⟩

/-- The map from the cohomology of the complex of global sections to hypercohomology. -/
def sectionsToHypercohomology (n : ℤ) :
    CochainComplex.Plus.ι _ ⋙ (globalSections R X).mapHomologicalComplex (.up ℤ) ⋙
      HomologicalComplex.homologyFunctor _ _ n ⟶ hypercohomology R X n :=
  letI := HasDerivedCategory.standard (TopCat.Sheaf (ModuleCat.{u} R) X)
  letI := HasDerivedCategory.standard (ModuleCat.{u} R)
  Functor.whiskerLeft
      (CochainComplex.Plus.ι _ ⋙ (globalSections R X).mapHomologicalComplex (.up ℤ))
      ((HomotopyCategory.homologyFunctorFactors _ _ n).inv ≫
        Functor.whiskerLeft _ (DerivedCategory.homologyFunctorFactorsh _ n).inv) ≫
    Functor.whiskerLeft (HomotopyCategory.Plus.quotient _) (Functor.whiskerRight
      (globalSections R X).rightDerivedFunctorPlusUnit (DerivedCategory.Plus.homologyFunctor _ n))

instance (n : ℤ) : (sheafInDegree R X n).Additive where
  map_add := ObjectProperty.hom_ext _ (HomologicalComplex.single _ (.up ℤ) n).map_add

/-- A short exact sequence of sheaves is one of complexes in degree `n`. -/
theorem shortExact_map_sheafInDegree {S : ShortComplex (TopCat.Sheaf (ModuleCat.{u} R) X)}
    (hS : S.ShortExact) (n : ℤ) :
    ((S.map (sheafInDegree R X n)).map (CochainComplex.Plus.ι _)).ShortExact :=
  hS.map_of_exact (HomologicalComplex.single _ (.up ℤ) n)

variable {R X}

/-- For complexes of sheaves in a class adapted to global sections the comparison is an
isomorphism. -/
theorem isIso_sectionsToHypercohomology
    {P : ObjectProperty (TopCat.Sheaf (ModuleCat.{u} R) X)}
    (hP : (globalSections R X).IsAcyclicClass P)
    (K : CochainComplex.Plus (TopCat.Sheaf (ModuleCat.{u} R) X)) (hK : ∀ i, P (K.obj.X i))
    (n : ℤ) : IsIso ((sectionsToHypercohomology R X n).app K) := by
  let := HasDerivedCategory.standard (TopCat.Sheaf (ModuleCat.{u} R) X)
  let := HasDerivedCategory.standard (ModuleCat.{u} R)
  have := hP.isIso_rightDerivedFunctorPlusUnit_app K hK
  exact IsIso.comp_isIso'
    (inferInstanceAs (IsIso (((HomotopyCategory.homologyFunctorFactors _ _ n).inv ≫
      Functor.whiskerLeft _ (DerivedCategory.homologyFunctorFactorsh _ n).inv).app
        (((globalSections R X).mapHomologicalComplex (.up ℤ)).obj K.obj))))
    (inferInstanceAs (IsIso ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} R) n).map
      ((globalSections R X).rightDerivedFunctorPlusUnit.app
        ((HomotopyCategory.Plus.quotient _).obj K)))))

section Shift

open HomologicalComplex

variable {C : Type*} [Category* C] [Abelian C] (F : C) {ι : Type*} [DecidableEq ι]
  {c : ComplexShape ι} {i j : ι} (h : c.Rel i j) (hij : i ≠ j)

/-- The sequence `0 → F → (F = F) → F → 0` of complexes, with `F` in the degrees `j`, `i, j` and
`i`. -/
abbrev shiftSequence : ShortComplex (HomologicalComplex C c) where
  X₁ := (single C c j).obj F
  X₂ := double (𝟙 F) h
  X₃ := (single C c i).obj F
  f := mkHomFromSingle (doubleXIso₁ (𝟙 F) h hij).inv
    fun k hk => by rw [double_d_eq_zero₀ _ _ _ _ hij.symm, comp_zero]
  g := mkHomToSingle (doubleXIso₀ (𝟙 F) h).hom
    fun k hk => by rw [double_d_eq_zero₁ _ _ _ _ hij, zero_comp]
  zero := from_single_hom_ext ((isZero_single_obj_X _ i F j hij.symm).eq_of_tgt _ _)

/-- The sequence is exact. -/
theorem shiftSequence_shortExact : (shiftSequence F h hij).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun k => by
    have h₁ (hk : k ≠ j) : IsZero ((shiftSequence F h hij).X₁.X k) :=
      isZero_single_obj_X _ _ _ _ hk
    have h₂ (hi : k ≠ i) (hj : k ≠ j) : IsZero ((shiftSequence F h hij).X₂.X k) :=
      isZero_double_X (𝟙 F) h k hi hj
    have h₃ (hk : k ≠ i) : IsZero ((shiftSequence F h hij).X₃.X k) :=
      isZero_single_obj_X _ _ _ _ hk
    have hf (hi : k ≠ i) : IsIso ((shiftSequence F h hij).f.f k) := by
      obtain rfl | hj := eq_or_ne k j
      · rw [mkHomFromSingle_f]
        infer_instance
      · exact (h₁ hj).isIso (h₂ hi hj) _
    have hg (hj : k ≠ j) : IsIso ((shiftSequence F h hij).g.f k) := by
      obtain rfl | hi := eq_or_ne k i
      · rw [mkHomToSingle_f]
        infer_instance
      · exact (h₂ hi hj).isIso (h₃ hi) _
    obtain rfl | hi := eq_or_ne k i
    · have := hg hij
      have hz := h₁ hij
      exact
        { exact := (ShortComplex.exact_iff_mono _ (hz.eq_of_src _ _)).2
            (inferInstanceAs (Mono ((shiftSequence F h hij).g.f k)))
          mono_f := ⟨fun _ _ _ => hz.eq_of_tgt _ _⟩
          epi_g := inferInstanceAs (Epi ((shiftSequence F h hij).g.f k)) }
    · have := hf hi
      exact
        { exact := (ShortComplex.exact_iff_epi _ ((h₃ hi).eq_of_tgt _ _)).2
            (inferInstanceAs (Epi ((shiftSequence F h hij).f.f k)))
          mono_f := inferInstanceAs (Mono ((shiftSequence F h hij).f.f k))
          epi_g := ⟨fun _ _ _ => (h₃ hi).eq_of_src _ _⟩ }

variable {F} {S : ShortComplex (HomologicalComplex C c)}

/-- A map to degree `i` of the middle complex of a sequence, whose differential comes from the first
complex, is a map of sequences. -/
def shiftSequenceHom (φ : F ⟶ S.X₂.X i) (α : F ⟶ S.X₁.X j) (β : F ⟶ S.X₃.X i)
    (hφ : φ ≫ S.X₂.d i j = α ≫ S.f.f j) (hβ : φ ≫ S.g.f i = β)
    (hα : ∀ k, c.Rel j k → α ≫ S.X₁.d j k = 0) (hβ' : ∀ k, c.Rel i k → β ≫ S.X₃.d i k = 0) :
    shiftSequence F h hij ⟶ S where
  τ₁ := mkHomFromSingle α hα
  τ₂ := mkHomFromDouble h hij φ (φ ≫ S.X₂.d i j) (Category.id_comp _).symm fun k _ => by simp
  τ₃ := mkHomFromSingle β hβ'
  comm₁₂ := from_single_hom_ext (by simp [hφ])
  comm₂₃ := from_double_hom_ext (hi₀₁ := h) (by simp [hβ]) (by
    have hz : (mkHomFromSingle β hβ').f j = 0 :=
      (isZero_single_obj_X c i F j hij.symm).eq_of_src _ _
    have hd := hβ' j h
    rw [← hβ, Category.assoc, S.g.comm] at hd
    simp only [comp_f, mkHomFromDouble_f₁, hz, Category.assoc, hd, comp_zero])

end Shift

variable (R X)

/-- The sequence `0 → R[-n-1] → (R = R) → R[-n] → 0` of complexes of constant sheaves. -/
def constantShift (n : ℕ) :
    ShortComplex (CochainComplex.Plus (TopCat.Sheaf (ModuleCat.{u} R) X)) :=
  let S := shiftSequence (unitSheaf R X) (show (ComplexShape.up ℤ).Rel (n : ℤ) (n + 1 : ℕ) by simp)
    (by simp)
  { X₁ := (sheafInDegree R X (n + 1 : ℕ)).obj (unitSheaf R X)
    X₂ := ⟨S.X₂, n, (CochainComplex.isStrictlyGE_iff _ _).2 fun i hi =>
      HomologicalComplex.isZero_double_X (𝟙 (unitSheaf R X))
        (show (ComplexShape.up ℤ).Rel (n : ℤ) (n + 1 : ℕ) by simp) i (by omega) (by omega)⟩
    X₃ := (sheafInDegree R X n).obj (unitSheaf R X)
    f := ObjectProperty.homMk S.f
    g := ObjectProperty.homMk S.g
    zero := ObjectProperty.hom_ext _ S.zero }

/-- The sequence is exact. -/
theorem constantShift_shortExact (n : ℕ) :
    ((constantShift R X n).map (CochainComplex.Plus.ι _)).ShortExact :=
  shiftSequence_shortExact (unitSheaf R X) _ _

/-- The global sections of a complex. -/
abbrev globalSectionsComplex (K : CochainComplex.Plus (TopCat.Sheaf (ModuleCat.{u} R) X)) :
    CochainComplex (ModuleCat.{u} R) ℤ :=
  ((globalSections R X).mapHomologicalComplex (.up ℤ)).obj K.obj

/-- The constant section `1` as a cycle in degree zero. -/
def oneCycle : (globalSectionsComplex R X ((sheafInDegree R X 0).obj (unitSheaf R X))).cycles 0 :=
  (HomologicalComplex.liftCycles _ (ModuleCat.ofHom (LinearMap.toSpanSingleton R _
    (((globalSections R X).map (HomologicalComplex.singleObjXSelf (.up ℤ) (0 : ℤ)
        (unitSheaf R X)).inv).hom (evalOne _ (𝟙 (unitSheaf R X)))))) 1 (by simp)
    (((globalSections R X).map_isZero (HomologicalComplex.isZero_single_obj_X _ 0 _ 1
      one_ne_zero)).eq_of_tgt _ _)).hom (1 : R)

/-- The cycle is the constant section `1`. -/
theorem iCycles_oneCycle : ((globalSectionsComplex R X _).iCycles 0).hom (oneCycle R X) =
    ((globalSections R X).map (HomologicalComplex.singleObjXSelf (.up ℤ) (0 : ℤ)
      (unitSheaf R X)).inv).hom (evalOne _ (𝟙 (unitSheaf R X))) := by
  refine (ConcreteCategory.congr_hom (X := ModuleCat.of R R)
    ((globalSectionsComplex R X ((sheafInDegree R X 0).obj (unitSheaf R X))).liftCycles_i _ _ _ _)
      (1 : R)).trans ?_
  exact one_smul R _

/-- The class of the section `1` of the constant sheaf in degree `n`: in degree zero the image of
the section, in higher degrees the image of the class in the degree below under the connecting map
of `0 → R[-n-1] → (R = R) → R[-n] → 0`. -/
def oneClass : ∀ n : ℕ, (hypercohomology R X n).obj ((sheafInDegree R X n).obj (unitSheaf R X))
  | 0 => ((sectionsToHypercohomology R X 0).app _).hom
    (((globalSectionsComplex R X _).homologyπ 0).hom (oneCycle R X))
  | n + 1 => (hypercohomologyδ R X (constantShift_shortExact R X n) n (n + 1 : ℕ) rfl).hom
    (oneClass n)

variable {R X} (K : CochainComplex.Plus (TopCat.Sheaf (ModuleCat.{u} R) X)) (n : ℕ)

/-- The map of complexes given by a closed global section. -/
def ofClosedSection (z : LinearMap.ker (diff K.obj n (n + 1) ⊤)) :
    (sheafInDegree R X n).obj (unitSheaf R X) ⟶ K :=
  ObjectProperty.homMk (HomologicalComplex.mkHomFromSingle (ofSection (F := K.obj.X n) z.1)
    fun k hk => by subst hk; exact ofSection_comp_d K.obj n z)

/-- The map of complexes is the section in degree `n`. -/
theorem ofClosedSection_f (z : LinearMap.ker (diff K.obj n (n + 1) ⊤)) :
    (ofClosedSection K n z).hom.f n =
      (HomologicalComplex.singleObjXSelf _ _ _).hom ≫ ofSection (F := K.obj.X n) z.1 := by
  exact HomologicalComplex.mkHomFromSingle_f _
    fun k hk => by subst hk; exact ofSection_comp_d K.obj n z

/-- The hypercohomology class of a closed global section. -/
def sectionClass (z : LinearMap.ker (diff K.obj n (n + 1) ⊤)) : (hypercohomology R X n).obj K :=
  ((hypercohomology R X n).map (ofClosedSection K n z)).hom (oneClass R X n)

variable {K n} {L : CochainComplex.Plus (TopCat.Sheaf (ModuleCat.{u} R) X)}

/-- Maps of complexes act on closed global sections. -/
theorem ofClosedSection_comp (f : K ⟶ L) {z : LinearMap.ker (diff K.obj n (n + 1) ⊤)}
    {w : LinearMap.ker (diff L.obj n (n + 1) ⊤)} (h : sectionsHom f.hom n ⊤ z.1 = w.1) :
    ofClosedSection K n z ≫ f = ofClosedSection L n w :=
  ObjectProperty.hom_ext _ (HomologicalComplex.from_single_hom_ext
    ((congrArg (· ≫ f.hom.f n) (ofClosedSection_f K n z)).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) ((ofSection_comp _ _).trans (congrArg _ h))).trans
        (ofClosedSection_f L n w).symm))))

/-- **Classes of closed global sections are natural.** -/
theorem map_sectionClass (f : K ⟶ L) {z : LinearMap.ker (diff K.obj n (n + 1) ⊤)}
    {w : LinearMap.ker (diff L.obj n (n + 1) ⊤)} (h : sectionsHom f.hom n ⊤ z.1 = w.1) :
    ((hypercohomology R X n).map f).hom (sectionClass K n z) = sectionClass L n w :=
  (ConcreteCategory.congr_hom ((hypercohomology R X n).map_comp _ f) (oneClass R X n)).symm.trans
    (congrArg (fun t => ((hypercohomology R X n).map t).hom (oneClass R X n))
      (ofClosedSection_comp f h))

/-- **Connecting maps on classes of closed global sections.** If a closed section `z` lifts to a
section `y` whose differential is the image of `w`, then the connecting map takes the class of `z`
to that of `w`. -/
theorem hypercohomologyδ_sectionClass
    {S : ShortComplex (CochainComplex.Plus (TopCat.Sheaf (ModuleCat.{u} R) X))}
    (hS : (S.map (CochainComplex.Plus.ι _)).ShortExact) (y : sec S.X₂.obj n ⊤)
    {z : LinearMap.ker (diff S.X₃.obj n (n + 1) ⊤)}
    {w : LinearMap.ker (diff S.X₁.obj (n + 1 : ℕ) ((n + 1 : ℕ) + 1) ⊤)}
    (hz : sectionsHom S.g.hom n ⊤ y = z.1)
    (hw : sectionsHom S.f.hom (n + 1 : ℕ) ⊤ w.1 = diff S.X₂.obj n (n + 1 : ℕ) ⊤ y) :
    (hypercohomologyδ R X hS n (n + 1 : ℕ) rfl).hom (sectionClass S.X₃ n z) =
      sectionClass S.X₁ (n + 1) w := by
  let v := shiftSequenceHom (S := S.map (CochainComplex.Plus.ι _))
    (show (ComplexShape.up ℤ).Rel (n : ℤ) (n + 1 : ℕ) by simp) (by simp)
    (ofSection (F := S.X₂.obj.X n) y) (ofSection (F := S.X₁.obj.X (n + 1 : ℕ)) w.1)
    (ofSection (F := S.X₃.obj.X n) z.1)
    ((ofSection_comp _ _).trans ((congrArg _ hw.symm).trans (ofSection_comp _ _).symm))
    ((ofSection_comp _ _).trans (congrArg _ hz))
    (fun k hk => by subst hk; exact ofSection_comp_d S.X₁.obj (n + 1 : ℕ) w)
    (fun k hk => by subst hk; exact ofSection_comp_d S.X₃.obj n z)
  let u : constantShift R X n ⟶ S :=
    { τ₁ := ofClosedSection S.X₁ (n + 1) w
      τ₂ := ObjectProperty.homMk v.τ₂
      τ₃ := ofClosedSection S.X₃ n z
      comm₁₂ := ObjectProperty.hom_ext _ v.comm₁₂
      comm₂₃ := ObjectProperty.hom_ext _ v.comm₂₃ }
  exact (ConcreteCategory.congr_hom (hypercohomologyδ_naturality R X
    (constantShift_shortExact R X n) hS u n (n + 1 : ℕ) rfl) (oneClass R X n)).symm

/-- In degree zero the class of a closed global section is the class of a cycle. -/
theorem exists_sectionClass_zero_eq (z : LinearMap.ker (diff K.obj (0 : ℕ) ((0 : ℕ) + 1) ⊤)) :
    ∃ c : (globalSectionsComplex R X K).cycles 0,
      ((globalSectionsComplex R X K).iCycles 0).hom c = z.1 ∧
      sectionClass K 0 z = ((sectionsToHypercohomology R X 0).app K).hom
        (((globalSectionsComplex R X K).homologyπ 0).hom c) := by
  let φ := ((globalSections R X).mapHomologicalComplex (.up ℤ)).map (ofClosedSection K 0 z).hom
  refine ⟨(HomologicalComplex.cyclesMap φ 0).hom (oneCycle R X), ?_, ?_⟩
  · refine (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i φ 0) (oneCycle R X)).trans ?_
    refine (congrArg (φ.f 0).hom (iCycles_oneCycle R X)).trans ?_
    have h : (HomologicalComplex.singleObjXSelf (.up ℤ) (0 : ℤ) (unitSheaf R X)).inv ≫
      (ofClosedSection K 0 z).hom.f 0 = ofSection (F := K.obj.X 0) z.1 :=
        (congrArg (_ ≫ ·) (ofClosedSection_f K 0 z)).trans (Iso.inv_hom_id_assoc _ _)
    exact (congrArg (fun t => ((globalSections R X).map t).hom
      (evalOne _ (𝟙 (unitSheaf R X)))) h).trans (evalOne_ofSection (F := K.obj.X 0) z.1)
  · refine (ConcreteCategory.congr_hom ((sectionsToHypercohomology R X 0).naturality
      (ofClosedSection K 0 z)) _).symm.trans (congrArg ((sectionsToHypercohomology R X 0).app K).hom
        (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality φ 0) (oneCycle R X)))

/-- **In degree zero hypercohomology consists of the classes of closed global sections** for
complexes in degrees at least zero of sheaves in a class adapted to global sections. -/
theorem bijective_sectionClass_zero {P : ObjectProperty (TopCat.Sheaf (ModuleCat.{u} R) X)}
    (hP : (globalSections R X).IsAcyclicClass P) (hK : ∀ i, P (K.obj.X i))
    [K.obj.IsStrictlyGE 0] : Function.Bijective (sectionClass K 0) := by
  have hs := isIso_sectionsToHypercohomology hP K hK 0
  have hπ : IsIso ((globalSectionsComplex R X K).homologyπ 0) :=
    (globalSectionsComplex R X K).isIso_homologyπ (-1) 0 (by simp)
      (((globalSections R X).map_isZero (K.obj.isZero_of_isStrictlyGE 0 (-1))).eq_of_src _ _)
  have h : Function.Bijective fun c : (globalSectionsComplex R X K).cycles 0 =>
      ((sectionsToHypercohomology R X 0).app K).hom
        (((globalSectionsComplex R X K).homologyπ 0).hom c) :=
    (ConcreteCategory.bijective_of_isIso ((sectionsToHypercohomology R X 0).app K)).comp
      (ConcreteCategory.bijective_of_isIso ((globalSectionsComplex R X K).homologyπ 0))
  refine ⟨fun z z' hz => ?_, fun x => ?_⟩
  · obtain ⟨c, hc, hcz⟩ := exists_sectionClass_zero_eq z
    obtain ⟨c', hc', hcz'⟩ := exists_sectionClass_zero_eq z'
    exact Subtype.ext
      (hc.symm.trans ((congrArg _ (h.1 (hcz.symm.trans (hz.trans hcz')))).trans hc'))
  · obtain ⟨c, rfl⟩ := h.2 x
    obtain ⟨c', hc', hcz'⟩ := exists_sectionClass_zero_eq (K := K)
      ⟨((globalSectionsComplex R X K).iCycles 0).hom c,
        ConcreteCategory.congr_hom ((globalSectionsComplex R X K).iCycles_d 0 1) c⟩
    refine ⟨_, hcz'.trans (congrArg _ (congrArg _ ?_))⟩
    exact (ModuleCat.mono_iff_injective ((globalSectionsComplex R X K).iCycles 0)).1
      inferInstance hc'

end ClassicalLanglands

end
