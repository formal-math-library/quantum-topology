import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.QuasiCoherent.AffineComparison
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.Proofs.AffineLocalization
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.ClassicalLanglands.KFlatFamily.Segal
import Canon.Lemmas.ClassicalLanglands.Mukai.ModelTransport
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.FamilyFibreOne
import Canon.Lemmas.InfinityCat.FamilyFibres
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveFibre
import Canon.Lemmas.InfinityCat.RelativeLocalization.FibreLift

/-!
# Sheaves on spectra are modules over resolutions

The base change to spectra of algebras of a family of derived categories of quasi-coherent
sheaves is equivalent over the algebras and the positions to the base change of the family of
modules along semifree resolutions: both are families of symmetric monoidal infinity-categories,
the comparison preserves coCartesian edges, and at one position both fibres localise the K-flat
complexes on the spectrum at quasi-isomorphisms.

## Main results

* `DerivedGeometry.exists_isEquivalenceOver_affineModules`: the equivalence, extending the
  global sections of tuples over spectra.
* `DerivedGeometry.exists_isDerivedQCohFamily_affineModules`: a family with these equivalences.
-/

universe w' w u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.Scheme InfinityCat InfinityCat.RelativeLocalization SSet
  CobordismGeneral.Localisation

noncomputable section

namespace DerivedGeometry

/-- Restriction of a retargeted diagram. -/
theorem ModuleTuple.comp_retarget {k : Type u} [CommRing k] {C C' : Type w} [Category.{w'} C]
    [Category.{w'} C'] (G : C ⥤ ModuleTuple.{u} k) {A : C ⥤ CommDGAlgCat.{u} k}
    (θ : A ≅ G ⋙ ModuleTuple.toAlgebra) (N : C ⥤ FinPtd.{u})
    (h : N = G ⋙ ModuleTuple.toFinPtd)
    (F : C' ⥤ C) :
    F ⋙ ModuleTuple.retarget G θ N h =
      ModuleTuple.retarget (F ⋙ G) (Functor.isoWhiskerLeft F θ) (F ⋙ N)
        (congrArg (F ⋙ ·) h) :=
  rfl

/-- A map into a fibre of a base change is a localisation when the map to the fibre beneath it
is one. -/
theorem isLocalizationAt_of_fibre {K X Y S T : SSet.{u}} {θ : X ⟶ Y} {p : X ⟶ S} {q : Y ⟶ T}
    {t : S ⟶ T} (sq : IsPullback θ p q t) [InnerFibration p] [InnerFibration q] {v : S _⦋0⦌}
    {w : T _⦋0⦌} (hw : t.app _ v = w) {U : K _⦋1⦌ → Prop}
    {l : K ⟶ (fibre q w : SSet.{u})}
    (hl : IsLocalizationAt U l) {m : K ⟶ (fibre p v : SSet.{u})}
    (h : m ≫ (fibre p v).ι ≫ θ = l ≫ (fibre q w).ι) : IsLocalizationAt U m := by
  subst hw
  have := quasicategory_fibre p v
  have := quasicategory_fibre q (t.app _ v)
  have e : m = l ≫ (fibreIsoOfIsPullback sq v).inv := by
    rw [Iso.eq_comp_inv, ← cancel_mono (fibre q _).ι, Category.assoc,
      fibreIsoOfIsPullback_hom_ι]
    exact h
  rw [e]
  exact isLocalizationAt_comp_of_isEquivalence hl (isEquivalence_of_isIso _)

variable {k : Type u} [Field k] [CharZero k]

section

variable {C C' : Type (u + 1)} [Category.{u} C] [Category.{u} C']
  (G : C ⥤ Scheme.KFlatTuple (qcsSchemes k))
  (b : C ⥤ CommAlgCat.{u} k × FinPtd.{u + 1})
  (h : G ⋙ Scheme.KFlatTuple.proj = b ⋙ (affineSchemes k).prod (𝟭 FinPtd.{u + 1}))

omit [CharZero k] in
/-- Restriction of the tuples of global sections. -/
theorem comp_affineTuples (F : C' ⥤ C) :
    F ⋙ affineTuples G b h = affineTuples (F ⋙ G) (F ⋙ b) (congrArg (F ⋙ ·) h) := by
  refine (ModuleTuple.comp_retarget _ _ _ _ F).trans ?_
  refine congrArg (fun θ => ModuleTuple.retarget
    ((F ⋙ G) ⋙ Scheme.KFlatTuple.globalSections (qcsSchemes k)) θ _ _) ?_
  refine Iso.ext (NatTrans.ext (funext fun c => ?_))
  simp [affineTuplesAlgebras, eqToHom_app]
  rfl

/-- Restriction of the family of global sections. -/
theorem comp_affineFamily (F : C' ⥤ C) :
    nerveMap F ≫ affineFamily G b h = affineFamily (F ⋙ G) (F ⋙ b)
      (congrArg (F ⋙ ·) h) := by
  unfold affineFamily affineModel
  rw [← comp_affineTuples G b h F, ← Category.assoc, Functor.assoc]
  rfl

end

/-- The K-flat complexes on a spectrum, among the tuples over spectra. -/
def affineSingle (R : CommAlgCat.{u} k) :
    (isKFlatQuasicoherent ((affineSchemes k).obj R).unop.obj.left).FullSubcategory ⥤
      AffineTuple k where
  obj K := ⟨⟨(affineComplexes R).obj K, (R, FinPtd.of.{u + 1} 1), 𝟙 _⟩, rfl, rfl⟩
  map φ := ObjectProperty.homMk
    { left := (affineComplexes R).map φ
      right := 𝟙 _
      w := (Category.comp_id _).trans ((Functor.congr_hom (affineComplexes_proj R) φ).trans
        (congrArg (𝟙 _ ≫ ·) (Category.comp_id _))) }
  map_id K := by
    refine ObjectProperty.hom_ext _ (CommaMorphism.ext ?_ rfl)
    exact (affineComplexes R).map_id K
  map_comp φ ψ := by
    refine ObjectProperty.hom_ext _ (CommaMorphism.ext ?_ (Category.comp_id _).symm)
    exact (affineComplexes R).map_comp φ ψ

variable {E M M₀ : SSet.{u + 1}} {L : nerve (Scheme.KFlatTuple (qcsSchemes k)) ⟶ E}
  {q : E ⟶ Scheme.operatorBase (qcsSchemes k)} {θ : M ⟶ E}
  {p : M ⟶ nerve (CommAlgCat.{u} k) ⊗ NFin.{u + 1}} {θ₀ : M₀ ⟶ moduleFamily k}
  {p₀ : M₀ ⟶ nerve (CommAlgCat.{u} k) ⊗ NFin.{u + 1}}

omit [CharZero k] in
/-- The base of the spectra at an algebra is the slice at its spectrum. -/
theorem lift_const_affinesBase (R : CommAlgCat.{u} k) :
    lift (SSet.const (nerveEquiv.symm R)) (𝟙 NFin.{u + 1}) ≫ affinesBase =
      Scheme.operatorSlice ((affineSchemes k).obj R).unop := by
  ext d x
  refine CategoryTheory.Functor.hext (fun j => Prod.ext rfl rfl) fun a b f => heq_of_eq ?_
  exact Prod.ext ((affineSchemes k).map_id R) rfl

omit [CharZero k] in
/-- Over spectra, sheaves form a family of symmetric monoidal infinity-categories. -/
theorem isCoCartesianFamily_affinesBase (hF : Scheme.IsDerivedQCohFamily (qcsSchemes k) L q)
    (sq : IsPullback θ p q affinesBase) : IsCoCartesianFamily p := by
  refine ⟨hF.isCoCartesianFibration.of_isPullback sq, fun s => ?_⟩
  obtain ⟨R, rfl⟩ := nerveEquiv.symm.surjective s
  let X := ((affineSchemes k).obj R).unop
  have hX := hF.isSymmetricMonoidal_schemeFibreProj X
  have sqs := (isPullback_familyFibre p (nerveEquiv.symm R)).paste_horiz sq
  rw [lift_const_affinesBase R] at sqs
  exact (isSymmetricMonoidal_of_isPullback_iff sqs (Scheme.isPullback_schemeFibreProj q X)).2 hX

omit [CharZero k] in
/-- The spectrum and one position of an algebra, in the base of the schemes. -/
theorem affinesBase_app (R : CommAlgCat.{u} k) :
    (affinesBase (k := k)).app (op ⦋0⦌) (nerveEquiv.symm R, NFin.pt 1) =
      ComposableArrows.mk₀ ((op ((affineSchemes k).obj R).unop, FinPtd.of 1) :
        (qcsSchemes k).FullSubcategoryᵒᵖ × FinPtd.{u + 1}) := by
  rw [affinesBase_eq]
  exact ComposableArrows.ext₀ rfl

omit [CharZero k] in
/-- Over an algebra and one position the sheaves localise the K-flat complexes. -/
theorem isLocalizationAt_affineSingle_sheaves (hF : Scheme.IsDerivedQCohFamily (qcsSchemes k) L q)
    (sq : IsPullback θ p q affinesBase) {L' : nerve (AffineTuple k) ⟶ M}
    (hL'θ : L' ≫ θ = nerveMap (affineTupleFst k) ≫ L) (R : CommAlgCat.{u} k)
    {m : nerve (isKFlatQuasicoherent ((affineSchemes k).obj R).unop.obj.left).FullSubcategory ⟶
      (fibre p (nerveEquiv.symm R, NFin.pt 1) : SSet.{u + 1})}
    (hm : m ≫ (fibre p _).ι = nerveMap (affineSingle R) ≫ L') :
    IsLocalizationAt (nerveEdges (kFlatQuasiIso _)) m := by
  let X := ((affineSchemes k).obj R).unop
  have := hF.isCoCartesianFibration.1
  have := (hF.isCoCartesianFibration.of_isPullback sq).1
  refine isLocalizationAt_of_fibre sq (affinesBase_app R)
    (hF.isLocalizationAt_modelLocalization X) ?_
  rw [← Category.assoc, hm, Category.assoc, hL'θ]
  exact (hF.modelLocalization_ι X).symm

/-- Over an algebra and one position the modules localise the K-flat complexes. -/
theorem isLocalizationAt_affineSingle_modules
    (sq₀ : IsPullback θ₀ p₀ (moduleFamilyProj k) (resolvedPoints k ▷ NFin.{u + 1}))
    {T₀ : nerve (AffineTuple k) ⟶ M₀} (hTθ : T₀ ≫ θ₀ = affineTupleFamily k)
    (R : CommAlgCat.{u} k)
    {n : nerve (isKFlatQuasicoherent ((affineSchemes k).obj R).unop.obj.left).FullSubcategory ⟶
      (fibre p₀ (nerveEquiv.symm R, NFin.pt 1) : SSet.{u + 1})}
    (hn : n ≫ (fibre p₀ _).ι = nerveMap (affineSingle R) ≫ T₀) :
    IsLocalizationAt (nerveEdges (kFlatQuasiIso _)) n := by
  have := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have := ((isCoCartesianFamily_moduleFamilyProj k).1.of_isPullback sq₀).1
  have h : affineFamily (affineComplexes R) _ (affineComplexes_proj R) ≫ moduleFamilyProj k =
      SSet.const (((affinePairs k).hom ≫ resolvedPoints k ▷ NFin.{u + 1}).app _
        (nerveEquiv.symm (R, FinPtd.of.{u + 1} 1))) :=
    (affineFamily_proj _ _ _).trans
      ((congrArg (· ≫ _) (nerveMap_const (R, FinPtd.of.{u + 1} 1))).trans (SSet.const_comp _ _))
  refine isLocalizationAt_of_fibre sq₀ ?_ (isLocalizationAt_affineComplexes R
    (Subcomplex.lift _ (range_le_fibre _ _ _ h)) (Subcomplex.lift_ι _ _)) ?_
  · exact congrArg ((resolvedPoints k ▷ NFin.{u + 1}).app _)
      (Prod.ext (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl))
  · rw [← Category.assoc, hn, Category.assoc, hTθ, Subcomplex.lift_ι]
    exact comp_affineFamily (affineTupleFst k) (affineTupleSnd k) (strictPullback_fst _ _)
      (affineSingle R)

/-- Over spectra the family of derived categories is the base change of the family of modules
along semifree resolutions. -/
theorem exists_isEquivalenceOver_affineModules (hF : Scheme.IsDerivedQCohFamily (qcsSchemes k) L q)
    (hcc : ∀ {A B : Scheme.KFlatTuple (qcsSchemes k)} (φ : A ⟶ B),
      (Scheme.KFlatTuple.proj (P := qcsSchemes k)).IsStronglyCocartesian
        ((Scheme.KFlatTuple.proj (P := qcsSchemes k)).map φ) φ →
        IsCoCartesianEdge q (L.app (op ⦋1⦌) (ComposableArrows.mk₁ φ)))
    (hbc : ∀ {E' : SSet.{u + 1}} (π : E' ⟶ E)
        (q' : E' ⟶ nerve (CommAlgCat.{u} k × FinPtd.{u + 1})),
      IsPullback π q' q (nerveMap ((affineSchemes k).prod (𝟭 FinPtd.{u + 1}))) →
      ∀ L' : nerve (AffineTuple k) ⟶ E', L' ≫ π = nerveMap (affineTupleFst k) ≫ L →
        L' ≫ q' = nerveMap (affineTupleSnd k) →
        IsLocalizationAt (nerveEdges (strictClass ((affineSchemes k).prod (𝟭 FinPtd.{u + 1}))
          (Scheme.KFlatTuple.verticalQuasiIso (qcsSchemes k)))) L')
    (sq : IsPullback θ p q affinesBase)
    (sq₀ : IsPullback θ₀ p₀ (moduleFamilyProj k) (resolvedPoints k ▷ NFin.{u + 1})) :
    ∃ (e : M ⟶ M₀) (L' : nerve (AffineTuple k) ⟶ M) (T₀ : nerve (AffineTuple k) ⟶ M₀),
      IsEquivalenceOver p p₀ e ∧ e ≫ p₀ = p ∧
      L' ≫ θ = nerveMap (affineTupleFst k) ≫ L ∧
      L' ≫ p = nerveMap (affineTupleSnd k) ≫ (affinePairs k).hom ∧
      T₀ ≫ θ₀ = affineTupleFamily k ∧
      T₀ ≫ p₀ = nerveMap (affineTupleSnd k) ≫ (affinePairs k).hom ∧
      AreNaturallyEquivalentOver (p₀ ≫ (affinePairs k).inv) (L' ≫ e) T₀ := by
  have hM : IsCoCartesianFamily (moduleFamilyProj k) := isCoCartesianFamily_moduleFamilyProj k
  have hq := hF.isCoCartesianFibration
  have hLq := hF.comp_proj
  have hp := isCoCartesianFamily_affinesBase hF sq
  have hp₀ := IsCoCartesianFamily.of_isPullback sq₀ hM
  have sqB : IsPullback θ (p ≫ (affinePairs k).inv) q
      (nerveMap ((affineSchemes k).prod (𝟭 FinPtd.{u + 1}))) :=
    sq.of_iso (Iso.refl _) (Iso.refl _) (affinePairs k).symm (Iso.refl _) (by simp) (by simp)
      (by simp) (by simp [affinesBase_eq])
  have sqB₀ : IsPullback θ₀ (p₀ ≫ (affinePairs k).inv) (moduleFamilyProj k)
      ((affinePairs k).hom ≫ resolvedPoints k ▷ NFin.{u + 1}) :=
    sq₀.of_iso (Iso.refl _) (Iso.refl _) (affinePairs k).symm (Iso.refl _) (by simp) (by simp)
      (by simp) (by simp)
  let L' : nerve (AffineTuple k) ⟶ M := sqB.lift (nerveMap (affineTupleFst k) ≫ L)
    (nerveMap (affineTupleSnd k)) (by
      rw [Category.assoc, hLq]
      exact congrArg nerveMap (strictPullback_fst _ _))
  let T₀ : nerve (AffineTuple k) ⟶ M₀ := sqB₀.lift (affineTupleFamily k)
    (nerveMap (affineTupleSnd k)) (affineTupleFamily_proj k)
  have hL'θ : L' ≫ θ = nerveMap (affineTupleFst k) ≫ L := sqB.lift_fst _ _ _
  have hL'p : L' ≫ p ≫ (affinePairs k).inv = nerveMap (affineTupleSnd k) := sqB.lift_snd _ _ _
  have hTθ : T₀ ≫ θ₀ = affineTupleFamily k := sqB₀.lift_fst _ _ _
  have hTp : T₀ ≫ p₀ ≫ (affinePairs k).inv = nerveMap (affineTupleSnd k) :=
    sqB₀.lift_snd _ _ _
  have hloc := hbc θ _ sqB L' hL'θ hL'p
  obtain ⟨e, hep, hco, hover⟩ := exists_affineComparison hM.1 hq hcc sqB sqB₀ (L := L)
    hL'θ hL'p hTθ hTp hloc
  have hepB : e ≫ p₀ = p := by simpa using congrArg (· ≫ (affinePairs k).hom) hep
  refine ⟨e, L', T₀, isEquivalenceOver_of_fibre_one hp hp₀ hepB (fun x hx => ?_)
      (fun s => ?_),
    hepB, hL'θ, by simpa using congrArg (· ≫ (affinePairs k).hom) hL'p, hTθ,
    by simpa using congrArg (· ≫ (affinePairs k).hom) hTp, hover⟩
  · have := Monadicity.isCoCartesianEdge_comp_iso (affinePairs k).hom
      (hco x (Monadicity.isCoCartesianEdge_comp_iso (affinePairs k).inv hx))
    simpa using this
  obtain ⟨R, rfl⟩ := nerveEquiv.symm.surjective s
  let i : CommAlgCat.{u} k × FinPtd.{u + 1} := (R, FinPtd.of.{u + 1} 1)
  let v : (nerve (CommAlgCat.{u} k) ⊗ NFin.{u + 1} : SSet.{u + 1}) _⦋0⦌ :=
    (nerveEquiv.symm R, NFin.pt 1)
  have hv : v = (affinePairs k).hom.app (op ⦋0⦌) (nerveEquiv.symm i) :=
    Prod.ext (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)
  have hconst : nerveMap ((Functor.const _).obj i) ≫ (affinePairs k).hom =
      (SSet.const v : nerve
        (isKFlatQuasicoherent ((affineSchemes k).obj R).unop.obj.left).FullSubcategory ⟶ _) := by
    exact ((congrArg (· ≫ _) (nerveMap_const i)).trans (SSet.const_comp _ _)).trans
      (congrArg SSet.const hv.symm)
  have := hp.1.1
  have := hp₀.1.1
  let J := nerveMap (affineSingle R)
  have hJs : (J ≫ L') ≫ p = SSet.const v := by
    refine Eq.trans ?_ hconst
    have h := congrArg (fun φ => J ≫ φ ≫ (affinePairs k).hom) hL'p
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h ⊢
    exact h.trans rfl
  have hJ₀ : (J ≫ T₀) ≫ p₀ = SSet.const v := by
    refine Eq.trans ?_ hconst
    have h := congrArg (fun φ => J ≫ φ ≫ (affinePairs k).hom) hTp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h ⊢
    exact h.trans rfl
  let m : nerve _ ⟶ (fibre p v : SSet.{u + 1}) := Subcomplex.lift (J ≫ L')
    (range_le_fibre _ _ _ hJs)
  let n : nerve _ ⟶ (fibre p₀ v : SSet.{u + 1}) :=
    Subcomplex.lift (J ≫ T₀) (range_le_fibre _ _ _ hJ₀)
  have hm := isLocalizationAt_affineSingle_sheaves hF sq hL'θ R (m := m)
    (Subcomplex.lift_ι _ _)
  have hn := isLocalizationAt_affineSingle_modules sq₀ hTθ R (n := n) (Subcomplex.lift_ι _ _)
  have hmn : AreNaturallyEquivalent (m ≫ InfinityCat.fibreMap e hepB v) n := by
    have hi : IsIso (affinePairs k).inv := inferInstance
    obtain ⟨H, h₀, h₁, hHp, hH⟩ := hover.exists_invertibleTransformation
    refine areNaturallyEquivalent_fibre (q := p₀) (J ▷ Δ[1] ≫ H) ?_ ?_ ?_ fun x => ?_
    · rw [ι₀_comp_assoc, h₀, Category.assoc, Straightening.fibreMap_ι,
        Subcomplex.lift_ι_assoc,
        Category.assoc]
    · rw [ι₁_comp_assoc, h₁, Subcomplex.lift_ι]
    · rw [Category.assoc]
      have h := congrArg (fun φ => φ ≫ (affinePairs k).hom) hHp
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
      rw [h, hepB, whiskerRight_fst_assoc, ← Category.assoc J, hJs, comp_const]
    · rw [lift_whiskerRight_assoc, SSet.const_comp]
      exact hH (J.app _ x)
  have := quasicategory_fibre p v
  have := quasicategory_fibre p₀ v
  obtain ⟨T, hT, hmT⟩ := exists_isEquivalence_of_isLocalizationAt hm hn
  exact hT.of_areNaturallyEquivalent (areNaturallyEquivalent_of_natEquiv (natEquiv_of_comp hm
    inferInstance (natEquiv_trans hmT (natEquiv_symm (natEquiv_of_areNaturallyEquivalent hmn)))))

variable (k) in
/-- There is a family of derived categories of quasi-coherent sheaves whose base changes to
spectra are equivalent to the family of modules along semifree resolutions, compatibly with the
tuples of K-flat complexes. -/
theorem exists_isDerivedQCohFamily_affineModules :
    ∃ (E : SSet.{u + 1}) (L : nerve (Scheme.KFlatTuple (qcsSchemes k)) ⟶ E)
      (q : E ⟶ Scheme.operatorBase (qcsSchemes k)),
      Scheme.IsDerivedQCohFamily (qcsSchemes k) L q ∧
      ∀ {M M₀ : SSet.{u + 1}} {θ : M ⟶ E}
          {p : M ⟶ nerve (CommAlgCat.{u} k) ⊗ NFin.{u + 1}},
        IsPullback θ p q affinesBase →
        ∀ {θ₀ : M₀ ⟶ moduleFamily k}
            {p₀ : M₀ ⟶ nerve (CommAlgCat.{u} k) ⊗ NFin.{u + 1}},
          IsPullback θ₀ p₀ (moduleFamilyProj k) (resolvedPoints k ▷ NFin.{u + 1}) →
          ∃ (e : M ⟶ M₀) (L' : nerve (AffineTuple k) ⟶ M)
            (T₀ : nerve (AffineTuple k) ⟶ M₀),
            IsEquivalenceOver p p₀ e ∧ e ≫ p₀ = p ∧
            L' ≫ θ = nerveMap (affineTupleFst k) ≫ L ∧
            L' ≫ p = nerveMap (affineTupleSnd k) ≫ (affinePairs k).hom ∧
            T₀ ≫ θ₀ = affineTupleFamily k ∧
            T₀ ≫ p₀ = nerveMap (affineTupleSnd k) ≫ (affinePairs k).hom ∧
            AreNaturallyEquivalentOver (p₀ ≫ (affinePairs k).inv) (L' ≫ e) T₀ := by
  obtain ⟨E, L, q, hE, -, hLq, hL, hcc, -, hbc⟩ := exists_localization_over_large_baseChange
    (fun A {_} f => Scheme.KFlatTuple.exists_isStronglyCocartesian A f)
    (Scheme.KFlatTuple.isStableVertical_verticalQuasiIso (P := qcsSchemes k))
    (𝟙 (nerve ((qcsSchemes k).FullSubcategoryᵒᵖ × FinPtd.{u + 1})))
  rw [Category.comp_id] at hLq
  have hF : Scheme.IsDerivedQCohFamily (qcsSchemes k) L q :=
    ⟨hLq, (Scheme.KFlatTuple.isLocalizationAt_verticalQuasiIso_iff _ L).1 hL⟩
  refine ⟨E, L, q, hF, fun sq _ _ sq₀ =>
    exists_isEquivalenceOver_affineModules hF hcc ?_ sq sq₀⟩
  intro E' π q' hsq
  exact hbc _ π q' (by rw [Category.comp_id]; exact hsq)

end DerivedGeometry
