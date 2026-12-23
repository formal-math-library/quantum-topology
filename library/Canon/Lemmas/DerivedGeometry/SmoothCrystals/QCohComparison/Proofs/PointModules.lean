import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.Proofs.AffineEquivalence
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.Proofs.PointsEquivalence
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.SchemeQCoh
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.QCohComparison.SingleTuples
import Canon.Lemmas.InfinityCat.CoCartesianEndsEquivalent
import Canon.Lemmas.InfinityCat.CoreflectiveAnodyne
import Canon.Lemmas.InfinityCat.ModuleUnit.NerveSquare
import Canon.Lemmas.InfinityCat.SectionsEquivalence

/-!
# The modules of K-flat complexes at the affine points of a scheme

Pulling the K-flat complexes on a quasi-compact separated scheme back to its affine points and
replacing global sections by semifree modules gives coCartesian sections of the family of modules
over the points, and this exhibits the sections at one position as the localisation of the
complexes at quasi-isomorphisms: the derived category of the scheme is the category of coCartesian
sections over the points, and on spectra the family of modules is that of derived categories.

## Main results

* `DerivedGeometry.areNaturallyEquivalentOver_pointModules`, `DerivedGeometry.exists_pointModules`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  InfinityCat InfinityCat.RelativeLocalization SSet CobordismGeneral.Localisation

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}
  (hP : P ≤ qcsSchemes k) (c : CocartesianLifts (Scheme.KFlatTuple.proj (P := qcsSchemes k)))

namespace TuplePoint

omit [CharZero k] in
/-- A strongly coCartesian map is one over its image. -/
theorem isStronglyCocartesian_map {T I : Type*} [Category T] [Category I] (p : T ⥤ I) {i j : I}
    (f : i ⟶ j) {a b : T} (φ : a ⟶ b) (h : p.IsStronglyCocartesian f φ) :
    p.IsStronglyCocartesian (p.map φ) φ := by
  subst_hom_lift p f φ
  exact h

/-- The pullback of a tuple to a point, as a tuple over a spectrum. -/
def toAffineTuple : TuplePoint hP ⥤ AffineTuple k where
  obj z := ⟨⟨(pullback hP c).obj z, (base hP).obj z,
    eqToHom (Functor.congr_obj (pullback_proj hP c) z)⟩,
    Functor.congr_obj (pullback_proj hP c) z, rfl⟩
  map θ := ObjectProperty.homMk
    { left := (pullback hP c).map θ
      right := (base hP).map θ
      w := by
        have e := Functor.congr_hom (pullback_proj hP c) θ
        simp only [Functor.comp_map] at e
        rw [e]
        simp }
  map_id z := ObjectProperty.hom_ext _ (CommaMorphism.ext ((pullback hP c).map_id z)
    ((base hP).map_id z))
  map_comp θ θ' := ObjectProperty.hom_ext _ (CommaMorphism.ext ((pullback hP c).map_comp θ θ')
    ((base hP).map_comp θ θ'))

/-- The simplices of modules of the pullbacks are those of tuples over spectra. -/
theorem toAffineTuple_family :
    nerveMap (toAffineTuple hP c) ≫ affineTupleFamily k = family hP c :=
  (comp_affineFamily (affineTupleFst k) (affineTupleSnd k) (strictPullback_fst _ _)
    (toAffineTuple hP c)).trans rfl

omit [CharZero k] in
/-- The map to the pullback. -/
def toPullback :
    Comma.fst (tupleSchemes hP) (affineSchemes k) ⋙ Scheme.KFlatTuple.ofLE hP ⟶
      pullback hP c where
  app z := c.lift ((arrow hP).obj z)
  naturality _ _ θ := (c.lift_mapLift ((arrow hP).map θ)).symm

end TuplePoint

variable (X : P.FullSubcategory)

/-- The scheme among the quasi-compact separated ones. -/
abbrev qcsScheme : (qcsSchemes k).FullSubcategory :=
  ⟨X.obj, hP _ X.property⟩

omit [CharZero k] in
/-- The homotopy of the pullbacks lies over that of the points. -/
theorem nerveHomotopy_toPullback_proj :
    pointComplexes X ▷ Δ[1] ≫
        nerveHomotopy (Functor.whiskerRight
          (Functor.whiskerLeft (TuplePoint.single hP X) (TuplePoint.toPullback hP c))
          (Scheme.KFlatTuple.proj (P := qcsSchemes k))) =
      ((nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements) ◁
          (SSet.const (NFin.pt.{u + 1} 1) :
            nerve (Scheme.isKFlatQuasicoherent X.obj.left).FullSubcategory ⟶ NFin.{u + 1})) ▷
        Δ[1] ≫ pointsHomotopy (qcsScheme hP X) := by
  let B := (qcsSchemes k).FullSubcategoryᵒᵖ × FinPtd.{u + 1}
  let η : _ ⟶ TuplePoint.single hP X ⋙ TuplePoint.pullback hP c :=
    Functor.whiskerLeft (TuplePoint.single hP X) (TuplePoint.toPullback hP c)
  let β := Functor.whiskerRight η (Scheme.KFlatTuple.proj (P := qcsSchemes k))
  have hobj : ∀ z : PointComplex X,
      ((TuplePoint.single hP X ⋙ TuplePoint.pullback hP c) ⋙
          Scheme.KFlatTuple.proj (P := qcsSchemes k)).obj z =
        ((pointsToAffines (qcsScheme hP X)).obj z.1, FinPtd.of 1) := fun z =>
    Functor.congr_obj (TuplePoint.pullback_proj hP c) ((TuplePoint.single hP X).obj z)
  have happ : ∀ z, β.app z = ((pointsCone (qcsScheme hP X)).app z.1,
      𝟙 (FinPtd.of.{u + 1} 1)) ≫
      eqToHom (hobj z).symm := fun z =>
    (IsHomLift.fac' (Scheme.KFlatTuple.proj (P := qcsSchemes k))
      ((TuplePoint.arrow hP).obj ((TuplePoint.single hP X).obj z)).hom
      (c.lift _)).trans (Category.id_comp _)
  let El := ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements
  let A : PointComplex X ⥤ El := CategoryTheory.Prod.fst _ _
  let one : PointComplex X ⥤ FinPtd.{u + 1} := (Functor.const _).obj (FinPtd.of.{u + 1} 1)
  let S₀ : PointComplex X ⥤ B :=
    Functor.prod' (A ⋙ (Functor.const El).obj (op (qcsScheme hP X))) one
  let S₁ : PointComplex X ⥤ B := Functor.prod' (A ⋙ pointsToAffines (qcsScheme hP X)) one
  let γ : S₀ ⟶ S₁ :=
    { app := fun z => ((pointsCone (qcsScheme hP X)).app z.1, 𝟙 _)
      naturality := fun z w f => Prod.ext
        ((pointsCone (qcsScheme hP X)).naturality f.1) rfl }
  have hβ : nerveHomotopy β = nerveHomotopy γ := by
    refine nerveHomotopy_congr rfl ?_ fun z =>
      (heq_of_eq (happ z)).trans (CategoryTheory.comp_eqToHom_heq _ _)
    refine Eq.trans ?_ (congrArg (TuplePoint.single hP X ⋙ ·)
      (TuplePoint.pullback_proj hP c)) |>.trans rfl
    rfl
  refine (congrArg (pointComplexes X ▷ Δ[1] ≫ ·) hβ).trans ?_
  ext d ⟨⟨s, σ⟩, t⟩
  refine CategoryTheory.Functor.hext (fun l => ?_) fun l l' g => ?_
  · change ((ComposableArrows.mk₁ γ).obj ((stdSimplex.objEquiv t).toOrderHom l)).obj
        (s.obj l, σ.obj l) =
      (((ComposableArrows.mk₁ (pointsCone (qcsScheme hP X))).obj
        ((stdSimplex.objEquiv t).toOrderHom l)).obj (s.obj l), FinPtd.of.{u + 1} 1)
    generalize (stdSimplex.objEquiv t).toOrderHom l = b
    fin_cases b <;> rfl
  · have key : ∀ (b b' : Fin 2) (g : b ⟶ b') (i i' : PointComplex X) (f : i ⟶ i'),
        HEq (((ComposableArrows.mk₁ γ).map g).app i ≫
            ((ComposableArrows.mk₁ γ).obj b').map f)
          ((((ComposableArrows.mk₁ (pointsCone (qcsScheme hP X))).map g).app i.1 ≫
            ((ComposableArrows.mk₁ (pointsCone (qcsScheme hP X))).obj b').map f.1,
              𝟙 (FinPtd.of.{u + 1} 1)) :
              (((((ComposableArrows.mk₁ (pointsCone (qcsScheme hP X))).obj b).obj i.1,
                FinPtd.of.{u + 1} 1)) : B) ⟶
              ((((ComposableArrows.mk₁ (pointsCone (qcsScheme hP X))).obj b').obj i'.1,
                FinPtd.of.{u + 1} 1) : B)) := by
      intro b b' g i i' f
      have hle := leOfHom g
      obtain rfl : g = homOfLE hle := Subsingleton.elim _ _
      fin_cases b <;> fin_cases b'
      · exact heq_of_eq (Prod.ext rfl (Category.id_comp _))
      · exact heq_of_eq (Prod.ext rfl (Category.id_comp _))
      · exact absurd hle (by decide)
      · exact heq_of_eq (Prod.ext rfl (Category.id_comp _))
    exact key _ _ _ (s.obj l, σ.obj l) (s.obj l', σ.obj l') (s.map g, σ.map g)

/-- The algebras of the points of a scheme. -/
abbrev elementAlgebras :
    ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements ⥤ CommAlgCat.{u} k :=
  CategoryOfElements.π _

/-- **The modules of complexes at the affine points.**  Under transport `G` to the affine points
and an equivalence over spectra to the family of modules along semifree resolutions, the K-flat
complexes on a scheme go to the family of their pullbacks. -/
theorem areNaturallyEquivalentOver_pointModules {E M M₀ : SSet.{u + 1}}
    {L : nerve (Scheme.KFlatTuple (qcsSchemes k)) ⟶ E}
    {q : E ⟶ Scheme.operatorBase (qcsSchemes k)}
    (hF : Scheme.IsDerivedQCohFamily (qcsSchemes k) L q)
    {θ : M ⟶ E} {θ₀ : M₀ ⟶ moduleFamily k} {e : M ⟶ M₀}
    {p₀ : M₀ ⟶ nerve (CommAlgCat.{u} k) ⊗ NFin.{u + 1}}
    (sq : IsPullback θ (e ≫ p₀) q (affinesBase (k := k)))
    (sq₀ : IsPullback θ₀ p₀ (moduleFamilyProj k) (resolvedPoints k ▷ NFin.{u + 1}))
    {L' : nerve (AffineTuple k) ⟶ M} {T₀ : nerve (AffineTuple k) ⟶ M₀}
    (hL'θ : L' ≫ θ = nerveMap (affineTupleFst k) ≫ L)
    (hL'p : L' ≫ e ≫ p₀ = nerveMap (affineTupleSnd k) ≫ (affinePairs k).hom)
    (hTθ : T₀ ≫ θ₀ = affineTupleFamily k)
    (hover : AreNaturallyEquivalentOver (p₀ ≫ (affinePairs k).inv) (L' ≫ e) T₀)
    {G : (Scheme.schemeFibre q (qcsScheme hP X) : SSet.{u + 1}) ⟶
      (coCartesianSections q (pointsBase (qcsScheme hP X)) : SSet.{u + 1})}
    {h : (nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements ⊗
      (Scheme.schemeFibre q (qcsScheme hP X) : SSet.{u + 1})) ⊗ Δ[1] ⟶ E}
    (hG : G ≫ coCartesianSectionsProj q (pointsBase (qcsScheme hP X)) =
      Scheme.schemeFibreProj q (qcsScheme hP X))
    (hGh : familyOf G = ι₁ ≫ h)
    (hh₀ : ι₀ ≫ h = snd _ _ ≫ (Scheme.schemeFibre q (qcsScheme hP X)).ι)
    (hhq : h ≫ q = (_ ◁ Scheme.schemeFibreProj q (qcsScheme hP X)) ▷ Δ[1] ≫
      pointsHomotopy (qcsScheme hP X))
    (hhe : ∀ x, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ h)))
    {τ : (coCartesianSections q (pointsBase (qcsScheme hP X)) : SSet.{u + 1}) ⟶
      (coCartesianSections (moduleFamilyProj k)
        ((nerveMap (elementAlgebras X) ≫ resolvedPoints k) ▷ NFin.{u + 1}) : SSet.{u + 1})}
    (hτf : ∀ {Y : SSet.{u + 1}}
      (a : Y ⟶ (coCartesianSections q (pointsBase (qcsScheme hP X)) : SSet.{u + 1})),
      ∃ w : (nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements : SSet.{u + 1}) ⊗
          Y ⟶ M,
        familyOf a = w ≫ θ ∧
        w ≫ e ≫ p₀ = _ ◁ (a ≫ coCartesianSectionsProj q (pointsBase (qcsScheme hP X))) ≫
          nerveMap (elementAlgebras X) ▷ NFin.{u + 1} ∧
        familyOf (a ≫ τ) = w ≫ e ≫ θ₀)
    {m : nerve (Scheme.isKFlatQuasicoherent X.obj.left).FullSubcategory ⟶
      (Scheme.schemeFibre q (qcsScheme hP X) : SSet.{u + 1})}
    (hmι : m ≫ (Scheme.schemeFibre q (qcsScheme hP X)).ι =
      nerveMap (Scheme.KFlatTuple.single (qcsScheme hP X)) ≫ L)
    (hmp : m ≫ Scheme.schemeFibreProj q (qcsScheme hP X) = SSet.const (NFin.pt 1)) :
    AreNaturallyEquivalentOver (moduleFamilyProj k) (familyOf (m ≫ G ≫ τ))
      (pointComplexes X ≫ nerveMap (TuplePoint.single hP X) ≫ TuplePoint.family hP c) := by
  have hq := hF.isCoCartesianFibration
  have hM : IsCoCartesianFibration (moduleFamilyProj k) :=
    (isCoCartesianFamily_moduleFamilyProj k).1
  have : Quasicategory E := hF.isLocalization.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (Scheme.operatorBase (qcsSchemes k)) :=
    inferInstanceAs (Quasicategory (nerve ((qcsSchemes k).FullSubcategoryᵒᵖ × FinPtd.{u + 1})))
  have : Quasicategory (nerve (CommAlgCat.{u} k) ⊗ NFin.{u + 1} : SSet.{u + 1}) :=
    quasicategory_tensor_NFin _
  have := hq.1
  have := hM.1
  have := (hq.of_isPullback sq).1
  let w' := pointComplexes X ≫
    nerveMap (TuplePoint.single hP X ⋙ TuplePoint.toAffineTuple hP c) ≫ L'
  obtain ⟨w, hwθ', hwp', hwτ⟩ := hτf (m ≫ G)
  have hwθ : w ≫ θ = _ ◁ m ≫ ι₁ ≫ h := by
    rw [← hwθ', familyOf_comp, hGh]
  have hw'θ : w' ≫ θ = pointComplexes X ≫
      nerveMap (TuplePoint.single hP X ⋙ TuplePoint.pullback hP c) ≫ L := by
    simp only [w', Category.assoc]
    rw [hL'θ]
    rfl
  have hwp : w ≫ e ≫ p₀ = _ ◁ SSet.const (NFin.pt 1) ≫
      nerveMap (elementAlgebras X) ▷
        NFin.{u + 1} := by
    rw [hwp', Category.assoc m G, hG, hmp]
  have hw'p : w' ≫ e ≫ p₀ = _ ◁ SSet.const (NFin.pt 1) ≫
      nerveMap (elementAlgebras X) ▷
        NFin.{u + 1} := by
    simp only [w', Category.assoc]
    rw [hL'p]
    rfl
  let a := (_ ◁ m) ▷ Δ[1] ≫ h
  let b := pointComplexes X ▷ Δ[1] ≫
    nerveHomotopy (Functor.whiskerLeft (TuplePoint.single hP X)
      (TuplePoint.toPullback hP c)) ≫ L
  have hab : a ≫ q = b ≫ q := by
    simp only [a, b, Category.assoc]
    rw [hhq, hF.comp_proj, nerveHomotopy_whiskerRight, nerveHomotopy_toPullback_proj,
      ← comp_whiskerRight_assoc, ← MonoidalCategory.whiskerLeft_comp, hmp]
  have hends : AreNaturallyEquivalentOver q (ι₁ ≫ a) (ι₁ ≫ b) := by
    refine hq.areNaturallyEquivalentOver_ends a b hab (fun x => ?_) (fun x => ?_) ?_
    · rw [← Category.assoc, lift_whiskerRight, SSet.const_comp]
      exact hhe _
    · rw [← Category.assoc, lift_whiskerRight, SSet.const_comp, ← Category.assoc,
        SSet.yonedaEquiv_comp]
      obtain ⟨z, hz⟩ := nerveEquiv.symm.surjective ((pointComplexes X).app _ x)
      rw [← hz, component_nerveHomotopy]
      exact RelativeLocalization.isCoCartesianEdge_app_mk₁
        (fun A _ f => Scheme.KFlatTuple.exists_isStronglyCocartesian A f)
        Scheme.KFlatTuple.isStableVertical_verticalQuasiIso hF.comp_proj
        ((Scheme.KFlatTuple.isLocalizationAt_verticalQuasiIso_iff _ L).2 hF.isLocalization) _
        (TuplePoint.isStronglyCocartesian_map _ _ _ (c.cocartesian _))
    · have e₀ : ι₀ ≫ a = ι₀ ≫ b := by
        simp only [a, b]
        rw [ι₀_comp_assoc, hh₀, ι₀_comp_assoc, ι₀_nerveHomotopy_assoc,
          whiskerLeft_snd_assoc,
          hmι]
        rfl
      rw [e₀]
      exact CatTransfer.areNaturallyEquivalentOver_rfl _
  have hends' : AreNaturallyEquivalentOver q (w ≫ θ) (w' ≫ θ) := by
    refine (congrArg₂ (AreNaturallyEquivalentOver q) ?_ ?_).mp hends
    · rw [hwθ, ι₁_comp_assoc]
    · rw [hw'θ, ι₁_comp_assoc, ι₁_nerveHomotopy_assoc]
  have hw : AreNaturallyEquivalentOver (e ≫ p₀) w w' :=
    areNaturallyEquivalentOver_of_isPullback sq hq (hwp.trans hw'p.symm) hends'
  have h₁ : AreNaturallyEquivalentOver (moduleFamilyProj k) (w ≫ e ≫ θ₀)
      (w' ≫ e ≫ θ₀) :=
    hw.comp_of_comm (e ≫ θ₀) (resolvedPoints k ▷ NFin.{u + 1}) (by
      rw [Category.assoc, sq₀.w, Category.assoc])
  have h₂ : AreNaturallyEquivalentOver (moduleFamilyProj k) (w' ≫ e ≫ θ₀)
      (pointComplexes X ≫ nerveMap (TuplePoint.single hP X) ≫ TuplePoint.family hP c) := by
    have h₃ := CatTransfer.areNaturallyEquivalentOver_comp_left
      (pointComplexes X ≫ nerveMap (TuplePoint.single hP X ⋙ TuplePoint.toAffineTuple hP c))
      (hover.comp_of_comm θ₀ ((affinePairs k).hom ≫ resolvedPoints k ▷ NFin.{u + 1}) (by
        rw [sq₀.w, Category.assoc, Iso.inv_hom_id_assoc]))
    refine (congrArg₂ (AreNaturallyEquivalentOver (moduleFamilyProj k)) ?_ ?_).mp h₃
    · simp only [w', Category.assoc]
    · rw [Category.assoc, hTθ, ← TuplePoint.toAffineTuple_family]
      exact congrArg (pointComplexes X ≫ ·) (Category.assoc (nerveMap (TuplePoint.single hP X))
        (nerveMap (TuplePoint.toAffineTuple hP c)) (affineTupleFamily k))
  exact (congrArg (AreNaturallyEquivalentOver (moduleFamilyProj k) · _)
    ((congrArg familyOf (Category.assoc m G τ).symm).trans hwτ)).mpr
      (CatTransfer.areNaturallyEquivalentOver_trans hM h₁ h₂)

variable (k) in
/-- **The modules at the affine points.**  The complexes on the scheme give coCartesian sections
with the family of their pullbacks, and localise at quasi-isomorphisms to the sections at one
position. -/
theorem exists_pointModules :
    ∃ (m : nerve (Scheme.isKFlatQuasicoherent X.obj.left).FullSubcategory ⟶
        (coCartesianSections (moduleFamilyProj k)
          ((nerveMap (elementAlgebras X) ≫ resolvedPoints k) ▷ NFin.{u + 1}) : SSet.{u + 1})),
      m ≫ coCartesianSectionsProj (moduleFamilyProj k)
          ((nerveMap (elementAlgebras X) ≫ resolvedPoints k) ▷ NFin.{u + 1}) =
            SSet.const (NFin.pt 1) ∧
      AreNaturallyEquivalentOver (moduleFamilyProj k) (familyOf m)
        (pointComplexes X ≫ nerveMap (TuplePoint.single hP X) ≫ TuplePoint.family hP c) ∧
      ∀ n : nerve (Scheme.isKFlatQuasicoherent X.obj.left).FullSubcategory ⟶
          (fibre (coCartesianSectionsProj (moduleFamilyProj k)
            ((nerveMap (elementAlgebras X) ≫ resolvedPoints k) ▷ NFin.{u + 1})) (NFin.pt 1) :
              SSet.{u + 1}),
        n ≫ (fibre _ _).ι = m →
          IsLocalizationAt (nerveEdges (Scheme.kFlatQuasiIso X.obj.left)) n := by
  let X' := qcsScheme hP X
  let El := ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements
  obtain ⟨E, L, q, hF, haff⟩ := exists_isDerivedQCohFamily_affineModules k
  have hq := hF.isCoCartesianFibration
  have hM : IsCoCartesianFibration (moduleFamilyProj k) :=
    (isCoCartesianFamily_moduleFamilyProj k).1
  have : Quasicategory E := hF.isLocalization.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (Scheme.operatorBase (qcsSchemes k)) :=
    inferInstanceAs (Quasicategory (nerve ((qcsSchemes k).FullSubcategoryᵒᵖ × FinPtd.{u + 1})))
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) := quasicategory_tensor_NFin _
  have : Quasicategory (nerve (CommAlgCat.{u} k) ⊗ NFin.{u + 1} : SSet.{u + 1}) :=
    quasicategory_tensor_NFin _
  obtain ⟨M, θ, p, sq⟩ : ∃ M θ p, IsPullback (P := M) θ p q (affinesBase (k := k)) :=
    ⟨_, _, _, IsPullback.of_hasPullback _ _⟩
  obtain ⟨M₀, θ₀, p₀, sq₀⟩ : ∃ M θ p, IsPullback (P := M) θ p (moduleFamilyProj k)
      (resolvedPoints k ▷ NFin.{u + 1}) := ⟨_, _, _, IsPullback.of_hasPullback _ _⟩
  obtain ⟨e, L', T₀, he, hep, hL'θ, hL'p, hTθ, -, hover⟩ := haff sq sq₀
  subst hep
  have hp := hq.of_isPullback sq
  have hp₀ := hM.of_isPullback sq₀
  obtain ⟨-, hec, -⟩ := CatTransfer.exists_inverse_preserving hp hp₀ he
  have := hq.1
  have := hM.1
  have := hp.1
  have := hp₀.1
  -- the complexes in the simplices over the scheme
  have sqS := Scheme.isPullback_schemeFibreProj q X'
  have hsingle : (nerveMap (Scheme.KFlatTuple.single X') ≫ L) ≫ q =
      SSet.const (NFin.pt 1) ≫ Scheme.operatorSlice X' := by
    rw [Category.assoc, hF.comp_proj]
    ext d σ
    refine CategoryTheory.Functor.hext (fun i => rfl) fun i j g => ?_
    exact HEq.rfl
  let m := sqS.lift (nerveMap (Scheme.KFlatTuple.single X') ≫ L) (SSet.const (NFin.pt 1)) hsingle
  have hmι : m ≫ (Scheme.schemeFibre q X').ι = nerveMap (Scheme.KFlatTuple.single X') ≫ L :=
    sqS.lift_fst _ _ _
  have hmp : m ≫ Scheme.schemeFibreProj q X' = SSet.const (NFin.pt 1) := sqS.lift_snd _ _ _
  -- transport to the points and to modules
  obtain ⟨G, h, hG, hGh, hh₀, hhq, hhe⟩ := exists_toPointsSections hq X'
  have hGe := isEquivalence_toPointsSections hF hq hGh hh₀ hhq hhe
  obtain ⟨τ, hτp, hτ, -, hτf⟩ := exists_transferSections hq hM sq sq₀ he
    (fun _ : PUnit.{u + 1} => (nerve El : SSet.{u + 1}))
    (fun _ => nerveMap (elementAlgebras X) ▷ NFin.{u + 1}) (fun _ => pointsBase X')
    (fun _ => pi_affinesBase X')
    (fun _ => (nerveMap (elementAlgebras X) ≫ resolvedPoints k) ▷ NFin.{u + 1})
    fun _ => (comp_whiskerRight _ _ _).symm
  let K := G ≫ τ PUnit.unit
  have hK : K ≫ coCartesianSectionsProj (moduleFamilyProj k)
      ((nerveMap (elementAlgebras X) ≫ resolvedPoints k) ▷ NFin.{u + 1}) =
        Scheme.schemeFibreProj q X' :=
    (Category.assoc _ _ _).trans ((congrArg (G ≫ ·) (hτp _)).trans hG.1)
  have hKe : InfinityCat.IsEquivalence K := hGe.comp (hτ _)
  refine ⟨m ≫ K, ?_, ?_, fun n hn => ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (m ≫ ·) hK).trans hmp)
  · exact areNaturallyEquivalentOver_pointModules hP c X hF sq sq₀ hL'θ hL'p hTθ hover hG.1 hGh
      hh₀ hhq hhe (hτf PUnit.unit) hmι hmp
  · -- the fibre at one position
    have hqS : IsCoCartesianFibration (Scheme.schemeFibreProj q X') := hq.of_isPullback sqS
    have hR : IsCoCartesianFibration (coCartesianSectionsProj (moduleFamilyProj k)
      ((nerveMap (elementAlgebras X) ≫ resolvedPoints k) ▷ NFin.{u + 1})) :=
      hM.isCoCartesianFibration_familiesProj
    have := hqS.1
    have : InnerFibration (coCartesianSectionsProj (moduleFamilyProj k)
      ((nerveMap (elementAlgebras X) ≫ resolvedPoints k) ▷ NFin.{u + 1})) := hR.1
    have hKo := hKe.isEquivalenceOver hqS hR hK
    let n₁ : nerve (Scheme.isKFlatQuasicoherent X.obj.left).FullSubcategory ⟶
        (fibre (Scheme.schemeFibreProj q X') (NFin.pt 1) : SSet.{u + 1}) :=
      Subcomplex.lift m (range_le_fibre _ _ _ hmp)
    have hn₁ : IsLocalizationAt (nerveEdges (Scheme.kFlatQuasiIso X.obj.left)) n₁ := by
      refine isLocalizationAt_of_fibre sqS (w := nerveEquiv.symm
        ((op X', FinPtd.of 1) : (qcsSchemes k).FullSubcategoryᵒᵖ × FinPtd.{u + 1}))
        (ComposableArrows.ext₀ rfl) (hF.isLocalizationAt_modelLocalization X') ?_
      rw [Subcomplex.lift_ι_assoc, hmι]
      exact (hF.modelLocalization_ι X').symm
    have := quasicategory_fibre (Scheme.schemeFibreProj q X') (NFin.pt 1)
    have := quasicategory_fibre (coCartesianSectionsProj (moduleFamilyProj k)
      ((nerveMap (elementAlgebras X) ≫ resolvedPoints k) ▷ NFin.{u + 1})) (NFin.pt 1)
    have e₁ : n = n₁ ≫ InfinityCat.fibreMap K hKo.1 (NFin.pt 1) := by
      refine (cancel_mono (fibre (coCartesianSectionsProj (moduleFamilyProj k)
      ((nerveMap (elementAlgebras X) ≫ resolvedPoints k) ▷ NFin.{u + 1}))
        (NFin.pt 1)).ι).1 (hn.trans ?_)
      rw [Category.assoc, Straightening.fibreMap_ι, Subcomplex.lift_ι_assoc]
    rw [e₁]
    refine isLocalizationAt_comp_of_isEquivalence hn₁ ?_
    exact (hKo.isEquivalence_fibreMap _)

end DerivedGeometry

end
