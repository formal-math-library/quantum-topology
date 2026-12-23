import Canon.Lemmas.DerivedGeometry.Cells.ExtensionFibration
import Canon.Lemmas.DerivedGeometry.Cells.Semifree
import Canon.Lemmas.DerivedGeometry.EtaleLift.ModelEdge
import Canon.Lemmas.DerivedGeometry.EtaleLift.PointsInvertible
import Canon.Lemmas.DerivedGeometry.EtaleLift.SplitDerivation
import Canon.Lemmas.DerivedGeometry.EtaleLift.SquareHomotopy
import Canon.Lemmas.DerivedGeometry.EtaleLift.SquareZeroTests
import Canon.Lemmas.DerivedGeometry.EtaleLift.TestTransfer

/-!
# A zero cotangent complex makes derivation tests null

Let `E` be a cell extension of a semifree algebra `R` and `D` a test on it.  If the derivation of
animated algebras that the split extension of the test gives agrees with the zero section, the
maps to `T ⊕ N[j]` of `D` and of the zero test are homotopic under `R`, so `D` is null.  This
agreement holds when `E` models a map with a zero cotangent complex.

## Main results

* `DerivedGeometry.exists_path_testHom_of_sectionsAgree`: the homotopy.
* `DerivedGeometry.nullTests_of_sectionsAgree`: the tests are null when the sections agree.
* `DerivedGeometry.nullTests_of_isZero_cotangentComplex`: the tests are null in every degree when
  the cotangent complex is zero.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  TrivSqZeroExt CommDGAlgCat

noncomputable section

namespace DerivedGeometry

open DerivationShape Prism

/-- A square of functors to Kan complexes with invertible sides is invertible. -/
theorem isIso_arrowClasses_map {C : Type} [Category.{u} C]
    {a b : Arrow (Cᵒᵖ ⥤ InfinityCat.Kan.{u})} (Q : a ⟶ b)
    (hl : ((ihom (opIndex C)).obj SSet.infinityCategoryOfSpaces.{u}).IsInvertibleEdge
      ((kanPresheaves C).app (op ⦋1⦌) (ComposableArrows.mk₁ Q.left)))
    (hr : ((ihom (opIndex C)).obj SSet.infinityCategoryOfSpaces.{u}).IsInvertibleEdge
      ((kanPresheaves C).app (op ⦋1⦌) (ComposableArrows.mk₁ Q.right))) :
    IsIso ((arrowClasses C).map Q) := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  let e := (nerve.edgeMk Q).map (arrowPresheaves C)
  refine (SSet.isInvertibleEdge_iff_isIso_homMk e).1
    (InfinityCat.isInvertibleEdge_of_components e fun v => ?_)
  obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective v
  have he : (SSet.evalAt _ (SSet.stdSimplex.obj₀Equiv.symm i)).app _ e.edge =
      (kanPresheaves C).app (op ⦋1⦌) ((InfinityCat.arrowsEvaluation _).app (op ⦋1⦌)
        ((SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) :
          (Δ[1] : SSet.{u + 1}) ⟶ Δ[1]).app _ (SSet.yonedaEquiv (𝟙 _)),
          ComposableArrows.mk₁ Q)) :=
    ConcreteCategory.congr_hom (congr_app (SSet.curry_comp_evalAt
      (InfinityCat.arrowsEvaluation _ ≫ kanPresheaves C) _) _) _
  rw [he]
  fin_cases i
  · refine cast (congrArg _ (congrArg _ ?_)) hl
    exact ComposableArrows.ext₁ rfl rfl (by simp; rfl)
  · refine cast (congrArg _ (congrArg _ ?_)) hr
    exact ComposableArrows.ext₁ rfl rfl (by simp; rfl)

variable {k : Type u} [CommRing k]

section Base

variable [Algebra ℚ k] {R : CommDGAlgCat.{u} k} {T : Type u} [CommRing T] [Algebra k T] {N : Type u}
  [AddCommGroup N] [Module k N] [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N]
  [IsScalarTower k T N] {j : ℤ}

/-- A path of maps from a connective algebra into `T ⊕ N[j]` without module part is constant. -/
theorem exists_eq_const_of_map_base (hR : ∀ m : ℤ, m < 0 → ∀ a ∈ R.obj.deg m, a = 0)
    (u : R ⟶ PathForms.obj (squareZeroShift k T N j))
    (hu : u ≫ PathForms.map (squareZeroShiftBase k T N j) = u) :
    ∃ g : R ⟶ squareZeroShift k T N j, u = g ≫ PathForms.const _ := by
  refine ⟨u ≫ PathForms.eval _ 0, ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext
    fun a => ?_))⟩
  let Y := squareZeroShift k T N j
  let p := (PathForms.map (squareZeroShiftBase k T N j)).hom.toAlgHom
  have hp : ∀ a, p (u.hom.toAlgHom a) = u.hom.toAlgHom a := fun a =>
    congrArg (fun f : R ⟶ PathForms.obj Y => f.hom.toAlgHom a) hu
  show u.hom.toAlgHom a =
    (PathForms.const Y).hom.toAlgHom ((PathForms.eval Y 0).hom.toAlgHom (u.hom.toAlgHom a))
  induction a using DirectSum.Decomposition.inductionOn R.obj.deg with
  | zero => simp only [map_zero]
  | add a b ha hb =>
    simp only [map_add]
    exact congrArg₂ (· + ·) ha hb
  | @homogeneous m a =>
    rcases lt_trichotomy m 0 with hm | rfl | hm
    · simp only [hR m hm a.1 a.2, map_zero]
    · let c := (PathForms.eval Y 0).hom.toAlgHom (u.hom.toAlgHom a.1)
      let z := u.hom.toAlgHom a.1 - (PathForms.const Y).hom.toAlgHom c
      have hz : z ∈ (PathForms.obj Y).obj.deg 0 :=
        sub_mem (u.hom.map_mem a.2)
          ((PathForms.const Y).hom.map_mem ((PathForms.eval Y 0).hom.map_mem (u.hom.map_mem a.2)))
      have hz0 : (PathForms.eval Y 0).hom.toAlgHom z = 0 := by
        erw [map_sub, PathForms.eval_const, sub_self]
      have hpz : p z = z := by
        show p (u.hom.toAlgHom a.1 - _) = _
        rw [map_sub, hp]
        refine congrArg₂ (· - ·) rfl ?_
        refine (PathForms.map_const _ _).trans (congrArg _ ?_)
        show (squareZeroShiftBase k T N j).hom.toAlgHom _ = _
        refine Eq.trans ?_ (congrArg (PathForms.eval Y 0).hom.toAlgHom (hp a.1))
        exact (PathForms.eval_map _ _ _).symm
      have hdz : (PathForms.obj Y).obj.d z = 0 := by
        erw [map_sub, ← (PathForms.const Y).hom.map_d, ← u.hom.map_d,
          hR _ (by omega) _ (R.obj.d_mem a.2), map_zero, ← (PathForms.eval Y 0).hom.map_d,
          ← u.hom.map_d, hR _ (by omega) _ (R.obj.d_mem a.2), map_zero, map_zero, sub_eq_zero]
      obtain ⟨w, hw, -, hwz⟩ := PathForms.exists_primitive_of_eval_zero hz hz0 hdz
      refine sub_eq_zero.1 ?_
      show z = 0
      rw [← hpz, ← hwz]
      erw [(PathForms.map _).hom.map_d, map_base_eq_zero_of_pos (by omega) hw, map_zero]
    · rw [← hp, map_base_eq_zero_of_pos hm (u.hom.map_mem a.2), map_zero]
      exact (map_zero (PathForms.const Y).hom.toAlgHom).symm

end Base

omit [CommRing k] in
/-- A functor with equal values on two maps has equal values on maps that differ from them by fixed
maps on the two sides, as soon as one of these goes to an isomorphism. -/
theorem map_eq_of_comp_eq {X Y : Type*} [Category X] [Category Y] (F : X ⥤ Y) {a b c a' b' : X}
    {p p' : a ⟶ b} (q : b ⟶ c) (hq : IsIso (F.map q)) (l : a ⟶ a') {m m' : a' ⟶ b'} (r : b' ⟶ c)
    (e : p ≫ q = l ≫ m ≫ r) (e' : p' ≫ q = l ≫ m' ≫ r) (h : F.map m = F.map m') :
    F.map p = F.map p' := by
  have := hq
  rw [← cancel_mono (F.map q), ← F.map_comp, ← F.map_comp, e, e']
  simp only [F.map_comp, h]

variable [Algebra ℚ k] {R : SemifreeObj k} (E : CellExtension R.1) {T : Type u} [CommRing T]
  [Algebra k T] {ε : E.total.obj.carrier →ₐ[k] T}
  (hε₀ : ∀ n : ℤ, n ≠ 0 → ∀ x ∈ E.total.obj.deg n, ε x = 0)
  (hεd : ∀ x, ε (E.total.obj.d x) = 0)

/-- The strict derivation of a test. -/
abbrev testDerivation {N : Type u} [AddCommGroup N] [Module k N] [Module T N]
    [IsScalarTower k T N] {j : ℤ} {D : E.total.obj.carrier →ₗ[k] N}
    (hD : IsDerivationInto E.incl ε D j) (hDd : ∀ x, D (E.total.obj.d x) = 0) :
    StrictDerivation k :=
  splitStrictDerivation E.incl (augmentedShiftBase_fst hε₀ hεd)
    (augmentedShiftFst_mul_eq_zero hε₀ hεd) (testSection_fst hε₀ hεd hD hDd)
    (comp_testSection hε₀ hεd hD hDd)

/-- **The homotopy of a test whose sections agree.** -/
theorem exists_path_testHom_of_sectionsAgree (hT : InfinityCat.IsEquivalence (toAnimated k))
    {N : Type u} [AddCommGroup N] [Module k N] [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N]
    [IsScalarTower k T N] {j : ℤ} (hj : 0 ≤ j) {D : E.total.obj.carrier →ₗ[k] N}
    (hD : IsDerivationInto E.incl ε D j) (hDd : ∀ x, D (E.total.obj.d x) = 0)
    (hS : SectionsAgree (collapse ≫ (testDerivation E hε₀ hεd hD hDd).shapeDiagram)) :
    ∃ H : E.total ⟶ PathForms.obj (squareZeroShift k T N j),
      E.incl ≫ H = E.incl ≫ testHom hε₀ hεd hD hDd ≫ PathForms.const _ ∧
        (∀ x, (PathForms.eval _ 0).hom.toAlgHom (H.hom.toAlgHom x) =
          (inl (ε x) : TrivSqZeroExt T N)) ∧
        H ≫ PathForms.eval _ 1 = testHom hε₀ hεd hD hDd := by
  let B : SemifreeObj k := ⟨E.total, CellExtension.isSemifree_total E R.2⟩
  let Y := squareZeroShift k T N j
  let s₀ := augmentedShiftBase (ε := ε) (N := N) (j := j) hε₀ hεd
  let g := augmentedShiftMap N j hε₀ hεd
  let F₀ : E.total ⟶ Y := s₀ ≫ g
  let F₁ : E.total ⟶ Y := testHom hε₀ hεd hD hDd
  have hR : ∀ m : ℤ, m < 0 → ∀ a ∈ R.1.obj.deg m, a = 0 := fun m hm a ha =>
    (FreeGenerators.nonempty_of_isSemifree R.2).some.eq_zero_of_neg hm ha
  have hY : ∀ m : ℤ, m < 0 → ∀ a ∈ Y.obj.deg m, a = 0 := fun m hm a ha =>
    TrivSqZeroExt.ext (ha.1 hm.ne) (ha.2 (by omega))
  have hF : E.incl ≫ F₀ = E.incl ≫ F₁ := by
    rw [← Category.assoc, ← comp_testSection hε₀ hεd hD hDd, Category.assoc,
      testSection_map]
  let Z : SemifreeObj k := ⟨semifreeResolution Y, isSemifree_semifreeResolution Y⟩
  let q : Z.1 ⟶ Y := resolutionProj Y
  have hsurj := surjective_resolutionProj Y hY
  have hker := resolutionProj_exists_primitive Y
  obtain ⟨ρ, hρ⟩ := exists_map_over (X := R) (Y := Z) hsurj hker (E.incl ≫ F₁)
  have lift : ∀ F : E.total ⟶ Y, E.incl ≫ F = E.incl ≫ F₁ →
      ∃ h : B.1 ⟶ Z.1, E.incl ≫ h = ρ ∧ h ≫ q = F := fun F hF => by
    exact E.hasSectionLifts hR q
      (fun m b hb => CellExtension.Factorization.exists_proj_eq (fromGround Y) hY m b hb)
      (fun m a ha h₁ h₂ => CellExtension.Factorization.exists_primitive (fromGround Y)
        groundAlgebra_deg_eq_zero m a ha h₁ h₂) ρ F (hρ.trans hF.symm)
  obtain ⟨h₀, h₀R, h₀q⟩ := lift F₀ hF
  obtain ⟨h₁, h₁R, h₁q⟩ := lift F₁ rfl
  let φ : R.1 ⟶ B.1 := E.incl
  let sq : ∀ h : B.1 ⟶ Z.1, φ ≫ h = ρ → (Arrow.mk (homOfMap φ) ⟶ Arrow.mk (homOfMap ρ)) :=
    fun h hh => Arrow.homMk (𝟙 R) (homOfMap h)
      ((Category.id_comp _).trans ((congrArg homOfMap hh.symm).trans (homOfMap_comp φ h)))
  let C := PolynomialAlgebraCat k
  let D' := testDerivation E hε₀ hεd hD hDd
  -- the squares on points, over the derivation
  let Q : Arrow.mk (cyclePointsMap ρ) ⟶ Arrow.mk (cyclePointsMap (E.incl ≫ F₁)) :=
    Arrow.homMk (𝟙 _) (cyclePointsMap q)
      ((Category.id_comp _).trans ((congrArg cyclePointsMap hρ.symm).trans (cyclePointsMap_comp ρ q)))
  have hQ : IsIso ((arrowClasses C).map Q) := by
    refine isIso_arrowClasses_map Q ?_ (isInvertibleEdge_cyclePointsMap q hsurj hker)
    exact InfinityCat.LocalizationExistence.isInvertibleEdge_app _
      (SSet.isInvertibleEdge_nerve_mk₁ (𝟙 _))
  let A : Arrow.mk (cyclePointsMap φ) ⟶ Arrow.mk D'.structureMap :=
    Arrow.homMk (𝟙 _) (splitPairZeroIso s₀ (augmentedShiftFst hε₀ hεd)).inv (Category.id_comp _)
  let δ := splitPairDifferentialsIso (augmentedShiftBase_fst (ε := ε) (N := N) (j := j) hε₀ hεd)
    (augmentedShiftFst_mul_eq_zero hε₀ hεd)
  let Wh := Functor.whiskerRight (NatTrans.op (PolynomialModuleCat.ofDifferentials k)) D'.pair
  have hW : Wh ≫ δ.hom = (splitPairZeroIso s₀ (augmentedShiftFst hε₀ hεd)).hom ≫ cyclePointsMap s₀ :=
    splitPair_zeroSection _ _
  have hψ : (splitPairZeroIso s₀ (augmentedShiftFst hε₀ hεd)).inv ≫ D'.derivation ≫ δ.hom =
      cyclePointsMap (testSection hε₀ hεd hD hDd) :=
    splitStrictDerivation_derivation _ _ _ _ _
  let G : Arrow.mk (D'.structureMap ≫ D'.derivation) ⟶ Arrow.mk (cyclePointsMap (E.incl ≫ F₁)) :=
    Arrow.homMk (𝟙 _) (δ.hom ≫ cyclePointsMap g) (by
      refine (Category.id_comp _).trans ?_
      refine ((congrArg cyclePointsMap ((congrArg (E.incl ≫ ·)
        (testSection_map hε₀ hεd hD hDd).symm).trans (Category.assoc _ _ _).symm)).trans
          ((cyclePointsMap_comp _ _).trans (congrArg (· ≫ _) (cyclePointsMap_comp _ _)))).trans ?_
      refine (congrArg (fun t => (cyclePointsMap E.incl ≫ t) ≫ cyclePointsMap g) hψ).symm.trans ?_
      simp only [Category.assoc]
      exact (Category.assoc _ _ _).symm.trans (by simp only [Category.assoc]; rfl))
  have key : ∀ (x : _ ⟶ _) (s : E.total ⟶ augmentedShift N j hε₀ hεd) (h : B.1 ⟶ Z.1)
      (hh : φ ≫ h = ρ), h ≫ q = s ≫ g →
      (splitPairZeroIso s₀ (augmentedShiftFst hε₀ hεd)).inv ≫ x ≫ δ.hom = cyclePointsMap s →
      ∀ (hx : D'.structureMap ≫ x = D'.structureMap ≫ D'.derivation),
      (semifreePoints k).mapArrow.map (sq h hh) ≫ Q =
        A ≫ (Arrow.homMk (𝟙 _) x ((Category.id_comp _).trans hx.symm) :
          Arrow.mk D'.structureMap ⟶ Arrow.mk (D'.structureMap ≫ D'.derivation)) ≫ G := by
    intro x s h hh hq hs hx
    refine Arrow.hom_ext _ _ ?_ ?_
    · refine (congrArg (· ≫ 𝟙 (cyclePoints R.1)) ((semifreePoints k).map_id R)).trans ?_
      exact (Category.comp_id _).trans
        (((congrArg (𝟙 (cyclePoints R.1) ≫ ·) (Category.id_comp _))).trans
          (Category.id_comp _)).symm
    · refine ((congrArg (· ≫ cyclePointsMap q) (semifreePoints_homOfMap (X := B) (Y := Z) h)).trans
        ((cyclePointsMap_comp h q).symm.trans ((congrArg cyclePointsMap hq).trans
          (cyclePointsMap_comp s g)))).trans ?_
      refine (congrArg (· ≫ cyclePointsMap g) hs).symm.trans ?_
      exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))
  have hclass := D'.arrowClasses_eq_of_sectionsAgree hS
  have hcls : (arrowClasses C).map ((semifreePoints k).mapArrow.map (sq h₁ h₁R)) =
      (arrowClasses C).map ((semifreePoints k).mapArrow.map (sq h₀ h₀R)) :=
    map_eq_of_comp_eq (arrowClasses C) Q hQ A G
      (key D'.derivation _ h₁ h₁R (h₁q.trans (testSection_map hε₀ hεd hD hDd).symm) hψ rfl)
      (key Wh s₀ h₀ h₀R h₀q ((congrArg (_ ≫ ·) hW).trans (Iso.inv_hom_id_assoc _ _))
        D'.structureMap_derivation) hclass
  obtain ⟨H, hHR, hH₀, hH₁⟩ := exists_path_of_squareClass (B := B) φ q (ρ := ρ)
    (E.fibration_mapsPrecomp_incl hR Y) (fun v => by
      obtain ⟨w, hw⟩ := exists_eq_const_of_map_base hR
        (v ≫ (tensorFormsHom (ρ ≫ q)).app (op ⦋1⦌)) (by
          have hb : (ρ ≫ q) ≫ squareZeroShiftBase k T N j = ρ ≫ q := by
            rw [hρ]
            refine ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun r => ?_))
            show (squareZeroShiftBase k T N j).hom.toAlgHom
              ((testHom hε₀ hεd hD hDd).hom.toAlgHom (E.incl.hom.toAlgHom r)) =
              (testHom hε₀ hεd hD hDd).hom.toAlgHom (E.incl.hom.toAlgHom r)
            rw [testHom_apply, hD.map_image, squareZeroShiftBase_apply]
            simp
            rfl
          exact (Category.assoc _ _ _).trans (congrArg (v ≫ ·)
            ((congrArg (fun f : tensorForms R.1 ⟶ tensorForms Y => f.app (op ⦋1⦌))
              (tensorFormsHom_comp (ρ ≫ q) (squareZeroShiftBase k T N j))).symm.trans
              (congrArg (fun f : R.1 ⟶ Y => (tensorFormsHom f).app (op ⦋1⦌)) hb))))
      exact ⟨w, hw⟩)
    (sq h₀ h₀R) (sq h₁ h₁R) rfl rfl (nerveClasses_map_eq_of_semifreePoints hT _ _ hcls.symm)
  refine ⟨H, hHR.trans ?_, fun x => ?_, hH₁.trans h₁q⟩
  · exact congrArg (E.incl ≫ ·) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₁q))
  · exact (congrArg (fun f : E.total ⟶ Y => f.hom.toAlgHom x) (hH₀.trans h₀q)).trans
      (augmentedShiftBase_map_apply hε₀ hεd x)

/-- **Tests whose sections agree are null.** -/
theorem nullTests_of_sectionsAgree (hT : InfinityCat.IsEquivalence (toAnimated k)) {j : ℤ}
    (hj : 0 ≤ j) (hS : ∀ (N : Type u) [AddCommGroup N] [Module k N] [Module T N]
      [IsScalarTower k T N] (D : E.total.obj.carrier →ₗ[k] N)
      (hD : IsDerivationInto E.incl ε D j) (hDd : ∀ x, D (E.total.obj.d x) = 0),
      SectionsAgree (collapse ≫ (testDerivation E hε₀ hεd hD hDd).shapeDiagram)) :
    NullTests E.incl ε j :=
  nullTests_of_homotopy (E.eq_zero_of_neg fun m hm a ha =>
      (FreeGenerators.nonempty_of_isSemifree R.2).some.eq_zero_of_neg hm ha) hε₀ hεd
    fun N _ _ _ _ _ _ D hD hDd =>
      exists_path_testHom_of_sectionsAgree E hε₀ hεd hT hj hD hDd (hS N D hD hDd)

include hε₀ hεd in
/-- **A zero cotangent complex makes the tests null.** -/
theorem nullTests_of_isZero_cotangentComplex (hT : InfinityCat.IsEquivalence (toAnimated k))
    {f : (animatedAlgebraMaps k) _⦋0⦌} {d : (derivationsOf f) _⦋0⦌}
    (hd : IsCotangentComplex f d) (hz : animatedModules.IsZero (derivationsOf.pair d))
    (s : SSet.Edge f (mapModel (Y := ⟨E.total, CellExtension.isSemifree_total E R.2⟩) E.incl))
    (hs : (animatedAlgebraMaps k).IsInvertibleEdge s.edge) {j : ℤ} (hj : 0 ≤ j) :
    NullTests E.incl ε j := by
  refine nullTests_of_sectionsAgree E hε₀ hεd hT hj fun N _ _ _ _ D hD hDd => ?_
  let D' := testDerivation E hε₀ hεd hD hDd
  let z := splitPairZeroIso (augmentedShiftBase (ε := ε) (N := N) (j := j) hε₀ hεd)
    (augmentedShiftFst hε₀ hεd)
  obtain ⟨t, ht⟩ := exists_invertible_edge_mapVertex D'
    (Y := ⟨E.total, CellExtension.isSemifree_total E R.2⟩) E.incl
    (Arrow.isoMk (Iso.refl _) z.symm (Category.id_comp _))
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  obtain ⟨c, hc⟩ := InfinityCat.TwoCells.exists_homMk_eq (E := animatedAlgebraMaps k) (x := f)
    (y := D'.mapVertex)
    (SSet.Truncated.HomotopyCategory.homMk s.toTruncated ≫
      SSet.Truncated.HomotopyCategory.homMk t.toTruncated)
  have hci : (animatedAlgebraMaps k).IsInvertibleEdge c.edge := by
    rw [SSet.isInvertibleEdge_iff_isIso_homMk, hc]
    have := (SSet.isInvertibleEdge_iff_isIso_homMk s).1 hs
    have := (SSet.isInvertibleEdge_iff_isIso_homMk t).1 ht
    infer_instance
  obtain ⟨e, he, hed, -⟩ := D'.exists_rigid_diagramAt
  exact hed ▸ Cotangent.sectionsAgree_of_equivalence hd hz c hci e he

end DerivedGeometry

end
