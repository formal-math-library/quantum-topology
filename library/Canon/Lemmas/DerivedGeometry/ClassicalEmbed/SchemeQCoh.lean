import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.PointsSectionsNatural
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.QCohNatural
import Canon.Lemmas.InfinityCat.SectionsEquivalence

/-!
# The derived categories of schemes and the sheaves on their stacks

Let `q` be a coCartesian family over schemes and pointed finite sets and `qM` a model of the family
of modules with descent along the descent cones, together with an equivalence over algebras and
pointed finite sets between their restrictions to spectra of ordinary algebras.  For a functor `F`
to prestacks with natural maps to it from the points of schemes, universal among maps to derived
stacks, there are symmetric monoidal functors from the simplices over each scheme to the sheaves
on `F X`, natural with respect to derived pullback; they are equivalences where transport to the
affine points is one.

## Main results

* `DerivedGeometry.exists_schemeFibre_qcoh`: the functors, with naturality.
-/

universe u v

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open AlgebraicGeometry

noncomputable section

namespace InfinityCat

/-- The family of a map to coCartesian sections followed by a map of the values. -/
theorem familyOf_postcomp {P Z S S' X X' Y : SSet.{u}} {q : X ⟶ S} {g : P ⊗ Z ⟶ S}
    {q' : X' ⟶ S'}
    {g' : P ⊗ Z ⟶ S'} (f : Y ⟶ (coCartesianSections q g : SSet.{u}))
    {ψ : (coCartesianSections q g : SSet.{u}) ⟶ coCartesianSections q' g'} {θ : X ⟶ X'}
    (hψ : ψ ≫ (coCartesianSections q' g').ι = (coCartesianSections q g).ι ≫
      (ihom P).map θ ▷ Z) :
    familyOf (f ≫ ψ) = familyOf f ≫ θ := by
  rw [familyOf, familyOf, Category.assoc, reassoc_of% hψ, whiskerRight_fst,
    ← MonoidalClosed.uncurry_natural_right]
  simp only [Category.assoc]

end InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The spectra of ordinary algebras in the base of a family over schemes. -/
def affinesBase :
    nerve (CommAlgCat.{u} k) ⊗ NFin.{u + 1} ⟶ Scheme.operatorBase (qcsSchemes k) :=
  nerveMap (ObjectProperty.lift (qcsSchemes k) (algSpec (CommRingCat.of k))
    quasicompactSeparated_algSpec).rightOp ▷ NFin.{u + 1} ≫ operatorPair (qcsSchemes k)

/-- The affine points of a scheme are spectra of their algebras. -/
theorem pi_affinesBase (X : (qcsSchemes k).FullSubcategory) :
    nerveMap (CategoryOfElements.π ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj)) ▷
        NFin.{u + 1} ≫ affinesBase = pointsBase X := by
  rw [affinesBase, pointsBase, ← comp_whiskerRight_assoc]
  rfl

/-- CoCartesian sections of a base change are those over the composite, under a given name. -/
theorem exists_baseChangeSections {M X B B' K Z : SSet.{u + 1}} {θ : M ⟶ X} {p : M ⟶ B'}
    {q : X ⟶ B} {t : B' ⟶ B} (sq : IsPullback θ p q t) (hq : IsCoCartesianFibration q)
    (g : K ⊗ Z ⟶ B') {g' : K ⊗ Z ⟶ B} (h : g ≫ t = g') :
    ∃ ψ : (coCartesianSections p g : SSet.{u + 1}) ⟶ coCartesianSections q g',
      IsIso ψ ∧ ψ ≫ (coCartesianSections q g').ι =
        (coCartesianSections p g).ι ≫ (ihom K).map θ ▷ Z := by
  subst h
  exact exists_isIso_coCartesianSections_of_isPullback sq hq g

/-- An equivalence over `B'` between base changes of two coCartesian fibrations transfers coCartesian
sections over families that factor through `B'`, compatibly with restriction; on families of
sections it is composition with the equivalence. -/
theorem exists_transferSections {X X' B B₁ B' M M' Z : SSet.{u + 1}} [Quasicategory B]
    [Quasicategory B₁] [Quasicategory B'] [Quasicategory Z] {q : X ⟶ B} {q₁ : X' ⟶ B₁}
    {t : B' ⟶ B} {t₁ : B' ⟶ B₁} {θ : M ⟶ X} {θ₁ : M' ⟶ X'} {p : M ⟶ B'} {p' : M' ⟶ B'}
    {e : M ⟶ M'} (hq : IsCoCartesianFibration q) (hq₁ : IsCoCartesianFibration q₁)
    (sq : IsPullback θ p q t) (sq₁ : IsPullback θ₁ p' q₁ t₁) (he : IsEquivalenceOver p p' e)
    {I : Type v} (K : I → SSet.{u + 1}) (g : ∀ i, K i ⊗ Z ⟶ B') (gq : ∀ i, K i ⊗ Z ⟶ B)
    (hgq : ∀ i, g i ≫ t = gq i) (gM : ∀ i, K i ⊗ Z ⟶ B₁) (hgM : ∀ i, g i ≫ t₁ = gM i) :
    ∃ τ : ∀ i, (coCartesianSections q (gq i) : SSet.{u + 1}) ⟶ coCartesianSections q₁ (gM i),
      (∀ i, τ i ≫ coCartesianSectionsProj q₁ (gM i) = coCartesianSectionsProj q (gq i)) ∧
      (∀ i, InfinityCat.IsEquivalence (τ i)) ∧
      (∀ i i' (a : K i' ⟶ K i) (_ : a ▷ Z ≫ g i = g i') (hq' : a ▷ Z ≫ gq i = gq i')
        (hM' : a ▷ Z ≫ gM i = gM i'),
        coCartesianSectionsRestrictTo q a hq' ≫ τ i' =
          τ i ≫ coCartesianSectionsRestrictTo q₁ a hM') ∧
      ∀ i {Y : SSet.{u + 1}} (a : Y ⟶ (coCartesianSections q (gq i) : SSet.{u + 1})),
        ∃ w : K i ⊗ Y ⟶ M, familyOf a = w ≫ θ ∧
          w ≫ p = K i ◁ (a ≫ coCartesianSectionsProj q (gq i)) ≫ g i ∧
          familyOf (a ≫ τ i) = w ≫ e ≫ θ₁ := by
  have hp := hq.of_isPullback sq
  have hp' := hq₁.of_isPullback sq₁
  obtain ⟨heq, hec, -⟩ := CatTransfer.exists_inverse_preserving hp hp' he
  subst heq
  have := hq.1
  have := hq₁.1
  have := hp.1
  have := hp'.1
  choose ψ hψ hψι using fun i => exists_baseChangeSections sq hq (g i) (hgq i)
  choose Ψ hΨι using fun i => exists_coCartesianSections_map (g := g i) hec
  choose ψ' hψ' hψ'ι using fun i => exists_baseChangeSections sq₁ hq₁ (g i) (hgM i)
  refine ⟨fun i => inv (ψ i) ≫ Ψ i ≫ ψ' i, fun i => ?_, fun i => ?_, fun i i' a w hq' hM' => ?_,
    fun i Y a => ⟨familyOf (a ≫ inv (ψ i)), ?_, ?_, ?_⟩⟩
  · rw [Category.assoc, Category.assoc, IsIso.inv_comp_eq, coCartesianSectionsProj,
      reassoc_of% (hψ'ι i), whiskerRight_snd, reassoc_of% (hΨι i), whiskerRight_snd,
      reassoc_of% (hψι i), whiskerRight_snd]
  · have := quasicategory_coCartesianSections_of_innerFibration q (gq i)
    have := quasicategory_coCartesianSections_of_innerFibration q₁ (gM i)
    have := quasicategory_coCartesianSections_of_innerFibration (e ≫ p') (g i)
    have := quasicategory_coCartesianSections_of_innerFibration p' (g i)
    exact (isEquivalence_of_isIso (inv (ψ i))).comp ((isEquivalence_coCartesianSections_map hp' hp
      hec he.isEquivalence_fibreMap (hΨι i)).comp (isEquivalence_of_isIso (ψ' i)))
  · have e₁ : coCartesianSectionsRestrictTo (e ≫ p') a w ≫ ψ i' =
        ψ i ≫ coCartesianSectionsRestrictTo q a hq' :=
      coCartesianSectionsRestrictTo_postcomp _ _ _ (hψι i) (hψι i')
    have e₂ : coCartesianSectionsRestrictTo (e ≫ p') a w ≫ Ψ i' =
        Ψ i ≫ coCartesianSectionsRestrictTo p' a w :=
      coCartesianSectionsRestrictTo_postcomp _ _ _ (hΨι i) (hΨι i')
    have e₃ : coCartesianSectionsRestrictTo p' a w ≫ ψ' i' =
        ψ' i ≫ coCartesianSectionsRestrictTo q₁ a hM' :=
      coCartesianSectionsRestrictTo_postcomp _ _ _ (hψ'ι i) (hψ'ι i')
    have e₁' : coCartesianSectionsRestrictTo q a hq' ≫ inv (ψ i') =
        inv (ψ i) ≫ coCartesianSectionsRestrictTo (e ≫ p') a w := by
      rw [IsIso.comp_inv_eq, Category.assoc, e₁, IsIso.inv_hom_id_assoc]
    rw [reassoc_of% e₁', reassoc_of% e₂, e₃, Category.assoc, Category.assoc]
  · rw [← familyOf_postcomp _ (hψι i), Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  · refine (uncurry_coCartesianFamilies_comp _).trans (congrArg (fun z => _ ◁ z ≫ _) ?_)
    rw [Category.assoc]
    refine congrArg (a ≫ ·) ?_
    rw [IsIso.inv_comp_eq, coCartesianSectionsProj, reassoc_of% (hψι i), whiskerRight_snd]
  · rw [show a ≫ inv (ψ i) ≫ Ψ i ≫ ψ' i = ((a ≫ inv (ψ i)) ≫ Ψ i) ≫ ψ' i by
        simp only [Category.assoc],
      familyOf_postcomp _ (hψ'ι i), familyOf_postcomp _ (hΨι i), Category.assoc]

variable [Algebra ℚ k] {XM : SSet.{u + 1}}
  {qM : XM ⟶ (animatedAlgebras k : SSet.{u + 1}) ⊗ NFin.{u + 1}} {j : moduleFamily k ⟶ XM}
  {E : SSet.{u + 1}} {q : E ⟶ Scheme.operatorBase (qcsSchemes k)}
  {M M' : SSet.{u + 1}} {θ : M ⟶ E} {p : M ⟶ nerve (CommAlgCat.{u} k) ⊗ NFin.{u + 1}}
  {θ' : M' ⟶ XM} {p' : M' ⟶ nerve (CommAlgCat.{u} k) ⊗ NFin.{u + 1}} {e : M ⟶ M'}

/-- **The derived categories of schemes map to the sheaves on their stacks**, symmetric monoidally
and naturally, by equivalences where transport to the affine points is one. -/
theorem exists_schemeFibre_qcoh (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hM : IsCoCartesianFibration (moduleFamilyProj k)) (hqM : IsCoCartesianFibration qM)
    (hj : InfinityCat.IsEquivalence j)
    (hw : j ≫ qM = moduleFamilyProj k ≫ toAnimated k ▷ NFin.{u + 1})
    (hdesc : ∀ c : DescentCone k, InfinityCat.IsEquivalence
      (coCartesianSectionsRestrict qM (c.cone.hom ▷ NFin.{u + 1}) c.inclusion.left))
    (hq : IsCoCartesianFibration q) (sq : IsPullback θ p q affinesBase)
    (sq' : IsPullback θ' p' qM (animatedAlgebras.ofAlgebraFunctor k ▷ NFin.{u + 1}))
    (he : IsEquivalenceOver p p' e)
    (F : Over (Spec (CommRingCat.of k)) ⥤ Prestack k)
    (η : schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _)
    (hη : ∀ X, IsUniversalMapTo IsDerivedStack (η.app X)) :
    ∃ Φ : ∀ X : (qcsSchemes k).FullSubcategory, (Scheme.schemeFibre q X : SSet.{u + 1}) ⟶
        (Prestack.QCohTensor (F.obj X.obj) : SSet.{u + 1}),
      (∀ X, IsSymMonFunctor (Scheme.schemeFibreProj q X) (Prestack.qcohProj (F.obj X.obj))
        (Φ X)) ∧
      (∀ X : (qcsSchemes k).FullSubcategory, (∀ (G : (Scheme.schemeFibre q X : SSet.{u + 1}) ⟶
          (coCartesianSections q (pointsBase X) : SSet.{u + 1}))
        (h : (nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements ⊗
          (Scheme.schemeFibre q X : SSet.{u + 1})) ⊗ Δ[1] ⟶ E),
        familyOf G = ι₁ ≫ h → ι₀ ≫ h = snd _ _ ≫ (Scheme.schemeFibre q X).ι →
        h ≫ q = (_ ◁ Scheme.schemeFibreProj q X) ▷ Δ[1] ≫ pointsHomotopy X →
        (∀ x, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ h))) →
        InfinityCat.IsEquivalence G) → InfinityCat.IsEquivalence (Φ X)) ∧
      ∀ (X Y : (qcsSchemes k).FullSubcategory) (f : Y ⟶ X) G, Scheme.IsSymMonPullback q f G →
        AreNaturallyEquivalentOver (Prestack.qcohProj (F.obj Y.obj)) (G ≫ Φ Y)
          (Φ X ≫ Prestack.pullback (F.map f.hom)) := by
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (nerve (CommAlgCat.{u} k) ⊗ NFin.{u + 1} : SSet.{u + 1}) :=
    quasicategory_tensorObj _ _
  have : Quasicategory (Scheme.operatorBase (qcsSchemes k)) :=
    inferInstanceAs (Quasicategory (nerve ((qcsSchemes k).FullSubcategoryᵒᵖ × FinPtd.{u + 1})))
  have := (hT.whiskerRight NFin.{u + 1}).2.1
  choose Fp h hFs hF hh₀ hhq hhe using fun X : (qcsSchemes k).FullSubcategory =>
    exists_toPointsSections (q := q) hq X
  obtain ⟨τ, hτp, hτ, hτn, -⟩ := exists_transferSections hq hqM sq sq' he
    (fun X : (qcsSchemes k).FullSubcategory => ((schemeOrdinaryPoints k).obj X.obj).left)
    (fun X => nerveMap (CategoryOfElements.π ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj)) ▷
      NFin.{u + 1})
    pointsBase pi_affinesBase (fun X => ((schemeOrdinaryPoints k).obj X.obj).hom ▷ NFin.{u + 1})
    fun _ => (comp_whiskerRight _ _ _).symm
  have hΓ : ∀ {S D : SSet.{u + 1}} [Quasicategory S] {r : D ⟶ S}, IsCoCartesianFibration r →
      ∀ {K : SSet.{u + 1}} (g : K ⊗ NFin.{u + 1} ⟶ S),
        IsCoCartesianFibration (coCartesianSectionsProj r g) :=
    @fun _ _ _ _ hr _ _ => hr.isCoCartesianFibration_familiesProj
  have hA : ∀ X, IsSymMonFunctor (Scheme.schemeFibreProj q X) (coCartesianSectionsProj qM
      (((schemeOrdinaryPoints k).obj X.obj).hom ▷ NFin.{u + 1})) (Fp X ≫ τ X) := fun X => by
    refine ⟨(Category.assoc _ _ _).trans ((congrArg (Fp X ≫ ·) (hτp X)).trans (hFs X).1),
      fun a ha => ?_⟩
    exact (CatTransfer.exists_inverse_preserving (hΓ hq _) (hΓ hqM _)
      ((hτ X).isEquivalenceOver (hΓ hq _) (hΓ hqM _) (hτp X))).2.1 _ ((hFs X).2 a ha)
  obtain ⟨Φ, hΦ, hΦe, hΦn⟩ := exists_qcoh_of_sections hT hM hqM hj hw hdesc
    (fun X : (qcsSchemes k).FullSubcategory => (Scheme.schemeFibre q X : SSet.{u + 1}))
    (fun X => Scheme.schemeFibreProj q X) (fun X => (schemeOrdinaryPoints k).obj X.obj)
    (fun X => F.obj X.obj) (fun X => η.app X.obj) (fun X => hη X.obj)
    (fun X => Fp X ≫ τ X) hA
  refine ⟨Φ, hΦ, fun X hX => hΦe X ((hX _ (h X) (hF X) (hh₀ X) (hhq X) (hhe X)).comp (hτ X)),
    fun X Y f G hG => ?_⟩
  refine hΦn X Y G ((schemeOrdinaryPoints k).map f.hom) (F.map f.hom) (η.naturality f.hom) ?_
  have hn := areNaturallyEquivalentOver_toPointsSections hq f hG (hFs X).1 (hF X) (hh₀ X)
    (hhq X) (hhe X) (hFs Y).1 (hF Y) (hh₀ Y) (hhq Y) (hhe Y)
  have : InnerFibration (coCartesianSectionsProj qM
      (((schemeOrdinaryPoints k).obj Y.obj).hom ▷ NFin.{u + 1})) := (hΓ hqM _).1
  have hn' := CatTransfer.areNaturallyEquivalentOver_comp_right (τ Y) (hτp Y) hn
  have w : nerveMap (pointsPostcomp f) ▷ NFin.{u + 1} ≫
      nerveMap (CategoryOfElements.π ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj)) ▷
        NFin.{u + 1} =
      nerveMap (CategoryOfElements.π ((Scheme.schemePoints (CommRingCat.of k)).obj Y.obj)) ▷
        NFin.{u + 1} := by
    rw [← comp_whiskerRight]
    rfl
  have key := hτn X Y (nerveMap (pointsPostcomp f)) w (pointsPostcomp_pointsBase f)
    ((comp_whiskerRight _ _ _).symm.trans
      (congrArg (· ▷ NFin.{u + 1}) (Over.w ((schemeOrdinaryPoints k).map f.hom))))
  refine (congrArg₂ (AreNaturallyEquivalentOver _) (Category.assoc G (Fp Y) (τ Y)) ?_).mp hn'
  refine (Category.assoc (Fp X) _ (τ Y)).trans ?_
  exact (congrArg (Fp X ≫ ·) key).trans (Category.assoc (Fp X) (τ X) _).symm

end DerivedGeometry
