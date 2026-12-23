import Canon.Bridge.Proofs.InfinityCat.LinearTransform.EquivalenceOfPerfect
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.ValueExchange
import Canon.Lemmas.CategoryTheory.Adjunction.ExchangeEquivalence
import Canon.Lemmas.CategoryTheory.Monoidal.ExchangeProjection
import Canon.Lemmas.InfinityCat.Operators.ColourSquares
import Canon.Lemmas.InfinityCat.Operators.StrictSquareBaseChange
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.ExchangeConjugate
import Canon.Lemmas.InfinityCat.Proofs.GeneratedTransformations

/-!
# Base change in the lower square from base change above and in the composite

Let `Y ⟶ X ⟶ T`, `Y ⟶ P ⟶ T` be a commutative square of symmetric monoidal functors, continued by
a square `P ⟶ P'`, `T ⟶ T'`.  If the upper square and the composite have base change, so has
the lower one at images of objects of `X`, hence, by the projection formula, at their products
with images of objects of `P`.  When these generate `T` under colimits and all the functors
involved preserve them, the lower square has base change, and its values of right adjoints go to
values of right adjoints.  For a change of the target factor of a fibre product this is the
naturality of pushforward (Ben-Zvi, Francis and Nadler, *Integral transforms*, Proposition 4.6).

## Main results

* `CategoryTheory.Adjunction.exchangeMap_paste`: exchange maps of a composite square.
* `InfinityCat.exists_tensorImages_generate`: generation from detection.
* `InfinityCat.isExchangeEquivalence_of_generators`: base change in the lower square.
* `InfinityCat.IsRightAdjointValue.map_of_underlying_exchange`: values of right adjoints.
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp
open SSet.Truncated (HomotopyCategory)
open scoped Cardinal

namespace CategoryTheory.Adjunction

/-- **Exchange maps of a composite square**, the composites read up to isomorphism: they are the
exchange map of the first square moved by the second, then that of the second. -/
theorem exchangeMap_paste {A B C T C' T' : Type*} [Category* A] [Category* B] [Category* C]
    [Category* T] [Category* C'] [Category* T'] {f : A ⥤ B} {f' : B ⥤ A} (adjf : f ⊣ f')
    {c : C ⥤ T} {c' : T ⥤ C} (adjc : c ⊣ c') {d : C' ⥤ T'} {d' : T' ⥤ C'} (adjd : d ⊣ d')
    {q : A ⥤ C} {r : B ⥤ T} (e₁ : q ⋙ c ⟶ f ⋙ r) {a : C ⥤ C'} {b : T ⥤ T'}
    (e : a ⋙ d ⟶ c ⋙ b) {q' : A ⥤ C'} {r' : B ⥤ T'} (i : q ⋙ a ⟶ q') (j : r ⋙ b ⟶ r')
    (e₂ : q' ⋙ d ⟶ f ⋙ r')
    (he : ∀ x, d.map (i.app x) ≫ e₂.app x =
      e.app (q.obj x) ≫ b.map (e₁.app x) ≫ j.app (f.obj x)) (w : B) :
    i.app (f'.obj w) ≫ exchangeMap adjf adjd e₂ w =
      a.map (exchangeMap adjf adjc e₁ w) ≫ exchangeMap adjc adjd e (r.obj w) ≫
        d'.map (j.app w) := by
  apply (adjd.homEquiv _ _).symm.injective
  have h₁ : c.map (exchangeMap adjf adjc e₁ w) ≫ adjc.counit.app (r.obj w) =
      e₁.app (f'.obj w) ≫ r.map (adjf.counit.app w) :=
    (adjc.homEquiv_counit _ _ _).symm.trans ((adjc.homEquiv _ _).symm_apply_apply _)
  have h₂ : d.map (exchangeMap adjf adjd e₂ w) ≫ adjd.counit.app (r'.obj w) =
      e₂.app (f'.obj w) ≫ r'.map (adjf.counit.app w) :=
    (adjd.homEquiv_counit _ _ _).symm.trans ((adjd.homEquiv _ _).symm_apply_apply _)
  have h : d.map (exchangeMap adjc adjd e (r.obj w)) ≫ adjd.counit.app (b.obj (r.obj w)) =
      e.app (c'.obj (r.obj w)) ≫ b.map (adjc.counit.app (r.obj w)) :=
    (adjd.homEquiv_counit _ _ _).symm.trans ((adjd.homEquiv _ _).symm_apply_apply _)
  have hn := e.naturality (exchangeMap adjf adjc e₁ w)
  have hj := j.naturality (adjf.counit.app w)
  have hd := adjd.counit.naturality (j.app w)
  dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map]
    at hj h₁ h₂ h hn hd ⊢
  rw [adjd.homEquiv_counit, adjd.homEquiv_counit, d.map_comp, d.map_comp, d.map_comp]
  simp only [Category.assoc]
  rw [h₂, hd, reassoc_of% h, reassoc_of% hn, reassoc_of% (he (f'.obj w)), ← hj]
  simp only [← b.map_comp_assoc, h₁]

end CategoryTheory.Adjunction

namespace InfinityCat

open SymmetricMonoidalInfinityCategory Operators

/-- **Products of images of detecting dualisable objects generate** a compactly generated stable
symmetric monoidal infinity-category whose dualisable objects are compact. -/
theorem exists_tensorImages_generate {B C E : SymmetricMonoidalInfinityCategory.{u}}
    {bf : B.total ⟶ E.total} {cf : C.total ⟶ E.total}
    (hbf : IsSymmetricMonoidalFunctor B E bf) (hcf : IsSymmetricMonoidalFunctor C E cf)
    (hEg : IsCompactlyGenerated.{w} (underlying E.proj : SSet.{u}))
    (hEs : IsStableCategory (underlying E.proj : SSet.{u}))
    (hEd : ∀ x, IsDualisable E.proj x → SSet.IsCardinalCompact.{w} ℵ₀ x)
    {ι κ : Type w} (m : ι → Colours (isOperatorCategory_homotopyIndex B))
    (n : κ → Colours (isOperatorCategory_homotopyIndex C))
    (hm : ∀ i, ∃ d, Nonempty (ExactPairing (m i) d))
    (hn : ∀ j, ∃ d, Nonempty (ExactPairing (n j) d))
    (hdet : ∀ Z, (∀ i j, Subsingleton
      ((colourMap hbf).obj (m i) ⊗ (colourMap hcf).obj (n j) ⟶ Z)) → Limits.IsZero Z) :
    GeneratesUnderColimits (fun K : SSet.{u} => ∀ n, Small.{w} (K.obj n))
      {s : (underlyingQCat E).obj _⦋0⦌ | ∃ i j,
        Nonempty (colourAt E s ≅ (colourMap hbf).obj (m i) ⊗ (colourMap hcf).obj (n j))} := by
  have : Quasicategory (underlyingQCat E).obj := (underlyingQCat E).property
  obtain ⟨-, hcol, hloc, -⟩ := id hEg
  choose r hr using fun x : ι × κ =>
    exists_iso_colourAt ((colourMap hbf).obj (m x.1) ⊗ (colourMap hcf).obj (n x.2))
  let S := Set.range r
  have : Small.{w} S := small_of_surjective (Set.rangeFactorization_surjective (f := r))
  have hS : ∀ s ∈ S, SSet.IsCardinalCompact.{w} ℵ₀ s := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨d, ⟨_⟩⟩ := hm x.1
    obtain ⟨d', ⟨_⟩⟩ := hn x.2
    let _ := Functor.Monoidal.mapExactPairing (colourMap hbf) (m x.1) d
    let _ := Functor.Monoidal.mapExactPairing (colourMap hcf) (n x.2) d'
    exact hEd _ (isDualisable_iff_exactPairing.2
      ⟨(colourMap hcf).obj d' ⊗ (colourMap hbf).obj d, ⟨exactPairingCongrLeft (hr x).some⟩⟩)
  have hSdet : DetectsInvertible S := by
    refine detectsInvertible_of_orthogonal hEs S fun Z hZ => ?_
    have h0 : Limits.IsZero (colourAt E Z) := hdet _ fun i j =>
      @Equiv.subsingleton _ _
        (((hr (i, j)).some.symm.homCongr (Iso.refl _)).trans
          (Functor.FullyFaithful.ofFullyFaithful (underlyingToColours E)).homEquiv.symm)
        (hZ _ ⟨(i, j), rfl⟩)
    obtain ⟨z₀, hz₀⟩ := hEs.exists_zero
    exact isZeroVertex_of_iso
      ((isZero_hoObj hz₀).iso
        (Limits.IsZero.of_full_of_faithful_of_isZero (underlyingToColours E) _ h0)) hz₀
  refine (generatesUnderColimits_of_detecting hcol hloc Cardinal.isRegular_aleph0 S hS
    hSdet).mono ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨x.1, x.2, hr x⟩

variable {Y X P T P' T' : SymmetricMonoidalInfinityCategory.{u}}
  {af : Y.total ⟶ X.total} {ag : Y.total ⟶ P.total} {bf : X.total ⟶ T.total}
  {cf : P.total ⟶ T.total} {a : P.total ⟶ P'.total} {b : T.total ⟶ T'.total}
  {c' : P'.total ⟶ T'.total} {ag' : Y.total ⟶ P'.total} {bf' : X.total ⟶ T'.total}
  (haf : IsSymmetricMonoidalFunctor Y X af) (hag : IsSymmetricMonoidalFunctor Y P ag)
  (hbf : IsSymmetricMonoidalFunctor X T bf) (hcf : IsSymmetricMonoidalFunctor P T cf)
  (ha : IsSymmetricMonoidalFunctor P P' a) (hb : IsSymmetricMonoidalFunctor T T' b)
  (hc' : IsSymmetricMonoidalFunctor P' T' c') (hag' : IsSymmetricMonoidalFunctor Y P' ag')
  (hbf' : IsSymmetricMonoidalFunctor X T' bf')

include hbf hcf ha hb hc' hag hag' hbf' in
/-- **Base change in the lower square** from base change in the upper one and in the composite,
the projection formulas and generation by products of images. -/
theorem isExchangeEquivalence_of_generators (hsq₁ : ag ≫ cf = af ≫ bf)
    (hsq : a ≫ c' = cf ≫ b) (hga : ag ≫ a = ag') (hbb : bf ≫ b = bf')
    {Gf : underlyingQCat X ⟶ underlyingQCat Y} (adjf : Adjunction (underlyingFunctor haf) Gf)
    {Gc : underlyingQCat T ⟶ underlyingQCat P} (adjc : Adjunction (underlyingFunctor hcf) Gc)
    {Gc' : underlyingQCat T' ⟶ underlyingQCat P'}
    (adjc' : Adjunction (underlyingFunctor hc') Gc')
    (h₁ : IsExchangeEquivalence adjf adjc (underlyingFunctor hag) (underlyingFunctor hbf)
      (fst _ Δ[1] ≫ (underlyingFunctor hag ≫ underlyingFunctor hcf).hom))
    (h₂ : IsExchangeEquivalence adjf adjc' (underlyingFunctor hag') (underlyingFunctor hbf')
      (fst _ Δ[1] ≫ (underlyingFunctor hag' ≫ underlyingFunctor hc').hom))
    (hpf : SatisfiesProjectionFormula hcf adjc) (hpf' : SatisfiesProjectionFormula hc' adjc')
    (hGc : SSet.PreservesSmallColimits.{w} Gc.hom)
    (hGc' : SSet.PreservesSmallColimits.{w} Gc'.hom)
    (hac : SSet.PreservesSmallColimits.{w} (underlyingFunctor ha).hom)
    (hbc : SSet.PreservesSmallColimits.{w} (underlyingFunctor hb).hom)
    (hgen : GeneratesUnderColimits (fun K : SSet.{u} => ∀ n, Small.{w} (K.obj n))
      {s : (underlyingQCat T).obj _⦋0⦌ | ∃ x y,
        Nonempty (colourAt T s ≅ (colourMap hbf).obj x ⊗ (colourMap hcf).obj y)}) :
    IsExchangeEquivalence adjc adjc' (underlyingFunctor ha) (underlyingFunctor hb)
      (fst _ Δ[1] ≫ (underlyingFunctor ha ≫ underlyingFunctor hc').hom) := by
  subst hga hbb
  have hsq₂ : (ag ≫ a) ≫ c' = af ≫ bf ≫ b := by
    rw [Category.assoc, hsq, reassoc_of% hsq₁]
  have := isLeftAdjoint_colourFunctor haf adjf
  have := isLeftAdjoint_colourFunctor hcf adjc
  have := isLeftAdjoint_colourFunctor hc' adjc'
  let adjF := CategoryTheory.Adjunction.ofIsLeftAdjoint (colourMap haf)
  let adjC := CategoryTheory.Adjunction.ofIsLeftAdjoint (colourMap hcf)
  let adjC' := CategoryTheory.Adjunction.ofIsLeftAdjoint (colourMap hc')
  obtain ⟨e₁, -, he₁⟩ := exists_strictColourSquare haf hag hbf hcf hsq₁
  obtain ⟨e, hmon, he⟩ := exists_strictColourSquare hcf ha hb hc' hsq
  obtain ⟨e₂, -, he₂⟩ := exists_strictColourSquare haf hag' hbf' hc' hsq₂
  have hu₁ := underlyingFunctor_square haf hag hbf hcf hsq₁
  have hu := underlyingFunctor_square hcf ha hb hc' hsq
  have hu₂ := underlyingFunctor_square haf hag' hbf' hc' hsq₂
  -- base change on homotopy categories, above and in the composite
  have hi₁ : ∀ x, IsIso (CategoryTheory.Adjunction.exchangeMap adjF adjC e₁.hom x) :=
    isIso_exchangeMap haf hag hbf hcf _ (ι₀_fst_assoc _ _)
      ((ι₁_fst_assoc _ _).trans (congrArg (·.hom) hu₁)) adjf adjc h₁ adjF adjC e₁.hom fun k => by
        obtain ⟨h, hh⟩ := he₁ (colourAt Y k)
        rw [hh, HoCat.component_fst_eqToHom hu₁, eqToHom_map]
        rfl
  have hi₂ : ∀ x, IsIso (CategoryTheory.Adjunction.exchangeMap adjF adjC' e₂.hom x) :=
    isIso_exchangeMap haf hag' hbf' hc' _ (ι₀_fst_assoc _ _)
      ((ι₁_fst_assoc _ _).trans (congrArg (·.hom) hu₂)) adjf adjc' h₂ adjF adjC' e₂.hom fun k => by
        obtain ⟨h, hh⟩ := he₂ (colourAt Y k)
        rw [hh, HoCat.component_fst_eqToHom hu₂, eqToHom_map]
        rfl
  -- at images of objects of `X`
  have hX : ∀ x, IsIso (CategoryTheory.Adjunction.exchangeMap adjC adjC' e.hom
      ((colourMap hbf).obj x)) := fun x => by
    have hp := CategoryTheory.Adjunction.exchangeMap_paste adjF adjC adjC' e₁.hom e.hom
      (colourMapComp hag ha hag' rfl).hom (colourMapComp hbf hb hbf' rfl).hom e₂.hom (fun y => by
        obtain ⟨_, h₁⟩ := he₁ y
        obtain ⟨_, h⟩ := he ((colourMap hag).obj y)
        obtain ⟨_, h₂⟩ := he₂ y
        rw [h₁, h, h₂, colourMapComp_app, colourMapComp_app, eqToHom_map]
        exact ((congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans
          (Category.id_comp _)).trans ((congrArg (_ ≫ ·) (Category.comp_id _)).trans (eqToHom_trans _ _)).symm) x
    have := hi₁ x
    have := hi₂ x
    have : IsIso ((colourMap ha).map
        (CategoryTheory.Adjunction.exchangeMap adjF adjC e₁.hom x) ≫
        CategoryTheory.Adjunction.exchangeMap adjC adjC' e.hom ((colourMap hbf).obj x) ≫
          (colourMap hc').rightAdjoint.map ((colourMapComp hbf hb hbf' rfl).hom.app x)) :=
      hp ▸ inferInstance
    have h := IsIso.of_isIso_comp_left ((colourMap ha).map
      (CategoryTheory.Adjunction.exchangeMap adjF adjC e₁.hom x))
      (CategoryTheory.Adjunction.exchangeMap adjC adjC' e.hom ((colourMap hbf).obj x) ≫
        (colourMap hc').rightAdjoint.map ((colourMapComp hbf hb hbf' rfl).hom.app x))
    exact IsIso.of_isIso_comp_right _
      ((colourMap hc').rightAdjoint.map ((colourMapComp hbf hb hbf' rfl).hom.app x))
  -- at products with images of objects of `P`
  have hXP : ∀ x y, IsIso (CategoryTheory.Adjunction.exchangeMap adjC adjC' e.hom
      ((colourMap hbf).obj x ⊗ (colourMap hcf).obj y)) := fun x y => by
    have := hX x
    have := isIso_projectionMap hcf adjc hpf adjC y ((colourMap hbf).obj x)
    have := isIso_projectionMap hc' adjc' hpf' adjC' ((colourMap ha).obj y)
      ((colourMap hb).obj ((colourMap hbf).obj x))
    have key := CategoryTheory.Adjunction.map_projectionMap_exchangeMap adjC adjC' e.hom y
      ((colourMap hbf).obj x)
    have : IsIso (CategoryTheory.Adjunction.exchangeMap adjC adjC' e.hom
        ((colourMap hcf).obj y ⊗ (colourMap hbf).obj x)) := by
      have : IsIso ((colourMap ha).map (adjC.projectionMap y ((colourMap hbf).obj x)) ≫
          CategoryTheory.Adjunction.exchangeMap adjC adjC' e.hom
              ((colourMap hcf).obj y ⊗ (colourMap hbf).obj x) ≫
            (colourMap hc').rightAdjoint.map
              (Functor.OplaxMonoidal.δ (colourMap hb) _ _)) := key ▸ inferInstance
      have h := IsIso.of_isIso_comp_left ((colourMap ha).map
        (adjC.projectionMap y ((colourMap hbf).obj x))) (CategoryTheory.Adjunction.exchangeMap
          adjC adjC' e.hom ((colourMap hcf).obj y ⊗ (colourMap hbf).obj x) ≫
            (colourMap hc').rightAdjoint.map (Functor.OplaxMonoidal.δ (colourMap hb) _ _))
      exact IsIso.of_isIso_comp_right _
        ((colourMap hc').rightAdjoint.map (Functor.OplaxMonoidal.δ (colourMap hb) _ _))
    exact CategoryTheory.Adjunction.isIso_exchangeMap_of_iso adjC adjC' e.hom (β_ _ _)
  -- everywhere, by generation
  obtain ⟨d, d₀, d₁, hd, hiff⟩ := exists_isExchangeMap_iff_isIso_exchangeMap hcf ha hb hc'
    (fst _ Δ[1] ≫ (underlyingFunctor ha ≫ underlyingFunctor hc').hom) (ι₀_fst_assoc _ _)
    ((ι₁_fst_assoc _ _).trans (congrArg (·.hom) hu)) adjc adjc' adjC adjC' e.hom fun k => by
      obtain ⟨h, hh⟩ := he (colourAt P k)
      rw [hh, HoCat.component_fst_eqToHom hu, eqToHom_map]
      rfl
  have : Quasicategory (underlyingQCat T).obj := (underlyingQCat T).property
  have : Quasicategory (underlyingQCat P').obj := (underlyingQCat P').property
  refine ⟨d, hd, hgen.isInvertibleTransformation d (fun K hK => ?_) (fun K hK => ?_) ?_⟩
  · rw [d₀]
    exact (preservesSmallColimits_iff _).1
      (PresentableObj.preservesSmallColimits_comp hGc hac) K hK
  · rw [d₁]
    exact (preservesSmallColimits_iff _).1
      (PresentableObj.preservesSmallColimits_comp hbc hGc') K hK
  · rintro s ⟨x, y, ⟨i⟩⟩
    have := hXP x y
    have := CategoryTheory.Adjunction.isIso_exchangeMap_of_iso adjC adjC' e.hom i.symm
    exact isInvertibleEdge_of_edge_eq
      (f := Edge.mk' (SSet.yonedaEquiv (lift (SSet.const s) (𝟙 Δ[1]) ≫ d))) rfl
      ((MapEdge.isInvertibleTransformation_iff_at d d₀ d₁ s).2 ((hiff s).2 this))

variable {hC : associativeMonoidalTotal P.proj ⟶ associativeMonoidalTotal T.proj}
  {hC' : associativeMonoidalTotal P'.proj ⟶ associativeMonoidalTotal T'.proj}
  {v : associativeMonoidalTotal P.proj ⟶ associativeMonoidalTotal P'.proj}
  {k : associativeMonoidalTotal T.proj ⟶ associativeMonoidalTotal T'.proj}
  {h : hC ≫ associativeMonoidal T.proj = associativeMonoidal P.proj}
  {h' : hC' ≫ associativeMonoidal T'.proj = associativeMonoidal P'.proj}

/-- **Values of right adjoints along a square with base change on underlying categories.** -/
theorem IsRightAdjointValue.map_of_underlying_exchange
    (hCc : hC ≫ Limits.pullback.fst T.proj (NDelta.cut 1) =
      Limits.pullback.fst P.proj (NDelta.cut 1) ≫ cf)
    (hCc' : hC' ≫ Limits.pullback.fst T'.proj (NDelta.cut 1) =
      Limits.pullback.fst P'.proj (NDelta.cut 1) ≫ c')
    (hv : v ≫ associativeMonoidal P'.proj = associativeMonoidal P.proj)
    (hk : k ≫ associativeMonoidal T'.proj = associativeMonoidal T.proj)
    (hva : v ≫ Limits.pullback.fst P'.proj (NDelta.cut 1) =
      Limits.pullback.fst P.proj (NDelta.cut 1) ≫ a)
    (hkb : k ≫ Limits.pullback.fst T'.proj (NDelta.cut 1) =
      Limits.pullback.fst T.proj (NDelta.cut 1) ≫ b)
    (hsq : hC ≫ k = v ≫ hC')
    {Gc : underlyingQCat T ⟶ underlyingQCat P} (adjc : Adjunction (underlyingFunctor hcf) Gc)
    (hGc : SSet.PreservesSmallColimits.{w} Gc.hom) (hP : IsPresentable.{w} (underlyingQCat P).obj)
    {Gc' : underlyingQCat T' ⟶ underlyingQCat P'}
    (adjc' : Adjunction (underlyingFunctor hc') Gc')
    (hGc' : SSet.PreservesSmallColimits.{w} Gc'.hom)
    (hP' : IsPresentable.{w} (underlyingQCat P').obj)
    (hex : IsExchangeEquivalence adjc adjc' (underlyingFunctor ha) (underlyingFunctor hb)
      (fst _ Δ[1] ≫ (underlyingFunctor ha ≫ underlyingFunctor hc').hom))
    {c : associativeMonoidalTotal P.proj _⦋0⦌} {e : associativeMonoidalTotal T.proj _⦋1⦌}
    (he : IsRightAdjointValue hC h c e) :
    IsRightAdjointValue hC' h' (v.app _ c) (k.app _ e) := by
  have := P.isSymmetricMonoidal
  have := T.isSymmetricMonoidal
  have := P'.isSymmetricMonoidal
  have := T'.isSymmetricMonoidal
  have := quasicategory_nDelta_one.{u}
  have := (isDeltaMonoidal_associativeMonoidal P.proj).isCoCartesianFibration.1
  have := (isDeltaMonoidal_associativeMonoidal T.proj).isCoCartesianFibration.1
  have := (isDeltaMonoidal_associativeMonoidal P'.proj).isCoCartesianFibration.1
  have := (isDeltaMonoidal_associativeMonoidal T'.proj).isCoCartesianFibration.1
  have hP₀ : Quasicategory (deltaUnderlying 1 (associativeMonoidal P.proj) : SSet.{u}) :=
    quasicategory_fibre _ _
  have hT₀ : Quasicategory (deltaUnderlying 1 (associativeMonoidal T.proj) : SSet.{u}) :=
    quasicategory_fibre _ _
  have hP₁ : Quasicategory (deltaUnderlying 1 (associativeMonoidal P'.proj) : SSet.{u}) :=
    quasicategory_fibre _ _
  have hT₁ : Quasicategory (deltaUnderlying 1 (associativeMonoidal T'.proj) : SSet.{u}) :=
    quasicategory_fibre _ _
  have := isIso_associativeUnderlying P.proj
  have := isIso_associativeUnderlying T.proj
  have := isIso_associativeUnderlying P'.proj
  have := isIso_associativeUnderlying T'.proj
  obtain ⟨⟨G, ⟨adj⟩, -⟩, -⟩ := exists_rightAdjoint_fibreMap_corolla hcf h hCc hP adjc hGc
  obtain ⟨⟨G', ⟨adj'⟩, -⟩, -⟩ := exists_rightAdjoint_fibreMap_corolla hc' h' hCc' hP' adjc' hGc'
  have w₀ : fibreMap hC h (NDelta.corolla.{u} 1) ≫ fibreMap k hk (NDelta.corolla 1) =
      fibreMap v hv (NDelta.corolla 1) ≫ fibreMap hC' h' (NDelta.corolla 1) := by
    rw [← cancel_mono (deltaUnderlying 1 (associativeMonoidal T'.proj)).ι]
    simp only [fibreMap, Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc]
    rw [hsq]
  have eC := fibreMap_associativeUnderlying hcf h hCc
  have eC' := fibreMap_associativeUnderlying hc' h' hCc'
  have ev := fibreMap_associativeUnderlying ha hv hva
  have ek := fibreMap_associativeUnderlying hb hk hkb
  have w : (underlyingFunctor hcf).hom ≫ (underlyingFunctor hb).hom =
      (underlyingFunctor ha).hom ≫ (underlyingFunctor hc').hom := by
    rw [← cancel_epi (associativeUnderlying P.proj), ← reassoc_of% eC, ← ek,
      reassoc_of% w₀, eC', reassoc_of% ev]
  refine IsRightAdjointValue.map_of_isExchangeEquivalence hv hk hsq adj adj' ?_ he
  refine Adjunction.isExchangeEquivalence_of_isIso_square adjc adjc' _ _ w adj adj'
    (ObjectProperty.homMk (fibreMap v hv (NDelta.corolla 1)))
    (ObjectProperty.homMk (fibreMap k hk (NDelta.corolla 1))) w₀
    (inv (associativeUnderlying P.proj)) (inv (associativeUnderlying T.proj))
    (inv (associativeUnderlying P'.proj)) (inv (associativeUnderlying T'.proj)) ?_ ?_ ?_ ?_ hex
  all_goals rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
  · exact eC.symm
  · exact eC'.symm
  · exact ev.symm
  · exact ek.symm

end InfinityCat
