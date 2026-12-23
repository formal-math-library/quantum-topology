import Canon.AlgebraicGeometry.Perverse.IntersectionComplex.Basic
import Canon.AlgebraicGeometry.Perverse.IntersectionCohomology.Sanity
import Canon.Lemmas.ComplementaryLemmas.Perverse.OpenStrata
import Canon.Lemmas.ComplementaryLemmas.StratifiedSpace.Strata
import Canon.Lemmas.GeometricCanonicalBasis.HomologyMaps

namespace IntersectionComplexBasicSanity

universe w v₁ v₂ u u₁ u₂

open CategoryTheory Limits ZeroObject Triangulated

/-- For equal t-structures `t = t'`, `ᵖH⁰` of two isomorphic arrows have isomorphic
images in the heart. -/
theorem nonempty_image_homology_map_iso {E : Type*} [Category* E] [Preadditive E]
    [HasZeroObject E] [HasShift E ℤ] [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E]
    [IsTriangulated E] {t t' : TStructure E} (h : t = t')
    [HasImages t.heart.FullSubcategory] [HasImageMaps t.heart.FullSubcategory]
    [HasImages t'.heart.FullSubcategory] [HasImageMaps t'.heart.FullSubcategory]
    {A B A' B' : E} (φ : A ⟶ B) (ψ : A' ⟶ B') (a : A ≅ A') (b : B ≅ B')
    (w : φ ≫ b.hom = a.hom ≫ ψ) :
    Nonempty ((image ((t.homology 0).map φ)).obj ≅ (image ((t'.homology 0).map ψ)).obj) := by
  subst h
  let sq : Arrow.mk ((t.homology 0).map φ) ≅ Arrow.mk ((t.homology 0).map ψ) :=
    Arrow.isoMk ((t.homology 0).mapIso a) ((t.homology 0).mapIso b) (by
      simp only [Arrow.mk_hom, Functor.mapIso_hom, ← Functor.map_comp, w])
  refine ⟨t.heart.ι.mapIso ⟨image.map sq.hom, image.map sq.inv, ?_, ?_⟩⟩
  · rw [← cancel_mono (image.ι _)]
    have h₁ := image.map_ι sq.hom
    have h₂ := image.map_ι sq.inv
    simp only [Arrow.mk_hom] at h₁ h₂
    rw [Category.assoc, h₂, reassoc_of% h₁, ← Arrow.comp_right, sq.hom_inv_id, Arrow.id_right,
      Category.comp_id, Category.id_comp]
  · rw [← cancel_mono (image.ι _)]
    have h₁ := image.map_ι sq.inv
    have h₂ := image.map_ι sq.hom
    simp only [Arrow.mk_hom] at h₁ h₂
    rw [Category.assoc, h₂, reassoc_of% h₁, ← Arrow.comp_right, sq.inv_hom_id, Arrow.id_right,
      Category.comp_id, Category.id_comp]

section

variable {DF D DU : Type*} [Category* DF] [Category* D] [Category* DU] [Preadditive DF]
  [Preadditive D] [Preadditive DU] [HasZeroObject DF] [HasZeroObject D] [HasZeroObject DU]
  [HasShift DF ℤ] [HasShift D ℤ] [HasShift DU ℤ] [∀ n : ℤ, (shiftFunctor DF n).Additive]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor DU n).Additive]
  [Pretriangulated DF] [Pretriangulated D] [Pretriangulated DU]
  (R : Recollement DF D DU) {tU : TStructure DU} {tF : TStructure DF}

/-- Characterisation (FGV §3.6): a clean `K` has `j_*K` vanishing on `F`, `i^*j_*K = 0`. -/
theorem isZero_iUpperStar_jLowerStar_of_isClean (K : DU) (hK : R.IsClean K) :
    IsZero (R.iUpperStar.obj (R.jLowerStar.obj K)) := by
  have : IsIso (R.canonicalMap.app K) := hK
  exact (R.isZero_iUpperStar_jLowerShriek K).of_iso
    (R.iUpperStar.mapIso (asIso (R.canonicalMap.app K))).symm

/-- Characterisation (dual): a clean `K` has `i^!j_!K = 0`. -/
theorem isZero_iUpperShriek_jLowerShriek_of_isClean (K : DU) (hK : R.IsClean K) :
    IsZero (R.iUpperShriek.obj (R.jLowerShriek.obj K)) := by
  have : IsIso (R.canonicalMap.app K) := hK
  exact (R.isZero_iUpperShriek_jLowerStar K).of_iso
    (R.iUpperShriek.mapIso (asIso (R.canonicalMap.app K)))

variable (g : R.GluedTStructure tU tF)

variable [IsTriangulated D] (M : DU) (d : ℤ) (hM : tU.heart (M⟦d⟧))

/-- Characterisation (FGV §3.6): for clean perverse `M[d]`, `ᵖj_! ≅ ᵖj_*`, i.e. `I_! ≅ I_*`. -/
theorem nonempty_perverseStandard_iso_perverseCostandard_of_isClean
    (hK : R.IsClean (M⟦d⟧)) :
    Nonempty (R.perverseStandard g M d hM ≅ R.perverseCostandard g M d hM) := by
  have : IsIso (R.canonicalMap.app (M⟦d⟧)) := hK
  exact ⟨(g.t.homology 0).mapIso (asIso (R.canonicalMap.app (M⟦d⟧)))⟩

/-- Characterisation (FGV §3.6): for clean perverse `M[d]`, `j_{!*}(M[d]) ≅ ᵖj_!(M[d])` and
`j_{!*}(M[d]) ≅ ᵖj_*(M[d])`. -/
theorem nonempty_perverseIntersectionComplex_iso_of_isClean
    [HasImages g.t.heart.FullSubcategory] [HasImageMaps g.t.heart.FullSubcategory]
    (hK : R.IsClean (M⟦d⟧)) :
    Nonempty (R.perverseIntersectionComplex g M d hM ≅ R.perverseStandard g M d hM) ∧
      Nonempty (R.perverseIntersectionComplex g M d hM ≅ R.perverseCostandard g M d hM) := by
  have : IsIso (R.canonicalMap.app (tU.heart.ι.obj ⟨M⟦d⟧, hM⟩)) := hK
  exact IntermediateExtensionSanity.nonempty_iso_of_isIso_canonicalMap R g ⟨M⟦d⟧, hM⟩

/-- Characterisation (MV §2): `I_!(λ, M) ↠ I_{!*}(λ, M) ↪ I_*(λ, M)`, an epimorphism followed by
a monomorphism, composing to the comparison morphism `ᵖj_!(M[d]) ⟶ ᵖj_*(M[d])`. -/
theorem exists_epi_mono_perverseStandard [HasImages g.t.heart.FullSubcategory]
    [HasImageMaps g.t.heart.FullSubcategory] [HasEqualizers g.t.heart.FullSubcategory] :
    ∃ (e : R.perverseStandard g M d hM ⟶ R.perverseIntersectionComplex g M d hM)
      (m : R.perverseIntersectionComplex g M d hM ⟶ R.perverseCostandard g M d hM),
      Epi e ∧ Mono m ∧ e ≫ m = (R.pHeartCanonicalMap g).app ⟨M⟦d⟧, hM⟩ :=
  ⟨factorThruImage ((R.pHeartCanonicalMap g).app ⟨M⟦d⟧, hM⟩),
    image.ι ((R.pHeartCanonicalMap g).app ⟨M⟦d⟧, hM⟩),
    (inferInstance : Epi (factorThruImage ((R.pHeartCanonicalMap g).app ⟨M⟦d⟧, hM⟩))),
    (inferInstance : Mono (image.ι ((R.pHeartCanonicalMap g).app ⟨M⟦d⟧, hM⟩))),
    image.fac ((R.pHeartCanonicalMap g).app ⟨M⟦d⟧, hM⟩)⟩

end

section

open RecollementExample

variable (C : Type*) [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]

omit [IsTriangulated C] in
/-- Degenerate case (`U = X`, `F = ∅`): every complex is clean. -/
theorem isClean_trivialOpen (K : C) : (trivialOpen C).IsClean K := by
  have hc : (trivialOpen C).canonicalMap.app K = 𝟙 _ := by
    simp only [trivialOpen, Functor.id_obj, Recollement.canonicalMap, Adjunction.id_unit,
      Functor.whiskerLeft_id', IsIso.inv_id, NatTrans.comp_app, Functor.comp_obj, NatTrans.id_app,
      Functor.whiskerRight_app, Functor.id_map, Category.comp_id]
  show IsIso ((trivialOpen C).canonicalMap.app K)
  rw [hc]
  exact IsIso.id _

variable (t : TStructure C) (t' : TStructure (Z C)) (g : (trivialOpen C).GluedTStructure t t')

/-- Degenerate case (`F = ∅`): `I_!(M) ≅ M[d]` and `I_*(M) ≅ M[d]`. -/
theorem nonempty_perverseStandard_trivialOpen_iso (M : C) (d : ℤ) (hM : t.heart (M⟦d⟧)) :
    Nonempty (g.t.heart.ι.obj ((trivialOpen C).perverseStandard g M d hM) ≅ M⟦d⟧) ∧
      Nonempty (g.t.heart.ι.obj ((trivialOpen C).perverseCostandard g M d hM) ≅ M⟦d⟧) := by
  have hB : g.t.heart (M⟦d⟧) := by
    obtain ⟨h₁, h₂⟩ := (t.mem_heart_iff _).1 hM
    refine (g.t.mem_heart_iff _).2 ⟨⟨?_⟩, ⟨?_⟩⟩
    · exact (g.le_iff 0 _).2 ⟨h₁.le, (t'.isLE_of_isZero (isZeroZ C _) 0).le⟩
    · exact (g.ge_iff 0 _).2 ⟨h₂.ge, (t'.isGE_of_isZero (isZeroZ C _) 0).ge⟩
  exact ⟨pHeart_obj_iso_of_mem_heart (trivialOpen C).jLowerShriek t g.t ⟨M⟦d⟧, hM⟩ hB,
    pHeart_obj_iso_of_mem_heart (trivialOpen C).jLowerStar t g.t ⟨M⟦d⟧, hM⟩ hB⟩

end

section Tilting

open ComplementaryLemmas TopCat.Sheaf.Microlocal

/-- If all strata are open, `i_S^! = i_S^*` and every perverse sheaf is tilting. -/
theorem isTilting_openStrata_iff {X : TopCat.{u}} {𝒮 : X.Stratification} (R : Type u) [Ring R]
    [HasDerivedCategory.{w} (X.Sheaf (ModuleCat.{u} R))]
    [∀ S, HasDerivedCategory.{w} ((TopCat.of (𝒮.stratum S)).Sheaf (ModuleCat.{u} R))]
    (h𝒮 : ∀ S, IsOpen (𝒮.stratum S)) (p : 𝒮.ι → ℤ)
    (T : DerivedCategory (X.Sheaf (ModuleCat.{u} R))) :
    (openStrataFunctors R h𝒮).IsTilting p T ↔
      (openStrataFunctors R h𝒮).perverseLE p T ∧ (openStrataFunctors R h𝒮).perverseGE p T :=
  ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun S => ⟨h.2.2 S, h.1 S⟩⟩⟩

/-- The Sierpiński space with its open point `True` and its closed point `False` as strata. -/
abbrev sierpinski : (TopCat.of Prop).Stratification where
  ι := Prop
  stratum x := {x}
  isLocallyClosed x := by
    by_cases hx : x
    · rw [eq_true hx]
      exact isOpen_singleton_true.isLocallyClosed
    · refine IsClosed.isLocallyClosed ⟨?_⟩
      convert isOpen_singleton_true
      ext y
      by_cases hy : y <;> simp [hx, hy]
  pairwise_disjoint _ _ h := Set.disjoint_singleton.2 h
  iUnion_eq := Set.iUnion_of_singleton Prop
  locallyFinite := locallyFinite_of_finite _

variable [HasDerivedCategory.{w} ((TopCat.of Prop).Sheaf (ModuleCat.{0} ℤ))]
  [∀ S, HasDerivedCategory.{w} ((TopCat.of (sierpinski.stratum S)).Sheaf (ModuleCat.{0} ℤ))]

open Classical in
/-- Counterexample: on the Sierpiński space let `p` be `0` on the open point and `1` on the closed
point. The constant sheaf `ℤ`, which is the direct image of `ℤ` on the open point, is perverse but
not tilting: its restriction to the closed point is in degree `0`. -/
theorem exists_perverse_not_isTilting (F : sierpinski.StrataFunctors ℤ) :
    ∃ p T, F.perverseLE p T ∧ F.perverseGE p T ∧ ¬ F.IsTilting p T := by
  let x₀ : TopCat.of Prop := True
  let G := skyscraperSheaf x₀ (ModuleCat.of ℤ ℤ)
  let K := (DerivedCategory.singleFunctor _ 0).obj G
  let p : sierpinski.ι → ℤ := fun S : Prop => if S then 0 else 1
  have hp (S : sierpinski.ι) : 0 ≤ p S ∧ p S ≤ 1 := by
    by_cases hS : (S : Prop) <;> simp [p, hS]
  have e : (DerivedCategory.homologyFunctor _ 0).obj K ≅ G :=
    (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app G
  refine ⟨p, K, (perverseLE_iff F p K).2 fun S n hn => ?_, (perverseGE_iff F p K).2
    ⟨⟨0, (inferInstance : K.IsGE 0).ge⟩, fun S L hL f => ?_⟩, fun h => ?_⟩
  · exact (TopCat.Sheaf.pullback _ _).map_isZero
      (DerivedCategory.isZero_of_isLE K 0 n ((hp S).1.trans_lt hn))
  · have : L.IsLE 0 := (DerivedCategory.isLE_iff _ _).2 fun n hn =>
      isZero_of_isZero_restrictSubset fun T => hL T n fun _ => (hp S).2.trans hn
    refine ComparisonTheorems.GeometricCanonicalBasis.eq_zero_of_homologyMap_eq_zero 0 f ?_
    rw [← cancel_mono e.hom, zero_comp]
    refine ((stalkSkyscraperSheafAdjunction x₀).homEquiv _ _).symm.injective
      (IsZero.eq_of_src ?_ _ _)
    refine StratifiedSpace.isZero_stalk sierpinski (i := True) (hL True 0 ?_) rfl
    rintro rfl
    simp [p]
  · have h₁ : ((F.iUpperStar False).obj K).IsGE (p False) := ⟨(h.2.2 False).1⟩
    have h₂ := StratifiedSpace.isZero_stalk sierpinski (i := False)
      ((DerivedCategory.isZero_of_isGE _ (p False) 0 (by simp [p])).of_iso
        (F.homologyIso False 0 K).symm) (x := False) rfl
    exact not_subsingleton ℤ (ModuleCat.subsingleton_of_isZero (h₂.of_iso
      ((skyscraperPresheafStalkOfSpecializes x₀ (ModuleCat.of ℤ ℤ) (y := (False : Prop))
        (by simp [Specializes])).symm ≪≫
          (moduleStalk ℤ (X := TopCat.of Prop) False).mapIso e.symm)))

end Tilting

section

variable {C : Type u₁} [Category.{v₁} C] {D : C → Type u₂} [∀ X, Category.{v₂} (D X)]
  [∀ X, Preadditive (D X)] [∀ X, HasZeroObject (D X)] [∀ X, HasShift (D X) ℤ]
  [∀ X (n : ℤ), (shiftFunctor (D X) n).Additive] [∀ X, Pretriangulated (D X)]
  [∀ X, IsTriangulated (D X)] (P : PerverseFourFunctorFormalism C D)

/-- Characterisation (BBD 2.2.7): `ᵖH⁰(f_!F) ↠ ᵖf_{!*}F ↪ ᵖH⁰(f_*F)`, composing to `ᵖH⁰` of
the forget-supports morphism `f_!F ⟶ f_*F`. -/
theorem exists_epi_mono_pIntermediateImage {X Y : C} (f : X ⟶ Y)
    [HasImages (P.perverse Y).heart.FullSubcategory]
    [HasImageMaps (P.perverse Y).heart.FullSubcategory]
    [HasEqualizers (P.perverse Y).heart.FullSubcategory]
    (F : (P.perverse X).heart.FullSubcategory) :
    ∃ (e : ((P.pushforwardProper f).pHeart (P.perverse X) (P.perverse Y)).obj F ⟶
        (P.pIntermediateImage f).obj F)
      (m : (P.pIntermediateImage f).obj F ⟶
        ((P.pushforward f).pHeart (P.perverse X) (P.perverse Y)).obj F),
      Epi e ∧ Mono m ∧ e ≫ m = ((P.perverse Y).homology 0).map ((P.forgetSupports f).app F.obj) :=
  ⟨factorThruImage (((P.perverse Y).homology 0).map ((P.forgetSupports f).app F.obj)),
    image.ι (((P.perverse Y).homology 0).map ((P.forgetSupports f).app F.obj)),
    (inferInstance : Epi (factorThruImage
      (((P.perverse Y).homology 0).map ((P.forgetSupports f).app F.obj)))),
    (inferInstance : Mono (image.ι
      (((P.perverse Y).homology 0).map ((P.forgetSupports f).app F.obj)))),
    image.fac (((P.perverse Y).homology 0).map ((P.forgetSupports f).app F.obj))⟩

/-- Test (BBD 2.2.7, `f = 𝟙`, an open immersion): `ᵖ𝟙_{!*}F ≅ F`. -/
theorem nonempty_pIntermediateImage_id_iso {X : C}
    [HasImages (P.perverse X).heart.FullSubcategory]
    [HasImageMaps (P.perverse X).heart.FullSubcategory]
    (F : (P.perverse X).heart.FullSubcategory) :
    Nonempty ((P.perverse X).heart.ι.obj ((P.pIntermediateImage (𝟙 X)).obj F) ≅ F.obj) := by
  have : IsIso (P.forgetSupports (𝟙 X)) := by
    rw [P.forgetSupports_id]
    infer_instance
  obtain ⟨e⟩ := IntermediateExtensionSanity.nonempty_image_iso
    (((P.perverse X).homology 0).map ((P.forgetSupports (𝟙 X)).app F.obj))
  obtain ⟨e'⟩ := pHeart_id_obj_iso (P.perverse X) F
  exact ⟨(P.perverse X).heart.ι.mapIso
    (e ≪≫ ((P.perverse X).homology 0).mapIso ((P.pushforwardId X).app F.obj)) ≪≫ e'⟩

/-- Test (BBD 2.2.7, `f = j` an open immersion): given a recollement `R` of `D X` by `D U`
whose `j_!`, `j_*` are the formalism's (`e₁`, `e₂`), compatibly with `j_! ⟶ j_*` (`he`), and
whose glued t-structure is the perverse one on `X` (`hg`), `ᵖj_{!*}B` is the intermediate
extension `j_{!*}B` of 2.1.11 / 1.4.22. -/
theorem nonempty_pIntermediateImage_iso_pIntermediateExtension {U X : C} (j : U ⟶ X)
    {DF : Type*} [Category* DF] [Preadditive DF] [HasZeroObject DF] [HasShift DF ℤ]
    [∀ n : ℤ, (shiftFunctor DF n).Additive] [Pretriangulated DF]
    (R : Recollement DF (D X) (D U)) {tF : TStructure DF}
    (g : R.GluedTStructure (P.perverse U) tF) (hg : g.t = P.perverse X)
    (e₁ : R.jLowerShriek ≅ P.pushforwardProper j) (e₂ : R.jLowerStar ≅ P.pushforward j)
    (he : e₁.hom ≫ P.forgetSupports j = R.canonicalMap ≫ e₂.hom)
    [HasImages (P.perverse X).heart.FullSubcategory]
    [HasImageMaps (P.perverse X).heart.FullSubcategory]
    [HasImages g.t.heart.FullSubcategory] [HasImageMaps g.t.heart.FullSubcategory]
    (B : (P.perverse U).heart.FullSubcategory) :
    Nonempty (((P.pIntermediateImage j).obj B).obj ≅ ((R.pIntermediateExtension g).obj B).obj) :=
  nonempty_image_homology_map_iso hg.symm ((P.forgetSupports j).app B.obj)
    (R.canonicalMap.app B.obj) (e₁.app B.obj).symm (e₂.app B.obj).symm (by
      rw [Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
      simpa only [Iso.app_hom, NatTrans.comp_app] using NatTrans.congr_app he B.obj)

/-- Characterisation (BBD 4.2.6.2): `ᵖH⁰(f^*f_*F) ↠ (largest sub from Y) ↪ F`, composing to
`ᵖH⁰` of the counit `f^*f_*F ⟶ F`. -/
theorem exists_epi_mono_largestSubFromBase {X Y : C} (f : X ⟶ Y)
    [HasImages (P.perverse X).heart.FullSubcategory]
    [HasImageMaps (P.perverse X).heart.FullSubcategory]
    [HasEqualizers (P.perverse X).heart.FullSubcategory]
    (F : (P.perverse X).heart.FullSubcategory) :
    ∃ (e : ((P.pushforward f ⋙ P.pullback f).pHeart (P.perverse X) (P.perverse X)).obj F ⟶
        (P.largestSubFromBase f).obj F)
      (m : (P.largestSubFromBase f).obj F ⟶
        ((𝟭 (D X)).pHeart (P.perverse X) (P.perverse X)).obj F),
      Epi e ∧ Mono m ∧
        e ≫ m = ((P.perverse X).homology 0).map ((P.adjPullback f).counit.app F.obj) :=
  ⟨factorThruImage (((P.perverse X).homology 0).map ((P.adjPullback f).counit.app F.obj)),
    image.ι (((P.perverse X).homology 0).map ((P.adjPullback f).counit.app F.obj)),
    (inferInstance : Epi (factorThruImage
      (((P.perverse X).homology 0).map ((P.adjPullback f).counit.app F.obj)))),
    (inferInstance : Mono (image.ι
      (((P.perverse X).homology 0).map ((P.adjPullback f).counit.app F.obj)))),
    image.fac (((P.perverse X).homology 0).map ((P.adjPullback f).counit.app F.obj))⟩

/-- Degenerate case (`f = 𝟙`): all of `F` comes from the base, `largestSubFromBase ≅ F`. -/
theorem nonempty_largestSubFromBase_id_iso {X : C}
    [HasImages (P.perverse X).heart.FullSubcategory]
    [HasImageMaps (P.perverse X).heart.FullSubcategory]
    (F : (P.perverse X).heart.FullSubcategory) :
    Nonempty ((P.perverse X).heart.ι.obj ((P.largestSubFromBase (𝟙 X)).obj F) ≅ F.obj) := by
  have : (P.pushforward (𝟙 X)).Full := Functor.Full.of_iso (P.pushforwardId X).symm
  have : (P.pushforward (𝟙 X)).Faithful := Functor.Faithful.of_iso (P.pushforwardId X).symm
  obtain ⟨e⟩ := IntermediateExtensionSanity.nonempty_image_iso
    (((P.perverse X).homology 0).map ((P.adjPullback (𝟙 X)).counit.app F.obj))
  obtain ⟨e'⟩ := pHeart_id_obj_iso (P.perverse X) F
  exact ⟨(P.perverse X).heart.ι.mapIso e ≪≫ e'⟩

/-- Characterisation (BBD 4.2.6.2): `F ↠ (largest quotient from Y) ↪ ᵖH⁰(f^!f_!F)`, composing
to `ᵖH⁰` of the unit `F ⟶ f^!f_!F`. -/
theorem exists_epi_mono_largestQuotientFromBase {X Y : C} (f : X ⟶ Y)
    [HasImages (P.perverse X).heart.FullSubcategory]
    [HasImageMaps (P.perverse X).heart.FullSubcategory]
    [HasEqualizers (P.perverse X).heart.FullSubcategory]
    (F : (P.perverse X).heart.FullSubcategory) :
    ∃ (e : ((𝟭 (D X)).pHeart (P.perverse X) (P.perverse X)).obj F ⟶
        (P.largestQuotientFromBase f).obj F)
      (m : (P.largestQuotientFromBase f).obj F ⟶
        ((P.pushforwardProper f ⋙ P.pullbackShriek f).pHeart (P.perverse X) (P.perverse X)).obj F),
      Epi e ∧ Mono m ∧ e ≫ m = ((P.perverse X).homology 0).map ((P.adjShriek f).unit.app F.obj) :=
  ⟨factorThruImage (((P.perverse X).homology 0).map ((P.adjShriek f).unit.app F.obj)),
    image.ι (((P.perverse X).homology 0).map ((P.adjShriek f).unit.app F.obj)),
    (inferInstance : Epi (factorThruImage
      (((P.perverse X).homology 0).map ((P.adjShriek f).unit.app F.obj)))),
    (inferInstance : Mono (image.ι
      (((P.perverse X).homology 0).map ((P.adjShriek f).unit.app F.obj)))),
    image.fac (((P.perverse X).homology 0).map ((P.adjShriek f).unit.app F.obj))⟩

/-- Degenerate case (`f = 𝟙`): `F` is its own largest quotient from the base. -/
theorem nonempty_largestQuotientFromBase_id_iso {X : C}
    [HasImages (P.perverse X).heart.FullSubcategory]
    [HasImageMaps (P.perverse X).heart.FullSubcategory]
    (F : (P.perverse X).heart.FullSubcategory) :
    Nonempty ((P.perverse X).heart.ι.obj ((P.largestQuotientFromBase (𝟙 X)).obj F) ≅ F.obj) := by
  have : (P.pushforwardProper (𝟙 X)).Full := Functor.Full.of_iso (P.pushforwardProperId X).symm
  have : (P.pushforwardProper (𝟙 X)).Faithful :=
    Functor.Faithful.of_iso (P.pushforwardProperId X).symm
  obtain ⟨e⟩ := IntermediateExtensionSanity.nonempty_image_iso
    (((P.perverse X).homology 0).map ((P.adjShriek (𝟙 X)).unit.app F.obj))
  obtain ⟨e'⟩ := pHeart_id_obj_iso (P.perverse X) F
  exact ⟨(P.perverse X).heart.ι.mapIso (e ≪≫ (asIso
    (((P.perverse X).homology 0).map ((P.adjShriek (𝟙 X)).unit.app F.obj))).symm) ≪≫ e'⟩

end

end IntersectionComplexBasicSanity
