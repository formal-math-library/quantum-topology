import Canon.Lemmas.Algebra.Homology.DerivedCategory.KInjectiveDerivedComposition
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.BimoduleIso
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.OverInverseImage
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.Adjunction
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.Amplitude
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.RestrictedPresentation
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.RestrictionStalk
import Canon.Lemmas.ClassicalLanglands.SixOperations.ComponentShiftPropertiesHom
import Canon.Lemmas.ClassicalLanglands.SixOperations.RelativeDeRhamMinus

/-!
# The derived restriction along a closed embedding, on one part

Let `f : X ⟶ Y`, `T` an `(f⁻¹R, R')`-bimodule and `D ⊆ X` an open on which `T` is presented by
pullbacks of `d` commuting sections of `R`, regular on the right and on the stalks of `R`. On `D`
the derived functor of `M ↦ Hom(T, f⁻¹M)` is inverse image followed by that of `Hom(T, -)`, hence,
shifted by `d` and on objects bounded above, the derived tensor product with a bimodule `T'` whose
extension to `f⁻¹R` is isomorphic on `D` to the top cohomology of `Hom(T, -)`.

## Main results

* `SheafRightQuotient.embeddingRestrictionPartIso`: the composition.
* `SheafRightQuotient.nonempty_minusEmbeddingRestrictionPartIso`: the comparison.
-/

noncomputable section

universe w w' w'' u

open CategoryTheory Limits TopologicalSpace Opposite ComplexShape HomologicalComplex₂
  DerivedCategory SheafOfModules

namespace DerivedCategory

variable {A A' B : Type*} [Category* A] [Abelian A] [Category* A'] [Abelian A'] [Category* B]
  [Abelian B] [HasDerivedCategory.{w} A] [HasDerivedCategory.{w''} A'] [HasDerivedCategory.{w''} B]
  {Φ : DerivedCategory A' ⥤ DerivedCategory B} {Ψ : DerivedCategory A ⥤ DerivedCategory B}
  (F : A ⥤ A') [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {res : CochainComplex A ℤ ⥤ CochainComplex A ℤ} (aug : res ⟶ 𝟭 _)
  (haug : ∀ K : CochainComplex A ℤ, (∃ n, K.IsStrictlyLE n) → QuasiIso (aug.app K))
  {G' : CochainComplex A' ℤ ⥤ CochainComplex B ℤ} {G : CochainComplex A ℤ ⥤ CochainComplex B ℤ}
  (τ : res ⋙ F.mapHomologicalComplex (up ℤ) ⋙ G' ≅ G) (fac : Q ⋙ Ψ ≅ G ⋙ Q)
  (e : ∀ K : CochainComplex A ℤ, (∃ n, K.IsStrictlyLE n) →
    (Φ.obj (Q.obj ((F.mapHomologicalComplex (up ℤ)).obj (res.obj K))) ≅
      Q.obj (G'.obj ((F.mapHomologicalComplex (up ℤ)).obj (res.obj K)))))
  (he : ∀ {K L : CochainComplex A ℤ} (hK : ∃ n, K.IsStrictlyLE n) (hL : ∃ n, L.IsStrictlyLE n)
    (φ : K ⟶ L), Φ.map (Q.map ((F.mapHomologicalComplex (up ℤ)).map (res.map φ))) ≫ (e L hL).hom =
      (e K hK).hom ≫ Q.map (G'.map ((F.mapHomologicalComplex (up ℤ)).map (res.map φ))))

include he in
/-- A functor after an exact one, computed through a resolution. -/
def minusIsoOfExactResolution :
    (TStructure.t (C := A)).minus.ι ⋙ F.mapDerivedCategory ⋙ Φ ≅
      (TStructure.t (C := A)).minus.ι ⋙ Ψ :=
  minusIsoOfResolution (G₀ := F.mapHomologicalComplex (up ℤ) ⋙ G') aug haug τ fac
    (fun K hK => Φ.mapIso (F.mapDerivedCategoryFactors.app (res.obj K)) ≪≫ e K hK)
    fun {K L} hK hL φ => by
      have h := congrArg Φ.map (F.mapDerivedCategoryFactors.hom.naturality (res.map φ))
      simp only [Functor.map_comp, Functor.comp_map] at h
      simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Functor.comp_map, Category.assoc]
      rw [← Category.assoc, h, Category.assoc]
      exact congrArg (_ ≫ ·) (he hK hL φ)

section TopDegree

variable {E : A' ⥤ A'} [E.PreservesZeroMorphisms] (ι : 𝟭 A' ⟶ E) {H : A' ⥤ B} [H.Additive] (d : ℕ)
  [∀ X, Mono (ι.app X)] [PreservesFiniteLimits H] {P : ObjectProperty A'}
  (hP : H.IsAcyclicClass P) [P.IsClosedUnderIsomorphisms] [P.IsClosedUnderFiniteProducts]
  (hd : ∀ X, P.CosyzygiesIn d X) (hE : ∀ X, P (E.obj X)) [EnoughInjectives A'] [EnoughInjectives B]
  [∀ K : HomologicalComplex₂ A' (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ K : HomologicalComplex₂ B (up ℤ) (up ℤ), K.HasTotal (up ℤ)] [(Qh (C := A')).IsLeftAdjoint]
  (hres : ∀ K : CochainComplex A' ℤ, ∃ (I : CochainComplex A' ℤ) (f : K ⟶ I),
    I.IsKInjective ∧ QuasiIso f ∧ ∀ n, Injective (I.X n))
  {H' : A' ⥤ B} [H'.PreservesZeroMorphisms] (σ : topDegreeFunctor ι H d ≅ H')
  (hconc : ∀ K : CochainComplex A ℤ, (∃ n, K.IsStrictlyLE n) →
    IsConcentratedOn (topValues ι H d) ((F.mapHomologicalComplex (up ℤ)).obj (res.obj K)))
  (τ' : res ⋙ F.mapHomologicalComplex (up ℤ) ⋙ H'.mapHomologicalComplex (up ℤ) ≅ G)

/-- Where an exact functor after a resolution makes the values of `H` concentrated in degree `d`,
they compute the derived functor of `H`, shifted, after the exact functor. -/
def minusIsoOfExactTopDegree :
    (TStructure.t (C := A)).minus.ι ⋙ F.mapDerivedCategory ⋙
        (kInjectiveDerived H ⋙ shiftFunctor _ (d : ℤ)) ≅
      (TStructure.t (C := A)).minus.ι ⋙ Ψ :=
  minusIsoOfExactResolution F aug haug τ' fac
    (fun K hK => topDegreeIsoOf ι d hP hd hE hres σ (hconc K hK))
    fun hK hL _ => topDegreeIsoOf_naturality ι d hP hd hE hres σ (hconc _ hK) (hconc _ hL) _

end TopDegree

end DerivedCategory

namespace ClassicalLanglands.SixOperations.SheafRightQuotient

open RelativeBimodule

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {R' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  (T : RelativeBimodule (𝟙 X) (inverseImageRing f R.obj).obj R'.obj) (D : Opens X) (d : ℕ)

/-- `T` is presented near every point of `D` by pullbacks of `d` commuting sections of `R`,
regular on the right and on the stalk of `R`. -/
def IsPresentedByPullbacks : Prop :=
  ∀ x ∈ D, ∃ (U : Opens X) (hx : x ∈ U) (e : T.carrier.obj (op U)) (V : Opens Y)
    (hUV : U ≤ (Opens.map f).obj V) (b : Fin d → R.obj.obj (op V)),
    IsPresentedBy T e (pullSections hUV b) ∧ (∀ l l', Commute (b l) (b l')) ∧
      IsLocallyRightRegular R b ∧ IsStalkRegular R b (apply_mem hUV hx) (SheafOfModules.unit R)

variable (f R) in
/-- `f⁻¹` followed by restriction to `D`. -/
abbrev inverseImageTo :
    SheafOfModules.{u} R ⥤ SheafOfModules.{u} (restrictSheafRing D (inverseImageRing f R.obj)) :=
  inverseImageModules f R ⋙ restrictModules D (inverseImageRing f R.obj)

/-- `T` on `D`. -/
abbrev partBimodule : RelativeBimodule (𝟙 ((Opens.toTopCat X).obj D))
    (restrictSheafRing D (inverseImageRing f R.obj)).obj (restrictSheafRing D R').obj :=
  T.restrictSheafOpen (id_comp_inclusion' D)

/-- The sections act coregularly on the inverse images of injective modules. -/
def IsCoregularOnPullbacks (y : (Opens.toTopCat X).obj D)
    (U : Opens ((Opens.toTopCat X).obj D)) (hy : y ∈ U) (_ : (partBimodule T D).carrier.obj (op U))
    (a : Fin d → (restrictSheafRing D (inverseImageRing f R.obj)).obj.obj (op U)) : Prop :=
  ∀ M : SheafOfModules.{u} R, Injective M →
    IsStalkCoregular (restrictSheafRing D (inverseImageRing f R.obj)) a hy
      ((inverseImageTo f R D).obj M)

variable {T D d} (h : IsPresentedByPullbacks T D d)
include h

/-- On `D` the bimodule is presented near every point. -/
theorem IsPresentedByPullbacks.isPresentedNear :
    IsPresentedNear (partBimodule T D) d (IsCoregularOnPullbacks T D d) := fun y => by
  obtain ⟨U, hx, e, V, hUV, b, hT, hc, hreg, -⟩ := h y.1 y.2
  exact ⟨traceOpen D U, hx, _, restrictElts D (pullSections hUV b),
    fun M hM => isStalkCoregular_restrictModules D _ hx
      ((isStalkCoregular_pullSections hUV b hx M).2
        fun i _ ht => exists_stalkSMul_eq R b hc hreg (apply_mem hUV hx) M i ht),
    hT.restrictOpen D, commute_restrictElts D _ fun l l' => (hc l l').map (toGerms hUV),
    isLocallyRightRegular_restrictElts D _ (isLocallyRightRegular_pullSections hUV b hreg)⟩

/-- The same, with the sections regular on the terms of inverse images of regular modules. -/
theorem IsPresentedByPullbacks.exists_regular (y : (Opens.toTopCat X).obj D) :
    ∃ (U : Opens ((Opens.toTopCat X).obj D)) (hy : y ∈ U)
      (e : (partBimodule T D).carrier.obj (op U))
      (a : Fin d → (restrictSheafRing D (inverseImageRing f R.obj)).obj.obj (op U)),
      IsPresentedBy (partBimodule T D) e a ∧ (∀ i i', Commute (a i) (a i')) ∧
      IsLocallyRightRegular (restrictSheafRing D (inverseImageRing f R.obj)) a ∧
      ∀ {k : Type u} [Field k] (α : constRing Y k ⟶ R.obj)
        (K : CochainComplex (SheafOfModules.{u} R) ℤ) (p : ℤ),
        IsStalkRegular (restrictSheafRing D (inverseImageRing f R.obj)) a hy
          ((inverseImageTo f R D).obj (((sheafResolution α).obj K).X p)) := by
  obtain ⟨U, hx, e, V, hUV, b, hT, hc, hreg, hR⟩ := h y.1 y.2
  refine ⟨traceOpen D U, hx, _, restrictElts D (pullSections hUV b), hT.restrictOpen D,
    commute_restrictElts D _ fun l l' => (hc l l').map (toGerms hUV),
    isLocallyRightRegular_restrictElts D _ (isLocallyRightRegular_pullSections hUV b hreg),
    fun α K p => isStalkRegular_restrictModules D _ hx ((isStalkRegular_pullSections hUV b hx _).2
      (isStalkRegular_sheafResolution_X R b (apply_mem hUV hx) α hR K p))⟩

/-- Presentations near every point of `D`. -/
theorem IsPresentedByPullbacks.exists_presentation (y : (Opens.toTopCat X).obj D) :
    ∃ (U : Opens ((Opens.toTopCat X).obj D)) (_ : y ∈ U)
      (e : (partBimodule T D).carrier.obj (op U))
      (a : Fin d → (restrictSheafRing D (inverseImageRing f R.obj)).obj.obj (op U)),
      IsPresentedBy (partBimodule T D) e a ∧ (∀ i i', Commute (a i) (a i')) ∧
        IsLocallyRightRegular (restrictSheafRing D (inverseImageRing f R.obj)) a :=
  let ⟨U, hy, e, a, hT, hc, hreg, _⟩ := h.exists_regular y
  ⟨U, hy, e, a, hT, hc, hreg⟩

variable [HasDerivedCategory.{w} (SheafOfModules.{u} R)]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} R')]
  [HasDerivedCategory.{w''} (SheafOfModules.{u} (restrictSheafRing D R'))]
  [HasDerivedCategory.{w''} (SheafOfModules.{u} (restrictSheafRing D (inverseImageRing f R.obj)))]
  [(DerivedCategory.Qh (C := SheafOfModules.{u} R)).IsLeftAdjoint]
  [(DerivedCategory.Qh
    (C := SheafOfModules.{u} (restrictSheafRing D (inverseImageRing f R.obj)))).IsLeftAdjoint]

/-- **The composition on `D`**: `RHom(T, f⁻¹M)|D` is `RHom(T|D, (f⁻¹M)|D)`. -/
def embeddingRestrictionPartIso :
    kInjectiveDerived T.embeddingRestriction ⋙ (restrictModules D R').mapDerivedCategory ≅
      (inverseImageTo f R D).mapDerivedCategory ⋙
        kInjectiveDerived (partBimodule T D).sheafHom :=
  haveI : PreservesFiniteLimits (partBimodule T D).sheafHom :=
    haveI := (partBimodule T D).sheafTensorAdjunction.rightAdjoint_preservesLimits.{0, 0}
    inferInstance
  kInjectiveDerivedCompExactIso (H := inverseImageTo f R D ⋙ (partBimodule T D).sheafHom)
      (Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ (T.sheafHomRestrictIso (id_comp_inclusion' D) fun _ hx => hx) ≪≫
        (Functor.associator _ _ _).symm) ≪≫
    exactCompKInjectiveDerivedIso (isAcyclicClass_coregularClass h.isPresentedNear)
      cosyzygiesIn_coregularClass
      (fun K => by
        have := SheafOfModules.isGrothendieckAbelian
          (restrictSheafRing D (inverseImageRing f R.obj))
        obtain ⟨I, η, hη⟩ := CochainComplex.exists_functorial_kInjective_resolution.{u}
          (SheafOfModules.{u} (restrictSheafRing D (inverseImageRing f R.obj)))
        exact ⟨I.obj K, η.app K, (hη K).2.2.1, (hη K).2.1, (hη K).2.2.2⟩)
      (inverseImageTo f R D)
      (fun K => by
        have := SheafOfModules.isGrothendieckAbelian R
        obtain ⟨I, η, hη⟩ := CochainComplex.exists_functorial_kInjective_resolution.{u}
          (SheafOfModules.{u} R)
        exact ⟨I.obj K, η.app K, (hη K).2.2.1, (hη K).2.1, (hη K).2.2.2⟩)
      (fun M hM x U hx e a hA _ _ _ => hA M hM)

variable {k : Type u} [Field k] (α : constRing Y k ⟶ R.obj)
  {T' : RelativeBimodule f R'.obj R.obj} (hT' : TopCat.Presheaf.IsSheaf T'.carrier.presheaf)

/-- **The comparison on `D`**: on objects bounded above `RHom(T, f⁻¹M)|D [d]` is `(T' ⊗^L M)|D`,
if `T'` over `f⁻¹R` is isomorphic on `D` to every top cohomology bimodule of `Hom(T, -)`. -/
theorem nonempty_minusEmbeddingRestrictionPartIso
    (hiso : ∀ {I : SheafOfModules.{u} (restrictSheafRing D (inverseImageRing f R.obj)) ⥤
        CochainComplex (SheafOfModules.{u} (restrictSheafRing D (inverseImageRing f R.obj))) ℤ}
      (η : HomologicalComplex.single _ (up ℤ) 0 ⟶ I) [∀ M, QuasiIso (η.app M)]
      (hI : ∀ M q, Injective ((I.obj M).X q)),
      Nonempty (IsoOn (topBimodule η hI h.exists_presentation)
        ((T'.overInverseImage hT').restrictSheafOpen (id_comp_inclusion' D)) ⊤)) :
    Nonempty ((TStructure.t (C := SheafOfModules.{u} R)).minus.ι ⋙
        (kInjectiveDerived T.embeddingRestriction ⋙ (restrictModules D R').mapDerivedCategory) ⋙
          shiftFunctor _ (d : ℤ) ≅
      (TStructure.t (C := SheafOfModules.{u} R)).minus.ι ⋙
        derivedTensor α T' ⋙ (restrictModules D R').mapDerivedCategory) := by
  have := SheafOfModules.isGrothendieckAbelian (restrictSheafRing D (inverseImageRing f R.obj))
  have := SheafOfModules.isGrothendieckAbelian (restrictSheafRing D R')
  obtain ⟨E, _, ι, hι, hE⟩ := exists_functorial_injective_mono.{u}
    (SheafOfModules.{u} (restrictSheafRing D (inverseImageRing f R.obj)))
  obtain ⟨J, η, hη⟩ := CochainComplex.exists_functorial_kInjective_resolution.{u}
    (SheafOfModules.{u} (restrictSheafRing D (inverseImageRing f R.obj)))
  let θ : truncatedCoresolution ι d ⟶ truncatedCoresolution ι d ⋙ J :=
    { app M := η.app _, naturality _ _ g := η.naturality _ }
  have hθ : ∀ M, QuasiIso (θ.app M) := fun M => (hη _).2.1
  have hI : ∀ M q, Injective (((truncatedCoresolution ι d ⋙ J).obj M).X q) :=
    fun M => (hη _).2.2.2
  have := quasiIso_resolutionη_app ι θ
  obtain ⟨σ⟩ := hiso (resolutionη ι θ) hI
  let F := inverseImageTo f R D
  let T'' := topDegreeBimodule h.exists_presentation ι θ hI
  let G₀ := F ⋙ T''.sheafTensorOnSheaves
  let ψ : G₀ ≅ T'.sheafTensorOnSheaves ⋙ restrictModules D R' :=
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (inverseImageModules f R) (Functor.isoWhiskerLeft _
          (Functor.isoWhiskerLeft (SheafOfModules.forget _) σ.sheafTensorIso) ≪≫
        sheafTensorOnSheavesRestrictIso D (T'.overInverseImage hT') (id_comp_inclusion' D)) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (T'.inverseImageTensorIso hT') _
  let Ψ := derivedTensor α T' ⋙ (restrictModules D R').mapDerivedCategory
  let aug : sheafResolution α ⟶ 𝟭 (CochainComplex (SheafOfModules.{u} R) ℤ) :=
    sheafResolutionAugmentation α ≫
      (Functor.mapHomologicalComplexIdIso (SheafOfModules.{u} R) (up ℤ)).hom
  have hP := isAcyclicClass_homCoregular h.exists_presentation
  have : (homCoregular (partBimodule T D) d).IsClosedUnderIsomorphisms := ⟨hP.of_iso⟩
  have := hP.isClosedUnderFiniteProducts
  have : PreservesFiniteLimits (partBimodule T D).sheafHom :=
    have := (partBimodule T D).sheafTensorAdjunction.rightAdjoint_preservesLimits.{0, 0}
    inferInstance
  refine ⟨Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight (embeddingRestrictionPartIso h) _ ≪≫
    Functor.associator _ _ _) ≪≫
    DerivedCategory.minusIsoOfExactTopDegree F (Ψ := Ψ) aug (fun K hK => ?_)
      (G := tensorComplex α T' ⋙ (restrictModules D R').mapHomologicalComplex (up ℤ))
      ?_ ι d hP cosyzygiesIn_homCoregular (fun M => have := hE M; hP.of_injective _)
      (fun K => ⟨_, η.app K, (hη K).2.2.1, (hη K).2.1, (hη K).2.2.2⟩)
      (topDegreeTensorIso h.exists_presentation ι hE θ hI) (fun K ⟨n, hn⟩ => ?_) ?_⟩
  · have := quasiIso_sheafResolutionAugmentation_app α K (b := hK.choose) fun p hp =>
      haveI := hK.choose_spec; K.isZero_of_isStrictlyLE hK.choose p hp
    exact quasiIso_comp _ _
  · exact (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (derivedTensorFactors α T') _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (restrictModules D R').mapDerivedCategoryFactors ≪≫
      (Functor.associator _ _ _).symm
  · refine isConcentratedOn_topValues h.exists_presentation ι hE θ hI
      ⟨n, fun p hp => F.map_isZero (isZero_sheafResolution_X α K
        (fun q hq => CochainComplex.isZero_of_isStrictlyLE K n q hq) p hp)⟩ fun p y => ?_
    obtain ⟨U, hy, e, a, hT, hc, hreg, hR⟩ := h.exists_regular y
    exact ⟨U, hy, e, a, hT, hc, hreg, hR α K p⟩
  · exact Functor.isoWhiskerLeft _
      (Functor.mapHomologicalComplexCompIso (Iso.refl G₀) (up ℤ) ≪≫
        NatIso.mapHomologicalComplex ψ (up ℤ) ≪≫
        (Functor.mapHomologicalComplexCompIso (Iso.refl _) (up ℤ)).symm) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (T'.sheafResolutionTensorIso α) _

end ClassicalLanglands.SixOperations.SheafRightQuotient

end
