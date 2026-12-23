import Canon.Lemmas.Algebra.Homology.TopDegreeDerived
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.Augmentation
import Canon.Lemmas.ClassicalLanglands.SixOperations.RelativeDeRhamCoregular
import Canon.Lemmas.ClassicalLanglands.SixOperations.RelativeDeRhamTop
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence

/-!
# The derived homomorphisms out of a presented bimodule, in degree `d`

Let a bimodule `T` be presented near every point by `d` commuting sections that are regular on the
right, and `I` a functorial injective resolution that receives the coresolution cut off in degree
`d`. Then `R^d Hom(T, -)` computed by the coresolution is `H^d Hom(T, I -)`, hence the tensor
product with the bimodule `H^d Hom(T, I R)`; on the terms of a complex, where the sections are
regular on them, there is no cohomology in the other degrees.

## Main results

* `DerivedCategory.topDegreeFunctorIso`: the functor in degree `d` by another resolution.
* `DerivedCategory.topDegreeIsoOf`: it computes the derived functor, shifted.
* `SheafRightQuotient.topDegreeTensorIso`, `SheafRightQuotient.isConcentratedOn_topValues`.
-/

noncomputable section

universe w w' u

open CategoryTheory Limits TopologicalSpace Opposite ComplexShape HomologicalComplex₂
  DerivedCategory

namespace DerivedCategory

variable {A : Type*} [Category* A] [Abelian A] {B : Type*} [Category* B] [Abelian B]
  {E : A ⥤ A} (ι : 𝟭 A ⟶ E) {F : A ⥤ B} [F.Additive] (d : ℕ) [∀ X, Mono (ι.app X)]
  [PreservesFiniteLimits F] {P : ObjectProperty A}
  (hP : F.IsAcyclicClass P) [P.IsClosedUnderIsomorphisms] (hd : ∀ X, P.CosyzygiesIn d X)
  (hE : ∀ X, P (E.obj X)) {K L : CochainComplex A ℤ}

section Resolution

variable {I : A ⥤ CochainComplex A ℤ} (θ : truncatedCoresolution ι d ⟶ I)
  [∀ M, QuasiIso (θ.app M)] (hI : ∀ M q, P ((I.obj M).X q))

include hP hd hE hI

/-- The coresolution and a resolution with terms in the class have the same values. -/
theorem quasiIso_map_truncatedCoresolution (M : A) :
    QuasiIso ((F.mapHomologicalComplex _).map (θ.app M)) :=
  hP.quasiIso_map_of_cosyzygiesIn hd _
    (truncatedCoresolution_X_mem ι (fun _ ↦ hP.of_isZero) hE d hd M) (hI M)

theorem isIso_whiskerRight_truncatedCoresolution (q : ℤ) :
    IsIso (Functor.whiskerRight θ
      (F.mapHomologicalComplex _ ⋙ HomologicalComplex.homologyFunctor B _ q)) := by
  suffices ∀ M, IsIso ((Functor.whiskerRight θ (F.mapHomologicalComplex _ ⋙
    HomologicalComplex.homologyFunctor B _ q)).app M) from NatIso.isIso_of_isIso_app _
  intro M
  have := quasiIso_map_truncatedCoresolution ι d hP hd hE θ hI M
  exact (quasiIsoAt_iff_isIso_homologyMap _ _).1 (this.quasiIsoAt q)

/-- The `d`-th derived functor by such a resolution. -/
def topDegreeFunctorIso : topDegreeFunctor ι F d ≅
    I ⋙ F.mapHomologicalComplex _ ⋙ HomologicalComplex.homologyFunctor B _ (d : ℤ) :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (truncatedCoresolution ι d ⋙ F.mapHomologicalComplex _)
      ((HomologicalComplex.homologyFunctor B _ 0).shiftIso (d : ℤ) 0 d (add_zero _)) ≪≫
    Functor.associator _ _ _ ≪≫
    @asIso _ _ _ _ _ (isIso_whiskerRight_truncatedCoresolution ι d hP hd hE θ hI d)

include θ in
/-- The values are concentrated in degree `d` where those on the resolution are. -/
theorem isConcentratedOn_topValues_of_exactAt (hb : ∃ b : ℤ, ∀ p, b < p → IsZero (K.X p))
    (hK : ∀ p (i : ℤ), i ≠ d → ((F.mapHomologicalComplex _).obj (I.obj (K.X p))).ExactAt i) :
    IsConcentratedOn (topValues ι F d) K := by
  refine ⟨hb, fun p i hi ↦ ?_⟩
  have := quasiIso_map_truncatedCoresolution ι d hP hd hE θ hI (K.X p)
  have h := (quasiIsoAt_iff_exactAt' ((F.mapHomologicalComplex _).map (θ.app (K.X p)))
    ((d : ℤ) + i) (hK p ((d : ℤ) + i) (by omega))).1 (this.quasiIsoAt _)
  rw [HomologicalComplex.exactAt_iff_isZero_homology] at h ⊢
  exact h.of_iso (((HomologicalComplex.homologyFunctor B (up ℤ) 0).shiftIso (d : ℤ) i (d + i)
    rfl).app ((F.mapHomologicalComplex (up ℤ)).obj ((truncatedCoresolution ι d).obj (K.X p))))

end Resolution

variable [E.PreservesZeroMorphisms] [EnoughInjectives A] [EnoughInjectives B]
  [∀ K : HomologicalComplex₂ A (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ K : HomologicalComplex₂ B (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w'} B] [(Qh (C := A)).IsLeftAdjoint]
  [P.IsClosedUnderFiniteProducts]
  (hres : ∀ K : CochainComplex A ℤ, ∃ (I : CochainComplex A ℤ) (f : K ⟶ I),
    I.IsKInjective ∧ QuasiIso f ∧ ∀ n, Injective (I.X n))
  {G : A ⥤ B} [G.PreservesZeroMorphisms] (τ : topDegreeFunctor ι F d ≅ G)

/-- The comparison with a functor isomorphic to the `d`-th derived functor. -/
def topDegreeIsoOf (hK : IsConcentratedOn (topValues ι F d) K) :
    ((kInjectiveDerived F).obj (Q.obj K))⟦(d : ℤ)⟧ ≅
      Q.obj ((G.mapHomologicalComplex (up ℤ)).obj K) :=
  topDegreeIso ι d hP hd hE hres K hK ≪≫
    Q.mapIso ((NatIso.mapHomologicalComplex τ (up ℤ)).app K)

/-- That comparison is natural. -/
theorem topDegreeIsoOf_naturality (hK : IsConcentratedOn (topValues ι F d) K)
    (hL : IsConcentratedOn (topValues ι F d) L) (φ : K ⟶ L) :
    ((kInjectiveDerived F).map (Q.map φ))⟦(d : ℤ)⟧' ≫
        (topDegreeIsoOf ι d hP hd hE hres τ hL).hom =
      (topDegreeIsoOf ι d hP hd hE hres τ hK).hom ≫
        Q.map ((G.mapHomologicalComplex (up ℤ)).map φ) := by
  have h := topDegreeIso_naturality ι d hP hd hE hres hK hL φ
  simp only [topDegreeIsoOf, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Category.assoc]
  rw [← Category.assoc, h, Category.assoc, ← Q.map_comp, ← Q.map_comp]
  exact congrArg (fun ψ ↦ _ ≫ Q.map ψ)
    ((NatIso.mapHomologicalComplex τ (up ℤ)).hom.naturality φ)

end DerivedCategory

namespace ClassicalLanglands.SixOperations.SheafRightQuotient

open RightQuotient

variable {X : TopCat.{u}} {R R' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {d : ℕ}
  {T : RelativeBimodule (𝟙 X) R.obj R'.obj}
  (h : ∀ x : X, ∃ (U : Opens X) (_ : x ∈ U) (e : T.carrier.obj (op U))
    (a : Fin d → R.obj.obj (op U)),
    IsPresentedBy T e a ∧ (∀ i i', Commute (a i) (a i')) ∧ IsLocallyRightRegular R a)
  {E : SheafOfModules.{u} R ⥤ SheafOfModules.{u} R} [E.PreservesZeroMorphisms]
  (ι : 𝟭 (SheafOfModules.{u} R) ⟶ E) [∀ M, Mono (ι.app M)] (hE : ∀ M, Injective (E.obj M))
  {I : SheafOfModules.{u} R ⥤ CochainComplex (SheafOfModules.{u} R) ℤ}
  (θ : truncatedCoresolution ι d ⟶ I) [∀ M, QuasiIso (θ.app M)]
  (hI : ∀ M q, Injective ((I.obj M).X q))

/-- The augmentation of the resolution. -/
abbrev resolutionη : HomologicalComplex.single (SheafOfModules.{u} R) (up ℤ) 0 ⟶ I :=
  toTruncatedCoresolution ι d ≫ θ

omit [E.PreservesZeroMorphisms] in
theorem quasiIso_resolutionη_app (M : SheafOfModules.{u} R) :
    QuasiIso ((resolutionη ι θ).app M) := by
  have := quasiIso_toTruncatedCoresolution_app ι d M
  rw [NatTrans.comp_app]
  infer_instance

/-- The bimodule `R^d Hom(T, R)`. -/
abbrev topDegreeBimodule : RelativeBimodule (𝟙 X) R'.obj R.obj :=
  haveI := quasiIso_resolutionη_app ι θ
  topBimodule (resolutionη ι θ) hI h

/-- The `d`-th derived functor of `Hom(T, -)` is the tensor product with its bimodule. -/
def topDegreeTensorIso :
    topDegreeFunctor ι T.sheafHom d ≅ (topDegreeBimodule h ι θ hI).sheafTensorOnSheaves :=
  haveI := quasiIso_resolutionη_app ι θ
  have hP := isAcyclicClass_homCoregular h
  haveI : (homCoregular T d).IsClosedUnderIsomorphisms := ⟨hP.of_iso⟩
  haveI : PreservesFiniteLimits T.sheafHom :=
    haveI := T.sheafTensorAdjunction.rightAdjoint_preservesLimits.{0, 0}
    inferInstance
  topDegreeFunctorIso ι d hP cosyzygiesIn_homCoregular (fun M ↦ have := hE M; hP.of_injective _) θ
      (fun M q ↦ have := hI M q; hP.of_injective _) ≪≫
    (topFunctorIso (resolutionη ι θ) hI h).symm

omit [E.PreservesZeroMorphisms] in
include h hE hI θ in
/-- Where the sections are regular on the germs of the terms of a complex bounded above, the
values at the terms are concentrated in degree `d`. -/
theorem isConcentratedOn_topValues {K : CochainComplex (SheafOfModules.{u} R) ℤ}
    (hb : ∃ b : ℤ, ∀ p, b < p → IsZero (K.X p))
    (hK : ∀ p, ∀ x : X, ∃ (U : Opens X) (hx : x ∈ U) (e : T.carrier.obj (op U))
      (a : Fin d → R.obj.obj (op U)), IsPresentedBy T e a ∧ (∀ i i', Commute (a i) (a i')) ∧
        IsLocallyRightRegular R a ∧ IsStalkRegular R a hx (K.X p)) :
    IsConcentratedOn (topValues ι T.sheafHom d) K := by
  have := quasiIso_resolutionη_app ι θ
  have hP := isAcyclicClass_homCoregular h
  have : (homCoregular T d).IsClosedUnderIsomorphisms := ⟨hP.of_iso⟩
  have : PreservesFiniteLimits T.sheafHom :=
    have := T.sheafTensorAdjunction.rightAdjoint_preservesLimits.{0, 0}
    inferInstance
  exact isConcentratedOn_topValues_of_exactAt ι d hP cosyzygiesIn_homCoregular
    (fun M ↦ have := hE M; hP.of_injective _) θ (fun M q ↦ have := hI M q; hP.of_injective _) hb
    fun p i hi ↦ exactAt_sheafHom (hI (K.X p)) ((resolutionη ι θ).app (K.X p)) (hK p) hi

end ClassicalLanglands.SixOperations.SheafRightQuotient

end
