import Canon.Lemmas.Algebra.Homology.FunctorialInjectiveMono
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.Derived
import Canon.Lemmas.ClassicalLanglands.SheafOfModules.GrothendieckAbelian
import Canon.Lemmas.ClassicalLanglands.SixOperations.BoundedAboveComparison
import Canon.Lemmas.ClassicalLanglands.SixOperations.RelativeDeRhamInducedComplex
import Canon.Lemmas.ClassicalLanglands.SixOperations.RelativeDeRhamTopDegree

/-!
# The derived homomorphisms out of a presented bimodule are a derived tensor product

Let `T` be presented near every point by `d` commuting sections, regular on the right and, on the
stalks of `R`, on the left. On bounded above objects `RHom(T, -)[d]` is the derived tensor product
with the bimodule `H^d Hom(T, I R)`: both are computed on the resolution by induced modules, where
the germs are regular. For the transfer bimodule of a projection this turns the right adjoint of
the inverse image into the de Rham direct image.

## Main results

* `SheafRightQuotient.nonempty_derivedSheafHomTensorIso`.
-/

noncomputable section

universe w w' u

open CategoryTheory Limits TopologicalSpace Opposite ComplexShape HomologicalComplex₂
  DerivedCategory

namespace DerivedCategory

variable {A : Type*} [Category* A] [Abelian A] {B : Type*} [Category* B] [Abelian B]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w'} B]
  {Φ Ψ : DerivedCategory A ⥤ DerivedCategory B}
  {res : CochainComplex A ℤ ⥤ CochainComplex A ℤ} (aug : res ⟶ 𝟭 _)
  (haug : ∀ K : CochainComplex A ℤ, (∃ n, K.IsStrictlyLE n) → QuasiIso (aug.app K))
  {G₀ G : CochainComplex A ℤ ⥤ CochainComplex B ℤ} (τ : res ⋙ G₀ ≅ G) (fac : Q ⋙ Ψ ≅ G ⋙ Q)
  (e : ∀ K : CochainComplex A ℤ, (∃ n, K.IsStrictlyLE n) →
    (Φ.obj (Q.obj (res.obj K)) ≅ Q.obj (G₀.obj (res.obj K))))
  (he : ∀ {K L : CochainComplex A ℤ} (hK : ∃ n, K.IsStrictlyLE n) (hL : ∃ n, L.IsStrictlyLE n)
    (φ : K ⟶ L), Φ.map (Q.map (res.map φ)) ≫ (e L hL).hom =
      (e K hK).hom ≫ Q.map (G₀.map (res.map φ)))

include he in
/-- Two functors computed through a resolution are isomorphic on objects bounded above. -/
def minusIsoOfResolution :
    (TStructure.t (C := A)).minus.ι ⋙ Φ ≅ (TStructure.t (C := A)).minus.ι ⋙ Ψ :=
  minusIsoOfStrictlyLE
    (fun K hK ↦ (haveI := haug K hK; Φ.mapIso (asIso (Q.map (aug.app K))).symm) ≪≫ e K hK ≪≫
      Q.mapIso (τ.app K) ≪≫ (fac.app K).symm)
    (fun {K L} hK hL φ ↦ by
      have := haug K hK
      have := haug L hL
      have h₁ : Q.map φ ≫ inv (Q.map (aug.app L)) =
          inv (Q.map (aug.app K)) ≫ Q.map (res.map φ) := by
        rw [IsIso.comp_inv_eq, Category.assoc, ← Q.map_comp, aug.naturality, Q.map_comp,
          IsIso.inv_hom_id_assoc]
        rfl
      have h₂ : Q.map (G₀.map (res.map φ)) ≫ Q.map (τ.hom.app L) =
          Q.map (τ.hom.app K) ≫ Q.map (G.map φ) := by
        rw [← Q.map_comp, ← Q.map_comp]
        exact congrArg Q.map (τ.hom.naturality φ)
      have h₃ : Q.map (G.map φ) ≫ fac.inv.app L = fac.inv.app K ≫ Ψ.map (Q.map φ) :=
        fac.inv.naturality φ
      simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, asIso_inv, Iso.app_hom,
        Iso.app_inv, Category.assoc]
      rw [← Φ.map_comp_assoc, h₁, Φ.map_comp_assoc, reassoc_of% (he hK hL φ), reassoc_of% h₂, h₃])

section TopDegree

variable {E : A ⥤ A} [E.PreservesZeroMorphisms] (ι : 𝟭 A ⟶ E) {F : A ⥤ B} [F.Additive] (d : ℕ)
  [∀ X, Mono (ι.app X)] [PreservesFiniteLimits F] {P : ObjectProperty A}
  (hP : F.IsAcyclicClass P) [P.IsClosedUnderIsomorphisms] [P.IsClosedUnderFiniteProducts]
  (hd : ∀ X, P.CosyzygiesIn d X) (hE : ∀ X, P (E.obj X)) [EnoughInjectives A] [EnoughInjectives B]
  [∀ K : HomologicalComplex₂ A (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ K : HomologicalComplex₂ B (up ℤ) (up ℤ), K.HasTotal (up ℤ)] [(Qh (C := A)).IsLeftAdjoint]
  (hres : ∀ K : CochainComplex A ℤ, ∃ (I : CochainComplex A ℤ) (f : K ⟶ I),
    I.IsKInjective ∧ QuasiIso f ∧ ∀ n, Injective (I.X n))
  {H : A ⥤ B} [H.PreservesZeroMorphisms] (σ : topDegreeFunctor ι F d ≅ H)
  (hconc : ∀ K : CochainComplex A ℤ, (∃ n, K.IsStrictlyLE n) →
    IsConcentratedOn (topValues ι F d) (res.obj K))
  (τ' : res ⋙ H.mapHomologicalComplex (up ℤ) ≅ G)

/-- Where a resolution makes the values of `F` concentrated in degree `d`, it computes the derived
functor, shifted, on bounded above objects. -/
def minusIsoOfTopDegree :
    (TStructure.t (C := A)).minus.ι ⋙ (kInjectiveDerived F ⋙ shiftFunctor _ (d : ℤ)) ≅
      (TStructure.t (C := A)).minus.ι ⋙ Ψ :=
  minusIsoOfResolution aug haug τ' fac
    (fun K hK ↦ topDegreeIsoOf ι d hP hd hE hres σ (hconc K hK))
    fun hK hL φ ↦ topDegreeIsoOf_naturality ι d hP hd hE hres σ (hconc _ hK) (hconc _ hL)
      (res.map φ)

end TopDegree

end DerivedCategory

namespace ClassicalLanglands.SixOperations.SheafRightQuotient

open RightQuotient RelativeBimodule

variable {X : TopCat.{u}} {R R' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {d : ℕ}
  {T : RelativeBimodule (𝟙 X) R.obj R'.obj}
  (h : ∀ x : X, ∃ (U : Opens X) (hx : x ∈ U) (e : T.carrier.obj (op U))
    (a : Fin d → R.obj.obj (op U)), IsPresentedBy T e a ∧ (∀ i i', Commute (a i) (a i')) ∧
      IsLocallyRightRegular R a ∧ IsStalkRegular R a hx (SheafOfModules.unit R))

include h in
theorem exists_presentation (x : X) : ∃ (U : Opens X) (_ : x ∈ U) (e : T.carrier.obj (op U))
    (a : Fin d → R.obj.obj (op U)),
    IsPresentedBy T e a ∧ (∀ i i', Commute (a i) (a i')) ∧ IsLocallyRightRegular R a := by
  obtain ⟨U, hx, e, a, hT, hc, hreg, -⟩ := h x
  exact ⟨U, hx, e, a, hT, hc, hreg⟩

variable {k : Type u} [Field k] (α : constRing X k ⟶ R.obj)
  {E : SheafOfModules.{u} R ⥤ SheafOfModules.{u} R} [E.PreservesZeroMorphisms]
  (ι : 𝟭 (SheafOfModules.{u} R) ⟶ E) [∀ M, Mono (ι.app M)] (hE : ∀ M, Injective (E.obj M))
  {I : SheafOfModules.{u} R ⥤ CochainComplex (SheafOfModules.{u} R) ℤ}
  (θ : truncatedCoresolution ι d ⟶ I) [∀ M, QuasiIso (θ.app M)]
  (hI : ∀ M q, Injective ((I.obj M).X q))

omit [E.PreservesZeroMorphisms] in
include h hE hI θ in
/-- The values are concentrated on the resolution by induced modules. -/
theorem isConcentratedOn_sheafResolution (K : CochainComplex (SheafOfModules.{u} R) ℤ)
    (hK : ∃ n, K.IsStrictlyLE n) :
    IsConcentratedOn (topValues ι T.sheafHom d) ((sheafResolution α).obj K) := by
  obtain ⟨n, _⟩ := hK
  refine isConcentratedOn_topValues (exists_presentation h) ι hE θ hI
    ⟨n, fun p hp ↦ isZero_sheafResolution_X α K
      (fun q hq ↦ CochainComplex.isZero_of_isStrictlyLE K n q hq) p hp⟩ fun p x ↦ ?_
  obtain ⟨U, hx, e, a, hT, hc, hreg, hR⟩ := h x
  exact ⟨U, hx, e, a, hT, hc, hreg, isStalkRegular_sheafResolution_X R a hx α hR K p⟩

attribute [local instance high] Abelian.toPreadditive

variable [EnoughInjectives (SheafOfModules.{u} R)] [EnoughInjectives (SheafOfModules.{u} R')]
  [HasDerivedCategory.{w} (SheafOfModules.{u} R)] [HasDerivedCategory.{w'} (SheafOfModules.{u} R')]
  [(DerivedCategory.Qh (C := SheafOfModules.{u} R)).IsLeftAdjoint]
  (hres : ∀ K : CochainComplex (SheafOfModules.{u} R) ℤ,
    ∃ (J : CochainComplex (SheafOfModules.{u} R) ℤ) (f : K ⟶ J),
      J.IsKInjective ∧ QuasiIso f ∧ ∀ n, Injective (J.X n))

include hE hres in
/-- On bounded above objects `RHom(T, -)[d]` is the derived tensor product with the bimodule
`H^d Hom(T, I R)`. -/
theorem nonempty_derivedSheafHomTensorIso :
    Nonempty ((TStructure.t (C := SheafOfModules.{u} R)).minus.ι ⋙
        (kInjectiveDerived T.sheafHom ⋙ shiftFunctor _ (d : ℤ)) ≅
      (TStructure.t (C := SheafOfModules.{u} R)).minus.ι ⋙
        derivedTensor α (topDegreeBimodule (exists_presentation h) ι θ hI)) := by
  have hP := isAcyclicClass_homCoregular (exists_presentation h)
  have : (homCoregular T d).IsClosedUnderIsomorphisms := ⟨hP.of_iso⟩
  have := hP.isClosedUnderFiniteProducts
  have : PreservesFiniteLimits T.sheafHom :=
    have := T.sheafTensorAdjunction.rightAdjoint_preservesLimits.{0, 0}
    inferInstance
  exact ⟨DerivedCategory.minusIsoOfTopDegree (sheafResolutionAugmentation α)
    (fun K hK ↦ quasiIso_sheafResolutionAugmentation_app α K (b := hK.choose) fun p hp ↦
      haveI := hK.choose_spec; K.isZero_of_isStrictlyLE hK.choose p hp)
    (derivedTensorFactors α _) ι d hP cosyzygiesIn_homCoregular
    (fun M ↦ have := hE M; hP.of_injective _) hres
    (topDegreeTensorIso (exists_presentation h) ι hE θ hI)
    (isConcentratedOn_sheafResolution h α ι hE θ hI) (sheafResolutionTensorIso α _)⟩

end ClassicalLanglands.SixOperations.SheafRightQuotient

end
