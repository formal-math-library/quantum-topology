/-
The degrees of the transform of a sheaf by a sheaf.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.Convolution
import Canon.Lemmas.Algebra.Homology.AlternatingCech.LocalizationCover
import Canon.Lemmas.Algebra.Homology.ResolutionTensor.TwoBaseChanges
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.BoundedCoherentDevissage
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.DerivedTensorCoherent
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ExcessTensor
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PullbackFree
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PullbackSections
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PushforwardAffineLocus
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PushforwardSheaf
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PushforwardTwoMembers
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle

/-!
# The degrees of the transform of a sheaf by a sheaf

For a kernel which is a sheaf `K` on `X × Y` the transform of a sheaf `M` is the pushforward of
the derived tensor product of the pullback of `M` with `K`.  The cohomology of the latter is, open
by open, the Tor over the functions on `X` of the sections of `M` and of `K`, so it vanishes with
these and is killed by what kills `K`.  So the degrees of the transform are found from them and
from those of the pushforwards of sheaves.

## Main results

* `GradedRingDiagram.isZero_homology_derivedTensor_fst`
* `GradedRingDiagram.DerivedTensorOpen.smul_tot_homology_eq_zero`
* `GradedRingDiagram.isZero_homology_obj_of_homology`
* `GradedRingDiagram.isZero_homology_fourierMukai_single`
* `GradedRingDiagram.isZero_homology_fourierMukai_of_affine`
* `GradedRingDiagram.isZero_homology_fourierMukai_of_two`
-/

open CategoryTheory CategoryTheory.Linear Limits MonoidalCategory ComplexShape

open scoped TensorProduct

noncomputable section

/-- A flat module has no Tor outside degree zero. -/
theorem CochainComplex.exactAt_tensorRight_of_flat_coefficient {A : Type} [CommRing A]
    {L : ModuleCat.{0} A} {G : CochainComplex (ModuleCat.{0} A) ℤ}
    (ρ : G ⟶ (HomologicalComplex.single _ (up ℤ) 0).obj L) [QuasiIso ρ] (M : ModuleCat.{0} A)
    [Module.Flat A M] {p : ℤ} (hp : p ≠ 0) :
    (((tensorRight M).mapHomologicalComplex _).obj G).ExactAt p := by
  have hq := CochainComplex.quasiIso_tensorRight_of_flat_coefficient ρ M
  have := hq.quasiIsoAt p
  exact (exactAt_iff_of_quasiIsoAt (((tensorRight M).mapHomologicalComplex (up ℤ)).map ρ) p).2
    (ShortComplex.exact_of_isZero_X₂ _
      ((tensorRight M).map_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ _ hp)))

/-- A functor induced by an exact functor has its values at the objects in degree zero. -/
theorem DerivedCategory.nonempty_obj_singleFunctor_iso {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D] {F : C ⥤ D} [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {G : DerivedCategory C ⥤ DerivedCategory D} (e : G ≅ F.mapDerivedCategory) (M : C) {N : D}
    (hN : F.obj M = N) :
    Nonempty (G.obj ((DerivedCategory.singleFunctor C 0).obj M) ≅
      (DerivedCategory.singleFunctor D 0).obj N) := by
  subst hN
  exact ⟨e.app _ ≪≫ (F.mapDerivedCategorySingleFunctor 0).app M⟩

namespace AlgebraicGeometry.GradedRingDiagram

open DerivedCategory (homologyFunctor singleFunctor)

section Devissage

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q}
  (F : DerivedCategory X.Modules ⥤ DerivedCategory Y.Modules) [F.CommShift ℤ]

/-- The degrees of the value at a sheaf move with the sheaf. -/
theorem isZero_homology_obj_single {H : X.Modules} {p j : ℤ}
    (h : IsZero ((homologyFunctor Y.Modules (j - p)).obj
      (F.obj ((singleFunctor X.Modules 0).obj H)))) :
    IsZero ((homologyFunctor Y.Modules j).obj (F.obj ((singleFunctor X.Modules p).obj H))) := by
  let A := F.obj ((singleFunctor X.Modules 0).obj H)
  refine IsZero.of_iso (h.of_iso (((homologyFunctor Y.Modules 0).shiftIso (-p) j (j - p)
    (by omega)).app A)) ((homologyFunctor Y.Modules j).mapIso
      (F.mapIso ((((DerivedCategory.singleFunctors X.Modules).shiftIso (-p) p 0 (by omega)).app
        H).symm) ≪≫ (F.commShiftIso (-p)).app _))

variable [F.IsTriangulated]

/-- **The values of a triangulated functor at the cohomology bound the degrees of its value.** -/
theorem isZero_homology_obj_of_homology {A : DerivedCategory X.Modules} {a b : ℤ}
    (hA : ∀ p : ℤ, p < a ∨ b < p → IsZero ((homologyFunctor X.Modules p).obj A)) {j : ℤ}
    (h : ∀ p : ℤ, a ≤ p → p ≤ b → IsZero ((homologyFunctor Y.Modules (j - p)).obj
      (F.obj ((singleFunctor X.Modules 0).obj ((homologyFunctor X.Modules p).obj A))))) :
    IsZero ((homologyFunctor Y.Modules j).obj (F.obj A)) := by
  let K := DerivedCategory.Q.objPreimage A
  let e : DerivedCategory.Q.obj K ≅ A := DerivedCategory.Q.objObjPreimageIso A
  refine IsZero.of_iso ?_ ((homologyFunctor Y.Modules j).mapIso (F.mapIso e.symm))
  let hH (i : ℤ) : K.homology i ≅ (homologyFunctor X.Modules i).obj A :=
    ((DerivedCategory.homologyFunctorFactors X.Modules i).app K).symm ≪≫
      (homologyFunctor X.Modules i).mapIso e
  have : K.IsGE a := (CochainComplex.isGE_iff _ _).2 fun i hi =>
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).2 ((hA i (Or.inl hi)).of_iso (hH i))
  have : K.IsLE b := (CochainComplex.isLE_iff _ _).2 fun i hi =>
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).2 ((hA i (Or.inr hi)).of_iso (hH i))
  refine CochainComplex.induction_truncation (a := a) (b := b)
    (fun L => IsZero ((homologyFunctor Y.Modules j).obj (F.obj (DerivedCategory.Q.obj L)))) ?_
    (fun {L L'} f hf => ?_) (fun S hS h₁ h₃ => ?_) K fun p H ⟨i⟩ => ?_
  · exact (homologyFunctor Y.Modules j).map_isZero
      (F.map_isZero (DerivedCategory.Q.map_isZero (isZero_zero _)))
  · have : IsIso (DerivedCategory.Q.map f) :=
      (DerivedCategory.isIso_Q_map_iff_quasiIso _ f).2 hf
    exact ((homologyFunctor Y.Modules j).mapIso
      (F.mapIso (asIso (DerivedCategory.Q.map f)))).isZero_iff
  · exact ((homologyFunctor Y.Modules j).map_distinguished_exact _
      (F.map_distinguished _ (DerivedCategory.triangleOfSES_distinguished hS))).isZero_of_both_zeros
      (h₁.eq_of_src _ _) (h₃.eq_of_tgt _ _)
  · refine IsZero.of_iso ?_ ((homologyFunctor Y.Modules j).mapIso
      (F.mapIso ((DerivedCategory.singleFunctorIsoCompQ X.Modules p).app H).symm))
    by_cases hp : a ≤ p ∧ p ≤ b
    · exact isZero_homology_obj_single F ((h p hp.1 hp.2).of_iso
        ((homologyFunctor Y.Modules (j - p)).mapIso
          (F.mapIso ((singleFunctor X.Modules 0).mapIso (i ≪≫ hH p)))))
    · exact (homologyFunctor Y.Modules j).map_isZero (F.map_isZero
        ((singleFunctor X.Modules p).map_isZero ((hA p (by omega)).of_iso (i ≪≫ hH p))))

end Devissage

namespace DerivedTensorOpen

open AlgebraicGeometry.GradedRingDiagram.DerivedTensorOpen

variable {P : Type} [Preorder P] {X : GradedRingDiagram P} (M N : X.Modules)

/-- The sections of the cohomology of the derived tensor product of two modules. -/
theorem nonempty_tot_homology_iso (U : P)
    {F : CochainComplex (ModuleCat.{0} (X.ring U)) ℤ} [F.IsStrictlyLE 0]
    (hF : ∀ p, Module.Flat (X.ring U) (F.X p))
    (π : F ⟶ (HomologicalComplex.single _ (up ℤ) 0).obj ((totFunctor U).obj M)) [QuasiIso π]
    (n : ℤ) :
    Nonempty ((totFunctor U).obj ((homologyFunctor X.Modules n).obj (derivedTensorSingle M N)) ≅
      (((tensorRight ((totFunctor U).obj N)).mapHomologicalComplex (up ℤ)).obj F).homology n) := by
  obtain ⟨e⟩ := nonempty_homology_single_iso M N n
  obtain ⟨e'⟩ := nonempty_homology_diagonal_bar_iso M N U hF π n
  exact ⟨(totFunctor U).mapIso e ≪≫
    ((((RightModule.bar (Map.diagonal X).bimodule).obj
      (((GradedRingDiagram.externalProduct X X).obj M).obj N)).sc n).mapHomologyIso
        (totFunctor U)).symm ≪≫ e'⟩

/-- **What kills the second sheaf kills the cohomology of the derived tensor product.** -/
theorem smul_tot_homology_eq_zero (U : P) (b : X.ring U)
    (hb : ∀ y : Tot N U, b • y = 0) (n : ℤ)
    (x : Tot ((homologyFunctor X.Modules n).obj (derivedTensorSingle M N)) U) : b • x = 0 := by
  let R := projectiveResolution ((totFunctor U).obj M)
  let π : R.cochainComplex ⟶ (HomologicalComplex.single _ (up ℤ) 0).obj ((totFunctor U).obj M) :=
    R.π'
  have : QuasiIso π := inferInstanceAs (QuasiIso R.π')
  obtain ⟨e⟩ := nonempty_tot_homology_iso M N U (CochainComplex.flat_cochainComplex R) π n
  have hzero : ∀ z : R.cochainComplex.X n ⊗[X.ring U] ↑((totFunctor U).obj N), b • z = 0 := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact smul_zero b
    | add z z' hz hz' => rw [smul_add, hz, hz', add_zero]
    | tmul a y =>
      have hy : b • y = 0 := hb y
      rw [← TensorProduct.tmul_smul, hy, TensorProduct.tmul_zero]
  refine e.toLinearEquiv.injective (Eq.trans (map_smul e.toLinearEquiv b x)
    (Eq.trans (ShortComplex.smul_homology_eq_zero _ b (fun z => hzero z) _)
      (map_zero e.toLinearEquiv).symm))

end DerivedTensorOpen

section Tensor

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q} (M : X.Modules) (N : (X.prod Y).Modules)

/-- The derived pullback of a sheaf along the projection is the sheaf pulled back. -/
theorem nonempty_derivedPullback_fst_single_iso :
    Nonempty ((derivedPullback (Map.fst X Y)).obj ((singleFunctor X.Modules 0).obj M) ≅
      (singleFunctor _ 0).obj ((RightModule.tensorWith (Map.fst X Y).bimodule).obj M)) :=
  DerivedCategory.nonempty_obj_singleFunctor_iso (derivedPullbackIsoTensor (Map.fst X Y)) M rfl

/-- **The pullback of a sheaf is Tor-independent of a sheaf** on the product in the degrees in
which their sections are so over the functions on the first factor. -/
theorem isZero_homology_derivedTensor_fst {n : ℤ}
    (h : ∀ (U : P × Q) (G : CochainComplex (ModuleCat.{0} (X.ring U.1)) ℤ) (_ : G.IsStrictlyLE 0)
      (_ : ∀ p, Module.Flat (X.ring U.1) (G.X p))
      (ρ : G ⟶ (HomologicalComplex.single _ (up ℤ) 0).obj
        ((ModuleCat.restrictScalars ((Map.fst X Y).app U).toRingHom).obj ((totFunctor U).obj N))),
      QuasiIso ρ → (((tensorRight ((totFunctor U.1).obj M)).mapHomologicalComplex _).obj G).ExactAt
        n) :
    IsZero ((homologyFunctor (X.prod Y).Modules n).obj (DerivedTensorOpen.derivedTensorSingle
      ((RightModule.tensorWith (Map.fst X Y).bimodule).obj M) N)) := by
  refine isZero_of_totFunctor fun U => ?_
  let R := projectiveResolution
    ((totFunctor U).obj ((RightModule.tensorWith (Map.fst X Y).bimodule).obj M))
  let π : R.cochainComplex ⟶ (HomologicalComplex.single _ (up ℤ) 0).obj
      ((totFunctor U).obj ((RightModule.tensorWith (Map.fst X Y).bimodule).obj M)) :=
    R.π'
  have : QuasiIso π := inferInstanceAs (QuasiIso R.π')
  obtain ⟨e⟩ := DerivedTensorOpen.nonempty_tot_homology_iso
    ((RightModule.tensorWith (Map.fst X Y).bimodule).obj M) N U
    (CochainComplex.flat_cochainComplex R) π n
  refine IsZero.of_iso ((HomologicalComplex.exactAt_iff_isZero_homology _ _).1 ?_) e
  obtain ⟨eM⟩ := nonempty_tot_tensorWith_iso (Map.fst X Y) (N := M)
    (fun i hi => RightModule.exactAt_bar (Map.fst X Y).bimodule M hi) U
  have hq : ((Map.fst X Y).app U).toRingHom.Flat :=
    (RingHom.flat_algebraMap_iff.2 inferInstance :
      (algebraMap (X.ring U.1) (X.ring U.1 ⊗[ℂ] Y.ring U.2)).Flat)
  refine CochainComplex.exactAt_tensorRight_swap (CochainComplex.flat_cochainComplex R) π
    fun G _ hG ρ hρ => ?_
  refine (CochainComplex.exactAt_tensorRight_extendScalars
    hq
    ((totFunctor U.1).obj M) hG ρ (h U)).of_iso
      ((NatIso.mapHomologicalComplex ((tensoringRight _).mapIso eM.symm) _).app _)

/-- A flat sheaf on the product is Tor-independent of the pullbacks from the first factor. -/
theorem isZero_homology_derivedTensor_fst_of_flat (M : X.Modules) (K : (X.prod Y).Modules)
    (hK : ∀ U : P × Q, Module.Flat (X.ring ((Map.fst X Y).base U))
      ((ModuleCat.restrictScalars ((Map.fst X Y).app U).toRingHom).obj ((totFunctor U).obj K)))
    {p : ℤ} (hp : p ≠ 0) :
    IsZero ((homologyFunctor (X.prod Y).Modules p).obj
      (DerivedTensorOpen.derivedTensorSingle
        ((RightModule.tensorWith (Map.fst X Y).bimodule).obj M) K)) :=
  isZero_homology_derivedTensor_fst M K fun U _ _ hG ρ _ => by
    let L : ModuleCat.{0} (X.ring U.1) :=
      (ModuleCat.restrictScalars ((Map.fst X Y).app U).toRingHom).obj ((totFunctor U).obj K)
    have : Module.Flat (X.ring U.1) L := hK U
    let T := MonoidalCategory.tensorRight ((totFunctor U.1).obj M)
    have hq : QuasiIso ((T.mapHomologicalComplex (ComplexShape.up ℤ)).map ρ) :=
      CochainComplex.quasiIso_tensorRight_of_flat (M := L) ρ hG _
    have := hq.quasiIsoAt p
    exact (exactAt_iff_of_quasiIsoAt ((T.mapHomologicalComplex (ComplexShape.up ℤ)).map ρ) p).2
      (ShortComplex.exact_of_isZero_X₂ _
        (T.map_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ _ hp)))

end Tensor

section Transform

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] {Q : Type} [Preorder Q]
  {X : GradedRingDiagram {s : Finset ι // s.Nonempty}} {Y : GradedRingDiagram Q}

/-- The pushforward of a sheaf has no cohomology where its Čech complexes have none. -/
theorem isZero_homology_pushforwardSnd_single (M : (X.prod Y).Modules) {n : ℤ}
    (h : 0 ≤ n → ∀ V : Q, IsZero (((AlternatingCech.totalOn
        (cechSystem (X := X) (Y := Y) chartPos (fun hS h => chartPos_mono hS h) V)
        (AlternatingCech.isUpperFamily_nonemptyFamily ι)).obj
          ((HomologicalComplex.single _ (up ℤ) 0).obj M)).homology n)) :
    IsZero ((homologyFunctor Y.Modules n).obj
      ((derivedPushforwardSnd X Y).obj ((singleFunctor _ 0).obj M))) := by
  rcases lt_or_ge n 0 with hn | hn
  · exact isZero_homology_pushforwardSnd_of_neg M hn
  obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  obtain ⟨i⟩ := nonempty_homology_pushforwardSnd_iso M q (S := pushforwardSystem M) rfl
  exact (isZero_homology_complex_of_cech M (h hn)).of_iso i

/-- **The degrees of the transform of a sheaf by a sheaf** follow from those of the derived tensor
product and of the pushforwards of its cohomology. -/
theorem isZero_homology_fourierMukai_single (M : X.Modules) (N : (X.prod Y).Modules) {a b j : ℤ}
    (hT : ∀ p : ℤ, p < a ∨ b < p → IsZero ((homologyFunctor (X.prod Y).Modules p).obj
      (DerivedTensorOpen.derivedTensorSingle
        ((RightModule.tensorWith (Map.fst X Y).bimodule).obj M) N)))
    (hpush : ∀ p : ℤ, a ≤ p → p ≤ b → 0 ≤ j - p → ∀ V : Q, IsZero (((AlternatingCech.totalOn
        (cechSystem (X := X) (Y := Y) chartPos (fun hS h => chartPos_mono hS h) V)
        (AlternatingCech.isUpperFamily_nonemptyFamily ι)).obj
          ((HomologicalComplex.single _ (up ℤ) 0).obj
            ((homologyFunctor (X.prod Y).Modules p).obj (DerivedTensorOpen.derivedTensorSingle
              ((RightModule.tensorWith (Map.fst X Y).bimodule).obj M) N)))).homology (j - p))) :
    IsZero ((homologyFunctor Y.Modules j).obj (((fourierMukai X Y).obj
      ((singleFunctor _ 0).obj N)).obj ((singleFunctor X.Modules 0).obj M))) := by
  obtain ⟨e⟩ := nonempty_derivedPullback_fst_single_iso (Y := Y) M
  refine IsZero.of_iso (isZero_homology_obj_of_homology (derivedPushforwardSnd X Y) hT
    fun p hp hp' => isZero_homology_pushforwardSnd_single _ fun h0 => hpush p hp hp' h0) ?_
  exact (homologyFunctor Y.Modules j).mapIso
    ((derivedPushforwardSnd X Y).mapIso (((derivedTensor _).mapIso e).app _))

omit [LinearOrder ι] [Fintype ι] [Nonempty ι] in
/-- The derived tensor product of a pullback from the first factor and a coherent sheaf has bounded
coherent cohomology, the rings being localisations of polynomial rings. -/
theorem isCoherent_homology_derivedTensor_fst [IsLocalizing X] [IsLocalizing Y] {d e : ℕ}
    (hX : ∀ U, Algebra.IsPolynomialLocalization ℂ (X.ring U) d)
    (hY : ∀ U, Algebra.IsPolynomialLocalization ℂ (Y.ring U) e)
    {M : X.Modules} (hM : IsCoherent M) {K : (X.prod Y).Modules} (hK : IsCoherent K) (p : ℤ) :
    IsCoherent ((homologyFunctor (X.prod Y).Modules p).obj (DerivedTensorOpen.derivedTensorSingle
      ((RightModule.tensorWith (Map.fst X Y).bimodule).obj M) K)) :=
  (isBoundedCoherent_derivedTensor (isPolynomialLocalization_prod hX hY)
    ((isBoundedCoherent _).prop_of_iso (nonempty_derivedPullback_fst_single_iso M).some
      (isBoundedCoherent_derivedPullback_of_isPolynomialLocalization (Map.fst X Y) hX
        (isBoundedCoherent_singleFunctor hM 0)))
    (isBoundedCoherent_singleFunctor hK 0)).2 p

/-- **A kernel on a closed subscheme flat over the first factor and affine over the second keeps
sheaves in their degree.** -/
theorem isZero_homology_fourierMukai_of_affine [IsLocalizing X] [IsLocalizing Y] {d e : ℕ}
    (hX : ∀ U, Algebra.IsPolynomialLocalization ℂ (X.ring U) d)
    (hY : ∀ U, Algebra.IsPolynomialLocalization ℂ (Y.ring U) e)
    {M : X.Modules} (hM : IsCoherent M) {K : (X.prod Y).Modules} (hK : IsCoherent K)
    (hflat : ∀ U : {s : Finset ι // s.Nonempty} × Q,
      Module.Flat (X.ring ((Map.fst X Y).base U))
        ((ModuleCat.restrictScalars ((Map.fst X Y).app U).toRingHom).obj ((totFunctor U).obj K)))
    {J : ∀ U, Ideal ((X.prod Y).ring U)} (hkill : ∀ U, ∀ b ∈ J U, ∀ x : Tot K U, b • x = 0)
    (hcut : ∀ V : Q, ∃ (g : ι → Y.ring V) (I : Ideal (Y.ring V)),
      Ideal.span (Set.range g) ⊔ I = ⊤ ∧ (∀ k, CutsChart J V (g k) k) ∧
        ∀ S : Finset ι, S.Nonempty → ∀ b ∈ I,
          sndRing X Y V (chartPos S) b ∈ J (chartPos S, V))
    {j : ℤ} (hj : j ≠ 0) :
    IsZero ((homologyFunctor Y.Modules j).obj (((fourierMukai X Y).obj
      ((singleFunctor _ 0).obj K)).obj ((singleFunctor X.Modules 0).obj M))) := by
  refine isZero_homology_fourierMukai_single (a := 0) (b := 0) M K
    (fun p hp => isZero_homology_derivedTensor_fst_of_flat M K hflat (by omega))
    fun p hp hp' h0 V => ?_
  obtain ⟨g, I, hspan, hg, hI⟩ := hcut V
  exact isZero_homology_cech_of_affine g hg I hspan hI
    (isCoherent_homology_derivedTensor_fst hX hY hM hK p)
    (fun U b hb x => DerivedTensorOpen.smul_tot_homology_eq_zero _ _ U b (hkill U b hb) p x)
    (by omega)

/-- **A kernel supported where two charts of the first factor cover spreads over one degree up
and as far down as its derived tensor products with the pullbacks go.** -/
theorem isZero_homology_fourierMukai_of_two [IsLocalizing X] [IsLocalizing Y] {d e : ℕ}
    (hX : ∀ U, Algebra.IsPolynomialLocalization ℂ (X.ring U) d)
    (hY : ∀ U, Algebra.IsPolynomialLocalization ℂ (Y.ring U) e)
    {M : X.Modules} (hM : IsCoherent M) {K : (X.prod Y).Modules} (hK : IsCoherent K) {a : ℤ}
    (hT : ∀ p < a, ∀ (U : {s : Finset ι // s.Nonempty} × Q)
      (G : CochainComplex (ModuleCat.{0} (X.ring U.1)) ℤ) (_ : G.IsStrictlyLE 0)
      (_ : ∀ q, Module.Flat (X.ring U.1) (G.X q))
      (ρ : G ⟶ (HomologicalComplex.single _ (up ℤ) 0).obj
        ((ModuleCat.restrictScalars ((Map.fst X Y).app U).toRingHom).obj ((totFunctor U).obj K))),
      QuasiIso ρ →
        (((tensorRight ((totFunctor U.1).obj M)).mapHomologicalComplex _).obj G).ExactAt p)
    {J : ∀ U, Ideal ((X.prod Y).ring U)} (hkill : ∀ U, ∀ b ∈ J U, ∀ x : Tot K U, b • x = 0)
    (hcov : ∀ V : Q, ∃ f : Fin 2 → ι, IsTwoCover f V J) {j : ℤ} (hj : j < a ∨ 1 < j) :
    IsZero ((homologyFunctor Y.Modules j).obj (((fourierMukai X Y).obj
      ((singleFunctor _ 0).obj K)).obj ((singleFunctor X.Modules 0).obj M))) := by
  refine isZero_homology_fourierMukai_single (a := a) (b := 0) M K
    (fun p hp => hp.elim (fun hp => isZero_homology_derivedTensor_fst M K (hT p hp))
      (DerivedTensorOpen.isZero_homology_of_pos _ _))
    fun p hp hp' h0 V => ?_
  obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le h0
  obtain ⟨f, hf⟩ := hcov V
  let T := (homologyFunctor (X.prod Y).Modules p).obj (DerivedTensorOpen.derivedTensorSingle
    ((RightModule.tensorWith (Map.fst X Y).bimodule).obj M) K)
  obtain ⟨i⟩ := nonempty_homology_cech_iso_of_two f V hf T
    (isCoherent_homology_derivedTensor_fst hX hY hM hK p)
    (fun U b hb x => DerivedTensorOpen.smul_tot_homology_eq_zero _ _ U b (hkill U b hb) p x) q
  rw [hq]
  exact IsZero.of_iso ((isSupportedOnPair_twoSystem V _).isZero_homology_of_two_le (by omega)) i

end Transform

end AlgebraicGeometry.GradedRingDiagram

end
