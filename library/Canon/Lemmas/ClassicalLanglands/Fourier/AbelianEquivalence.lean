import Canon.ClassicalLanglands.ConnectionModuli
import Canon.Lemmas.ClassicalLanglands.Fourier.AbelianSetup
import Canon.Lemmas.ClassicalLanglands.Fourier.Equivalence
import Canon.Lemmas.ClassicalLanglands.Fourier.InducedPushforward
import Canon.Lemmas.ClassicalLanglands.Fourier.MukaiTransform
import Canon.Lemmas.ClassicalLanglands.Fourier.TransformComparison
import Canon.Lemmas.ClassicalLanglands.Fourier.TransformDescends
import Canon.Lemmas.ClassicalLanglands.Picard.Bridge.Frame

/-!
# The Fourier transform on an abelian variety as an equivalence

For an abelian variety `A` with a finite affine cover and a global frame of vector fields, a flat
affine `π : S ⟶ B`, a family of line bundles with connection on `A × S` and an invertible kernel
on `A × B`, the de Rham transform is an equivalence of derived infinity-categories with the
prescribed values at induced modules, once the transform with the second kernel is an equivalence
and a comparison of the two satisfies the conditions of `exists_fourierEquivalence`.

## Main results

* `ClassicalLanglands.exists_fourierEquivalence_abelianVariety`
-/

noncomputable section

universe w₁ w₂ w₃ w₄ w₅ u

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
  DerivedGeometry Simplicial Opposite SSet
open AlgebraicGeometry.Scheme.Modules (qcProp)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra
-- the order on `ℤ` in the indices of complexes, as in the lemmas applied below
attribute [local instance 2000] SemilatticeInf.toPartialOrder

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {A B S : Over (Spec (CommRingCat.of k))} [GrpObj A] [IsAbelianVariety A] [Smooth A.hom]
  [AlgebraicGeometry.IsNoetherian A.left] [A.left.IsSeparated]
  [(A ⊗ B).left.IsSeparated] [(A ⊗ S).left.IsSeparated]
  (π : S ⟶ B) [IsAffineHom π.left] [Flat π.left]
  (Pd : RigidifiedLineBundle η[A] B) [Pd.bundle.1.IsQuasicoherent]
  (P : ConnectionLineBundle A S) [P.obj.IsQuasicoherent]
  [QuasiCompact (snd A B).left] [QuasiSeparated (snd A B).left]
  [QuasiCompact (snd A S).left] [QuasiSeparated (snd A S).left]
  [IsGrothendieckAbelian.{u} (qcProp S.left).FullSubcategory]
  {κ : Type} [LinearOrder κ] [Fintype κ] (U : κ → A.left.Opens)
  [∀ s : Finset κ, QuasiCompact (s.inf fun i => (fst A B).left ⁻¹ᵁ U i).ι]
  [∀ s : Finset κ, QuasiCompact (s.inf fun i => (fst A S).left ⁻¹ᵁ U i).ι]
  [HasDerivedCategory.{w₁} (qcProp A.left).FullSubcategory]
  [HasDerivedCategory.{w₂} (DModule A)]
  [HasDerivedCategory.{w₃} (qcProp B.left).FullSubcategory]
  [HasDerivedCategory.{w₄} (qcProp S.left).FullSubcategory]
  [HasDerivedCategory.{w₅} S.left.Modules]
  {g : ℕ} (F : Fin g → vectorFields A ⊤)
  (hF : ∀ W : A.left.Opens, Function.Bijective fun a : Fin g → Γ(A.left, W) =>
    ∑ j, a j • restrictVectorField (le_top : W ≤ ⊤) (F j))
  [CochainComplex.MapsQuasiIsos (mukaiTransform (fst A B) Pd.bundle.1 (snd A B).left
    fun i => (fst A B).left ⁻¹ᵁ U i)]
  [(CochainComplex.descend (mukaiTransform (fst A B) Pd.bundle.1 (snd A B).left
    fun i => (fst A B).left ⁻¹ᵁ U i)).IsEquivalence]

set_option maxHeartbeats 1600000 in
/-- **The de Rham transform is an equivalence, with its values at induced modules**, given a
comparison `e` with the transform with kernel `Pd` whose mate and values at induced complexes are
quasi-isomorphisms, and generation by inverse images along `π`, if the de Rham complexes respect
quasi-isomorphisms. -/
theorem exists_fourierEquivalence_abelianVariety [SmoothOfRelativeDimension g A.hom]
    [CompactSpace S.left] (hcov : ⨆ i, U i = ⊤)
    (haff : ∀ i, IsAffineOpen (U i))
    (e : (forgetQuasicoherent A).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        mukaiTransform (fst A B) Pd.bundle.1 (snd A B).left
          (fun i => (fst A B).left ⁻¹ᵁ U i) ⟶
      P.connection.cechTransformQc (fun i => (fst A S).left ⁻¹ᵁ U i) F hF ⋙
        (Scheme.Modules.qcPushforward π.left).mapHomologicalComplex (ComplexShape.up ℤ))
    (hmate : ∀ K, QuasiIso
      (((Scheme.Modules.qcPullbackPushforwardAdjunction π.left).mapComplexes.homEquiv _ _).symm
        ((mukaiTransform (fst A B) Pd.bundle.1 (snd A B).left
            fun i => (fst A B).left ⁻¹ᵁ U i).map
          (Y := ((forgetQuasicoherent A).mapHomologicalComplex (ComplexShape.up ℤ)).obj
            (((induceQuasicoherent A).mapHomologicalComplex (ComplexShape.up ℤ)).obj K))
          ((induceQuasicoherentAdjunction A).mapComplexes.unit.app K) ≫ e.app _)))
    (he : ∀ K, QuasiIso
      (e.app (((induceQuasicoherent A).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)))
    (hπ : ObjectProperty.TriangulatedGenerates
      (Scheme.Modules.qcPullback π.left).mapDerivedCategory.essImage)
    (hq : ∀ ⦃M N : CochainComplex (DModule A) ℤ⦄ (f : M ⟶ N),
      QuasiIso (((isQuasicoherentDModule A).ι.mapHomologicalComplex (ComplexShape.up ℤ)).map f) →
        QuasiIso ((P.connection.totalDeRham g).map f)) :
    ∃ (D Dq D' : SSet.{u + 1}) (L : nerve (CochainComplex (DModule A) ℤ) ⟶ D)
      (Lq : nerve (CochainComplex (ObjectProperty.FullSubcategory
        fun G : S.left.Modules => G.IsQuasicoherent) ℤ) ⟶ Dq)
      (L' : nerve (CochainComplex S.left.Modules ℤ) ⟶ D') (incl : Dq ⟶ D') (Φ : D ⟶ Dq),
      IsDerivedCategoryOfDModules A L ∧ IsDerivedCategoryOfQuasicoherent S.left Lq L' incl ∧
        P.connection.IsDerivedTransform g L L' (Φ ≫ incl) ∧ InfinityCat.IsEquivalence Φ ∧
        ∀ Q : A.left.Modules, Q.IsQuasicoherent →
          ∃ (M : A.left.Modules) (N : DModule A),
            Nonempty (Scheme.Modules.tensorObj M ((relativeForms (𝟙 A) g).obj
              (SheafOfModules.unit A.left.ringCatSheaf)) ≅ Q) ∧
            IsInducedDModule M N ∧
            IsPullbackOfDerivedPushforward (snd A B).left π.left
              (Scheme.Modules.tensorObj ((Scheme.Modules.pullback (fst A B).left).obj Q)
                Pd.bundle.1) L'
              ((Φ ≫ incl).app _ (L.app _ (nerveEquiv.symm
                ((HomologicalComplex.single (DModule A) (ComplexShape.up ℤ) 0).obj N)))) := by
  let Vd : κ → (A ⊗ B).left.Opens := fun i => (fst A B).left ⁻¹ᵁ U i
  have hflat : Flat (fst A S).left := flat_fst_left
  have hS : S.left.IsSeparated := by
    obtain ⟨s, hs⟩ : ∃ s : S ⟶ A ⊗ S, s ≫ snd A S = 𝟙 S :=
      ⟨CartesianMonoidalCategory.lift (CartesianMonoidalCategory.toUnit S ≫ η[A]) (𝟙 S),
        CartesianMonoidalCategory.lift_snd _ _⟩
    have hs' : s.left ≫ (snd A S).left = 𝟙 S.left := by
      rw [← Over.comp_left, hs, Over.id_left]
    have : Mono s.left := mono_of_mono_fac hs'
    exact ⟨by rw [← terminal.comp_from s.left]; infer_instance⟩
  have hVX : ∀ i, ∃ W : A.left.Opens, IsAffineOpen W ∧
      (fst A S).left ⁻¹ᵁ U i ≤ (fst A S).left ⁻¹ᵁ W :=
    fun i => ⟨U i, haff i, le_rfl⟩
  have hVq : HasAffineMeets (snd A S).left fun i => (fst A S).left ⁻¹ᵁ U i := fun s hs W hW => by
    rw [← Scheme.Modules.preimage_finsetInf]
    exact isAffineOpen_preimage_fst_inf_preimage_snd
      (Scheme.Modules.isAffineOpen_finsetInf haff hs) hW
  have := P.connection.mapsQuasiIsos_cechTransformQc _ F hF hflat P.isInvertible hVX hVq
  have := P.connection.preservesMonomorphisms_cechTransformQc _ F hF hflat P.isInvertible hVX hVq
  have := P.connection.isLeftAdjoint_cechTransformQc _ F hF hVX hVq
  have hVd : HasAffineMeets (snd A B).left Vd := fun s hs W hW => by
    rw [← Scheme.Modules.preimage_finsetInf]
    exact isAffineOpen_preimage_fst_inf_preimage_snd
      (Scheme.Modules.isAffineOpen_finsetInf haff hs) hW
  have hcovS : ⨆ i, (fst A S).left ⁻¹ᵁ U i = ⊤ := by rw [← Scheme.Hom.preimage_iSup, hcov]; rfl
  have hcovB : ⨆ i, Vd i = ⊤ := by rw [← Scheme.Hom.preimage_iSup, hcov]; rfl
  obtain ⟨D, Dq, D', L, Lq, L', incl, Φ, hL, hLq, hT, hΦ, hind⟩ :=
    exists_fourierEquivalence P.connection g
      (T := P.connection.cechTransformQc (fun i => (fst A S).left ⁻¹ᵁ U i) F hF) (e := e)
      P.isInvertible { mate := hmate, app := he } hπ hq
      fun R τ hR => P.connection.exists_quasiIso_cechTransformQc F hF hcovS hVq τ hR
  refine ⟨D, Dq, D', L, Lq, L', incl, Φ, hL, hLq, hT, hΦ, fun Q hQ => ?_⟩
  let M : (qcProp A.left).FullSubcategory := ⟨Q, hQ⟩
  have : Q.IsQuasicoherent := hQ
  have := Scheme.Modules.isQuasicoherent_pullback_obj (fst A B).left Q
  let G : (qcProp (A ⊗ B).left).FullSubcategory :=
    ⟨Scheme.Modules.tensorObj ((Scheme.Modules.pullback (fst A B).left).obj Q) Pd.bundle.1,
      Scheme.Modules.isQuasicoherent_tensorObj _ _⟩
  have := isIso_moduleTensorComparison (fst A B) Q Pd.bundle.1
  let c : (relativeTensorQuasicoherent (fst A B) Pd.bundle.1).obj M ≅ G :=
    ObjectProperty.isoMk _ (asIso (moduleTensorComparison (fst A B) Q Pd.bundle.1))
  obtain ⟨I, j, hj, hI, ⟨ψ⟩⟩ := exists_kInjective_iso_pullback_pushforward_cech Vd
    (snd A B).left π (fun s hs => hVd.isAffineHom hs) hVd hcovB G
  have : (Scheme.Modules.pullback π.left).Additive :=
    (Scheme.Modules.pullbackPushforwardAdjunction π.left).left_adjoint_additive
  let P₁ := (Scheme.Modules.qcPullback π.left ⋙ (qcProp S.left).ι).mapHomologicalComplex
    (ComplexShape.up ℤ)
  let P₂ := (Scheme.Modules.qcPushforward (snd A B).left).mapHomologicalComplex
    (ComplexShape.up ℤ)
  let d : P₁.obj ((mukaiTransform (fst A B) Pd.bundle.1 (snd A B).left Vd).obj
        ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M)) ≅
      P₁.obj (P₂.obj ((Scheme.Modules.cechFunctor Vd).obj
        ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj G))) :=
    P₁.mapIso (P₂.mapIso ((Scheme.Modules.cechFunctor Vd).mapIso
      ((HomologicalComplex.singleMapHomologicalComplex
          (relativeTensorQuasicoherent (fst A B) Pd.bundle.1) (ComplexShape.up ℤ) 0).app M ≪≫
        (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).mapIso c)))
  obtain ⟨N, hN, hedge⟩ := hind M _
    (DerivedCategory.Q.mapIso (d ≪≫ HomologicalComplex.Hom.isoOfComponents
      (fun _ => Iso.refl _) fun _ _ _ => (Category.id_comp _).trans (Category.comp_id _).symm) ≪≫
        ψ)
  obtain ⟨_, _, _, hL', _⟩ := hLq
  exact ⟨Q, N, nonempty_tensorObj_topForms_iso F hF Q, hN, inferInstance, hL', I, j, hj, hI, hedge⟩

end ClassicalLanglands

end
