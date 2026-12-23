import Canon.Lemmas.ClassicalLanglands.Connection.ConnectionModuliExists
import Canon.Lemmas.ClassicalLanglands.Fourier.AbelianEquivalence
import Canon.Lemmas.ClassicalLanglands.Fourier.DeRhamExact
import Canon.Lemmas.ClassicalLanglands.Fourier.ModuliGeneration
import Canon.Lemmas.ClassicalLanglands.Fourier.ModuliPresentation
import Canon.Lemmas.ClassicalLanglands.Fourier.MukaiAbelianDerived
import Canon.Lemmas.ClassicalLanglands.Fourier.TransformMate
import Canon.Lemmas.ClassicalLanglands.Fourier.TransformSquareInduced
import Canon.Lemmas.ClassicalLanglands.KFlatFamily.Family
import Canon.Lemmas.ClassicalLanglands.Mukai.Equivalence
import Canon.Lemmas.SatakeTheory.RankOne.Algebra.Homology.DerivedCategory.QuasiIsoSquare
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape

/-!
# The Fourier transform of D-modules on an abelian variety

The de Rham transform with the universal line bundle with connection, over the moduli scheme
`S` affine over the dual `B`, is an equivalence of derived infinity-categories, and at induced
modules it is the inverse image along `S ⟶ B` of the transform with the Poincaré bundle.

## Main results

* `ClassicalLanglands.exists_fourierEquivalence_connectionModuli`
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
  DerivedGeometry Simplicial Opposite SSet
open AlgebraicGeometry.Scheme.Modules (qcProp)
open SatakeTheory.RankOne (IsQuasiIsoSquare)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra
-- the same order on `ℤ` as in the lemmas applied below
attribute [local instance 2000] SemilatticeInf.toPartialOrder

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {A B : Over (Spec (CommRingCat.of k))} [GrpObj A] [IsAbelianVariety A] [GrpObj B]
  [IsAbelianVariety B]

omit [GrpObj A] [IsAbelianVariety A] [GrpObj B] [IsAbelianVariety B] [IsAlgClosed k]
  [CharZero k] in
/-- A frame of operators near every point gives a finite affine cover by framed opens. -/
theorem exists_framedCover [CompactSpace A.left] {n : ℕ} (F : Fin n → vectorFields A ⊤)
    (hloc : ∀ x : A.left, ∃ U : A.left.Opens, x ∈ U ∧ IsAffineOpen U ∧
      ∃ Φ : DifferentialFrame Γ(A.left, U) (differentialOperatorsOn A U) n,
        (∀ r, Φ.coeff r = mulOn A U r) ∧ ∀ j, Φ.op j = (restrictVectorField le_top (F j)).1) :
    ∃ (N : ℕ) (U : Fin N → A.left.Opens), ⨆ i, U i = ⊤ ∧ ∀ i, IsAffineOpen (U i) ∧
      ∃ Φ : DifferentialFrame Γ(A.left, U i) (differentialOperatorsOn A (U i)) n,
        (∀ r, Φ.coeff r = mulOn A (U i) r) ∧
          ∀ j, Φ.op j = (restrictVectorField le_top (F j)).1 := by
  choose U hx hU using hloc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => (U x : Set A.left))
    (fun x => (U x).2) fun x _ => Set.mem_iUnion.2 ⟨x, hx x⟩
  refine ⟨t.card, fun i => U (t.equivFin.symm i).1, top_le_iff.1 fun x _ => ?_, fun i => hU _⟩
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
  exact TopologicalSpace.Opens.mem_iSup.2 ⟨t.equivFin ⟨y, hy⟩, by
    dsimp only; rwa [Equiv.symm_apply_apply]⟩

section Square

variable {S : Over (Spec (CommRingCat.of k))} {Y : Over (Spec (CommRingCat.of k))}

omit [GrpObj A] [IsAbelianVariety A] [GrpObj B] [IsAbelianVariety B] [IsAlgClosed k] in
set_option maxHeartbeats 800000 in
-- morphisms into a product are slow to unify
/-- The square of transforms for a connection along a projection that factors through `ρ`. -/
theorem exists_transformSquare [Smooth A.hom] {p : S ⟶ A} {py : Y ⟶ A} {ρ : S ⟶ Y}
    (hp : p = ρ ≫ py) {T : Over (Spec (CommRingCat.of k))} {q : S ⟶ T} {P₀ : Y.left.Modules}
    {P : S.left.Modules} [P₀.IsQuasicoherent] [P.IsQuasicoherent]
    (ι₀ : P₀ ⟶ (Scheme.Modules.pushforward ρ.left).obj P)
    (hι₀ : IsIso (((Scheme.Modules.pullbackPushforwardAdjunction ρ.left).homEquiv _ _).symm ι₀))
    {f : Y ⟶ B} {π : T ⟶ B} (H : IsPullback q.left ρ.left π.left f.left)
    (C : ConnectionAlong p q P) {n : ℕ} (F : Fin n → vectorFields A ⊤)
    (hF : ∀ W : A.left.Opens, Function.Bijective fun a : Fin n → Γ(A.left, W) =>
      ∑ j, a j • restrictVectorField (le_top : W ≤ ⊤) (F j))
    [QuasiCompact f.left] [QuasiSeparated f.left] [QuasiCompact q.left] [QuasiSeparated q.left]
    [IsAffineHom π.left] {κ : Type} [LinearOrder κ] [Fintype κ] (V : κ → Y.left.Opens)
    (V' : κ → S.left.Opens) [∀ s : Finset κ, QuasiCompact (s.inf V).ι]
    [∀ s : Finset κ, QuasiCompact (s.inf V').ι] (hV' : ∀ i, V' i = ρ.left ⁻¹ᵁ V i)
    (hVX : ∀ i, ∃ U : A.left.Opens, IsAffineOpen U ∧ V' i ≤ p.left ⁻¹ᵁ U ∧
      ∃ Φ : DifferentialFrame Γ(A.left, U) (differentialOperatorsOn A U) n,
        (∀ r, Φ.coeff r = mulOn A U r) ∧ ∀ j, Φ.op j = (restrictVectorField le_top (F j)).1)
    (hVq : HasAffineMeets q.left V') (hVf : HasAffineMeets f.left V)
    (hpres : ∀ C' : ConnectionAlong (ρ ≫ py) q P,
      (∀ (i : Fin n) (D : S.left.Opens) (h : D ≤ (ρ ≫ py).left ⁻¹ᵁ ⊤) (h' : D ≤ p.left ⁻¹ᵁ ⊤)
        (s : Γ(P, D)), C'.act h (F i) s = C.act h' (F i) s) →
      ∃ O : B.left → B.left.Opens, ⨆ b, O b = ⊤ ∧
        ∀ W : B.left.Opens, IsAffineOpen W → (∃ b, W ≤ O b) → ∀ s : Finset κ, s.Nonempty →
          ∃ (U : A.left.Opens) (h : s.inf V ⊓ f.left ⁻¹ᵁ W ≤ py.left ⁻¹ᵁ U)
            (Φ : DifferentialFrame Γ(A.left, U) (differentialOperatorsOn A U) n)
            (hΦ : ∀ r, Φ.coeff r = mulOn A U r)
            (hv : ∀ j, Φ.op j = (restrictVectorField le_top (F j)).1),
            IsAffineOpen U ∧ IsAffineOpen (s.inf V ⊓ f.left ⁻¹ᵁ W) ∧
              IsAffineOpen (ρ.left ⁻¹ᵁ (s.inf V ⊓ f.left ⁻¹ᵁ W)) ∧
              ConnectionAlong.IsMonomialPresentation py ρ ι₀ h Φ hΦ F hv C') :
    ∃ e : (forgetQuasicoherent A).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        mukaiTransform py P₀ f.left V ⟶
      C.cechTransformQc V' F hF ⋙
        (Scheme.Modules.qcPushforward π.left).mapHomologicalComplex (ComplexShape.up ℤ),
    IsQuasiIsoSquare (induceQuasicoherentAdjunction A)
      (Scheme.Modules.qcPullbackPushforwardAdjunction π.left) e := by
  subst hp
  obtain ⟨O, hO, hO'⟩ := hpres C fun _ _ _ _ _ => rfl
  exact ⟨C.transformSquare py ρ ι₀ H.w.symm F hF V V' fun i => (hV' i).le,
    isQuasiIsoSquare_dModule _ _ _
      (fun K => C.quasiIso_mate_transformSquare py ρ ι₀ H F hF V V' hV' hVX hVq hι₀ hVf K)
      fun K => C.quasiIso_transformSquare_induced py ρ ι₀ H.w.symm F hF V V' _ hV' O hO hO' K⟩

end Square

/-- **The Fourier transform on an abelian variety**, over the moduli scheme. -/
theorem exists_fourierEquivalence_connectionModuli [IsCommMonObj A] (F : InvariantFrame A)
    (hg : topologicalKrullDim A.left = F.rank) {Pd : RigidifiedLineBundle η[A] B}
    (hPd : IsDualAbelianVariety A B Pd) (hlaw : Pd.IsTensorLaw) {V : Over B.left}
    [GrpObj ((Over.map B.hom).obj V)]
    (P : ConnectionLineBundle A ((Over.map B.hom).obj V))
    (e₀ : (connectionFunctor F Pd.bundle.2).RepresentableBy V)
    (φ₀ : (Scheme.Modules.pullback (A ◁ point V).left).obj Pd.bundle.1 ≅ P.obj)
    [IsAffineHom (point V).left] [Flat (point V).left]
    [Smooth ((Over.map B.hom).obj V).hom]
    (hpoint : (FrameDerivative.ofConnection P.connection).congrIso φ₀ = e₀.homEquiv (𝟙 V)) :
    ∃ (D Dq D' : SSet.{u + 1}) (L : nerve (CochainComplex (DModule A) ℤ) ⟶ D)
      (Lq : nerve (CochainComplex (ObjectProperty.FullSubcategory
        fun G : V.left.Modules => G.IsQuasicoherent) ℤ) ⟶ Dq)
      (L' : nerve (CochainComplex ((Over.map B.hom).obj V).left.Modules ℤ) ⟶ D')
      (incl : Dq ⟶ D') (Φ : D ⟶ Dq),
      IsDerivedCategoryOfDModules A L ∧
        IsDerivedCategoryOfQuasicoherent ((Over.map B.hom).obj V).left Lq L' incl ∧
        P.connection.IsDerivedTransform F.rank L L' (Φ ≫ incl) ∧ InfinityCat.IsEquivalence Φ ∧
        ∀ Q : A.left.Modules, Q.IsQuasicoherent →
          ∃ (M : A.left.Modules) (N : DModule A),
            Nonempty (Scheme.Modules.tensorObj M ((relativeForms (𝟙 A) F.rank).obj
              (SheafOfModules.unit A.left.ringCatSheaf)) ≅ Q) ∧
            IsInducedDModule M N ∧
            IsPullbackOfDerivedPushforward (snd A B).left (point V).left
              (Scheme.Modules.tensorObj ((Scheme.Modules.pullback (fst A B).left).obj Q)
                Pd.bundle.1) L'
              ((Φ ≫ incl).app _ (L.app _ (nerveEquiv.symm
                ((HomologicalComplex.single (DModule A) (ComplexShape.up ℤ) 0).obj N)))) := by
  have := IsAbelianVariety.smooth A
  have := F.smoothOfRelativeDimension
  have := IsAbelianVariety.isIntegral B
  have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  have : CompactSpace B.left := QuasiCompact.compactSpace_of_compactSpace B.hom
  have : A.left.IsSeparated := ⟨by rw [← terminal.comp_from A.hom]; infer_instance⟩
  have : B.left.IsSeparated := ⟨by rw [← terminal.comp_from B.hom]; infer_instance⟩
  have := LocallyOfFiniteType.isLocallyNoetherian A.hom
  have : AlgebraicGeometry.IsNoetherian A.left := ⟨⟩
  have : QuasiCompact ((Over.map B.hom).obj V).hom := by
    rw [← Over.w (point V)]; infer_instance
  have : IsSeparated ((Over.map B.hom).obj V).hom := by
    rw [← Over.w (point V)]; infer_instance
  have : CompactSpace ((Over.map B.hom).obj V).left :=
    QuasiCompact.compactSpace_of_compactSpace ((Over.map B.hom).obj V).hom
  have : ((Over.map B.hom).obj V).left.IsSeparated := ⟨by
    rw [← terminal.comp_from ((Over.map B.hom).obj V).hom]; infer_instance⟩
  have := isGrothendieckAbelian_qc_of_finiteType (S := (Over.map B.hom).obj V)
  have := quasiCompact_snd_left (X := A) (S := B)
  have := quasiCompact_snd_left (X := A) (S := (Over.map B.hom).obj V)
  have := isSeparated_snd_left (X := A) (S := B)
  have := isSeparated_snd_left (X := A) (S := (Over.map B.hom).obj V)
  have : IsSeparated (A ⊗ B).hom :=
    inferInstanceAs (IsSeparated (pullback.fst A.hom B.hom ≫ A.hom))
  have : IsSeparated (A ⊗ ((Over.map B.hom).obj V)).hom :=
    inferInstanceAs (IsSeparated (pullback.fst A.hom ((Over.map B.hom).obj V).hom ≫ A.hom))
  have : (A ⊗ B).left.IsSeparated := ⟨by rw [← terminal.comp_from (A ⊗ B).hom]; infer_instance⟩
  have : (A ⊗ ((Over.map B.hom).obj V)).left.IsSeparated := ⟨by
    rw [← terminal.comp_from (A ⊗ ((Over.map B.hom).obj V)).hom]; infer_instance⟩
  have := Pd.bundle.2.isQuasicoherent
  have := P.isInvertible.isQuasicoherent
  obtain ⟨N, U, hcov, hU⟩ := exists_framedCover F.field fun x => by
    obtain ⟨m, W, -, hxW, hW, ⟨c⟩⟩ := exists_coordinateChart (X := A) (U := ⊤) (x := x) trivial
    exact ⟨W, hxW, hW, exists_frame_of_globalFrame F.field F.bijective F.bracket_eq_zero hW hW
      le_rfl c⟩
  have haff := fun i => (hU i).1
  have (i : Finset (Fin N)) : QuasiCompact (i.inf U).ι := by
    rcases i.eq_empty_or_nonempty with rfl | hi
    · rw [Finset.inf_empty]; infer_instance
    · have : IsAffine (i.inf U : A.left.Opens) := Scheme.Modules.isAffineOpen_finsetInf haff hi
      infer_instance
  have hmeets {T : Over (Spec (CommRingCat.of k))} :
      HasAffineMeets (snd A T).left fun i => (fst A T).left ⁻¹ᵁ U i := fun s hs W hW => by
    rw [← Scheme.Modules.preimage_finsetInf]
    exact isAffineOpen_preimage_fst_inf_preimage_snd
      (Scheme.Modules.isAffineOpen_finsetInf haff hs) hW
  have hVd := fun s => Scheme.Modules.quasiCompact_finsetInf_preimage_ι U (fst A B).left s
  have hV := fun s =>
    Scheme.Modules.quasiCompact_finsetInf_preimage_ι U (fst A ((Over.map B.hom).obj V)).left s
  have := mapsQuasiIsos_mukaiTransform (p := fst A B) (P := Pd.bundle.1) (f := (snd A B).left)
    (V := fun i => (fst A B).left ⁻¹ᵁ U i) flat_fst_left Pd.bundle.2 hmeets
  let := HasDerivedCategory.standard (qcProp A.left).FullSubcategory
  let := HasDerivedCategory.standard (qcProp B.left).FullSubcategory
  let := HasDerivedCategory.standard (qcProp ((Over.map B.hom).obj V).left).FullSubcategory
  let := HasDerivedCategory.standard (DModule A)
  let := HasDerivedCategory.standard ((Over.map B.hom).obj V).left.Modules
  have : (CochainComplex.descend (mukaiTransform (fst A B) Pd.bundle.1 (snd A B).left
      fun i => (fst A B).left ⁻¹ᵁ U i)).IsEquivalence := by
    obtain ⟨E, L, q, hE, -⟩ := Scheme.exists_isDerivedQCohFamily
      (P := Scheme.quasicompactSeparated (Spec (CommRingCat.of k)))
    let X : (Scheme.quasicompactSeparated (Spec (CommRingCat.of k))).FullSubcategory :=
      ⟨A, ⟨inferInstance, inferInstance⟩⟩
    let Y : (Scheme.quasicompactSeparated (Spec (CommRingCat.of k))).FullSubcategory :=
      ⟨B, ⟨inferInstance, inferInstance⟩⟩
    obtain ⟨T, -, ⟨c, hc, hΦ, -⟩, heq, -⟩ := exists_integralFunctors_poincare (A := X) (B := Y) hE
      hPd hlaw (g := F.rank) hg
    exact isEquivalence_descend_mukaiTransform_abelianVariety (Φ := T) U hcov haff Pd.bundle.2 hE
      hc hΦ heq
  have hρ : fst A ((Over.map B.hom).obj V) = A ◁ (point V) ≫ fst A B :=
    (whiskerLeft_fst A (point V)).symm
  have H : IsPullback (snd A ((Over.map B.hom).obj V)).left (A ◁ (point V)).left (point V).left
      (snd A B).left :=
    (isPullback_whiskerLeft_left (point V)).flip
  have hι₀ : IsIso
      (((Scheme.Modules.pullbackPushforwardAdjunction (A ◁ (point V)).left).homEquiv _ _).symm
      ((Scheme.Modules.pullbackPushforwardAdjunction (A ◁ (point V)).left).homEquiv _ _
        φ₀.hom)) := by
    rw [Equiv.symm_apply_apply]; infer_instance
  obtain ⟨e, he⟩ := exists_transformSquare (B := B) hρ
    ((Scheme.Modules.pullbackPushforwardAdjunction (A ◁ (point V)).left).homEquiv _ _ φ₀.hom) hι₀ H
    P.connection F.field F.bijective (fun i => (fst A B).left ⁻¹ᵁ U i)
    (fun i => (fst A ((Over.map B.hom).obj V)).left ⁻¹ᵁ U i) (fun i => by rw [hρ]; rfl)
    (fun i => ⟨U i, haff i, le_rfl, (hU i).2⟩) hmeets hmeets
    fun C' hC' => exists_cover_isMonomialPresentation F Pd.bundle.2 e₀
      ⟨Pd.rigidification⟩ hPd.hasPicZeroFibres φ₀ hpoint C'
      (fun i D h s => hC' i D h _ s) U haff
  exact exists_fourierEquivalence_abelianVariety (point V) Pd P U F.field F.bijective hcov haff e
    he.mate he.app (triangulatedGenerates_qcPullback_point F Pd.bundle.2 e₀) fun _ _ =>
      P.connection.quasiIso_totalDeRham_map F.field F.bijective flat_fst_left P.isInvertible

end ClassicalLanglands

end
