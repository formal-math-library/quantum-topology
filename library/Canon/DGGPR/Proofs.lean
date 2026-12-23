/-
The non-semisimple 2+1 TQFT of De Renzi, Gainutdinov, Geer, Patureau-Mirand and Runkel.
-/
import Canon.DGGPR.Proofs.AdmissibleTQFT
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.CutRelationOfModels
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.SelfCut
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.SumCut
import Canon.DGGPR.Proofs.ClosedInvariant.TradeLaw
import Canon.DGGPR.Proofs.Local.Substitution
import Canon.DGGPR.Proofs.Semisimple
import Canon.DGGPR.Proofs.Spanning.Compression.Compress
import Canon.DGGPR.Proofs.Spanning.FingerSpanning
import Canon.DGGPR.Proofs.Spanning.Neck.Main
import Canon.DGGPR.Statements
import Canon.Lemmas.DGGPR.AdmissibleFunctor
import Canon.Lemmas.DGGPR.ProjectiveModular
import Canon.Lyubashenko.Proofs.Bichrome.Generator

/-!
# The non-semisimple TQFT

For a unimodular factorizable finite ribbon category the universal construction on the
renormalised invariant of the normalised trace is a symmetric monoidal functor: every surface is
spanned by finitely many fillings, by pushing fingers down, trading surgeries for coupons and
cutting spheres by dual families.  Over a semisimple category it is that of Reshetikhin and Turaev.

## Main results

* `DGGPR.exists_admissibleTQFT_proved`.
-/

open scoped Manifold
open CategoryTheory MonoidalCategory BordismB

noncomputable section

universe v

namespace DGGPR

/-- **The non-semisimple 2+1 TQFT.**

Route: the integral, the twist values and the modified trace that the source quotes are
`DGGPR.exists_integral`, `twist_values_ne_zero` and `exists_projectiveTrace`; its normalisation is
`exists_normalisedTrace`.  The topological invariance of `L'` is
`Lyubashenko.renormalized_invariant_proved`; it extends to closed cobordisms by
`ClosedInvariant.exists_closedInvariant`.  The category of cobordisms, with the Maslov index in
the weights, is `cobordismLaws`, and the universal construction is
`Universal.exists_isAdmissibleTQFT`.  The cutting lemma is `neckCutting_of_normalised`; the
1-surgery axiom is `SphereSum.eq_sum_of_selfFigureCuts` and `SphereSum.eq_sum_of_separatingCuts`,
for a row with a projective colour; the 2-surgery axiom with the red-to-blue step is
`Spanning.IsInvariantExtension.exists_trade_law`.  Departure: the source gets monoidality from
the generation of state spaces by graphs in one connected cobordism and finite dimensions from
the algebraic model; here both follow from spanning by finitely many fillings, an induction over
the first Betti number and the components of a surface through
`Spanning.IsInvariantExtension.exists_finger`, `Spanning.IsInvariantExtension.exists_compress`
and `Spanning.IsInvariantExtension.neck_of_cutRelation`.  Over a semisimple category, where all decorated
cobordisms are admissible, the functor is `exists_tqft_of_isModular`. -/
theorem exists_admissibleTQFT_proved {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [BraidedCategory C] [RigidCategory C]
    (hC : TensorCat.IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C)) {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : TensorCat.IsRibbon θ) (hu : TensorCat.IsDistinguishedInvertible (𝟙_ C)) :
    (∃ (F : C) (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) (hF : TensorCat.IsDualCoend (𝟭 C) F i)
        (w : F ⊗ F ⟶ 𝟙_ C) (m : F ⊗ F ⟶ F) (ε : F ⟶ 𝟙_ C) (θF : F ≅ F),
      TensorCat.IsLeftCoendPairing F i w ∧ TensorCat.IsDualCoendMul (𝟭 C) hF m ∧
        TensorCat.IsCoendCounit (𝟭 C) F i ε ∧
        ∀ X : C, i X ≫ θF.hom = ((θ.hom.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X) ∧
    ∀ {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} (hF : TensorCat.IsDualCoend (𝟭 C) F i)
    {w : F ⊗ F ⟶ 𝟙_ C} (_hw : TensorCat.IsLeftCoendPairing F i w)
    (_hnd : TensorCat.IsNondegeneratePairing w)
    {m : F ⊗ F ⟶ F} (_hm : TensorCat.IsDualCoendMul (𝟭 C) hF m) {ε : F ⟶ 𝟙_ C}
    (_hε : TensorCat.IsCoendCounit (𝟭 C) F i ε) {θF : F ≅ F}
    (_hθF : ∀ X : C, i X ≫ θF.hom = ((θ.hom.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X),
    (∃ Λ : 𝟙_ C ⟶ F, Λ ≠ 0 ∧ TensorCat.IsTwoSidedIntegral m ε Λ) ∧
    ∀ {Λ : 𝟙_ C ⟶ F} (_hΛ : Λ ≠ 0) (_hΛi : TensorCat.IsTwoSidedIntegral m ε Λ) {dp dm : k}
    (_hdp : Λ ≫ θF.hom ≫ ε = dp • 𝟙 (𝟙_ C)) (_hdm : Λ ≫ θF.inv ≫ ε = dm • 𝟙 (𝟙_ C)),
    (dp ≠ 0 ∧ dm ≠ 0) ∧
    (∃ t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k,
      t ≠ 0 ∧ ModifiedTrace.IsRightTrace θ (isProjective C) t ∧
      ∀ t', ModifiedTrace.IsRightTrace θ (isProjective C) t' → t' ≠ 0 →
        ∃ c : k, c ≠ 0 ∧ t' = c • t) ∧
    ((∀ S : DecoratedSurface C, ∃ X : DecoratedCobordism S S, X.IsAdmissibleCobordism ∧
        X.IsMappingCylinder (Diffeomorph.refl _ S.surface.carrier _)) ∧
      (∀ {S S' S'' : DecoratedSurface C} (M : DecoratedCobordism S S')
        (M' : DecoratedCobordism S' S''), M.IsAdmissibleCobordism → M'.IsAdmissibleCobordism →
          ∃ X : DecoratedCobordism S S'', X.IsAdmissibleCobordism ∧ M.IsGluing M' X) ∧
      ∀ {S S' T T' : DecoratedSurface C} (M : DecoratedCobordism S S')
        (M' : DecoratedCobordism T T'), M.IsAdmissibleCobordism → M'.IsAdmissibleCobordism →
          ∃ X : DecoratedCobordism (S.sum T) (S'.sum T'),
            X.IsAdmissibleCobordism ∧ M.IsDisjointUnion M' X) ∧
    ∃ t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k,
      ModifiedTrace.IsRightTrace θ (isProjective C) t ∧
      (∀ (P : C) (p : P ⟶ 𝟙_ C) (hp : IsUniversalProjectiveCover p), ∃ η : 𝟙_ C ⟶ P,
        (λ_ _).inv ≫ (Λ ⊗ₘ i P) ≫ w = (dp * dm) • (((p ≫ η) ▷ (ᘁP : C)) ≫ ε_ (ᘁP : C) P) ∧
        t ⟨P, hp.projective⟩ (p ≫ η) = 1) ∧
      ∀ D : k, D ^ 2 = dp * dm →
        ∃ (obj : DecoratedSurface C → FGModuleCat.{v} k)
          (map : ∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T),
            M.IsAdmissibleCobordism → (obj S ⟶ obj T))
          (μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T))
          (u : 𝟙_ (FGModuleCat.{v} k) ≅ obj DecoratedSurface.empty),
          IsAdmissibleFunctor obj map μ u ∧
          ∀ (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
              DecoratedSurface.empty) (hX : X.IsAdmissibleCobordism),
            ConnectedSpace X.toBordismB.carrier →
            ∃ T : RibbonGraphB.InManifold C X.toBordismB.orientation,
              X.HasClosedGraph T ∧
              (∀ e ∈ T.strands, Projective e.2.2.2 → ∃ z : k,
                Lyubashenko.IsRenormalizedValueAt k θ hF Λ t D (D / dm) T e.2.2.2 z) ∧
              (∀ (V : C) (z : k),
                Lyubashenko.IsRenormalizedValueAt k θ hF Λ t D (D / dm) T V z →
                  u.hom ≫ map X hX ≫ u.inv =
                    ((D / dm) ^ X.weight * z) • 𝟙 (𝟙_ (FGModuleCat.{v} k))) ∧
              ((∀ Y : C, Projective Y) → ∃ z : k, ReshetikhinTuraev.IsGraphInvariant k θ
                (D / dm * TensorCat.gaussSum k θ (-1)) T X.weight z ∧
                  u.hom ≫ map X hX ≫ u.inv = z • 𝟙 (𝟙_ (FGModuleCat.{v} k))) := by
  refine ⟨exists_coendPairingData hC h1 θ, fun {F i} hF {w} hw hnd {m} hm {ε} hε {θF} hθF =>
    ⟨exists_integral hC h1 hθ hF hm hε hw hnd, fun {Λ} hΛ hΛi {dp dm} hdp hdm => ?_⟩⟩
  have hne := twist_values_ne_zero hC h1 hθ hF ⟨w, hw, hnd⟩ hm hε hθF hΛ hΛi hdp hdm
  have hd : dp * dm ≠ 0 := mul_ne_zero hne.1 hne.2
  obtain ⟨t, ⟨ht, hN⟩, -⟩ := exists_normalisedTrace hC h1 hθ hu hF hw hnd hm hε hΛ hΛi hd
  refine ⟨hne, exists_projectiveTrace hC h1 hθ hu, exists_admissibleCobordism_operations, t, ht,
    exists_section_of_normalised hC h1 hu hF hw hnd hm hε hΛ hΛi ht hd hN, fun D hD => ?_⟩
  obtain ⟨obj, map, μ, u, h, -, hval⟩ := exists_tqft_of_steps hC h1 hθ hu hF hm hε hθF hΛ hΛi hdp hdm
    hd hD ht (fun Z hZ S => hZ.exists_finger hC (hZ.eq_of_eval_eq hC h1 hθ hu hm hε hΛi ht) S)
    (fun Z hZ S hS hb => by
      obtain ⟨G, -, -, hepi, -⟩ := Lyubashenko.Bichrome.exists_generator hC hF
      exact hZ.exists_compress G (fun p hp => hZ.exists_trade_law hC h1 hθ hu hm hε hθF hΛ hΛi hdp
        hdm hd hD ht hepi p hp) S hS hb)
    fun Z hZ S hS hb hne' => hZ.neck_of_cutRelation hC h1 hu ht (normalised_ne_zero hu hd hN)
      (fun row h hrow n x y hxy => SphereSum.isCutRelation_of_models hZ.congr hZ.mul
        (fun X X' hX hX' hwt hXc M N _ _ f hf g hg TX T φ₁ φ₂ e hTX hT hcut =>
          SphereSum.eq_sum_of_selfFigureCuts hC h1 hθ hu hF hw hnd hm hε hθF hΛ hΛi hdp hdm hd hD ht
            hN hZ row h hrow x y hxy X X' hX hX' hwt hXc M N f hf g hg TX T φ₁ φ₂ e hTX hT hcut)
        (fun X X' hX hX' hXc ι e φ φ' hcut hι hcomp =>
          SphereSum.eq_sum_of_separatingCuts hC h1 hθ hu hF hm hε hθF hΛ hΛi hdp hdm hd hD ht hN hZ
            row h hrow x y hxy X X' hX hX' hXc ι e φ φ' hcut hι hcomp)) S hS hb hne'
  by_cases hp : ∀ X : C, Projective X
  · -- all cobordisms are admissible
    obtain ⟨obj', map', μ', u', h', hval'⟩ := exists_tqft_of_isModular
      (isModular_of_projective hC h1 hθ hp hw hnd) hC h1 hu hp hw hnd hm hε hθF hΛ hΛi hdp hdm
        ht hN hD
    refine ⟨obj', fun M _ => map' M, μ', u', (isAdmissibleFunctor_iff_isGraphFunctor hp).2 h',
      fun X _ hX => ?_⟩
    obtain ⟨T, hT, h₁, h₂⟩ := hval' X hX
    refine ⟨T, hT, fun e he hP => ?_, h₁, fun _ => h₂⟩
    have hA : X.IsAdmissible := (DecoratedCobordism.isAdmissible_iff _).2 fun x _ =>
      ⟨e, (congrArg Prod.fst hT).le he,
        (PreconnectedSpace.connectedComponent_eq_univ x).ge trivial, hP⟩
    obtain ⟨T', hT', hex, -⟩ := hval X hA hX
    obtain rfl : T' = T := RibbonGraphB.InManifold.ext_figure (Eq.trans hT' hT.symm)
    exact hex e he hP
  · refine ⟨obj, fun M hM => map M (hM.resolve_left hp), μ, u,
      (isAdmissibleFunctor_iff_isAdmissibleTQFT hp).2 h, fun X hX hc => ?_⟩
    obtain ⟨T, hT, hex, hall⟩ := hval X (hX.resolve_left hp) hc
    exact ⟨T, hT, hex, hall, fun H => absurd H hp⟩

end DGGPR

end
