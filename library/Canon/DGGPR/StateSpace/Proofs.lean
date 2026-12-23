import Canon.DGGPR.StateSpace.Proofs.Bound.RowBounds
import Canon.DGGPR.StateSpace.Proofs.Closed.Modular
import Canon.DGGPR.StateSpace.Proofs.Forms.Actions
import Canon.DGGPR.StateSpace.Proofs.Forms.Separation
import Canon.DGGPR.StateSpace.Proofs.Handle.Generator
import Canon.DGGPR.StateSpace.Proofs.Handle.HandleModel
import Canon.DGGPR.StateSpace.Proofs.Handle.RowCaps
import Canon.DGGPR.StateSpace.Proofs.Linking.ExistsPair
import Canon.DGGPR.StateSpace.Proofs.Linking.Presentations
import Canon.DGGPR.StateSpace.Proofs.Model.Closing.HasClosings
import Canon.DGGPR.StateSpace.Proofs.NormalisedTrace
import Canon.DGGPR.StateSpace.Proofs.RedToBlue.ClosedValue
import Canon.DGGPR.StateSpace.Proofs.RedToBlue.Closings
import Canon.DGGPR.StateSpace.Proofs.Twists.ArcTurns
import Canon.DGGPR.StateSpace.Proofs.Twists.GapTurns
import Canon.DGGPR.StateSpace.Proofs.Twists.RimTurns
import Canon.DGGPR.StateSpace.Statements

/-!
# The state spaces recover Lyubashenko's representations

## Main results

* `DGGPR.stateSpace_equiv_lyubashenko_proved`.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory BordismB FieldTheoryResults.DGGPR
open DGGPR.StateSpace DGGPR.Spanning DGGPR.Universal Canon Canon.SpinTQFT

universe v

namespace DGGPR

/-- **The state spaces recover Lyubashenko's representations.**

Route: the algebra on the coend is `exists_handleAlgebra`, the modified trace
`exists_projectiveTrace`, its scale `exists_normalisedTrace`. The renormalised invariant of bichrome
graphs exists by `IsBichrome.exists_isGraphValueAt` and is unique by
`IsRenormalizedValueAt.unique`; so closed cobordisms have one value (`DGGPR.exists_closedValue`).

The identification of the state spaces with the models in the category follows the source. The slide
trick, which bounds the dimension, is `hasRowBounds`, the comparison of the two pairings
`hasClosings_fingerRow`. The Dehn twists about meridians, rims and gap ovals act as Lyubashenko's
operators by `hasTurn_arcCurve`, `hasTurn_rimCircle` and `hasTurn_gapOval`. They generate the
mapping class group by `IsHandleCycles.closure_twists_eq_top`, and any two representations with
these values are conjugate by `IsLyubashenkoRepresentation.exists_equiv`.

Departures. Red cycles beside a projective edge turn blue (`exists_isTurn_imp_eq`), so the state
spaces are quotients of the blue fillings (`exists_blueEquiv`). Their connection by surgeries is
replaced by the trades of `FieldTheoryResults.DGGPR.exists_spansBeside`, and monoidality comes from the
presentations of surfaces by pairs of projective points (`hasPresentations`), first for blue graphs
and then for all (`isBichromeTQFT_of_blue`). A surface without marked points is read on the one with
a finger at a projective point (`SiteModel.exists_dualEquiv`). That bichrome cofillings have no
larger kernel there is `bichromeKernel_le_pointedKernel`. That Lyubashenko's representation exists,
which the source cites from him, is read off the action of the mapping classes on the state spaces
(`exists_lyubashenkoAction`), without checking relations. -/
theorem stateSpace_equiv_lyubashenko_proved {k : Type v} [Field k] [IsAlgClosed k]
    {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] [RigidCategory C]
    (hC : TensorCat.IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C)) {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : TensorCat.IsRibbon θ) :
    let I := 𝟙_ C
    let DS := DecoratedSurface C
    let E : DS := DecoratedSurface.empty
    let Tr := ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k
    let Trace := fun t : Tr => ModifiedTrace.IsRightTrace θ (isProjective C) t
    (∃ (F : C) (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) (w : F ⊗ F ⟶ I),
        TensorCat.IsDualCoend (𝟭 C) F i ∧ TensorCat.IsLeftCoendPairing F i w) ∧
    ∀ (F : C) (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) (w : F ⊗ F ⟶ I)
      (hF : TensorCat.IsDualCoend (𝟭 C) F i),
    let Bi := BichromeCobordism i
    TensorCat.IsLeftCoendPairing F i w ∧ TensorCat.IsNondegeneratePairing w →
    ∃ (_ : HopfObj F) (hH : TensorCat.IsHopfCoend F i),
    let m : F ⊗ F ⟶ F := MonObj.mul
    let ε : F ⟶ I := ComonObj.counit
    (TensorCat.IsDistinguishedInvertible I ∧
      ∃ Λ : I ⟶ F, Λ ≠ 0 ∧ TensorCat.IsTwoSidedIntegral m ε Λ) ∧
    ∀ Λ : I ⟶ F, Λ ≠ 0 ∧ TensorCat.IsTwoSidedIntegral m ε Λ →
    (∃ dp dm : k, Lyubashenko.IsStabilizationPair k θ i Λ dp dm) ∧
    ∀ dp dm : k, Lyubashenko.IsStabilizationPair k θ i Λ dp dm →
    (dp * dm ≠ 0 ∧ (∃ t, t ≠ 0 ∧ Trace t ∧ ∀ t', Trace t' → ∃ c : k, t' = c • t) ∧
      ∃! t : Tr, IsNormalisedTrace θ hH Λ t) ∧
    ∀ (D : k) (t : Tr), D ^ 2 = dp * dm ∧ IsNormalisedTrace θ hH Λ t →
    (∃ (obj : DS → FGModuleCat.{v} k)
      (map : ∀ {S T : DS} (M : Bi S T), M.IsAdmissible → (obj S ⟶ obj T))
      (μ : ∀ S T : DS, obj S ⊗ obj T ≅ obj (S.sum T)) (u : 𝟙_ (FGModuleCat.{v} k) ≅ obj E),
      IsStateSpaceTQFT k θ hF Λ t D (D / dm) (fun S => obj S) (fun M h => (map M h).hom.hom) ∧
        IsBichromeTQFT obj map μ u ∧
        ∀ (M : Bi E E) (h : M.IsAdmissible) (z : k),
          IsClosedValue k θ hF Λ t D (D / dm) M z ↔ u.hom ≫ map M h = z • u.hom) ∧
    ∀ (V : DS → Type v) [∀ S, AddCommGroup (V S)] [∀ S, Module k (V S)]
      (map : ∀ {S T : DS} (M : Bi S T), M.IsAdmissible → (V S →ₗ[k] V T)),
    IsStateSpaceTQFT k θ hF Λ t D (D / dm) V map →
    ∀ (g : ℕ) (S : DS),
      let X := S.surface.carrier
      S.marks = ∅ ∧ Surface.IsOfType X (g + 1) 0 0 →
      let o : Manifold.Orientation (𝓡 2) X := S.surface.orientation
      let W := I ⟶ BraidRep.tensorPow F (g + 1)
      let G := ↥(Surface.Mod o (∅ : Set X))
      let IsLyu := fun ρ : G →* LinearEquiv.ProjGenLinGroup k W =>
        StatementNotions.IsLyubashenkoRepresentation θ hF Λ o ρ
      ∃ ρV : G →* LinearEquiv.ProjGenLinGroup k (V S),
      (∀ (f : X ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ X) (hf : f.toHomeomorph ∈ Surface.diffeoGroup o (∅ : Set X)),
        (∃ M : Bi S S, M.IsAdmissible ∧ M.IsMappingCylinder f) ∧
        ∀ (M : Bi S S) (h : M.IsAdmissible), M.IsMappingCylinder f →
          ∃ q : V S ≃ₗ[k] V S, q.toLinearMap = map M h ∧
            ρV (QuotientGroup.mk ⟨f.toHomeomorph, hf⟩) = QuotientGroup.mk q) ∧
      (∃ ρ, IsLyu ρ) ∧
      ∀ ρ, IsLyu ρ → ∃ φ : Module.Dual k (V S) ≃ₗ[k] W,
        ∀ f (q : V S ≃ₗ[k] V S) (A : W ≃ₗ[k] W),
          ρV f = QuotientGroup.mk q → ρ f = QuotientGroup.mk A →
            ∃ c : k, c ≠ 0 ∧ ∀ x : Module.Dual k (V S),
              φ (x ∘ₗ q.symm.toLinearMap) = c • A (φ x) := by
  obtain ⟨F₀, i₀, hF₀, w₀, -, -, -, hw₀, -⟩ := exists_coendPairingData hC h1 θ
  refine ⟨⟨F₀, i₀, w₀, hF₀, hw₀⟩, fun F i w hF ⟨hw, hnd⟩ => ?_⟩
  obtain ⟨m, ε, Δ, ⟨hu, hm, hε, hΔ, hex⟩, hops⟩ := exists_handleAlgebra hC h1 hθ hF hw hnd
  obtain ⟨H, rfl, rfl, rfl⟩ := hF.exists_hopfObj hm hε hΔ
  refine ⟨H, ⟨hΔ, hε, hm⟩, ⟨hu, hex⟩, fun Λ hΛ => ?_⟩
  obtain ⟨c, TL, SL, J, hop⟩ := hops Λ hΛ
  refine ⟨?_, fun dp dm hdpm => ?_⟩
  · obtain ⟨dp, hdp⟩ := Lyubashenko.exists_eq_smul_id hC h1 (Λ ≫ TL.hom ≫ ComonObj.counit)
    obtain ⟨dm, hdm⟩ := Lyubashenko.exists_eq_smul_id hC h1 (Λ ≫ TL.inv ≫ ComonObj.counit)
    exact ⟨dp, dm, _, TL, hε, hop.comp_T, hdp, hdm, twist_values_ne_zero hC h1 hθ hF ⟨w, hw, hnd⟩ hm
      hε hop.comp_T hΛ.1 hΛ.2 hdp hdm⟩
  obtain ⟨ε', T, hε', hT, hdp, hdm, hp, hq⟩ := id hdpm
  obtain rfl : T = TL := Iso.ext (hF.hom_ext fun X => (hT X).trans (hop.comp_T X).symm)
  obtain rfl : ε' = ComonObj.counit := hF.hom_ext fun X => (hε'.2 X).trans (hε.2 X).symm
  have hd : dp * dm ≠ 0 := mul_ne_zero hp hq
  obtain ⟨t₀, ht₀0, ht₀, huniq⟩ := exists_projectiveTrace hC h1 hθ hu
  have hiff := isNormalisedTrace_iff hC h1 hθ hu hw hnd hop.comp_T ⟨hΔ, hε, hm⟩ hΛ.1 hΛ.2 hdp hdm hd
  refine ⟨⟨hd, ⟨t₀, ht₀0, ht₀, fun t' ht' => ?_⟩, (existsUnique_congr fun t => (hiff t).trans
    (and_congr_right fun _ => StatementNotions.DGGPR.normalised_iff hC h1 hθ hu hF hw hnd hm hε hΛ.1
      hΛ.2 hd t)).2 (exists_normalisedTrace hC h1 hθ hu hF hw hnd hm hε hΛ.1 hΛ.2 hd)⟩,
    fun D t ⟨hD, hN⟩ => ?_⟩
  · rcases eq_or_ne t' 0 with rfl | h
    · exact ⟨0, (zero_smul k t₀).symm⟩
    · exact (huniq t' ht' h).imp fun _ h => h.2
  obtain ⟨ht, hN⟩ := (hiff t).1 hN
  have hI : Lyubashenko.IsNonzeroIntegral hF Λ := ⟨hΛ.1, _, _, hm, hε, hΛ.2⟩
  have hbi : Limits.HasBinaryBiproducts C := by
    obtain ⟨a, ha⟩ := hC.1.abelian
    subst ha
    infer_instance
  have hnt : Nontrivial C := by
    obtain ⟨a, -⟩ := hC.1.abelian
    obtain ⟨X, hX⟩ := (inferInstance : Limits.HasZeroObject C)
    exact ⟨X, 𝟙_ C, fun h => Simple.not_isZero (𝟙_ C) (h ▸ hX)⟩
  obtain ⟨P₀, -, -, hP₀, -⟩ := Lyubashenko.Bichrome.exists_generator hC hF
  obtain ⟨Z', hclosed, hcongr, hmul⟩ := exists_closedValue hC h1 hθ hu hw hnd hI ht
    ⟨dp, dm, hdpm, hD, rfl⟩
  have hZ' : IsBichromeExtension θ hF Λ t D dm Z' := ⟨hclosed, hcongr, hmul⟩
  have hturn := exists_isTurn_imp_eq hθ hI ht ⟨dp, dm, hdpm, hD, rfl⟩ P₀ hclosed hcongr hmul
  refine exists_bichromeStateSpace hC h1 hθ hF hw hnd hu hm hε hΛ.1 hΛ.2 hop hdp hdm hD ht hN
    exists_sitePair (hasPresentations _) hZ'
    (fun R hR M' hM' => ?_) (fun S N hN => ?_) fun {Z} hZ g hone hL => ?_
  · obtain ⟨Y, hY, h⟩ := BichromeCobordism.exists_blue_cofilling hcongr hturn hR hM'
    exact ⟨1, Y, hY, fun N X X' hN h₀ h₁ => (h N X X' hN h₀ h₁).trans (one_mul _).symm⟩
  · obtain ⟨Y, hY, h⟩ := BichromeCobordism.exists_blue_filling hcongr hturn hN
    exact ⟨1, Y, hY, fun M' X X' hM' h₀ h₁ => (h M' X X' hM' h₀ h₁).trans (one_mul _).symm⟩
  obtain ⟨obj, map, μ, u, E, htq, hnat, -, -⟩ := exists_stateSpaceTheory hC h1 hθ hu hF hw hnd
    hm hε hop.comp_T hΛ.1 hΛ.2 hdp hdm hd hD ht hL hZ hone exists_sitePair (hasPresentations _)
  have : ∀ T, FiniteDimensional k
      ((pointedKernel (Universal.value hZ.congr (L := cobordismLaws C))).Space T) :=
    finite_pointedSpace hC h1 hθ hu hF hw hnd hm hε hop.comp_T hΛ.1 hΛ.2 hdp hdm hd hD ht hL hZ
      hone exists_sitePair
  obtain ⟨G, hG₀, hG, hG1⟩ := exists_handleColour hC h1 hF
  have hD0 : D ≠ 0 := fun h => hd (by rw [← hD, h]; ring)
  have hδ : D / dm ≠ 0 := div_ne_zero hD0 hq
  have ht0 := normalised_ne_zero hu hd hL
  have hbound := hasRowBounds hC h1 hθ hu hw hnd hm hε hop.comp_T hΛ.1 hΛ.2 hdp hdm hd hD ht hL
    hZ g
  exact ⟨hasHandleModel_of_turns (θ := θ) hC h1 hu ht ht0 hG₀ hG hG1 hnd
    (fun _ A => hasClosings_fingerRow hZ hI ht hD0 hq hw hnd hG A)
    (fun A B => hasClosings_pairFingerRow hZ hI ht hD0 hq hw hnd hG A B) hbound
    (hasRowCaps hC h1 hθ hu hm hε hΛ.2 ht hZ g) htq E hnat
    (fun j => hasTurn_arcCurve hC h1 hθ hu hm hε hΛ.2 ht hZ hδ hG₀ hop.comp_T j)
    (fun j => hasTurn_rimCircle hC h1 hu hop hZ hI ht ht0 hD0 hq hG₀ hG hbound j)
    fun j => hasTurn_gapOval hC h1 hθ hu hm hε hΛ.2 ht hZ hδ hG₀ hop.comp_J j,
    bichromeKernel_le_pointedKernel hC h1 hθ hw hnd hu hI ht ht0 hD0 hq
      ⟨dp, dm, hdpm, hD, rfl⟩ hZ hZ' hG₀ hG hG1
      (fun _ A => hasClosings_fingerRow hZ hI ht hD0 hq hw hnd hG A)
      (fun A B => hasClosings_pairFingerRow hZ hI ht hD0 hq hw hnd hG A B) hbound
      (hasRowCaps hC h1 hθ hu hm hε hΛ.2 ht hZ g) (hasPresentations _)⟩

end DGGPR
