import Canon.DGGPR.StateSpace.Proofs.Forms.Theory
import Canon.DGGPR.StateSpace.Proofs.Lyubashenko.Actions
import Canon.DGGPR.StateSpace.Proofs.Monoidal.Functor
import Canon.DGGPR.StateSpace.Proofs.Normalisation

/-!
# The actions on the state spaces of bichrome cobordisms

The functor `V_C` on all admissible bichrome cobordisms and the actions of the mapping classes on
the state spaces of closed surfaces, from the values of closed bichrome cobordisms, models of the
standard surfaces and the separation of their vectors by bichrome cofillings.

## Main results

* `FieldTheoryResults.DGGPR.exists_bichromeStateSpace`
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory BordismB DGGPR DGGPR.Spanning DGGPR.Universal
  DGGPR.StateSpace Canon
open DefectTQFT.HandlebodyModel (handleSurface)

noncomputable section

universe v

namespace FieldTheoryResults.DGGPR

variable {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RigidCategory C]

variable [IsAlgClosed k] (hC : TensorCat.IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C))
  {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ)
  {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} (hF : TensorCat.IsDualCoend (𝟭 C) F i)
  {w : F ⊗ F ⟶ 𝟙_ C} (hw : TensorCat.IsLeftCoendPairing F i w)
  (hnd : TensorCat.IsNondegeneratePairing w)
  (hu : TensorCat.IsDistinguishedInvertible (𝟙_ C))
  {m : F ⊗ F ⟶ F} (hm : TensorCat.IsDualCoendMul (𝟭 C) hF m) {ε : F ⟶ 𝟙_ C}
  (hε : TensorCat.IsCoendCounit (𝟭 C) F i ε) {Δ : F ⟶ F ⊗ F} {Λ : 𝟙_ C ⟶ F} (hΛ : Λ ≠ 0)
  (hΛi : TensorCat.IsTwoSidedIntegral m ε Λ) {c : k} {TL SL : F ≅ F} {J : F ⊗ F ≅ F ⊗ F}
  (hop : Lyubashenko.IsHandleOperators θ i w Δ (c • Λ) TL SL J)
  {dp dm : k} (hdp : Λ ≫ TL.hom ≫ ε = dp • 𝟙 (𝟙_ C)) (hdm : Λ ≫ TL.inv ≫ ε = dm • 𝟙 (𝟙_ C))
  {D : k} (hD : D ^ 2 = dp * dm)
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
  (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t)
  (hN : ∀ (P : C) (p : P ⟶ 𝟙_ C) (hp : IsUniversalProjectiveCover p) (η : 𝟙_ C ⟶ P),
    (λ_ _).inv ≫ (Λ ⊗ₘ i P) ≫ w = (dp * dm) • (((p ≫ η) ▷ (ᘁP : C)) ≫ ε_ (ᘁP : C) P) →
    t ⟨P, hp.projective⟩ (p ≫ η) = 1)

include hC h1 hθ hu hw hnd hm hε hΛ hΛi hop hdp hdm hD ht hN in
/-- **The functor `V_C` and its actions.** -/
theorem exists_bichromeStateSpace
    (hpair : ∀ (S : DecoratedSurface C) (x : S.surface.carrier),
      ∃ P : SitePair S, ∀ A, (P.site false A).spot.pt ∈ connectedComponent x)
    (hpres : HasPresentations (cobordismLaws C))
    {Z' : BichromeCobordism i (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty → k} (hZ' : IsBichromeExtension θ hF Λ t D dm Z')
    (hcof : ∀ R : DecoratedSurface C, HasProjectivePoints R →
      ∀ M' : BichromeCobordism i R DecoratedSurface.empty, M'.IsAdmissible →
        ∃ (c : k) (Y : DecoratedCobordism R DecoratedSurface.empty), Y.IsAdmissible ∧
          ∀ (N : BichromeCobordism i DecoratedSurface.empty R)
            (X X' : BichromeCobordism i DecoratedSurface.empty DecoratedSurface.empty),
            N.IsAdmissible → N.toDecorated.IsGluing M'.toDecorated X.toDecorated →
              N.toDecorated.IsGluing Y.blue X'.toDecorated → Z' X = c * Z' X')
    (hfil : ∀ (S : DecoratedSurface C) (N : BichromeCobordism i DecoratedSurface.empty S),
      N.IsAdmissible → ∃ (c : k) (N₀ : DecoratedCobordism DecoratedSurface.empty S),
        N₀.IsAdmissible ∧ ∀ (M' : BichromeCobordism i S DecoratedSurface.empty)
          (X X' : BichromeCobordism i DecoratedSurface.empty DecoratedSurface.empty),
          M'.IsAdmissible → N.toDecorated.IsGluing M'.toDecorated X.toDecorated →
            N₀.blue.IsGluing M'.toDecorated X'.toDecorated → Z' X = c * Z' X')
    (hmodel : ∀ {Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
        DecoratedSurface.empty → k} (hZ : IsInvariantExtension θ hF Λ t D dm Z) (g : ℕ),
      (∀ I : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
        DecoratedSurface.empty, I.IsAdmissible →
          I.IsMappingCylinder (SurfaceIso.refl DecoratedSurface.empty).toDiffeomorph → Z I = 1) →
      (∀ (P : C) (p : P ⟶ 𝟙_ C) (hp : IsUniversalProjectiveCover p) (L : P ⟶ P),
        i P ≫ (λ_ F).inv ≫ (Λ ▷ F) ≫ w = (L ▷ (ᘁP : C)) ≫ ε_ (ᘁP : C) P →
        t ⟨P, hp.projective⟩ L = dp * dm) →
      HasHandleModel (value hZ.congr (L := cobordismLaws C)) TL SL J g ∧
        (FillingKernel.ofForms (bichromeForms Z' (L := cobordismLaws C))
            comp_mem_bichromeForms).carrier ⟨handleSurface g⟩ ≤
          (pointedKernel (value hZ.congr)).carrier ⟨handleSurface g⟩) :
    let DS := DecoratedSurface C
    let E : DS := DecoratedSurface.empty
    let Bi := BichromeCobordism i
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
      let W := 𝟙_ C ⟶ BraidRep.tensorPow F (g + 1)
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
  obtain ⟨hp, hq⟩ := twist_values_ne_zero hC h1 hθ hF ⟨w, hw, hnd⟩ hm hε hop.comp_T hΛ hΛi hdp hdm
  have hd : dp * dm ≠ 0 := mul_ne_zero hp hq
  have hL₀ := (StatementNotions.DGGPR.normalised_iff hC h1 hθ hu hF hw hnd hm hε hΛ hΛi hd t).1 hN
  have ht0 := normalised_ne_zero hu hd hL₀
  have hnt : Nontrivial C := by
    obtain ⟨a, -⟩ := hC.1.abelian
    obtain ⟨X, hX⟩ := (inferInstance : Limits.HasZeroObject C)
    exact ⟨X, 𝟙_ C, fun h => Simple.not_isZero (𝟙_ C) (h ▸ hX)⟩
  obtain ⟨Z, hZ, hone⟩ := exists_invariantExtension hC h1 hθ hu hF hm hε hop.comp_T hΛ hΛi hdp hdm
    hd hD ht
  have hspans := exists_spansBeside hC h1 hθ hu hF hw hnd hm hε hop.comp_T hΛ hΛi hdp hdm hd hD ht
    hL₀ hZ
  have hΦ := isFormFamily_bichromeForms (L := cobordismLaws C) hZ hZ' hcof
  obtain ⟨obj, map, μ, u, e, e₀, htq, hcomp, hnat, hval⟩ :=
    exists_bichromeTheory hZ hZ' hΦ hfil hone
      (fun X Y => (bijective_join (value_comp hZ) (fun X Y =>
        have ⟨_, _, hg⟩ := hspans X
        surjective_join_of_spansBeside hg Y) hpair hpres X Y).2)
      (finite_pointedSpace hC h1 hθ hu hF hw hnd hm hε hop.comp_T hΛ hΛi hdp hdm hd hD ht hL₀ hZ
        hone hpair)
  have hspan : ∀ {S : DecoratedSurface C} {N : BichromeCobordism i DecoratedSurface.empty S}
      (hN : N.IsAdmissible), ∃ (c : k) (Q : DecoratedCobordism DecoratedSurface.empty S)
        (hQ : Q.IsAdmissible), StateSpace.vector k θ hF Λ t D (D / dm) N hN =
          c • StateSpace.vector k θ hF Λ t D (D / dm) (.ofBlue i Q) (blueCobordism i Q hQ).2 :=
    fun {S N} hN => by
      obtain ⟨c, Q, hQ, h⟩ := hfil S N hN
      exact ⟨c, Q, hQ, vector_eq_smul hZ' hN _ h⟩
  refine ⟨⟨obj, _, μ, u, isStateSpaceTQFT_map k θ hF Λ t D (D / dm) e,
    isBichromeTQFT_of_blue hcomp htq hspan, fun M h z => (hZ'.closed M h z).trans ?_⟩,
    fun V _ _ map' hV g S hS => ?_⟩
  · have hu : u.hom ≠ 0 := fun h => one_ne_zero (α := k) <| by
      have h1 : u.inv.hom.hom (u.hom.hom.hom (1 : k)) = (1 : k) :=
        congrArg (fun f : 𝟙_ (FGModuleCat k) ⟶ 𝟙_ (FGModuleCat k) => f.hom.hom (1 : k)) u.hom_inv_id
      rw [h] at h1
      exact h1.symm.trans (map_zero u.inv.hom.hom)
    have hM : FGModuleCat.ofHom ((e _).toLinearMap ∘ₗ StateSpace.map k θ hF Λ t D (D / dm) M h ∘ₗ
        (e _).symm.toLinearMap) = Z' M • 𝟙 (obj DecoratedSurface.empty) := by
      rw [map_eq_smul hZ' h]
      refine FGModuleCat.hom_ext (LinearMap.ext fun x => ?_)
      exact (map_smul (e _) _ _).trans (congrArg _ ((e _).apply_symm_apply x))
    rw [hM, Linear.comp_smul, Category.comp_id]
    exact ⟨fun h => h ▸ rfl, fun h => (smul_left_injective k hu h).symm⟩
  obtain ⟨hmodel, hsep⟩ := hmodel hZ g hone hL₀
  obtain ⟨e', h'⟩ := hV.exists_eq_map
  let S₀ : Cob (cobordismLaws C) := ⟨handleSurface g⟩
  let E : (pointedKernel (value hZ.congr)).Space S₀ ≃ₗ[k] obj (handleSurface g) :=
    (Submodule.quotEquivOfEq _ _ (le_antisymm (hΦ.pointedKernel_le S₀) hsep)).trans (e₀ _)
  have hE : ∀ (N : DecoratedCobordism (handleSurface g) (handleSurface g)) (h : N.IsAdmissible) y,
      map N h (E y) = E (FillingKernel.map (Cob.homMk (S := S₀) (T := S₀) N h) y) := fun N h y => by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact hnat N h (Submodule.Quotient.mk y)
  obtain ⟨ρV, hρV, hρ⟩ := exists_lyubashenkoAction hC h1 hF hu hop ht ht0 hpres htq hmodel E hE hS
    ((e S).symm.trans (e' S)) (mapV := fun M h => map' (.ofBlue i M) (blueCobordism i M h).2)
    fun M h x => by
      obtain ⟨y, rfl⟩ := (e S).surjective x
      simp [h', hcomp h]
  refine ⟨ρV, fun f hf => ?_, hρ⟩
  obtain ⟨⟨M, hM, hMf⟩, hact⟩ := hρV f hf
  refine ⟨⟨.ofBlue i M, (blueCobordism i M hM).2, hMf.blue⟩,
    fun N h hN => ?_⟩
  obtain ⟨q, hq, hρq⟩ := hact M hM hMf
  refine ⟨q, hq.trans ?_, hρq⟩
  rw [h', h', StateSpace.map_congr (M := .ofBlue i M) (M' := N)
    (Quotient.sound (hMf.blue.isDiffeomorphic hN)) _ h]

end FieldTheoryResults.DGGPR
