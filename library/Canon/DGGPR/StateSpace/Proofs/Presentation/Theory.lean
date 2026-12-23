/-
The TQFT of the minimal kernel over the surfaces with projective points.
-/
import Canon.DGGPR.Proofs
import Canon.DGGPR.Proofs.StateSpace.KernelTheory
import Canon.DGGPR.StateSpace.Proofs.Presentation.Monoidal

/-!
# The TQFT of the minimal kernel over pointed surfaces

For the closed invariant of the normalised trace the quotients of the fillings by the minimal
kernel over the surfaces with projective points are finite and multiplicative as soon as pairs of
sites exist and present every surface.  So they are an admissible TQFT that extends the invariant,
with spaces spanned by the fillings; on pointed surfaces it is the universal construction.

## Main results

* `FieldTheoryResults.DGGPR.exists_invariantExtension`: the closed invariant.
* `FieldTheoryResults.DGGPR.exists_spansBeside`: finitely many fillings span every universal space.
* `FieldTheoryResults.DGGPR.finite_pointedSpace`: the quotients are finite.
* `FieldTheoryResults.DGGPR.exists_stateSpaceTheory`: the TQFT, with its identification with the quotients.
-/

open scoped Manifold
open CategoryTheory MonoidalCategory BordismB DGGPR DGGPR.Spanning DGGPR.Universal DGGPR.StateSpace
  Canon Canon.SpinTQFT

noncomputable section

universe v

namespace FieldTheoryResults.DGGPR

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [BraidedCategory C] [RigidCategory C]
  (hC : TensorCat.IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C)) {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsRibbon θ) (hu : TensorCat.IsDistinguishedInvertible (𝟙_ C))
  {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} (hF : TensorCat.IsDualCoend (𝟭 C) F i)
  {w : F ⊗ F ⟶ 𝟙_ C} (hw : TensorCat.IsLeftCoendPairing F i w)
  (hnd : TensorCat.IsNondegeneratePairing w)
  {m : F ⊗ F ⟶ F} (hm : TensorCat.IsDualCoendMul (𝟭 C) hF m) {ε : F ⟶ 𝟙_ C}
  (hε : TensorCat.IsCoendCounit (𝟭 C) F i ε) {θF : F ≅ F}
  (hθF : ∀ X : C, i X ≫ θF.hom = ((θ.hom.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X)
  {Λ : 𝟙_ C ⟶ F} (hΛ : Λ ≠ 0) (hΛi : TensorCat.IsTwoSidedIntegral m ε Λ) {dp dm : k}
  (hdp : Λ ≫ θF.hom ≫ ε = dp • 𝟙 (𝟙_ C)) (hdm : Λ ≫ θF.inv ≫ ε = dm • 𝟙 (𝟙_ C))
  (hd : dp * dm ≠ 0) {D : k} (hD : D ^ 2 = dp * dm)
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
  (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t)
  (hN : ∀ (P : C) (p : P ⟶ 𝟙_ C) (hp : IsUniversalProjectiveCover p) (L : P ⟶ P),
    i P ≫ (λ_ F).inv ≫ (Λ ▷ F) ≫ w = (L ▷ (ᘁP : C)) ≫ ε_ (ᘁP : C) P →
    t ⟨P, hp.projective⟩ L = dp * dm)

include hC h1 hθ hu hm hε hθF hΛ hΛi hdp hdm hd hD ht in
/-- The closed invariant of the trace, with the value one on the empty cobordism. -/
theorem exists_invariantExtension :
    ∃ Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
        DecoratedSurface.empty → k,
      IsInvariantExtension θ hF Λ t D dm Z ∧
      ∀ I : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
        DecoratedSurface.empty, I.IsAdmissible →
          I.IsMappingCylinder (SurfaceIso.refl DecoratedSurface.empty).toDiffeomorph → Z I = 1 := by
  have hδ : D / dm ≠ 0 := div_ne_zero
    (fun h => hd (by rw [← hD, h, zero_pow two_ne_zero])) (right_ne_zero_of_mul hd)
  obtain ⟨Z, hcongr, hone, hmul, hclosed, hparts⟩ :=
    ClosedInvariant.exists_closedInvariant (θ := θ) (hF := hF) (Λ := Λ) (t := t) (D := D) hδ
      (fun N _ _ _ _ _ _ o T hT => ((Lyubashenko.renormalized_invariant_proved hC h1 hθ hu).2 hF hm
        hε hθF hΛ hΛi hdp hdm hd hD ht T hT).1)
      fun N _ _ _ _ _ _ o T hT => ((Lyubashenko.renormalized_invariant_proved hC h1 hθ hu).2 hF hm
        hε hθF hΛ hΛi hdp hdm hd hD ht T hT).2
  exact ⟨Z, ⟨hcongr, hmul, hclosed, hparts⟩, hone⟩

variable {Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
  DecoratedSurface.empty → k} (hZ : IsInvariantExtension θ hF Λ t D dm Z)

include hC h1 hθ hu hw hnd hm hε hθF hΛ hΛi hdp hdm hd hD ht hN in
/-- Finitely many fillings span every space of the universal construction beside every surface. -/
theorem exists_spansBeside (S : Cob (cobordismLaws C)) :
    ∃ (n : ℕ) (g : Fin n → (𝟙_ (Cob (cobordismLaws C)) ⟶ S)), SpansBeside (value hZ.congr) g := by
  refine hZ.exists_spansBeside_unit
    (fun S => hZ.exists_finger hC (hZ.eq_of_eval_eq hC h1 hθ hu hm hε hΛi ht) S) (fun S hS hb => ?_)
    (fun S hS hb hne => ?_) S
  · obtain ⟨G, -, -, hepi, -⟩ := Lyubashenko.Bichrome.exists_generator hC hF
    exact hZ.exists_compress G (fun p hp => hZ.exists_trade_law hC h1 hθ hu hm hε hθF hΛ hΛi hdp
      hdm hd hD ht hepi p hp) S hS hb
  · refine hZ.neck_of_cutRelation hC h1 hu ht (normalised_ne_zero hu hd hN)
      (fun row h hrow n x y hxy => ?_) S hS hb hne
    exact SphereSum.isCutRelation_of_models hZ.congr hZ.mul
      (fun X X' hX hX' hwt hXc M N _ _ f hf g hg TX T φ₁ φ₂ e hTX hT hcut =>
        SphereSum.eq_sum_of_selfFigureCuts hC h1 hθ hu hF hw hnd hm hε hθF hΛ hΛi hdp hdm hd hD ht
          hN hZ row h hrow x y hxy X X' hX hX' hwt hXc M N f hf g hg TX T φ₁ φ₂ e hTX hT hcut)
      (fun X X' hX hX' hXc ι e φ φ' hcut hι hcomp =>
        SphereSum.eq_sum_of_separatingCuts hC h1 hθ hu hF hm hε hθF hΛ hΛi hdp hdm hd hD ht hN hZ
          row h hrow x y hxy X X' hX hX' hXc ι e φ φ' hcut hι hcomp)

include hC h1 hθ hu hw hnd hm hε hθF hΛ hΛi hdp hdm hd hD ht hN in
/-- The quotients over pointed surfaces are finite. -/
theorem finite_pointedSpace
    (hone : ∀ I : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty, I.IsAdmissible →
        I.IsMappingCylinder (SurfaceIso.refl DecoratedSurface.empty).toDiffeomorph → Z I = 1)
    (hpair : ∀ (S : DecoratedSurface C) (x : S.surface.carrier),
      ∃ P : SitePair S, ∀ A, (P.site false A).spot.pt ∈ connectedComponent x)
    (T : Cob (cobordismLaws C)) :
    Module.Finite k ((pointedKernel (value hZ.congr)).Space T) := by
  have hmul : ∀ f g : 𝟙_ (Cob (cobordismLaws C)) ⟶ 𝟙_ (Cob (cobordismLaws C)),
      value hZ.congr (f ≫ g) = value hZ.congr f * value hZ.congr g := fun f g => by
    induction f using Quotient.inductionOn with | _ M => ?_
    induction g using Quotient.inductionOn with | _ N => ?_
    exact hZ.mul _ _ _ M.2 N.2 (Cob.isGluing_glue M N)
  have hτ1 : value hZ.congr (𝟙 (𝟙_ (Cob (cobordismLaws C)))) = 1 :=
    hone _ (Cob.cylinder _ _).2 (Cob.isMappingCylinder_cylinder _)
  have hspans := exists_spansBeside hC h1 hθ hu hF hw hnd hm hε hθF hΛ hΛi hdp hdm hd hD ht hN hZ
  obtain ⟨G, hG, hins⟩ : ∃ G : C, Projective G ∧
      HasInsertion (L := cobordismLaws C) (value hZ.congr) G := by
    obtain ⟨A, hA⟩ := hC.2.abelian
    subst hA
    have := hC.2
    have := TensorCat.IsFiniteAbelian.enoughProjectives (k := k) (C := C)
    obtain ⟨G, hG, hsplit⟩ := TensorCat.exists_projective_insertion (C := C)
    exact ⟨G, hG, exists_vector_eq_hasStrandAt θ hZ.congr hsplit
      (hZ.eq_of_eval_eq hC h1 hθ hu hm hε hΛi ht)⟩
  have hfin : ∀ S : Cob (cobordismLaws C), Module.Finite k (Space (value hZ.congr) S) := fun S =>
    have ⟨_, _, hg⟩ := hspans S
    finite_of_spansBeside hmul hτ1 hg
  exact finite_space hins hG hpair (fun S _ => hfin S) T

include hC h1 hθ hu hw hnd hm hε hθF hΛ hΛi hdp hdm hd hD ht hN in
/-- **The TQFT of the minimal kernel.** When pairs of sites exist and present every surface, the
quotients over pointed surfaces are an admissible TQFT that extends the closed invariant and has
spaces spanned by the fillings. -/
theorem exists_stateSpaceTheory
    (hone : ∀ I : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty, I.IsAdmissible →
        I.IsMappingCylinder (SurfaceIso.refl DecoratedSurface.empty).toDiffeomorph → Z I = 1)
    (hpair : ∀ (S : DecoratedSurface C) (x : S.surface.carrier),
      ∃ P : SitePair S, ∀ A, (P.site false A).spot.pt ∈ connectedComponent x)
    (hpres : HasPresentations (cobordismLaws C)) :
    ∃ (obj : DecoratedSurface C → FGModuleCat.{v} k)
      (map : ∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T),
        M.IsAdmissible → (obj S ⟶ obj T))
      (μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T))
      (u : 𝟙_ (FGModuleCat.{v} k) ≅ obj DecoratedSurface.empty)
      (e : ∀ S : DecoratedSurface C,
        (pointedKernel (value hZ.congr)).Space (⟨S⟩ : Cob (cobordismLaws C)) ≃ₗ[k] obj S),
      IsAdmissibleTQFT obj map μ u ∧
      (∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T) (h : M.IsAdmissible) x,
        map M h (e S x) = e T (FillingKernel.map (Cob.homMk (S := (⟨S⟩ : Cob (cobordismLaws C)))
          (T := ⟨T⟩) M h) x)) ∧
      (∀ S (f : obj S ⟶ obj DecoratedSurface.empty),
        (∀ (M : DecoratedCobordism DecoratedSurface.empty S) (h : M.IsAdmissible),
          map M h ≫ f = 0) → f = 0) ∧
      ∀ (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
          DecoratedSurface.empty) (hX : X.IsAdmissible),
        map X hX = Z X • 𝟙 (obj DecoratedSurface.empty) := by
  have hmul : ∀ f g : 𝟙_ (Cob (cobordismLaws C)) ⟶ 𝟙_ (Cob (cobordismLaws C)),
      value hZ.congr (f ≫ g) = value hZ.congr f * value hZ.congr g := fun f g => by
    induction f using Quotient.inductionOn with | _ M => ?_
    induction g using Quotient.inductionOn with | _ N => ?_
    exact hZ.mul _ _ _ M.2 N.2 (Cob.isGluing_glue M N)
  have hτ1 : value hZ.congr (𝟙 (𝟙_ (Cob (cobordismLaws C)))) = 1 :=
    hone _ (Cob.cylinder _ _).2 (Cob.isMappingCylinder_cylinder _)
  have hspans := exists_spansBeside hC h1 hθ hu hF hw hnd hm hε hθF hΛ hΛi hdp hdm hd hD ht hN hZ
  exact exists_isAdmissibleTQFT_of_kernel hZ.congr hone _
    (minimalKernel_unit hmul hτ1 fun z => isEmptyElim
      (α := (DecoratedSurface.empty : DecoratedSurface C).surface.carrier) z)
    (finite_pointedSpace hC h1 hθ hu hF hw hnd hm hε hθF hΛ hΛi hdp hdm hd hD ht hN hZ hone hpair)
    (bijective_join hmul (fun X Y =>
      have ⟨_, _, hg⟩ := hspans X
      surjective_join_of_spansBeside hg Y) hpair hpres)

end FieldTheoryResults.DGGPR

end
