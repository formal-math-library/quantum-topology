import Canon.HigherFusion.Condensation.Proofs.Existence.Replacement
import Canon.HigherFusion.Condensation.Proofs.Fibration.TotalSpace
import Canon.HigherFusion.Condensation.Proofs.Locality.UnderlyingTests
import Canon.HigherFusion.Condensation.Proofs.Presheaves.EnrichmentComplete
import Canon.HigherFusion.Condensation.Proofs.Presheaves.MapsAlongTests

/-!
# Composition before with a replacement, on underlying morphisms

A map of diagrams with complete underlying fold spaces is an equivalence of these as soon as it is
one on maps out of complete fold spaces. Powers of local fibrations by complete fold spaces have
local underlying fibrations, by locality of the suspended monad inclusions. So composition before
with a map along which restriction into local fibrations is trivial is an equivalence of the
underlying morphisms into every local fibration.

## Main results

* `HigherFusion.Condensation.isWeakEquivalence_underlyingSegal_map_of_postcomp`
* `HigherFusion.Condensation.isWeakEquivalence_underlyingSegal_precomp`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

attribute [local instance] Functor.functorCategoryMonoidalClosed

universe u

namespace HigherFusion.Condensation

open Canon Canon.MultiSimplicialSpace HigherCat HigherCat.NUpleSimplicialSpace

variable {n : ℕ}

section Detection

/-- The underlying fold space sees the two ends of a path of maps alike. -/
theorem isWeakEquivalence_underlyingSegal_map_of_path {Y X : NUpleSimplicialSpace.{u} n}
    (hX : IsInjectivelyFibrant X) {f₀ f₁ : Y ⟶ X} (q : Y ⟶ Canon.pathDiagram X)
    (h₀ : q ≫ Canon.pathDiagram.eval X 0 = f₀) (h₁ : q ≫ Canon.pathDiagram.eval X 1 = f₁)
    (h : ∀ K, HigherCat.IsWeakEquivalence (((underlyingSegal n).map f₁).app K))
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence (((underlyingSegal n).map f₀).app K) := by
  subst h₀ h₁
  have he : ∀ (e : Fin 2) K, HigherCat.IsWeakEquivalence
      (((underlyingSegal n).map (Canon.pathDiagram.eval X e)).app K) := fun e =>
    isWeakEquivalence_underlyingSegal_map_app n _ _ _
      (Canon.pathDiagram.isInjectivelyFibrant hX).kanComplex_obj hX.kanComplex_obj fun K =>
        (Bridge.isWeakEquivalence_iff _).1
          (Canon.pathDiagram.isLevelwiseWeakEquivalence_eval hX.kanComplex_obj e K)
  rw [Functor.map_comp, NatTrans.comp_app]
  refine HigherCat.IsWeakEquivalence.comp ?_ (he 0 K)
  refine HigherCat.IsWeakEquivalence.of_comp_right (he 1 K) ?_
  rw [← NatTrans.comp_app, ← Functor.map_comp]
  exact h K

/-- The universal map out of a fold space is inverted by the underlying fold space. -/
theorem isWeakEquivalence_underlyingSegal_map_of_isUnderlyingNFold
    {U M : NUpleSimplicialSpace.{u} (n + 1)} {ι : U ⟶ M} (hι : IsUnderlyingNFold ι)
    (hS : IsNUpleSegal M) (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence (((underlyingSegal (n + 1)).map ι).app K) := by
  let US := underlyingSegal.{u} (n + 1)
  have hM := hι.fibrant_target
  have kM := hM.kanComplex_obj
  have kG := kanComplex_underlyingSegal_obj (n + 1) M kM
  obtain ⟨c, hc⟩ := (hι.universal _ (Bridge.canon_isNFoldSegalSpace
    (isNFoldSegal_underlyingSegal (n + 1) M kM hS) kG)).bijective_mapπ₀.2
      (SSet.π₀.mk (mapSpace.ofHom ((underlyingSegalCounit (n + 1)).app M)))
  obtain ⟨y, rfl⟩ := c.mk_surjective
  obtain ⟨g, rfl⟩ := mapSpace.ofHom_surjective y
  rw [SSet.mapπ₀_mk, mapSpace.postcomp_ofHom] at hc
  obtain ⟨q, h₀, h₁⟩ := Canon.pathDiagram.exists_eval_eq_of_π₀_eq hM hc
  have hcounit := isWeakEquivalence_underlyingSegal_map_counit_app (n + 1) M kM
  have hg : ∀ K, HigherCat.IsWeakEquivalence (g.app K) := fun K =>
    Bridge.isWeakEquivalence_app_of_isUnderlyingNFold hι kM hS hcounit (𝟙 M)
      (fun _ => isWeakEquivalence_id _) g q h₀ (h₁.trans (Category.comp_id _).symm) K
  have h := isWeakEquivalence_underlyingSegal_map_of_path hM q h₀ h₁ hcounit K
  rw [Functor.map_comp, NatTrans.comp_app] at h
  exact HigherCat.IsWeakEquivalence.of_comp_left
    (isWeakEquivalence_underlyingSegal_map_app (n + 1) _ _ _ kG hι.fibrant_source.kanComplex_obj
      hg K) h

/-- **Detection.** A map of injectively fibrant uple Segal spaces with complete underlying fold
spaces is an equivalence of these as soon as composition with it is a weak equivalence on maps
out of complete fold spaces. -/
theorem isWeakEquivalence_underlyingSegal_map_of_postcomp {M' M : NUpleSimplicialSpace.{u} n}
    (hM' : IsInjectivelyFibrant M') (hM : IsInjectivelyFibrant M)
    (hS' : IsNUpleSegal M') (hS : IsNUpleSegal M)
    (hc' : IsCompleteNFoldSegal ((underlyingSegal n).obj M'))
    (hc : IsCompleteNFoldSegal ((underlyingSegal n).obj M)) (f : M' ⟶ M)
    (h : ∀ T : MultiSimplicialSpace.{u} n, T.IsCompleteNFoldSegalSpace →
      Canon.IsWeakEquivalence (mapSpace.postcomp T f))
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence (((underlyingSegal n).map f).app K) := by
  cases n with
  | zero =>
    exact (Bridge.isWeakEquivalence_iff _).1 (mapSpace.isLevelwiseWeakEquivalence_of_postcomp f
      hM' hM (h _ (Bridge.canon_isCompleteNFoldSegalSpace hc'))
      (h _ (Bridge.canon_isCompleteNFoldSegalSpace hc)) K)
  | succ n =>
    have hcompl : ∀ {M : NUpleSimplicialSpace.{u} (n + 1)}, IsInjectivelyFibrant M →
        IsNUpleSegal M → IsCompleteNFoldSegal ((underlyingSegal (n + 1)).obj M) →
        ∃ (U : MultiSimplicialSpace.{u} (n + 1)) (ι : U ⟶ M),
          IsUnderlyingNFold ι ∧ U.IsCompleteNFoldSegalSpace := fun {M} hM hS hc => by
      obtain ⟨U, ι, hι, g, hg⟩ := exists_underlyingSegal_comparison hM hS
      exact ⟨U, ι, hι, Bridge.canon_isCompleteNFoldSegalSpace
        ((isCompleteNFoldSegal_iff_of_levelwise g (kanComplex_underlyingSegal_obj _ M
          hM.kanComplex_obj) hι.fibrant_source.kanComplex_obj hg).1 hc)⟩
    obtain ⟨U', ι', hι', cU'⟩ := hcompl hM' hS' hc'
    obtain ⟨U, ι, hι, cU⟩ := hcompl hM hS hc
    obtain ⟨c, he⟩ := (hι.universal _ hι'.isNFold).bijective_mapπ₀.2
      (SSet.π₀.mk (mapSpace.ofHom (ι' ≫ f)))
    obtain ⟨y, rfl⟩ := c.mk_surjective
    obtain ⟨g₀, rfl⟩ := mapSpace.ofHom_surjective y
    rw [SSet.mapπ₀_mk, mapSpace.postcomp_ofHom] at he
    obtain ⟨H, H₀, H₁⟩ := mapSpace.exists_homotopy_of_π₀_eq hM he
    have hpost : ∀ T : MultiSimplicialSpace.{u} (n + 1), T.IsCompleteNFoldSegalSpace →
        Canon.IsWeakEquivalence (mapSpace.postcomp T g₀) := fun T hT => by
      have h' : Canon.IsWeakEquivalence (mapSpace.postcomp T (ι' ≫ f)) := by
        rw [mapSpace.postcomp_comp]
        exact (hι'.universal T hT.toIsNFoldSegalSpace).comp (h T hT)
      have h'' := h'.congr_isHomotopic (mapSpace.isHomotopic_postcomp (P := T) H H₀ H₁).symm
      rw [mapSpace.postcomp_comp] at h''
      exact (Canon.IsWeakEquivalence.comp_iff_left
        (hι.universal T hT.toIsNFoldSegalSpace)).1 h''
    have hg₀ := mapSpace.isLevelwiseWeakEquivalence_of_postcomp g₀ hι'.fibrant_source
      hι.fibrant_source (hpost _ cU') (hpost _ cU)
    have hιf : ∀ K, HigherCat.IsWeakEquivalence
        (((underlyingSegal (n + 1)).map (ι' ≫ f)).app K) := by
      obtain ⟨q, h₀, h₁⟩ := Canon.pathDiagram.exists_eval_eq_of_π₀_eq hM he.symm
      refine isWeakEquivalence_underlyingSegal_map_of_path hM q h₀ h₁ fun K => ?_
      rw [Functor.map_comp, NatTrans.comp_app]
      exact (isWeakEquivalence_underlyingSegal_map_app (n + 1) _ _ _
        hι'.fibrant_source.kanComplex_obj hι.fibrant_source.kanComplex_obj
        (fun K => (Bridge.isWeakEquivalence_iff _).1 (hg₀ K)) K).comp
          (isWeakEquivalence_underlyingSegal_map_of_isUnderlyingNFold hι hS K)
    have hK := hιf K
    rw [Functor.map_comp, NatTrans.comp_app] at hK
    exact HigherCat.IsWeakEquivalence.of_comp_left
      (isWeakEquivalence_underlyingSegal_map_of_isUnderlyingNFold hι' hS' K) hK

end Detection

variable {E B : MultiSimplicialSpace.{u} (n + 1)} {p : E ⟶ B}

/-- **Powers of local fibrations.** The underlying fibration of the power of a local fibration by
a complete fold space is local, given the restriction equivalences below `n`. -/
theorem IsLocalFibration.comp_powerProj (hU : ∀ m, m < n → RestrictionEquivalence.{u} m)
    (hp : IsLocalFibration p) (hB : IsInjectivelyFibrant B) (hBc : B.IsCompleteNFoldSegalSpace)
    {T : MultiSimplicialSpace.{u} n} (hT : T.IsCompleteNFoldSegalSpace)
    {U : MultiSimplicialSpace.{u} (n + 1)} {η : U ⟶ power p T} (hη : IsInjectiveFibration η)
    (hq : IsRightFibration (η ≫ powerProj p T))
    (hU₀ : (U.slice.obj (op ⦋0⦌)).IsCompleteNFoldSegalSpace)
    (hu : ∀ W, IsInnerConstant W → Canon.IsWeakEquivalence (mapSpace.postcomp W η)) :
    IsLocalFibration (η ≫ powerProj p T) := by
  have hfib := fun z => isCompleteNFoldSegalSpace_vertexSlice_fibre hB hBc
    hq.isInjectiveFibration hU₀ (constSection z)
  refine ⟨hq, fun z => Bridge.isCompleteNFoldSegal_of_canon (hfib z).2,
    fun z => isCondensationComplete_of_isWeakEquivalence_precomp (hfib z).1.kanComplex_obj
      fun f hf => (isWeakEquivalence_coherentNat_precomp_iff f (hfib z).1).2
        ((Bridge.isWeakEquivalence_iff _).1 ?_)⟩
  have hR := (hp.isRightFibration.isRightFibration_powerProj hB T).isInjectiveFibration
    |>.isInjectivelyFibrant hB
  obtain ⟨ζ, sq⟩ := exists_fibre_lift η (constSection z)
  let F := pullback p (constSection z)
  let H := (vertexSlice n).obj (diagramExp ((innerConst n).obj T) F)
  have hF : IsInjectivelyFibrant ((vertexSlice n).obj F) :=
    ((hp.isRightFibration.isInjectiveFibration.of_isPullback
      (IsPullback.of_hasPullback p _)).isInjectivelyFibrant
        isInjectivelyFibrant_pointDiagram).of_adjunction (innerConstAdjunction n)
  -- the products with `T` are inverted by the fibre
  have hTf : Canon.IsWeakEquivalence (mapSpace.precomp (T ◁ f) ((vertexSlice n).obj F)) :=
    (Bridge.isWeakEquivalence_iff _).2 ((isWeakEquivalence_coherentNat_precomp_iff _ hF).1
      (isInvertedByComplete_of_isSuspendedMonadInclusion hf hU T ((vertexSlice n).obj F)
        (Bridge.isCompleteNFoldSegal_of_canon hT) (hp.isCompleteNFoldSegal_fibre z)
        (hp.isCondensationComplete_fibre z)))
  have hH : Canon.IsWeakEquivalence (mapSpace.precomp f H) := by
    rw [← isWeakEquivalence_precomp_innerConst_iff,
      mapSpace.isWeakEquivalence_precomp_diagramExp_iff]
    exact (isWeakEquivalence_precomp_innerConst_iff (T ◁ f) F).2 hTf
  -- maps out of fold spaces see the fibre as that exponential
  have hζ : ∀ A : MultiSimplicialSpace.{u} n, A.IsNFoldSegalSpace →
      Canon.IsWeakEquivalence (mapSpace.postcomp A ((vertexSlice n).map ζ)) := fun A hA =>
    (mapSpace.isWeakEquivalence_postcomp_map_iff (innerConstAdjunction n) A _).2
      (isWeakEquivalence_postcomp_of_isPullback sq hη hR
        (hu _ (isInnerConstant_innerConst hA)))
  obtain ⟨⟨sA, kA⟩, sA', kA'⟩ := hf.isNFoldSegal
  refine (Canon.IsWeakEquivalence.comp_iff_left
    (hζ _ (Bridge.canon_isNFoldSegalSpace sA kA))).1 ?_
  rw [← postcomp_precomp]
  exact (hζ _ (Bridge.canon_isNFoldSegalSpace sA' kA')).comp hH

/-- **(P2) Composition before with a replacement.** Over a complete base, a map between inner
constant sources along which restriction into every local fibration is trivial induces
equivalences of the underlying morphisms into every local fibration. -/
theorem isWeakEquivalence_underlyingSegal_precomp
    (hU : ∀ m, m < n → RestrictionEquivalence.{u} m) (hB : IsInjectivelyFibrant B)
    (hBc : IsCompleteNFoldSegal (n := n + 1) B) {x z : Over B} (η : x ⟶ z)
    (hx : IsInnerConstant x.left) (hz : IsInnerConstant z.left)
    (hη : ∀ {E : MultiSimplicialSpace.{u} (n + 1)} (p : E ⟶ B), IsLocalFibration p →
      (MorphismProperty.monomorphisms SSet.{u}).rlp (restrictOver p η.left (Over.w η)))
    (y : Over B) (hy : IsLocalFibration y.hom) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence
      (((underlyingSegal n).map (mapsAlongLevels.precomp η y)).app k) := by
  have hBc' := Bridge.canon_isCompleteNFoldSegalSpace hBc
  have hfib := fun z => Bridge.canon_isCompleteNFoldSegalSpace (hy.isCompleteNFoldSegal_fibre z)
  have hS := fun w : Over B => isNUpleSegal_mapsAlongLevels (x := w)
    hy.isRightFibration.isInjectiveFibration hB
    (hy.isRightFibration.isNUpleSegal_source hB hBc' hfib) hBc.1.1
  have hM := fun w : Over B => isInjectivelyFibrant_mapsAlongLevels (x := w)
    hy.isRightFibration.isInjectiveFibration
  have hC := fun w : Over B => isCompleteNFoldSegal_underlyingSegal_mapsAlongLevels (x := w) hB
    hBc hy.isRightFibration hy.isCompleteNFoldSegal_fibre
  refine isWeakEquivalence_underlyingSegal_map_of_postcomp (hM z) (hM x) (hS z) (hS x) (hC z)
    (hC x) _ (fun T hT => (isWeakEquivalence_postcomp_precomp_iff η y T).2 ?_) k
  obtain ⟨U, θ, hθ, hq, hUs, hUu⟩ :=
    hy.isRightFibration.exists_underlying_powerProj hB hBc' hfib T
  have hloc := hy.comp_powerProj hU hB hBc' hT hθ hq (hUs ⦋0⦌).2 fun W hW => (hUu W hW).1
  refine (Canon.IsWeakEquivalence.comp_iff_right ((hUu _ hz).2 z.hom)).1 ?_
  have e : postcompOver θ (rfl : θ ≫ powerProj y.hom T = θ ≫ powerProj y.hom T) z.hom ≫
      restrictOver (powerProj y.hom T) η.left (Over.w η) =
      restrictOver (θ ≫ powerProj y.hom T) η.left (Over.w η) ≫
        postcompOver θ (rfl : θ ≫ powerProj y.hom T = θ ≫ powerProj y.hom T) x.hom := by
    refine mapsOver.hom_ext _ ?_
    simp only [postcompOver, Category.assoc, restrictOver_forget, IsPullback.lift_fst,
      IsPullback.lift_fst_assoc, restrictOver_forget_assoc]
    rw [postcomp_precomp]
  rw [e]
  exact (Canon.IsWeakEquivalence.of_rlp (hη _ hloc)).comp ((hUu _ hx).2 x.hom)

end HigherFusion.Condensation
