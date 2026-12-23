import Canon.HigherFusion.Condensation.Proofs.Existence.Models
import Canon.HigherFusion.Condensation.Proofs.Existence.TestReplacement
import Canon.HigherFusion.Condensation.Proofs.Invariance
import Canon.HigherFusion.Condensation.Proofs.Locality.Inverted
import Canon.HigherFusion.Condensation.Proofs.Locality.SuspensionTests
import Canon.Lemmas.HigherFusion.Condensation.CompletenessModels
import Canon.Lemmas.HigherFusion.Condensation.FreeReplacement.Existence

/-!
# Replacement by local fibrations

A right fibration is local when its fibres at the vertex of the first index are complete fold
Segal spaces and condensation complete. For an injectively fibrant fibre this is inversion of a
small family of monomorphisms: the Segal shapes and the suspended inclusions of one walking
monad in each dimension. So every map to an injectively fibrant base factors through a local
fibration by a monomorphism along which restriction into every local fibration is trivial.

## Main definitions

* `HigherFusion.Condensation.IsLocalFibration p`: the local fibrations.

## Main results

* `HigherFusion.Condensation.exists_replacement`
-/

open CategoryTheory Opposite

universe u

namespace HigherFusion.Condensation

open Canon HigherCat HigherCat.NUpleSimplicialSpace

section MonadTests

/-- The suspended inclusions of one walking monad in each dimension below `n`. -/
noncomputable def monadTest : (n : ℕ) → Fin n → Arrow (NUpleSimplicialSpace.{u} n)
  | 0 => Fin.elim0
  | n + 1 => Fin.cases
      (Arrow.mk (modelMonadι (exists_fibrantModel n).choose_spec.choose))
      fun j => Arrow.mk (suspension.map (monadTest n j).hom)

/-- The monad tests are suspended monad inclusions. -/
theorem isSuspendedMonadInclusion_monadTest : ∀ {n : ℕ} (j : Fin n),
    IsSuspendedMonadInclusion (monadTest.{u} n j).hom
  | n + 1, j => by
    cases j using Fin.cases with
    | zero => exact .monad (exists_fibrantModel n).choose_spec.choose_spec.1
    | succ j => exact (isSuspendedMonadInclusion_monadTest j).suspend

/-- A complete n-fold Segal space into which the monad tests restrict surjectively on components
is condensation complete. -/
theorem isCondensationComplete_of_monadTest : ∀ {n : ℕ} {G : NUpleSimplicialSpace.{u} n},
    IsCompleteNFoldSegal G →
    (∀ j, Function.Surjective (SSet.mapπ₀ (coherentNat.precomp (monadTest.{u} n j).hom G))) →
    IsCondensationComplete G
  | 0, _, _, _ => trivial
  | n + 1, G, hG, h => by
    have kG : ∀ K, SSet.KanComplex (G.obj K) := fun K => hG.2.1 K.unop
    refine isCondensationComplete_succ_of_models
      (fun x y => isCondensationComplete_of_monadTest (isCompleteNFoldSegal_homSpace hG x y)
        fun j => ?_) fun R i hi φ => ?_
    · have := (isSuspendedMonadInclusion_monadTest.{u} j).mono
      exact surjective_precomp_homSpace _ kG (h j.succ) x y
    · let w := InjectiveReplacement.unit G
      have hR := InjectiveReplacement.isInjectivelyFibrant kG
      refine (forall_splits_iff_of_levelwise w kG hR.kanComplex_obj
        (isWeakEquivalence_cobar_unit G) i).2 (fun ψ => ?_) φ
      obtain ⟨hi₀, hR₀⟩ := (exists_fibrantModel.{u} n).choose_spec.choose_spec
      have hs := (surjective_precomp_iff_of_levelwise _ w kG hR.kanComplex_obj
        (isWeakEquivalence_cobar_unit G)).1 (h 0)
      have h₀ := splits_postcomp_of_fibrantModel (𝟙 _) hR hi₀ hR₀ (fun χ => ?_) hi ψ
      · rwa [coherentNat.postcomp_id] at h₀
      rw [coherentNat.postcomp_id]
      obtain ⟨c, hc⟩ := hs (SSet.π₀.mk χ)
      obtain ⟨θ, rfl⟩ := c.mk_surjective
      exact ⟨θ, (SSet.mapπ₀_mk _ _).symm.trans hc⟩

end MonadTests

open Simplicial MonoidalCategory Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

variable {n : ℕ}

/-- A local fibration: a right fibration whose fibres at the vertex of the first index are
complete fold Segal spaces and condensation complete. -/
structure IsLocalFibration {E B : MultiSimplicialSpace.{u} (n + 1)} (p : E ⟶ B) : Prop where
  isRightFibration : IsRightFibration p
  isCompleteNFoldSegal_fibre (z : (B.obj (op fun _ => ⦋0⦌)) _⦋0⦌) :
    IsCompleteNFoldSegal (n := n) ((pullback p (constSection z)).slice.obj (op ⦋0⦌))
  isCondensationComplete_fibre (z : (B.obj (op fun _ => ⦋0⦌)) _⦋0⦌) :
    IsCondensationComplete (n := n) ((pullback p (constSection z)).slice.obj (op ⦋0⦌))

/-- A section from the point is constant. -/
theorem exists_eq_constSection {T : MultiSimplicialSpace.{u} n} (t : pointDiagram n ⟶ T) :
    ∃ z, t = constSection z := by
  refine ⟨SSet.yonedaEquiv (t.app (op fun _ => ⦋0⦌)), NatTrans.ext (funext fun c => ?_)⟩
  refine SSet.yonedaEquiv.injective ?_
  refine Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm
  exact (congrArg SSet.yonedaEquiv ((t.naturality (toZero c.unop).op).symm.trans rfl)).symm.trans
    (SSet.yonedaEquiv_comp _ _) |>.trans rfl

/-- The vertex of two retraction triangles is a monomorphism: they collapse onto it. -/
theorem mono_completenessVertex (i : Fin n) (k : Fin n → SimplexCategory) :
    Mono (completenessVertex.{u} i k) := by
  let F := sliceFunctor i (zeroAfter i k)
  let c (a : SimplexCategory) : corepresented.{u} (op (F.obj a)) ⟶ corepresented (op (F.obj ⦋0⦌)) :=
    corepresented.map (F.map (SimplexCategory.const a ⦋0⦌ 0)).op
  have hc : ∀ {a b : SimplexCategory} (f : a ⟶ b),
      corepresented.map.{u} (F.map f).op ≫ c b = c a := fun f => by
    simp only [c]
    rw [← corepresented.map_comp, ← op_comp, ← Functor.map_comp]
    rfl
  let r := pushout.desc (f := corepresented.map.{u} (F.map (SimplexCategory.δ (1 : Fin 3))).op)
    (g := corepresented.map.{u} (F.map (SimplexCategory.σ (0 : Fin 1))).op)
    (c ⦋2⦌) (c ⦋0⦌) ((hc _).trans (hc _).symm)
  have hr : ∀ {a : SimplexCategory} (f : a ⟶ ⦋2⦌), (corepresented.map.{u} (F.map f).op ≫
      pushout.inl _ _) ≫ r = c a := fun f =>
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pushout.inl_desc _ _ _)).trans (hc f))
  have : IsSplitMono (completenessVertex.{u} i k) := .mk'
    ⟨pushout.desc r r ((hr _).trans (hr _).symm), by
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (pushout.inl_desc _ _ _)).trans (hr _)))).trans ((hc _).trans ?_))
      simp only [c]
      rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _,
        CategoryTheory.Functor.map_id, op_id]
      exact corepresented.map_id _⟩
  infer_instance

/-- The maps of discrete spaces testing the Segal and completeness conditions. -/
noncomputable abbrev segalTest (t : SegalShapeIndex n) :=
  Functor.whiskerRight (segalShape.{u} t).hom discrete

/-- The Segal tests are monomorphisms. -/
theorem mono_segalTest_app (t : SegalShapeIndex n) (d) : Mono ((segalTest.{u} t).app d) := by
  have : Mono (segalShape.{u} t).hom := by
    rcases t with ⟨i, k, m, j⟩ | ⟨i, k, l⟩ | ⟨i, k⟩
    · exact inferInstanceAs (Mono (spineShape i k m j).ι)
    · exact inferInstanceAs (Mono (constancyShape i k l).ι)
    · exact mono_completenessVertex i k
  exact (NatTrans.mono_iff_mono_app _).2 fun q => (mono_iff_injective _).2 fun a b h =>
    (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 this d) h

/-- An injectively fibrant space is a complete n-fold Segal space exactly when it inverts the
Segal tests. -/
theorem isCompleteNFoldSegal_iff_precomp_segalTest {F : NUpleSimplicialSpace.{u} n}
    (hF : IsInjectivelyFibrant F) : IsCompleteNFoldSegal F ↔
      ∀ t, Canon.IsWeakEquivalence (mapSpace.precomp (segalTest t) F) := by
  have kF : ∀ d, SSet.KanComplex (F.obj d) := hF.kanComplex_obj
  have hH := hasFibrantRestrictions_coherentRan kF
  refine (isCompleteNFoldSegal_iff_of_isWeakEquivalence (cobar.unit F)
    (fun _ => cobar.isWeakEquivalence_unit_app F _) (fun _ => kF _)
    (fun _ => hH.kanComplex _)).trans
      ((isCompleteNFoldSegal_iff_segalShape hH).trans (forall_congr' fun t => ?_))
  rw [Bridge.isWeakEquivalence_iff, ← isWeakEquivalence_coherentNat_precomp_iff _ hF]
  refine ((MorphismProperty.monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff
    (Arrow.isoMk (f := Arrow.mk (shapeSpace.res (segalShape.{u} t).hom (coherentRan (𝟭 _) F)))
      (g := Arrow.mk (coherentNat.res (segalShape.{u} t).hom F))
      (shapeSpaceResolutionIso _ F) (shapeSpaceResolutionIso _ F)
      (res_comp_shapeSpaceResolutionIso _).symm)).trans
    ⟨fun h => isWeakEquivalence_of_rlp_monomorphisms h, fun h => ?_⟩
  have := mono_segalTest_app.{u} t
  have := coherentNat.fibration_precomp_of_mono (segalTest t) kF
  have := Bridge.kanComplex_coherentNat ((segalShape.{u} t).left ⋙ discrete) kF
  exact ((Bridge.isWeakEquivalence_iff _).2 h).rlp_of_fibration

/-- Multiplying with the point does not change which maps are inverted. -/
theorem isWeakEquivalence_precomp_of_isInvertedByComplete {A A' F : NUpleSimplicialSpace.{u} n}
    {f : A ⟶ A'} (hf : IsInvertedByComplete f) (hF : IsInjectivelyFibrant F)
    (hFc : IsCompleteNFoldSegal F) (cF : IsCondensationComplete F) :
    Canon.IsWeakEquivalence (mapSpace.precomp f F) := by
  have h := (Bridge.isWeakEquivalence_iff _).2 ((isWeakEquivalence_coherentNat_precomp_iff _ hF).1
    (hf (pointDiagram n) F
      (Bridge.isCompleteNFoldSegal_of_canon (isCompleteNFoldSegalSpace_pointDiagram n)) hFc cF))
  let e : ∀ X : MultiSimplicialSpace.{u} n, pointDiagram n ⊗ X ≅ X := fun X =>
    { hom := CartesianMonoidalCategory.snd _ _
      inv := CartesianMonoidalCategory.lift ((isTerminalPointDiagram n).from _) (𝟙 _)
      hom_inv_id := CartesianMonoidalCategory.hom_ext _ _
        ((isTerminalPointDiagram n).hom_ext _ _) (by simp) }
  have he : ∀ X, IsIso (mapSpace.precomp (e X).hom F) := fun X =>
    ⟨mapSpace.precomp (e X).inv F, by rw [← mapSpace.precomp_comp, Iso.inv_hom_id,
      mapSpace.precomp_id], by rw [← mapSpace.precomp_comp, Iso.hom_inv_id,
      mapSpace.precomp_id]⟩
  have := he A
  have := he A'
  have e₁ : mapSpace.precomp f F ≫ mapSpace.precomp (e A).hom F =
      mapSpace.precomp (e A').hom F ≫ mapSpace.precomp (pointDiagram n ◁ f) F := by
    rw [← mapSpace.precomp_comp, ← mapSpace.precomp_comp]
    congr 1
  refine (IsWeakEquivalence.comp_iff_left
    (g := mapSpace.precomp (e A).hom F) (.of_isIso _)).1 ?_
  rw [e₁]
  exact (IsWeakEquivalence.of_isIso _).comp h

/-- **Replacement by local fibrations.** Given the restriction equivalences below `n`, every map
to an injectively fibrant base factors through a local fibration by a monomorphism along which
restriction into every local fibration is trivial. -/
theorem exists_replacement (hU : ∀ m, m < n → RestrictionEquivalence.{u} m)
    {B X : MultiSimplicialSpace.{u} (n + 1)} (hB : IsInjectivelyFibrant B) (b : X ⟶ B) :
    ∃ (Z : MultiSimplicialSpace.{u} (n + 1)) (η : X ⟶ Z) (q : Z ⟶ B) (w : η ≫ q = b), Mono η ∧
      IsLocalFibration q ∧
      ∀ {E : MultiSimplicialSpace.{u} (n + 1)} (p : E ⟶ B), IsLocalFibration p →
        (MorphismProperty.monomorphisms SSet.{u}).rlp (restrictOver p η w) := by
  let g : ULift.{u} (SegalShapeIndex n ⊕ Fin n) → Arrow (NUpleSimplicialSpace.{u} n) :=
    fun s => Sum.elim (fun t => Arrow.mk (segalTest t)) (monadTest n) s.down
  have : ∀ s, Mono (g s).hom := by
    rintro ⟨t | j⟩
    · have := mono_segalTest_app.{u} t
      exact NatTrans.mono_of_mono_app (segalTest t)
    · exact (isSuspendedMonadInclusion_monadTest j).mono
  have hfib : ∀ {E : MultiSimplicialSpace.{u} (n + 1)} {p : E ⟶ B}, IsInjectiveFibration p →
      ∀ t, IsInjectivelyFibrant ((vertexSlice n).obj (pullback p t)) := fun hp t =>
    ((hp.of_isPullback (IsPullback.of_hasPullback _ t)).isInjectivelyFibrant
      isInjectivelyFibrant_pointDiagram).of_adjunction (innerConstAdjunction n)
  obtain ⟨Z, η, q, w, hη, hq, hqt, hres⟩ :=
    exists_replacement_of_tests (fun s => (g s).hom) hB b
  refine ⟨Z, η, q, w, hη, ⟨hq, fun z => ?_, fun z => ?_⟩, fun p hp => hres p hp.1 fun s t => ?_⟩
  · exact (isCompleteNFoldSegal_iff_precomp_segalTest (hfib hq.1 _)).2
      fun t => hqt ⟨.inl t⟩ (constSection z)
  · refine isCondensationComplete_of_monadTest
      ((isCompleteNFoldSegal_iff_precomp_segalTest (hfib hq.1 _)).2
        fun t => hqt ⟨.inl t⟩ (constSection z)) fun j => ?_
    exact ((isWeakEquivalence_coherentNat_precomp_iff _ (hfib hq.1 _)).2
      ((Bridge.isWeakEquivalence_iff _).1 (hqt ⟨.inr j⟩ (constSection z)))).bijective_mapπ₀.2
  · obtain ⟨z, rfl⟩ := exists_eq_constSection t
    obtain ⟨t | j⟩ := s
    · exact (isCompleteNFoldSegal_iff_precomp_segalTest (hfib hp.1.1 _)).1 (hp.2 z) t
    · exact isWeakEquivalence_precomp_of_isInvertedByComplete
        (isInvertedByComplete_of_isSuspendedMonadInclusion
          (isSuspendedMonadInclusion_monadTest j) hU) (hfib hp.1.1 _) (hp.2 z) (hp.3 z)

end HigherFusion.Condensation
