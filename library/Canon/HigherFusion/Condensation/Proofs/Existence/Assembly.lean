import Canon.HigherCat.InftyNCat
import Canon.HigherFusion.Condensation.Proofs.Existence.TwoSteps
import Canon.HigherFusion.Condensation.Proofs.Invariance
import Canon.HigherFusion.Condensation.Proofs.Locality.CoherentInvariance

/-!
# A condensation complete target exists

Given, for every injectively fibrant and locally condensation complete (∞,n+1)-category, a fully
faithful exhaustive functor after which its monads split, and given that restriction along fully
faithful exhaustive maps is injective into locally condensation complete targets, every locally
condensation complete (∞,n+1)-category has a fully faithful exhaustive functor into a condensation
complete one: two splitting steps suffice.

## Main results

* `HigherFusion.Condensation.exists_condensationComplete_extension`
-/

universe u

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

variable {n : ℕ}

/-- A levelwise weak equivalence followed by a fully faithful exhaustive functor is fully faithful
and exhaustive. -/
theorem isFullyFaithful_condensatesExhaust_comp {C C' B : NUpleSimplicialSpace.{u} (n + 1)}
    (w : C ⟶ C') (g : C' ⟶ B) (hC : IsCompleteNFoldSegal C) (hC' : IsCompleteNFoldSegal C')
    (hB : IsCompleteNFoldSegal B) (hw : ∀ K, IsWeakEquivalence (w.app K)) (hg : IsFullyFaithful g)
    (hg' : CondensatesExhaust g) : IsFullyFaithful (w ≫ g) ∧ CondensatesExhaust (w ≫ g) := by
  have kC : ∀ K, SSet.KanComplex (C.obj K) := fun K => hC.2.1 K.unop
  have kC' : ∀ K, SSet.KanComplex (C'.obj K) := fun K => hC'.2.1 K.unop
  have kB : ∀ K, SSet.KanComplex (B.obj K) := fun K => hB.2.1 K.unop
  refine ⟨fun x x' => ?_, fun z => ?_⟩
  · have hwK : ∀ K, IsWeakEquivalence ((homSpaceMapOfEq w (x := x) (y := x') rfl rfl).app K) :=
      fun K => isWeakEquivalence_homSpaceMapOfEq_app w rfl rfl kC kC' hw K
    have h : IsDwyerKanEquivalence (homSpaceMapOfEq w (x := x) (y := x') rfl rfl) :=
      (isDwyerKanEquivalence_iff_of_levelwise (f' := 𝟙 _)
        (a := homSpaceMapOfEq w (x := x) (y := x') rfl rfl) (b := 𝟙 _)
        ((Category.comp_id _).trans (Category.comp_id _).symm)
        (hC.1.homSpace _ _) (hC'.1.homSpace _ _) (hC'.1.homSpace _ _) (hC'.1.homSpace _ _) hwK
        (fun _ => isWeakEquivalence_id _)
        (kanComplex_homSpace_obj kC _ _) (kanComplex_homSpace_obj kC' _ _)
        (kanComplex_homSpace_obj kC' _ _) (kanComplex_homSpace_obj kC' _ _)).2
        (isDwyerKanEquivalence_of_isIso _)
    rw [homSpaceMap_comp]
    exact IsDwyerKanEquivalence.comp_of_isNFoldSegal (homSpaceMapOfEq_rfl w (x := x) (y := x') ▸ h)
      (hg _ _) (hB.1.homSpace _ _)
  · obtain ⟨y, hy⟩ := hg' z
    obtain ⟨c, hc⟩ := (hw (op (zeroIndex (n + 1)))).bijective_mapπ₀.2 (SSet.π₀.mk y)
    obtain ⟨x, rfl⟩ := c.mk_surjective
    refine ⟨x, condenses_congr hB.1 kB ?_ rfl hy⟩
    exact (SSet.mapπ₀_mk _ _).symm.trans ((congrArg (SSet.mapπ₀ _) hc.symm).trans
      ((congrArg (SSet.mapπ₀ _) (SSet.mapπ₀_mk _ _)).trans (SSet.mapπ₀_mk _ _)))

/-- The inclusion of a walking condensation monad is fully faithful and exhaustive, so restriction
along it into a locally condensation complete target is injective. -/
theorem injective_mapπ₀_precomp_monadι
    (huniq : ∀ {W T D : NUpleSimplicialSpace.{u} (n + 1)} (j : W ⟶ T), IsCompleteNFoldSegal W →
      IsCompleteNFoldSegal T → IsCompleteNFoldSegal D → IsLocallyCondensationComplete D →
      IsFullyFaithful j → CondensatesExhaust j →
      Function.Injective (SSet.mapπ₀ (coherentNat.precomp j D)))
    {B R : NUpleSimplicialSpace.{u} (n + 1)} (hB : IsCompleteNFoldSegal B)
    (hB' : IsLocallyCondensationComplete B) (i : condensationPresentation.{u} (n + 1) ⟶ R)
    (hi : IsFreeOn i) :
    Function.Injective (SSet.mapπ₀ (coherentNat.precomp (modelMonadι i) B)) :=
  huniq _ (isCompleteNFoldSegal_fullSub hi.1 _) hi.1 hB hB' (isFullyFaithful_fullSubι _ _)
    fun r => ⟨⟨objMap i (condensationPresentationX (n + 1)), fun v => by
      rw [hom_zeroIndex_ext v (𝟙 _), op_id, R.map_id]
      exact mem_componentsSubcomplex_zero.2 rfl⟩, condenses_X_of_isFreeOn hi r⟩

/-- **Existence from two steps.** A locally condensation complete (∞,n+1)-category has a fully
faithful exhaustive functor into a condensation complete one, when splitting steps exist and
restriction along fully faithful exhaustive maps is injective into locally condensation complete
targets. -/
theorem exists_condensationComplete_extension
    (hstep : ∀ B : NUpleSimplicialSpace.{u} (n + 1), IsCompleteNFoldSegal B →
      Canon.IsInjectivelyFibrant B → IsLocallyCondensationComplete B →
      ∃ (B' : NUpleSimplicialSpace.{u} (n + 1)) (g : B ⟶ B'), IsCompleteNFoldSegal B' ∧
        Canon.IsInjectivelyFibrant B' ∧ IsLocallyCondensationComplete B' ∧ IsFullyFaithful g ∧
        CondensatesExhaust g ∧
        ∀ {R : NUpleSimplicialSpace.{u} (n + 1)} (i : condensationPresentation.{u} (n + 1) ⟶ R),
          IsFreeOn i → ∀ φ : (coherentNat (modelMonad i) B) _⦋0⦌,
            SplitsIn i ((coherentNat.postcomp _ g).app (op ⦋0⦌) φ))
    (huniq : ∀ {W T D : NUpleSimplicialSpace.{u} (n + 1)} (j : W ⟶ T), IsCompleteNFoldSegal W →
      IsCompleteNFoldSegal T → IsCompleteNFoldSegal D → IsLocallyCondensationComplete D →
      IsFullyFaithful j → CondensatesExhaust j →
      Function.Injective (SSet.mapπ₀ (coherentNat.precomp j D)))
    (C : InftyNCat.{u} (n + 1)) (hC : IsLocallyCondensationComplete C.obj) :
    ∃ (K : InftyNCat.{u} (n + 1)) (f : C ⟶ K),
      IsFullyFaithful f.hom ∧ CondensatesExhaust f.hom ∧ IsCondensationComplete K.obj := by
  have hC₀ : IsCompleteNFoldSegal C.obj := C.property
  let B₀ := Canon.InjectiveReplacement.obj C.obj
  let w : C.obj ⟶ B₀ := Canon.InjectiveReplacement.unit C.obj
  have hw : ∀ K, IsWeakEquivalence (w.app K) := fun K => (Bridge.isWeakEquivalence_iff _).1
    (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit C.obj K)
  obtain ⟨hB₀, fB₀⟩ := canon_isCompleteNFoldSegalSpace_replacement hC₀
  have cB₀ : IsCompleteNFoldSegal B₀ := Bridge.isCompleteNFoldSegal_of_canon hB₀
  have lB₀ : IsLocallyCondensationComplete B₀ :=
    (isLocallyCondensationComplete_iff_of_levelwise w hC₀ cB₀ hw).1 hC
  obtain ⟨B₁, g₀, hB₁, fB₁, lB₁, hg₀, hg₀', hsplit₀⟩ := hstep B₀ cB₀ fB₀ lB₀
  obtain ⟨B₂, g₁, hB₂, -, lB₂, hg₁, -, hsplit₁⟩ := hstep B₁ hB₁ fB₁ lB₁
  have hB₁c : IsCondensationComplete B₁ :=
    isCondensationComplete_of_two_steps g₀ g₁ cB₀ hB₁ hB₂ lB₁ hg₀ hg₁ hg₀' hsplit₀ hsplit₁
      fun i hi => injective_mapπ₀_precomp_monadι huniq hB₂ lB₂ i hi
  obtain ⟨hf, hf'⟩ :=
    isFullyFaithful_condensatesExhaust_comp w g₀ hC₀ cB₀ hB₁ hw hg₀ hg₀'
  exact ⟨⟨B₁, hB₁⟩, ObjectProperty.homMk (w ≫ g₀), hf, hf', hB₁c⟩

end HigherFusion.Condensation
