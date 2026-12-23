/-
The half-braidings of an action on readings in terms of the interchange of lifted loops.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.Chains.ActionCrossing
import Canon.HigherFusion.GappedBoundary.Proofs.Chains.WitnessTrivial
import Canon.Lemmas.HigherFusion.GappedBoundary.ReadingFactor
import Canon.HigherFusion.GappedBoundary.Proofs.Chains.ChainSegal
import Canon.Lemmas.HigherFusion.GappedBoundary.Chains.ChainFunctors

/-!
# Interchange on readings

Let an action be composition on readings of a fold Segal space with two legs and a composite.  On
any family of its objects, in the homotopy bicategory of cells, the half-braiding of the action at
a lifted loop is the interchange of the loop.

* `HigherFusion.markedTransfer`: from endomorphisms of a mark to any reading.
* `HigherFusion.exists_crossingData_of_reading`: the half-braiding and the interchange.
-/

universe u v w v' w' w₀ w₁ w₂ w₃ v₀ v₁ v₂ v₃ u₀ u₁ u₂ u₃

open CategoryTheory MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace
open FusionFieldTheory.Dualizable CobordismLow.DimensionTwo.DualPart
open Functor.LaxMonoidal

noncomputable section

namespace HigherFusion

section Transfer

variable {n : ℕ} {V : NUpleSimplicialSpace.{u} (n + 2)} (hV : IsCompleteNFoldSegal V) {q : V.Obj}
  (m : MarkedBicat (isMarked_cells hV)) (hm : m.mark = objMark V q)
  {B : Type w'} [Category.{v'} B] [MonoidalCategory B] (R : EndReading V q B)

/-- The endomorphisms of a mark, carried to another reading. -/
def markedTransfer : (EndMonoidal m)ᴹᵒᵖ ⥤ B :=
  haveI := markedReading_realize_isEquivalence hV q m hm
  EndReading.functor (markedReading hV q m hm) R

/-- The transfer is monoidal. -/
instance markedTransferMonoidal : (markedTransfer hV m hm R).Monoidal :=
  haveI := markedReading_realize_isEquivalence hV q m hm
  EndReading.functorMonoidal (markedReading hV q m hm) R (isSegalChains q hV)

/-- The transfer carries the reading to the other. -/
theorem isReadingFactor_markedTransfer :
    IsReadingFactor (markedReading hV q m hm) R (markedTransfer hV m hm R) := by
  have := markedReading_realize_isEquivalence hV q m hm
  exact ⟨_, EndReading.isReadingMap_functor _ _ (isSegalChains q hV)⟩

/-- Transport along an equality of marks carries one reading to the other. -/
theorem isReadingFactor_eqEnd {m' : MarkedBicat (isMarked_cells hV)} (e : m = m')
    (hm' : m'.mark = objMark V q) :
    IsReadingFactor (markedReading hV q m hm) (markedReading hV q m' hm') (eqEnd e) := by
  subst e
  exact IsReadingFactor.id _

end Transfer

section Induced

variable {K₀ : Type u₀} [Bicategory.{w₀, v₀} K₀] {S : Type w} (o : S → K₀)
  {K₁ : Type u₁} [Bicategory.{w₁, v₁} K₁] (M : Pseudofunctor K₀ K₁)
  (s : Bicategory.InducedBicategory K₀ o)

/-- The endomorphisms of an object of an induced bicategory, as those of its image. -/
def forgetEnd : (EndMonoidal s)ᴹᵒᵖ ⥤ (EndMonoidal (o s))ᴹᵒᵖ :=
  mopEndFunctor (Bicategory.InducedBicategory.forget (F := o)).toPseudofunctor s

/-- Forgetting is monoidal. -/
instance : (forgetEnd o s).Monoidal :=
  mopEndFunctorMonoidal (Bicategory.InducedBicategory.forget (F := o)).toPseudofunctor s

variable {K₂ : Type u₂} [Bicategory.{w₂, v₂} K₂] {K₃ : Type u₃} [Bicategory.{w₃, v₃} K₃]

/-- Composition with forgetting, as a pseudofunctor out of the induced bicategory. -/
abbrev overPseudo : Pseudofunctor (Bicategory.InducedBicategory K₀ o) K₁ :=
  (Bicategory.InducedBicategory.forget (F := o)).toPseudofunctor.comp M

/-- Composition with forgetting keeps the comparison of identities. -/
theorem overPseudo_ε :
    (ε (mopEndFunctor (overPseudo o M) s)).unmop = (ε (mopEndFunctor M (o s))).unmop := by
  change (M.mapId (o s)).inv ≫ M.map₂ (𝟙 _) = _
  rw [PrelaxFunctor.map₂_id, Category.comp_id]
  rfl

/-- Composition with forgetting keeps the comparison of composites. -/
theorem overPseudo_μ (f g : (EndMonoidal s)ᴹᵒᵖ) :
    (μ (mopEndFunctor (overPseudo o M) s) f g).unmop =
      (μ (mopEndFunctor M (o s)) ((forgetEnd o s).obj f) ((forgetEnd o s).obj g)).unmop := by
  change (M.mapComp g.unmop.hom f.unmop.hom).inv ≫ M.map₂ (𝟙 _) = _
  rw [PrelaxFunctor.map₂_id, Category.comp_id]
  rfl

/-- **The half-braiding of an action at a loop over a family is its interchange.** -/
theorem exists_crossingData_induced {G : Pseudofunctor K₀ K₂} {H : Pseudofunctor K₀ K₃} {r : K₂}
    {b : ∀ t, (overPseudo o G).obj t ⟶ r} {ℓ : r ⟶ r}
    (hb : Lift.IsJointlyFullyFaithful (overPseudo o M) (overPseudo o G) b)
    (e : (overPseudo o G).obj s = r) (hbs : b s = eqToHom e)
    {t : Bicategory.InducedBicategory K₀ o}
    (hss : Lift.IsSurjectiveOnTrivialised (overPseudo o G) b (overPseudo o H) s s)
    (hst : Lift.IsSurjectiveOnTrivialised (overPseudo o G) b (overPseudo o H) s t)
    {a a' : K₃} (ea : (overPseudo o H).obj s = a) (eb : (overPseudo o H).obj t = a')
    {B : Type w'} [Category.{v'} B] [MonoidalCategory B]
    {N : (EndMonoidal a)ᴹᵒᵖ × B ⥤ (EndMonoidal a)ᴹᵒᵖ} [N.Monoidal]
    {P : (EndMonoidal (M.obj (o s)))ᴹᵒᵖ ⥤ (EndMonoidal a)ᴹᵒᵖ} [P.Monoidal]
    {Q : (EndMonoidal (G.obj (o s)))ᴹᵒᵖ ⥤ B} [Q.Monoidal] (ea₀ : H.obj (o s) = a)
    (θ : (mopEndFunctor M (o s) ⋙ P).prod' (mopEndFunctor G (o s) ⋙ Q) ⋙ N ≅
      mopEndFunctor H (o s) ⋙ eqEnd ea₀) (hθ : NatTrans.IsMonoidal θ.hom)
    (i : ∀ φ : (EndMonoidal a)ᴹᵒᵖ, N.obj (φ, 𝟙_ B) ≅ φ)
    (hi : ∀ {φ ψ : (EndMonoidal a)ᴹᵒᵖ} (f : φ ⟶ ψ),
      actionMapLeft N f ≫ (i ψ).hom = (i φ).hom ≫ f)
    (l : Lift.Loop (overPseudo o M) (overPseudo o G) b ℓ s)
    (m : Lift.Loop (overPseudo o M) (overPseudo o G) b ℓ t) {z : B}
    (u : Q.obj (MonoidalOpposite.mop (G.map l.hom.hom : EndMonoidal (G.obj (o s)))) ≅ z) :
    HasInterchange N i (loopImage (overPseudo o H) ea l.hom) (loopImage (overPseudo o H) eb m.hom)
      z := by
  let P' : (EndMonoidal ((overPseudo o M).obj s))ᴹᵒᵖ ⥤ (EndMonoidal a)ᴹᵒᵖ := P
  let Q' : (EndMonoidal ((overPseudo o G).obj s))ᴹᵒᵖ ⥤ B := Q
  let : P'.Monoidal := ‹P.Monoidal›
  let : Q'.Monoidal := ‹Q.Monoidal›
  let I := forgetEnd o s
  let θ' : (mopEndFunctor (overPseudo o M) s ⋙ P').prod'
      (mopEndFunctor (overPseudo o G) s ⋙ Q') ⋙ N ≅
        mopEndFunctor (overPseudo o H) s ⋙ eqEnd ea :=
    NatIso.ofComponents (fun g => θ.app (I.obj g)) fun f => θ.hom.naturality (I.map f)
  have : NatTrans.IsMonoidal θ'.hom := by
    refine ⟨?_, fun f g => ?_⟩
    · refine Eq.trans (congrArg (fun t => (ε N ≫ N.map t) ≫ θ'.hom.app _) ?_)
        ((NatTrans.IsMonoidal.unit (τ := θ.hom)).trans
          (congrArg (fun t => ε (eqEnd ea) ≫ (eqEnd ea).map t)
            (MonoidalOpposite.hom_ext (overPseudo_ε o H s)).symm))
      refine Prod.ext ?_ ?_
      · rw [Functor.prod'_ε_fst, Functor.prod'_ε_fst]
        exact congrArg (fun t => ε P ≫ P.map t) (MonoidalOpposite.hom_ext (overPseudo_ε o M s))
      · rw [Functor.prod'_ε_snd, Functor.prod'_ε_snd]
        exact congrArg (fun t => ε Q ≫ Q.map t) (MonoidalOpposite.hom_ext (overPseudo_ε o G s))
    · refine Eq.trans (congrArg (fun t => (μ N _ _ ≫ N.map t) ≫ θ'.hom.app _) ?_)
        ((NatTrans.IsMonoidal.tensor (τ := θ.hom) (I.obj f) (I.obj g)).trans
          (congrArg (fun t => _ ≫ μ (eqEnd ea) _ _ ≫ (eqEnd ea).map t)
            (MonoidalOpposite.hom_ext (overPseudo_μ o H s f g)).symm))
      refine Prod.ext ?_ ?_
      · rw [Functor.prod'_μ_fst, Functor.prod'_μ_fst]
        exact congrArg (fun t => μ P _ _ ≫ P.map t)
          (MonoidalOpposite.hom_ext (overPseudo_μ o M s f g))
      · rw [Functor.prod'_μ_snd, Functor.prod'_μ_snd]
        exact congrArg (fun t => μ Q _ _ ≫ Q.map t)
          (MonoidalOpposite.hom_ext (overPseudo_μ o G s f g))
  exact exists_crossingData (overPseudo o H) hb e hbs hss hst ea eb θ' i hi l m u

end Induced

section Reading

variable {n : ℕ} {W V V' : NUpleSimplicialSpace.{u} (n + 2)} {α γ : W ⟶ V} {β : W ⟶ V'}
  (hW : IsCompleteNFoldSegal W) (hV : IsCompleteNFoldSegal V) (hV' : IsCompleteNFoldSegal V')

/-- **On readings, the half-braiding of an action at a lifted loop is its interchange.** -/
theorem exists_crossingData_of_reading {S : Type u} (o : S → MarkedBicat (isMarked_cells hW))
    {r : MarkedBicat (isMarked_cells hV')}
    (e : ∀ t, (markedMap β hW hV').obj (o t) = r)
    (hb : Lift.IsJointlyFullyFaithful (overPseudo o (markedMap α hW hV).pseudofunctor)
      (overPseudo o (markedMap β hW hV').pseudofunctor) fun t => eqToHom (e t))
    (hγ : ∀ t t', Lift.IsSurjectiveOnTrivialised (overPseudo o (markedMap β hW hV').pseudofunctor)
      (fun t => eqToHom (e t)) (overPseudo o (markedMap γ hW hV).pseudofunctor) t t')
    (s t : Bicategory.InducedBicategory (MarkedBicat (isMarked_cells hW)) o) {w₀ : W.Obj}
    (hs : (o s).mark = objMark W w₀) {f : V.Obj} {q : V'.Obj} (hα : objMap α w₀ = f)
    (hβ : objMap β w₀ = q) (hγ₀ : objMap γ w₀ = f)
    (e₁ : (markedMap α hW hV).obj (o s) = pt hV f)
    (e₃ : (markedMap γ hW hV).obj (o s) = pt hV f)
    {a' : MarkedBicat (isMarked_cells hV)} (eb : (markedMap γ hW hV).obj (o t) = a')
    {B : Type w'} [Category.{v'} B] [MonoidalCategory B] (R : EndReading V' q B)
    {N : (EndMonoidal (pt hV f))ᴹᵒᵖ × B ⥤ (EndMonoidal (pt hV f))ᴹᵒᵖ} [N.Monoidal]
    (hN : IsReadingFactor
      (((markedReading hV f (pt hV f) rfl).pull α hα).prod (R.pull β hβ))
      ((markedReading hV f (pt hV f) rfl).pull γ hγ₀) N)
    (i : ∀ φ : (EndMonoidal (pt hV f))ᴹᵒᵖ, N.obj (φ, 𝟙_ B) ≅ φ)
    (hi : ∀ {φ ψ : (EndMonoidal (pt hV f))ᴹᵒᵖ} (g : φ ⟶ ψ),
      actionMapLeft N g ≫ (i ψ).hom = (i φ).hom ≫ g)
    {ℓ : r ⟶ r}
    (l : Lift.Loop (overPseudo o (markedMap α hW hV).pseudofunctor)
      (overPseudo o (markedMap β hW hV').pseudofunctor) (fun t => eqToHom (e t)) ℓ s)
    (m : Lift.Loop (overPseudo o (markedMap α hW hV).pseudofunctor)
      (overPseudo o (markedMap β hW hV').pseudofunctor) (fun t => eqToHom (e t)) ℓ t) {z : B}
    (u : (markedTransfer hV' ((markedMap β hW hV').obj (o s)) (markedMap_mark β hβ hW hV' hs) R).obj
      (MonoidalOpposite.mop ((markedMap β hW hV').mapHom l.hom.hom : EndMonoidal _)) ≅ z) :
    HasInterchange N i (loopImage (overPseudo o (markedMap γ hW hV).pseudofunctor) e₃ l.hom)
      (loopImage (overPseudo o (markedMap γ hW hV).pseudofunctor) eb m.hom) z := by
  let R₀ := markedReading hW w₀ (o s) hs
  have : R₀.realize.IsEquivalence := markedReading_realize_isEquivalence hW w₀ (o s) hs
  let E := markedReading hV f (pt hV f) rfl
  have h₁ : IsReadingFactor R₀ (E.pull α hα) (markedMapFunctor α hW hV (o s) ⋙ eqEnd e₁) :=
    IsReadingFactor.comp ⟨_, isReadingMap_markedMap α hα hW hV (o s) hs⟩
      ((isReadingFactor_eqEnd hV _ (markedMap_mark α hα hW hV hs) e₁ rfl).pull α hα)
  have h₂ : IsReadingFactor R₀ (R.pull β hβ) (markedMapFunctor β hW hV' (o s) ⋙
      markedTransfer hV' _ (markedMap_mark β hβ hW hV' hs) R) :=
    IsReadingFactor.comp ⟨_, isReadingMap_markedMap β hβ hW hV' (o s) hs⟩
      ((isReadingFactor_markedTransfer hV' _ (markedMap_mark β hβ hW hV' hs) R).pull β hβ)
  have h₃ : IsReadingFactor R₀ (E.pull γ hγ₀) (markedMapFunctor γ hW hV (o s) ⋙ eqEnd e₃) :=
    IsReadingFactor.comp ⟨_, isReadingMap_markedMap γ hγ₀ hW hV (o s) hs⟩
      ((isReadingFactor_eqEnd hV _ (markedMap_mark γ hγ₀ hW hV hs) e₃ rfl).pull γ hγ₀)
  obtain ⟨θ, hθ⟩ := IsReadingFactor.exists_iso (isSegalChains w₀ hW) ((h₁.prod' h₂).comp hN) h₃
  let : (markedTransfer hV' ((markedMap β hW hV').pseudofunctor.obj (o s))
      (markedMap_mark β hβ hW hV' hs) R).Monoidal := markedTransferMonoidal _ _ _ _
  exact exists_crossingData_induced o (markedMap α hW hV).pseudofunctor s
    (G := (markedMap β hW hV').pseudofunctor) (H := (markedMap γ hW hV).pseudofunctor)
    hb (e s) rfl (hγ s s) (hγ s t) e₃ eb
    (P := eqEnd (show (markedMap α hW hV).pseudofunctor.obj (o s) = pt hV f from e₁))
    (Q := markedTransfer hV' ((markedMap β hW hV').pseudofunctor.obj (o s))
      (markedMap_mark β hβ hW hV' hs) R) e₃ θ hθ i hi l m u

end Reading

end HigherFusion
