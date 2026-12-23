/-
The classes of induced bimodule functors are whiskerings.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Converse.ArrowClasses
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.WhiskerFactor
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.PairComparison

/-!
# Induced bimodule functors as whiskerings

In a presentation a composite `N` of `M₁` and `M` gives a factorisation of the 1-morphism of `N`
through that of `M₁`, along which the class of an endomorphism of `M₁` whiskers to that of the
endomorphism of `N` induced by it and the identity of `M`.

* `HigherFusion.exists_iso_twoClass_induced`: the factorisation.
* `HigherFusion.hasWhiskerFactor_induced`: induced endomorphisms have a whiskering factor.
-/

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace TensorCat
open FusionFieldTheory (threeFunctor isEquivalence_threeFunctor)
open CobordismLow.DimensionTwo.DualPart BraidedDualizability.Reading
open scoped Bicategory

noncomputable section

namespace HigherFusion

section Reading

variable {L : Type*} [Bicategory L] {x y z : L} {K₁ K₂ K₃ : Type*} [Category K₁] [Category K₂]
  [Category K₃] (H₁ : K₁ ⥤ (x ⟶ y)) (H₂ : K₂ ⥤ (y ⟶ z)) (H₃ : K₃ ⥤ (x ⟶ z)) {p₀ p : K₁}
  {q₀ q : K₂} {d₀ d : K₃} (a : p₀ ≅ p) (b : q₀ ≅ q) (e : d₀ ≅ d)
  (w : H₃.obj d₀ ≅ H₁.obj p₀ ≫ H₂.obj q₀)

/-- The identification of a composite read at a witness, moved to named sides. -/
def namedSidesIso : H₁.obj p ≫ H₂.obj q ≅ H₃.obj d :=
  Bicategory.whiskerRightIso (H₁.mapIso a).symm _ ≪≫
    Bicategory.whiskerLeftIso _ (H₂.mapIso b).symm ≪≫ w.symm ≪≫ H₃.mapIso e

/-- A natural endomorphism with trivial second side reads as a whiskering. -/
theorem map_eq_conj_of_natural {m₁ : p₀ ⟶ p₀} {m₂ : q₀ ⟶ q₀} {m₃ : d₀ ⟶ d₀}
    (h : H₃.map m₃ ≫ w.hom = w.hom ≫ H₁.map m₁ ▷ _ ≫ _ ◁ H₂.map m₂) {f : p ⟶ p} {F : d ⟶ d}
    (h₁ : m₁ ≫ a.hom = a.hom ≫ f) (h₂ : m₂ ≫ b.hom = b.hom ≫ 𝟙 _)
    (h₃ : m₃ ≫ e.hom = e.hom ≫ F) :
    H₃.map F = (namedSidesIso H₁ H₂ H₃ a b e w).inv ≫ H₁.map f ▷ _ ≫
      (namedSidesIso H₁ H₂ H₃ a b e w).hom := by
  rw [Category.comp_id] at h₂
  rw [← Iso.eq_comp_inv, Category.assoc] at h₁
  rw [(cancel_mono b.hom).1 (h₂.trans (Category.id_comp _).symm), h₁, ← Iso.eq_comp_inv] at h
  rw [← Iso.inv_comp_eq] at h₃
  rw [← h₃, Functor.map_comp, Functor.map_comp, h]
  simp [namedSidesIso, ← Bicategory.whisker_exchange_assoc]

end Reading

/-- Witnesses of a 3-fold space read as composites, naturally in their endomorphisms. -/
theorem exists_witnessIso {X : NUpleSimplicialSpace.{0} 3} (hX : IsCompleteNFoldSegal X)
    {x y z : X.Obj} (t : (X.compSpace x y z).Obj) :
    ∃ w : (markedHom (n := 1) hX x z).obj (hoCat.mk (objMap (X.compComposite x y z) t)) ≅
        (markedHom (n := 1) hX x y).obj (hoCat.mk (objMap (X.compFirst x y z) t)) ≫
          (markedHom (n := 1) hX y z).obj (hoCat.mk (objMap (X.compSecond x y z) t)),
      ∀ u : ((X.compSpace x y z).homSpace t t).Obj,
        (markedHom (n := 1) hX x z).map
              (hoCat.homMk (objMap (homSpaceMap (X.compComposite x y z) t t) u)) ≫ w.hom =
          w.hom ≫ (markedHom (n := 1) hX x y).map
              (hoCat.homMk (objMap (homSpaceMap (X.compFirst x y z) t t) u)) ▷ _ ≫
            _ ◁ (markedHom (n := 1) hX y z).map
              (hoCat.homMk (objMap (homSpaceMap (X.compSecond x y z) t t) u)) :=
  ⟨witnessCompIso (n := 1) hX t, fun u => witnessCompIso_natural (n := 1) hX u⟩

/-- An endomorphism of a witness whose second side is an identity reads as a whiskering. -/
theorem exists_iso_of_witness {X : NUpleSimplicialSpace.{0} 3}
    (hX : IsCompleteNFoldSegal X) {x y z : X.Obj} (t : (X.compSpace x y z).Obj)
    {p : (X.homSpace x y).Obj} {q : (X.homSpace y z).Obj} {d : (X.homSpace x z).Obj}
    (a : hoCat.mk (objMap (X.compFirst x y z) t) ≅ hoCat.mk p)
    (b : hoCat.mk (objMap (X.compSecond x y z) t) ≅ hoCat.mk q)
    (e : hoCat.mk (objMap (X.compComposite x y z) t) ≅ hoCat.mk d) :
    ∃ φ : (markedHom (n := 1) hX x y).obj (hoCat.mk p) ≫
        (markedHom (n := 1) hX y z).obj (hoCat.mk q) ≅ (markedHom (n := 1) hX x z).obj (hoCat.mk d),
      ∀ (u : ((X.compSpace x y z).homSpace t t).Obj) (f : hoCat.mk p ⟶ hoCat.mk p)
        (F : hoCat.mk d ⟶ hoCat.mk d),
        hoCat.homMk (objMap (homSpaceMap (X.compFirst x y z) t t) u) ≫ a.hom = a.hom ≫ f →
        hoCat.homMk (objMap (homSpaceMap (X.compSecond x y z) t t) u) ≫ b.hom = b.hom ≫ 𝟙 _ →
        hoCat.homMk (objMap (homSpaceMap (X.compComposite x y z) t t) u) ≫ e.hom = e.hom ≫ F →
        (markedHom (n := 1) hX x z).map F =
          φ.inv ≫ (markedHom (n := 1) hX x y).map f ▷ _ ≫ φ.hom :=
  (exists_witnessIso hX t).elim fun w hw =>
    ⟨namedSidesIso _ _ _ a b e w, fun u _ _ h₁ h₂ h₃ =>
      map_eq_conj_of_natural _ _ _ a b e w (hw u) h₁ h₂ h₃⟩

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation ℂ A)
  {B C D : FinTensorCat.{0, 0, 1} ℂ} {M₁ : FinBimodCat ℂ B C} {M : FinBimodCat ℂ C D}
  {N : FinBimodCat ℂ B D}

/-- **Classes of induced functors are whiskerings.** -/
theorem exists_iso_twoClass_induced (c : FinBimodCat.Composite M₁ M N) :
    ∃ φ : (markedHom (n := 1) P.complete (P.obj B) (P.obj C)).obj (hoCat.mk (P.one M₁)) ≫
        (markedHom (n := 1) P.complete (P.obj C) (P.obj D)).obj (hoCat.mk (P.one M)) ≅
        (markedHom (n := 1) P.complete (P.obj B) (P.obj D)).obj (hoCat.mk (P.one N)),
      ∀ (f : M₁ ⟶ M₁) (F : N ⟶ N), c.IsInduced c f (𝟙 M) F →
        (markedHom (n := 1) P.complete (P.obj B) (P.obj D)).map
            (hoCat.homMk (P.two F) : hoCat.mk (P.one N) ⟶ hoCat.mk (P.one N)) =
          φ.inv ≫ (markedHom (n := 1) P.complete (P.obj B) (P.obj C)).map
            (hoCat.homMk (P.two f) : hoCat.mk (P.one M₁) ⟶ hoCat.mk (P.one M₁)) ▷ _ ≫ φ.hom := by
  refine (P.composition B C D).elim fun t ht => ?_
  refine ht.1.elim fun a h => h.elim fun b h => h.elim fun e h => ?_
  let τ : Σ (M : FinBimodCat ℂ B C) (N : FinBimodCat ℂ C D) (P : FinBimodCat ℂ B D),
    FinBimodCat.Composite M N P := ⟨M₁, M, N, c⟩
  have hinv := h.1 τ
  let a' := @asIso _ _ _ _ (hoCat.homMk (a τ))
    (HigherCat.isIso_hoCat_homMk_of_isInvertibleArrow hinv.1)
  let b' := @asIso _ _ _ _ (hoCat.homMk (b τ))
    (HigherCat.isIso_hoCat_homMk_of_isInvertibleArrow hinv.2.1)
  let e' := @asIso _ _ _ _ (hoCat.homMk (e τ))
    (HigherCat.isIso_hoCat_homMk_of_isInvertibleArrow hinv.2.2)
  refine (exists_iso_of_witness P.complete (t τ) a' b' e').imp
    fun φ hφ f F hF => (h.2 (τ := τ) (τ' := τ) ⟨(f, 𝟙 M, F), hF⟩).elim fun u hu =>
      hφ u _ _ (hoCat_homMk_comp_eq_of_isCommutingSquare hu.1)
        ((hoCat_homMk_comp_eq_of_isCommutingSquare hu.2.1).trans (congrArg (_ ≫ ·)
          ((hoCat.homMk_eq_of_isEquivalentObj (P.two_id M)).trans (hoCat.homMk_idHom _))))
        (hoCat_homMk_comp_eq_of_isCommutingSquare hu.2.2)

/-- Whiskerings read through functors equal to the readings of arrows give a whiskering
factor. -/
theorem hasWhiskerFactor_of_eq {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 3)}
    (hX : IsCompleteNFoldSegal X) {x y z : X.Obj} {W : (X.homSpace x z).Obj} {S : Type*}
    [Category S] (G : S ⥤ hoCat ((X.homSpace x z).homSpace W W)) (r : (X.homSpace x y).Obj)
    (π : (X.homSpace y z).Obj)
    {F₁ : hoCat (X.homSpace x y) ⥤ (markedObj (n := n + 1) hX x ⟶ markedObj (n := n + 1) hX y)}
    {F₂ : hoCat (X.homSpace y z) ⥤ (markedObj (n := n + 1) hX y ⟶ markedObj (n := n + 1) hX z)}
    {F₃ : hoCat (X.homSpace x z) ⥤ (markedObj (n := n + 1) hX x ⟶ markedObj (n := n + 1) hX z)}
    (h₁ : F₁ = arrowHom hX x y) (h₂ : F₂ = arrowHom hX y z) (h₃ : F₃ = arrowHom hX x z)
    (φ : F₁.obj (hoCat.mk r) ≫ F₂.obj (hoCat.mk π) ≅ F₃.obj (hoCat.mk W))
    (Λ : S ⥤ hoCat ((X.homSpace x y).homSpace r r)) [Λ.IsEquivalence]
    (h : ∀ s, F₃.map (hoCat.homMk (G.obj s).as) =
      φ.inv ≫ F₁.map (hoCat.homMk (Λ.obj s).as) ▷ _ ≫ φ.hom) :
    HasWhiskerFactor hX G r π := by
  subst h₁ h₂ h₃
  exact ⟨φ, Λ, inferInstance, h⟩

/-- **Induced endomorphisms have a whiskering factor.** -/
theorem hasWhiskerFactor_induced (c : FinBimodCat.Composite M₁ M N) {S : Type*} [Category S]
    (J : S ⥤ (M₁ ⟶ M₁)) [J.IsEquivalence]
    (G : S ⥤ hoCat (twoHom (A.obj (1 : ℕ)) (P.one N) (P.one N)))
    (h : ∀ s, ∃ F : N ⟶ N, c.IsInduced c (J.obj s) (𝟙 M) F ∧
      Nonempty (G.obj s ≅ (threeFunctor P N N).obj F)) :
    HasWhiskerFactor (n := 0) P.complete G (P.one M₁) (P.one M) := by
  refine (exists_iso_twoClass_induced P c).elim fun φ hφ => ?_
  have := isEquivalence_threeFunctor P M₁ M₁
  refine hasWhiskerFactor_of_eq (n := 0) P.complete G (P.one M₁) (P.one M)
    (F₁ := markedHom (n := 1) P.complete _ _) (F₂ := markedHom (n := 1) P.complete _ _)
    (F₃ := markedHom (n := 1) P.complete _ _) rfl rfl rfl φ (J ⋙ threeFunctor P M₁ M₁)
    fun s => (h s).elim fun F hF => hF.2.elim fun i => ?_
  have e : (hoCat.homMk (G.obj s).as : hoCat.mk (P.one N) ⟶ hoCat.mk (P.one N)) =
      hoCat.homMk (P.two F) :=
    hoCat.homMk_eq_of_isEquivalentObj
      (isEquivalentObj_of_hoCat_iso (isCompleteNFoldSegal_homSpace
        (FusionFieldTheory.isCompleteNFoldSegal_oneHom P B D) (P.one N) (P.one N)) i)
  have H := hφ (J.obj s) F hF.1
  exact (congrArg _ e).trans H

end HigherFusion

end
