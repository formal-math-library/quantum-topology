/-
Strict regular factors of the endomorphisms of an arrow out of a unit.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.StrictArrowPoint
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.WhiskerConjugate
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.WhiskerFactor
import Canon.HigherFusion.GappedBoundary.TheoremAPrime.Proofs.ArrowValue

/-!
# Strict regular factors

A composite `W = f ≫ π` out of a unit of the fully dualizable part has the whiskerings of the
endomorphisms of `f` as whiskerings of those of a regular module category. In an injectively
fibrant model the two arrows of that factorisation may be taken with constant paths.

* `HigherFusion.FusEmbedding.exists_strictFactor_of_regularFactor`: the factorisation, from
  regular factors of whiskering functors.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace
open BraidedDualizability.Reading CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Dualizable
open TensorCat TensorCat.TCPresentation
open HigherFusion.SplitColimits (readIso₃)
open Canon (IsInjectivelyFibrant)
open scoped Bicategory

noncomputable section

namespace HigherFusion

/-- Reading along the identity is reading. -/
theorem exists_readHom_id_iso {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 3)}
    (hX : IsCompleteNFoldSegal X) (x y : X.Obj) :
    Nonempty (arrowHom hX x y ≅ readHom hX (𝟙 X) x y) :=
  ⟨(Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight
    (eqToIso (hoCat.map_id _).symm ≪≫
      eqToIso (congrArg hoCat.map (homSpaceMap_id (X := X) x y).symm)) _⟩

/-- A conjugate of a conjugate of a whiskering. -/
theorem conj_whiskerRight {B : Type*} [Bicategory B] {a b c : B} {r r₁ : a ⟶ b}
    {k k₁ : b ⟶ c} {u u₁ : a ⟶ c} (er : r ≅ r₁) (ek : k ≅ k₁) (eu : u ≅ u₁) (φ : r ≫ k ≅ u)
    (t : r ⟶ r) :
    eu.inv ≫ (φ.inv ≫ t ▷ k ≫ φ.hom) ≫ eu.hom =
      (eu.symm ≪≫ φ.symm ≪≫ Bicategory.whiskerRightIso er k ≪≫
          Bicategory.whiskerLeftIso r₁ ek).hom ≫ (er.inv ≫ t ≫ er.hom) ▷ k₁ ≫
        (eu.symm ≪≫ φ.symm ≪≫ Bicategory.whiskerRightIso er k ≪≫
          Bicategory.whiskerLeftIso r₁ ek).inv := by
  simp [← Bicategory.whisker_exchange_assoc]

/-- A whiskering factor, read along the identity. -/
theorem HasWhiskerFactor.exists_readHom_conj {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 3)}
    {hX : IsCompleteNFoldSegal X} {x y z : X.Obj} {W : (X.homSpace x z).Obj} {S : Type*}
    [Category S] {G : S ⥤ hoCat ((X.homSpace x z).homSpace W W)} {r : (X.homSpace x y).Obj}
    {k : (X.homSpace y z).Obj} (h : HasWhiskerFactor hX G r k) :
    ∃ (J : (readHom hX (𝟙 X) x z).obj (hoCat.mk W) ≅
        (readHom hX (𝟙 X) x y).obj (hoCat.mk r) ≫
          (readHom hX (𝟙 X) y z).obj (hoCat.mk k))
      (Θ : S ⥤ hoCat ((X.homSpace x y).homSpace r r)), Θ.IsEquivalence ∧
      ∀ e, (readHom hX (𝟙 X) x z).map (hoCat.homMk (G.obj e).as) =
        J.hom ≫ (readHom hX (𝟙 X) x y).map (hoCat.homMk (Θ.obj e).as) ▷ _ ≫ J.inv := by
  obtain ⟨φ, Θ, hΘ, hφ⟩ := h
  obtain ⟨e₁⟩ := exists_readHom_id_iso hX x y
  obtain ⟨e₂⟩ := exists_readHom_id_iso hX y z
  obtain ⟨e₃⟩ := exists_readHom_id_iso hX x z
  refine ⟨(e₃.app (hoCat.mk W)).symm ≪≫ φ.symm ≪≫
    Bicategory.whiskerRightIso (e₁.app (hoCat.mk r)) _ ≪≫
      Bicategory.whiskerLeftIso _ (e₂.app (hoCat.mk k)), Θ, hΘ, fun e => ?_⟩
  refine (NatIso.naturality_1 e₃ (hoCat.homMk (G.obj e).as)).symm.trans ?_
  refine (congrArg (fun t => (e₃.app _).inv ≫ t ≫ (e₃.app _).hom) (hφ e)).trans ?_
  refine (conj_whiskerRight (e₁.app _) (e₂.app _) (e₃.app _) φ _).trans ?_
  exact congrArg (fun t => _ ≫ t ▷ _ ≫ _)
    (NatIso.naturality_1 e₁ (hoCat.homMk (Θ.obj e).as))

namespace FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- The value of an arrow only depends on its class. -/
theorem isArrowValue_of_iso {Φ Ψ : FinTensorCat.{0, 0, 1} ℂ} {M : FinBimodCat ℂ Φ Ψ}
    {a p : (E.part.obj (1 : ℕ)).Obj} {r r' : ((E.part.obj (1 : ℕ)).homSpace a p).Obj}
    (i : hoCat.mk r ≅ hoCat.mk r')
    (h : E.IsArrowValue M (objMap (homSpaceArrow _ _ _)
      (objMap (homSpaceMap (E.partι.app (1 : ℕ)) a p) r))) :
    E.IsArrowValue M (objMap (homSpaceArrow _ _ _)
      (objMap (homSpaceMap (E.partι.app (1 : ℕ)) a p) r')) := by
  obtain ⟨y, hy, hyr⟩ := h
  have hX := E.isPart.1.2 (1 : ℕ)
  have hA := isCompleteNFoldSegal_firstArrows (n := 2) hX
  refine ⟨y, hy, isEquivalentObj_trans_of_isCompleteNFoldSegal hA hyr ?_⟩
  exact isEquivalentObj_of_hoCat_iso hA ((hoCat.map (homSpaceArrow _ _ _)).mapIso
    ((hoCat.map (homSpaceMap (E.partι.app (1 : ℕ)) a p)).mapIso i))

-- The statement at `n := 0` is slow to elaborate against the literal `3`.
set_option maxHeartbeats 800000 in
/-- **Strict regular factor.** In an injectively fibrant part, if whiskering functors on the
endomorphisms of `f` have regular factors, then those endomorphisms whiskered with `π` at a
witness are the whiskerings of the endomorphisms of an arrow with constant paths whose value is a
regular module category. -/
theorem exists_strictFactor_of_regularFactor (fX : IsInjectivelyFibrant (E.part.obj (1 : ℕ)))
    {u z s : (E.part.obj (1 : ℕ)).Obj}
    (τ : ((E.part.obj (1 : ℕ)).compSpace u z s).Obj)
    {f : ((E.part.obj (1 : ℕ)).homSpace u z).Obj} {π : ((E.part.obj (1 : ℕ)).homSpace z s).Obj}
    {W : ((E.part.obj (1 : ℕ)).homSpace u s).Obj}
    (τa : objMap ((E.part.obj (1 : ℕ)).compFirst u z s) τ = f)
    (τb : objMap ((E.part.obj (1 : ℕ)).compSecond u z s) τ = π)
    (τd : objMap ((E.part.obj (1 : ℕ)).compComposite u z s) τ = W)
    (hreg : ∀ (W : ((E.part.obj (1 : ℕ)).homSpace u s).Obj)
      (H : hoCat (((E.part.obj (1 : ℕ)).homSpace u z).homSpace f f) ⥤
        hoCat (((E.part.obj (1 : ℕ)).homSpace u s).homSpace W W)),
      LiftsMonoidally (isCompleteNFoldSegal_homSpace (E.part_complete.2 (1 : ℕ)) u z)
        (isCompleteNFoldSegal_homSpace (E.part_complete.2 (1 : ℕ)) u s) H →
      (∀ {a : hoCat (closedTwo (E.part.map (SegalGamma.unitHom (1 : ℕ))))} (φ : a ⟶ a) {g g'}
        (η θ : g ⟶ g'), IsUnitMultiple φ η θ → IsUnitMultiple φ (H.map η) (H.map θ)) →
      H.IsLeftAdjoint →
      ∃ (Ψ : FinTensorCat.{0, 0, 1} ℂ) (p : (E.part.obj (1 : ℕ)).Obj)
        (r : ((E.part.obj (1 : ℕ)).homSpace u p).Obj)
        (π' : ((E.part.obj (1 : ℕ)).homSpace p s).Obj),
        IsFusionCat Ψ ∧
        E.IsArrowValue (regularFromVect Ψ) (objMap (homSpaceArrow _ _ _)
          (objMap (homSpaceMap (E.partι.app (1 : ℕ)) u p) r)) ∧
        HasWhiskerFactor (n := 0) (E.part_complete.2 (1 : ℕ)) H r π') :
    ∃ (Ψ : FinTensorCat.{0, 0, 1} ℂ) (p : (E.part.obj (1 : ℕ)).Obj)
      (c : ((E.part.obj (1 : ℕ)).curry _⦋1⦌).Obj)
      (hc : ∀ j, cellEnd (E.part.obj (1 : ℕ)) j c =
        objVertex (E.part.obj (1 : ℕ)) (![u, p] j) (op (zeroIndex 2)))
      (c' : ((E.part.obj (1 : ℕ)).curry _⦋1⦌).Obj)
      (hc' : ∀ j, cellEnd (E.part.obj (1 : ℕ)) j c' =
        objVertex (E.part.obj (1 : ℕ)) (![p, s] j) (op (zeroIndex 2)))
      (J : (readHom (E.part_complete.2 (1 : ℕ)) (𝟙 (E.part.obj (1 : ℕ))) u s).obj
          (hoCat.mk W) ≅
        (readHom (E.part_complete.2 (1 : ℕ)) (𝟙 (E.part.obj (1 : ℕ))) u p).obj
            (hoCat.mk (arrowAt c hc)) ≫
          (readHom (E.part_complete.2 (1 : ℕ)) (𝟙 (E.part.obj (1 : ℕ))) p s).obj
            (hoCat.mk (arrowAt c' hc')))
      (Θ : hoCat (((E.part.obj (1 : ℕ)).homSpace u z).homSpace f f) ⥤
        hoCat (((E.part.obj (1 : ℕ)).homSpace u p).homSpace (arrowAt c hc) (arrowAt c hc))),
      IsFusionCat Ψ ∧
      E.IsArrowValue (regularFromVect Ψ) (objMap (homSpaceArrow _ _ _)
        (objMap (homSpaceMap (E.partι.app (1 : ℕ)) u p) (arrowAt c hc))) ∧
      Θ.IsEquivalence ∧
      ∀ e (χ : hoCat.mk f ⟶ hoCat.mk f)
        (χ' : hoCat.mk (arrowAt c hc) ⟶ hoCat.mk (arrowAt c hc)),
        χ = hoCat.homMk e.as → χ' = hoCat.homMk (Θ.obj e).as →
        (readIso₃ (E.part_complete.2 (1 : ℕ)) τ τa τb τd).hom ≫
            (readHom (E.part_complete.2 (1 : ℕ)) (𝟙 (E.part.obj (1 : ℕ))) u z).map χ ▷
                _ ≫
              (readIso₃ (E.part_complete.2 (1 : ℕ)) τ τa τb τd).inv =
          J.hom ≫
            (readHom (E.part_complete.2 (1 : ℕ)) (𝟙 (E.part.obj (1 : ℕ))) u p).map χ' ▷
                _ ≫
              J.inv := by
  let X := E.part.obj (1 : ℕ)
  have hX : IsCompleteNFoldSegal X := E.part_complete.2 (1 : ℕ)
  obtain ⟨H, hH, hmul, hadj, hread⟩ := exists_whiskerConjugate E.isPart.2.1.2 τ τa τb τd
    (isCompleteNFoldSegal_homSpace hX u z) (isCompleteNFoldSegal_homSpace hX u s)
  obtain ⟨Ψ, p, r, k, hΨ, hval, hW⟩ := hreg W H hH hmul hadj
  obtain ⟨c, hc, ⟨i⟩, -⟩ := exists_iso_arrowAt fX r
  obtain ⟨c', hc', ⟨i'⟩, -⟩ := exists_iso_arrowAt fX k
  obtain ⟨J, Θ, hΘ, hJ⟩ :=
    HasWhiskerFactor.exists_readHom_conj (n := 0)
      (hW.congr i i' (Iso.refl _) (G' := H) fun e => by simp)
  refine ⟨Ψ, p, c, hc, c', hc', J, Θ, hΨ, E.isArrowValue_of_iso i hval, hΘ,
    fun e χ χ' hχ hχ' => ?_⟩
  subst hχ'
  exact (hread e (hoCat.homMk (H.obj e).as) χ rfl hχ).symm.trans (hJ e)

end FusEmbedding

end HigherFusion

end
