/-
Endomorphisms of the identity of the second object of a pairing and of its arrow.
-/
import Canon.FusionFieldTheory.Proofs.Core.Endpoints
import Canon.HigherFusion.GappedBoundary.Proofs.Duality.DegenerateWitness
import Canon.HigherFusion.GappedBoundary.Proofs.Duality.Whiskering

/-!
# The base point of whiskering

The identity of the second part, the identity of the pair and a degenerate witness of the arrow
make a point of the span of a pairing over that identity and over the arrow itself.  So the two
legs give equivalences from the endomorphisms of this point to the endomorphisms of the identity
of the second part and to those of the arrow.

* `HigherFusion.pullbackPath`: the path of a levelwise homotopy fibre product.
* `HigherFusion.PairingSpan.exists_apex_obj`: points of the apex.
* `HigherFusion.PairingSpan.exists_whiskerBase`: the base point.
* `HigherFusion.PairingSpan.isEquivalence_baseTarget`, `isEquivalence_baseComposite`: the two
  equivalences.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading
open HigherFusion.LevelTheory
open CobordismLow (IsDualizable)
open CobordismLow.DimensionOne (IsUniversalArrow)

noncomputable section

namespace HigherFusion

/-- The path of a levelwise homotopy fibre product. -/
def pullbackPath {m : ℕ} {A B H : NUpleSimplicialSpace.{0} m} (f : A ⟶ H) (g : B ⟶ H) :
    hoPullbackFunctor f g ⟶ pathUple H where
  app M := hoPullback.path (f.app M) (g.app M)
  naturality _ _ φ := hoPullback.map_path _ _ _ (f.naturality φ).symm (g.naturality φ).symm

/-- The path starts at the image of the first point. -/
theorem pullbackPath_ev_zero {m : ℕ} {A B H : NUpleSimplicialSpace.{0} m} (f : A ⟶ H)
    (g : B ⟶ H) :
    pullbackPath f g ≫ pathUple.ev H 0 = hoPullbackFunctor.fst f g ≫ f :=
  NatTrans.ext (funext fun M => (hoPullback.condition₀ (f.app M) (g.app M)).symm)

/-- The path ends at the image of the second point. -/
theorem pullbackPath_ev_one {m : ℕ} {A B H : NUpleSimplicialSpace.{0} m} (f : A ⟶ H)
    (g : B ⟶ H) :
    pullbackPath f g ≫ pathUple.ev H 1 = hoPullbackFunctor.snd f g ≫ g :=
  NatTrans.ext (funext fun M => (hoPullback.condition₁ (f.app M) (g.app M)).symm)

namespace PairingSpan

variable {m : ℕ} {P H₀ H₁ G Y E F : NUpleSimplicialSpace.{0} m} {p₀ : P ⟶ H₀} {p₁ : P ⟶ H₁}
  {pf : P ⟶ G} {d₂ : Y ⟶ G} {d₀ : Y ⟶ E} {d₁ : Y ⟶ F}

/-- Pairs with components in one component each are in one component. -/
theorem π₀_mk_pair_eq {A B : SSet.{0}} [SSet.KanComplex A] [SSet.KanComplex B] {a a' : A _⦋0⦌}
    {b b' : B _⦋0⦌} (ha : SSet.π₀.mk a = SSet.π₀.mk a') (hb : SSet.π₀.mk b = SSet.π₀.mk b') :
    SSet.π₀.mk (X := A ⊗ B) (a, b) = SSet.π₀.mk (X := A ⊗ B) (a', b') := by
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _ ha
  obtain ⟨e'⟩ := nonempty_edge_of_π₀_mk_eq _ hb
  exact SSet.π₀.sound (SSet.Edge.mk (e.edge, e'.edge) (Prod.ext e.src_eq e'.src_eq)
    (Prod.ext e.tgt_eq e'.tgt_eq))

/-- A point over `a₀` with a witness over `e₀` whose first side is in the component of its image
gives a point of the apex. -/
theorem exists_apex_obj (kG : SSet.KanComplex (G.obj (op (zeroIndex m))))
    (kE : SSet.KanComplex (E.obj (op (zeroIndex m)))) {a₀ : H₀.Obj} {e₀ : E.Obj} (p : P.Obj)
    (y : Y.Obj) (h₀ : objMap p₀ p = a₀) (he : objMap d₀ y = e₀)
    (hg : SSet.π₀.mk (objMap d₂ y) = SSet.π₀.mk (objMap pf p)) :
    ∃ w : (apex p₀ p₁ pf d₂ d₀ a₀ e₀).Obj,
      objMap (toTarget p₀ p₁ pf d₂ d₀ a₀ e₀) w = objMap p₁ p ∧
        objMap (toComposite p₀ p₁ pf d₂ d₀ d₁ a₀ e₀) w = objMap d₁ y := by
  let z := op (zeroIndex m)
  have hconst : ∀ {S : SSet.{0}} {T : SSet.{0}} (r : S ⟶ T) (s : S _⦋0⦌),
      (SSet.const s : Δ[0] ⟶ S) ≫ r = SSet.const (r.app (op ⦋0⦌) s) := fun r s =>
    SSet.const_comp _ _
  let c : Δ[0] ⟶ (fibre p₀ p₁ a₀).obj z := hoPullback.lift
    (a := (SSet.const p : Δ[0] ⟶ P.obj z)) (b := SSet.const (objMap p₁ p))
    (f := (lift p₀ p₁).app z) (g := (lift (constAt (A := H₁) H₀ a₀) (𝟙 H₁)).app z) (by
      rw [hconst, hconst]
      refine congrArg SSet.const (Prod.ext ?_ rfl)
      exact h₀.trans (objMap_constAt a₀ _).symm)
  have hc₁ : objMap (hoPullbackFunctor.fst _ _) (SSet.yonedaEquiv c) = p :=
    (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (hoPullback.lift_fst _)).trans (SSet.yonedaEquiv_const _))
  have hc₂ : objMap (hoPullbackFunctor.snd _ _) (SSet.yonedaEquiv c) = objMap p₁ p :=
    (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (hoPullback.lift_snd _)).trans (SSet.yonedaEquiv_const _))
  let u : ((G ⊗ E).obj z) _⦋0⦌ := (objMap d₂ y, objMap d₀ y)
  let v : ((G ⊗ E).obj z) _⦋0⦌ := objMap (fibreEnds p₀ p₁ pf a₀ e₀) (SSet.yonedaEquiv c)
  have huv : SSet.π₀.mk u = SSet.π₀.mk v := by
    have := kG
    have := kE
    refine π₀_mk_pair_eq (A := G.obj z) (B := E.obj z) (a := objMap d₂ y) (b := objMap d₀ y) ?_ ?_
    · exact hg.trans (congrArg SSet.π₀.mk (congrArg (objMap pf) hc₁).symm)
    · exact congrArg SSet.π₀.mk (he.trans
        (objMap_constAt (A := fibre p₀ p₁ a₀) e₀ (SSet.yonedaEquiv c)).symm)
  have : SSet.KanComplex ((G ⊗ E).obj z) := kanComplex_tensor (G.obj z) (E.obj z)
  obtain ⟨γ, g₀, g₁⟩ := (pathSpace.exists_hom_iff_nonempty_edge u v).2
    (nonempty_edge_of_π₀_mk_eq _ huv)
  let φ := hoPullback.mk (f := (lift d₂ d₀).app z) (g := (fibreEnds p₀ p₁ pf a₀ e₀).app z)
    (SSet.const y : Δ[0] ⟶ Y.obj z) c γ
    ((hconst _ y).trans g₀.symm) (by
      refine Eq.trans ?_ g₁.symm
      exact SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
        (SSet.yonedaEquiv_const _).symm))
  have hφ₂ : objMap (hoPullbackFunctor.snd (lift d₂ d₀) (fibreEnds p₀ p₁ pf a₀ e₀))
      (SSet.yonedaEquiv φ) = SSet.yonedaEquiv c :=
    (SSet.yonedaEquiv_comp _ _).symm.trans
      (congrArg SSet.yonedaEquiv (hoPullback.mk_snd _ _ _ _ _))
  have hφ₁ : objMap (hoPullbackFunctor.fst (lift d₂ d₀) (fibreEnds p₀ p₁ pf a₀ e₀))
      (SSet.yonedaEquiv φ) = y :=
    (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (hoPullback.mk_fst _ _ _ _ _)).trans (SSet.yonedaEquiv_const _))
  exact ⟨SSet.yonedaEquiv φ,
    (congrArg (objMap (hoPullbackFunctor.snd (lift p₀ p₁) (lift (constAt (A := H₁) H₀ a₀) (𝟙 H₁))))
      hφ₂).trans hc₂, congrArg (objMap d₁) hφ₁⟩

section Legs

variable {m : ℕ} {P H₀ H₁ G Y E F : NUpleSimplicialSpace.{0} (m + 2)} {p₀ : P ⟶ H₀}
  {p₁ : P ⟶ H₁} {pf : P ⟶ G} {d₂ : Y ⟶ G} {d₀ : Y ⟶ E} {d₁ : Y ⟶ F} (hP : IsPairSpan p₀ p₁)
  (hY : IsPairSpan d₂ d₀) {a₀ : H₀.Obj} {e₀ : E.Obj} {w w' : (apex p₀ p₁ pf d₂ d₀ a₀ e₀).Obj}

include hP hY

/-- The map to the second part is an equivalence on arrows between two points. -/
theorem isEquivalence_toTarget_arrows {f f' : H₁.Obj}
    (h : objMap (toTarget p₀ p₁ pf d₂ d₀ a₀ e₀) w = f)
    (h' : objMap (toTarget p₀ p₁ pf d₂ d₀ a₀ e₀) w' = f') :
    (hoCat.map (homSpaceMapOfEq (toTarget p₀ p₁ pf d₂ d₀ a₀ e₀) h h')).IsEquivalence :=
  FusionFieldTheory.Core.isEquivalence_map_homSpaceMapOfEq
    (isCompleteNFoldSegal_of_isPairSpan hP hY a₀ e₀) hP.snd_complete
    (isWeakEquivalence_toTarget_of_isPairSpan hP hY a₀ e₀) h h'

/-- The composite is an equivalence on arrows between two points if it is one on families. -/
theorem isEquivalence_toComposite_arrows (hF : IsCompleteNFoldSegal F)
    (hu : ∀ M (L : SSet.{0}) (c : SSet.π₀ ((ihom L).obj (F.obj M))),
      ∃! Φ : SSet.π₀ ((ihom L).obj (P.obj M)),
        SSet.mapπ₀ ((ihom L).map (p₀.app M)) Φ =
            constClass L ((H₀.map (toZero M.unop).op).app (op ⦋0⦌) a₀) ∧
          ∃ y : SSet.π₀ ((ihom L).obj (Y.obj M)),
            SSet.mapπ₀ ((ihom L).map (d₂.app M)) y =
              SSet.mapπ₀ ((ihom L).map (pf.app M)) Φ ∧
            SSet.mapπ₀ ((ihom L).map (d₀.app M)) y =
              constClass L ((E.map (toZero M.unop).op).app (op ⦋0⦌) e₀) ∧
            SSet.mapπ₀ ((ihom L).map (d₁.app M)) y = c)
    {f f' : F.Obj} (h : objMap (toComposite p₀ p₁ pf d₂ d₀ d₁ a₀ e₀) w = f)
    (h' : objMap (toComposite p₀ p₁ pf d₂ d₀ d₁ a₀ e₀) w' = f') :
    (hoCat.map (homSpaceMapOfEq (toComposite p₀ p₁ pf d₂ d₀ d₁ a₀ e₀) h h')).IsEquivalence :=
  FusionFieldTheory.Core.isEquivalence_map_homSpaceMapOfEq
    (isCompleteNFoldSegal_of_isPairSpan hP hY a₀ e₀) hF
    (fun M => isWeakEquivalence_toComposite hP.segal.kanComplex_level
      hP.fst_complete.1.kanComplex_level hP.snd_complete.1.kanComplex_level
      hY.fst_complete.1.kanComplex_level hY.segal.kanComplex_level
      hY.snd_complete.1.kanComplex_level hP.weak hY.weak M (hu M)) h h'

end Legs

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {T : (D.obj (2 : ℕ)).Obj}
  {O : (D.obj (0 : ℕ)).Obj} (a : ((D.obj (1 : ℕ)).homSpace (foldObj T) (unitObj O)).Obj)
  (hD : IsSymmetricMonoidalComplete D)

include hD

/-- **The base point**: it lies over the identity of the second part and over the arrow. -/
theorem exists_whiskerBase : ∃ w : (whiskerApex a).Obj,
    objMap (whiskerTarget a) w = (D.obj (1 : ℕ)).idHom (secondPart T) ∧
      objMap (whiskerComposite a) w = a := by
  have hX := hD.2 (1 : ℕ)
  have k : ∀ u v : (D.obj (1 : ℕ)).Obj, SSet.KanComplex
      (((D.obj (1 : ℕ)).homSpace u v).obj (op (zeroIndex 2))) := fun u v =>
    kanComplex_homSpace_obj hX.1.kanComplex_level u v _
  obtain ⟨w, h₁, h₂⟩ := exists_apex_obj
    (p₁ := homSpaceMap (D.map (SegalGamma.segalMorphism 2 1)) T T)
    (pf := homSpaceMap (D.map (SegalGamma.ofFun (m' := 1) ![1, 1])) T T)
    (d₂ := (D.obj (1 : ℕ)).compFirst (foldObj T) (foldObj T) (unitObj O))
    (d₀ := (D.obj (1 : ℕ)).compSecond (foldObj T) (foldObj T) (unitObj O))
    (d₁ := (D.obj (1 : ℕ)).compComposite (foldObj T) (foldObj T) (unitObj O))
    (e₀ := a) (k _ _) (k _ _) ((D.obj (2 : ℕ)).idHom T)
    (objMap (compDegenLeft (foldObj T) (unitObj O)) a)
    (objMap_homSpaceMap_idHom (D.map (SegalGamma.segalMorphism 2 0)) T)
    (congrArg (fun t => objMap t a) (compDegenLeft_second (foldObj T) (unitObj O)))
    ((π₀_mk_compFirst_compDegenLeft hX.1.kanComplex_level a).trans
      (congrArg SSet.π₀.mk (objMap_homSpaceMap_idHom _ T).symm))
  exact ⟨w, h₁.trans (objMap_homSpaceMap_idHom _ T),
    h₂.trans (congrArg (fun t => objMap t a) (compDegenLeft_composite (foldObj T) (unitObj O)))⟩

/-- The leg to the second part is an equivalence on arrows between two points. -/
theorem isEquivalence_baseTarget {w w' : (whiskerApex a).Obj}
    {f f' : ((D.obj (1 : ℕ)).homSpace (secondPart T) (secondPart T)).Obj}
    (h : objMap (whiskerTarget a) w = f) (h' : objMap (whiskerTarget a) w' = f') :
    (hoCat.map (homSpaceMapOfEq (whiskerTarget a) h h')).IsEquivalence :=
  isEquivalence_toTarget_arrows (m := 0)
    (p₀ := homSpaceMap (D.map (SegalGamma.segalMorphism 2 0)) T T)
    (p₁ := homSpaceMap (D.map (SegalGamma.segalMorphism 2 1)) T T)
    (pf := homSpaceMap (D.map (SegalGamma.ofFun (m' := 1) ![1, 1])) T T)
    (d₂ := (D.obj (1 : ℕ)).compFirst (foldObj T) (foldObj T) (unitObj O))
    (d₀ := (D.obj (1 : ℕ)).compSecond (foldObj T) (foldObj T) (unitObj O))
    (a₀ := (D.obj (1 : ℕ)).idHom (firstPart T)) (e₀ := a) (w := w) (w' := w')
    ((isPairSpan_segal hD).homSpace T T)
    (isPairSpan_comp (hD.2 (1 : ℕ)) (foldObj T) (foldObj T) (unitObj O)) h h'

/-- The composite leg is an equivalence on arrows between two points. -/
theorem isEquivalence_baseComposite (hf : IsUniversalArrow (baseTheory D) (baseHom T O a))
    (hd : IsDualizable (isSymmetricMonoidalComplete_baseTheory D hD).1
      ((hoCat.map ((baseTheory D).map (SegalGamma.segalMorphism 2 0))).obj
        (hoCat.mk (baseObj (D.obj (2 : ℕ)) T))).as)
    {w w' : (whiskerApex a).Obj} {f f' : ((D.obj (1 : ℕ)).homSpace (foldObj T) (unitObj O)).Obj}
    (h : objMap (whiskerComposite a) w = f) (h' : objMap (whiskerComposite a) w' = f') :
    (hoCat.map (homSpaceMapOfEq (whiskerComposite a) h h')).IsEquivalence :=
  isEquivalence_toComposite_arrows (m := 0)
    (p₀ := homSpaceMap (D.map (SegalGamma.segalMorphism 2 0)) T T)
    (p₁ := homSpaceMap (D.map (SegalGamma.segalMorphism 2 1)) T T)
    (pf := homSpaceMap (D.map (SegalGamma.ofFun (m' := 1) ![1, 1])) T T)
    (d₂ := (D.obj (1 : ℕ)).compFirst (foldObj T) (foldObj T) (unitObj O))
    (d₀ := (D.obj (1 : ℕ)).compSecond (foldObj T) (foldObj T) (unitObj O))
    (a₀ := (D.obj (1 : ℕ)).idHom (firstPart T)) (e₀ := a) (w := w) (w' := w')
    (d₁ := (D.obj (1 : ℕ)).compComposite (foldObj T) (foldObj T) (unitObj O))
    ((isPairSpan_segal hD).homSpace T T)
    (isPairSpan_comp (hD.2 (1 : ℕ)) (foldObj T) (foldObj T) (unitObj O))
    (isCompleteNFoldSegal_homSpace (hD.2 (1 : ℕ)) _ _)
    (fun K => existsUnique_family a hD hf hd K.unop) h h'

end PairingSpan

end HigherFusion

end
