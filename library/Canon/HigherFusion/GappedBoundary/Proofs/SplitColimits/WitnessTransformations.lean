/-
Transformations of diagrams of witnesses with a constant second side.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.ColimitLegs
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.DiagramComposition
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.TipNaturality
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.Composition
import Canon.Lemmas.HigherCat.NaturalSpanTerminal

/-!
# Transformations of diagrams of witnesses

Two diagrams of witnesses over one diagram of first arrows, with constant second arrows, have
over each morphism of the second arrows a unique transformation. So a retract of second arrows
gives a retract of diagrams of witnesses, whose idempotent is at each index the endomorphism of
the witness there over the idempotent.

## Main results

* `HigherFusion.SplitColimits.evalPointed_naturality`
* `HigherFusion.SplitColimits.objMap_evalPointed_ofNatTrans`
* `HigherFusion.SplitColimits.exists_witness_transformations`
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading

namespace HigherFusion.SplitColimits

open Canon Canon.MultiSimplicialSpace Condensation

section Evaluation

variable {S Y Z : NUpleSimplicialSpace.{0} 2} (p : 𝟙_ _ ⟶ S)

/-- Evaluation is natural in the space. -/
theorem evalPointed_naturality (β : Y ⟶ Z) :
    (coherentHom.map (𝟭 _) rfl (𝟙 S) β : coherentHom (𝟭 _) S Y ⟶ coherentHom (𝟭 _) S Z) ≫
        evalPointed p Z =
      evalPointed p Y ≫ Canon.InjectiveReplacement.map β := by
  refine NatTrans.ext (funext fun K => ?_)
  rw [NatTrans.comp_app, NatTrans.comp_app, coherentHom_map_app_eq, id_whiskerRight,
    coherentNat.precomp_id, Category.id_comp]
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (Bridge.postcomp_coherentNatIso _ β))))).trans ?_
  ext l φ
  rfl

/-- The value of a strict diagram is the unit at its value. -/
theorem objMap_evalPointed_ofNatTrans (α : S ⟶ Y) :
    objMap (evalPointed p Y) (functorObj (coherentNat.ofNatTrans α)) =
      objMap (Canon.InjectiveReplacement.unit Y)
        ((α.app (op (zeroIndex 2))).app (op ⦋0⦌)
          ((p.app (op (zeroIndex 2))).app (op ⦋0⦌) PUnit.unit)) := by
  have e : functorObj (coherentNat.ofNatTrans α) = coherentNat.ofNatTrans (fst S _ ≫ α) :=
    coherentNat.precomp_ofNatTrans (fst _ _) α
  rw [e]
  refine (congrArg (fun φ => (cellLevel.app (op (zeroIndex 2))).app (op ⦋0⦌)
    ((mapSpace.precomp _ _).app (op ⦋0⦌) φ))
      (Condensation.coherentNatIso_ofNatTrans (fst S _ ≫ α))).trans ?_
  rfl

end Evaluation

/-- A constant map sends morphisms to transports. -/
theorem hoCat_map_constAt_map {n : ℕ} (U : NUpleSimplicialSpace.{0} (n + 1))
    {Z : NUpleSimplicialSpace.{0} (n + 1)} (c : Z.Obj) {u v : hoCat U} (f : u ⟶ v)
    (e : (hoCat.map (U.constAt c)).obj u = (hoCat.map (U.constAt c)).obj v) :
    (hoCat.map (U.constAt c)).map f = eqToHom e := by
  let T : NUpleSimplicialSpace.{0} (n + 1) := NUpleSimplicialSpace.const (n + 1) Δ[0]
  have hT : ∀ K, Nonempty (Limits.IsTerminal (T.obj K)) :=
    fun _ => ⟨SSet.stdSimplex.isTerminalObj₀⟩
  have := hoCat.subsingleton_of_isTerminal T hT
  have := hoCat.subsingleton_hom_of_isTerminal T hT
  have h := Functor.congr_hom ((congrArg hoCat.map (comp_constAt (toPoint U) c).symm).trans
    (hoCat.map_comp (toPoint U) (T.constAt c))) f
  rw [h, Functor.comp_map, Subsingleton.elim ((hoCat.map (toPoint U)).map f)
    (eqToHom (Subsingleton.elim _ _)), eqToHom_map, eqToHom_trans, eqToHom_trans]

/-- Maps with one image at two objects send their classes to one object. -/
theorem map_obj_mk_eq {n : ℕ} {U U' V : NUpleSimplicialSpace.{0} (n + 1)} {f : U ⟶ V} {g : U' ⟶ V}
    {x : U.Obj} {y : U'.Obj} (h : objMap f x = objMap g y) :
    (hoCat.map f).obj (hoCat.mk x) = (hoCat.map g).obj (hoCat.mk y) :=
  (hoCat.map_obj_mk _ _).trans ((congrArg hoCat.mk h).trans (hoCat.map_obj_mk _ _).symm)

variable {X : NUpleSimplicialSpace.{0} 3} (hX : IsCompleteNFoldSegal X) {a b d : X.Obj}
  {B : Type} [SmallCategory B]

/-- The sides of a diagram of witnesses with constant second side. -/
theorem objMap_diagramSides_eq (D : CoherentMap (chainShape B) (X.homSpace a b))
    (h : (X.homSpace b d).Obj) (W : CoherentMap (chainShape B) (X.compSpace a b d))
    (h₁ : (coherentNat.postcomp _ (X.compFirst a b d)).app (op ⦋0⦌) W = D)
    (h₂ : (coherentNat.postcomp _ (X.compSecond a b d)).app (op ⦋0⦌) W =
      constDiagram (chainShape B) (X.homSpace b d) h) :
    objMap diagramSides (functorObj W) = objMap (diagramPair D)
      (functorObj (constDiagram (NUpleSimplicialSpace.const 2 Δ[0]) (X.homSpace b d) h)) := by
  let K := chainShape B
  let b₀ := functorObj (constDiagram (NUpleSimplicialSpace.const 2 Δ[0]) (X.homSpace b d) h)
  have hmap : ∀ {Z : NUpleSimplicialSpace.{0} 2} (β : X.compSpace a b d ⟶ Z),
      objMap (coherentHom.map (𝟭 _) rfl (𝟙 K) β : coherentHom (𝟭 _) K (X.compSpace a b d) ⟶
        coherentHom (𝟭 _) K Z) (functorObj W) =
      functorObj ((coherentNat.postcomp K β).app (op ⦋0⦌) W) := fun β =>
    (objMap_coherentHom_map (𝟙 K) β W).trans (by rw [coherentNat.precomp_id]; rfl)
  have hu : objMap (NUpleSimplicialSpace.constAt
      (coherentHom (𝟭 _) (NUpleSimplicialSpace.const 2 Δ[0]) (X.homSpace b d))
        (functorObj D)) b₀ = functorObj D := by
    refine (const_app_vertex _ _).trans ?_
    rw [toZero_zeroIndex, op_id, CategoryTheory.Functor.map_id]
    rfl
  have hv : objMap (coherentHom.map (𝟭 _) rfl (toPoint K) (𝟙 (X.homSpace b d))) b₀ =
      functorObj (constDiagram K (X.homSpace b d) h) := by
    refine (objMap_coherentHom_map _ _ _).trans (congrArg functorObj ?_)
    rw [coherentNat.postcomp_id]
    refine (coherentNat.precomp_ofNatTrans _ _).trans (congrArg coherentNat.ofNatTrans ?_)
    exact NatTrans.ext (funext fun k =>
      congrArg (· ≫ (pointMap (X.homSpace b d) h).app k)
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
  exact Prod.ext ((hmap _).trans ((congrArg functorObj h₁).trans hu.symm))
    ((hmap _).trans ((congrArg functorObj h₂).trans hv.symm))

include hX in
/-- Taking the sides of diagrams of witnesses is an equivalence of homotopy categories. -/
theorem isEquivalence_map_diagramSides (J : NUpleSimplicialSpace.{0} 2) :
    (hoCat.map (diagramSides (J := J) (a := a) (b := b) (d := d))).IsEquivalence := by
  have h := isPairSpan_comp hX a b d
  exact isEquivalence_map_of_levels _
    (isNFoldSegal_coherentHom (isCompleteNFoldSegal_apex h) _)
    (isNFoldSegal_tensor (isNFoldSegal_coherentHom h.fst_complete _)
      (isNFoldSegal_coherentHom h.snd_complete _))
    (isWeakEquivalence_diagramSides hX)

include hX in
/-- **Retracts of diagrams of witnesses.** A retract of the constant second arrows gives one of
the diagrams, and at an index its idempotent is the endomorphism of the witness there over the
identity and the idempotent. -/
theorem exists_witness_transformations (j₀ : B) (D : CoherentMap (chainShape B) (X.homSpace a b))
    {g r : (X.homSpace b d).Obj} {W₀ W₁ : CoherentMap (chainShape B) (X.compSpace a b d)}
    (h₀ : (coherentNat.postcomp _ (X.compFirst a b d)).app (op ⦋0⦌) W₀ = D)
    (h₀' : (coherentNat.postcomp _ (X.compSecond a b d)).app (op ⦋0⦌) W₀ =
      constDiagram (chainShape B) (X.homSpace b d) g)
    (h₁ : (coherentNat.postcomp _ (X.compFirst a b d)).app (op ⦋0⦌) W₁ = D)
    (h₁' : (coherentNat.postcomp _ (X.compSecond a b d)).app (op ⦋0⦌) W₁ =
      constDiagram (chainShape B) (X.homSpace b d) r)
    {w₀ : (X.compSpace a b d).Obj} (hw : objMap (evalChain j₀ (X.compSpace a b d)) (functorObj W₀) =
      objMap (Canon.InjectiveReplacement.unit (X.compSpace a b d)) w₀)
    (hw₂ : objMap (X.compSecond a b d) w₀ = g)
    (s : hoCat.mk r ⟶ hoCat.mk g) (p : hoCat.mk g ⟶ hoCat.mk r) (hsp : s ≫ p = 𝟙 _) :
    ∃ (sW : hoCat.mk (functorObj W₁) ⟶ hoCat.mk (functorObj W₀))
      (pW : hoCat.mk (functorObj W₀) ⟶ hoCat.mk (functorObj W₁))
      (v : hoCat.mk w₀ ⟶ hoCat.mk w₀),
      sW ≫ pW = 𝟙 _ ∧ (hoCat.map (X.compFirst a b d)).map v = 𝟙 _ ∧
      (hoCat.map (X.compSecond a b d)).map v =
        eqToHom ((hoCat.map_obj_mk _ _).trans (congrArg hoCat.mk hw₂)) ≫ (p ≫ s) ≫
          eqToHom ((hoCat.map_obj_mk _ _).trans (congrArg hoCat.mk hw₂)).symm ∧
      (hoCat.map (evalChain j₀ (X.compSpace a b d))).map (pW ≫ sW) =
        eqToHom (map_obj_mk_eq hw) ≫
          (hoCat.map (Canon.InjectiveReplacement.unit (X.compSpace a b d))).map v ≫
            eqToHom (map_obj_mk_eq hw).symm := by
  have h := isPairSpan_comp hX a b d
  let pt : 𝟙_ (NUpleSimplicialSpace.{0} 2) ⟶ NUpleSimplicialSpace.const 2 Δ[0] :=
    pointChain j₀ ≫ toPoint (chainShape B)
  have : IsIso pt := isIso_pointChain_toPoint j₀
  have := isEquivalence_map_of_levels (evalPointed pt (X.homSpace b d))
    (isCompleteNFoldSegal_pointDiagrams h.snd_complete).1.1
    (isCompleteNFoldSegal_replacement h.snd_complete).1
    (isWeakEquivalence_evalPointed _ h.snd_complete)
  have := isEquivalence_map_diagramSides hX (a := a) (b := b) (d := d) (chainShape B)
  let c : (X.homSpace b d).Obj → hoCat _ := fun h =>
    hoCat.mk (functorObj (constDiagram (NUpleSimplicialSpace.const 2 Δ[0]) (X.homSpace b d) h))
  have hc : ∀ h, (hoCat.map (evalPointed pt (X.homSpace b d))).obj (c h) =
      (hoCat.map (Canon.InjectiveReplacement.unit (X.homSpace b d))).obj (hoCat.mk h) := fun h =>
    (hoCat.map_obj_mk _ _).trans (Eq.trans (congrArg hoCat.mk
      ((objMap_evalPointed_ofNatTrans pt _).trans (congrArg (objMap _) (by
        refine (const_app_vertex _ _).trans ?_
        rw [toZero_zeroIndex, op_id, CategoryTheory.Functor.map_id]
        rfl)))) (hoCat.map_obj_mk _ _).symm)
  -- the retract of constant diagrams on the point, then of the pairs
  let lift₀ : ∀ {h h'} (f : hoCat.mk h ⟶ hoCat.mk h'), c h ⟶ c h' := fun f =>
    (hoCat.map (evalPointed pt (X.homSpace b d))).preimage (eqToHom (hc _) ≫
      (hoCat.map (Canon.InjectiveReplacement.unit (X.homSpace b d))).map f ≫ eqToHom (hc _).symm)
  have eW : ∀ {W : CoherentMap (chainShape B) (X.compSpace a b d)} {h}
      (_ : (coherentNat.postcomp _ (X.compFirst a b d)).app (op ⦋0⦌) W = D)
      (_ : (coherentNat.postcomp _ (X.compSecond a b d)).app (op ⦋0⦌) W =
        constDiagram (chainShape B) (X.homSpace b d) h),
      (hoCat.map diagramSides).obj (hoCat.mk (functorObj W)) =
        (hoCat.map (diagramPair D)).obj (c h) := fun e e' =>
    (hoCat.map_obj_mk _ _).trans ((congrArg hoCat.mk (objMap_diagramSides_eq D _ _ e e')).trans
      (hoCat.map_obj_mk _ _).symm)
  let sW := (hoCat.map diagramSides).preimage (eqToHom (eW h₁ h₁') ≫
    (hoCat.map (diagramPair D)).map (lift₀ s) ≫ eqToHom (eW h₀ h₀').symm)
  let pW := (hoCat.map diagramSides).preimage (eqToHom (eW h₀ h₀') ≫
    (hoCat.map (diagramPair D)).map (lift₀ p) ≫ eqToHom (eW h₁ h₁').symm)
  have hlift : lift₀ s ≫ lift₀ p = 𝟙 _ :=
    (hoCat.map (evalPointed pt (X.homSpace b d))).map_injective (by
      rw [Functor.map_comp, Functor.map_preimage, Functor.map_preimage]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← Functor.map_comp_assoc, hsp]
      simp)
  have := isEquivalence_map_unit (isCompleteNFoldSegal_apex h)
  let v : hoCat.mk w₀ ⟶ hoCat.mk w₀ :=
    (hoCat.map (Canon.InjectiveReplacement.unit (X.compSpace a b d))).preimage
      (eqToHom (map_obj_mk_eq hw).symm ≫
        (hoCat.map (evalChain j₀ (X.compSpace a b d))).map (pW ≫ sW) ≫
          eqToHom (map_obj_mk_eq hw))
  -- a side of the idempotent at the index
  have side : ∀ {Z : NUpleSimplicialSpace.{0} 2} (β : X.compSpace a b d ⟶ Z)
      (P : coherentHom (𝟭 _) (chainShape B) (X.homSpace a b) ⊗
        coherentHom (𝟭 _) (chainShape B) (X.homSpace b d) ⟶ coherentHom (𝟭 _) (chainShape B) Z)
      (_ : diagramSides ≫ P = coherentHom.map (𝟭 _) rfl (𝟙 (chainShape B)) β),
      ∃ e₁ : (hoCat.map (Canon.InjectiveReplacement.unit Z)).obj
          ((hoCat.map β).obj (hoCat.mk w₀)) =
        (hoCat.map (diagramPair D ≫ P ≫ evalPointed (pointChain j₀) Z)).obj (c g),
      (hoCat.map (Canon.InjectiveReplacement.unit Z)).map ((hoCat.map β).map v) =
        eqToHom e₁ ≫ (hoCat.map (diagramPair D ≫ P ≫ evalPointed (pointChain j₀) Z)).map
          (lift₀ p ≫ lift₀ s) ≫ eqToHom e₁.symm := fun {Z} β P hP => by
    have hsides : (hoCat.map diagramSides).map (pW ≫ sW) =
        eqToHom (eW h₀ h₀') ≫ (hoCat.map (diagramPair D)).map (lift₀ p ≫ lift₀ s) ≫
          eqToHom (eW h₀ h₀').symm := by
      simp [pW, sW]
    have k₁ := Functor.congr_hom ((hoCat.map_comp β (Canon.InjectiveReplacement.unit Z)).symm.trans
      ((congrArg hoCat.map (Canon.InjectiveReplacement.unit_map β).symm).trans
        (hoCat.map_comp _ _))) v
    have k₂ := Functor.congr_hom ((hoCat.map_comp (evalChain j₀ (X.compSpace a b d))
      (Canon.InjectiveReplacement.map β)).symm.trans
        ((congrArg hoCat.map ((evalPointed_naturality (pointChain j₀) β).symm.trans
          ((congrArg (· ≫ _) hP.symm).trans (Category.assoc _ _ _)))).trans
          (hoCat.map_comp _ _))) (pW ≫ sW)
    have k₃ := Functor.congr_hom (hoCat.map_comp (diagramPair D)
      (P ≫ evalPointed (pointChain j₀) Z)) (lift₀ p ≫ lift₀ s)
    simp only [Functor.comp_map] at k₁ k₂ k₃
    have e₁ : (hoCat.map (Canon.InjectiveReplacement.unit Z)).obj
        ((hoCat.map β).obj (hoCat.mk w₀)) =
          (hoCat.map (diagramPair D ≫ P ≫ evalPointed (pointChain j₀) Z)).obj (c g) := by
      refine (Functor.congr_obj ((hoCat.map_comp β _).symm.trans
        ((congrArg hoCat.map (Canon.InjectiveReplacement.unit_map β).symm).trans
          (hoCat.map_comp _ _))) (hoCat.mk w₀)).trans ?_
      rw [Functor.comp_obj]
      refine (congrArg (hoCat.map (Canon.InjectiveReplacement.map β)).obj
        (map_obj_mk_eq hw).symm).trans ?_
      refine (Functor.congr_obj ((hoCat.map_comp (evalChain j₀ (X.compSpace a b d))
        (Canon.InjectiveReplacement.map β)).symm.trans
          ((congrArg hoCat.map ((evalPointed_naturality (pointChain j₀) β).symm.trans
            ((congrArg (· ≫ _) hP.symm).trans (Category.assoc _ _ _)))).trans
            (hoCat.map_comp _ _))) _).trans ?_
      rw [Functor.comp_obj]
      exact (congrArg (hoCat.map (P ≫ evalPointed (pointChain j₀) Z)).obj (eW h₀ h₀')).trans
        (Functor.congr_obj (hoCat.map_comp _ _).symm (c g))
    refine ⟨e₁, ?_⟩
    rw [k₁, k₃, Functor.map_preimage, Functor.map_comp, Functor.map_comp, eqToHom_map,
      eqToHom_map, k₂, hsides]
    simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans,
      eqToHom_trans_assoc]
  refine ⟨sW, pW, v, ?_, ?_, ?_, ?_⟩
  · refine (hoCat.map diagramSides).map_injective ?_
    rw [Functor.map_comp, Functor.map_preimage, Functor.map_preimage]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Functor.map_comp_assoc, hlift]
    simp
  · have := isEquivalence_map_unit h.fst_complete
    refine (hoCat.map (Canon.InjectiveReplacement.unit (X.homSpace a b))).map_injective ?_
    obtain ⟨e₁, k⟩ := side (X.compFirst a b d) (fst _ _) diagramSides_fst_snd.1
    have e : diagramPair (d := d) D ≫ fst _ _ ≫ evalPointed (pointChain j₀) (X.homSpace a b) =
        NUpleSimplicialSpace.constAt _
          (objMap (evalPointed (pointChain j₀) (X.homSpace a b)) (functorObj D)) := by
      rw [diagramPair, ← Category.assoc, lift_fst, constAt_comp_eq]
    rw [k, Functor.congr_hom (congrArg hoCat.map e) (lift₀ p ≫ lift₀ s)]
    rw [hoCat_map_constAt_map _ _ _ rfl]
    simp
  · have := isEquivalence_map_unit h.snd_complete
    refine (hoCat.map (Canon.InjectiveReplacement.unit (X.homSpace b d))).map_injective ?_
    obtain ⟨e₁, k⟩ := side (X.compSecond a b d) (snd _ _) diagramSides_fst_snd.2
    have e : diagramPair (d := d) D ≫ snd _ _ ≫ evalPointed (pointChain j₀) (X.homSpace b d) =
        evalPointed pt (X.homSpace b d) := by
      rw [diagramPair, ← Category.assoc, lift_snd]
      exact evalPointed_restrict (pointChain j₀) (toPoint (chainShape B)) _
    rw [k, Functor.congr_hom (congrArg hoCat.map e) (lift₀ p ≫ lift₀ s)]
    simp [lift₀, eqToHom_map]
  · rw [Functor.map_preimage]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      Category.comp_id]

end HigherFusion.SplitColimits
