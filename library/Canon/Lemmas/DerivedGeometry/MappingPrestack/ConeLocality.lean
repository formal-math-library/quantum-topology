import Canon.Lemmas.DerivedGeometry.MappingPrestack.SieveTransport

/-!
# Locality of the mapping object along a map

Restriction of maps into the mapping object of `N` and `W` along a monomorphism `g` over the base
is a trivial fibration when restriction along the product of the arrows out of `g` with `N` is one
on maps into `W`.  For a left fibration `N` this may be tested at the images of the points of `N`:
there one has to restrict along the base change of `g`.  This is why maps into a stack form a
stack.

## Main results

* `InfinityCat.LeftLocalization.restricts_mappingFibration`: the adjunction.
* `InfinityCat.LeftLocalization.restricts_of_points`: a monomorphism may be tested at the points.
* `InfinityCat.LeftLocalization.restricts_pullback_of_points`: base change along a left fibration.
* `InfinityCat.LeftLocalization.restricts_mappingFibration_of_points`: locality of mapping objects.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open HomotopicalAlgebra SSet.modelCategoryQuillen SSet.ArrowRetraction

noncomputable section

namespace InfinityCat.LeftLocalization

open mappingFibration

variable {S X : SSet.{u}} {N W K K' : Over S}

/-- Splitting is natural in the point of the product. -/
theorem arrowTriplesMap_whiskerRight_splitTriples (g : K ⟶ K') {Z : SSet.{u}} (z : Z ⟶ S)
    (P : SSet.{u}) :
    arrowTriplesMap (g.left ▷ P) (q := fst K'.left P ≫ K'.hom) (q' := fst K.left P ≫ K.hom)
        ((whiskerRight_fst_assoc _ _ _).trans (congrArg (fst K.left P ≫ ·) (Over.w g))) z ≫
        splitTriples K'.hom z P =
      splitTriples K.hom z P ≫ (arrowTriplesMap g.left (Over.w g) z ▷ P) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, splitTriples_fst, Category.assoc, whiskerRight_fst,
      ← Category.assoc (splitTriples K.hom z P), splitTriples_fst, arrowTriplesMap_comp,
      arrowTriplesMap_comp]
    congr 1
  · rw [Category.assoc, splitTriples_snd, Category.assoc (splitTriples K.hom z P),
      whiskerRight_snd, splitTriples_snd]
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ snd K'.left P)
      (arrowTriplesMap_point (g.left ▷ P) _ z))).trans ((Category.assoc _ _ _).trans
        (congrArg (triplePoint (fst K.left P ≫ K.hom) z ≫ ·) (whiskerRight_snd _ _)))

/-- **The adjunction.** If restriction along the arrows out of `g` with ends in `N` is a trivial
fibration on maps into `W`, so is restriction along `g` on maps into their mapping object. -/
theorem restricts_mappingFibration (g : K ⟶ K') (h : Restricts ((arrowsOut N).map g) W) :
    Restricts g (mappingFibration N W) := by
  intro P Q a ha
  have := h a ha
  refine hasLiftingProperty_restr _ _ _ fun u v hu hv huv ↦ ?_
  let TK (K : Over S) (P : SSet.{u}) : Over S := Over.mk (fst K.left P ≫ K.hom)
  let fu : TK K' P ⟶ mappingFibration N W := Over.homMk u hu
  let fv : TK K Q ⟶ mappingFibration N W := Over.homMk v hv
  let gP : TK K P ⟶ TK K' P := Over.homMk (g.left ▷ P)
    ((whiskerRight_fst_assoc _ _ _).trans (congrArg (fst K.left P ≫ ·) (Over.w g)))
  let gQ : TK K Q ⟶ TK K' Q := Over.homMk (g.left ▷ Q)
    ((whiskerRight_fst_assoc _ _ _).trans (congrArg (fst K.left Q ≫ ·) (Over.w g)))
  let aK (K : Over S) : TK K P ⟶ TK K Q :=
    Over.homMk (K.left ◁ a) (whiskerLeft_fst_assoc _ _ _)
  have e : arrowTriplesMap gP.left (Over.w gP) N.hom ≫ adjunctMap fu =
      arrowTriplesMap (aK K).left (Over.w (aK K)) N.hom ≫ adjunctMap fv :=
    (adjunctMap_comp gP fu).symm.trans
      ((congrArg adjunctMap (Over.OverMorphism.ext huv : gP ≫ fu = aK K ≫ fv)).trans
        (adjunctMap_comp (aK K) fv))
  have hleft := arrowsOut_map_left_eq N g
  have huv' : (((arrowsOut N).map g).left ▷ P) ≫ productAdjunct K' u hu =
      (arrowTriples K.hom N.hom ◁ a) ≫ productAdjunct K v hv := by
    rw [hleft]
    refine product_hom_ext (T := K) (N := N) ?_
    refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ productAdjunct K' u hu)
      (arrowTriplesMap_whiskerRight_splitTriples g N.hom P).symm).trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (splitTriples_productAdjunct K' u hu))))).trans (e.trans ?_)
    exact (congrArg (_ ≫ ·) (splitTriples_productAdjunct K v hv).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ productAdjunct K v hv)
        (arrowTriplesMap_whiskerLeft_splitTriples K.hom N.hom a)).trans (Category.assoc _ _ _)))
  obtain ⟨w, hw, hwu, hwv⟩ := exists_extension (j := (arrowsOut N).map g) this
    (productAdjunct K' u hu) (productAdjunct K v hv) (productAdjunct_hom K' u hu)
    (productAdjunct_hom K v hv) huv'
  rw [hleft] at hwv
  let r : (arrowsOut N).obj (TK K' Q) ⟶ W := Over.homMk (splitTriples K'.hom N.hom Q ≫ w) (by
    rw [Category.assoc]
    exact (congrArg (splitTriples K'.hom N.hom Q ≫ ·) hw).trans (splitTriples_hom _ _ _))
  refine ⟨(ofAdjunct r).left, Over.w (ofAdjunct r),
    congrArg CommaMorphism.left (hom_ext_adjunctMap (f := aK K' ≫ ofAdjunct r) (g := fu) ?_),
    congrArg CommaMorphism.left (hom_ext_adjunctMap (f := gQ ≫ ofAdjunct r) (g := fv) ?_)⟩
  · rw [adjunctMap_comp, adjunctMap_ofAdjunct, ← splitTriples_productAdjunct K' u hu, ← hwu]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ w)
      (arrowTriplesMap_whiskerLeft_splitTriples K'.hom N.hom a)).trans (Category.assoc _ _ _))
  · rw [adjunctMap_comp, adjunctMap_ofAdjunct, ← splitTriples_productAdjunct K v hv, ← hwv]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ w)
      (arrowTriplesMap_whiskerRight_splitTriples g N.hom Q)).trans (Category.assoc _ _ _))

/-- **Descent from the points.** Over a quasicategory, restriction along a monomorphism is a
trivial fibration on maps into a left fibration when it is one at every point of the base. -/
theorem restricts_of_points [SSet.Quasicategory S] (j : K ⟶ K') [Mono j.left]
    (hW : SSet.leftFibrations W.hom)
    (h : ∀ s : S _⦋0⦌, Restricts ((arrowsOutMap j).app
      (Over.mk (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S))) W) :
    Restricts j W := by
  have hp := rlp_restrict_pairs j hW h (Over.mk (𝟙 S))
    (fun _ _ i _ ↦ inferInstanceAs (HasLiftingProperty i (𝟙 S)))
  refine Restricts.of_arrowIso ?_ (j := (Over.homMk (pairsEnd j (Over.mk (𝟙 S)))
    (pairsEnd_hom j _) :
      Over.mk (pullback.snd (𝟙 S) K.hom ≫ K.hom) ⟶
        Over.mk (pullback.snd (𝟙 S) K'.hom ≫ K'.hom))) hp
  refine Arrow.isoMk (Over.isoMk (asIso (pullback.snd (𝟙 S) K.hom)) rfl)
    (Over.isoMk (asIso (pullback.snd (𝟙 S) K'.hom)) rfl) ?_
  ext1
  exact (pullback.lift_snd _ _ _).symm

/-- Restriction depends only on the underlying map and the maps to the base. -/
theorem restricts_congr {A E : SSet.{u}} {i : A ⟶ E} {a a' : A ⟶ S} {b b' : E ⟶ S}
    (w : i ≫ b = a) (ha : a = a') (hb : b = b')
    (h : Restricts (Over.homMk i w : Over.mk a ⟶ Over.mk b) W) :
    Restricts (Over.homMk i (by subst ha hb; exact w) : Over.mk a' ⟶ Over.mk b') W := by
  subst ha hb
  exact h

/-- Restriction stays a trivial fibration on pulling a monomorphism back along a trivial
fibration. -/
theorem restricts_of_isPullback {E E' A A' : SSet.{u}} (q : E ⟶ S) {i : A ⟶ E} [Mono i]
    {i' : A' ⟶ E'} {ψ : E' ⟶ E} {ψ' : A' ⟶ A} (sq : IsPullback ψ' i' i ψ)
    (hψ : (MorphismProperty.monomorphisms SSet.{u}).rlp ψ) (hW : SSet.leftFibrations W.hom)
    (h : Restricts (Over.homMk i rfl : Over.mk (i ≫ q) ⟶ Over.mk q) W) :
    Restricts (Over.homMk i' rfl : Over.mk (i' ≫ ψ ≫ q) ⟶ Over.mk (ψ ≫ q)) W := by
  let R := SSet.Subcomplex.range i
  have hR : Restricts (subι q R) W := Restricts.of_arrowIso
    (Arrow.isoMk (Over.isoMk (asIso (SSet.Subcomplex.toRange i)) rfl : Over.mk (i ≫ q) ≅ sub q R)
      (Iso.refl _) (by ext1; exact (SSet.Subcomplex.toRange_ι i).trans (Category.comp_id i).symm)) h
  have sq' : IsPullback (R.fromPreimage ψ ≫ inv (SSet.Subcomplex.toRange i)) (R.preimage ψ).ι i ψ :=
    (isPullback_fromPreimage ψ R).flip.of_iso (Iso.refl _) (asIso (SSet.Subcomplex.toRange i)).symm
      (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp [R]) (by simp)
  refine Restricts.of_arrowIso ?_ (restricts_preimage_of_rlp q ψ hψ R hW hR)
  refine Arrow.isoMk (Over.isoMk (sq'.isoIsPullback _ _ sq) ?_) (Iso.refl _) ?_
  · exact sq'.isoIsPullback_hom_snd_assoc _ _ sq _
  · ext1
    exact sq'.isoIsPullback_hom_snd _ _ sq

/-- The base change of a map over `S` along `p`, pushed forward to `S` again. -/
abbrev pushPull (p : X ⟶ S) : Over S ⥤ Over S :=
  Over.pullback p ⋙ Over.map p

/-- **Base change along a left fibration.** Restriction along the base change of a monomorphism
`g` by a left fibration `p` is a trivial fibration when, at the image of every point, restriction
along the arrows out of that point into `g` is one. -/
theorem restricts_pullback_of_points [SSet.Quasicategory S] {p : X ⟶ S}
    (hp : SSet.leftFibrations p) (g : K ⟶ K') [Mono g.left] (hW : SSet.leftFibrations W.hom)
    (h : ∀ x : X _⦋0⦌, Restricts ((arrowsOutMap g).app
      (Over.mk (SSet.const (p.app _ x) : (Δ[0] : SSet.{u}) ⟶ S))) W) :
    Restricts ((pushPull p).map g) W := by
  have := hp.innerFibration
  have : SSet.Quasicategory X := SSet.quasicategory_of_innerFibration p
  let W' : Over X := Over.mk (pullback.snd W.hom p)
  have hW' : SSet.leftFibrations W'.hom :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
      (IsPullback.of_hasPullback W.hom p) hW
  let M : Over X := (Over.pullback p).obj K
  let M' : Over X := (Over.pullback p).obj K'
  let j : M ⟶ M' := (Over.pullback p).map g
  have : Mono j.left := ⟨fun a b e ↦ pullback.hom_ext ((cancel_mono g.left).1 (by
      have e' := e =≫ pullback.fst K'.hom p
      simp only [j, Over.pullback_map_left, Category.assoc, pullback.lift_fst] at e'
      exact (Category.assoc _ _ _).trans (e'.trans (Category.assoc _ _ _).symm))) (by
      have e' := e =≫ pullback.snd K'.hom p
      simp only [j, Over.pullback_map_left, Category.assoc, pullback.lift_snd] at e'
      exact e')⟩
  refine (restricts_over_pullback_iff j).1 (restricts_of_points j hW' fun x ↦ ?_)
  rw [restricts_over_pullback_iff]
  let A := pullback (sliceEnd (p.app _ x)) K.hom
  let E := pullback (sliceEnd (p.app _ x)) K'.hom
  have w : ∀ K : Over S, (pullback.fst (sliceEnd x) ((Over.pullback p).obj K).hom ≫ sliceMap p x) ≫
      sliceEnd (p.app _ x) = (pullback.snd _ _ ≫ pullback.fst K.hom p) ≫ K.hom := fun K ↦ by
    rw [Category.assoc, sliceMap_sliceEnd, pullback.condition_assoc, Category.assoc]
    exact congrArg (pullback.snd (sliceEnd x) ((Over.pullback p).obj K).hom ≫ ·)
      pullback.condition.symm
  have hsq : ∀ K : Over S, IsPullback (pullback.lift _ _ (w K))
      (pullback.fst (sliceEnd x) ((Over.pullback p).obj K).hom)
      (pullback.fst (sliceEnd (p.app _ x)) K.hom) (sliceMap p x) := fun K ↦ by
    refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _)
      (IsPullback.of_hasPullback (sliceEnd (p.app _ x)) K.hom).flip
    rw [sliceMap_sliceEnd, pullback.lift_snd]
    exact (IsPullback.of_hasPullback (sliceEnd x) _).flip.paste_horiz
      (IsPullback.of_hasPullback K.hom p)
  let ψ : pullback (sliceEnd x) M'.hom ⟶ E := pullback.lift _ _ (w K')
  have sq := hsq K'
  have hψ : (MorphismProperty.monomorphisms SSet.{u}).rlp ψ :=
    MorphismProperty.of_isPullback sq.flip (rlp_sliceMap (p := p) hp x)
  let i : A ⟶ E := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ g.left)
    (by rw [Category.assoc, Over.w g, pullback.condition])
  have : Mono i := ⟨fun a b e ↦ pullback.hom_ext (by
      have e' := e =≫ pullback.fst (sliceEnd (p.app _ x)) K'.hom
      simp only [i, Category.assoc, pullback.lift_fst] at e'
      exact e') ((cancel_mono g.left).1 (by
      have e' := e =≫ pullback.snd (sliceEnd (p.app _ x)) K'.hom
      simp only [i, Category.assoc, pullback.lift_snd] at e'
      exact (Category.assoc _ _ _).trans (e'.trans (Category.assoc _ _ _).symm)))⟩
  let i' : pullback (sliceEnd x) M.hom ⟶ pullback (sliceEnd x) M'.hom :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ j.left)
      (by rw [Category.assoc, Over.w j, pullback.condition])
  have := restricts_of_isPullback (W := W) (pullback.snd _ _ ≫ K'.hom) (ψ := ψ) (i := i) (i' := i')
    (ψ' := pullback.lift _ _ (w K))
    ?_ hψ hW ?_
  · refine restricts_congr _ ?_ ?_ this
    · change i' ≫ ψ ≫ pullback.snd _ _ ≫ K'.hom = (pullback.snd (sliceEnd x) M.hom ≫ M.hom) ≫ p
      simp only [ψ, i', Category.assoc, pullback.lift_snd_assoc]
      erw [pullback.lift_snd_assoc]
      simp only [Category.assoc]
      rw [← reassoc_of% (Over.w j)]
      exact congrArg (pullback.snd (sliceEnd x) M.hom ≫ ·)
        (congrArg (j.left ≫ ·) pullback.condition)
    · change ψ ≫ pullback.snd _ _ ≫ K'.hom = (pullback.snd (sliceEnd x) M'.hom ≫ M'.hom) ≫ p
      rw [pullback.lift_snd_assoc, Category.assoc, Category.assoc]
      exact congrArg (pullback.snd (sliceEnd x) M'.hom ≫ ·) pullback.condition
  · refine IsPullback.of_bot (v₂₁ := pullback.fst (sliceEnd x) M'.hom) ?_ ?_ sq
    · rw [show i' ≫ pullback.fst (sliceEnd x) M'.hom = pullback.fst _ _ from pullback.lift_fst _ _ _,
        show i ≫ pullback.fst _ _ = pullback.fst _ _ from pullback.lift_fst _ _ _]
      exact hsq K
    · refine pullback.hom_ext ?_ ?_
      · simp only [ψ, i, i', Category.assoc, pullback.lift_fst]
        erw [pullback.lift_fst_assoc]
      · simp only [ψ, i, i', Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
        erw [pullback.lift_snd_assoc]
        rw [Category.assoc, show j.left ≫ pullback.fst K'.hom p = pullback.fst K.hom p ≫ g.left by
          simp only [j, Over.pullback_map_left, pullback.lift_fst]]
  · refine restricts_congr (a := pullback.snd _ _ ≫ K.hom) (b := pullback.snd _ _ ≫ K'.hom)
      (by rw [pullback.lift_snd_assoc, Category.assoc, Over.w g]) ?_ rfl (h x)
    rw [pullback.lift_snd_assoc, Category.assoc, Over.w g]

/-- **Locality of mapping objects.** For a left fibration `N` over a quasicategory, restriction
along a monomorphism `g` is a trivial fibration on maps into the mapping object of `N` and a left
fibration `W` when, at the image of every point of `N`, restriction along the arrows out of that
point into the arrows out of `g` is one on maps into `W`. -/
theorem restricts_mappingFibration_of_points [SSet.Quasicategory S]
    (hN : SSet.leftFibrations N.hom) (g : K ⟶ K') [Mono g.left] (hW : SSet.leftFibrations W.hom)
    (h : ∀ z : N.left _⦋0⦌, Restricts ((arrowsOutMap ((outgoingArrows S).map g)).app
      (Over.mk (SSet.const (N.hom.app _ z) : (Δ[0] : SSet.{u}) ⟶ S))) W) :
    Restricts g (mappingFibration N W) := by
  have : Mono ((outgoingArrows S).map g).left := by
    refine ⟨fun a b e ↦ pullback.hom_ext ((cancel_mono g.left).1 ?_) ?_⟩
    · have e' := e =≫ pullback.fst K'.hom (arrowSource S)
      simp only [outgoingArrows, Functor.comp_map, Over.map_map_left, Over.pullback_map_left,
        Category.assoc, pullback.lift_fst] at e'
      exact (Category.assoc _ _ _).trans (e'.trans (Category.assoc _ _ _).symm)
    · have e' := e =≫ pullback.snd K'.hom (arrowSource S)
      simp only [outgoingArrows, Functor.comp_map, Over.map_map_left, Over.pullback_map_left,
        Category.assoc, pullback.lift_snd] at e'
      exact e'
  exact restricts_mappingFibration g
    (restricts_pullback_of_points hN ((outgoingArrows S).map g) hW h)

end InfinityCat.LeftLocalization
