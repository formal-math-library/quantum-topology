import Canon.Lemmas.DerivedGeometry.MappingPrestack.MappingFibrationRestrict
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits

/-!
# Restriction to simplicial subsets of the base

For a left fibration `W` over a simplicial set `S`, restriction of maps over `S` along inclusions
of simplicial subsets is a trivial fibration for a composite, for the other inclusion of a
bicartesian square and, over a quasicategory, as soon as it is one on the arrows out of every
point.  This is the gluing and local-to-global step of descent for maps into a stack.

## Main results

* `InfinityCat.LeftLocalization.Restricts.comp`, `Restricts.of_comp`, `Restricts.of_comp_fst`:
  composites.
* `InfinityCat.LeftLocalization.Restricts.of_bicartSq`: gluing along an intersection.
* `InfinityCat.LeftLocalization.restricts_ι_of_points`: it is enough to test at every point.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open HomotopicalAlgebra SSet.modelCategoryQuillen SSet.ArrowRetraction

noncomputable section

namespace InfinityCat.LeftLocalization

variable {S : SSet.{u}} {X Y Z : Over S} {W : Over S}

/-- Restriction along a composite is the composite of the restrictions. -/
theorem restr_comp (j : X ⟶ Y) (k : Y ⟶ Z) (W : Over S) :
    restr k W ≫ restr j W = restr (j ≫ k) W :=
  precomp_comp W.hom k.left (Over.w k) j.left (Over.w j)

/-- Restriction along a composite is a trivial fibration when both restrictions are. -/
theorem Restricts.comp {j : X ⟶ Y} {k : Y ⟶ Z} (hj : Restricts j W) (hk : Restricts k W) :
    Restricts (j ≫ k) W := by
  unfold Restricts at hj hk ⊢
  rw [← restr_comp]
  exact MorphismProperty.comp_mem _ _ _ hk hj

/-- If restriction along `k` and along `j ≫ k` are trivial fibrations, so is the one along `j`. -/
theorem Restricts.of_comp {j : X ⟶ Y} [Mono j.left] {k : Y ⟶ Z} (hW : SSet.leftFibrations W.hom)
    (hk : Restricts k W) (hjk : Restricts (j ≫ k) W) : Restricts j W := by
  have : Fibration (restr j W) := hW.fibration_precomp j.left (Over.w j)
  refine TangleGeneral.rlp_monomorphisms_of_isWeakEquivalence (p := restr j W) ?_
  have h₁ : HigherCat.IsWeakEquivalence (restr k W) := CobordismLow.isWeakEquivalence_of_rlp
    fun i _ ↦ hk i (MorphismProperty.monomorphisms.infer_property i)
  have h₂ : HigherCat.IsWeakEquivalence (restr (j ≫ k) W) := CobordismLow.isWeakEquivalence_of_rlp
    fun i _ ↦ hjk i (MorphismProperty.monomorphisms.infer_property i)
  rw [← restr_comp] at h₂
  exact HigherCat.IsWeakEquivalence.of_comp_left h₁ h₂

/-- If restriction along `j` and along `j ≫ k` are trivial fibrations, so is the one along `k`. -/
theorem Restricts.of_comp_fst {j : X ⟶ Y} {k : Y ⟶ Z} [Mono k.left]
    (hW : SSet.leftFibrations W.hom) (hj : Restricts j W) (hjk : Restricts (j ≫ k) W) :
    Restricts k W := by
  have : Fibration (restr k W) := hW.fibration_precomp k.left (Over.w k)
  refine TangleGeneral.rlp_monomorphisms_of_isWeakEquivalence (p := restr k W) ?_
  have h₁ : HigherCat.IsWeakEquivalence (restr j W) := CobordismLow.isWeakEquivalence_of_rlp
    fun i _ ↦ hj i (MorphismProperty.monomorphisms.infer_property i)
  have h₂ : HigherCat.IsWeakEquivalence (restr (j ≫ k) W) := CobordismLow.isWeakEquivalence_of_rlp
    fun i _ ↦ hjk i (MorphismProperty.monomorphisms.infer_property i)
  rw [← restr_comp] at h₂
  exact HigherCat.IsWeakEquivalence.of_comp_right (g := restr j W) h₁ h₂

/-- Restriction being a trivial fibration is invariant under isomorphism of the map. -/
theorem Restricts.of_arrowIso {X' Y' : Over S} {j : X ⟶ Y} {j' : X' ⟶ Y'}
    (e : Arrow.mk j ≅ Arrow.mk j') (h : Restricts j W) : Restricts j' W := by
  have hiso : ∀ {A B : Over S} (f : A ≅ B), Restricts f.hom W := fun {A B} f ↦ by
    have : IsIso (restr f.hom W) := ⟨restr f.inv W, by
      rw [restr_comp, f.inv_hom_id]; exact precomp_id W.hom _ _ rfl, by
      rw [restr_comp, f.hom_inv_id]; exact precomp_id W.hom _ _ rfl⟩
    exact fun {P Q} a _ ↦ inferInstance
  let eX : X' ≅ X := (Arrow.leftFunc.mapIso e).symm
  let eY : Y' ≅ Y := (Arrow.rightFunc.mapIso e).symm
  have w : eX.hom ≫ j = j' ≫ eY.hom := e.inv.w
  have he : j' = eX.hom ≫ j ≫ eY.inv := by
    rw [reassoc_of% w, eY.hom_inv_id, Category.comp_id]
  rw [he]
  exact (hiso eX).comp (h.comp (hiso eY.symm))

section Subcomplex

variable {T : SSet.{u}} (p : T ⟶ S)

/-- A simplicial subset of a simplicial set over `S`, over `S`. -/
abbrev sub (A : T.Subcomplex) : Over S :=
  Over.mk (A.ι ≫ p)

/-- The inclusion of one simplicial subset in another, over `S`. -/
abbrev subInclusion {A B : T.Subcomplex} (h : A ≤ B) : sub p A ⟶ sub p B :=
  Over.homMk (SSet.Subcomplex.homOfLE h) rfl

/-- **Gluing.** In a bicartesian square of simplicial subsets, when restriction from one part to
the intersection is a trivial fibration, so is restriction from the union to the other part. -/
theorem Restricts.of_bicartSq {A₁ A₂ A₃ A₄ : T.Subcomplex}
    (sq : SSet.Subcomplex.BicartSq A₁ A₂ A₃ A₄) (h : Restricts (subInclusion p sq.le₁₃) W) :
    Restricts (subInclusion p sq.le₂₄) W := by
  intro P Q a ha
  refine hasLiftingProperty_restr _ _ _ fun u v hu hv huv ↦ ?_
  let i₁₃ : (A₁ : SSet.{u}) ⟶ (A₃ : SSet.{u}) := SSet.Subcomplex.homOfLE sq.le₁₃
  let i₁₂ : (A₁ : SSet.{u}) ⟶ (A₂ : SSet.{u}) := SSet.Subcomplex.homOfLE sq.le₁₂
  let i₂₄ : (A₂ : SSet.{u}) ⟶ (A₄ : SSet.{u}) := SSet.Subcomplex.homOfLE sq.le₂₄
  let i₃₄ : (A₃ : SSet.{u}) ⟶ (A₄ : SSet.{u}) := SSet.Subcomplex.homOfLE sq.le₃₄
  let u' : (A₄ : SSet.{u}) ⊗ P ⟶ W.left := u
  let v' : (A₂ : SSet.{u}) ⊗ Q ⟶ W.left := v
  have hu' : u' ≫ W.hom = fst _ _ ≫ A₄.ι ≫ p := hu
  have hv' : v' ≫ W.hom = fst _ _ ≫ A₂.ι ≫ p := hv
  have huv' : (i₂₄ ▷ P) ≫ u' = ((A₂ : SSet.{u}) ◁ a) ≫ v' := huv
  obtain ⟨w₃, hw, hwu, hwv⟩ := exists_extension (h a ha) ((i₃₄ ▷ P) ≫ u')
    ((i₁₂ ▷ Q) ≫ v')
    (by rw [Category.assoc, hu', whiskerRight_fst_assoc]; rfl)
    (by rw [Category.assoc, hv', whiskerRight_fst_assoc]; rfl)
    (by
      change (i₁₃ ▷ P) ≫ _ = ((A₁ : SSet.{u}) ◁ a) ≫ _
      rw [← comp_whiskerRight_assoc, whisker_exchange_assoc, ← huv',
        ← comp_whiskerRight_assoc]
      rfl)
  have po := (SSet.Subcomplex.BicartSq.isPushout sq).map (tensorRight Q)
  let w : (A₄ : SSet.{u}) ⊗ Q ⟶ W.left := po.desc v' w₃ hwv.symm
  have h₂ : (i₂₄ ▷ Q) ≫ w = v' := po.inl_desc _ _ _
  have h₃ : (i₃₄ ▷ Q) ≫ w = w₃ := po.inr_desc _ _ _
  refine ⟨w, po.hom_ext ?_ ?_, ?_, h₂⟩
  · change (i₂₄ ▷ Q) ≫ w ≫ W.hom = (i₂₄ ▷ Q) ≫ fst _ _ ≫ A₄.ι ≫ p
    rw [reassoc_of% h₂, hv', whiskerRight_fst_assoc]
    rfl
  · change (i₃₄ ▷ Q) ≫ w ≫ W.hom = (i₃₄ ▷ Q) ≫ fst _ _ ≫ A₄.ι ≫ p
    rw [reassoc_of% h₃, whiskerRight_fst_assoc]
    exact hw
  · refine ((SSet.Subcomplex.BicartSq.isPushout sq).map (tensorRight P)).hom_ext ?_ ?_
    · change (i₂₄ ▷ P) ≫ ((A₄ : SSet.{u}) ◁ a) ≫ w = (i₂₄ ▷ P) ≫ u'
      rw [← whisker_exchange_assoc, h₂, huv']
    · change (i₃₄ ▷ P) ≫ ((A₄ : SSet.{u}) ◁ a) ≫ w = (i₃₄ ▷ P) ≫ u'
      rw [← whisker_exchange_assoc, h₃]
      exact hwu

end Subcomplex

/-- The part of a map over a simplicial subset of its target is a base change of the inclusion. -/
theorem isPullback_fromPreimage {E T : SSet.{u}} (F : E ⟶ T) (R : T.Subcomplex) :
    IsPullback (R.preimage F).ι (R.fromPreimage F) F R.ι := by
  refine IsPullback.mk' (SSet.Subcomplex.fromPreimage_ι _ _).symm
    (fun _ _ _ h _ ↦ (cancel_mono (R.preimage F).ι).1 h) fun C u v h ↦ ?_
  have hu : SSet.Subcomplex.range u ≤ R.preimage F := by
    rintro m _ ⟨x, rfl⟩
    change F.app m (u.app m x) ∈ R.obj m
    exact Set.mem_of_eq_of_mem (ConcreteCategory.congr_hom (NatTrans.congr_app h m) x)
      (v.app m x).2
  refine ⟨SSet.Subcomplex.lift u hu, SSet.Subcomplex.lift_ι _ _, (cancel_mono R.ι).1 ?_⟩
  rw [Category.assoc, SSet.Subcomplex.fromPreimage_ι, ← Category.assoc,
    SSet.Subcomplex.lift_ι, h]

/-- **Descent from the points for simplicial subsets.** Over a quasicategory, restriction of maps
into a left fibration to a simplicial subset of the base is a trivial fibration when it is one, on
the arrows out of every point, to the arrows ending in the subset. -/
theorem restricts_ι_of_points [SSet.Quasicategory S] (R : S.Subcomplex)
    (hW : SSet.leftFibrations W.hom)
    (h : ∀ s : S _⦋0⦌, Restricts
      (subInclusion ((outgoingArrows S).obj (Over.mk (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S))).hom
        (le_top : R.preimage
          ((outgoingArrows S).obj (Over.mk (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S))).hom ≤ ⊤)) W) :
    Restricts (Over.homMk R.ι : Over.mk R.ι ⟶ Over.mk (𝟙 S)) W := by
  let j : Over.mk R.ι ⟶ Over.mk (𝟙 S) := Over.homMk R.ι
  have hpoints : ∀ s : S _⦋0⦌, Restricts ((mappingFibration.arrowsOutMap j).app
      (Over.mk (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S))) W := fun s ↦ by
    let t := ((outgoingArrows S).obj (Over.mk (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S))).hom
    refine Restricts.of_arrowIso ?_ (h s)
    have hR : IsPullback (R.preimage t).ι (R.fromPreimage t) t R.ι :=
      isPullback_fromPreimage t R
    refine Arrow.isoMk (Over.isoMk hR.isoPullback ?_)
      (Over.isoMk ((SSet.Subcomplex.topIso _).trans (asIso (pullback.fst t (𝟙 S))).symm) ?_) ?_
    · change hR.isoPullback.hom ≫ pullback.snd _ _ ≫ R.ι = (R.preimage t).ι ≫ t
      rw [IsPullback.isoPullback_hom_snd_assoc]
      rfl
    · change (SSet.Subcomplex.topIso _).hom ≫ inv (pullback.fst t (𝟙 S)) ≫ pullback.snd _ _ ≫ 𝟙 S = _
      rw [← pullback.condition]
      simp
      rfl
    · ext1
      rw [← cancel_mono (pullback.fst t (𝟙 S))]
      change (hR.isoPullback.hom ≫ pullback.lift _ _ _) ≫ pullback.fst t (𝟙 S) =
        (SSet.Subcomplex.homOfLE (le_top : R.preimage t ≤ ⊤) ≫ (SSet.Subcomplex.topIso _).hom ≫
          inv (pullback.fst t (𝟙 S))) ≫ pullback.fst _ _
      rw [Category.assoc]
      erw [pullback.lift_fst, IsPullback.isoPullback_hom_fst]
      simp
  have hp := mappingFibration.rlp_restrict_pairs j hW hpoints (Over.mk (𝟙 S))
    (fun _ _ i _ ↦ inferInstanceAs (HasLiftingProperty i (𝟙 S)))
  refine Restricts.of_arrowIso ?_ (j := (Over.homMk (mappingFibration.pairsEnd j (Over.mk (𝟙 S)))
    (mappingFibration.pairsEnd_hom j _) :
      Over.mk (pullback.snd (𝟙 S) R.ι ≫ R.ι) ⟶ Over.mk (pullback.snd (𝟙 S) (𝟙 S) ≫ 𝟙 S))) hp
  refine Arrow.isoMk (Over.isoMk (asIso (pullback.snd (𝟙 S) R.ι)) rfl)
    (Over.isoMk (asIso (pullback.snd (𝟙 S) (𝟙 S))) rfl) ?_
  ext1
  exact (pullback.lift_snd _ _ _).symm

end InfinityCat.LeftLocalization
