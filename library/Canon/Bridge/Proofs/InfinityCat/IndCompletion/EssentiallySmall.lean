import Canon.Bridge.Proofs.InfinityCat.DoubleDual.IndClosure
import Canon.Bridge.Proofs.InfinityCat.Equivalence.FullyFaithful
import Canon.Bridge.Proofs.InfinityCat.EquivalenceStronglyInitial
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.Invariance
import Canon.Bridge.Proofs.InfinityCat.Presheaves.RepresentableIso
import Canon.Bridge.Proofs.InfinityCat.Presheaves.RepresentableCompact
import Canon.Bridge.Proofs.InfinityCat.Presheaves.RestrictionInputs
import Canon.Bridge.Proofs.InfinityCat.Presheaves.YonedaExistence
import Canon.Lemmas.DerivedGeometry.AffineSheaves.InitialPoint
import Canon.Lemmas.InfinityCat.CatTransfer.Formulas
import Canon.Lemmas.InfinityCat.FamilyFibres
import Canon.Lemmas.InfinityCat.Monadicity.OppositeAdjunction
import Canon.Lemmas.InfinityCat.RightComplete.Restriction
import Canon.Lemmas.InfinityCat.TruthValuesPresentable

/-!
# The Ind-category of an essentially small infinity-category

An equivalence pulls representable presheaves back to representable ones, since the elements of
the pulled back presheaf are a base change of the elements along an equivalence.  So for an
infinity-category equivalent to a small one the Ind-category is the closure of the values of a
fully faithful map with compact values, and that map exhibits it as an Ind-completion.

See more: Lurie, *Higher topos theory*, Proposition 5.3.5.11.

## Main results

* `SSet.isPullback_comma_comp`: comma objects of a composite are base changes.
* `InfinityCat.isRepresentable_pre`: pullback of representables along equivalences.
* `InfinityCat.exists_isIndCompletion_indCategory_of_isEquivalence`: the Ind-completion of an
  essentially small infinity-category.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet
open MonoidalClosed (pre)
open scoped Cardinal

noncomputable section

namespace SSet

variable {E F F' B : SSet.{u}}

/-- The comma object of a composite is the base change of the comma object along the first
map. -/
theorem isPullback_comma_comp (p : E ⟶ B) (q : F ⟶ B) (g : F' ⟶ F) :
    ∃ t : comma p (g ≫ q) ⟶ comma p q,
      IsPullback t (comma.toProd p (g ≫ q) ≫ snd E F') (comma.toProd p q ≫ snd E F) g := by
  have H : (E ◁ g) ≫ ((p ≫ B.toEHomStdSimplexZero) ⊗ₘ (q ≫ B.toEHomStdSimplexZero)) =
      (p ≫ B.toEHomStdSimplexZero) ⊗ₘ ((g ≫ q) ≫ B.toEHomStdSimplexZero) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
      simp only [Category.assoc, tensorHom_fst, tensorHom_snd, whiskerLeft_fst_assoc,
        whiskerLeft_snd_assoc]
  have big : IsPullback (comma.toArrow p (g ≫ q)) (comma.toProd p (g ≫ q))
      (lift (B.evVertex 0) (B.evVertex 1))
      ((E ◁ g) ≫ ((p ≫ B.toEHomStdSimplexZero) ⊗ₘ (q ≫ B.toEHomStdSimplexZero))) :=
    H.symm ▸ IsPullback.of_hasPullback _ _
  have small : IsPullback (comma.toArrow p q) (comma.toProd p q)
      (lift (B.evVertex 0) (B.evVertex 1))
      ((p ≫ B.toEHomStdSimplexZero) ⊗ₘ (q ≫ B.toEHomStdSimplexZero)) :=
    IsPullback.of_hasPullback _ _
  obtain ⟨t, ht₁, ht₂⟩ : ∃ t : comma p (g ≫ q) ⟶ comma p q,
      t ≫ comma.toArrow p q = comma.toArrow p (g ≫ q) ∧
        t ≫ comma.toProd p q = comma.toProd p (g ≫ q) ≫ E ◁ g :=
    ⟨small.lift _ _ (big.w.trans (Category.assoc _ _ _).symm), small.lift_fst _ _ _,
      small.lift_snd _ _ _⟩
  have left : IsPullback t (comma.toProd p (g ≫ q)) (comma.toProd p q) (E ◁ g) :=
    IsPullback.of_right (by rw [ht₁]; exact big) ht₂ small
  exact ⟨t, left.paste_vert (InfinityCat.isPullback_snd_whiskerLeft E g).flip⟩

end SSet

namespace InfinityCat

variable {A B C : SSet.{w + 1}}

/-- A presheaf that is representable stays so when it is pulled back along an equivalence. -/
theorem isRepresentable_pre {g : A ⟶ B} (hg : IsEquivalence g) {F : (presheaves.{w} B) _⦋0⦌}
    (hF : SSet.presheaves.IsRepresentable F) :
    SSet.presheaves.IsRepresentable
      (((pre (opFunctor.map g)).app kanComplexNerve.{w}).app (op ⦋0⦌) F) := by
  have := SSet.kanComplexNerve_isQuasicategory.{w}
  have hgop : IsEquivalence (opFunctor.map g) := hg.op
  obtain ⟨hA, hB, G, h₁, h₂⟩ := id hgop
  have : Quasicategory B.op := hB
  have : Quasicategory A.op := hA
  let z : (Δ[0] : SSet.{w + 1}) ⟶ kanComplexNerve.{w} := SSet.const kanComplexNerve.point.{w}
  obtain ⟨t, ht⟩ := SSet.isPullback_comma_comp z (homOfVertex F) (opFunctor.map g)
  have hp := leftFibrations_comma_const_snd kanComplexNerve.point.{w} (homOfVertex F)
  have htE : IsEquivalence t :=
    ((isCoCartesianFibration_of_leftFibrations hp).exists_isEquivalence_lift_of_isPullback ht hgop
      h₂.symm).1
  have heq : SSet.presheaves.elements
      (((pre (opFunctor.map g)).app kanComplexNerve.{w}).app (op ⦋0⦌) F) =
      comma z (opFunctor.map g ≫ homOfVertex F) :=
    congrArg (comma z) (RightCompleteness.homOfVertex_pre (opFunctor.map g) F)
  obtain ⟨v, hv⟩ := hF
  obtain ⟨hX', hX, s, hts, hst⟩ := id htE
  have : Quasicategory (SSet.presheaves.elements F) := hX
  have hsE : IsEquivalence s := ⟨hX, hX', t, hst.symm, hts.symm⟩
  have hv' : IsStronglyInitial v := isStronglyInitial_of_isHomInitial hv
  -- `v` is isomorphic to the image of its image under the inverse
  obtain ⟨e⟩ := vertexIso_app_of_areNaturallyEquivalent hst.symm v
  obtain ⟨ε, hε⟩ := exists_isInvertibleEdge_of_iso (a := v) (b := t.app _ (s.app _ v)) e
  obtain ⟨I⟩ := IsInvertibleEdge.nonempty_invStruct hε
  have hi : IsStronglyInitial (s.app _ v) :=
    isStronglyInitial_of_isEquivalence htE (hv'.of_invStruct I)
  have : Quasicategory (comma z (opFunctor.map g ≫ homOfVertex F)) := hX'
  unfold SSet.presheaves.IsRepresentable
  rw [heq]
  exact ⟨s.app _ v, hi.isHomInitial⟩

/-- **The Ind-completion of an essentially small infinity-category** is its Ind-category. -/
theorem exists_isIndCompletion_indCategory_of_isEquivalence [∀ n, Small.{w} (A.obj n)] {φ : A ⟶ C}
    (hφ : IsEquivalence φ) :
    ∃ j : C ⟶ (indCategory C ℵ₀ Cardinal.isRegular_aleph0 : SSet.{w + 1}),
      IsIndCompletion.{w} j := by
  have := SSet.kanComplexNerve_isQuasicategory.{w}
  obtain ⟨hA, hC, G, h₁, h₂⟩ := id hφ
  have : Quasicategory A := hA
  have : Quasicategory C := hC
  have : Quasicategory C.op := JoyalHorn.quasicategory_op
  have : Quasicategory A.op := JoyalHorn.quasicategory_op
  have hG : IsEquivalence G := ⟨hC, hA, φ, h₂.symm, h₁.symm⟩
  obtain ⟨jA, hjA⟩ := InfinityFoundations.exists_isYonedaEmbedding A
  let R₁ : presheaves.{w} A ⟶ presheaves.{w} C :=
    (pre (opFunctor.map G)).app kanComplexNerve.{w}
  let R₀ : presheaves.{w} C ⟶ presheaves.{w} A :=
    (pre (opFunctor.map φ)).app kanComplexNerve.{w}
  have hR₁ : IsEquivalence R₁ := CatTransfer.isEquivalence_pre hG.op _
  let f : C ⟶ presheaves.{w} C := G ≫ jA ≫ R₁
  have hrep : ∀ c, SSet.presheaves.IsRepresentable (f.app _ c) := fun c =>
    isRepresentable_pre hG (InfinityFoundations.isRepresentable_app_of_isYonedaEmbedding hjA _)
  have hff : IsFullyFaithful f := isFullyFaithful_iff_isHomEquivalence.2 (SSet.IsHomEquivalence.comp
    (isFullyFaithful_iff_isHomEquivalence.1 hG.isFullyFaithful) (SSet.IsHomEquivalence.comp
      (isFullyFaithful_iff_isHomEquivalence.1
        (InfinityFoundations.isFullyFaithful_of_isYonedaEmbedding_small hjA))
      (isFullyFaithful_iff_isHomEquivalence.1 hR₁.isFullyFaithful)))
  have hcpt : ∀ c, SSet.IsCardinalCompact.{w} ℵ₀ (f.app _ c) := fun c =>
    hR₁.isCardinalCompact_app (isCardinalCompact_app_of_isYonedaEmbedding hjA le_rfl _)
  -- every representable presheaf is isomorphic to a value of `f`
  have hback : AreNaturallyEquivalent (R₀ ≫ R₁) (𝟙 (presheaves.{w} C)) := by
    obtain ⟨H, k₀, k₁, hH⟩ := h₂.op
    have h := (CatTransfer.areNaturallyEquivalent_pre (E := kanComplexNerve.{w}) H hH).symm
    rwa [k₀, k₁, opFunctor.map_id, opFunctor.map_comp, MonoidalClosed.pre_id, NatTrans.id_app,
      MonoidalClosed.pre_map, NatTrans.comp_app] at h
  have hgen : ∀ X, SSet.presheaves.IsRepresentable X →
      X ∈ filteredClosure.{w} (Set.range (f.app (op ⦋0⦌))) := by
    intro X hX
    obtain ⟨a, e₁, he₁⟩ :=
      exists_isInvertibleEdge_of_isRepresentable hjA (isRepresentable_pre hφ hX)
    have i₁ := nonempty_hoIso_of_edge _ (he₁.map R₁)
    have i₂ := vertexIso_app_of_areNaturallyEquivalent hback X
    have i₃ := vertexIso_app_of_areNaturallyEquivalent (h₁.comp_right (jA ≫ R₁)) a
    obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso (a := f.app _ (φ.app _ a)) (b := X)
      (i₃.some.symm ≪≫ i₁.some ≪≫ i₂.some)
    intro P hP hcl
    obtain ⟨c, hc, rfl⟩ := exists_isColimitCocone_point he
    refine hcl _ (fun n => ?_) _ c (SSet.isCardinalFiltered_point _) hc fun k => ?_
    · have : Subsingleton ((Δ[0] : SSet.{w + 1}).obj n) :=
        ⟨fun x y => SSet.yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
      infer_instance
    · rw [SSet.const_app_vertex]
      exact hP _ ⟨_, rfl⟩
  have hset : indCategory C ℵ₀ Cardinal.isRegular_aleph0 =
      fullSubcomplex (presheaves.{w} C) (filteredClosure.{w} (Set.range (f.app (op ⦋0⦌)))) := by
    unfold indCategory
    congr 1
    ext X
    exact ⟨fun h => h (· ∈ filteredClosure.{w} _) hgen fun K hK p c hKf hc hk =>
        coconeApex_mem_filteredClosure hK hKf hc hk,
      fun h P hP hcl => h P (by rintro _ ⟨c, rfl⟩; exact hP _ (hrep c)) hcl⟩
  rw [hset]
  obtain ⟨i, hi⟩ : ∃ i : C ⟶ (fullSubcomplex (presheaves.{w} C)
      (filteredClosure.{w} (Set.range (f.app (op ⦋0⦌)))) : SSet.{w + 1}),
      i ≫ (fullSubcomplex _ _).ι = f :=
    ⟨Subcomplex.lift f (range_le_fullSubcomplex f fun c => subset_filteredClosure ⟨c, rfl⟩),
      Subcomplex.lift_ι _ _⟩
  exact ⟨i, isIndCompletion_lift_filteredClosure
    (fun K hK p _ => hasSmallColimits_presheaves C K hK p) hff hcpt i hi⟩

end InfinityCat
