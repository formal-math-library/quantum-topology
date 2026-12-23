import Canon.Bridge.Proofs.Bord2.Presentation.Reduced.Flips
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Faithfulness.Unoriented.ThreeStrands

/-!
# Cups and unfolds have no loops

A loop of cusps at a left adjoint is the identity as soon as it is absorbed by the unit, and the
births of circles absorb loops, as pastings of cusps between powers of the circle are shuffles. So
the elbows and the unfolds of a point into three alternating ones have no loops.

## Main definitions

* `Canon.Bord2.Oriented.Reduced.Absorbs`: a 2-morphism is unchanged by loops at its target.

## Main results

* `Canon.Bord2.Oriented.Reduced.hasNoLoops_elbows`,
  `Canon.Bord2.Oriented.Reduced.hasNoLoops_unfolds`.
-/

noncomputable section

namespace Canon.Bord2.Oriented.Reduced

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalBicategory
  SymmetricMonoidalComputad SymmetricMonoidalPresentation SymmetricMonoidalPresentation.Free
  ClassCategory

section Exchanges

open MonoidalCategory

/-- The copairing of the first two factors, exchanged, is the turned copairing of the last two. -/
theorem exchanged_unfold {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]
    {A B : C} {c : 𝟙_ C ⟶ A ⊗ B} {c' : 𝟙_ C ⟶ B ⊗ A} (h : c ≫ (β_ A B).hom = c') :
    ((λ_ A).inv ≫ c ▷ A) ≫ alternateExchange A B =
      (ρ_ A).inv ≫ A ◁ c' ≫ (α_ A B A).inv := by
  subst h
  rw [alternateExchange_eq, Category.assoc, ← MonoidalCategory.comp_whiskerRight_assoc,
    BraidedCategory.braiding_naturality_left_assoc]
  simp [braiding_tensorUnit_left]

/-- A pairing behind a unitor beside its second factor is the unitor behind the pairing. -/
theorem beside_tail {C : Type*} [Category C] [MonoidalCategory C] {P W : C}
    (m : P ⊗ W ⟶ 𝟙_ C) :
    (α_ (𝟙_ C) P W).inv ≫ (λ_ P).hom ▷ W ≫ m = 𝟙_ C ◁ m ≫ (λ_ (𝟙_ C)).hom := by
  rw [MonoidalCategory.leftUnitor_naturality]
  simp

/-- A turned pairing, with a unit inserted and removed, is the pairing. -/
theorem beside_head {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C] {P W : C}
    (m : W ⊗ P ⟶ 𝟙_ C) :
    ((((β_ W P).hom ≫ (λ_ P).inv ▷ W) ≫ (α_ (𝟙_ C) P W).hom) ≫
      𝟙_ C ◁ ((β_ P W).hom ≫ m)) ≫ (λ_ (𝟙_ C)).hom = m := by
  simp only [Category.assoc, MonoidalCategory.leftUnitor_naturality]
  simp

end Exchanges

section Absorbing

variable {a b : reducedPresentation.Free} {f g : a ⟶ b} {η : f ⟶ g}

/-- Loops of cusps at the target of the 2-morphism do not change it. -/
def Absorbs (η : f ⟶ g) : Prop :=
  ∀ L : g ⟶ g, IsPastingOf cusps L → η ≫ L = η

/-- A conjugate of an absorbing 2-morphism absorbs. -/
theorem Absorbs.of_isConjugate (h : Absorbs η) {f' g' : a ⟶ b} {η' : f' ⟶ g'}
    (hc : IsConjugate cusps η' η) : Absorbs η' := by
  obtain ⟨i, j, -, hj, e⟩ := hc
  intro L hL
  have h' : η ≫ j.inv ≫ L ≫ j.hom = η := h _ (hj.inv.comp (hL.comp hj.hom))
  rw [← cancel_mono j.hom, Category.assoc]
  conv_lhs => rw [← Category.comp_id η', ← j.hom_inv_id]
  simp only [Category.assoc]
  rw [reassoc_of% e, h', ← e]

/-- A 2-morphism absorbs if its image under an injective operation preserving composites and
pastings does. -/
theorem Absorbs.of_injective {a' b' : reducedPresentation.Free} (F : (a ⟶ b) ⥤ (a' ⟶ b'))
    [F.Faithful] (hF : ∀ {f g : a ⟶ b} {θ : f ⟶ g}, IsPastingOf cusps θ →
      IsPastingOf cusps (F.map θ))
    (h : Absorbs (F.map η)) : Absorbs η := fun _ hL =>
  F.map_injective ((F.map_comp _ _).trans (h _ (hF hL)))

/-- A left adjoint whose unit absorbs has no loops. -/
theorem hasNoLoops_of_unit {c : a ⟶ b} {e : b ⟶ a} (adj : c ⊣ e) (h : Absorbs adj.unit) :
    HasNoLoops cusps c := fun θ hθ =>
  Unoriented.eq_of_whiskerRight_eq adj (by
    rw [h _ (hθ.whiskerRight e), id_whiskerRight, Category.comp_id])

/-- A right adjoint whose unit absorbs has no loops. -/
theorem hasNoLoops_of_unit' {c : a ⟶ b} {e : b ⟶ a} (adj : c ⊣ e) (h : Absorbs adj.unit) :
    HasNoLoops cusps e := fun θ hθ => by
  refine Unoriented.eq_of_whiskerLeft_eq adj.unit adj.counit ?_ ?_
  · calc _ = (ρ_ _).inv ≫ rightZigzag adj.unit adj.counit ≫ (λ_ _).hom := by
          dsimp [rightZigzag]; bicategory
      _ = _ := by rw [adj.right_triangle]; simp
  · rw [h _ (hθ.whiskerLeft c), Bicategory.whiskerLeft_id, Category.comp_id]

/-- A 2-morphism out of a composite of a right adjoint is determined behind its left adjoint,
after the unit. -/
theorem eq_of_whiskerLeft_comp_eq {B : Type*} [Bicategory B] {x y z : B} {c : x ⟶ y} {e : y ⟶ x}
    (adj : c ⊣ e) {u : x ⟶ z} {v : y ⟶ z} {τ τ' : e ≫ u ⟶ v}
    (w : adj.unit ▷ u ≫ (α_ c e u).hom ≫ c ◁ τ = adj.unit ▷ u ≫ (α_ c e u).hom ≫ c ◁ τ') :
    τ = τ' := by
  have key : ∀ χ : e ≫ u ⟶ v, χ = 𝟙 _ ⊗≫ e ◁ (adj.unit ▷ u ≫ (α_ c e u).hom ≫ c ◁ χ) ⊗≫
      adj.counit ▷ v ⊗≫ 𝟙 v := fun χ => by
    symm
    calc _ = 𝟙 _ ⊗≫ e ◁ adj.unit ▷ u ⊗≫ ((e ≫ c) ◁ χ ≫ adj.counit ▷ v) ⊗≫ 𝟙 v := by
          bicategory
      _ = 𝟙 _ ⊗≫ rightZigzag adj.unit adj.counit ▷ u ⊗≫ χ := by
          rw [whisker_exchange]; dsimp [rightZigzag]; bicategory
      _ = _ := by rw [adj.right_triangle]; bicategory
  rw [key τ, w, ← key]

end Absorbing

section Births

/-- The birth of a circle absorbs. -/
theorem absorbs_birth : Absorbs (genCell .circleBirth : 𝟙 _ ⟶ circle) := fun L hL => by
  obtain ⟨_, σ, hσ, e⟩ := exists_isShuffle_of_isPastingOf (a := 1) (b := 1)
    ((λ_ circle).hom ≫ L ≫ (λ_ circle).inv)
    ((isPastingIso_cohIso (.idComp circle)).hom.comp
      (hL.comp (isPastingIso_cohIso (.idComp circle)).inv))
  rw [eqToHom_refl, Category.comp_id, isShuffle_eq_refl hσ le_rfl, Iso.refl_hom] at e
  have e' : ((λ_ circle).hom ≫ L) ≫ (λ_ circle).inv = 𝟙 _ := (Category.assoc _ _ _).trans e
  rw [Iso.comp_inv_eq, Category.id_comp] at e'
  rw [(cancel_epi (λ_ circle).hom).1 (e'.trans (Category.comp_id _).symm), Category.comp_id]

/-- The elbows and the turned elbows have no loops. -/
theorem hasNoLoops_elbows :
    (HasNoLoops cusps evHom ∧ HasNoLoops cusps coevHom) ∧
      HasNoLoops cusps (braiding negPt posPt ≫ evHom) ∧
        HasNoLoops cusps (coevHom ≫ braiding posPt negPt) := by
  have he := hasNoLoops_of_unit' coevAdjunction absorbs_birth
  have hc := hasNoLoops_of_unit coevAdjunction absorbs_birth
  obtain ⟨i, -⟩ := exists_isPastingIso_of_cls (p := cusps)
    (f := braiding negPt posPt ≫ braiding posPt negPt) (g := 𝟙 _)
    (SymmetricCategory.symmetry (C := ClassCategory CuspFree) (letters .minus) (letters .plus))
  obtain ⟨j, hj⟩ := exists_isPastingIso_of_cls (p := cusps)
    (f := braiding posPt negPt ≫ braiding negPt posPt) (g := 𝟙 _)
    (SymmetricCategory.symmetry (C := ClassCategory CuspFree) (letters .plus) (letters .minus))
  refine ⟨⟨he, hc⟩, he.comp_left i hj, ?_⟩
  refine HasNoLoops.of_injective ?_ (fun θ => θ ▷ braiding negPt posPt)
    (fun θ θ' h => ?_) (id_whiskerRight _ _) (fun θ h => h.whiskerRight _)
  · exact hc.of_iso ((isPastingIso_cohIso (.compAssoc _ _ _)).symm.trans
      ((hj.whiskerLeft coevHom).trans (isPastingIso_cohIso (.compId _))))
  · exact whiskerRight_injective_of_iso i h

/-- The births beside an elbow absorb. -/
theorem absorbs_elbow_birth :
    Absorbs (evHom ◁ (genCell .circleBirth : 𝟙 _ ⟶ circle)) := fun L hL => by
  let u : 𝟙 (unit : reducedPresentation.Free) ⟶ circle := genCell .circleBirth
  let q : (𝟙 unit ≫ circle) ≫ circle ≅ coevHom ≫ evHom ≫ circle :=
    whiskerRightIso (λ_ circle) circle ≪≫ α_ coevHom evHom circle
  have hq : IsPastingIso cusps q :=
    ((isPastingIso_cohIso (.idComp circle)).whiskerRight circle).trans
      (isPastingIso_cohIso (.compAssoc coevHom evHom circle)).symm
  obtain ⟨_, σ, hσ, e⟩ := exists_isShuffle_of_isPastingOf (a := 2) (b := 2)
    (q.hom ≫ coevHom ◁ L ≫ q.inv) (hq.hom.comp ((hL.whiskerLeft _).comp hq.inv))
  rw [eqToHom_refl, Category.comp_id] at e
  let s : (𝟙 unit ≫ circle) ≫ circle ⟶ (𝟙 unit ≫ circle) ≫ circle := σ.hom
  have e' : q.hom ≫ coevHom ◁ L = s ≫ q.hom := by
    have e'' : (q.hom ≫ coevHom ◁ L) ≫ q.inv = s := (Category.assoc _ _ _).trans e
    rwa [Iso.comp_inv_eq] at e''
  let X := u ▷ 𝟙 _ ≫ circle ◁ u ≫ (λ_ circle).inv ▷ circle
  have hb : X ≫ s = X := by
    refine Eq.trans ?_ ((births_shuffle hσ).trans (Category.assoc _ _ _))
    simp only [X, Category.assoc]
    exact (Category.assoc _ _ _).symm
  have key : X ≫ q.hom =
      u ▷ 𝟙 _ ≫ (α_ coevHom evHom (𝟙 _)).hom ≫ coevHom ◁ (evHom ◁ u) := by
    simp [X, q]
  refine eq_of_whiskerLeft_comp_eq coevAdjunction ?_
  change u ▷ 𝟙 _ ≫ (α_ coevHom evHom (𝟙 _)).hom ≫ coevHom ◁ (evHom ◁ u ≫ L) =
    u ▷ 𝟙 _ ≫ (α_ coevHom evHom (𝟙 _)).hom ≫ coevHom ◁ (evHom ◁ u)
  rw [Bicategory.whiskerLeft_comp, ← reassoc_of% key, e', reassoc_of% hb, key]

end Births

section Beside

variable {w p : reducedPresentation.Free}

/-- A birth beside a point, paired, is a birth after the pairing. -/
theorem isConjugate_birth_beside (e : tensorObj w p ⟶ unit)
    {f g : (unit : reducedPresentation.Free) ⟶ unit} (η : f ⟶ g) :
    IsConjugate cusps
      (tensorHom₂ (𝟙 (𝟙 w))
          ((SymmetricMonoidalBicategoryData.leftUnitor p).inv ◁
            (tensorHom₂ η (𝟙 (𝟙 p)) ▷ (SymmetricMonoidalBicategoryData.leftUnitor p).hom)) ▷ e)
      (e ◁ η) := by
  let W : ClassCategory CuspFree := ⟨Free.mk w.word⟩
  let P : ClassCategory CuspFree := ⟨Free.mk p.word⟩
  let U := MonoidalCategoryStruct.tensorUnit (ClassCategory CuspFree)
  let li := (SymmetricMonoidalBicategoryData.leftUnitor p).inv
  let l := (SymmetricMonoidalBicategoryData.leftUnitor p).hom
  let tail : tensorObj (unit : reducedPresentation.Free) (tensorObj p w) ⟶ unit :=
    (SymmetricMonoidalBicategoryData.associator unit p w).inv ≫
      tensorHom l (𝟙 w) ≫ braiding p w ≫ e
  let e₁ : tensorObj p w ⟶ unit := braiding p w ≫ e
  let head : tensorObj w p ⟶ tensorObj (unit : reducedPresentation.Free) (tensorObj p w) :=
    (braiding w p ≫ tensorHom li (𝟙 w)) ≫
      (SymmetricMonoidalBicategoryData.associator unit p w).hom
  have htail : classOf cusps tail = classOf cusps
      (tensorHom (𝟙 (unit : reducedPresentation.Free)) e₁ ≫
        (SymmetricMonoidalBicategoryData.leftUnitor unit).hom) := by
    change (MonoidalCategoryStruct.associator U P W).inv ≫
        MonoidalCategoryStruct.whiskerRight (MonoidalCategoryStruct.leftUnitor P).hom W ≫
          classOf cusps e₁ =
      MonoidalCategoryStruct.whiskerLeft U (classOf cusps e₁) ≫
        (MonoidalCategoryStruct.leftUnitor U).hom
    exact beside_tail (C := ClassCategory CuspFree) (P := P) (W := W) (classOf cusps e₁)
  have hhead : classOf cusps
      ((head ≫ tensorHom (𝟙 (unit : reducedPresentation.Free)) e₁) ≫
        (SymmetricMonoidalBicategoryData.leftUnitor unit).hom) = classOf cusps e := by
    change ((((BraidedCategory.braiding W P).hom ≫
        MonoidalCategoryStruct.whiskerRight (MonoidalCategoryStruct.leftUnitor P).inv W) ≫
          (MonoidalCategoryStruct.associator U P W).hom) ≫
            MonoidalCategoryStruct.whiskerLeft U
              ((BraidedCategory.braiding P W).hom ≫ classOf cusps e)) ≫
        (MonoidalCategoryStruct.leftUnitor U).hom = classOf cusps e
    exact beside_head (C := ClassCategory CuspFree) (P := P) (W := W) (classOf cusps e)
  obtain ⟨i, hi⟩ := exists_isPastingIso_of_cls htail
  obtain ⟨j, hj⟩ := exists_isPastingIso_of_cls hhead
  let Y := tensorHom₂ η (𝟙 (𝟙 (tensorObj p w)))
  -- The birth leaves the point by the slide past the pairing.
  have h₁ : IsConjugate cusps (tensorHom₂ η (𝟙 (𝟙 (tensorObj p w))) ▷ tail)
      ((tensorHom (𝟙 (unit : reducedPresentation.Free)) e₁ ≫
        (SymmetricMonoidalBicategoryData.leftUnitor unit).hom) ◁ η) := by
    obtain ⟨k, hk⟩ : ∃ k : (SymmetricMonoidalBicategoryData.leftUnitor
          (unit : reducedPresentation.Free)).hom ≅
        (SymmetricMonoidalBicategoryData.rightUnitor (unit : reducedPresentation.Free)).inv,
        IsPastingIso cusps k := exists_isPastingIso_of_cls (p := cusps)
      (MonoidalCategory.unitors_equal (C := ClassCategory CuspFree))
    obtain ⟨r, hr⟩ : ∃ r : (SymmetricMonoidalBicategoryData.rightUnitor
          (unit : reducedPresentation.Free)).inv ≫
        (SymmetricMonoidalBicategoryData.rightUnitor (unit : reducedPresentation.Free)).hom ≅
          𝟙 _, IsPastingIso cusps r :=
      ⟨(SymmetricMonoidalBicategoryData.rightUnitor (unit : reducedPresentation.Free)).counit,
        isPastingIso_cohIso (.rightUnitorCounit .unit)⟩
    obtain ⟨r', hr'⟩ : ∃ r' : 𝟙 (unit : reducedPresentation.Free) ≅
        (SymmetricMonoidalBicategoryData.rightUnitor (unit : reducedPresentation.Free)).hom ≫
          (SymmetricMonoidalBicategoryData.rightUnitor (unit : reducedPresentation.Free)).inv,
        IsPastingIso cusps r' :=
      ⟨(SymmetricMonoidalBicategoryData.rightUnitor (unit : reducedPresentation.Free)).unit,
        isPastingIso_cohIso (.rightUnitorUnit .unit)⟩
    have h₀ : IsConjugate cusps
        (tensorHom₂ η (𝟙 (𝟙 (unit : reducedPresentation.Free))) ▷
          (SymmetricMonoidalBicategoryData.rightUnitor (unit : reducedPresentation.Free)).inv)
        ((SymmetricMonoidalBicategoryData.rightUnitor (unit : reducedPresentation.Free)).inv ◁
          η) :=
      (((IsConjugate.id_whiskerLeft _).symm.trans
        ((IsConjugate.congr_whiskerLeft hr.symm _).trans
          ((IsConjugate.comp_whiskerLeft _ _ _).trans
            ((IsConjugate.rightUnitor_whiskerRight η).symm.whiskerLeft _)))).whiskerRight _).trans
        ((IsConjugate.whisker_assoc _ _ _).trans
          (((IsConjugate.whiskerRight_comp _ _ _).trans
            ((IsConjugate.congr_whiskerRight _ hr'.symm).trans
              (IsConjugate.whiskerRight_id η))).whiskerLeft _))
    exact (IsConjugate.congr_whiskerRight _ hi).trans
      ((IsConjugate.whiskerRight_comp _ _ _).symm.trans
        (((IsConjugate.tensor_id_slide η e₁).symm.whiskerRight _).trans
          ((IsConjugate.whisker_assoc _ _ _).trans
            ((((IsConjugate.congr_whiskerRight _ hk).trans
              (h₀.trans (IsConjugate.congr_whiskerLeft hk.symm η)))).whiskerLeft _ |>.trans
              (IsConjugate.comp_whiskerLeft _ _ _).symm))))
  have h₃ : IsConjugate cusps
      (tensorHom₂ (li ◁ (tensorHom₂ η (𝟙 (𝟙 p)) ▷ l)) (𝟙 (𝟙 w)) ▷ (braiding p w ≫ e))
      (tensorHom li (𝟙 w) ◁ ((SymmetricMonoidalBicategoryData.associator unit p w).hom ◁
        (tensorHom₂ η (𝟙 (𝟙 (tensorObj p w))) ▷ tail))) :=
    (((IsConjugate.tensor_whiskerLeft li _ w).trans
      (((IsConjugate.tensor_whiskerRight _ l w).trans
        ((IsConjugate.tensor_id_id η p w).whiskerRight _)).whiskerLeft _)).whiskerRight _).trans
      ((IsConjugate.whisker_assoc _ _ _).trans
        (((IsConjugate.whiskerRight_comp _ _ _).trans
          ((IsConjugate.whiskerRight_comp _ _ _).trans
            (IsConjugate.whisker_assoc _ _ _))).whiskerLeft _))
  have h₂ : IsConjugate cusps
      (tensorHom₂ (𝟙 (𝟙 w)) (li ◁ (tensorHom₂ η (𝟙 (𝟙 p)) ▷ l)) ▷ e)
      (head ◁ (tensorHom₂ η (𝟙 (𝟙 (tensorObj p w))) ▷ tail)) := by
    refine ((IsConjugate.id_tensor (𝟙 w) _).whiskerRight e).trans ?_
    refine (IsConjugate.whiskerRight_comp _ _ _).trans ?_
    refine (IsConjugate.whisker_assoc _ _ _).trans ?_
    refine (h₃.whiskerLeft _).trans ?_
    exact (IsConjugate.comp_whiskerLeft _ _ _).symm.trans
      (IsConjugate.comp_whiskerLeft _ _ _).symm
  exact h₂.trans ((h₁.whiskerLeft head).trans
    ((IsConjugate.comp_whiskerLeft _ _ _).symm.trans
      ((IsConjugate.congr_whiskerLeft (isPastingIso_cohIso (.compAssoc _ _ _)) η).trans
        (IsConjugate.congr_whiskerLeft hj η))))

/-- A 2-morphism absorbs behind a pasted equivalence if it does. -/
theorem Absorbs.comp_left {a b c : reducedPresentation.Free} {k : a ⟶ b} {k' : b ⟶ a}
    (i : k ≫ k' ≅ 𝟙 a) {j : k' ≫ k ≅ 𝟙 b} (hj : IsPastingIso cusps j) {f g : b ⟶ c}
    {η : f ⟶ g} (h : Absorbs η) : Absorbs (k ◁ η) := fun L hL => by
  refine whiskerLeft_injective_of_iso i ?_
  rw [Bicategory.whiskerLeft_comp]
  exact Absorbs.of_isConjugate h
    ((IsConjugate.comp_whiskerLeft k' k η).symm.trans
      ((IsConjugate.congr_whiskerLeft hj η).trans (IsConjugate.id_whiskerLeft η)))
    _ (hL.whiskerLeft k')

/-- The births beside the turned evaluation absorb. -/
theorem absorbs_turnedElbow_birth :
    Absorbs ((braiding negPt posPt ≫ evHom) ◁ (genCell .circleBirth : 𝟙 _ ⟶ circle)) := by
  obtain ⟨i, -⟩ := exists_isPastingIso_of_cls (p := cusps)
    (f := braiding negPt posPt ≫ braiding posPt negPt) (g := 𝟙 _)
    (SymmetricCategory.symmetry (C := ClassCategory CuspFree) (letters .minus) (letters .plus))
  obtain ⟨j, hj⟩ := exists_isPastingIso_of_cls (p := cusps)
    (f := braiding posPt negPt ≫ braiding negPt posPt) (g := 𝟙 _)
    (SymmetricCategory.symmetry (C := ClassCategory CuspFree) (letters .plus) (letters .minus))
  exact (absorbs_elbow_birth.comp_left i hj).of_isConjugate (IsConjugate.comp_whiskerLeft _ _ _)

/-- The birth beside a point, between the unitors, absorbs if it does paired with a dual. -/
theorem absorbs_beside (d : DualData w)
    (h : Absorbs (d.ev ◁ (genCell .circleBirth : 𝟙 _ ⟶ circle))) :
    Absorbs (tensorHom₂ (genCell .circleBirth : 𝟙 _ ⟶ circle) (𝟙 (𝟙 d.dual))) := by
  let l := SymmetricMonoidalBicategoryData.leftUnitor d.dual
  let X := tensorHom₂ (genCell .circleBirth : 𝟙 _ ⟶ circle) (𝟙 (𝟙 d.dual))
  have := d.isEquivalence_evFunctor d.dual
  have hX : Absorbs (l.inv ◁ (X ▷ l.hom)) :=
    Absorbs.of_injective (d.evFunctor d.dual)
      (fun hθ => ((IsPastingOf.id _).tensor hθ).whiskerRight _)
      (h.of_isConjugate (isConjugate_birth_beside (f := 𝟙 _) (g := circle) d.ev
        (genCell .circleBirth)))
  intro L hL
  have e := hX _ ((hL.whiskerRight l.hom).whiskerLeft l.inv)
  rw [← Bicategory.whiskerLeft_comp, ← comp_whiskerRight] at e
  exact whiskerRight_injective_of_iso l.unit.symm (whiskerLeft_injective_of_iso l.unit.symm e)

end Beside

section Unfolds

/-- The unit of the adjunction of two elbows beside an identity is the birth beside it. -/
theorem isConjugate_unit_beside (x : reducedPresentation.Free) :
    IsConjugate cusps
      (BicatAdjunction.tensor coevAdjunction (Bicategory.Adjunction.id x)).unit
      (tensorHom₂ (genCell .circleBirth : 𝟙 _ ⟶ circle) (𝟙 (𝟙 x))) := by
  have e : (BicatAdjunction.tensor coevAdjunction (Bicategory.Adjunction.id x)).unit =
      (tensorId (unit : reducedPresentation.Free) x).inv ≫
        tensorHom₂ (genCell .circleBirth : 𝟙 _ ⟶ circle) (ρ_ (𝟙 x)).inv ≫
          (tensorComp coevHom (𝟙 x) evHom (𝟙 x)).inv := rfl
  rw [e]
  refine (isConjugate_pasting_comp
    (isPastingIso_cohIso (.tensorId (Word.unit) x.word)).hom _).trans
    ((isConjugate_comp_pasting
      (isPastingIso_cohIso (.tensorComp coevHom (𝟙 x) evHom (𝟙 x))).inv _).trans ?_)
  exact ⟨Iso.refl _, tensorIso (Iso.refl _) (ρ_ (𝟙 x)), .refl _,
    (IsPastingIso.refl _).tensor (isPastingIso_cohIso (.compId _)),
    ((HomFunctor.tensorHom₂_comp _ _ _ _).symm.trans (congrArg₂ (fun s t => tensorHom₂ s t)
      (Category.comp_id _) (ρ_ (𝟙 x)).inv_hom_id)).trans (Category.id_comp _).symm⟩

/-- A coevaluation beside a point has no loops. -/
theorem hasNoLoops_coev_beside :
    HasNoLoops cusps (tensorHom coevHom (𝟙 posPt)) ∧
      HasNoLoops cusps (tensorHom coevHom (𝟙 negPt)) :=
  ⟨hasNoLoops_of_unit _ ((absorbs_beside negDualData absorbs_turnedElbow_birth).of_isConjugate
      (isConjugate_unit_beside posPt)),
    hasNoLoops_of_unit _ ((absorbs_beside posDualData absorbs_elbow_birth).of_isConjugate
      (isConjugate_unit_beside negPt))⟩

/-- A 1-morphism before a pasted equivalence has no loops if it has none. -/
theorem hasNoLoops_comp_right {a b c : reducedPresentation.Free} {k : b ⟶ c} {k' : c ⟶ b}
    {i : k ≫ k' ≅ 𝟙 b} (hi : IsPastingIso cusps i) (j : k' ≫ k ≅ 𝟙 c) {f : a ⟶ b}
    (h : HasNoLoops cusps f) : HasNoLoops cusps (f ≫ k) := by
  refine HasNoLoops.of_injective (g := (f ≫ k) ≫ k') ?_ (fun θ => θ ▷ k')
    (fun θ θ' e => whiskerRight_injective_of_iso j e) (id_whiskerRight _ _)
    (fun θ hθ => hθ.whiskerRight _)
  exact h.of_iso ((isPastingIso_cohIso (.compAssoc _ _ _)).symm.trans
    ((hi.whiskerLeft f).trans (isPastingIso_cohIso (.compId _))))

/-- The unfolds of either point into three alternating points have no loops. -/
theorem hasNoLoops_unfolds :
    (HasNoLoops cusps (ElbowCells.unfoldLeft (a := posPt) (b := negPt) coevHom) ∧
      HasNoLoops cusps
        (ElbowCells.unfoldRight (a := posPt) (b := negPt) (coevHom ≫ braiding posPt negPt))) ∧
    HasNoLoops cusps
        (ElbowCells.unfoldLeft (a := negPt) (b := posPt) (coevHom ≫ braiding posPt negPt)) ∧
      HasNoLoops cusps (ElbowCells.unfoldRight (a := negPt) (b := posPt) coevHom) := by
  have front : ∀ {x y : reducedPresentation.Free}
      {f : tensorObj (unit : reducedPresentation.Free) x ⟶ y},
      HasNoLoops cusps f →
        HasNoLoops cusps ((SymmetricMonoidalBicategoryData.leftUnitor x).inv ≫ f) :=
    fun {x} _ _ h => h.comp_left (SymmetricMonoidalBicategoryData.leftUnitor x).counit
      (isPastingIso_cohIso (.leftUnitorUnit x.word)).symm
  obtain ⟨i₁, hi₁⟩ := exists_isPastingIso_of_cls (p := cusps)
    (f := outerExchange posPt negPt ≫ outerExchange posPt negPt) (g := 𝟙 _)
    (alternateExchange_twice (C := ClassCategory CuspFree) (letters .plus) (letters .minus))
  obtain ⟨i₂, hi₂⟩ := exists_isPastingIso_of_cls (p := cusps)
    (f := outerExchange negPt posPt ≫ outerExchange negPt posPt) (g := 𝟙 _)
    (alternateExchange_twice (C := ClassCategory CuspFree) (letters .minus) (letters .plus))
  obtain ⟨k, hk⟩ := exists_isPastingIso_of_cls (p := cusps)
    (f := tensorHom (braiding posPt negPt) (𝟙 negPt) ≫ tensorHom (braiding negPt posPt) (𝟙 negPt))
    (g := 𝟙 _) (by
      change MonoidalCategoryStruct.whiskerRight
          (BraidedCategory.braiding (letters .plus) (letters .minus)).hom (letters .minus) ≫
        MonoidalCategoryStruct.whiskerRight
          (BraidedCategory.braiding (letters .minus) (letters .plus)).hom (letters .minus) = 𝟙 _
      simp [← MonoidalCategory.comp_whiskerRight])
  obtain ⟨k', -⟩ := exists_isPastingIso_of_cls (p := cusps)
    (f := tensorHom (braiding negPt posPt) (𝟙 negPt) ≫ tensorHom (braiding posPt negPt) (𝟙 negPt))
    (g := 𝟙 _) (by
      change MonoidalCategoryStruct.whiskerRight
          (BraidedCategory.braiding (letters .minus) (letters .plus)).hom (letters .minus) ≫
        MonoidalCategoryStruct.whiskerRight
          (BraidedCategory.braiding (letters .plus) (letters .minus)).hom (letters .minus) = 𝟙 _
      simp [← MonoidalCategory.comp_whiskerRight])
  have hp := front hasNoLoops_coev_beside.1
  have hn : HasNoLoops cusps
      (ElbowCells.unfoldLeft (a := negPt) (b := posPt) (coevHom ≫ braiding posPt negPt)) := by
    refine HasNoLoops.of_cls (hasNoLoops_comp_right hk k' (front hasNoLoops_coev_beside.2)) ?_
    change (MonoidalCategoryStruct.leftUnitor (letters .minus)).inv ≫
        MonoidalCategoryStruct.whiskerRight
          (coevClass ≫ (BraidedCategory.braiding (letters .plus) (letters .minus)).hom)
          (letters .minus) =
      ((MonoidalCategoryStruct.leftUnitor (letters .minus)).inv ≫
        MonoidalCategoryStruct.whiskerRight coevClass (letters .minus)) ≫
          MonoidalCategoryStruct.whiskerRight
            (BraidedCategory.braiding (letters .plus) (letters .minus)).hom (letters .minus)
    simp
  refine ⟨⟨hp, ?_⟩, hn, ?_⟩
  · exact HasNoLoops.of_cls (hasNoLoops_comp_right hi₁ i₁ hp)
      (exchanged_unfold (C := ClassCategory CuspFree) (A := letters .plus) (B := letters .minus)
        (c := coevClass) rfl).symm
  · exact HasNoLoops.of_cls (hasNoLoops_comp_right hi₂ i₂ hn)
      (exchanged_unfold (C := ClassCategory CuspFree) (A := letters .minus) (B := letters .plus)
        (c := coevClass ≫ (BraidedCategory.braiding (letters .plus) (letters .minus)).hom)
        (c' := coevClass) (by simp)).symm

end Unfolds

end Canon.Bord2.Oriented.Reduced
