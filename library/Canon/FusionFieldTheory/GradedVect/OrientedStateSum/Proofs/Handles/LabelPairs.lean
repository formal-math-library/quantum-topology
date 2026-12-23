/-
Pairs of morphisms of labels of circles, folded.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.LabelFold

/-!
# Pairs of morphisms folded

At any dimension the labels of two circles are pairs of labels of a circle and their fold is,
naturally, the composite of the two projections.  So if a morphism from a label `c` to the
identity is, whiskered by `c`, a split epimorphism and one back a split monomorphism, there are
morphisms of two labels of two circles over those two morphisms, beside isomorphisms at `c`, whose
folds are a split epimorphism and a split monomorphism.

## Main results

* `FusionFieldTheory.Handles.isEquivalence_labelPair`: **labels of two circles are pairs.**
* `FusionFieldTheory.Handles.isSplitMono_unit_whiskerRight`,
  `FusionFieldTheory.Handles.isSplitEpi_counit_whiskerRight`: units and counits of adjunctions,
  whiskered by the composite of the adjoints, split.
* `FusionFieldTheory.Handles.exists_foldPair`: **folds of pairs split.**
-/

universe u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace FusionFieldTheory.Handles

open HigherCat NUpleSimplicialSpace Core Dualizable CobordismLow.DimensionTwo.DualPart
open scoped CategoryTheory.Bicategory

/-- Whiskered morphisms that are conjugate, by objects that are isomorphic, split alike. -/
theorem isSplit_whiskerRight_of_conj {T : Type*} [Bicategory T] {a : T} {C : Type*} [Category* C]
    (E : C ⥤ (a ⟶ a)) {x x' y y' c c' : C} {f : x ⟶ x'} {g : y ⟶ y'} (γ : x ≅ y) (γ' : x' ≅ y')
    (β : c ≅ c') (h : f ≫ γ'.hom = γ.hom ≫ g) :
    (IsSplitEpi (E.map g ▷ E.obj c') → IsSplitEpi (E.map f ▷ E.obj c)) ∧
      (IsSplitMono (E.map g ▷ E.obj c') → IsSplitMono (E.map f ▷ E.obj c)) := by
  have key : E.map f ▷ E.obj c =
      ((E.map γ.hom ▷ E.obj c ≫ E.obj y ◁ E.map β.hom) ≫ E.map g ▷ E.obj c') ≫
        E.obj y' ◁ E.map β.inv ≫ E.map γ'.inv ▷ E.obj c := by
    rw [(Iso.eq_comp_inv γ').2 h]
    simp [Bicategory.whisker_exchange_assoc, ← Bicategory.whiskerLeft_comp_assoc,
      ← Functor.map_comp, ← Bicategory.comp_whiskerRight]
  refine ⟨fun hg => ?_, fun hg => ?_⟩ <;> rw [key] <;> infer_instance

/-- Where a composite is naturally the image of a functor that reflects splittings, a pair whose
second part is an isomorphism folds to a split epimorphism or monomorphism as soon as the first,
whiskered, is one. -/
theorem isSplit_map_of_comp {T : Type*} [Bicategory T] {a : T} {C₂ C : Type*} [Category* C₂]
    [Category* C] (E : C ⥤ (a ⟶ a)) [E.Full] [E.Faithful] {p₀ p₁ F : C₂ ⥤ C}
    (κ : p₀.prod' p₁ ⋙ E.prod E ⋙ compBifunctor a a a ≅ F ⋙ E) {z z' : C₂} (φ : z ⟶ z')
    [IsIso (p₁.map φ)] :
    (IsSplitEpi (E.map (p₀.map φ) ▷ E.obj (p₁.obj z)) → IsSplitEpi (F.map φ)) ∧
      (IsSplitMono (E.map (p₀.map φ) ▷ E.obj (p₁.obj z)) → IsSplitMono (F.map φ)) := by
  have h : E.map (F.map φ) = κ.inv.app z ≫
      (E.map (p₀.map φ) ▷ E.obj (p₁.obj z) ≫ E.obj (p₀.obj z') ◁ E.map (p₁.map φ)) ≫
        κ.hom.app z' :=
    (NatIso.naturality_1 κ φ).symm
  refine ⟨fun hφ => ?_, fun hφ => ?_⟩
  · have : IsSplitEpi (E.map (p₀.map φ) ▷ E.obj (p₁.obj z) ≫
        E.obj (p₀.obj z') ◁ E.map (p₁.map φ)) := inferInstance
    have h₁ : IsSplitEpi (E.map (F.map φ)) := by
      rw [h]
      exact IsSplitEpi.mk' ((@IsSplitEpi.of_iso _ _ _ _ _ (κ.app z).isIso_inv).exists_splitEpi.some.comp
        (this.exists_splitEpi.some.comp
          (@IsSplitEpi.of_iso _ _ _ _ _ (κ.app z').isIso_hom).exists_splitEpi.some))
    obtain ⟨⟨r, hr⟩⟩ := h₁.exists_splitEpi
    exact IsSplitEpi.mk' ⟨E.preimage r, E.map_injective (by simp [hr])⟩
  · have : IsSplitMono (E.map (p₀.map φ) ▷ E.obj (p₁.obj z) ≫
        E.obj (p₀.obj z') ◁ E.map (p₁.map φ)) := inferInstance
    have h₁ : IsSplitMono (E.map (F.map φ)) := by
      rw [h]
      exact IsSplitMono.mk' ((@IsSplitMono.of_iso _ _ _ _ _ (κ.app z).isIso_inv).exists_splitMono.some.comp
        (this.exists_splitMono.some.comp
          (@IsSplitMono.of_iso _ _ _ _ _ (κ.app z').isIso_hom).exists_splitMono.some))
    obtain ⟨⟨r, hr⟩⟩ := h₁.exists_splitMono
    exact IsSplitMono.mk' ⟨E.preimage r, E.map_injective (by simp [hr])⟩

section Adjoint

open Bicategory

variable {T : Type*} [Bicategory T] {o x : T} {f : o ⟶ x} {g : x ⟶ o}

/-- The unit of an adjunction whiskered by the left adjoint and then the right is a split
monomorphism. -/
theorem isSplitMono_unit_whiskerRight (adj : f ⊣ g) : IsSplitMono (adj.unit ▷ (f ≫ g)) := by
  have h : (adj.unit ▷ f) ≫ ((α_ f g f).hom ≫ f ◁ adj.counit ≫ (ρ_ f).hom ≫ (λ_ f).inv) =
      𝟙 (𝟙 o ≫ f) := by
    have := congrArg (· ≫ (ρ_ f).hom ≫ (λ_ f).inv) adj.left_triangle
    simpa [leftZigzag, bicategoricalComp] using this
  have : IsSplitMono (adj.unit ▷ f) := IsSplitMono.mk' ⟨_, h⟩
  rw [whiskerRight_comp]
  have : IsSplitMono (adj.unit ▷ f ▷ g) :=
    inferInstanceAs (IsSplitMono ((postcomp o g).map (adj.unit ▷ f)))
  infer_instance

/-- The counit of an adjunction whiskered by the right adjoint and then the left is a split
epimorphism. -/
theorem isSplitEpi_counit_whiskerRight (adj : g ⊣ f) : IsSplitEpi (adj.counit ▷ (f ≫ g)) := by
  have h : ((λ_ f).hom ≫ (ρ_ f).inv ≫ f ◁ adj.unit ≫ (α_ f g f).inv) ≫ (adj.counit ▷ f) =
      𝟙 (𝟙 o ≫ f) := by
    have := congrArg ((λ_ f).hom ≫ (ρ_ f).inv ≫ ·) adj.right_triangle
    simpa [rightZigzag, bicategoricalComp] using this
  have : IsSplitEpi (adj.counit ▷ f) := IsSplitEpi.mk' ⟨_, h⟩
  rw [whiskerRight_comp]
  have : IsSplitEpi (adj.counit ▷ f ▷ g) :=
    inferInstanceAs (IsSplitEpi ((postcomp o g).map (adj.counit ▷ f)))
  infer_instance

end Adjoint

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} (hA : IsSymmetricMonoidal A)
  (e : (A.obj (0 : ℕ)).Obj)

/-- A label of a circle as a loop at the unit. -/
abbrev labelLoop (hC : ∀ m, IsCompleteNFoldSegal (A.obj m)) :
    hoCat ((A.obj (1 : ℕ)).homSpace (gammaBase A e (1 : ℕ)) (gammaBase A e (1 : ℕ))) ⥤
      (pt (hC (1 : ℕ)) (gammaBase A e (1 : ℕ)) ⟶ pt (hC (1 : ℕ)) (gammaBase A e (1 : ℕ))) :=
  arrFunctor (hC (1 : ℕ)) (gammaBase A e (1 : ℕ)) (gammaBase A e (1 : ℕ))

/-- The category of labels of `m` circles. -/
abbrev labelCat (e : (A.obj (0 : ℕ)).Obj) (m : ℕ) : Type u :=
  hoCat ((A.obj (m : SegalGamma)).homSpace (gammaBase A e (m : SegalGamma))
    (gammaBase A e (m : SegalGamma)))

include hA in
/-- **Labels of two circles are pairs of labels of a circle.** -/
theorem isEquivalence_labelPair (hC : ∀ m, IsCompleteNFoldSegal (A.obj m)) :
    ((hoCat.map (labelHubMap e (SegalGamma.segalMorphism 2 0))).prod'
      (hoCat.map (labelHubMap e (SegalGamma.segalMorphism 2 1)))).IsEquivalence :=
  isEquivalence_prod'_map ((hC _).1.homSpace _ _) ((hC _).1.homSpace _ _) ((hC _).1.homSpace _ _)
    _ _ fun K => isWeakEquivalence_lift_of_pi_lift
      (fun β => (labelHubMap e (SegalGamma.segalMorphism 2 β)).app K)
      ((IsSymmetricMonoidal.loopGamma (n := n + 1) (k := 1) hA e).2 2 K)

include hA in
/-- **Folds of pairs split.** -/
theorem exists_foldPair (hC : ∀ m, IsCompleteNFoldSegal (A.obj m)) {c : labelCat e 1}
    (d : c ⟶ hoCat.mk ((A.obj (1 : ℕ)).idHom (gammaBase A e (1 : ℕ))))
    (s : hoCat.mk ((A.obj (1 : ℕ)).idHom (gammaBase A e (1 : ℕ))) ⟶ c)
    (hd : IsSplitEpi ((labelLoop e hC).map d ▷ (labelLoop e hC).obj c))
    (hs : IsSplitMono ((labelLoop e hC).map s ▷ (labelLoop e hC).obj c)) :
    let p := fun β => hoCat.map (labelHubMap e (SegalGamma.segalMorphism 2 β))
    ∃ (z z' : labelCat e 2) (P : z ⟶ z') (S : z' ⟶ z),
      Nonempty (Arrow.mk ((p 0).map P) ≅ Arrow.mk d) ∧
      Nonempty (Arrow.mk ((p 0).map S) ≅ Arrow.mk s) ∧
      Nonempty ((p 1).obj z ≅ c) ∧ IsIso ((p 1).map P) ∧ IsIso ((p 1).map S) ∧
      IsSplitEpi ((hoCat.map (labelHubMap e SegalGamma.fold)).map P) ∧
      IsSplitMono ((hoCat.map (labelHubMap e SegalGamma.fold)).map S) ∧
      Nonempty ((hoCat.map (labelHubMap e SegalGamma.fold)).obj z' ≅ c) := by
  intro p
  have hpair : ((p 0).prod' (p 1)).IsEquivalence := isEquivalence_labelPair hA e hC
  obtain ⟨G, ⟨w₁⟩, ⟨w₂⟩, ⟨w₃⟩⟩ := exists_foldWitness hA hC e
  obtain ⟨κ⟩ := nonempty_witness_comp (hC (1 : ℕ)) (gammaBase A e (1 : ℕ))
    (gammaBase A e (1 : ℕ)) (gammaBase A e (1 : ℕ))
  let E := labelLoop e hC
  have : E.Full := inferInstanceAs (arrFunctor (hC (1 : ℕ)) _ _).Full
  have : E.Faithful := inferInstanceAs (arrFunctor (hC (1 : ℕ)) _ _).Faithful
  let i : (p 0).prod' (p 1) ⋙ E.prod E ⋙ compBifunctor _ _ _ ≅
      hoCat.map (labelHubMap e SegalGamma.fold) ⋙ E :=
    Functor.isoWhiskerRight (NatIso.ofComponents (fun x => Iso.prod (w₁.symm.app x) (w₂.symm.app x))
      fun v => Prod.ext (w₁.inv.naturality v) (w₂.inv.naturality v)) _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft G κ ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight w₃ E
  let Q := ((p 0).prod' (p 1)).asEquivalence
  let z := Q.inverse.obj (c, c)
  let z' := Q.inverse.obj (hoCat.mk ((A.obj (1 : ℕ)).idHom (gammaBase A e (1 : ℕ))), c)
  let α := Q.counitIso.app (c, c)
  let α' := Q.counitIso.app (hoCat.mk ((A.obj (1 : ℕ)).idHom (gammaBase A e (1 : ℕ))), c)
  let P : z ⟶ z' := Q.inverse.map (Prod.mkHom d (𝟙 c))
  let S : z' ⟶ z := Q.inverse.map (Prod.mkHom s (𝟙 c))
  have nP := Q.counitIso.hom.naturality (Prod.mkHom d (𝟙 c))
  have nS := Q.counitIso.hom.naturality (Prod.mkHom s (𝟙 c))
  let β := (CategoryTheory.Prod.snd _ _).mapIso α
  let β' := (CategoryTheory.Prod.snd _ _).mapIso α'
  let γ := (CategoryTheory.Prod.fst _ _).mapIso α
  let γ' := (CategoryTheory.Prod.fst _ _).mapIso α'
  have hP₀ : (p 0).map P ≫ α'.hom.1 = α.hom.1 ≫ d := congrArg Prod.fst nP
  have hS₀ : (p 0).map S ≫ α.hom.1 = α'.hom.1 ≫ s := congrArg Prod.fst nS
  have hP₁ : (p 1).map P ≫ β'.hom = β.hom := (congrArg Prod.snd nP).trans (Category.comp_id _)
  have hS₁ : (p 1).map S ≫ β.hom = β'.hom := (congrArg Prod.snd nS).trans (Category.comp_id _)
  have : IsIso ((p 1).map P) := by
    rw [(Iso.eq_comp_inv β').2 hP₁]; exact (β ≪≫ β'.symm).isIso_hom
  have : IsIso ((p 1).map S) := by
    rw [(Iso.eq_comp_inv β).2 hS₁]; exact (β' ≪≫ β.symm).isIso_hom
  refine ⟨z, z', P, S, ⟨Arrow.isoMk γ γ' hP₀.symm⟩,
    ⟨Arrow.isoMk γ' γ hS₀.symm⟩, ⟨β⟩, ‹_›, ‹_›, (isSplit_map_of_comp E i P).1 ?_,
    (isSplit_map_of_comp E i S).2 ?_,
    ⟨E.preimageIso ((i.app z').symm ≪≫
      Bicategory.whiskerRightIso (E.mapIso γ' ≪≫ arrIdIso (hC (1 : ℕ)) _) _ ≪≫
      λ_ (E.obj ((p 1).obj z')) ≪≫ E.mapIso β')⟩⟩
  · exact (isSplit_whiskerRight_of_conj E γ γ' β hP₀).1 hd
  · exact (isSplit_whiskerRight_of_conj E γ' γ β' hS₀).2 hs

end FusionFieldTheory.Handles
