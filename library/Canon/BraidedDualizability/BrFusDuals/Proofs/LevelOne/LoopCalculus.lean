/-
Labelled 2-morphisms that are free of rank one on one side.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.Loops
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.LabelsTwo
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.FreeRestriction

/-!
# Free 2-morphisms between labels

A 2-morphism of the bicategory of labels of a presentation of `BrFus` has a right (left)
generator when a centered bimodule category representing it is free of rank one on the right
(left); then each one representing it is. These 2-morphisms contain the identities and are
closed under composition; those with a right generator cancel on the left, those with a left
generator on the right. Whiskering along the vector spaces preserves both.

* `BraidedDualizability.LevelOne.HasRightGenerator`, `HasLeftGenerator`: the two properties.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory MonoidalCategory PrTensor
open HigherCat HigherCat.NUpleSimplicialSpace

open scoped MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability.LevelOne

open Reading

variable {k : Type u} [Field k] {S : SubBrTens k}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} (P : BrTensPresentation S A)

/-- Two centered bimodule categories with one class are equivalent. -/
theorem exists_equivalence_of_twoClass_eq {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D}
    (h : twoClass P M = twoClass P N) : Nonempty (Bicategory.Equivalence M.1 N.1) := by
  obtain ⟨i⟩ := (twoClass_eq_iff P M N).1 h
  obtain ⟨F, hF⟩ := exists_threeClass_eq P i.hom
  obtain ⟨G, hG⟩ := exists_threeClass_eq P i.inv
  obtain ⟨a⟩ := (threeClass_eq_iff P ⟨F.1 ≫ G.1, S.three_comp F.2 G.2⟩
    ⟨𝟙 M.1, S.three_id M.2⟩).1 (by
      rw [← threeClass_comp P F G, hF, hG, i.hom_inv_id, threeClass_id])
  obtain ⟨b⟩ := (threeClass_eq_iff P ⟨G.1 ≫ F.1, S.three_comp G.2 F.2⟩
    ⟨𝟙 N.1, S.three_id N.2⟩).1 (by
      rw [← threeClass_comp P G F, hF, hG, i.inv_hom_id, threeClass_id])
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit a.symm b⟩

variable {B : Type u'} [Bicategory.{w, w'} B] {C₀ : Comparison P.complete B}
  {i j : (oneLabels P).Bicat C₀} {f g h : i ⟶ j}

variable (C₀) in
/-- The vector spaces as an object of the bicategory of labels. -/
abbrev vectObj : (oneLabels P).Bicat C₀ :=
  ⟨⟨BrTensCat.vect k, S.obj_vect⟩⟩

/-- Every 2-morphism between labels is given by a centered bimodule category. -/
theorem exists_twoMor_eq (φ : f ⟶ g) : ∃ M, twoMor P C₀ M = φ := by
  obtain ⟨M, hM⟩ := exists_twoClass_eq P ((oneLabels P).cellHom C₀ φ)
  exact ⟨M, (oneLabels P).cellHom_injective C₀ hM⟩

/-- A composite along a 1-morphism gives the composite of 2-morphisms. -/
theorem twoMor_comp {M : S.Two ((oneLabels P).label C₀ f) ((oneLabels P).label C₀ g)}
    {N : S.Two ((oneLabels P).label C₀ g) ((oneLabels P).label C₀ h)}
    {Q : S.Two ((oneLabels P).label C₀ f) ((oneLabels P).label C₀ h)}
    (c : CenteredBimod.Composite M.1 N.1 Q.1) :
    twoMor P C₀ M ≫ twoMor P C₀ N = twoMor P C₀ Q :=
  (oneLabels P).cellHom_injective C₀ (twoClass_composite P c)

/-- The regular bimodule category gives the identity. -/
theorem twoMor_regular :
    twoMor P C₀ ⟨CenteredBimod.regular ((oneLabels P).label C₀ f).1,
      S.two_regular ((oneLabels P).label C₀ f).2⟩ = 𝟙 f :=
  (oneLabels P).cellHom_injective C₀ (twoClass_regular P _)

/-- A 2-morphism represented by a bimodule category free of rank one on the right. -/
def HasRightGenerator (φ : f ⟶ g) : Prop :=
  ∃ M : S.Two ((oneLabels P).label C₀ f) ((oneLabels P).label C₀ g), twoMor P C₀ M = φ ∧
    ∃ m : M.1.carrier, ((MonoidalRightAction.curriedAction ((oneLabels P).label C₀ g).1.carrier
      M.1.carrier).flip.obj m).IsEquivalence

/-- A 2-morphism represented by a bimodule category free of rank one on the left. -/
def HasLeftGenerator (φ : f ⟶ g) : Prop :=
  ∃ M : S.Two ((oneLabels P).label C₀ f) ((oneLabels P).label C₀ g), twoMor P C₀ M = φ ∧
    ∃ m : M.1.carrier, ((MonoidalLeftAction.curriedAction ((oneLabels P).label C₀ f).1.carrier
      M.1.carrier).flip.obj m).IsEquivalence

variable {P} {φ : f ⟶ g} {ψ : g ⟶ h}

/-- Every bimodule category representing a 2-morphism with a right generator has one. -/
theorem HasRightGenerator.generator (hφ : HasRightGenerator P φ)
    {M : S.Two ((oneLabels P).label C₀ f) ((oneLabels P).label C₀ g)}
    (hM : twoMor P C₀ M = φ) :
    ∃ m : M.1.carrier, ((MonoidalRightAction.curriedAction ((oneLabels P).label C₀ g).1.carrier
      M.1.carrier).flip.obj m).IsEquivalence := by
  obtain ⟨N, hN, n, hn⟩ := hφ
  obtain ⟨e⟩ := exists_equivalence_of_twoClass_eq P
    (congrArg ((oneLabels P).cellHom C₀) (hN.trans hM.symm))
  obtain ⟨t, ht⟩ := exists_isFreeOfType N.1.toBimodCatB n hn
  have := isEquivalence_toFunctor e
  exact ⟨_, (ht.map e.hom.toHom).generator⟩

/-- Every bimodule category representing a 2-morphism with a left generator has one. -/
theorem HasLeftGenerator.generator (hφ : HasLeftGenerator P φ)
    {M : S.Two ((oneLabels P).label C₀ f) ((oneLabels P).label C₀ g)}
    (hM : twoMor P C₀ M = φ) :
    ∃ m : M.1.carrier, ((MonoidalLeftAction.curriedAction ((oneLabels P).label C₀ f).1.carrier
      M.1.carrier).flip.obj m).IsEquivalence := by
  obtain ⟨N, hN, n, hn⟩ := hφ
  obtain ⟨e⟩ := exists_equivalence_of_twoClass_eq P
    (congrArg ((oneLabels P).cellHom C₀) (hN.trans hM.symm))
  have := isEquivalence_toFunctor e
  exact ⟨_, TensBridge.isEquivalence_actionRight_map e.hom.toHom (g := n)⟩

variable (P) in
/-- Identities have a right generator. -/
theorem hasRightGenerator_id (f : i ⟶ j) : HasRightGenerator P (𝟙 f) :=
  ⟨_, twoMor_regular P, 𝟙_ ((oneLabels P).label C₀ f).1.carrier,
    (isFreeOfType_regular ((oneLabels P).label C₀ f).1.toTensCat).generator⟩

variable (P) in
/-- Identities have a left generator. -/
theorem hasLeftGenerator_id (f : i ⟶ j) : HasLeftGenerator P (𝟙 f) :=
  ⟨_, twoMor_regular P, 𝟙_ ((oneLabels P).label C₀ f).1.carrier,
    @Functor.isEquivalence_of_iso _ _ _ _ _ _
      (rightUnitorNatIso ((oneLabels P).label C₀ f).1.carrier).symm
      CategoryTheory.Equivalence.refl.isEquivalence_functor⟩

/-- Right generators compose. -/
theorem HasRightGenerator.comp (hφ : HasRightGenerator P φ) (hψ : HasRightGenerator P ψ) :
    HasRightGenerator P (φ ≫ ψ) := by
  obtain ⟨M, rfl, m, hm⟩ := hφ
  obtain ⟨N, rfl, n, hn⟩ := hψ
  obtain ⟨s, hs⟩ := exists_isFreeOfType M.1.toBimodCatB m hm
  obtain ⟨t, ht⟩ := exists_isFreeOfType N.1.toBimodCatB n hn
  exact ⟨_, (twoMor_comp P (twoComposite M N).2).symm, _,
    (hs.composite ht (twoComposite M N).2.toComposite).generator⟩

/-- Left generators compose. -/
theorem HasLeftGenerator.comp (hφ : HasLeftGenerator P φ) (hψ : HasLeftGenerator P ψ) :
    HasLeftGenerator P (φ ≫ ψ) := by
  obtain ⟨M, rfl, m, hm⟩ := hφ
  obtain ⟨N, rfl, n, hn⟩ := hψ
  exact ⟨_, (twoMor_comp P (twoComposite M N).2).symm, _,
    composite_left_generator_of_generator (M := M.1.toBimodCatB) (N := N.1.toBimodCatB)
      (twoComposite M N).2.toComposite m n⟩

/-- Right generators cancel on the left. -/
theorem HasRightGenerator.of_comp (hφ : HasRightGenerator P φ)
    (hc : HasRightGenerator P (φ ≫ ψ)) : HasRightGenerator P ψ := by
  obtain ⟨M, rfl, m, hm⟩ := hφ
  obtain ⟨N, rfl⟩ := exists_twoMor_eq P ψ
  obtain ⟨q, hq⟩ := hc.generator (twoMor_comp P (twoComposite M N).2).symm
  obtain ⟨s, hs⟩ := exists_isFreeOfType M.1.toBimodCatB m hm
  obtain ⟨t, ht⟩ := exists_isFreeOfType (twoComposite M N).1.2.2.1.toBimodCatB q hq
  exact ⟨N, rfl, hs.generator_of_composite (twoComposite M N).2.toComposite ht⟩

/-- Left generators cancel on the right. -/
theorem HasLeftGenerator.of_comp (hψ : HasLeftGenerator P ψ)
    (hc : HasLeftGenerator P (φ ≫ ψ)) : HasLeftGenerator P φ := by
  obtain ⟨N, rfl, n, hn⟩ := hψ
  obtain ⟨M, rfl⟩ := exists_twoMor_eq P φ
  obtain ⟨q, hq⟩ := hc.generator (twoMor_comp P (twoComposite M N).2).symm
  exact ⟨M, rfl, left_generator_of_composite (M := M.1.toBimodCatB) (N := N.1.toBimodCatB)
    (twoComposite M N).2.toComposite n q⟩

/-- An inverse of a 2-morphism with a right generator has one. -/
theorem HasRightGenerator.inv {f g : i ⟶ j} {φ : f ⟶ g} [IsIso φ]
    (hφ : HasRightGenerator P φ) : HasRightGenerator P (CategoryTheory.inv φ) :=
  hφ.of_comp (by rw [IsIso.hom_inv_id]; exact hasRightGenerator_id P f)

/-- An inverse of a 2-morphism with a left generator has one. -/
theorem HasLeftGenerator.inv {f g : i ⟶ j} {φ : f ⟶ g} [IsIso φ]
    (hφ : HasLeftGenerator P φ) : HasLeftGenerator P (CategoryTheory.inv φ) :=
  hφ.of_comp (by rw [IsIso.inv_hom_id]; exact hasLeftGenerator_id P g)

section Vect

variable {j l : (oneLabels P).Bicat C₀} {f f' : j ⟶ vectObj P C₀} {g g' : vectObj P C₀ ⟶ l}

/-- Horizontal composites along the vector spaces keep right generators. -/
theorem HasRightGenerator.hcomp {φ : f ⟶ f'} {ψ : g ⟶ g'} (hφ : HasRightGenerator P φ)
    (hψ : HasRightGenerator P ψ) : HasRightGenerator P (φ ▷ g ≫ f' ◁ ψ) := by
  obtain ⟨M, rfl, m, hm⟩ := hφ
  obtain ⟨N, rfl, n, hn⟩ := hψ
  obtain ⟨Q, hQ, ⟨c⟩⟩ := Closure.exists_two_hcomposite S
    (oneComposite S ((oneLabels P).label C₀ f) ((oneLabels P).label C₀ g)).2
    (oneComposite S ((oneLabels P).label C₀ f') ((oneLabels P).label C₀ g')).2 M.1 N.1 M.2 N.2
  exact ⟨⟨Q, hQ⟩, (twoMor_hcomp P C₀ M N ⟨Q, hQ⟩ c).symm, _,
    hcomposite_right_generator (M := M.1) (N := N.1) c m n⟩

/-- Horizontal composites along the vector spaces keep left generators. -/
theorem HasLeftGenerator.hcomp {φ : f ⟶ f'} {ψ : g ⟶ g'} (hφ : HasLeftGenerator P φ)
    (hψ : HasLeftGenerator P ψ) : HasLeftGenerator P (φ ▷ g ≫ f' ◁ ψ) := by
  obtain ⟨M, rfl, m, hm⟩ := hφ
  obtain ⟨N, rfl, n, hn⟩ := hψ
  obtain ⟨Q, hQ, ⟨c⟩⟩ := Closure.exists_two_hcomposite S
    (oneComposite S ((oneLabels P).label C₀ f) ((oneLabels P).label C₀ g)).2
    (oneComposite S ((oneLabels P).label C₀ f') ((oneLabels P).label C₀ g')).2 M.1 N.1 M.2 N.2
  exact ⟨⟨Q, hQ⟩, (twoMor_hcomp P C₀ M N ⟨Q, hQ⟩ c).symm, _,
    hcomposite_left_generator (M := M.1) (N := N.1) c m n⟩

/-- Whiskering on the right along the vector spaces keeps right generators. -/
theorem HasRightGenerator.whiskerRight {φ : f ⟶ f'} (hφ : HasRightGenerator P φ)
    (g : vectObj P C₀ ⟶ l) : HasRightGenerator P (φ ▷ g) := by
  simpa using hφ.hcomp (hasRightGenerator_id P g)

/-- Whiskering on the left along the vector spaces keeps right generators. -/
theorem HasRightGenerator.whiskerLeft (f : j ⟶ vectObj P C₀) {ψ : g ⟶ g'}
    (hψ : HasRightGenerator P ψ) : HasRightGenerator P (f ◁ ψ) := by
  simpa using (hasRightGenerator_id P f).hcomp hψ

/-- Whiskering on the right along the vector spaces keeps left generators. -/
theorem HasLeftGenerator.whiskerRight {φ : f ⟶ f'} (hφ : HasLeftGenerator P φ)
    (g : vectObj P C₀ ⟶ l) : HasLeftGenerator P (φ ▷ g) := by
  simpa using hφ.hcomp (hasLeftGenerator_id P g)

/-- Whiskering on the left along the vector spaces keeps left generators. -/
theorem HasLeftGenerator.whiskerLeft (f : j ⟶ vectObj P C₀) {ψ : g ⟶ g'}
    (hψ : HasLeftGenerator P ψ) : HasLeftGenerator P (f ◁ ψ) := by
  simpa using (hasLeftGenerator_id P f).hcomp hψ

end Vect

end BraidedDualizability.LevelOne

end
