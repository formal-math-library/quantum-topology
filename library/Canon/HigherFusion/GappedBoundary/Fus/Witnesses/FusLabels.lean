/-
Which labels of a presentation lie in `Fus`.
-/
import Canon.HigherCat.HoCat.Witnesses.IsoEquivalent
import Canon.Lemmas.HigherCat.Contractible
import Canon.Lemmas.HigherFusion.GappedBoundary.ArrowIsoClass
import Canon.Lemmas.HigherFusion.GappedBoundary.MoritaSemisimple
import Canon.Lemmas.TensorCat.CompositePostcomp
import Canon.Lemmas.TensorCat.Dual.CompositeExistence

/-!
# The labels in `Fus`

The classes of `Fus` are closed under equivalence, so a priori a tensor category or a bimodule
category that is not semisimple could label an object or a 1-morphism equivalent to one of them.
It does not: invertible bimodule categories out of fusion categories are semisimple and lead to
fusion categories, and composites of semisimple bimodule categories over fusion categories are
semisimple.

## Main results

* `HigherFusion.mem_fusLabelObjects_obj_iff`: an object is in `Fus` exactly when it labels a
  fusion category.
* `HigherFusion.mem_fusArrows_homSpaceArrow_iff`: between fusion categories, a 1-morphism is in
  `Fus` exactly when its bimodule category is semisimple.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat
  TensorCat.FinBimodCat

open TensorCat.TCPresentation (homSpaceArrow)

noncomputable section

namespace HigherFusion

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation ℂ A)

namespace FusLabels

/-- In a complete fold Segal space the 1-morphisms form a complete fold Segal space. -/
theorem isCompleteNFoldSegal_arrows {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 1)}
    (hX : IsCompleteNFoldSegal X) : IsCompleteNFoldSegal (X.curry _⦋1⦌) :=
  ⟨hX.1.curry_obj ⦋1⦌, fun _ => hX.2.1 _, fun i => (hX.2.2 i.succ).curry_obj ⦋1⦌⟩

variable {B C D : FinTensorCat.{0, 0, 1} ℂ}

/-- Bimodule categories with one class are equivalent. -/
theorem nonempty_equivalence_of_homMk_eq {M N : FinBimodCat ℂ C D}
    (h : hoCat.homMk (P.one M) = hoCat.homMk (P.one N)) :
    Nonempty (Bicategory.Equivalence M N) :=
  P.one_equiv_iff.1 ((isEquivalentObj_iff_of_isCompleteNFoldSegal
    (isCompleteNFoldSegal_homSpace P.complete _ _) _ _).2 (π₀_mk_eq_of_homMk_eq P.complete h))

/-- Every morphism between labelled objects is the class of a bimodule category. -/
theorem exists_homMk_one_eq (φ : (hoCat.mk (P.obj C) : hoCat (A.obj (1 : ℕ))) ⟶
    hoCat.mk (P.obj D)) : ∃ M : FinBimodCat ℂ C D, hoCat.homMk (P.one M) = φ := by
  obtain ⟨a, rfl⟩ := hoCat.exists_homMk_eq (isCompleteSegalSpace_zeroSlice P.complete).1 φ
  obtain ⟨M, hM⟩ := P.one_essSurj a
  exact ⟨M, hoCat.homMk_congr (Quot.sound hM)⟩

/-- The class of a relative Deligne tensor product is the composite of the classes. -/
theorem homMk_one_comp {M : FinBimodCat ℂ B C} {N : FinBimodCat ℂ C D} {Q : FinBimodCat ℂ B D}
    (c : Composite M N Q) :
    hoCat.homMk (P.one M) ≫ hoCat.homMk (P.one N) = hoCat.homMk (P.one Q) := by
  obtain ⟨t, ⟨a, b, e, hinv, -⟩, -⟩ := P.composition B C D
  have equiv : ∀ {n : ℕ} {V : NUpleSimplicialSpace.{0} (n + 1)} {g g' : V.Obj}
      {u : (V.homSpace g g').Obj},
      TCPresentation.IsInvertibleArrow V u → IsEquivalentObj V g g' := by
    intro n V g g' u hu
    obtain ⟨v, ⟨r, h1, h2, h3⟩, ⟨r', h1', h2', h3'⟩⟩ := hu
    exact ⟨Quot.mk _ u, Quot.mk _ v, ⟨r, Quot.sound h1, Quot.sound h2, Quot.sound h3⟩,
      ⟨r', Quot.sound h1', Quot.sound h2', Quot.sound h3'⟩⟩
  obtain ⟨h₁, h₂, h₃⟩ := hinv ⟨M, N, Q, c⟩
  rw [← hoCat.homMk_congr (Quot.sound (equiv h₁)), ← hoCat.homMk_congr (Quot.sound (equiv h₂)),
    ← hoCat.homMk_congr (Quot.sound (equiv h₃))]
  exact hoCat.homMk_comp (t ⟨M, N, Q, c⟩)

/-- Bimodule categories whose classes compose to an identity compose to the regular one. -/
theorem nonempty_composite_regular {M : FinBimodCat ℂ C D} {N : FinBimodCat ℂ D C}
    (h : hoCat.homMk (P.one M) ≫ hoCat.homMk (P.one N) = 𝟙 (hoCat.mk (P.obj C))) :
    Nonempty (Composite M N (regular C)) := by
  obtain ⟨Q, ⟨c⟩⟩ := exists_composite M N
  obtain ⟨e⟩ := nonempty_equivalence_of_homMk_eq P (((homMk_one_comp P c).symm.trans h).trans
    ((hoCat.homMk_congr (Quot.sound (P.one_regular C))).trans (hoCat.homMk_idHom _)).symm)
  exact ⟨c.postcomp e.hom (isEquivalence_of_equivalence e)⟩

/-- An isomorphism between labelled objects is the class of an invertible bimodule category,
with its inverse. -/
theorem exists_invertible (i : (hoCat.mk (P.obj C) : hoCat (A.obj (1 : ℕ))) ≅
    hoCat.mk (P.obj D)) : ∃ (M : FinBimodCat ℂ C D) (N : FinBimodCat ℂ D C),
    hoCat.homMk (P.one M) = i.hom ∧ hoCat.homMk (P.one N) = i.inv ∧
      Nonempty (Composite M N (regular C)) ∧ Nonempty (Composite N M (regular D)) := by
  obtain ⟨M, hM⟩ := exists_homMk_one_eq P i.hom
  obtain ⟨N, hN⟩ := exists_homMk_one_eq P i.inv
  exact ⟨M, N, hM, hN, nonempty_composite_regular P (by rw [hM, hN, i.hom_inv_id]),
    nonempty_composite_regular P (by rw [hM, hN, i.inv_hom_id])⟩

end FusLabels

open FusLabels

/-- An object of a presentation is in `Fus` exactly when it labels a fusion category: being a
fusion category is invariant under Morita equivalence among finite tensor categories. -/
theorem mem_fusLabelObjects_obj_iff (Φ : FinTensorCat.{0, 0, 1} ℂ) :
    P.obj Φ ∈ fusLabelObjects P.obj ↔ IsFusionCat Φ := by
  constructor
  · rintro ⟨Ψ, hΨ, h⟩
    obtain ⟨M, N, ⟨c⟩, ⟨c'⟩⟩ := P.obj_equiv_iff.1 h
    exact isFusionCat_of_morita hΨ c c'
  · exact fun h => ⟨Φ, h, (isEquivalentObj_iff_of_isCompleteNFoldSegal P.complete _ _).2 rfl⟩

/-- The 1-morphism of a bimodule category between fusion categories is in `Fus` exactly when
the bimodule category is semisimple. -/
theorem mem_fusArrows_homSpaceArrow_iff {Φ Ψ : FinTensorCat.{0, 0, 1} ℂ} (hΦ : IsFusionCat Φ)
    (hΨ : IsFusionCat Ψ) (M : FinBimodCat ℂ Φ Ψ) :
    objMap (homSpaceArrow _ (P.obj Φ) (P.obj Ψ)) (P.one M) ∈ fusArrows P ↔
      IsSemisimple M.carrier := by
  constructor
  · rintro ⟨Φ', Ψ', M', hΦ', hΨ', hM', h⟩
    obtain ⟨i⟩ := nonempty_arrowIso_of_π₀_mk_eq (P.one M') (P.one M)
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_arrows P.complete) _ _).1
        h)
    obtain ⟨R, R', hR, -, ⟨cR⟩, ⟨cR'⟩⟩ := exists_invertible P (Arrow.leftFunc.mapIso i).symm
    obtain ⟨S, S', hS, -, ⟨cS⟩, ⟨cS'⟩⟩ := exists_invertible P (Arrow.rightFunc.mapIso i)
    have := hΦ.1.toIsSemisimple
    have := hΨ'.1.toIsSemisimple
    have := isSemisimple_of_composite_regular_left cR cR'
    have := isSemisimple_of_composite_regular_left cS cS'
    obtain ⟨Q, ⟨cQ⟩⟩ := exists_composite R M'
    have := cQ.isSemisimple_of_isSeparable_middle
      (IsMultifusion.isSeparable_of_charZero (h := hΦ'.1) ℂ Φ'.carrier)
    obtain ⟨Q', ⟨cQ'⟩⟩ := exists_composite Q S
    have := cQ'.isSemisimple_of_isSeparable_middle
      (IsMultifusion.isSeparable_of_charZero (h := hΨ'.1) ℂ Ψ'.carrier)
    have hw : i.inv.left ≫ hoCat.homMk (P.one M') ≫ i.hom.right = hoCat.homMk (P.one M) := by
      rw [← Category.assoc]
      exact (congrArg (· ≫ i.hom.right) (Arrow.w i.inv)).trans ((Category.assoc _ _ _).trans
        ((congrArg (hoCat.homMk (P.one M) ≫ ·)
          (congrArg CommaMorphism.right i.inv_hom_id)).trans (Category.comp_id _)))
    obtain ⟨e⟩ := nonempty_equivalence_of_homMk_eq P (M := Q') (N := M) (by
      rw [← homMk_one_comp P cQ', ← homMk_one_comp P cQ, hR, hS, Category.assoc]
      exact hw)
    exact isSemisimple_of_equivalence e
  · exact fun hM => ⟨Φ, Ψ, M, hΦ, hΨ, hM,
      (isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_arrows P.complete) _ _).2
        rfl⟩

end HigherFusion

end
