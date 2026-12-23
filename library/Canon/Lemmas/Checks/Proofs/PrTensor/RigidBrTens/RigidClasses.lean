/-
The 2-morphisms of `RigidBrTens` among those of `BrTens`.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.LiftAdjoints
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.AdjointTwo
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.Closed

/-!
# The 2-morphisms of `RigidBrTens`

A 2-morphism of `BrTens` between 1-morphisms of `RigidBrTens` belongs to `RigidBrTens` exactly
when its bimodule category has enough compact projectives. So the inverse of one is one, and so is
the second factor of one whose first factor has a right generator.

* `BraidedDualizability.RigidField.isTwoIn_twoMor_iff`: the criterion.
* `BraidedDualizability.RigidField.IsTwoIn.of_comp`, `IsTwoIn.inv`: factors and inverses.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor

namespace BraidedDualizability.RigidField

open Reading LevelOne

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {B : Type u'} [Bicategory.{w, w'} B]
  {C₀ : Comparison P.complete B} {R : SubBrTens k} (hR : R.IsRigidBrTens)
  {i j : (oneLabels P).Bicat C₀} {f g h : i ⟶ j}

/-- Centred bimodule categories with one 2-morphism have enough compact projectives together. -/
theorem hasEnoughCompactProjectives_of_twoMor_eq
    {M N : (⊤ : SubBrTens k).Two ((oneLabels P).label C₀ f) ((oneLabels P).label C₀ g)}
    (e : twoMor P C₀ M = twoMor P C₀ N) (hM : HasEnoughCompactProjectives k M.1.carrier) :
    HasEnoughCompactProjectives k N.1.carrier := by
  obtain ⟨e⟩ := exists_equivalence_of_twoClass_eq P (congrArg ((oneLabels P).cellHom C₀) e)
  let F : M.1.carrier ⥤ N.1.carrier := e.hom.toHom.toBimoduleFunctor.toFunctor
  have hF := e.hom.toHom.toBimoduleFunctor.isRightExactLinear
  have : F.IsEquivalence := isEquivalence_toFunctor e
  have : F.Additive := hF.1
  have : F.Linear k := hF.2.1
  exact PrTensorLemmas.hasEnoughCompactProjectives_of_isEquivalence k F hM

include hR

/-- A 2-morphism between 1-morphisms of `RigidBrTens` belongs to it exactly when its bimodule
category has enough compact projectives. -/
theorem isTwoIn_twoMor_iff (hf : IsOneIn P C₀ R f) (hg : IsOneIn P C₀ R g)
    (M : (⊤ : SubBrTens k).Two ((oneLabels P).label C₀ f) ((oneLabels P).label C₀ g)) :
    IsTwoIn P C₀ R (twoMor P C₀ M) ↔ HasEnoughCompactProjectives k M.1.carrier := by
  have h := hR.2.2.1 (X := ⟨_, R.obj_source hf⟩) (Y := ⟨_, R.obj_target hf⟩) (C := ⟨_, hf⟩)
    (D := ⟨_, hg⟩)
  exact ⟨fun ⟨Q, hQ, hQR⟩ ↦ hasEnoughCompactProjectives_of_twoMor_eq hQ ((h Q.1).1 hQR),
    fun hM ↦ ⟨M, rfl, (h M.1).2 hM⟩⟩

/-- A class of `RigidBrTens` that factors through one with a right generator has its second factor
there. -/
theorem IsTwoIn.of_comp {φ : f ⟶ g} {ψ : g ⟶ h} (hf : IsOneIn P C₀ R f) (hg : IsOneIn P C₀ R g)
    (hh : IsOneIn P C₀ R h) (hφ : HasRightGenerator P φ) (hc : IsTwoIn P C₀ R (φ ≫ ψ)) :
    IsTwoIn P C₀ R ψ := by
  obtain ⟨M, rfl, m, hm⟩ := hφ
  obtain ⟨N, rfl⟩ := exists_twoMor_eq P ψ
  obtain ⟨Q, -, ⟨c⟩⟩ := Closure.exists_two_composite (⊤ : SubBrTens k) M.1 N.1 trivial trivial
  replace hc := (isTwoIn_twoMor_iff hR hf hh ⟨Q, trivial⟩).1
    (twoMor_comp P (M := M) (N := N) (Q := ⟨Q, trivial⟩) c ▸ hc)
  refine (isTwoIn_twoMor_iff hR hg hh N).2 ?_
  have := N.1.toBimodCatB.isLocallyPresentable
  let L : N.1.carrier ⥤ Q.carrier := c.toComposite.functor.functor.obj m
  have hL := c.toComposite.isRelativeDeligneKellyProduct.isCocontinuousBilinear.1 m
  have : L.IsEquivalence := isEquivalence_obj_generator
    c.toComposite.isRelativeDeligneKellyProduct M.1.toBimodCatB.rightAction_bilinear
      N.1.toBimodCatB.leftAction_bilinear m
  have : L.asEquivalence.functor.Additive := hL.1
  have : L.asEquivalence.functor.Linear k := hL.2.1
  have : L.inv.Additive := inferInstanceAs L.asEquivalence.inverse.Additive
  have : L.inv.Linear k := inferInstanceAs (L.asEquivalence.inverse.Linear k)
  exact PrTensorLemmas.hasEnoughCompactProjectives_of_isEquivalence k L.inv hc

/-- The inverse of an invertible 2-morphism of `RigidBrTens` belongs to it. -/
theorem IsTwoIn.inv {φ : f ⟶ g} [IsIso φ] (hφ : IsTwoIn P C₀ R φ) :
    IsTwoIn P C₀ R (CategoryTheory.inv φ) := by
  obtain ⟨M, rfl, hM⟩ := hφ
  obtain ⟨⟨N, hN, ⟨a⟩⟩, -⟩ := exists_adjoint_label hR (R.obj_source (R.one_source hM))
    (R.obj_target (R.one_source hM)) M hM
  have : IsIso (twoClass P M) :=
    ⟨(oneLabels P).cellHom C₀ (CategoryTheory.inv (twoMor P C₀ M)),
      congrArg ((oneLabels P).cellHom C₀) (IsIso.hom_inv_id (twoMor P C₀ M)),
      congrArg ((oneLabels P).cellHom C₀) (IsIso.inv_hom_id (twoMor P C₀ M))⟩
  have e := (isAdjointPair_twoClass a).unique (isAdjointPair_of_isIso _ (twoClass P M))
  refine ⟨N, IsIso.eq_inv_of_hom_inv_id ((oneLabels P).cellHom_injective C₀ ?_), hN⟩
  exact (congrArg (twoClass P M ≫ ·) e).trans (IsIso.hom_inv_id _)

end BraidedDualizability.RigidField
