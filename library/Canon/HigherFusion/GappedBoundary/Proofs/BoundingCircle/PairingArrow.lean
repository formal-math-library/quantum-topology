import Canon.CobordismLow.DimensionOne
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.Exact
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.ArrowEdges
import Canon.Lemmas.CobordismLow.DimensionOne.HoDiagram
import Canon.Lemmas.FusionFieldTheory.Converse.PairingFromCell
import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence

/-!
# The counit of adjunction data as a universal arrow

In the homotopy categories of a symmetric monoidal complete Segal space the adjunction data of an
object over `⟨4⟩` give an arrow from the fold of a pair to a unit which is universal, whose first
member is dualizable, whose second member is the right adjoint and whose class of edges is that of
the counit. Universality and dualizability come back along levelwise weak equivalences.

## Main results

* `HigherFusion.Arm.exists_universalArrow_of_adjunctionData`
* `HigherFusion.Arm.isUniversalArrow_of_map`, `HigherFusion.Arm.isDualizable_of_map`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open CobordismLow CobordismLow.DualLink CobordismLow.DimensionOne
open HigherCat.Bridge (hoCat_map_app_obj hoCat_map_comp_app)
open FusionFieldTheory.Dualizable (arrowClass arrowClass_comp_left arrowClass_comp_right)

noncomputable section

namespace HigherFusion.Arm

/-- Bracketing of a composite of seven morphisms around the fifth. -/
theorem comp_regroup {E : Type*} [Category E] {o₀ o₁ o₂ o₃ o₄ o₅ o₆ o₇ : E} (t : o₀ ⟶ o₁)
    (a : o₁ ⟶ o₂) (b : o₂ ⟶ o₃) (i : o₃ ⟶ o₄) (g : o₄ ⟶ o₅) (j : o₅ ⟶ o₆) (w : o₆ ⟶ o₇) :
    t ≫ (a ≫ b ≫ i ≫ g ≫ j) ≫ w = (t ≫ a ≫ b ≫ i) ≫ g ≫ (j ≫ w) := by simp

/-- Composing with isomorphisms on both sides keeps the component of edges. -/
theorem arrowClass_conj {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 1)}
    (hX : IsCompleteNFoldSegal X) {p q r t : hoCat X} (i : p ⟶ q) (g : q ⟶ r) (j : r ⟶ t)
    (hi : IsIso i) (hj : IsIso j) : arrowClass hX (i ≫ g ≫ j) = arrowClass hX g :=
  (@arrowClass_comp_left _ _ hX _ _ _ i hi (g ≫ j)).trans (@arrowClass_comp_right _ _ hX
      _ _ _ g j hj)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}

/-- **The counit of adjunction data is a universal arrow.** -/
theorem exists_universalArrow_of_adjunctionData (hC : IsSymmetricMonoidalComplete C)
    {W : gammaLevel (hoDiagram C) 4} (c : AdjunctionData (hoDiagram C) W) :
    ∃ (T : hoCat (C.obj (2 : ℕ))) (O : hoCat (C.obj (0 : ℕ)))
      (f : (hoCat.map (C.map (SegalGamma.ofFun (m' := 1) ![1, 1]))).obj T ⟶
        (hoCat.map (C.map (SegalGamma.ofFun (m' := 1) ![]))).obj O),
      IsUniversalArrow C f ∧
        IsDualizable hC.1 ((hoCat.map (C.map (SegalGamma.segalMorphism 2 0))).obj T).as ∧
        Nonempty ((hoCat.map (C.map (SegalGamma.segalMorphism 2 1))).obj T ≅
          (gammaPr (hoDiagram C) (edge 2 3)).obj W) ∧
        arrowClass (hC.2 (1 : ℕ)) f =
          arrowClass (hC.2 (1 : ℕ)) (face 2 c.D :
            (gammaPr (hoDiagram C) (edge 0 2)).obj W ⟶
                (gammaPr (hoDiagram C) (edge 2 2)).obj W) := by
  let hP := DualLink.segalDiagram_hoDiagram hC.1
  let m : MonoidalCategory (hoCat (C.obj (1 : ℕ))) := hP.monoidalCategory
  let s : @SymmetricCategory (hoCat (C.obj (1 : ℕ))) _ m := hP.symmetricCategory
  obtain ⟨h⟩ := nonempty_inducedComparisons_hoDiagram hC.1
  have := HigherCat.Bridge.isEquivalence_segalPair hC.1
  obtain ⟨p, ⟨i, j, hi, hj, hp⟩, -⟩ := FusionFieldTheory.exists_exactPairing_whiskered hP c
  let x : hoCat (C.obj (1 : ℕ)) := (gammaPr (hoDiagram C) (edge 1 2)).obj W
  let y : hoCat (C.obj (1 : ℕ)) := (gammaPr (hoDiagram C) (edge 2 3)).obj W
  let p' : ExactPairing x y := p
  obtain ⟨T, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage
    (F := (hoCat.map (C.map (SegalGamma.segalMorphism 2 0))).prod'
      (hoCat.map (C.map (SegalGamma.segalMorphism 2 1)))) (x, y)
  let a := (CategoryTheory.Prod.fst _ _).mapIso e
  let b := (CategoryTheory.Prod.snd _ _).mapIso e
  obtain ⟨q, hq⟩ := exists_exactPairing_congr
    (@BraidedCategory.exactPairing_swap _ _ m s.toBraidedCategory x y p') a b
  let O : hoCat (C.obj (0 : ℕ)) :=
    (hoCat.map (C.map (SegalGamma.ofFun (m' := 0) ![0]))).obj x
  let υ : (hoCat.map (C.map (SegalGamma.ofFun (m' := 1) ![]))).obj O ≅ 𝟙_ _ :=
    eqToIso (congrArg (fun g => (hoCat.map (C.map g)).obj O) (SegalGamma.hom_ext (by decide))) ≪≫
      (h.unitIso.app O).symm
  let f : (hoCat.map (C.map (SegalGamma.ofFun (m' := 1) ![1, 1]))).obj T ⟶
      (hoCat.map (C.map (SegalGamma.ofFun (m' := 1) ![]))).obj O :=
    h.tensorIso.inv.app T ≫ q.evaluation' ≫ υ.inv
  refine ⟨T, O, f, isUniversalArrow_of_exactPairing h υ hC.1 q (by simp [f]), ?_, ⟨b⟩, ?_⟩
  · obtain ⟨hm⟩ := HigherCat.InducedComparisons.nonempty_braided_map
      (m := (hoSymmMonoidal hC.1).1) (s := (hoSymmMonoidal hC.1).2)
      (hoSymmMonoidal_nonempty_comparisons hC.1) hC.1 ⟨h⟩ (𝟙 C)
    let m₀ := (hoSymmMonoidal hC.1).1
    let F := hoCat.map ((𝟙 C : C ⟶ C).app (1 : ℕ))
    have : F.IsEquivalence := by
      show (hoCat.map (𝟙 (C.obj (1 : ℕ)))).IsEquivalence
      rw [hoCat.map_id]
      infer_instance
    let _ := hm
    let r : F.obj ((hoCat.map (C.map (SegalGamma.segalMorphism 2 0))).obj T) ≅ x :=
      eqToIso (congrArg (fun G : _ ⥤ _ => G.obj _) (hoCat.map_id (C.obj (1 : ℕ)))) ≪≫ a
    let d : @HasRightDual _ _ m
        (F.obj ((hoCat.map (C.map (SegalGamma.segalMorphism 2 0))).obj T)) :=
      @HasRightDual.mk _ _ m _ y (@exactPairingCongrLeft _ _ m _ _ _ p' r)
    exact ⟨@hasRightDualOfEquivalence _ _ _ _ m₀ m F hm.toMonoidal _
      F.asEquivalence.toAdjunction _ _ d⟩
  · have key : ∀ (i' : y ⊗ x ⟶ (gammaPr (hoDiagram C) (edge 0 2)).obj W)
        (g : (gammaPr (hoDiagram C) (edge 0 2)).obj W ⟶ (gammaPr (hoDiagram C) (edge 2 2)).obj W)
        (j' : (gammaPr (hoDiagram C) (edge 2 2)).obj W ⟶ 𝟙_ (hoCat (C.obj (1 : ℕ)))),
        IsIso i' → IsIso j' → p'.evaluation' = i' ≫ g ≫ j' →
          arrowClass (hC.2 (1 : ℕ)) f = arrowClass (hC.2 (1 : ℕ)) g := by
      intro i' g j' hi' hj' he
      have hf : f = (h.tensorIso.inv.app T ≫ (a.hom ⊗ₘ b.hom) ≫ (β_ x y).hom ≫ i') ≫ g ≫
          (j' ≫ υ.inv) := by
        show h.tensorIso.inv.app T ≫ q.evaluation' ≫ υ.inv = _
        rw [hq]
        show h.tensorIso.inv.app T ≫ ((a.hom ⊗ₘ b.hom) ≫ (β_ x y).hom ≫ p'.evaluation') ≫ υ.inv = _
        rw [he]
        exact comp_regroup _ _ _ _ _ _ _
      rw [hf]
      exact arrowClass_conj _ _ _ _ (IsIso.comp_isIso' inferInstance
          (IsIso.comp_isIso' inferInstance
        (IsIso.comp_isIso' inferInstance hi'))) (IsIso.comp_isIso' hj' inferInstance)
    exact key i _ j hi hj hp

section Reflect

variable {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1} (Z : A ⟶ A')

/-- Dualizability comes back along a map which is an equivalence of homotopy categories. -/
theorem isDualizable_of_map (hA : IsSymmetricMonoidal A) (hA' : IsSymmetricMonoidal A')
    (h₁ : (hoCat.map (Z.app (1 : ℕ))).IsEquivalence) {x : (A.obj (1 : ℕ)).Obj}
    {x' : (A'.obj (1 : ℕ)).Obj} (e : (hoCat.map (Z.app (1 : ℕ))).obj (hoCat.mk x) ≅ hoCat.mk x')
    (hx : IsDualizable hA' x') : IsDualizable hA x := by
  obtain ⟨hm⟩ := HigherCat.InducedComparisons.nonempty_braided_map
    (m := (hoSymmMonoidal hA).1) (s := (hoSymmMonoidal hA).2)
    (m' := (hoSymmMonoidal hA').1) (s' := (hoSymmMonoidal hA').2)
    (hoSymmMonoidal_nonempty_comparisons hA) hA (hoSymmMonoidal_nonempty_comparisons hA') Z
  let m := (hoSymmMonoidal hA).1
  let m' := (hoSymmMonoidal hA').1
  let F := hoCat.map (Z.app (1 : ℕ))
  obtain ⟨d⟩ := hx
  let d' : @HasRightDual _ _ m' (F.obj (hoCat.mk x)) :=
    @HasRightDual.mk _ _ m' _ d.rightDual (@exactPairingCongrLeft _ _ m' _ _ _ d.exact e)
  exact ⟨@hasRightDualOfEquivalence _ _ _ _ m m' F hm.toMonoidal _
    F.asEquivalence.toAdjunction _ _ d'⟩

/-- Universality comes back along a map which is fully faithful on homotopy categories. -/
theorem isUniversalArrow_of_map [(hoCat.map (Z.app (2 : ℕ))).Full]
    [(hoCat.map (Z.app (2 : ℕ))).Faithful] [(hoCat.map (Z.app (1 : ℕ))).Faithful]
    {T : hoCat (A.obj (2 : ℕ))} {U : hoCat (A.obj (1 : ℕ))}
    {f : (hoCat.map (A.map (SegalGamma.ofFun (m' := 1) ![1, 1]))).obj T ⟶ U}
    (hf : IsUniversalArrow A' (eqToHom (hoCat_map_app_obj Z _ T).symm ≫
      (hoCat.map (Z.app (1 : ℕ))).map f)) : IsUniversalArrow A f := by
  intro S j g
  let Φ₁ := hoCat.map (Z.app (1 : ℕ))
  let Φ₂ := hoCat.map (Z.app (2 : ℕ))
  obtain ⟨Ψ, ⟨h₀, hΨ⟩, hu⟩ := hf (Φ₂.obj S)
    (eqToIso (hoCat_map_app_obj Z _ S).symm ≪≫ Φ₁.mapIso j ≪≫ eqToIso (hoCat_map_app_obj Z _ T))
    (eqToHom (hoCat_map_app_obj Z _ S).symm ≫ Φ₁.map g)
  have nat : ∀ (b : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)) (χ : S ⟶ T),
      (hoCat.map (A'.map b)).map (Φ₂.map χ) = eqToHom (hoCat_map_app_obj Z b S).symm ≫
        Φ₁.map ((hoCat.map (A.map b)).map χ) ≫ eqToHom (hoCat_map_app_obj Z b T) :=
    fun b χ => Functor.congr_hom (hoCat_map_comp_app Z b).symm χ
  refine ⟨Φ₂.preimage Ψ, ⟨Φ₁.map_injective ?_, Φ₁.map_injective ?_⟩, fun χ ⟨k₀, k⟩ => ?_⟩
  · have := nat (SegalGamma.segalMorphism 2 0) (Φ₂.preimage Ψ)
    rw [Φ₂.map_preimage, h₀] at this
    simpa [cancel_epi, cancel_mono] using this.symm
  · have := nat (SegalGamma.ofFun (m' := 1) ![1, 1]) (Φ₂.preimage Ψ)
    rw [Φ₂.map_preimage] at this
    rw [this] at hΨ
    simpa [cancel_epi, Φ₁] using hΨ
  · refine Φ₂.map_injective ((hu _ ⟨?_, ?_⟩).trans (Φ₂.map_preimage Ψ).symm)
    · rw [nat, k₀]
      simp [Φ₁]
    · rw [nat, ← k]
      simp [Φ₁]

/-- **Universal arrows lift along levelwise equivalences.** -/
theorem exists_universalArrow_lift (hA : IsSymmetricMonoidalComplete A)
    (hA' : IsSymmetricMonoidalComplete A')
    (hZ : ∀ k : ℕ, (hoCat.map (Z.app k)).IsEquivalence)
    {T' : hoCat (A'.obj (2 : ℕ))} {O' : hoCat (A'.obj (0 : ℕ))}
    {f' : (hoCat.map (A'.map (SegalGamma.ofFun (m' := 1) ![1, 1]))).obj T' ⟶
      (hoCat.map (A'.map (SegalGamma.ofFun (m' := 1) ![]))).obj O'}
    (hf : IsUniversalArrow A' f')
    (hd : IsDualizable hA'.1 ((hoCat.map (A'.map (SegalGamma.segalMorphism 2 0))).obj T').as) :
    ∃ (T : hoCat (A.obj (2 : ℕ))) (O : hoCat (A.obj (0 : ℕ)))
      (f : (hoCat.map (A.map (SegalGamma.ofFun (m' := 1) ![1, 1]))).obj T ⟶
        (hoCat.map (A.map (SegalGamma.ofFun (m' := 1) ![]))).obj O),
      IsUniversalArrow A f ∧
        IsDualizable hA.1 ((hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).obj T).as ∧
        Nonempty ((hoCat.map (Z.app (1 : ℕ))).obj
            ((hoCat.map (A.map (SegalGamma.segalMorphism 2 1))).obj T) ≅
          (hoCat.map (A'.map (SegalGamma.segalMorphism 2 1))).obj T') ∧
        arrowClass (hA'.2 (1 : ℕ)) ((hoCat.map (Z.app (1 : ℕ))).map f) =
          arrowClass (hA'.2 (1 : ℕ)) f' := by
  have := hZ 0
  have := hZ 1
  have := hZ 2
  let F₀ := hoCat.map (Z.app (0 : ℕ))
  let F₁ := hoCat.map (Z.app (1 : ℕ))
  let F₂ := hoCat.map (Z.app (2 : ℕ))
  let T := F₂.objPreimage T'
  let O := F₀.objPreimage O'
  let u := eqToIso (hoCat_map_app_obj Z (SegalGamma.ofFun (m' := 1) ![1, 1]) T) ≪≫
    (hoCat.map (A'.map (SegalGamma.ofFun (m' := 1) ![1, 1]))).mapIso (F₂.objObjPreimageIso T')
  let v := eqToIso (hoCat_map_app_obj Z (SegalGamma.ofFun (m' := 1) ![]) O) ≪≫
    (hoCat.map (A'.map (SegalGamma.ofFun (m' := 1) ![]))).mapIso (F₀.objObjPreimageIso O')
  let side := fun b : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ) =>
    eqToIso (hoCat_map_app_obj Z b T) ≪≫
      (hoCat.map (A'.map b)).mapIso (F₂.objObjPreimageIso T')
  let f := F₁.preimage (u.hom ≫ f' ≫ v.inv)
  refine ⟨T, O, f, ?_, isDualizable_of_map Z hA.1 hA'.1 (hZ 1) (side _) hd, ⟨side _⟩, ?_⟩
  · refine isUniversalArrow_of_map Z
      (hf.of_iso (F₂.objObjPreimageIso T') v.symm ?_)
    simp [f, u, F₁]
  · show arrowClass (hA'.2 (1 : ℕ)) (F₁.map f) = _
    rw [show F₁.map f = u.hom ≫ f' ≫ v.inv from F₁.map_preimage _]
    exact arrowClass_conj _ _ _ _ u.isIso_hom v.isIso_inv

end Reflect

end HigherFusion.Arm

end
