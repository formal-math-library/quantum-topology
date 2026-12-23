/-
Fixed morphisms and the symmetry of families over the circle in a part.
-/
import Canon.FusionFieldTheory.Proofs.Extension.PartTwoHom
import Canon.FusionFieldTheory.Proofs.Powers.CircleFixed

/-!
# Families over the circle in a part

In a part on classes of semisimple bimodule categories between separable tensor categories the
3-morphisms between 2-morphisms are bimodule transformations between semisimple labels, and form
discrete spaces. So between families over the circle above constant 1-morphisms of the part a
morphism is fixed by the automorphisms of its ends and two different morphisms one way give two
different ones back.

## Main results

* `FusionFieldTheory.Powers.exists_forall_conj_eq_circle_part`: **fixed morphisms.**
* `FusionFieldTheory.Powers.nontrivial_circle_part_symm`: **the symmetry.**
* `FusionFieldTheory.Powers.fixed_and_symm_powerTarget_part`: both in the power of the part.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionOne (evalPower constPower)
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Dualizable (HasEdgesIn EdgeClasses separableEdges exists_bimodule_regular
  finite_hom)
open TensorCat

noncomputable section

namespace FusionFieldTheory.Powers

variable {k : Type} [Field k] [CharZero k] {A D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) (hD : IsSymmetricMonoidalComplete D)
  {F : Set (EdgeClasses A)} (hF : F ⊆ separableEdges P) {ι : D ⟶ A}
  (hι : ∀ m K, CobordismLow.DualLink.IsComponentInclusion ((ι.app m).app K) ∧
    ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔ HasEdgesIn F m K z)
  {x y : (D.obj (1 : ℕ)).Obj} {u v : ((D.obj (1 : ℕ)).homSpace x y).Obj}

include hD P hF hι in
/-- Families of 2-morphisms over constant 1-morphisms of the part have their morphisms detected
at the base point, and form the arrows of a complete space. -/
theorem faithful_evalPower_twoHom_part :
    IsCompleteNFoldSegal (powerSpace circle (((D.obj (1 : ℕ)).homSpace x y).homSpace u v)) ∧
      (hoCat.map
        (evalPower (((D.obj (1 : ℕ)).homSpace x y).homSpace u v) circleBase)).Faithful := by
  let Y := D.obj (1 : ℕ)
  have hYc : IsCompleteNFoldSegal (powerSpace circle Y) :=
    (isSymmetricMonoidalComplete_powerTarget circle hD).2 _
  refine ⟨(isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace hYc _ _) _ _).of_iso
      (asIso (powerTwoHomSpace circle Y x y u v)).symm, ?_⟩
  obtain ⟨_, _, _, _, -, -, -, -, -, hdisc⟩ := exists_twoHom_label P hD hF hι u v
  have := faithful_baseValue (objMap_evalPower_constObj circleBase x)
    (objMap_evalPower_constObj circleBase y)
    (objMap_evalPower_homSpaceMap_constPower circleBase Y _ _ u)
    (objMap_evalPower_homSpaceMap_constPower circleBase Y _ _ v) (hD.2 _) hYc hdisc
  have : (hoCat.map (powerTwoHomSpace circle Y x y u v)).Faithful := (full_faithful_hoCat_map _).2
  rw [← powerTwoHomSpace_evalPower circleBase Y x y u v, hoCat.map_comp]
  infer_instance

include hD P hF hι in
/-- **Fixed morphisms.** Between any two families of 2-morphisms over constant 1-morphisms of the
part a morphism is fixed by the automorphisms of its ends. -/
theorem exists_forall_conj_eq_circle_part
    (p q : hoCat (powerSpace circle (((D.obj (1 : ℕ)).homSpace x y).homSpace u v))) :
    ∃ z : p ⟶ q, ∀ (i : p ≅ p) (j : q ≅ q), i.hom ≫ z ≫ j.hom = z := by
  obtain ⟨C, E, M, N, -, -, -, -, ⟨e⟩, -⟩ := exists_twoHom_label P hD hF hι u v
  have hW : IsCompleteNFoldSegal (((D.obj (1 : ℕ)).homSpace x y).homSpace u v) :=
    isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace (hD.2 _) _ _) _ _
  have : SSet.KanComplex
      ((((D.obj (1 : ℕ)).homSpace x y).homSpace u v).zeroSlice _⦋0⦌) := hW.2.1 _
  obtain ⟨hWc, _⟩ := faithful_evalPower_twoHom_part P hD hF hι (u := u) (v := v)
  have := isEquivalence_threeFunctor P M N
  exact exists_forall_conj_eq_circle hW hWc
    (exists_forall_conj_eq_of_equivalence e.functor
      (fun p q ↦ Extension.exists_forall_conj_eq (threeFunctor P M N) p q)) p q

include hD P hF hι in
/-- **The symmetry.** Two different morphisms one way between families of 2-morphisms over
constant 1-morphisms of the part give two different ones back. -/
theorem nontrivial_circle_part_symm
    (p q : hoCat (powerSpace circle (((D.obj (1 : ℕ)).homSpace x y).homSpace u v)))
    (h : Nontrivial (p ⟶ q)) : Nontrivial (q ⟶ p) := by
  obtain ⟨C, E, M, N, hC, hE, _, _, ⟨e⟩, -⟩ := exists_twoHom_label P hD hF hι u v
  have hW : IsCompleteNFoldSegal (((D.obj (1 : ℕ)).homSpace x y).homSpace u v) :=
    isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace (hD.2 _) _ _) _ _
  have : SSet.KanComplex
      ((((D.obj (1 : ℕ)).homSpace x y).homSpace u v).zeroSlice _⦋0⦌) := hW.2.1 _
  obtain ⟨hWc, _⟩ := faithful_evalPower_twoHom_part P hD hF hι (u := u) (v := v)
  have := isEquivalence_threeFunctor P M N
  have : ∀ F G : M ⟶ N, Module.Finite k (F ⟶ G) := finite_hom
  exact nontrivial_circle_hom_symm (k := k) hW hWc (threeFunctor P M N ⋙ e.functor)
    (exists_bimodule_regular hC hE) p q h

variable (x y u v) in
include hD P hF hι in
/-- **In the power.** Between families over constant 1-morphisms of the part, read in the power
of the part, a morphism is fixed and two different ones go both ways. -/
theorem fixed_and_symm_powerTarget_part
    (p q : hoCat (((powerSpace circle (D.obj (1 : ℕ))).homSpace (constObj circle x)
      (constObj circle y)).homSpace
      (objMap (homSpaceMap (constPower (D.obj (1 : ℕ)) circle) x y) u)
      (objMap (homSpaceMap (constPower (D.obj (1 : ℕ)) circle) x y) v))) :
    (∃ z : p ⟶ q, ∀ (i : p ≅ p) (j : q ≅ q), i.hom ≫ z ≫ j.hom = z) ∧
      (Nontrivial (p ⟶ q) → Nontrivial (q ⟶ p)) := by
  let ψ := powerTwoHomSpace circle (D.obj (1 : ℕ)) x y u v
  have hψ : (hoCat.map ψ).IsEquivalence := isEquivalence_hoCat_map ψ
  refine ⟨exists_forall_conj_eq_of_equivalence (hoCat.map ψ)
    (exists_forall_conj_eq_circle_part P hD hF hι) p q, fun h ↦ ?_⟩
  let G := (hoCat.map ψ).inv
  have hG : G.FullyFaithful := .ofFullyFaithful G
  exact (hG.homEquiv (X := q) (Y := p)).nontrivial_congr.2
    (nontrivial_circle_part_symm P hD hF hι _ _
      ((hG.homEquiv (X := p) (Y := q)).nontrivial_congr.1 h))

end FusionFieldTheory.Powers
