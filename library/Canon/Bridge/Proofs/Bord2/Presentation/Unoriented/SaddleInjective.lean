/-
The reversed cusp flip determines the saddle which occurs in it.
-/
import Canon.Other.Proofs.Lemmas.TQFT.Extended.CoevaluationFlips
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Reduction.CoevEquivalence
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.TensorFunctor

/-!
# The reversed cusp flip determines its saddle

In elbow cells whose turned saddle is the counit of an adjunction and whose cusps are inverse, no
other cell can replace the saddle in the first side of the reversed cusp flip: that side
determines the mate of the saddle, bent by the evaluation, and bending with an evaluation is an
equivalence.

## Main results

* `Canon.DualData.isEquivalence_evTensor`: bending back with the evaluation is an equivalence.
* `Canon.Bord2.ElbowCells.eq_saddle'_of_flipCuspSaddleRev_eq`: the saddle is determined.
-/

namespace Canon

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData

universe w v u

namespace DualData

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {a : B}
  (d : DualData a) (b : B)

/-- Bending back with the evaluation is an equivalence of categories. -/
theorem isEquivalence_evTensor : (d.evTensor b).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (d.coevTensor b) (d.evTensor b)
    (d.coevTensorEvTensorIso b).symm (d.evTensorCoevTensorIso b)).isEquivalence_inverse

end DualData

namespace Bord2

/-- A 2-morphism from the identity is determined by its composite with the counit of an adjunction
beside another 1-morphism. -/
theorem eq_of_counit_whisker {B : Type u} [Bicategory.{w, v} B] {X a : B} {f g : X ⟶ a}
    {u : a ⟶ X} {T : f ≫ u ⟶ 𝟙 X} {η : 𝟙 a ⟶ u ≫ f}
    (hη : 𝟙 u ⊗≫ η ▷ u ⊗≫ u ◁ T ⊗≫ 𝟙 u = 𝟙 u) {v v' : 𝟙 a ⟶ u ≫ g}
    (h : 𝟙 f ⊗≫ f ◁ v ⊗≫ T ▷ g ⊗≫ 𝟙 g = 𝟙 f ⊗≫ f ◁ v' ⊗≫ T ▷ g ⊗≫ 𝟙 g) : v = v' := by
  have key : ∀ x : 𝟙 a ⟶ u ≫ g,
      η ⊗≫ u ◁ (𝟙 f ⊗≫ f ◁ x ⊗≫ T ▷ g ⊗≫ 𝟙 g) ⊗≫ 𝟙 (u ≫ g) = x := by
    intro x
    calc _ = 𝟙 _ ⊗≫ (η ▷ 𝟙 a ≫ (u ≫ f) ◁ x) ⊗≫ u ◁ T ▷ g ⊗≫ 𝟙 (u ≫ g) := by bicategory
      _ = 𝟙 _ ⊗≫ x ⊗≫ (𝟙 u ⊗≫ η ▷ u ⊗≫ u ◁ T ⊗≫ 𝟙 u) ▷ g ⊗≫ 𝟙 (u ≫ g) := by
          rw [← whisker_exchange]; bicategory
      _ = _ := by rw [hη]; bicategory
  rw [← key v, ← key v', h]

namespace ElbowCells

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
  {a b : B} {e : tensorObj a b ⟶ unit} {c : unit ⟶ tensorObj a b}
  {e' : tensorObj b a ⟶ unit} {c' : unit ⟶ tensorObj b a} (d : ElbowCells a b e c e' c')

/-- The same cells with another saddle on the turned elbows. -/
abbrev withSaddle' (η : e' ≫ c' ⟶ 𝟙 (tensorObj b a)) : ElbowCells a b e c e' c' :=
  { d with saddle' := ⟨η, d.saddle'.inv⟩ }

/-- If a cup and a saddle cancel on the turned evaluation, any cell of the shape of the saddle is
the saddle after the mate of that cell. -/
theorem eq_mate_comp_saddle' (η : e' ≫ c' ⟶ 𝟙 (tensorObj b a))
    (hM : d.turn.cupSaddleEv = 𝟙 e') :
    η = e' ◁ (d.withSaddle' η).turn.cupSaddle ≫ d.saddle'.hom := by
  symm
  calc _ = 𝟙 _ ⊗≫ e' ◁ d.cup' ▷ c' ⊗≫ ((e' ≫ c') ◁ η ≫ d.saddle'.hom ▷ 𝟙 _) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((ρ_ e').inv ≫ e' ◁ d.cup' ⊗≫ d.saddle'.hom ▷ e' ≫ (λ_ e').hom) ▷ c' ⊗≫
        η ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      bicategory
    _ = η := by
      change 𝟙 _ ⊗≫ d.turn.cupSaddleEv ▷ c' ⊗≫ η ⊗≫ 𝟙 _ = η
      rw [hM]
      bicategory

/-- A saddle after a cell on the turned coevaluation, beside a strand. -/
theorem rightSaddle_whiskerLeft (ψ : c' ⟶ c') :
    (d.withSaddle' (e' ◁ ψ ≫ d.saddle'.hom)).rightSaddle =
      foldRight e' ◁ ((rightUnitor a).hom ◁
        (tensorHom₂ (𝟙 (𝟙 a)) ψ ▷ (associator a b a).inv)) ≫ d.rightSaddle := by
  have n := HomFunctor.compTensorLeft_natural_right a e' ψ
  have split : tensorHom₂ (𝟙 (𝟙 a)) (e' ◁ ψ ≫ d.saddle'.hom) =
      tensorHom₂ (𝟙 (𝟙 a)) (e' ◁ ψ) ≫ tensorHom₂ (𝟙 (𝟙 a)) d.saddle'.hom := by
    rw [← HomFunctor.tensorHom₂_comp, Category.comp_id]
  let α := (associator a b a).hom
  let α' := (associator a b a).inv
  let r := (rightUnitor a).hom
  let r' := (rightUnitor a).inv
  symm
  calc _ = 𝟙 _ ⊗≫ (α ≫ tensorHom (𝟙 a) e') ◁ ((r' ≫ r) ◁ tensorHom₂ (𝟙 (𝟙 a)) ψ ≫
          (rightUnitor a).counit.hom ▷ tensorHom (𝟙 a) c') ▷ α' ⊗≫
        α ◁ ((compTensorLeft a e' c').hom ≫ tensorHom₂ (𝟙 (𝟙 a)) d.saddle'.hom ≫
          (tensorId a (tensorObj b a)).hom) ▷ α' ⊗≫ (associator a b a).unit.inv := by
        dsimp only [rightSaddle, compTensorLeft, Iso.trans_hom, Iso.symm_hom, α, α', r, r']
        bicategory
    _ = 𝟙 _ ⊗≫ (α ≫ tensorHom (𝟙 a) e') ◁ (rightUnitor a).counit.hom ▷
          (tensorHom (𝟙 a) c' ≫ α') ⊗≫
        α ◁ ((tensorHom (𝟙 a) e' ◁ tensorHom₂ (𝟙 (𝟙 a)) ψ ≫ (compTensorLeft a e' c').hom) ≫
          tensorHom₂ (𝟙 (𝟙 a)) d.saddle'.hom ≫ (tensorId a (tensorObj b a)).hom) ▷ α' ⊗≫
        (associator a b a).unit.inv := by
        rw [whisker_exchange]
        dsimp only [compTensorLeft, Iso.trans_hom, Iso.symm_hom, α, α', r, r']
        bicategory
    _ = _ := by
        rw [n]
        dsimp only [withSaddle', rightSaddle, CellPair.hom]
        rw [split]
        dsimp only [compTensorLeft, Iso.trans_hom, Iso.symm_hom, α, α', r, r']
        bicategory

/-- The first side of the reversed cusp flip determines the saddle in it. -/
theorem eq_saddle'_of_flipCuspSaddleRev_eq (hM₁ : d.turn.cupSaddle = 𝟙 c')
    (hM₂ : d.turn.cupSaddleEv = 𝟙 e') (hp : d.cuspFst.hom ≫ d.cuspFst.inv = 𝟙 _)
    (hp' : d.cuspFst.inv ≫ d.cuspFst.hom = 𝟙 _) (hq : Nonempty (zigzagSnd e c' ≅ 𝟙 b))
    (η : e' ≫ c' ⟶ 𝟙 (tensorObj b a))
    (h : (d.withSaddle' η).flipCuspSaddleRev = d.flipCuspSaddleRev) : η = d.saddle'.hom := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : c' ⟶ c', η = e' ◁ ψ ≫ d.saddle'.hom :=
    ⟨_, d.eq_mate_comp_saddle' η hM₂⟩
  subst hψ
  let cAdj : c' ⊣ e' :=
    { unit := d.cup'
      counit := d.saddle'.hom
      left_triangle := by
        calc _ = (λ_ c').hom ≫ d.turn.cupSaddle ≫ (ρ_ c').inv := by dsimp [leftZigzag]; bicategory
          _ = _ := by rw [hM₁, Category.id_comp]
      right_triangle := by
        calc _ = (ρ_ e').hom ≫ d.turn.cupSaddleEv ≫ (λ_ e').inv := by
              dsimp [rightZigzag]; bicategory
          _ = _ := by rw [hM₂, Category.id_comp] }
  obtain ⟨u, hu⟩ := exists_counit_triangle (S := d.rightSaddle)
    (BicatAdjunction.ofIsoRight ((Canon.Equivalence.homAdjunction (rightUnitor a)).comp
      ((BicatAdjunction.tensor (Bicategory.Adjunction.id a) cAdj).comp
        (Canon.Equivalence.invAdjunction (associator a b a)))) (α_ _ _ _)) (by
    simp only [BicatAdjunction.ofIsoRight, Bicategory.Adjunction.comp,
      Bicategory.Adjunction.compCounit, id_tensor_counit]
    (dsimp only [rightSaddle, compTensorLeft, Iso.trans_hom, Iso.symm_hom]; bicategory))
  let X : unfoldRight c' ⟶ unfoldRight c' :=
    (rightUnitor a).hom ◁ (tensorHom₂ (𝟙 (𝟙 a)) ψ ▷ (associator a b a).inv)
  let v : 𝟙 a ⟶ unfoldRight c' ≫ foldLeft e := d.cuspFst.inv ⊗≫ 𝟙 (unfoldRight c' ≫ foldLeft e)
  have hv : v ≫ X ▷ foldLeft e = v := by
    refine eq_of_counit_whisker (f := foldRight e') (g := foldLeft e) hu ?_
    calc _ = (d.withSaddle' (e' ◁ ψ ≫ d.saddle'.hom)).flipCuspSaddleRev := by
          have hr := d.rightSaddle_whiskerLeft ψ
          calc _ = 𝟙 (foldRight e') ⊗≫ foldRight e' ◁ v ⊗≫
                (foldRight e' ◁ X ≫ d.rightSaddle) ▷ foldLeft e ⊗≫ 𝟙 (foldLeft e) := by
                dsimp only [rightSaddle, X, v, compTensorLeft, Iso.trans_hom, Iso.symm_hom]
                bicategory
            _ = 𝟙 (foldRight e') ⊗≫ foldRight e' ◁ v ⊗≫
                (d.withSaddle' (e' ◁ ψ ≫ d.saddle'.hom)).rightSaddle ▷ foldLeft e ⊗≫
                  𝟙 (foldLeft e) := by rw [hr]
            _ = _ := by
              dsimp only [flipCuspSaddleRev, rightSaddle, withSaddle', v, compTensorLeft,
                Iso.trans_hom, Iso.symm_hom]
              bicategory
      _ = d.flipCuspSaddleRev := h
      _ = _ := by
          dsimp only [flipCuspSaddleRev, rightSaddle, v, compTensorLeft, Iso.trans_hom,
            Iso.symm_hom]
          bicategory
  have hX : X ▷ foldLeft e = 𝟙 _ := by
    have e₁ : (𝟙 (unfoldRight c' ≫ foldLeft e) ⊗≫ d.cuspFst.hom) ≫ v = 𝟙 _ := by
      calc _ = 𝟙 (unfoldRight c' ≫ foldLeft e) ⊗≫ (d.cuspFst.hom ≫ d.cuspFst.inv) ⊗≫
            𝟙 (unfoldRight c' ≫ foldLeft e) := by dsimp only [v]; bicategory
        _ = _ := by rw [hp]; bicategory
    rw [← Category.id_comp (X ▷ foldLeft e), ← e₁, Category.assoc, hv]
  let D : DualData a :=
    { dual := b
      ev := e
      coev := c'
      zigzag := ⟨⟨d.cuspFst.hom, d.cuspFst.inv, hp, hp'⟩⟩
      zigzag' := hq }
  have := D.isEquivalence_evTensor a
  have hψ : ψ = 𝟙 c' := (D.evTensor a).map_injective (by
    refine Eq.trans ?_ ((D.evTensor a).map_id c').symm
    change ((rightUnitor a).hom ◁ tensorHom₂ (𝟙 (𝟙 a)) ψ) ▷
      ((associator a b a).inv ≫ tensorHom e (𝟙 a) ≫ (leftUnitor a).hom) = _
    calc _ = 𝟙 _ ⊗≫ X ▷ foldLeft e ⊗≫ 𝟙 _ := by dsimp only [X]; bicategory
      _ = _ := by rw [hX]; bicategory)
  rw [hψ, Bicategory.whiskerLeft_id, Category.id_comp]

end ElbowCells

end Bord2

end Canon
