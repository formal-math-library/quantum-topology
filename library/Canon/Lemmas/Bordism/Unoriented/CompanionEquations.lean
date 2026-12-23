/-
The companion equations, companion equivalences and the symmetry and unit laws of companions.
-/
import Canon.Lemmas.Bordism.Unoriented.BraidFamily
import Canon.Lemmas.Bordism.Unoriented.BordismData
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The companion equations in the unoriented bordism bicategory

For a diffeomorphism `φ` of closed manifolds the cylinder `companion φ` has two squares of
cylinders, one over `(id, φ)` and one over `(φ, id)`.  Pasted along the companion they give the
square of the identity 1-morphisms over `(φ, φ)`, and pasted side by side they give the composite
of the unitors, which is the identity square of `companion φ`.  So `companion φ` is a companion of
`φ`, and the companion of the inverse diffeomorphism makes it an adjoint equivalence, hence a left
and a right adjoint of it.

## Main results

* `Unoriented.CobBicat.squareCell_companion_squares`: the two squares are identities up to the
  comparisons with composites.
* `Unoriented.CobBicat.companion_equation_vertical`, `companion_equation_horizontal`: the two
  companion equations.
* `Unoriented.CobBicat.exists_equivalence_companion`, `nonempty_adjunction_companion`: the
  companion of the inverse diffeomorphism is inverse and adjoint on both sides.
* `Unoriented.CobBicat.companionSum_sumComm`: the comparison with disjoint unions commutes with
  the exchange of summands.
* `Unoriented.CobBicat.squareCell_emptySum_natural`, `squareCell_sumEmpty_natural`: the empty
  manifold is a unit of the disjoint union of bordisms and of their 2-morphisms.
-/

open scoped ContDiff
open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

noncomputable section

namespace Unoriented

open Unoriented.BordismB Unoriented.BordismB.TwoBordism

namespace CobBicat

variable {m : ℕ} {X X' Y Y' Z Z' : CobBicat m}

/-- The square of cylinders of a commuting square `χ ; ψ = φ ; χ'` of diffeomorphisms gives the
composite of the comparisons with the two composites. -/
theorem squareCell_companion_eq {φ : Tight X X'} {ψ : Tight Y Y'} {χ : Tight X Y}
    {χ' : Tight X' Y'} (hc : χ.trans ψ = φ.trans χ')
    (h : BordismB.IsOver φ ψ (S := companion χ) (T := companion χ')
      (cylinderCongrDiffeomorph φ)) :
    (squareCell (f := companion χ) (g := companion χ') (cylinderCongrDiffeomorph φ) h).hom =
      (companionComp χ ψ).hom ≫ eqToHom (congrArg companion hc) ≫ (companionComp φ χ').inv :=
  (congrArg Iso.hom (cell_squareDiffeo (isCellMap_of_isOver h) (companionSquare hc)
    fun _ => rfl)).trans (cell_companion hc)

/-! ### The companion equations -/

/-- The two squares of cylinders at a companion exist and are identity 2-morphisms once the
identity cylinders are read as identity 1-morphisms. -/
theorem squareCell_companion_squares (φ : Tight X Y) :
    (∃ h : BordismB.IsOver (Tight.refl X) φ (S := companion (Tight.refl X)) (T := companion φ)
        (cylinderCongrDiffeomorph (Tight.refl X)),
      (squareCell (f := companion (Tight.refl X)) (g := companion φ)
        (cylinderCongrDiffeomorph (Tight.refl X)) h).hom = 𝟙 _) ∧
    ∃ h : BordismB.IsOver φ (Tight.refl Y) (S := companion φ) (T := companion (Tight.refl Y))
        (cylinderCongrDiffeomorph φ),
      (squareCell (f := companion φ) (g := companion (Tight.refl Y))
        (cylinderCongrDiffeomorph φ) h).hom = 𝟙 _ := by
  have key : ∀ {P Q P' Q' : CobBicat m} {α : Tight P P'} {β : Tight Q Q'} {χ : Tight P Q}
      {χ' : Tight P' Q'} (hc : χ.trans β = α.trans χ'),
      ∃ h : BordismB.IsOver α β (S := companion χ) (T := companion χ')
        (cylinderCongrDiffeomorph α),
      (squareCell (f := companion χ) (g := companion χ') (cylinderCongrDiffeomorph α) h).hom =
        (companionComp χ β).hom ≫ eqToHom (congrArg companion hc) ≫ (companionComp α χ').inv := by
    intro P Q P' Q' α β χ χ' hc
    obtain ⟨e, he, h⟩ := isCellMap_collarDiffeo (f := companion χ) (g := companion χ') (φ := α)
      (ψ := β) (companionSquare hc) fun _ => rfl
    have h₀ : BordismB.IsOver α β (S := companion χ) (T := companion χ')
        (cylinderCongrDiffeomorph α) :=
      (show e = cylinderCongrDiffeomorph α from Diffeomorph.ext he) ▸ h
    exact ⟨h₀, squareCell_companion_eq hc h₀⟩
  obtain ⟨h₁, e₁⟩ := key (α := Tight.refl X) (β := φ) (χ := Tight.refl X) (χ' := φ) rfl
  obtain ⟨h₂, e₂⟩ := key (α := φ) (β := Tight.refl Y) (χ := φ) (χ' := Tight.refl Y) rfl
  exact ⟨⟨h₁, e₁.trans (by simp)⟩, ⟨h₂, e₂.trans (by simp)⟩⟩

/-- **First companion equation**: the square over `(id, φ)` pasted to the square over `(φ, id)`
along the companion is the square of the identity 1-morphisms over `(φ, φ)`. -/
theorem companion_equation_vertical (φ : Tight X Y)
    (h₁ : BordismB.IsOver (Tight.refl X) φ (S := companion (Tight.refl X)) (T := companion φ)
      (cylinderCongrDiffeomorph (Tight.refl X)))
    (h₂ : BordismB.IsOver φ (Tight.refl Y) (S := companion φ) (T := companion (Tight.refl Y))
      (cylinderCongrDiffeomorph φ))
    (h : BordismB.IsOver ((Tight.refl X).trans φ) (φ.trans (Tight.refl Y))
      (S := companion (Tight.refl X)) (T := companion (Tight.refl Y))
      (cylinderCongrDiffeomorph φ)) :
    companion (Tight.refl X) ◁ (companionComp φ (Tight.refl Y)).hom ≫
        (squareCell (f := companion (Tight.refl X)) (g := companion (Tight.refl Y))
          (cylinderCongrDiffeomorph φ) h).hom =
      (α_ _ _ _).inv ≫
        (squareCell (f := companion (Tight.refl X)) (g := companion φ)
          (cylinderCongrDiffeomorph (Tight.refl X)) h₁).hom ▷ companion (Tight.refl Y) ≫
        (α_ _ _ _).hom ≫
        companion (Tight.refl X) ◁ (squareCell (f := companion φ) (g := companion (Tight.refl Y))
          (cylinderCongrDiffeomorph φ) h₂).hom ≫
        (α_ _ _ _).inv ≫
          (companionComp (Tight.refl X) φ).hom ▷ companion (Tight.refl Y) := by
  refine (congrArg (fun t => companion (Tight.refl X) ◁ (companionComp φ (Tight.refl Y)).hom ≫ t)
    (congrArg Iso.hom (cell_squareDiffeo (isCellMap_of_isOver h)
      (((squareDiffeo (isCellMap_of_isOver h₁)).relabelOut (Tight.refl Y)).trans
        ((squareDiffeo (isCellMap_of_isOver h₂)).relabelIn (Tight.refl X))) fun x => ?_))).trans
    (cell_trans _ _)
  exact (squareDiffeo_apply (isCellMap_of_isOver h₂) _).trans
    (congrArg (cylinderCongrDiffeomorph φ)
      (squareDiffeo_apply (isCellMap_of_isOver h₁) x))

/-- The square of the identity 1-morphisms over `(φ, φ)` of the first companion equation
exists. -/
theorem isOver_companion_refl (φ : Tight X Y) :
    BordismB.IsOver ((Tight.refl X).trans φ) (φ.trans (Tight.refl Y))
      (S := companion (Tight.refl X)) (T := companion (Tight.refl Y))
      (cylinderCongrDiffeomorph φ) :=
  ⟨1, one_pos, fun _ _ => rfl, fun _ _ => rfl⟩

/-- **Second companion equation**: the square over `(id, φ)` pasted side by side with the square
over `(φ, id)` is the composite of the unitors, the identity square of the companion. -/
theorem companion_equation_horizontal (φ : Tight X Y)
    (h₁ : BordismB.IsOver (Tight.refl X) φ (S := companion (Tight.refl X)) (T := companion φ)
      (cylinderCongrDiffeomorph (Tight.refl X)))
    (h₂ : BordismB.IsOver φ (Tight.refl Y) (S := companion φ) (T := companion (Tight.refl Y))
      (cylinderCongrDiffeomorph φ)) :
    (α_ _ _ _).hom ≫
        companion (Tight.refl X) ◁ (squareCell (f := companion φ) (g := companion (Tight.refl Y))
          (cylinderCongrDiffeomorph φ) h₂).hom ≫
        (α_ _ _ _).inv ≫
        (squareCell (f := companion (Tight.refl X)) (g := companion φ)
          (cylinderCongrDiffeomorph (Tight.refl X)) h₁).hom ▷ companion (Tight.refl Y) ≫
        (α_ _ _ _).hom =
      (ρ_ (𝟙 X ≫ companion φ)).hom ≫ (λ_ (companion φ)).hom ≫
        (ρ_ (companion φ)).inv ≫ (λ_ (companion φ ≫ 𝟙 Y)).inv := by
  obtain ⟨⟨_, e₁⟩, _, e₂⟩ := squareCell_companion_squares φ
  rw [e₁, e₂]
  change (α_ (𝟙 X) (companion φ) (𝟙 Y)).hom ≫ 𝟙 X ◁ 𝟙 (companion φ ≫ 𝟙 Y) ≫
    (α_ (𝟙 X) (companion φ) (𝟙 Y)).inv ≫ 𝟙 (𝟙 X ≫ companion φ) ▷ 𝟙 Y ≫
      (α_ (𝟙 X) (companion φ) (𝟙 Y)).hom = _
  bicategory

/-! ### The inverse and the adjoints of a companion -/

/-- The companion of a diffeomorphism followed by the companion of its inverse is isomorphic to
the identity 1-morphism. -/
theorem nonempty_iso_companion_comp_symm (φ : Tight X Y) (ψ : Tight Y X)
    (h : φ.trans ψ = Tight.refl X) : Nonempty (companion φ ≫ companion ψ ≅ 𝟙 X) :=
  ⟨companionComp φ ψ ≪≫ eqToIso (congrArg companion h)⟩

/-- A companion is an adjoint equivalence, with inverse the companion of the inverse
diffeomorphism. -/
theorem exists_equivalence_companion (φ : Tight X Y) :
    ∃ e : Bicategory.Equivalence X Y, e.hom = companion φ ∧ e.inv = companion φ.symm := by
  obtain ⟨a⟩ := nonempty_iso_companion_comp_symm φ φ.symm φ.self_trans_symm
  obtain ⟨b⟩ := nonempty_iso_companion_comp_symm φ.symm φ φ.symm_trans_self
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit a.symm b, rfl, rfl⟩

/-- The companion of the inverse diffeomorphism is a right and a left adjoint of the companion. -/
theorem nonempty_adjunction_companion (φ : Tight X Y) :
    Nonempty (Bicategory.Adjunction (companion φ) (companion φ.symm)) ∧
      Nonempty (Bicategory.Adjunction (companion φ.symm) (companion φ)) := by
  obtain ⟨a⟩ := nonempty_iso_companion_comp_symm φ φ.symm φ.self_trans_symm
  obtain ⟨b⟩ := nonempty_iso_companion_comp_symm φ.symm φ φ.symm_trans_self
  constructor
  · exact
      ⟨{ unit := a.inv
         counit := (adjointifyCounit a.symm b).hom
         left_triangle := congrArg Iso.hom (adjointifyCounit_left_triangle a.symm b)
         right_triangle :=
           (Bicategory.Equivalence.mkOfAdjointifyCounit a.symm b).right_triangle_hom }⟩
  · exact
      ⟨{ unit := b.inv
         counit := (adjointifyCounit b.symm a).hom
         left_triangle := congrArg Iso.hom (adjointifyCounit_left_triangle b.symm a)
         right_triangle :=
           (Bicategory.Equivalence.mkOfAdjointifyCounit b.symm a).right_triangle_hom }⟩

/-! ### Disjoint unions -/

/-- The cancellation behind the compatibility of the comparison with the symmetry: two composites
agree when they agree after an isomorphism. -/
theorem paste_symmetry {C : Type*} [Category C] {A A' B D D' G G' H K : C} (O : A ⟶ A')
    (R : A' ⟶ D) (W : A ⟶ B) (cc : B ⟶ D) (e : D ⟶ D') (P : A' ⟶ G) (Ig : G' ≅ G)
    (Ic : K ≅ H) (cs : G' ⟶ K) (L : G ⟶ H) (cc' : K ⟶ D') (Q : D' ≅ H)
    (h₁ : W ≫ cc = O ≫ R) (h₂ : cs ≫ Ic.hom = Ig.hom ≫ L) (h₃ : Ic.hom = cc' ≫ Q.hom)
    (core : (R ≫ e) ≫ Q.hom = P ≫ L) :
    W ≫ cc ≫ e = (O ≫ P ≫ Ig.inv) ≫ cs ≫ cc' := by
  rw [← cancel_mono Q.hom]
  simp only [Category.assoc] at core ⊢
  rw [reassoc_of% h₁, core, ← h₃, h₂, Iso.inv_hom_id_assoc]

/-- Exchanging the summands after a disjoint union of diffeomorphisms is exchanging them before
the disjoint union in the other order. -/
theorem sum_trans_sumComm (φ : Tight X X') (ψ : Tight Y Y') :
    (φ.sum ψ).trans (ClosedManifold.sumComm X' Y') = (ClosedManifold.sumComm X Y).trans (ψ.sum φ) :=
  Diffeomorph.ext fun x => by rcases x with x | x <;> rfl

/-- The square which exchanges the summands of a disjoint union of companions carries the
comparison `companion φ ⊔ companion ψ ≅ companion (φ ⊔ ψ)` to that of `ψ` and `φ`: the bordism
of a diffeomorphism is compatible with the symmetry. -/
theorem companionSum_sumComm (φ : Tight X X') (ψ : Tight Y Y') :
    (companionSum φ ψ).hom ▷ companion (ClosedManifold.sumComm X' Y') ≫
        (companionComp (φ.sum ψ) (ClosedManifold.sumComm X' Y')).hom ≫
          eqToHom (congrArg companion (sum_trans_sumComm φ ψ)) =
      (squareCell (φ := ClosedManifold.sumComm X Y) (ψ := ClosedManifold.sumComm X' Y')
          (f := homSum (companion φ) (companion ψ)) (g := homSum (companion ψ) (companion φ))
          (sumCommBordism (BordismB.ofDiffeo φ) (BordismB.ofDiffeo ψ))
          (isOver_sumCommBordism _ _)).hom ≫
        companion (ClosedManifold.sumComm X Y) ◁ (companionSum ψ φ).hom ≫
          (companionComp (ClosedManifold.sumComm X Y) (ψ.sum φ)).hom := by
  have hc := sum_trans_sumComm φ ψ
  let s := ClosedManifold.sumComm X Y
  let t := ClosedManifold.sumComm X' Y'
  have hp := isCellMap_of_isOver (X := X.sum Y) (Y := X'.sum Y') (X' := Y.sum X)
    (Y' := Y'.sum X') (f := homSum (companion φ) (companion ψ))
    (g := homSum (companion ψ) (companion φ)) (φ := s) (ψ := t)
    (isOver_sumCommBordism (BordismB.ofDiffeo φ) (BordismB.ofDiffeo ψ))
  have core : ((relOut t).map (companionSum φ ψ).hom ≫ eqToHom (congrArg companion hc)) ≫
        (relOut (ψ.sum φ)).map (companionCylinder s).hom =
      (mapCyl (X := X.sum Y) (Y := Y'.sum X') (squareDiffeo hp)).hom ≫
        (relIn s).map (companionSum ψ φ).hom := by
    rw [companionSum_eq_mapCyl φ ψ, companionSum_eq_mapCyl ψ φ]
    refine (congrArg₂ (fun a b => a ≫ b) ((congrArg₂ (fun a b => a ≫ b)
      (relOut_mapCyl (X := X.sum Y) (Y := X'.sum Y') (Y' := Y'.sum X') t
        (companionSumDiffeo φ ψ)) (eqToHom_companion hc)).trans (mapCyl_trans_hom _ _))
      (relOut_mapCyl (X := X.sum Y) (Y := Y.sum X) (Y' := Y'.sum X') (ψ.sum φ)
        (companionDiffeo s))).trans ((mapCyl_trans_hom _ _).trans ?_)
    refine Eq.trans ?_ ((congrArg (fun u => _ ≫ u) (relIn_mapCyl (X := Y.sum X)
      (Y := Y'.sum X') (X' := X.sum Y) s (companionSumDiffeo ψ φ))).trans
        (mapCyl_trans_hom _ _)).symm
    refine congrArg Iso.hom (mapCyl_congr fun x => ?_)
    refine (congrArg (fun z => companionDiffeo s z) (companionCast_apply hc _)).trans ?_
    refine Eq.trans ?_ (congrArg (fun z => companionSumDiffeo ψ φ z)
      (squareDiffeo_apply hp x)).symm
    rcases x with x | x <;> rfl
  rw [companionComp_eq_outUnit (φ.sum ψ) t]
  exact paste_symmetry (outUnit t (homSum (companion φ) (companion ψ))).hom
    ((relOut t).map (companionSum φ ψ).hom) _ _ _
    (mapCyl (X := X.sum Y) (Y := Y'.sum X') (squareDiffeo hp)).hom
    (inUnit s (homSum (companion ψ) (companion φ))) (inUnit s (companion (ψ.sum φ)))
    (companion s ◁ (companionSum ψ φ).hom) ((relIn s).map (companionSum ψ φ).hom) _
    ((relOut (ψ.sum φ)).mapIso (companionCylinder s))
    (outUnit_natural t (companionSum φ ψ).hom) (inUnit_natural s (companionSum ψ φ).hom)
    (inUnit_companion s (ψ.sum φ)) core

/-- The 2-morphism of a diffeomorphism of bordisms is the cell of the isomorphism of relabelled
bordisms with the same values. -/
theorem squareCell_eq_cell_squareOfIsOver {φ : Tight X X'} {ψ : Tight Y Y'} {f : X ⟶ Y}
    {g : X' ⟶ Y'} (e : CoreDiffeo f g) (h : BordismB.IsOver φ ψ e) :
    squareCell e h = cell φ ψ (squareOfIsOver h) :=
  cell_squareDiffeo (isCellMap_of_isOver h) (squareOfIsOver h) fun _ => rfl

/-- **The empty manifold is a left unit of the disjoint union**: the squares
`∅ ⊔ f ≅ f` over `∅ ⊔ X ≅ X` and `∅ ⊔ Y ≅ Y` carry `id ⊔ η` to `η`. -/
theorem squareCell_emptySum_natural {f f₂ : X ⟶ Y} (η : f ⟶ f₂) :
    ((tensor m).map₂ (f := (𝟙 (emptyObj m) ×ₘ f)) (g := (𝟙 (emptyObj m) ×ₘ f₂))
          (𝟙 (𝟙 (emptyObj m)) ×ₘ η)) ▷ companion (ClosedManifold.emptySum Y) ≫
        (squareCell (φ := ClosedManifold.emptySum X) (ψ := ClosedManifold.emptySum Y)
          (f := homSum (𝟙 (emptyObj m)) f₂) (g := f₂) (emptySumBordism f₂)
          (isOver_emptySumBordism f₂)).hom =
      (squareCell (φ := ClosedManifold.emptySum X) (ψ := ClosedManifold.emptySum Y)
          (f := homSum (𝟙 (emptyObj m)) f) (g := f) (emptySumBordism f)
          (isOver_emptySumBordism f)).hom ≫ companion (ClosedManifold.emptySum X) ◁ η := by
  rw [squareCell_eq_cell_squareOfIsOver, squareCell_eq_cell_squareOfIsOver]
  exact cell_natural_mk (isOver_emptySumBordism f) (isOver_emptySumBordism f₂)
    (exists_related_emptySum η)

/-- **The empty manifold is a right unit of the disjoint union**: the squares
`f ⊔ ∅ ≅ f` over `X ⊔ ∅ ≅ X` and `Y ⊔ ∅ ≅ Y` carry `η ⊔ id` to `η`. -/
theorem squareCell_sumEmpty_natural {f f₂ : X ⟶ Y} (η : f ⟶ f₂) :
    ((tensor m).map₂ (f := (f ×ₘ 𝟙 (emptyObj m))) (g := (f₂ ×ₘ 𝟙 (emptyObj m)))
          (η ×ₘ 𝟙 (𝟙 (emptyObj m)))) ▷ companion (ClosedManifold.sumEmpty Y) ≫
        (squareCell (φ := ClosedManifold.sumEmpty X) (ψ := ClosedManifold.sumEmpty Y)
          (f := homSum f₂ (𝟙 (emptyObj m))) (g := f₂) (sumEmptyBordism f₂)
          (isOver_sumEmptyBordism f₂)).hom =
      (squareCell (φ := ClosedManifold.sumEmpty X) (ψ := ClosedManifold.sumEmpty Y)
          (f := homSum f (𝟙 (emptyObj m))) (g := f) (sumEmptyBordism f)
          (isOver_sumEmptyBordism f)).hom ≫ companion (ClosedManifold.sumEmpty X) ◁ η := by
  rw [squareCell_eq_cell_squareOfIsOver, squareCell_eq_cell_squareOfIsOver]
  exact cell_natural_mk (isOver_sumEmptyBordism f) (isOver_sumEmptyBordism f₂)
    (exists_related_sumEmpty η)

end CobBicat

end Unoriented

end
