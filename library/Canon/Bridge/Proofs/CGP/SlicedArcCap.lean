import Canon.Bridge.Proofs.CGP.SlicedArc

/-!
# The plain arc of an upward colour on the bottom

Both plain arcs of a colour and their composites satisfy the zigzag identity, so the identity for
the cups gives the one for the caps: the plain arc with both ends on the bottom whose left end
points up is the twist, the crossing and the cap.

## Main results

* `RibbonDiagramB.OtherBridge.draws_cap_up`.
-/

universe w v u

open CategoryTheory MonoidalCategory RibbonGraphB

noncomputable section

namespace RibbonGraphB.RibbonCat

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C]

attribute [local instance] monoidalCategory rightRigidCategory

/-- A class with the zigzag identity against the arc over an object is that of the arc below. -/
theorem toHom_eq_of_zigzag {Q P : Boundary C} (h : P = Q.dual) {c : ℝ} (hc : Q.IsPush c)
    {A : Diagram Boundary.empty (Q.tensor P)} (hA : A.figure = Q.arcsFigure true c)
    {E B : Diagram (P.tensor Q) Boundary.empty} (hB : B.figure = Q.arcsFigure false c)
    (hz : stackHom k (tensorHom k (A.toHom k) (idHom k Q))
      (stackHom k (assocHom k Q P Q) (tensorHom k (idHom k Q) (E.toHom k))) =
        stackHom k (leftUnitorHom k Q) (rightUnitorInvHom k Q)) :
    E.toHom k = B.toHom k := by
  subst h
  rw [← capHom_eq k Q hc hA] at hz
  rw [← cupHom_eq k Q hc hB]
  let q : RibbonCat k C := Q
  refine (tensorLeftHomEquiv q q qᘁ (𝟙_ (RibbonCat k C))).injective ?_
  show (λ_ q).inv ≫ η_ q qᘁ ▷ q ≫ (α_ q qᘁ q).hom ≫ q ◁ (E.toHom k : qᘁ ⊗ q ⟶ 𝟙_ _) =
    (λ_ q).inv ≫ η_ q qᘁ ▷ q ≫ (α_ q qᘁ q).hom ≫ q ◁ ε_ q qᘁ
  exact congrArg ((λ_ q).inv ≫ ·) (hz.trans (stackHom_capHom_cupHom k Q).symm)

end RibbonGraphB.RibbonCat

namespace RibbonDiagramB.OtherBridge

open Canon Canon.SlicedTangle Canon.SlicedTangle.DiagramCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The zigzag identity of the two composites, as classes of sliced diagrams. -/
theorem rowsValue_zigzag (V : C) :
    rowsReading.value
      (((genExpression (Generator.cup (V, false))).tensor
          (RibbonDiagramB.id (.of (V, false)))).comp
        ((RibbonDiagramB.struct (α_ (FreeMonoidalCategory.of (V, false))
            (FreeMonoidalCategory.of (V, true)) (FreeMonoidalCategory.of (V, false))).hom).comp
          ((RibbonDiagramB.id (.of (V, false))).tensor
            (genExpression (Generator.cap (V, true)))))) =
      rowsReading.value ((RibbonDiagramB.struct
          (λ_ (FreeMonoidalCategory.of (V, false) : FreeMonoidalCategory (C × Bool))).hom).comp
        (RibbonDiagramB.struct (ρ_ (FreeMonoidalCategory.of (V, false))).inv)) := by
  let q : DiagramCategory C (BracketedColour C) := ⟨[(V, false)]⟩
  have hc : rowsReading.value (genExpression (Generator.cup (V, false))) = η_ q qᘁ :=
    (value_genExpression (fun {_ _} box => box) (Generator.cup (V, false))).trans
      ((Category.id_comp _).trans (Category.comp_id _))
  have he : rowsReading.value (genExpression (Generator.cap (V, true))) = ε_ q qᘁ :=
    (value_genExpression (fun {_ _} box => box) (Generator.cap (V, true))).trans
      ((Category.id_comp _).trans (Category.comp_id _))
  exact (congrArg₂ (fun a b => a ≫ (α_ q qᘁ q).hom ≫ b)
    ((congrArg (· ⊗ₘ 𝟙 q) hc).trans (tensorHom_id _ _))
    ((congrArg (𝟙 q ⊗ₘ ·) he).trans (id_tensorHom _ _))).trans
      (ExactPairing.evaluation_coevaluation q qᘁ)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The dual of a centre point is the point of the other direction. -/
theorem point_dual (a : C × Bool) :
    (RibbonDiagramB.point (a.1, !a.2) : Boundary C) = (RibbonDiagramB.point a).dual := by
  have h : (RibbonDiagramB.point (a.1, !a.2) : Boundary C).pts =
      (RibbonDiagramB.point a).dual.pts := by
    simp [RibbonDiagramB.point, Boundary.dual]
  revert h
  generalize (RibbonDiagramB.point a).dual = B
  generalize (RibbonDiagramB.point (a.1, !a.2) : Boundary C) = A
  rintro h
  obtain ⟨⟩ := A
  obtain ⟨⟩ := B
  cases h
  rfl

attribute [local instance] RibbonCat.monoidalCategory RibbonCat.braidedCategory

/-- **The plain arc of an upward colour on the bottom shows the twist, the crossing and the
cap.** -/
theorem draws_cap_up (V : C) :
    Draws (genFigure (Generator.cap (V, true) : Generator C (BracketedColour C)))
      (genExpression (Generator.cap (V, true))) := by
  let q : FreeMonoidalCategory (C × Bool) := FreeMonoidalCategory.of (V, false)
  let p : FreeMonoidalCategory (C × Bool) := FreeMonoidalCategory.of (V, true)
  let cexp : RibbonDiagramB C FreeMonoidalCategory.unit (q.tensor p) :=
    genExpression (Generator.cup (V, false))
  let eexp : RibbonDiagramB C (p.tensor q) FreeMonoidalCategory.unit :=
    genExpression (Generator.cap (V, true))
  show ∃ B E : Diagram (boundary (p.tensor q))
      (boundary (FreeMonoidalCategory.unit (C := C × Bool))),
    B.figure = Boundary.arcsFigure false 0 (RibbonDiagramB.point (V, false)) ∧
      E.figure = eexp.figure ∧ B.toHom ℤ = E.toHom ℤ
  have hpush := Boundary.isPush_zero_point _ centre_mem_openSquare V false
  have hdual : boundary p = (boundary q).dual := point_dual ((V, false) : C × Bool)
  obtain ⟨A, hA⟩ : ∃ A : Diagram Boundary.empty ((boundary q).tensor (boundary p)),
      A.figure = Boundary.arcsFigure true 0 (RibbonDiagramB.point (V, false)) := by
    rw [hdual]
    exact exists_diagram_arcs true _ hpush _ _ rfl rfl
  obtain ⟨B, hB⟩ : ∃ B : Diagram ((boundary p).tensor (boundary q)) Boundary.empty,
      B.figure = Boundary.arcsFigure false 0 (RibbonDiagramB.point (V, false)) := by
    rw [hdual]
    exact exists_diagram_arcs false _ hpush _ _ rfl rfl
  obtain ⟨A', hA'⟩ := RibbonDiagramB.isDrawn cexp
  obtain ⟨E, hE⟩ := RibbonDiagramB.isDrawn eexp
  have eA : A.toHom ℤ = A'.toHom ℤ :=
    Diagram.toHom_eq_of_isomorphic ℤ ((draws_cup_down V).isomorphic hA hA')
  refine ⟨B, E, hB, hE, (RibbonCat.toHom_eq_of_zigzag ℤ hdual hpush hA hB ?_).symm⟩
  obtain ⟨I, hI⟩ := RibbonDiagramB.isDrawn (RibbonDiagramB.id q : RibbonDiagramB C q q)
  obtain ⟨S, hS⟩ := RibbonDiagramB.isDrawn
    (RibbonDiagramB.struct (α_ q p q).hom : RibbonDiagramB C _ _)
  obtain ⟨L, hL⟩ := RibbonDiagramB.isDrawn (RibbonDiagramB.struct (λ_ q).hom : RibbonDiagramB C _ _)
  obtain ⟨R, hR⟩ := RibbonDiagramB.isDrawn (RibbonDiagramB.struct (ρ_ q).inv : RibbonDiagramB C _ _)
  obtain ⟨T₁, h₁⟩ := A'.exists_isTensor I
  obtain ⟨T₂, h₂⟩ := I.exists_isTensor E
  obtain ⟨U, hU₁, hU₂⟩ := S.exists_isStack T₂
  obtain ⟨D, hD₁, hD₂⟩ := T₁.exists_isStack U
  obtain ⟨D', hD'₁, hD'₂⟩ := L.exists_isStack R
  have hDfig : D.figure = ((cexp.tensor (RibbonDiagramB.id q)).comp
      ((RibbonDiagramB.struct (α_ q p q).hom).comp
        ((RibbonDiagramB.id q).tensor eexp))).figure := by
    rw [show D.figure = T₁.figure.map (squeeze false) ⊔ U.figure.map (squeeze true) from
      Prod.ext hD₁ hD₂, show U.figure = S.figure.map (squeeze false) ⊔
      T₂.figure.map (squeeze true) from Prod.ext hU₁ hU₂, show T₁.figure = _ from h₁,
      show T₂.figure = _ from h₂, hA', hI, hS, hE]
    rfl
  have hD'fig : D'.figure = ((RibbonDiagramB.struct (λ_ q).hom).comp
      (RibbonDiagramB.struct (ρ_ q).inv) : RibbonDiagramB C _ _).figure := by
    rw [show D'.figure = L.figure.map (squeeze false) ⊔ R.figure.map (squeeze true) from
      Prod.ext hD'₁ hD'₂, hL, hR]
    rfl
  have e := Diagram.toHom_eq_of_isomorphic ℤ
    (isomorphic_of_rowsValue_eq (rowsValue_zigzag V) hDfig hD'fig)
  have eI : I.toHom ℤ = RibbonCat.idHom ℤ (boundary q) := (RibbonCat.idHom_eq ℤ hI).symm
  refine Eq.trans ?_ ((e.trans (RibbonCat.stackHom_toHom ℤ ⟨hD'₁, hD'₂⟩).symm).trans ?_)
  · refine Eq.trans ?_ (RibbonCat.stackHom_toHom ℤ ⟨hD₁, hD₂⟩)
    exact congrArg₂ (fun a b => RibbonCat.stackHom ℤ a b)
      ((congrArg₂ (fun a b => RibbonCat.tensorHom ℤ a b) eA eI.symm).trans
        (RibbonCat.tensorHom_toHom ℤ h₁))
      ((congrArg₂ (fun a b => RibbonCat.stackHom ℤ a b)
          ((associator_eq_slide ℤ q p q).trans (toHom_struct ℤ _ hS).symm)
          ((congrArg (fun a => RibbonCat.tensorHom ℤ a _) eI.symm).trans
            (RibbonCat.tensorHom_toHom ℤ h₂))).trans
        (RibbonCat.stackHom_toHom ℤ ⟨hU₁, hU₂⟩))
  · exact congrArg₂ (fun a b => RibbonCat.stackHom ℤ a b)
      ((toHom_struct ℤ _ hL).trans (leftUnitor_eq_slide ℤ q).symm)
      ((toHom_struct ℤ _ hR).trans
        (inv_eq_slide ℤ (X := q.tensor FreeMonoidalCategory.unit) (Y := q)
          (ρ_ (boundaryObject ℤ q)) _ (rightUnitor_eq_slide ℤ q)).symm)

end RibbonDiagramB.OtherBridge

end
