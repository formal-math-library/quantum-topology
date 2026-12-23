import Canon.FusionFieldTheory.Proofs.RotationSphere.PathMorphisms
import Canon.HigherFusion.Ribbon.Proofs.TangleReading
import Canon.HigherFusion.Ribbon.Truncation
import Canon.Lemmas.HigherFusion.Ribbon.CoherentSquares

/-!
# The loop of the full turn, read in the space of tangles

In the ribbon category presented by tangles, at a value `j x` of tangles at the cell of one point,
the loop of the full turn is, up to conjugation by one path, the image of the edge of the space of
tangles that reads the pullback of `x` along the full turn.  Both the loop and the object are
natural along paths of values, and every value is joined to one of tangles.

## Main definitions

* `HigherFusion.RotatedPictureExtension.pathHom`: the morphism of the truncation of a path of values of
  the delooping at the cell of one point.
* `HigherFusion.turnReading`: the edge of tangles read along the full turn.
* `HigherFusion.turnPath`: the path of families over the interval from the constant family of the
  reading to the pullback along the full turn.

## Main results

* `HigherFusion.exists_endHom_eq_turnReading`
* `HigherFusion.RotatedPictureExtension.twist_eq_of_tangleValues`
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat
open FusionFieldTheory.RotationSphere
open TangleGeneral.Labels

noncomputable section

namespace HigherFusion

/-- The multi-index of the cell of one point. -/
abbrev squareIndex : Fin 3 → SimplexCategory :=
  BoxCell.toIndex.obj (squareBox 0)

namespace RotatedPictureExtension

variable (C : RotatedPictureExtension)

/-- The space of values of the delooping at the cell of one point. -/
abbrev squareValues : SSet.{0} :=
  C.Y.obj (op squareIndex)

/-- The object of the truncation of a value of the delooping at the cell of one point. -/
abbrev pathObj (u : C.squareValues _⦋0⦌) : BraidedTruncation C.Y :=
  hoCat.mk (C.squareObjects.app (op ⦋0⦌) u)

/-- The values at the cell of one point among the objects of the truncation. -/
abbrev squarePaths : C.squareValues ⟶ C.truncationSpace.zeroSlice _⦋0⦌ :=
  C.squareObjects ≫
    C.truncationSpace.map (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op

/-- The ends of the path of an edge. -/
theorem intervalVertex_edge {u u' : C.squareValues _⦋0⦌} (e : SSet.Edge u u') :
    intervalVertex 0 ≫ SSet.yonedaEquiv.symm e.edge ≫ C.squarePaths =
        SSet.const (C.truncationSpace.objZero (C.squareObjects.app (op ⦋0⦌) u)) ∧
      intervalVertex 1 ≫ SSet.yonedaEquiv.symm e.edge ≫ C.squarePaths =
        SSet.const (C.truncationSpace.objZero (C.squareObjects.app (op ⦋0⦌) u')) := by
  constructor <;> rw [← Category.assoc, intervalVertex]
  · rw [← SSet.stdSimplex.δ_one_eq_const, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq,
      SSet.yonedaEquiv_symm_zero, SSet.const_comp]
    rfl
  · rw [← SSet.stdSimplex.δ_zero_eq_const, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq,
      SSet.yonedaEquiv_symm_zero, SSet.const_comp]
    rfl

/-- The morphism of the truncation given by a path of values of the delooping. -/
def pathHom {u u' : C.squareValues _⦋0⦌} (e : SSet.Edge u u') : C.pathObj u ⟶ C.pathObj u' :=
  hoCat.homOfPath (SSet.yonedaEquiv.symm e.edge ≫ C.squarePaths) (C.intervalVertex_edge e).1
    (C.intervalVertex_edge e).2

/-- Equal paths give morphisms that differ by the equalities of their ends. -/
theorem pathHom_congr {u u' v v' : C.squareValues _⦋0⦌} (e : SSet.Edge u u')
    (e' : SSet.Edge v v') (hu : u = v) (hu' : u' = v') (h : e.edge = e'.edge) :
    C.pathHom e = eqToHom (congrArg C.pathObj hu) ≫ C.pathHom e' ≫
      eqToHom (congrArg C.pathObj hu').symm := by
  subst hu hu'
  obtain rfl := SSet.Edge.ext h
  simp

/-- A triangle of values gives a composite. -/
theorem pathHom_comp {u u' u'' : C.squareValues _⦋0⦌} {e : SSet.Edge u u'}
    {e' : SSet.Edge u' u''} {e'' : SSet.Edge u u''} (h : SSet.Edge.CompStruct e e' e'') :
    C.pathHom e ≫ C.pathHom e' = C.pathHom e'' :=
  homOfPath_triangle (SSet.yonedaEquiv.symm h.simplex ≫ C.squarePaths)
    (by rw [← Category.assoc, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, h.d₂])
    (by rw [← Category.assoc, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, h.d₀])
    (by rw [← Category.assoc, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, h.d₁])
    _ _ _ _ _ _

/-- Paths give isomorphisms. -/
instance isIso_pathHom {u u' : C.squareValues _⦋0⦌} (e : SSet.Edge u u') :
    IsIso (C.pathHom e) :=
  have : SSet.KanComplex (C.truncationSpace.zeroSlice _⦋0⦌) :=
    C.isPresentation.1.1.kanComplex_obj 0 _
  isIso_homOfPath_of_kan _ _ _

/-- A constant path gives the identity. -/
theorem pathHom_id (u : C.squareValues _⦋0⦌) : C.pathHom (.id u) = 𝟙 _ := by
  rw [← cancel_epi (C.pathHom (.id u)), Category.comp_id]
  exact C.pathHom_comp (.idCompId u)

variable {F F' : BoxCellᵒᵖ ⥤ SSet.{0}}

/-- The values of coherent transformations to the delooping. -/
abbrev Family (F : BoxCellᵒᵖ ⥤ SSet.{0}) : Type :=
  (coherentNat F (BoxCell.toIndex.op ⋙ C.Y)) _⦋0⦌

variable {C}

/-- The value at a cell, as a value at the cell of one point. -/
abbrev pointValue (φ : C.Family F) (l : ℕ) (x : (F.obj (op (squareBox l))) _⦋0⦌) :
    C.squareValues _⦋0⦌ :=
  φ.1.pointAt (op (squareBox l)) x

/-- The operators of the ends do nothing to values. -/
theorem map_squareVertex_apply (v : Fin 2) {L : SimplexCategoryᵒᵖ}
    (u : C.squareValues.obj L) :
    ((BoxCell.toIndex.op ⋙ C.Y).map (squareVertexOperator v).op).app L u = u :=
  congrArg (fun g : C.squareValues ⟶ C.squareValues => g.app L u) (C.Y.map_id (op squareIndex))

/-- The edge of a transformation at the operator of an end. -/
def endEdge (φ : C.Family F) (x : (F.obj (op (squareBox 1))) _⦋0⦌)
    {y : (F.obj (op (squareBox 0))) _⦋0⦌} (v : Fin 2)
    (hy : (F.map (squareVertexOperator v).op).app (op ⦋0⦌) x = y) :
    SSet.Edge (pointValue φ 1 x) (pointValue φ 0 y) :=
  (coherentNat.arrowEdge (squareVertexOperator v).op φ x).ofEq
    (map_squareVertex_apply v (pointValue φ 1 x)) (congrArg (pointValue φ 0) hy)

/-- The path along edges of transformations and of vertices, at a cell. -/
def valuePath (l : ℕ) {φ ψ : C.Family F} (Γ : SSet.Edge φ ψ)
    {x x' : (F.obj (op (squareBox l))) _⦋0⦌} (σ : SSet.Edge x x') :
    C.pathObj (pointValue φ l x) ⟶ C.pathObj (pointValue ψ l x') :=
  C.pathHom (coherentNat.valueEdge (op (squareBox l)) Γ σ :
    SSet.Edge (pointValue φ l x) (pointValue ψ l x'))

instance (l : ℕ) {φ ψ : C.Family F} (Γ : SSet.Edge φ ψ)
    {x x' : (F.obj (op (squareBox l))) _⦋0⦌} (σ : SSet.Edge x x') :
    IsIso (valuePath l Γ σ) :=
  C.isIso_pathHom _

/-- The square at the operator of an end. -/
theorem valuePath_endEdge {φ ψ : C.Family F} (Γ : SSet.Edge φ ψ)
    {x x' : (F.obj (op (squareBox 1))) _⦋0⦌} (σ : SSet.Edge x x')
    {y y' : (F.obj (op (squareBox 0))) _⦋0⦌} (σ₀ : SSet.Edge y y') (v : Fin 2)
    (hy : (F.map (squareVertexOperator v).op).app (op ⦋0⦌) x = y)
    (hy' : (F.map (squareVertexOperator v).op).app (op ⦋0⦌) x' = y')
    (hσ : (F.map (squareVertexOperator v).op).app (op ⦋1⦌) σ.edge = σ₀.edge) :
    valuePath 1 Γ σ ≫ C.pathHom (endEdge ψ x' v hy') =
      C.pathHom (endEdge φ x v hy) ≫ valuePath 0 Γ σ₀ := by
  subst hy hy'
  obtain rfl : σ.map (F.map (squareVertexOperator v).op) = σ₀ := SSet.Edge.ext hσ
  obtain ⟨d, ⟨h₁⟩, ⟨h₂⟩⟩ :=
    coherentNat.exists_compStruct_valueEdge (squareVertexOperator v).op Γ σ
  let d' : SSet.Edge (pointValue φ 1 x)
      (pointValue ψ 0 ((F.map (squareVertexOperator v).op).app (op ⦋0⦌) x')) :=
    d.ofEq (map_squareVertex_apply v (pointValue φ 1 x)) rfl
  exact (C.pathHom_comp (e := coherentNat.valueEdge (op (squareBox 1)) Γ σ)
    (e' := endEdge ψ x' v rfl) (e'' := d')
    (.mk h₁.simplex (h₁.d₂.trans (map_squareVertex_apply v _)) h₁.d₀ h₁.d₁)).trans
    (C.pathHom_comp (e := endEdge φ x v rfl) (e' := coherentNat.valueEdge (op (squareBox 0)) Γ
      (σ.map (F.map (squareVertexOperator v).op))) (e'' := d')
      (.mk h₂.simplex h₂.d₂ h₂.d₀ h₂.d₁)).symm

/-- The paths of values are natural in the transformation. -/
theorem valuePath_comm (l : ℕ) {φ ψ : C.Family F} (Γ : SSet.Edge φ ψ)
    {y y' : (F.obj (op (squareBox l))) _⦋0⦌} (σ : SSet.Edge y y') :
    valuePath l (.id φ) σ ≫ valuePath l Γ (.id y') =
      valuePath l Γ (.id y) ≫ valuePath l (.id ψ) σ :=
  (C.pathHom_comp (coherentNat.valueCompStruct (op (squareBox l)) (.idComp Γ) (.compId σ))).trans
    (C.pathHom_comp
      (coherentNat.valueCompStruct (op (squareBox l)) (.compId Γ) (.idComp σ))).symm

/-- Two transformations are conjugate at a vertex whose two ends agree: isomorphisms at the two
cells carry their edges at both ends to each other and are natural along the loops at the end. -/
def IsConjugateAt (φ ψ : C.Family F) (x : (F.obj (op (squareBox 1))) _⦋0⦌)
    {y : (F.obj (op (squareBox 0))) _⦋0⦌}
    (hy : ∀ v : Fin 2, (F.map (squareVertexOperator v).op).app (op ⦋0⦌) x = y) : Prop :=
  ∃ (q₁ : C.pathObj (pointValue φ 1 x) ≅ C.pathObj (pointValue ψ 1 x))
    (q₀ : C.pathObj (pointValue φ 0 y) ≅ C.pathObj (pointValue ψ 0 y)),
    (∀ v, q₁.hom ≫ C.pathHom (endEdge ψ x v (hy v)) =
      C.pathHom (endEdge φ x v (hy v)) ≫ q₀.hom) ∧
    ∀ σ : SSet.Edge y y, valuePath 0 (.id φ) σ ≫ q₀.hom = q₀.hom ≫ valuePath 0 (.id ψ) σ

/-- Transformations in one component are conjugate. -/
theorem isConjugateAt_of_π₀_eq {φ ψ : C.Family F} (h : SSet.π₀.mk φ = SSet.π₀.mk ψ)
    (x : (F.obj (op (squareBox 1))) _⦋0⦌) {y : (F.obj (op (squareBox 0))) _⦋0⦌}
    (hy : ∀ v : Fin 2, (F.map (squareVertexOperator v).op).app (op ⦋0⦌) x = y) :
    IsConjugateAt φ ψ x hy := by
  have step : ∀ {χ χ' : C.Family F}, SSet.Edge χ χ' →
      (IsConjugateAt φ χ x hy ↔ IsConjugateAt φ χ' x hy) := fun {χ χ'} Γ => by
    let Q₁ := asIso (valuePath 1 Γ (.id x))
    let Q₀ := asIso (valuePath 0 Γ (.id y))
    have hE : ∀ v, Q₁.hom ≫ C.pathHom (endEdge χ' x v (hy v)) =
        C.pathHom (endEdge χ x v (hy v)) ≫ Q₀.hom := fun v =>
      valuePath_endEdge Γ (.id x) (.id y) v (hy v) (hy v)
        ((NatTrans.naturality_apply (F.map (squareVertexOperator v).op)
          (SimplexCategory.σ 0).op x).trans
          (congrArg ((F.obj (op (squareBox 0))).σ 0) (hy v)))
    constructor <;> rintro ⟨q₁, q₀, h₁, h₂⟩
    · refine ⟨q₁ ≪≫ Q₁, q₀ ≪≫ Q₀, fun v => ?_, fun σ => ?_⟩
      · simp only [Iso.trans_hom, Category.assoc]
        rw [hE, reassoc_of% h₁ v]
      · simp only [Iso.trans_hom, Category.assoc]
        rw [reassoc_of% h₂ σ]
        exact congrArg (q₀.hom ≫ ·) (valuePath_comm 0 Γ σ)
    · refine ⟨q₁ ≪≫ Q₁.symm, q₀ ≪≫ Q₀.symm, fun v => ?_, fun σ => ?_⟩
      · have e : Q₁.inv ≫ C.pathHom (endEdge χ x v (hy v)) =
            C.pathHom (endEdge χ' x v (hy v)) ≫ Q₀.inv := by
          rw [Iso.inv_comp_eq, reassoc_of% hE v, Iso.hom_inv_id, Category.comp_id]
        simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
        rw [e, reassoc_of% h₁ v]
      · simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
        rw [reassoc_of% h₂ σ]
        congr 1
        rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
        exact (valuePath_comm 0 Γ σ).symm
  exact cast (congrArg (SSet.π₀.lift (fun χ => IsConjugateAt φ χ x hy)
      fun _ _ Γ => propext (step Γ)) h)
    ⟨Iso.refl _, Iso.refl _, fun v => by simp, fun σ => by simp⟩

/-- The edge at an end of a transformation composed before is that at the image. -/
theorem pathHom_endEdge_precomp (β : F' ⟶ F) (φ : C.Family F)
    (x : (F'.obj (op (squareBox 1))) _⦋0⦌) {y : (F'.obj (op (squareBox 0))) _⦋0⦌} (v : Fin 2)
    (hy : (F'.map (squareVertexOperator v).op).app (op ⦋0⦌) x = y)
    {x' : (F.obj (op (squareBox 1))) _⦋0⦌} (hx : (β.app _).app (op ⦋0⦌) x = x')
    {y' : (F.obj (op (squareBox 0))) _⦋0⦌} (hβ : (β.app _).app (op ⦋0⦌) y = y')
    (hy' : (F.map (squareVertexOperator v).op).app (op ⦋0⦌) x' = y') :
    C.pathHom (endEdge ((coherentNat.precomp β _).app (op ⦋0⦌) φ) x v hy) =
      eqToHom (congrArg C.pathObj
          ((coherentNat.pointAt_precomp β φ _ x).trans (congrArg (pointValue φ 1) hx))) ≫
        C.pathHom (endEdge φ x' v hy') ≫ eqToHom (congrArg C.pathObj
          ((coherentNat.pointAt_precomp β φ _ y).trans (congrArg (pointValue φ 0) hβ))).symm := by
  refine C.pathHom_congr _ (endEdge φ x' v hy')
    ((coherentNat.pointAt_precomp β φ _ x).trans (congrArg (pointValue φ 1) hx))
    ((coherentNat.pointAt_precomp β φ _ y).trans (congrArg (pointValue φ 0) hβ)) ?_
  subst hx
  exact coherentNat.arrowEdge_precomp_edge β φ _ x

/-- A commutative square moved along equalities of its corners. -/
theorem square_of_eq {B : Type} [SmallCategory B] {a a' b b' c c' d d' : B} (ea : a = a')
    (eb : b = b') (ec : c = c') (ed : d = d') {f : a ⟶ b} {f' : a' ⟶ b'} {g : c ⟶ d}
    {g' : c' ⟶ d'} {q : a ⟶ c} {r : b ⟶ d} (hf : f = eqToHom ea ≫ f' ≫ eqToHom eb.symm)
    (hg : g = eqToHom ec ≫ g' ≫ eqToHom ed.symm) (h : q ≫ g = f ≫ r) :
    (eqToHom ea.symm ≫ q ≫ eqToHom ec) ≫ g' = f' ≫ eqToHom eb.symm ≫ r ≫ eqToHom ed := by
  subst ea eb ec ed
  simpa [hf, hg] using h

/-- Transformations out of two diagrams that agree, up to a path, on a third are conjugate at the
images of a vertex whose two ends agree. -/
theorem exists_conjugation {F'' : BoxCellᵒᵖ ⥤ SSet.{0}} (β : F' ⟶ F) (γ : F' ⟶ F'')
    {φ : C.Family F} {ψ : C.Family F''}
    (h : SSet.π₀.mk ((coherentNat.precomp β _).app (op ⦋0⦌) φ) =
      SSet.π₀.mk ((coherentNat.precomp γ _).app (op ⦋0⦌) ψ))
    {x : (F'.obj (op (squareBox 1))) _⦋0⦌} {y : (F'.obj (op (squareBox 0))) _⦋0⦌}
    (hy : ∀ v : Fin 2, (F'.map (squareVertexOperator v).op).app (op ⦋0⦌) x = y)
    {x' : (F.obj (op (squareBox 1))) _⦋0⦌} (hx' : (β.app _).app (op ⦋0⦌) x = x')
    {y' : (F.obj (op (squareBox 0))) _⦋0⦌} (hβ : (β.app _).app (op ⦋0⦌) y = y')
    (hy' : ∀ v : Fin 2, (F.map (squareVertexOperator v).op).app (op ⦋0⦌) x' = y')
    {x'' : (F''.obj (op (squareBox 1))) _⦋0⦌} (hx'' : (γ.app _).app (op ⦋0⦌) x = x'')
    {y'' : (F''.obj (op (squareBox 0))) _⦋0⦌} (hγ : (γ.app _).app (op ⦋0⦌) y = y'')
    (hy'' : ∀ v : Fin 2, (F''.map (squareVertexOperator v).op).app (op ⦋0⦌) x'' = y'') :
    ∃ (q₁ : C.pathObj (pointValue φ 1 x') ≅ C.pathObj (pointValue ψ 1 x''))
      (q₀ : C.pathObj (pointValue φ 0 y') ≅ C.pathObj (pointValue ψ 0 y'')),
      (∀ v, q₁.hom ≫ C.pathHom (endEdge ψ x'' v (hy'' v)) =
        C.pathHom (endEdge φ x' v (hy' v)) ≫ q₀.hom) ∧
      ∀ (σ : SSet.Edge y y) (σ' : SSet.Edge y' y') (σ'' : SSet.Edge y'' y''),
        (β.app _).app (op ⦋1⦌) σ.edge = σ'.edge → (γ.app _).app (op ⦋1⦌) σ.edge = σ''.edge →
          valuePath 0 (.id φ) σ' ≫ q₀.hom = q₀.hom ≫ valuePath 0 (.id ψ) σ'' := by
  obtain ⟨q₁, q₀, h₁, h₂⟩ := isConjugateAt_of_π₀_eq h x hy
  subst hx' hβ hx'' hγ
  let eβ₁ := congrArg C.pathObj (coherentNat.pointAt_precomp β φ (op (squareBox 1)) x)
  let eγ₁ := congrArg C.pathObj (coherentNat.pointAt_precomp γ ψ (op (squareBox 1)) x)
  let eβ₀ := congrArg C.pathObj (coherentNat.pointAt_precomp β φ (op (squareBox 0)) y)
  let eγ₀ := congrArg C.pathObj (coherentNat.pointAt_precomp γ ψ (op (squareBox 0)) y)
  refine ⟨eqToIso eβ₁.symm ≪≫ q₁ ≪≫ eqToIso eγ₁, eqToIso eβ₀.symm ≪≫ q₀ ≪≫ eqToIso eγ₀,
    fun v => ?_, fun σ σ' σ'' hσ' hσ'' => ?_⟩
  · exact square_of_eq eβ₁ eβ₀ eγ₁ eγ₀
      (pathHom_endEdge_precomp β φ x v (hy v) rfl rfl (hy' v))
      (pathHom_endEdge_precomp γ ψ x v (hy v) rfl rfl (hy'' v)) (h₁ v)
  · have e' : σ.map (β.app _) = σ' := SSet.Edge.ext hσ'
    have e'' : σ.map (γ.app _) = σ'' := SSet.Edge.ext hσ''
    subst e' e''
    exact (square_of_eq eβ₀ eβ₀ eγ₀ eγ₀
      (C.pathHom_congr _ (coherentNat.valueEdge (op (squareBox 0)) (.id φ) (σ.map (β.app _)))
        (coherentNat.pointAt_precomp β φ _ y) (coherentNat.pointAt_precomp β φ _ y)
        (coherentNat.valueEdge_precomp_edge β φ _ σ))
      (C.pathHom_congr _ (coherentNat.valueEdge (op (squareBox 0)) (.id ψ) (σ.map (γ.app _)))
        (coherentNat.pointAt_precomp γ ψ _ y) (coherentNat.pointAt_precomp γ ψ _ y)
        (coherentNat.valueEdge_precomp_edge γ ψ _ σ))
      (h₂ σ).symm).symm

variable (C)

/-- Turning and then restricting to an end changes nothing, at every level. -/
theorem map_turn_end_app (v : Fin 2) {L : SimplexCategoryᵒᵖ}
    (a : (C.G.obj (op (PictureCell.mk (squareCell 0)))).obj L) :
    ((BoxCell.toPicture.op ⋙ C.G).map (squareVertexOperator v).op).app L
      ((C.G.map fullTurnPicture.op).app L a) = a := by
  let e : op (PictureCell.mk (squareCell 1)) ⟶ op (PictureCell.mk (squareCell 0)) :=
    (BoxCell.toPicture.map (squareVertexOperator v)).op
  have h : C.G.map fullTurnPicture.op ≫ C.G.map e = 𝟙 _ :=
    (C.G.map_comp fullTurnPicture.op e).symm.trans
      ((congrArg (fun g => C.G.map g.op) (squareVertex_comp_fullTurnPicture v)).trans
        (C.G.map_id _))
  exact congrArg (fun g : C.G.obj (op (PictureCell.mk (squareCell 0))) ⟶
      C.G.obj (op (PictureCell.mk (squareCell 0))) => g.app L a) h

/-- The vertex of the full turn at `a`, over the interval of parameters. -/
abbrev turnVertex (a : (C.G.obj (op (PictureCell.mk (squareCell 0)))) _⦋0⦌) :
    ((BoxCell.toPicture.op ⋙ C.G).obj (op (squareBox 1))) _⦋0⦌ :=
  (C.G.map fullTurnPicture.op).app (op ⦋0⦌) a

/-- The morphism at an end of the loop of the full turn is that of the edge at the end. -/
theorem endHom_eq_pathHom (a : (C.G.obj (op (PictureCell.mk (squareCell 0)))) _⦋0⦌) (v : Fin 2) :
    C.endHom a v = C.pathHom (endEdge C.comparison (C.turnVertex a) v
      (C.map_turn_end_app v a)) := by
  have h : C.endPath a v = SSet.yonedaEquiv.symm (endEdge C.comparison (C.turnVertex a) v
      (C.map_turn_end_app v a)).edge ≫ C.squarePaths :=
    congrArg (· ≫ C.squarePaths) (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm
  have key : ∀ (q : Δ[1] ⟶ C.truncationSpace.zeroSlice _⦋0⦌)
      (h₀ : intervalVertex 0 ≫ q = SSet.const (C.truncationSpace.objZero (C.turnedPoint a)))
      (h₁ : intervalVertex 1 ≫ q = SSet.const (C.truncationSpace.objZero
        (C.squareObjects.app (op ⦋0⦌) (pointValue C.comparison 0 a)))),
      q = C.endPath a v → hoCat.homOfPath q h₀ h₁ = C.endHom a v := by
    rintro q h₀ h₁ rfl
    rfl
  exact (key _ _ _ h.symm).symm

/-- Along a path of values the morphisms at both ends are natural. -/
theorem endHom_natural {a a' : (C.G.obj (op (PictureCell.mk (squareCell 0)))) _⦋0⦌}
    (σ : SSet.Edge a a') :
    ∃ (t : (hoCat.mk (C.turnedPoint a) : BraidedTruncation C.Y) ≅ hoCat.mk (C.turnedPoint a'))
      (h : C.objectClass a ≅ C.objectClass a'),
      ∀ v, t.hom ≫ C.endHom a' v = C.endHom a v ≫ h.hom := by
  let σ₁ : SSet.Edge (X := (BoxCell.toPicture.op ⋙ C.G).obj (op (squareBox 1)))
      (C.turnVertex a) (C.turnVertex a') :=
    σ.map (C.G.map fullTurnPicture.op)
  let σ₀ : SSet.Edge (X := (BoxCell.toPicture.op ⋙ C.G).obj (op (squareBox 0))) a a' := σ
  refine ⟨@asIso _ _ _ _ (valuePath 1 (.id C.comparison) σ₁) (C.isIso_pathHom _),
    @asIso _ _ _ _ (valuePath 0 (.id C.comparison) σ₀) (C.isIso_pathHom _), fun v => ?_⟩
  rw [endHom_eq_pathHom, endHom_eq_pathHom]
  exact valuePath_endEdge (.id C.comparison) σ₁ σ₀ v (C.map_turn_end_app v a)
    (C.map_turn_end_app v a') (C.map_turn_end_app v σ.edge)

/-- A twist is the loop of the full turn everywhere once it is so at the values of tangles. -/
theorem twist_eq_of_tangleValues (θ : 𝟭 (BraidedTruncation C.Y) ≅ 𝟭 (BraidedTruncation C.Y))
    (j : Picture.forget.op ⋙ OrientedTang.onCells ⟶ C.G) (hj : ∀ J, IsWeakEquivalence (j.app J))
    (h : ∀ x : (OrientedTang.onCells.obj (op (squareCell 0))) _⦋0⦌,
      C.endHom ((j.app (op (PictureCell.mk (squareCell 0)))).app (op ⦋0⦌) x) 0 ≫
          θ.hom.app (C.objectClass
            ((j.app (op (PictureCell.mk (squareCell 0)))).app (op ⦋0⦌) x)) =
        C.endHom ((j.app (op (PictureCell.mk (squareCell 0)))).app (op ⦋0⦌) x) 1)
    (a : (C.G.obj (op (PictureCell.mk (squareCell 0)))) _⦋0⦌) :
    C.endHom a 0 ≫ θ.hom.app (C.objectClass a) = C.endHom a 1 := by
  let P := fun b => C.endHom b 0 ≫ θ.hom.app (C.objectClass b) = C.endHom b 1
  have step : ∀ {b b' : (C.G.obj (op (PictureCell.mk (squareCell 0)))) _⦋0⦌},
      SSet.Edge b b' → (P b ↔ P b') := fun {b b'} σ => by
    obtain ⟨t, k, hk⟩ := C.endHom_natural σ
    have hθ : k.hom ≫ θ.hom.app (C.objectClass b') = θ.hom.app (C.objectClass b) ≫ k.hom :=
      θ.hom.naturality k.hom
    simp only [P]
    rw [← cancel_epi t.hom (g := C.endHom b' 0 ≫ θ.hom.app (C.objectClass b')),
      ← cancel_mono k.hom (g := C.endHom b 0 ≫ θ.hom.app (C.objectClass b)), Category.assoc,
      ← hθ, ← reassoc_of% hk 0, ← hk 1]
  obtain ⟨c, hc⟩ := (hj (op (PictureCell.mk (squareCell 0)))).bijective_mapπ₀.2 (SSet.π₀.mk a)
  obtain ⟨x, rfl⟩ := c.mk_surjective
  rw [SSet.mapπ₀_mk] at hc
  exact cast (congrArg (SSet.π₀.lift P fun _ _ σ => propext (step σ)) hc) (h x)

end RotatedPictureExtension

open RotatedPictureExtension

/-- The pullback of tangles along the full turn, restricted to an end, as a family of labelled
tangles: the tangles themselves. -/
theorem toLabelled_pull_fullTurn (x : (OrientedTang.onCells.obj (op (squareCell 0))) _⦋0⦌)
    (v : Fin 2)
    (p : ℕ) (θ η : Fin (p + 1) →o Fin 1) :
    (((OrientedTang.onCells.map fullTurn.op).app (op ⦋0⦌) x).1 p
        ((OrderHom.const (Fin 1) v).comp θ) η).toLabelled =
      (x.1 p θ η).toLabelled := by
  let x₁ : TangleFamily (squareCell 1) 0 := (OrientedTang.onCells.map fullTurn.op).app (op ⦋0⦌) x
  let θ₁ : Fin (p + 1) →o Fin 2 := (OrderHom.const (Fin 1) v).comp θ
  let σ : OrientedTangSimplex (squareCell 1).len p := x₁.1 p θ₁ η
  have hI : σ.I = fun i => ((squareCell 1).I i).spatial θ₁ := x₁.2.1 p θ₁ η
  have hx : TangleFamily.pull (squareVertexMap v) x₁ = x :=
    congrArg (fun g => g.app (op ⦋0⦌) x)
      ((OrientedTang.onCells.map_comp fullTurn.op (squareVertexMap v).op).symm.trans
        ((congrArg (fun g => OrientedTang.onCells.map g.op) (squareVertexMap_comp_fullTurn v)).trans
          (OrientedTang.onCells.map_id _)))
  have h : ∀ i, IntervalsWithin (σ.toLabelled.I i) (((squareBox 1).cell.I i).spatial θ₁) :=
    fun i => by
      change IntervalsWithin (σ.I i) _
      rw [hI]
      exact intervalsWithin_refl _
  have hρ : σ.toLabelled = σ.toLabelled.reindex (squareVertexOperator v).1.2 :=
    (congrArg (fun g : labelledValues.obj (op (squareBox 0)) ⟶
        labelledValues.obj (op (squareBox 0)) => g.app (op ⦋p⦌) σ.toLabelled)
      ((Labelled (normalPlane 2 1)).map_id (op squareIndex))).symm
  have h' : ∀ i, IntervalsWithin (σ.toLabelled.I i) (((squareBox 0).cell.I i).spatial θ) := h
  have hσ : OrientedTangSimplex.ofLabelled (labelledWithin σ.toLabelled _ h) = σ :=
    (congrArg OrientedTangSimplex.ofLabelled (labelledWithin_of_eq _ _ h hI.symm)).trans
      (OrientedTangSimplex.ofLabelled_toLabelled _)
  have key : ∀ (τ : OrientedTangSimplex (squareCell 1).len p)
      (hτ : τ.I = fun i => ((squareCell 1).I i).spatial θ₁), τ = σ →
      OrientedTangSimplex.pullback (squareVertexMap v) θ τ hτ =
        OrientedTangSimplex.pullback (squareVertexMap v) θ σ hI := by
    rintro τ hτ rfl
    rfl
  have hpull := (key _ rfl hσ).symm.trans
    (pullback_ofLabelled_labelledWithin (squareVertexOperator v) θ σ.toLabelled σ.toLabelled hρ
      h h')
  refine Eq.trans ?_ (congrArg (fun t : TangleFamily (squareCell 0) 0 => (t.1 p θ η).toLabelled) hx)
  refine Eq.trans ?_ (congrArg OrientedTangSimplex.toLabelled hpull).symm
  exact ((OrientedTangSimplex.toLabelled_ofLabelled _).trans
    (labelledWithin_of_eq _ _ h' hI.symm)).symm

/-- At an end of the interval the pullback along the full turn reads as the tangles. -/
theorem spatial_pull_fullTurn (x : (OrientedTang.onCells.obj (op (squareCell 0))) _⦋0⦌) (v : Fin 2)
    :
    OrientedTangSimplex.spatial (OrderHom.const (Fin 1) v)
        (((OrientedTang.onCells.map fullTurn.op).app (op ⦋0⦌) x).1 1 OrderHom.id
          (OrderHom.const _ 0)) =
      (OrientedTang.onCells.reading squareIndex).app (op ⦋0⦌) x := by
  refine (((OrientedTang.onCells.map fullTurn.op).app (op ⦋0⦌) x).2.2 1 0 (OrderHom.const (Fin 1) v)
    OrderHom.id (OrderHom.const _ 0)).trans (OrientedTangSimplex.labelledEquiv.injective ?_)
  exact (congrArg₂ (fun θ η =>
      (((OrientedTang.onCells.map fullTurn.op).app (op ⦋0⦌) x).1 0 θ η).toLabelled)
    (OrderHom.ext _ _ (funext fun _ => rfl) :
      OrderHom.id.comp (OrderHom.const (Fin 1) v) =
        (OrderHom.const (Fin 1) v).comp (OrderHom.const (Fin 1) (0 : Fin 1)))
    (OrderHom.ext _ _ (funext fun _ => Subsingleton.elim (α := Fin 1) _ _) :
      (OrderHom.const (Fin 2) (0 : Fin 1)).comp (OrderHom.const (Fin 1) v) = OrderHom.id)).trans
    (toLabelled_pull_fullTurn x v 0 (OrderHom.const _ 0) OrderHom.id)

/-- The edge of tangles reading the pullback of tangles along the full turn. -/
def turnReading (x : (OrientedTang.onCells.obj (op (squareCell 0))) _⦋0⦌) :
    SSet.Edge (X := OrientedTang.obj (op squareIndex))
      ((OrientedTang.onCells.reading squareIndex).app (op ⦋0⦌) x)
      ((OrientedTang.onCells.reading squareIndex).app (op ⦋0⦌) x) :=
  SSet.Edge.mk (((OrientedTang.onCells.map fullTurn.op).app (op ⦋0⦌) x).1 1 OrderHom.id
      (OrderHom.const _ 0))
    (Eq.trans (congrArg (fun θ : Fin 1 →o Fin 2 => OrientedTangSimplex.spatial θ
        (((OrientedTang.onCells.map fullTurn.op).app (op ⦋0⦌) x).1 1 OrderHom.id
          (OrderHom.const _ 0)))
      (OrderHom.ext _ _ (funext fun i => by fin_cases i; rfl) :
        (SimplexCategory.δ (1 : Fin 2)).toOrderHom = OrderHom.const (Fin 1) (0 : Fin 2)))
      (spatial_pull_fullTurn x 0))
    (Eq.trans (congrArg (fun θ : Fin 1 →o Fin 2 => OrientedTangSimplex.spatial θ
        (((OrientedTang.onCells.map fullTurn.op).app (op ⦋0⦌) x).1 1 OrderHom.id
          (OrderHom.const _ 0)))
      (OrderHom.ext _ _ (funext fun i => by fin_cases i; rfl) :
        (SimplexCategory.δ (0 : Fin 2)).toOrderHom = OrderHom.const (Fin 1) (1 : Fin 2)))
      (spatial_pull_fullTurn x 1))

/-- The family over the interval from the reading to the pullback along the full turn: over the
square of parameters, the pullback at the smaller one. -/
def turnHomotopy (x : (OrientedTang.onCells.obj (op (squareCell 0))) _⦋0⦌) :
    CellFamily (squareBox 1) 1 :=
  CellFamily.ofValue
    (fun p (θ η : Fin (p + 1) →o Fin 2) =>
      (((OrientedTang.onCells.map fullTurn.op).app (op ⦋0⦌) x).1 p (θ ⊓ η)
        (OrderHom.const _ 0)).toLabelled)
    fun p q α θ η =>
      (OrientedTangSimplex.toLabelled_spatial _ _).symm.trans
        (congrArg OrientedTangSimplex.toLabelled
          (((OrientedTang.onCells.map fullTurn.op).app (op ⦋0⦌) x).2.2 p q α (θ ⊓ η)
            (OrderHom.const _ 0)))

/-- The operators of the ends do nothing to labelled tangles. -/
theorem map_squareVertex_labelled (v : Fin 2) {L : SimplexCategoryᵒᵖ}
    (u : (labelledValues.obj (op (squareBox 1))).obj L) :
    (labelledValues.map (squareVertexOperator v).op).app L u = u :=
  congrArg (fun g : labelledValues.obj (op (squareBox 0)) ⟶
      labelledValues.obj (op (squareBox 0)) => g.app L u)
    ((Labelled (normalPlane 2 1)).map_id (op squareIndex))

/-- A family of tangles at the cell of one point is the constant family of its reading. -/
theorem toLabelled_reading (x : (OrientedTang.onCells.obj (op (squareCell 0))) _⦋0⦌) (p : ℕ)
    (θ η : Fin (p + 1) →o Fin 1) :
    (x.1 p θ η).toLabelled = OrientedTangSimplex.toLabelled (OrientedTangSimplex.spatial η
      ((OrientedTang.onCells.reading squareIndex).app (op ⦋0⦌) x)) := by
  refine congrArg OrientedTangSimplex.toLabelled (Eq.trans ?_ (x.2.2 0 p η _ _).symm)
  exact congrArg₂ (x.1 p)
    (OrderHom.ext _ _ (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)) rfl

/-- The constant family of the reading of tangles, over the interval. -/
abbrev readingFamily (x : (OrientedTang.onCells.obj (op (squareCell 0))) _⦋0⦌) :
    ((parameterDiagram boxParam labelledValues).obj (op (squareBox 1))) _⦋0⦌ :=
  (tangleValues.app (op (squareBox 1))).app (op ⦋0⦌)
    ((OrientedTang.onCells.reading squareIndex).app (op ⦋0⦌) x)

/-- The constant family of the reading of tangles, at the cell of one point. -/
abbrev readingPoint (x : (OrientedTang.onCells.obj (op (squareCell 0))) _⦋0⦌) :
    ((parameterDiagram boxParam labelledValues).obj (op (squareBox 0))) _⦋0⦌ :=
  (tangleValues.app (op (squareBox 0))).app (op ⦋0⦌)
    ((OrientedTang.onCells.reading squareIndex).app (op ⦋0⦌) x)

/-- The family of the pullback of tangles along the full turn, around its cell. -/
abbrev turnedFamily (x : (OrientedTang.onCells.obj (op (squareCell 0))) _⦋0⦌) :
    (aroundDiagram.obj (op (squareBox 1))) _⦋0⦌ :=
  (fromCell (squareBox 1)).app (op ⦋0⦌) ((OrientedTang.onCells.map fullTurn.op).app (op ⦋0⦌) x)

/-- The homotopy is a path from the reading to the pullback. -/
def turnPath (x : (OrientedTang.onCells.obj (op (squareCell 0))) _⦋0⦌) :
    SSet.Edge (readingFamily x)
      ((aroundInclusion.app (op (squareBox 1))).app (op ⦋0⦌) (turnedFamily x)) :=
  SSet.Edge.mk (X := (parameterDiagram boxParam labelledValues).obj (op (squareBox 1)))
    (turnHomotopy x)
    (ParameterFamily.ext' fun p θ η => by
      change ((((OrientedTang.onCells.map fullTurn.op).app (op ⦋0⦌) x).1 p
        (θ ⊓ (SimplexCategory.δ 1).toOrderHom.comp η)) _).toLabelled = _
      refine Eq.trans (congrArg (fun θ' =>
          (((OrientedTang.onCells.map fullTurn.op).app (op ⦋0⦌) x).1 p θ'
        (OrderHom.const _ 0)).toLabelled) (OrderHom.ext _ _ (funext fun k => ?_) :
          θ ⊓ (SimplexCategory.δ 1).toOrderHom.comp η =
            (OrderHom.const (Fin 1) (0 : Fin 2)).comp (OrderHom.const _ 0))) ?_
      · exact (congrArg (θ k ⊓ ·) (congrArg (Fin.succAbove 1)
          (Subsingleton.elim (α := Fin 1) (η k) 0))).trans (inf_eq_right.2 (Fin.zero_le _))
      refine (toLabelled_pull_fullTurn x 0 p _ _).trans ((toLabelled_reading x p _ _).trans ?_)
      refine Eq.trans (congrArg (fun η' : Fin (p + 1) →o Fin 1 => OrientedTangSimplex.toLabelled
        (OrientedTangSimplex.spatial η' ((OrientedTang.onCells.reading squareIndex).app (op ⦋0⦌)
          x)))
        (OrderHom.ext _ _ (funext fun k => Subsingleton.elim (α := Fin 1) _ (η k)))) ?_
      exact OrientedTangSimplex.toLabelled_spatial η _)
    (ParameterFamily.ext' fun p θ η => by
      change ((((OrientedTang.onCells.map fullTurn.op).app (op ⦋0⦌) x).1 p
        (θ ⊓ (SimplexCategory.δ 0).toOrderHom.comp η)) _).toLabelled = _
      refine Eq.trans (congrArg (fun θ' =>
          (((OrientedTang.onCells.map fullTurn.op).app (op ⦋0⦌) x).1 p θ'
        (OrderHom.const _ 0)).toLabelled) (OrderHom.ext _ _ (funext fun k => ?_) :
          θ ⊓ (SimplexCategory.δ 0).toOrderHom.comp η = θ)) ?_
      · exact (congrArg (θ k ⊓ ·) (congrArg (Fin.succAbove 0)
          (Subsingleton.elim (α := Fin 1) (η k) 0))).trans (inf_eq_left.2 (Fin.le_last _))
      exact congrArg (fun η' : Fin (p + 1) →o Fin 1 =>
          (((OrientedTang.onCells.map fullTurn.op).app (op ⦋0⦌) x).1 p θ η').toLabelled)
        (OrderHom.ext _ _ (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)))

/-- At the end `0` the path is constant. -/
theorem map_turnPath_zero (x : (OrientedTang.onCells.obj (op (squareCell 0))) _⦋0⦌) :
    ((parameterDiagram boxParam labelledValues).map (squareVertexOperator 0).op).app (op ⦋1⦌)
      (turnPath x).edge = (SSet.Edge.id (readingPoint x)).edge :=
  ParameterFamily.ext' fun p θ η => by
    refine (map_squareVertex_labelled 0 _).trans ?_
    refine Eq.trans (congrArg (fun θ' => (((OrientedTang.onCells.map fullTurn.op).app (op ⦋0⦌) x).1
        p θ'
        (OrderHom.const _ 0)).toLabelled)
      (OrderHom.ext _ _ (funext fun k => inf_eq_left.2 (Fin.zero_le _)) :
        ((OrderHom.const (Fin 1) (0 : Fin 2)).comp θ) ⊓ η =
          (OrderHom.const (Fin 1) (0 : Fin 2)).comp θ)) ?_
    refine (toLabelled_pull_fullTurn x 0 p θ _).trans ((toLabelled_reading x p θ _).trans ?_)
    refine Eq.trans (congrArg (fun η' : Fin (p + 1) →o Fin 1 => OrientedTangSimplex.toLabelled
        (OrientedTangSimplex.spatial η' ((OrientedTang.onCells.reading squareIndex).app (op ⦋0⦌)
          x)))
      (OrderHom.ext _ _ (funext fun k => Subsingleton.elim (α := Fin 1) _ _) :
        OrderHom.const (Fin (p + 1)) (0 : Fin 1) =
          (SimplexCategory.σ (0 : Fin 1)).toOrderHom.comp η)) ?_
    exact OrientedTangSimplex.toLabelled_spatial _ _

/-- At the end `1` the path is the edge of the turned reading. -/
theorem map_turnPath_one (x : (OrientedTang.onCells.obj (op (squareCell 0))) _⦋0⦌) :
    ((parameterDiagram boxParam labelledValues).map (squareVertexOperator 1).op).app (op ⦋1⦌)
      (turnPath x).edge = ((turnReading x).map (tangleValues.app (op (squareBox 0)))).edge :=
  ParameterFamily.ext' fun p θ η => by
    refine (map_squareVertex_labelled 1 _).trans ?_
    refine Eq.trans (congrArg (fun θ' => (((OrientedTang.onCells.map fullTurn.op).app (op ⦋0⦌) x).1
        p θ'
        (OrderHom.const _ 0)).toLabelled)
      (OrderHom.ext _ _ (funext fun k => inf_eq_right.2 (Fin.le_last _)) :
        ((OrderHom.const (Fin 1) (1 : Fin 2)).comp θ) ⊓ η = η)) ?_
    refine Eq.trans (congrArg OrientedTangSimplex.toLabelled
      (((OrientedTang.onCells.map fullTurn.op).app (op ⦋0⦌) x).2.2 1 p η OrderHom.id
        (OrderHom.const _ 0)).symm) ?_
    exact OrientedTangSimplex.toLabelled_spatial η (turnReading x).edge

/-- **The loop of the full turn is the reading of the turned tangles.** In the ribbon category
presented by tangles, at the value of tangles `x` on the cell of one point, the morphism at the end
`1` is the one at the end `0` followed by the image of the turned reading, conjugated by one
isomorphism. -/
theorem exists_endHom_eq_turnReading {C : RotatedPictureExtension}
    {j : Picture.forget.op ⋙ OrientedTang.onCells ⟶ C.G} {i : OrientedTang ⟶ C.Y}
    {w : coherentNat (parameterDiagram boxParam labelledValues)
      (BoxCell.toIndex.op ⋙ C.Y) _⦋0⦌}
    (hw : SSet.π₀.mk
        ((coherentNat.precomp tangleValues (BoxCell.toIndex.op ⋙ C.Y)).app (op ⦋0⦌) w) =
      SSet.π₀.mk (coherentNat.ofNatTrans (Functor.whiskerLeft BoxCell.toIndex.op i)))
    (hv : SSet.π₀.mk
        ((coherentNat.precomp (cutDiagram ≫ Functor.whiskerLeft BoxCell.toPicture.op j)
          (BoxCell.toIndex.op ⋙ C.Y)).app (op ⦋0⦌) C.comparison) =
      SSet.π₀.mk ((coherentNat.precomp aroundInclusion
        (BoxCell.toIndex.op ⋙ C.Y)).app (op ⦋0⦌) w))
    (x : (OrientedTang.onCells.obj (op (squareCell 0))) _⦋0⦌) :
    ∃ p : C.pathObj ((i.app (op squareIndex)).app (op ⦋0⦌)
          ((OrientedTang.onCells.reading squareIndex).app (op ⦋0⦌) x)) ≅
        C.objectClass ((j.app (op (PictureCell.mk (squareCell 0)))).app (op ⦋0⦌) x),
      C.endHom ((j.app (op (PictureCell.mk (squareCell 0)))).app (op ⦋0⦌) x) 0 ≫
          p.inv ≫ C.pathHom ((turnReading x).map (i.app (op squareIndex))) ≫ p.hom =
        C.endHom ((j.app (op (PictureCell.mk (squareCell 0)))).app (op ⦋0⦌) x) 1 := by
  let a : (C.G.obj (op (PictureCell.mk (squareCell 0)))) _⦋0⦌ :=
    (j.app (op (PictureCell.mk (squareCell 0)))).app (op ⦋0⦌) x
  let T := BoxCell.toIndex.op ⋙ OrientedTang
  let s : (T.obj (op (squareBox 0))) _⦋0⦌ :=
    (OrientedTang.onCells.reading squareIndex).app (op ⦋0⦌) x
  let s₁ : (T.obj (op (squareBox 1))) _⦋0⦌ := s
  let α := Functor.whiskerLeft BoxCell.toIndex.op i
  let x₁ : TangleFamily (squareCell 1) 0 := (OrientedTang.onCells.map fullTurn.op).app (op ⦋0⦌) x
  let z₀ := (fromCell (squareBox 0)).app (op ⦋0⦌) x
  let zP := (aroundInclusion.app (op (squareBox 1))).app (op ⦋0⦌) (turnedFamily x)
  have hz : ∀ v, (aroundDiagram.map (squareVertexOperator v).op).app (op ⦋0⦌) (turnedFamily x) =
      z₀ := fun v => Subtype.ext (ParameterFamily.ext' fun p θ η =>
    (map_squareVertex_labelled v _).trans (toLabelled_pull_fullTurn x v p θ η))
  have hs : ∀ v, (T.map (squareVertexOperator v).op).app (op ⦋0⦌) s₁ = s := fun v =>
    congrArg (fun g : OrientedTang.obj (op squareIndex) ⟶ OrientedTang.obj (op squareIndex) =>
      g.app (op ⦋0⦌) s) (OrientedTang.map_id (op squareIndex))
  have hc : ∀ v, ((parameterDiagram boxParam labelledValues).map
      (squareVertexOperator v).op).app (op ⦋0⦌) (readingFamily x) = readingPoint x := fun v =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (tangleValues.naturality (squareVertexOperator v).op) (op ⦋0⦌)) s₁).symm.trans
      (congrArg ((tangleValues.app (op (squareBox 0))).app (op ⦋0⦌)) (hs v))
  have hread : (aroundInclusion.app (op (squareBox 0))).app (op ⦋0⦌) z₀ = readingPoint x :=
    (ConcreteCategory.congr_hom
      (NatTrans.congr_app (reading_comp_tangleValues squareIndex) (op ⦋0⦌)) x).symm
  have hzP : ∀ v, ((parameterDiagram boxParam labelledValues).map
      (squareVertexOperator v).op).app (op ⦋0⦌) zP = readingPoint x := fun v =>
    (congrArg ((aroundInclusion.app (op (squareBox 0))).app (op ⦋0⦌)) (hz v)).trans hread
  let β := cutDiagram ≫ Functor.whiskerLeft BoxCell.toPicture.op j
  have hG : (j.app (op (PictureCell.mk (squareCell 1)))).app (op ⦋0⦌) x₁ = C.turnVertex a :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (j.naturality fullTurnPicture.op) (op ⦋0⦌)) x
  have hcut₁ : (cutDiagram.app (op (squareBox 1))).app (op ⦋0⦌) (turnedFamily x) = x₁ :=
    cutFamily_fromCell (J := squareBox 1) (L := op ⦋0⦌) x₁
  have hcut₀ : (cutDiagram.app (op (squareBox 0))).app (op ⦋0⦌) z₀ = x :=
    cutFamily_fromCell (J := squareBox 0) (L := op ⦋0⦌) x
  have hβ₁ : (β.app (op (squareBox 1))).app (op ⦋0⦌) (turnedFamily x) = C.turnVertex a :=
    (congrArg ((j.app (op (PictureCell.mk (squareCell 1)))).app (op ⦋0⦌)) hcut₁).trans hG
  have hβ₀ : (β.app (op (squareBox 0))).app (op ⦋0⦌) z₀ = a :=
    congrArg ((j.app (op (PictureCell.mk (squareCell 0)))).app (op ⦋0⦌)) hcut₀
  obtain ⟨a₁, a₀, ha, -⟩ := exists_conjugation β aroundInclusion hv hz hβ₁ hβ₀
    (fun v => C.map_turn_end_app v a) (x'' := zP) rfl hread hzP
  have hw' : SSet.π₀.mk ((coherentNat.precomp tangleValues _).app (op ⦋0⦌) w) =
      SSet.π₀.mk ((coherentNat.precomp (𝟙 T) (BoxCell.toIndex.op ⋙ C.Y)).app (op ⦋0⦌)
        (coherentNat.ofNatTrans α)) := by
    rw [coherentNat.precomp_id]
    exact hw
  obtain ⟨b₁, b₀, hb, hb'⟩ := exists_conjugation tangleValues (𝟙 T) hw' hs
    (x' := readingFamily x) rfl (y' := readingPoint x) rfl hc (x'' := s₁) rfl (y'' := s) rfl hs
  let g : SSet.Edge (X := T.obj (op (squareBox 0))) s s := turnReading x
  let gQ := g.map (tangleValues.app (op (squareBox 0)))
  let m := valuePath 1 (.id w) (turnPath x)
  have hL₀ : m ≫ C.pathHom (endEdge w zP 0 (hzP 0)) =
      C.pathHom (endEdge w (readingFamily x) 0 (hc 0)) :=
    (valuePath_endEdge (.id w) (turnPath x) (.id (readingPoint x)) 0 (hc 0) (hzP 0)
      (map_turnPath_zero x)).trans (by
        rw [valuePath, coherentNat.valueEdge_id]
        exact (congrArg (_ ≫ ·) (C.pathHom_id _)).trans (Category.comp_id _))
  have hL₁ : m ≫ C.pathHom (endEdge w zP 1 (hzP 1)) =
      C.pathHom (endEdge w (readingFamily x) 1 (hc 1)) ≫ valuePath 0 (.id w) gQ :=
    valuePath_endEdge (.id w) (turnPath x) gQ 1 (hc 1) (hzP 1) (map_turnPath_one x)
  have hsame : C.pathHom (endEdge w (readingFamily x) 0 (hc 0)) =
      C.pathHom (endEdge w (readingFamily x) 1 (hc 1)) := by
    rw [← cancel_mono b₀.hom, ← hb 0, ← hb 1]
    exact congrArg (b₁.hom ≫ C.pathHom ·)
      (SSet.Edge.ext ((coherentNat.arrowEdge_ofNatTrans_edge (squareVertexOperator 0).op α
        s₁).trans (coherentNat.arrowEdge_ofNatTrans_edge (squareVertexOperator 1).op α s₁).symm))
  have : IsIso m := C.isIso_pathHom _
  have hstep : C.pathHom (endEdge w zP 1 (hzP 1)) =
      C.pathHom (endEdge w zP 0 (hzP 0)) ≫ valuePath 0 (.id w) gQ := by
    rw [← cancel_epi m, hL₁, reassoc_of% hL₀, hsame]
  have es : pointValue (coherentNat.ofNatTrans α) 0 s = (i.app (op squareIndex)).app (op ⦋0⦌) s :=
    coherentNat.pointAt_ofNatTrans α (op (squareBox 0)) s
  have hig : valuePath 0 (.id (coherentNat.ofNatTrans α)) g =
      eqToHom (congrArg C.pathObj es) ≫ C.pathHom ((turnReading x).map (i.app (op squareIndex))) ≫
        eqToHom (congrArg C.pathObj es).symm :=
    C.pathHom_congr _ _ es es (coherentNat.valueEdge_ofNatTrans_edge α _ g)
  have hn : valuePath 0 (.id w) gQ ≫ b₀.hom =
      b₀.hom ≫ valuePath 0 (.id (coherentNat.ofNatTrans α)) g := hb' g gQ g rfl rfl
  have hL : valuePath 0 (.id w) gQ =
      b₀.hom ≫ valuePath 0 (.id (coherentNat.ofNatTrans α)) g ≫ b₀.inv := by
    rw [← reassoc_of% hn, Iso.hom_inv_id, Category.comp_id]
  have key : C.pathHom (endEdge C.comparison (C.turnVertex a) 1 (C.map_turn_end_app 1 a)) ≫
      a₀.hom = C.pathHom (endEdge C.comparison (C.turnVertex a) 0 (C.map_turn_end_app 0 a)) ≫
        a₀.hom ≫ valuePath 0 (.id w) gQ := by
    rw [← ha 1, hstep, reassoc_of% ha 0]
  let q := a₀ ≪≫ b₀ ≪≫ eqToIso (congrArg C.pathObj es)
  refine ⟨q.symm, ?_⟩
  have fin : C.pathHom (endEdge C.comparison (C.turnVertex a) 1 (C.map_turn_end_app 1 a)) =
      C.pathHom (endEdge C.comparison (C.turnVertex a) 0 (C.map_turn_end_app 0 a)) ≫
        q.hom ≫ C.pathHom ((turnReading x).map (i.app (op squareIndex))) ≫ q.inv := by
    rw [← cancel_mono a₀.hom, key, hL, hig]
    simp [q]
  exact ((congrArg (· ≫ _) (C.endHom_eq_pathHom a 0)).trans fin.symm).trans
    (C.endHom_eq_pathHom a 1).symm

end HigherFusion

end
