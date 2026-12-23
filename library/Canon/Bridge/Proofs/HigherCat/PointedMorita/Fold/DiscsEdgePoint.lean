import Canon.Bridge.Proofs.HigherCat.PointedMorita.Binding.SectionEdge
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Binding.Squares
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsEdgeHomotopy
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Planar.Vertex

/-!
# Folded edges are joined to caps, their corners before the fold

The point of a folded edge is joined to the cap of a point of the algebra by an edge of the space
of composite algebras. Over a map into the vertices sent to `0` this edge is the fold of an edge at
`⟨2⟩` from the point of the two signs to the two directions side by side.

## Main definitions

* `Canon.FoldGrid.pairPoint`

## Main results

* `Canon.FoldGrid.edgeSet_eq_upTo_fst`, `Canon.FoldGrid.edgeSet_eq_upTo_snd`
* `Canon.DiscAlgebra.exists_edgePaths`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst snd lift)

universe u

noncomputable section

namespace Canon

open MultiSimplex

/-- A family whose parameters map to a point is constant in them. -/
theorem Planar.curveSection_eq_constFamily {S : SymmetricMonoidalQuasicategory.{u}} {m : ℕ}
    {p p' : SegalGamma} {A : SimplexCategory} {v v' : MultiSimplex (m + 1)}
    (C : Planar.Curve p p' A) (hC : C.IsValid) (r : v' ⟶ v) (y : Fin m)
    (a : v' y.castSucc ⟶ A) (hv : (v (Fin.last m)).len = 0)
    (s : NerveSection (moritaProjection v ⦋0⦌) ((S.gridDiagram m).obj p)) :
    Planar.curveSection C hC r y a s =
      ((Planar.curveSection C hC r y a s).atVertex 0 0).constFamily v' ⦋0⦌ := by
  refine NerveSection.ext (funext fun d ↦ funext fun ⟨σ, w, w₀⟩ ↦ ?_)
  refine congrArg ((S.diagram.map _).app d) (eq_of_heq (NerveSection.app_heq s
    (Prod.ext rfl (Prod.ext ?_ ?_))))
  · exact SSet.stdSimplex.ext _ _ fun l ↦ Fin.ext (by
      have h₁ := ((SSet.stdSimplex.objEquiv ((SSet.stdSimplex.map (r (Fin.last m))).app d w)
        ).toOrderHom l).isLt
      omega)
  · exact SSet.stdSimplex.ext _ _ fun l ↦ Subsingleton.elim (α := Fin 1) _ _

namespace FoldGrid

open Planar

variable {S : SymmetricMonoidalQuasicategory.{u}}
  (hgood : HasGoodEnRelativeTensorProducts (S.underlyingEn 2))
  (F : NerveSection (nerveMap count) S.diagram)
  (hF : ∀ e : ComposableArrows FoldGrid 1, SegalGamma.IsInert (count.map e.hom) →
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (F.app (m := op ⦋1⦌) e)))

/-- Sections over short indices are composite. -/
theorem isCompositeAlgebra_of_short {q : SegalGamma} {v : MultiSimplex 3}
    (hv : ∀ i : Fin 2, (v i.castSucc).len ≤ 1)
    (t : NerveSection (nerveMap (Over.forget ((firstIndices 2).obj v)).op)
      ((S.gridDiagram 2).obj q)) : IsCompositeAlgebra t :=
  have : SSet.Quasicategory (((S.gridDiagram 2).obj q).obj (op (one 2))) := S.isQuasicategory _
  isCompositeAlgebra_of_le_one hv _

/-- The point of the two signs of a set of all vertices: the corner before the fold. -/
def pairPoint (v : MultiSimplex 3) (hv : ∀ i : Fin 2, (v i.castSucc).len ≤ 1)
    (U : LowerSet (∀ i, Fin (((firstIndices 2).obj v i).len + 1))) (hU : ∀ x, x ∈ U) :
    ((S.moritaGamma 2).obj (SegalGamma.mk 2, op v)) _⦋0⦌ :=
  S.sectionVertex one_le_two hgood v (pairSection F U hU)
    (preservesCocartesian_pairSection F U hU hF) (isCompositeAlgebra_of_short hv _)

/-- The set of the edge in the first index is that of the vertices sent to `0` in it. -/
theorem edgeSet_eq_upTo_fst : edgeSet (k := bindingPair 1 0) 0 (𝟙 ⦋1⦌) = upTo (bindingPair 1 0) 0 :=
  SetLike.ext fun x ↦ by
    show x 0 = 0 ↔ _
    have : (x 1 : ℕ) = 0 := Nat.lt_one_iff.1 (x 1).isLt
    rw [mem_upTo, Fin.sum_univ_two, Fin.ext_iff]
    simp only [Fin.val_zero]
    omega

/-- The set of the edge in the second index is that of the vertices sent to `0` in it. -/
theorem edgeSet_eq_upTo_snd : edgeSet (k := bindingPair 0 1) 1 (𝟙 ⦋1⦌) = upTo (bindingPair 0 1) 0 :=
  SetLike.ext fun x ↦ by
    show x 1 = 0 ↔ _
    have : (x 0 : ℕ) = 0 := Nat.lt_one_iff.1 (x 0).isLt
    rw [mem_upTo, Fin.sum_univ_two, Fin.ext_iff]
    simp only [Fin.val_zero]
    omega

end FoldGrid

namespace DiscAlgebra

open LittleDiscs FoldGrid Planar

variable {S : SymmetricMonoidalQuasicategory.{u}} (D : DiscAlgebra 2 S)
  {A : EnAlgebra ((S.gridDiagram 2).obj (SegalGamma.mk 1))}

/-- **A folded edge is joined to the cap of the algebra, and over its corner this is the fold of
an edge from the two signs to the two directions side by side.** -/
theorem exists_edgePaths (hgood : HasGoodEnRelativeTensorProducts (S.underlyingEn 2))
    (s : CategoryTheory.nerve FoldGrid ⟶ (FoldGrid.foldRule.part : SSet.{0}))
    (hs : s ≫ FoldGrid.foldRule.partBase = 𝟙 _)
    (F : NerveSection (nerveMap FoldGrid.count) S.diagram)
    (hF : ∀ {m : SimplexCategoryᵒᵖ} (x : (CategoryTheory.nerve FoldGrid).obj m),
      F.app x ≍ D.toSection.app ((s ≫ FoldGrid.foldRule.partDiscs).app m x))
    (hF' : ∀ e : ComposableArrows FoldGrid 1, SegalGamma.IsInert (FoldGrid.count.map e.hom) →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (F.app (m := op ⦋1⦌) e)))
    (hA : D.RestrictsTo A) {v v' : MultiSimplex 3} (hv : ∀ i : Fin 2, (v i.castSucc).len ≤ 1)
    (hv' : ∀ i : Fin 2, (v' i.castSucc).len ≤ 1) (r : v ⟶ bindingShape 0 0) (d : Fin 2)
    (a : v d.castSucc ⟶ ⦋1⦌) (g : v' ⟶ v) (a' : v' d.castSucc ⟶ ⦋0⦌)
    (sq : a' ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = g d.castSucc ≫ a)
    (U' : LowerSet (∀ i, Fin (((firstIndices 2).obj v' i).len + 1)))
    (eU : pullLower (edgeSet d a) ((firstIndices 2).map g) = U') (hU : ∀ x, x ∈ U')
    (x : ((S.moritaGamma 2).obj (SegalGamma.mk 1, op (bindingShape 0 0))) _⦋0⦌)
    (hx : ∀ {m : SimplexCategoryᵒᵖ}
      (σ : ComposableArrows (Over (bindingPair 0 0))ᵒᵖ m.unop.len),
      (x.1.atVertex 0 0).app (m := m) σ =
        A.1.app (m := m) (σ ⋙ (Over.forget (bindingPair 0 0)).op)) :
    ∃ (γ : ((S.moritaGamma 2).obj (SegalGamma.mk 1, op v)) _⦋1⦌)
      (ζ : ((S.moritaGamma 2).obj (SegalGamma.mk 2, op v')) _⦋1⦌),
      ((S.moritaGamma 2).obj (SegalGamma.mk 1, op v)).δ 1 γ =
        foldPoint hgood F hF' v (edgeSet d a) (isCompositeAlgebra_of_short hv _) ∧
      ((S.moritaGamma 2).obj (SegalGamma.mk 1, op v)).δ 0 γ =
        curveVertex (Curve.cap (𝟙 (SegalGamma.mk 1))) (Curve.isValid_cap _) r d a hgood hv x ∧
      ((S.moritaGamma 2).obj (SegalGamma.mk 2, op v')).δ 1 ζ = pairPoint hgood F hF' v' hv' U' hU ∧
      ((S.moritaGamma 2).obj (SegalGamma.mk 2, op v')).δ 0 ζ =
        curveVertex sideCurve (Curve.isValid_pair true _ _) (g ≫ r) d a' hgood hv' x ∧
      ((S.moritaGamma 2).map (Prod.mkHom signFold (𝟙 (op v')))).app _ ζ =
        ((S.moritaGamma 2).map (Prod.mkHom (𝟙 (SegalGamma.mk 1)) g.op)).app _ γ := by
  subst eU
  obtain ⟨H, h₀, h₁, hH, hres⟩ := D.exists_edgeHomotopy ((firstIndices 2).map r) d a s hs F hF hA
  obtain ⟨H₂, g₀, g₁, hH₂, hfold⟩ := hres ((firstIndices 2).map g) a' sq hU
    (Curve.isValid_pair true _ _)
  let e₁ := curveSection foldCurve isValid_foldCurve r d a x.1
  let e₂ := curveSection sideCurve (Curve.isValid_pair true _ _) (g ≫ r) d a' x.1
  have hx' : ∀ (i : Fin (((bindingShape 0 0) (Fin.last 2)).len + 1)) {m : SimplexCategoryᵒᵖ}
      (σ : ComposableArrows (Over (bindingPair 0 0))ᵒᵖ m.unop.len),
      (x.1.atVertex i 0).app (m := m) σ =
        A.1.app (m := m) (σ ⋙ (Over.forget (bindingPair 0 0)).op) := fun i {m} σ ↦ by
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact hx σ
  have hγ : ∀ (i : Fin 2) {m : SimplexCategoryᵒᵖ}
      (σ : (CategoryTheory.nerve (Over ((firstIndices 2).obj v))ᵒᵖ).obj m),
      H.app (m := m) (σ, SSet.stdSimplex.const 1 i m) =
        (![foldedSection (edgeSet d a) F, e₁.atVertex 0 0] i).app σ := fun i {m} σ ↦ by
    match i with
    | 0 => exact h₀ σ
    | 1 =>
      refine (h₁ σ).trans (Eq.trans ?_
        (curveSection_atVertex_app foldCurve isValid_foldCurve r d a x.1 0 σ).symm)
      exact congrArg ((S.diagram.map _).app m) (hx' ((r (Fin.last 2)).toOrderHom 0)
        ((nerveMap (rideOver foldCurve ((firstIndices 2).map r) d a)).app m σ)).symm
  have hζ : ∀ (i : Fin 2) {m : SimplexCategoryᵒᵖ}
      (σ : (CategoryTheory.nerve (Over ((firstIndices 2).obj v'))ᵒᵖ).obj m),
      H₂.app (m := m) (σ, SSet.stdSimplex.const 1 i m) =
        (![FoldGrid.pairSection F (pullLower (edgeSet d a) ((firstIndices 2).map g)) hU,
          e₂.atVertex 0 0] i).app σ := fun i {m} σ ↦ by
    match i with
    | 0 => exact g₀ σ
    | 1 =>
      refine (g₁ σ).trans (Eq.trans ?_ (curveSection_atVertex_app sideCurve
        (Curve.isValid_pair true _ _) (g ≫ r) d a' x.1 0 σ).symm)
      exact congrArg ((S.diagram.map _).app m) (hx' (((g ≫ r) (Fin.last 2)).toOrderHom 0)
        ((nerveMap (rideOver sideCurve ((firstIndices 2).map (g ≫ r)) d a')).app m σ)).symm
  have halg₁ : ∀ i : Fin 2, NerveSection.PreservesCocartesian
      (![foldedSection (edgeSet d a) F, e₁.atVertex 0 0] i)
      (MultiSimplex.inert 2) := fun i ↦ by
    match i with
    | 0 => exact preservesCocartesian_foldedSection _ F hF'
    | 1 => exact (curveFamily foldCurve isValid_foldCurve r d a x).isAlgebra 0
  have halg₂ : ∀ i : Fin 2, NerveSection.PreservesCocartesian
      (![FoldGrid.pairSection F (pullLower (edgeSet d a) ((firstIndices 2).map g)) hU,
      e₂.atVertex 0 0] i) (MultiSimplex.inert 2) := fun i ↦ by
    match i with
    | 0 => exact preservesCocartesian_pairSection F _ hU hF'
    | 1 => exact (curveFamily sideCurve (Curve.isValid_pair true _ _) (g ≫ r) d a' x).isAlgebra 0
  refine ⟨S.sectionEdge one_le_two hgood H _ hγ halg₁
      (fun _ ↦ isCompositeAlgebra_of_short hv _) hH,
    S.sectionEdge one_le_two hgood H₂ _ hζ halg₂
      (fun _ ↦ isCompositeAlgebra_of_short hv' _) hH₂, ?_, ?_, ?_, ?_, ?_⟩
  · exact S.δ_one_sectionEdge one_le_two hgood H _ _ _ _ _
  · refine (S.δ_zero_sectionEdge one_le_two hgood H _ _ _ _ _).trans (Subtype.ext ?_)
    refine (curveSection_eq_constFamily foldCurve isValid_foldCurve r d a rfl x.1).symm.trans ?_
    show curveSection foldCurve _ r d a x.1 = curveSection (Curve.cap _) _ r d a x.1
    congr 1
    exact foldCurve_eq_cap
  · exact S.δ_one_sectionEdge one_le_two hgood H₂ _ _ _ _ _
  · exact (S.δ_zero_sectionEdge one_le_two hgood H₂ _ _ _ _ _).trans (Subtype.ext
      (curveSection_eq_constFamily sideCurve (Curve.isValid_pair true _ _) (g ≫ r) d a' rfl
        x.1).symm)
  · refine Subtype.ext ((NerveSection.transport_homotopyFamily H₂ _ (𝟙 v')).trans
      (Eq.trans (congrArg _ ?_) (NerveSection.transport_homotopyFamily H _ g).symm))
    refine NerveSection.ext (funext fun m ↦ funext fun ⟨σ, t⟩ ↦ ?_)
    have e := congrArg (fun u ↦ u.app (m := m) (σ, t)) hfold
    refine Eq.trans ?_ (e.trans ?_)
    · refine eq_of_heq (NerveSection.app_heq (H₂.push ((S.gridDiagram 2).map signFold))
        (Prod.ext ?_ rfl))
      show (show ComposableArrows (Over ((firstIndices 2).obj v'))ᵒᵖ m.unop.len from σ) ⋙ _ = σ
      rw [CategoryTheory.Functor.map_id, Over.mapId_eq]
      rfl
    · show _ = (((S.gridDiagram 2).map (𝟙 (SegalGamma.mk 1))).app _).app m _
      rw [CategoryTheory.Functor.map_id]
      rfl

end DiscAlgebra

end Canon
