import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.ShapeMorita

/-!
# Algebras of a shape are determined vertexwise

For maps of shapes whose vertices cover those of the target, an edge of algebras of the target
shape is an equivalence exactly when all its restrictions are, and with good relative tensor
products an algebra, a level or a family of levels of composite algebras is recognised by its
restrictions.

## Main results

* `Canon.SymmetricMonoidalQuasicategory.isEquivalenceEdge_iff_of_cover`
* `Canon.SymmetricMonoidalQuasicategory.isStablyComposite_iff_of_cover`
* `Canon.SymmetricMonoidalQuasicategory.isFamily_iff_of_cover`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst)

universe u

namespace Canon

open MultiSimplex

namespace SymmetricMonoidalQuasicategory

open NerveSection
open SegalGamma (gridsAt)

variable (S : SymmetricMonoidalQuasicategory.{u}) {ρ : ℕ} {ι : Type*} {X : SSet.{0}}
  {Y : ι → SSet.{0}} {p : X ⟶ nerve (MultiSimplex ρ)ᵒᵖ} {φ : ∀ i, Y i ⟶ X}
  (hcover : ∀ x : X _⦋0⦌, ∃ i y, (φ i).app _ y = x)

include hcover

/-- An edge of algebras of a shape is an equivalence exactly when its restrictions along maps
covering the vertices are. -/
theorem isEquivalenceEdge_iff_of_cover {a : SegalGamma}
    (t : ((S.shapeAlgebras p).diagram.obj a) _⦋1⦌) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' t) ↔ ∀ i, SSet.IsEquivalenceEdge_o
      (SSet.Edge.mk' (((S.shapeRestrict p (φ i)).app a).app _ t)) := by
  refine ⟨fun h i ↦ SSet.isEquivalenceEdge_mk'_app h _, fun h ↦ ?_⟩
  refine (isEquivalenceEdge_sectionPart_iff (F := (S.gridDiagram ρ).obj a)
    (fun _ ↦ S.isQuasicategory _) t).2 fun z ↦ ?_
  obtain ⟨i, y, rfl⟩ := hcover z
  let ω : (Δ[1] : SSet.{0}) _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 _)
  let d := (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
  have gen : ∀ w w' : X _⦋1⦌, w = w' →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.1.app (m := op ⦋1⦌)
        ((w, ω) : (X ⊗ (Δ[1] : SSet.{0})) _⦋1⦌))) →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.1.app (m := op ⦋1⦌)
        ((w', ω) : (X ⊗ (Δ[1] : SSet.{0})) _⦋1⦌))) := by
    rintro w _ rfl h
    exact h
  exact gen _ _ (NatTrans.naturality_apply (φ i) d y)
    ((isEquivalenceEdge_sectionPart_iff (F := (S.gridDiagram ρ).obj a)
      (fun _ ↦ S.isQuasicategory _) _).1 (h i) y)

variable {n : ℕ} (hgood : HasGoodEnRelativeTensorProducts (S.underlyingEn 1)) (hn : 1 ≤ n)
  {j : SegalGamma} {k : MultiSimplex n}

include hgood hn

/-- An algebra of algebras of a shape is composite when its restrictions along maps covering the
vertices are. -/
theorem isCompositeAlgebra_of_cover
    {s : NerveSection (nerveMap (Over.forget k).op) (((S.shapeAlgebras p).gridDiagram n).obj j)}
    (halg : s.PreservesCocartesian (inert n))
    (h : ∀ i, IsCompositeAlgebra
      (s.push (Functor.whiskerLeft (gridsAt n j) (S.shapeRestrict p (φ i))))) :
    IsCompositeAlgebra s := by
  have hgn := S.hasGoodEnRelativeTensorProducts_of_one hgood n
  refine (S.isCompositeAlgebra_iff_evalTransform hn hgn halg).2 fun z ↦ ?_
  obtain ⟨i, y, rfl⟩ := hcover z
  exact (congrArg IsCompositeAlgebra (S.push_shapeRestrict_evalTransform (φ i) y)).mp
    (S.isCompositeAlgebra_push_evalTransform hn hgn
      (fun e h he ↦ SSet.isEquivalenceEdge_mk'_app (halg e h he) _) (h i) y)

/-- An algebra of algebras of a shape is stably composite exactly when its restrictions along
maps covering the vertices are. -/
theorem isStablyComposite_iff_of_cover
    (s : NerveSection (nerveMap (Over.forget k).op) (((S.shapeAlgebras p).gridDiagram n).obj j)) :
    s.IsStablyComposite ↔ ∀ i,
      (s.push (Functor.whiskerLeft (gridsAt n j) (S.shapeRestrict p (φ i)))).IsStablyComposite := by
  refine ⟨fun h i ↦ S.isStablyComposite_push_shapeRestrict hgood hn (φ i) h, fun h ↦ ?_⟩
  have halg : s.PreservesCocartesian (inert n) := fun e hc he ↦
    (S.isEquivalenceEdge_iff_of_cover hcover _).2 fun i ↦ (h i).1 e hc he
  refine ⟨halg, fun _ g ↦ S.isCompositeAlgebra_of_cover hcover hgood hn ?_ fun i ↦ (h i).2 g⟩
  exact fun e _ he ↦ halg (e ⋙ (Over.map g).op) (isStronglyCocartesian_forget_op _ _) he

variable {b : SimplexCategory}

/-- A level of algebras of a shape is a composite one exactly when its restrictions along maps
covering the vertices are. -/
theorem isStablyCompositeLevel_iff_of_cover
    (s : NerveSection (levelProjection k b) (((S.shapeAlgebras p).gridDiagram n).obj j)) :
    IsStablyCompositeLevel s ↔ ∀ i, IsStablyCompositeLevel (s.push
      ((gridDiagramMap (S.shapeAlgebras p) (S.shapeAlgebras (φ i ≫ p))
        (S.shapeRestrict p (φ i)) n).app j)) :=
  ⟨fun h i l ↦ (S.isStablyComposite_iff_of_cover hcover hgood hn _).1 (h l) i,
    fun h l ↦ (S.isStablyComposite_iff_of_cover hcover hgood hn _).2 fun i ↦ h i l⟩

/-- A family of levels of algebras of a shape is one of composite levels exactly when its
restrictions along maps covering the vertices are. -/
theorem isFamily_iff_of_cover {P : SSet.{0}}
    (t : NerveSection (fst (nerve (Over k)ᵒᵖ ⊗ SSet.stdSimplex.obj b) P ≫ levelProjection k b)
      (((S.shapeAlgebras p).gridDiagram n).obj j)) :
    NerveSection.IsFamily IsStablyCompositeLevel t ↔ ∀ i,
      NerveSection.IsFamily IsStablyCompositeLevel (t.push
        ((gridDiagramMap (S.shapeAlgebras p) (S.shapeAlgebras (φ i ≫ p))
          (S.shapeRestrict p (φ i)) n).app j)) :=
  ⟨fun h i ↦ ⟨fun l ↦ (S.isStablyCompositeLevel_iff_of_cover hcover hgood hn _).1 (h.1 l) i,
      fun e he ↦ SSet.isEquivalenceEdge_mk'_app (h.2 e he) _⟩,
    fun h ↦ ⟨fun l ↦ (S.isStablyCompositeLevel_iff_of_cover hcover hgood hn _).2 fun i ↦ (h i).1 l,
      fun e he ↦ (S.isEquivalenceEdge_iff_of_cover hcover _).2 fun i ↦ (h i).2 e he⟩⟩

end SymmetricMonoidalQuasicategory

end Canon
