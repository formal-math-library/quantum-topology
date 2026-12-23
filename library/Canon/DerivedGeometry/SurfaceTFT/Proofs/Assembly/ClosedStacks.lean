import Canon.Bridge.Proofs.IntegralTransform.Surface.ValueStacks
import Canon.Lemmas.Bordism.Higher.ClosedMorphismFaces

/-!
# The stacks of the value cell of a closed morphism

For a closed morphism the chain from its value cell to a vertex has `S` at the intervals whose
piece lies at one cut, in particular everywhere if the vertex is the first one, and everywhere if
the manifold is empty; the morphism of
the unit under it is closed with empty manifold and has the same ends.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 6.

## Main definitions and results

* `FieldTheoryResults.SurfaceTFT.closedChain`, `FieldTheoryResults.SurfaceTFT.isEquivalenceOver_closedChain`
* `FieldTheoryResults.SurfaceTFT.unitMorphism`, `FieldTheoryResults.SurfaceTFT.isClosedMorphism_unitMorphism`
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat Bundle HigherBord IntegralTransform.Surface
open CobordismGeneral.FirstVertex Set DerivedGeometry DerivedGeometry.Prestack
open DerivedGeometry.SurfaceTFT

noncomputable section

namespace FieldTheoryResults.SurfaceTFT

/-- The vertices of the simplex of the diagonal on a vertex are the vertex pulled back. -/
theorem map_diagonalOfVertex {X : HigherCat.NUpleSimplicialSpace.{u} 1}
    {K : (Fin 1 → SimplexCategory)ᵒᵖ} (p : (X.obj K) _⦋0⦌) (θ : ⦋0⦌ ⟶ K.unop 0) :
    (diagonal.obj X).map θ.op (diagonalOfVertex p) =
      (X.map (indexHom θ).op).app (op ⦋0⦌) p := by
  let t : (fun _ => ⦋0⦌ : Fin 1 → SimplexCategory) ⟶ fun _ => K.unop 0 := fun _ => θ
  have h : (diagonal.obj X).map θ.op (diagonalOfVertex p) =
      (X.obj (op fun _ => ⦋0⦌)).map θ.op ((X.map t.op).app (op (K.unop 0))
        ((X.map (indexHom (𝟙 (K.unop 0))).op).app (op (K.unop 0))
          ((X.obj K).map ((K.unop 0).const ⦋0⦌ 0).op p))) := rfl
  rw [h, ← NatTrans.comp_app_apply, ← X.map_comp,
    ← NatTrans.naturality_apply]
  rw [← Functor.map_comp_apply, ← op_comp, ← op_comp,
    Subsingleton.elim (θ ≫ (K.unop 0).const ⦋0⦌ 0) (𝟙 _), op_id, Functor.map_id_apply]
  rw [← indexHom_comp, Category.comp_id]

variable {T : Type} [TopologicalSpace T] (E : T → Type)
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]

/-- The value cell of a morphism. -/
abbrev morphismCell (p : PBordStrGamma.Morphism (1 + 1) (EuclideanSpace ℝ (Fin 2)) E) :
    (diagonalBordisms.{u} E).obj (op ⦋1⦌) :=
  valueCell E (K := op (HigherCat.NUpleSimplicialSpace.loopIndex 1
    (HigherCat.zeroIndex 0))) (ULift.up.{u + 2} p)

/-- The chain from the value cell of a morphism to one of its vertices. -/
abbrev closedChain (p : PBordStrGamma.Morphism (1 + 1) (EuclideanSpace ℝ (Fin 2)) E)
    (θ : ⦋0⦌ ⟶ ⦋1⦌) : (nerve (diagonalBordisms.{u} E).Elements).obj (op ⦋1⦌) :=
  ComposableArrows.mk₁ (CategoryOfElements.homMk (F := diagonalBordisms.{u} E)
    ⟨op ⦋1⦌, morphismCell E p⟩
    ⟨op ⦋0⦌, (diagonalBordisms.{u} E).map θ.op (morphismCell E p)⟩ θ.op rfl)

variable {k : Type u} [CommRing k] {X S : Prestack k} (f : X ⟶ S) (hX : IsPerfectQC X)
  (hS : IsPerfectQC S) {E}

/-- **At one cut, or with empty manifold, a closed morphism has the stack `S`.** -/
theorem isEquivalenceOver_closedChain
    {p : PBordStrGamma.Morphism (1 + 1) (EuclideanSpace ℝ (Fin 2)) E}
    (hp : PBordStrGamma.IsClosedMorphism p) (θ : ⦋0⦌ ⟶ ⦋1⦌) (z : SpanShape.{u + 1} 1)
    (hz : (z.first = z.last ∨ θ.toOrderHom 0 = 0) ∨
      ∀ y, y ∉ GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (p.1.2 0))
    (r : Fin ((elementsDiagram f hX hS E (closedChain E p θ)).obj z).index.card) :
    IsEquivalenceOver
      ((((elementsDiagram f hX hS E (closedChain E p θ)).obj z).obj r).obj).left.obj.hom
      S.obj.hom
      ((((elementsDiagram f hX hS E (closedChain E p θ)).obj z).obj r).obj).hom.hom.left := by
  have := animatedAlgebras.quasicategory k
  let c := closedChain.{u} E p θ
  let e := ChainEntry.ofShape (V := elementsVertices E c) z r
  have hempty : ∀ y, y ∉ (cellChain (c.obj 0).2 (elementsOperators E c)).subset e := by
    intro y hy
    replace hy := (mem_subset_valueChain (ULift.up p) (elementsOperators E c) e y).1 hy
    let q := StableStrTuple.forget p
    let iθ : Fin ((HigherCat.NUpleSimplicialSpace.loopIndex 1
        (HigherCat.zeroIndex 0) 0).len + 1) :=
      ((elementsOperators E c).app e.first).unop.toOrderHom 0
    obtain ⟨w, hw⟩ : ∃ w : TotalInf 1 0, w = TotalInf.map (fun _ => (0 : Fin (0 + 1))) y :=
      ⟨_, rfl⟩
    rcases hz with hz | hz
    swap
    · obtain ⟨hy₁, -⟩ := hy
      obtain ⟨β, -, hβ⟩ := mem_iUnion₂.1 hy₁
      rw [Subsingleton.elim (α := Fin 1) β 0] at hβ
      exact hz _ hβ
    have hψ : ((elementsOperators E c).app e.first).unop.toOrderHom 0 =
        ((elementsOperators E c).app e.last).unop.toOrderHom 0 := by
      rcases hz with h | h
      · have : ∀ i j : Fin (1 + 1), i = j → ((elementsOperators E c).app i).unop.toOrderHom 0 =
            ((elementsOperators E c).app j).unop.toOrderHom 0 := by
          rintro i _ rfl
          rfl
        exact this _ _ h
      · have : ∀ i : Fin (1 + 1),
            (((elementsOperators E c).app i).unop.toOrderHom 0 : ℕ) = 0 := by
          intro i
          fin_cases i
          · change ((c.map (homOfLE (le_refl (0 : Fin 2)))).1.unop.toOrderHom 0 : ℕ) = 0
            rw [show c.map (homOfLE (le_refl (0 : Fin 2))) = 𝟙 _ from c.map_id 0]
            rfl
          · exact congrArg Fin.val h
        exact Fin.ext ((this _).trans (this _).symm)
    have hq : w ∈ piece q univ iθ iθ := by
      subst hw
      exact Eq.mp (congrArg (fun j => _ ∈ piece q univ iθ j) hψ.symm) hy
    obtain ⟨hy₁, hy₂, hy₃⟩ := hq
    obtain ⟨β, -, hβ⟩ := mem_iUnion₂.1 hy₁
    rw [Subsingleton.elim (α := Fin 1) β 0] at hβ
    obtain ⟨hb, ha⟩ := hp w hβ
    rw [Subsingleton.elim w.2.2 (ExtSimplex.vertex 0)] at hy₂ hy₃
    have h2 : ∀ i : Fin 2, i = 0 ∨ i = Fin.last 1 := by decide
    rcases h2 iθ with h | h
    · rw [h] at hy₃
      exact lt_asymm hb hy₃
    · rw [h] at hy₂
      exact lt_asymm ha hy₂
  refine isEquivalenceOver_of_isWeakEquivalence_fibres (mappingStackOver _ f).property S.property
    _ fun s => isWeakEquivalence_proj_fibre_of_isEmpty f s fun n => ⟨fun σ => ?_⟩
  obtain ⟨y, hy⟩ := (TopCat.of ↥((cellChain (c.obj 0).2 (elementsOperators E c)).subset e))
    |>.toSSetObjEquiv n σ.down (Classical.arbitrary _)
  exact hempty y hy

variable (E)

/-- A value cell lies over one point. -/
theorem base_morphismCell (p : PBordStrGamma.Morphism (1 + 1) (EuclideanSpace ℝ (Fin 2)) E) :
    (diagonalBordisms.base.{u} E).app _ (morphismCell E p) = NFin.{u + 2}.σ 0 (NFin.pt 1) :=
  rfl

/-- The morphism of the unit under a morphism. -/
abbrev unitMorphism (p : PBordStrGamma.Morphism (1 + 1) (EuclideanSpace ℝ (Fin 2)) E) :
    PBordStrGamma.Morphism (1 + 1) (EuclideanSpace ℝ (Fin 2)) E :=
  (((PBordStrGamma (EuclideanSpace ℝ (Fin 2)) E (1 + 1) (0 + 1)).map
      (HigherCat.SegalGamma.unitHom (1 : ℕ))).app
    (op (HigherCat.NUpleSimplicialSpace.loopIndex 1 (HigherCat.zeroIndex 0)))).app (op ⦋0⦌)
    (HigherCat.closedCells.unitCell (PBordStrGamma (EuclideanSpace ℝ (Fin 2)) E (1 + 1) (0 + 1))
      (HigherCat.NUpleSimplicialSpace.loopIndex 1 (HigherCat.zeroIndex 0)) p)

variable {E}

/-- The manifold of the morphism of the unit is empty. -/
theorem isEmpty_unitMorphism (p : PBordStrGamma.Morphism (1 + 1) (EuclideanSpace ℝ (Fin 2)) E)
    (y : TotalInf 1 0) :
    y ∉ GraphInf.support (EuclideanSpace ℝ (Fin 2)) E ((unitMorphism E p).1.2 0) := by
  rintro ⟨z, hz, -⟩
  obtain ⟨β, -, -⟩ := mem_iUnion₂.1 hz
  exact β.elim0

/-- It is closed. -/
theorem isClosedMorphism_unitMorphism
    (p : PBordStrGamma.Morphism (1 + 1) (EuclideanSpace ℝ (Fin 2)) E) :
    PBordStrGamma.IsClosedMorphism (unitMorphism E p) :=
  fun y hy => absurd hy (isEmpty_unitMorphism p y)

/-- The value cells of a closed morphism and of the morphism of the unit under it have the same
vertices. -/
theorem morphismCell_δ {p : PBordStrGamma.Morphism (1 + 1) (EuclideanSpace ℝ (Fin 2)) E}
    (hp : PBordStrGamma.IsClosedMorphism p) (i : Fin 2) :
    (diagonalBordisms.{u} E).δ i (morphismCell E (unitMorphism E p)) =
      (diagonalBordisms.{u} E).δ i (morphismCell E p) := by
  let K := op (HigherCat.NUpleSimplicialSpace.loopIndex 1 (HigherCat.zeroIndex 0))
  let x : PBordStrGamma.Morphism (1 + 1) (EuclideanSpace ℝ (Fin 2)) E →
      (diagonal.obj ((bordisms.{u} E).obj (1 : ℕ))).obj (op ⦋1⦌) := fun q =>
    diagonalOfVertex (K := K) (ULift.up q)
  suffices h : (diagonal.obj ((bordisms.{u} E).obj (1 : ℕ))).δ i (x (unitMorphism E p)) =
      (diagonal.obj ((bordisms.{u} E).obj (1 : ℕ))).δ i (x p) from
    (SSet.δ_naturality_apply (gammaDiagonal.ofUnderlying (bordisms.{u} E)) i
      (x (unitMorphism E p))).symm.trans ((congrArg _ h).trans
        (SSet.δ_naturality_apply (gammaDiagonal.ofUnderlying (bordisms.{u} E)) i (x p)))
  have e : (((bordisms.{u} E).map (HigherCat.SegalGamma.unitHom (1 : ℕ))).app K).app (op ⦋0⦌)
      (HigherCat.closedCells.unitCell (bordisms.{u} E)
        (HigherCat.NUpleSimplicialSpace.loopIndex 1 (HigherCat.zeroIndex 0)) (ULift.up p)) =
      ULift.up (unitMorphism E p) := rfl
  let φ : (fun _ => ⦋0⦌ : Fin 1 → SimplexCategory) ⟶ K.unop := indexHom (SimplexCategory.δ i)
  have h := (PBordStrGamma.IsClosedMorphism.hasUnitFaces_liftGamma.{u + 2} hp)
    (fun _ => ⦋0⦌) φ 0 Nat.zero_lt_one fun a b => congrArg _ (Subsingleton.elim (α := Fin 1) a b)
  have h' : (((bordisms.{u} E).obj (1 : ℕ)).map φ.op).app (op ⦋0⦌)
        (ULift.up (unitMorphism E p)) =
      (((bordisms.{u} E).obj (1 : ℕ)).map φ.op).app (op ⦋0⦌) (ULift.up p) :=
    (congrArg ((((bordisms.{u} E).obj (1 : ℕ)).map φ.op).app (op ⦋0⦌)) e.symm).trans h.symm
  have hu := map_diagonalOfVertex (X := (bordisms.{u} E).obj (1 : ℕ)) (K := K)
    (ULift.up (unitMorphism E p)) (SimplexCategory.δ i)
  have hv := map_diagonalOfVertex (X := (bordisms.{u} E).obj (1 : ℕ)) (K := K)
    (ULift.up p) (SimplexCategory.δ i)
  exact hu.trans (h'.trans hv.symm)

end FieldTheoryResults.SurfaceTFT
