import Canon.Bridge.Proofs.InfinityCat.SpanDiagram.StrictDescent
import Canon.Bridge.Proofs.IntegralTransform.Surface.ChainCorrespondences
import Canon.Bridge.Proofs.IntegralTransform.Surface.DegenerateCells
import Canon.Lemmas.InfinityCat.GammaDiagonalTransformation
import Canon.Lemmas.InfinityCat.SpanDiagram.EquivalenceEntries
import Canon.Lemmas.InfinityCat.SpanDiagram.TupleSections
import Canon.Lemmas.InfinityCat.SymmetricMonoidalCoCartesianCriterion

/-!
# The descended map sends pushes to coCartesian edges and paths to invertible ones

Let the chains of simplices of the diagonal bordisms give correspondences of tuples of stacks over
`S` by their mapping stacks, and let a map out of these correspondences invert equivalences, send
pure projections and units out of the empty tuple to coCartesian edges and send the forward edge
of a product over `S` over a fold of two points to a coCartesian edge.  Then a map on the diagonal
bordisms that is, along first vertices, the composite sends pushes of degenerate elements to
coCartesian edges and paths of objects to invertible ones.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Theorem 4.7
and Section 6.

## Main results

* `DerivedGeometry.SurfaceTFT.sendsPushesToCoCartesian_descended`
* `DerivedGeometry.SurfaceTFT.sendsPathsToInvertible_descended`
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite HigherCat InfinityCat Bundle HigherBord
open IntegralTransform.Surface DerivedGeometry.Prestack
open MonoidalCategory CartesianMonoidalCategory
open CobordismGeneral.FirstVertex

noncomputable section

namespace DerivedGeometry.SurfaceTFT

variable {k : Type u} [CommRing k] {X S : Prestack k} (f : X ⟶ S)
  (hX : IsPerfectQC X) (hS : IsPerfectQC S)

variable (S) in
/-- The maps over `S` that are equivalences of prestacks. -/
def equivalencesOver : MorphismProperty (Over S) := fun A B φ =>
  IsEquivalenceOver A.left.obj.hom B.left.obj.hom φ.left.hom.left

/-- Identities are equivalences. -/
instance : (equivalencesOver S).ContainsIdentities :=
  ⟨fun A => by
    have : InnerFibration A.left.obj.hom :=
      leftFibrations.innerFibration A.left.property
    exact CatTransfer.isEquivalenceOver_refl A.left.obj.hom⟩

/-- A map to the base that is the projection is an equivalence when the projection is. -/
theorem equivalencesOver_of_eq_mk_id {A B : Over S} (hB : B = Over.mk (𝟙 S)) (φ : A ⟶ B)
    (h : IsEquivalenceOver A.left.obj.hom S.obj.hom A.hom.hom.left) : equivalencesOver S φ := by
  subst hB
  have e : φ.left = A.hom := (Category.comp_id _).symm.trans (Over.w φ)
  show IsEquivalenceOver A.left.obj.hom S.obj.hom φ.left.hom.left
  rw [e]
  exact h

/-- Two maps over `S` out of one stack show it as the product over `S` of their targets. -/
def IsProductOver {Q P P' : Over S} (φ : Q ⟶ P) (φ' : Q ⟶ P') : Prop :=
  IsEquivalenceOver Q.left.obj.hom (DerivedGeometry.Prestack.fibreProduct P.hom P'.hom).obj.hom
    (DerivedGeometry.Prestack.fibreProduct.lift φ.left φ'.left
      ((Over.w φ).trans (Over.w φ').symm)).hom.left

variable {T : Type} [TopologicalSpace T] {E : T → Type}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]

/-- **In a chain without cuts the maps between entries are equivalences** when the larger entry
has no other position over it at the last index of the smaller. -/
theorem equivalencesOver_elementsDiagram {n : SimplexCategoryᵒᵖ}
    (c : (nerve (diagonalBordisms.{u} E).Elements).obj n)
    (hc : HasEqualCuts ((cellTuple E (c.obj 0).2.2).1.1 0))
    {x y : SpanShape.{u + 1} n.unop.len} (h : x ≤ y) {i j}
    (hij : ((elementsDiagram f hX hS E c).map (homOfLE h)).index i = some j)
    (hu : ∀ γ, (elementsVertices E c).map (homOfLE h.2) γ = some j → γ = i) :
    equivalencesOver S (((elementsDiagram f hX hS E c).map (homOfLE h)).map i j hij).hom :=
  BordChain.isEquivalenceOver_chainStacks_map_of_hasEqualCuts f _
    (homOfLE (ChainEntry.ofShape_le h hij))
    (hasEqualCuts_cellChain _ hc (elementsOperators E c) _)
    (ChainEntry.sel_eq_preimage_of_unique (ChainEntry.ofShape_le h hij) hu)

/-- In a chain without cuts the backward legs are entrywise equivalences. -/
theorem equivalencesOver_elementsDiagram_of_last_eq {n : SimplexCategoryᵒᵖ}
    (c : (nerve (diagonalBordisms.{u} E).Elements).obj n)
    (hc : HasEqualCuts ((cellTuple E (c.obj 0).2.2).1.1 0))
    {x y : SpanShape.{u + 1} n.unop.len} (h : x ≤ y) (hl : x.last = y.last) {i j}
    (hij : ((elementsDiagram f hX hS E c).map (homOfLE h)).index i = some j) :
    equivalencesOver S (((elementsDiagram f hX hS E c).map (homOfLE h)).map i j hij).hom :=
  BordChain.isEquivalenceOver_chainStacks_map_of_hasEqualCuts f _
    (homOfLE (ChainEntry.ofShape_le h hij))
    (hasEqualCuts_cellChain _ hc (elementsOperators E c) _)
    (ChainEntry.sel_eq_preimage (ChainEntry.ofShape_le h hij) hl)

/-- The chain from an edge of the diagonal bordisms to its target. -/
abbrev targetChain (e : (diagonalBordisms.{u} E) _⦋1⦌) :
    (nerve (diagonalBordisms.{u} E).Elements).obj (op ⦋1⦌) :=
  ComposableArrows.mk₁ (SpanDescent.toTarget (Edge.mk' e))

/-- The pointed map of an edge of the diagonal bordisms. -/
abbrev edgeMap (e : (diagonalBordisms.{u} E) _⦋1⦌) : e.1.obj 0 ⟶ e.1.obj 1 :=
  e.1.map (homOfLE (Fin.zero_le (1 : Fin 2)))

/-- The entries of the span of an edge without cuts over an injective map are equivalences. -/
theorem equivalencesOver_targetChain (e : (diagonalBordisms.{u} E) _⦋1⦌)
    (he : HasEqualCuts ((cellTuple E e.2).1.1 0))
    (hf : ∀ γ γ' j, edgeMap e γ = some j → edgeMap e γ' = some j → γ = γ')
    {x y : SpanShape.{u + 1} 1} (h : x ≤ y) {i j}
    (hij : ((elementsDiagram f hX hS E (targetChain e)).map (homOfLE h)).index i = some j) :
    equivalencesOver S
      (((elementsDiagram f hX hS E (targetChain e)).map (homOfLE h)).map i j hij).hom := by
  by_cases hl : x.last = y.last
  · exact equivalencesOver_elementsDiagram_of_last_eq f hX hS _ he h hl hij
  refine equivalencesOver_elementsDiagram f hX hS _ he h hij fun γ hγ => ?_
  obtain ⟨xf, xl, hxl⟩ := x
  obtain ⟨yf, yl, hyl⟩ := y
  obtain ⟨rfl, rfl⟩ : xl = 0 ∧ yl = 1 :=
    (by decide : ∀ a b : Fin 2, a ≤ b → ¬a = b → a = 0 ∧ b = 1) xl yl h.2 hl
  exact hf γ i j hγ hij

/-- In a chain without cuts the maps out of an interval with two positions over it at its first
end are a product over `S`. -/
theorem isProductOver_tupleDiagram {m N : ℕ} {V : Fin (N + 1) ⥤ FinPtd.{u + 2}}
    (B : BordChain m V) (y : SpanShape.{u + 1} N) (hy : HasEqualCuts ((B.tuple y.first).1.1 0))
    (h : SpanShape.point y.first ≤ y) {i₁ i₂ : Fin (V.obj y.first).card}
    {j : Fin (V.obj y.last).card}
    (hi : i₁ ≠ i₂) (hall : ∀ i, i = i₁ ∨ i = i₂) (h₁ : V.map (homOfLE h.2) i₁ = some j)
    (h₂ : V.map (homOfLE h.2) i₂ = some j) :
    IsProductOver (((tupleDiagram (chainStacks f B)).map (homOfLE h)).map i₁ j h₁)
      (((tupleDiagram (chainStacks f B)).map (homOfLE h)).map i₂ j h₂) := by
  have hsel : (ChainEntry.ofShape (V := V) y j).sel = {i₁, i₂} := Set.ext fun β =>
    ⟨fun _ => hall β, fun e => e.elim (fun e => e ▸ h₁) fun e => Set.mem_singleton_iff.1 e ▸ h₂⟩
  exact B.isEquivalenceOver_chainStacks_lift_pair f (ChainEntry.ofShape y j) hy hi hsel
    (homOfLE (ChainEntry.ofShape_le h h₁)) (homOfLE (ChainEntry.ofShape_le h h₂))

/-- An entry with no position over it at the first end of its interval is the base. -/
theorem isEquivalenceOver_proj_tupleDiagram {m N : ℕ} {V : Fin (N + 1) ⥤ FinPtd.{u + 2}}
    (B : BordChain m V) (y : SpanShape.{u + 1} N) (h₀ : IsEmpty (Fin (V.obj y.first).card))
    (j : Fin (V.obj y.last).card) :
    IsEquivalenceOver (((tupleDiagram (chainStacks f B)).obj y).obj j).left.obj.hom S.obj.hom
      (((tupleDiagram (chainStacks f B)).obj y).obj j).hom.hom.left :=
  B.isEquivalenceOver_chainStacks_proj f (ChainEntry.ofShape y j)
    (Set.eq_empty_of_forall_notMem fun β _ => h₀.false β)

/-- The pointed maps in the span of an edge over an invertible map are invertible. -/
theorem isIso_elementsVertices_targetChain (e : (diagonalBordisms.{u} E) _⦋1⦌)
    (hf : IsIso (edgeMap e)) {a b : Fin 2} (φ : a ⟶ b) :
    IsIso ((elementsVertices E (targetChain e)).map φ) := by
  fin_cases a <;> fin_cases b
  · have : IsIso φ := ⟨φ, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    exact Functor.map_isIso _ φ
  · exact hf
  · exact absurd (leOfHom φ) (by decide)
  · have : IsIso φ := ⟨φ, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    exact Functor.map_isIso _ φ

/-! ### The descended map -/

section Descended

variable {F : PointedTuple (PerfectOver S) ⥤ SSet.{u + 1}}
  (hchains : ∀ (n : SimplexCategoryᵒᵖ) (c : (nerve (diagonalBordisms.{u} E).Elements).obj n),
    SpanShape.IsAdmissible F (elementsDiagram f hX hS E c))
  {M : SSet.{u + 2}} (Φ : spanDiagramsOver F PointedTuple.toFinPtd ⟶ M)
  (hinv : ∀ e : (spanDiagramsOver F PointedTuple.toFinPtd) _⦋1⦌,
    (∀ {x y : SpanShape.{u + 1} 1} (h : x ≤ y),
      IsIso (PointedTuple.toFinPtd.map (e.1.1.1.map (homOfLE h)))) →
    spanDiagramsOver.HasEntriesIn ((equivalencesOver S).inverseImage (isPerfectOver S).ι) e →
      M.IsInvertibleEdge (Φ.app _ e))

include hinv in
/-- The span of an edge without cuts over an invertible map is inverted. -/
theorem isInvertibleEdge_targetChain (e : (diagonalBordisms.{u} E) _⦋1⦌)
    (he : HasEqualCuts ((cellTuple E e.2).1.1 0)) (hf : IsIso (edgeMap e)) :
    M.IsInvertibleEdge
      (Φ.app _ ((chainCorrespondences f hX hS E F hchains).app _ (targetChain e))) := by
  refine hinv _ (fun h => isIso_elementsVertices_targetChain e hf (homOfLE h.2))
    fun h i j hij => equivalencesOver_targetChain f hX hS e he (fun γ γ' j h₁ h₂ => ?_) h hij
  obtain ⟨g, hg, -⟩ := hf
  have e₁ := congrFun hg γ
  have e₂ := congrFun hg γ'
  change (edgeMap e γ).bind g = some γ at e₁
  change (edgeMap e γ').bind g = some γ' at e₂
  rw [h₁] at e₁
  rw [h₂] at e₂
  exact Option.some.inj (e₁.symm.trans e₂)

variable {q : M ⟶ nerve FinPtd.{u + 2}} {H : diagonalBordisms.{u} E ⟶ M}
  {η : nerve (diagonalBordisms.{u} E).Elements ⊗ Δ[1] ⟶ M}
  (η₀ : ι₀ ≫ η = firstVertex _ ≫ H) (η₁ : ι₁ ≫ η = chainCorrespondences f hX hS E F hchains ≫ Φ)
  (hη : IsInvertibleTransformation η)

include hinv η₀ η₁ hη in
/-- **Paths of objects go to invertible edges.** -/
theorem sendsPathsToInvertible_descended [Quasicategory M] :
    gammaDiagonal.SendsPathsToInvertible (bordisms.{u} E) H := fun a y =>
  SpanDescent.isInvertibleEdge_descended η₀ η₁ hη (Edge.mk' _)
    (isInvertibleEdge_targetChain f hX hS hchains Φ hinv
      ⟨NFin.σ 0 a, (diagonalVertical _).app (op ⦋1⦌) y⟩ ((hasEqualCuts_zero _).reindex _)
      (@Functor.map_isIso _ _ _ _ _ _ (a : ComposableArrows FinPtd.{u + 2} 0) _
        ⟨homOfLE (Fin.zero_le _), Subsingleton.elim _ _, Subsingleton.elim _ _⟩))

variable (hadm : ∀ (n : ℕ) (G : Fin (n + 1) ⥤ PointedTuple (PerfectOver S)),
    SpanShape.IsAdmissible F (SpanShape.lastFunctor.{u + 1} n ⋙ G))
  {one : PerfectOver S} (hone : IsTerminal one) (hbase : one.obj = Over.mk (𝟙 S))
  (hpure : ∀ {Y Z : PointedTuple (PerfectOver S)} (g : Y ⟶ Z),
    FinPtd.IsInert (PointedTuple.toFinPtd.map g) →
      (∀ i j (h : g.index i = some j), IsIso (g.map i j h)) →
        IsCoCartesianEdge q (Φ.app _
          (spanDiagramsOver.forward hadm (n := ⦋1⦌) (ComposableArrows.mk₁ g))))
  (hunit : ∀ {Y : PointedTuple (PerfectOver S)} {m : FinPtd.{u + 2}}
    [IsEmpty (Fin Y.index.card)] (g : Y ⟶ (PointedTuple.units hone).obj m), m.card = 1 →
      IsCoCartesianEdge q (Φ.app _
        (spanDiagramsOver.forward hadm (n := ⦋1⦌) (ComposableArrows.mk₁ g))))
  (hfold : ∀ {Y Z : PointedTuple (PerfectOver S)} (g : Y ⟶ Z) (i₁ i₂ : Fin Y.index.card)
    (j : Fin Z.index.card) (h₁ : g.index i₁ = some j) (h₂ : g.index i₂ = some j),
      i₁ ≠ i₂ → (∀ i, i = i₁ ∨ i = i₂) → (∀ j', j' = j) →
      IsProductOver (g.map i₁ j h₁).hom (g.map i₂ j h₂).hom →
        IsCoCartesianEdge q (Φ.app _
          (spanDiagramsOver.forward hadm (n := ⦋1⦌) (ComposableArrows.mk₁ g))))

include hinv η₀ η₁ hη hpure hbase hunit hfold in
/-- **Pushes of degenerate elements go to coCartesian edges**, when the map out of the
correspondences is as stated. -/
theorem sendsPushesToCoCartesian_descended (hq : IsSymmetricMonoidal (show M ⟶ NFin.{u + 2} from q))
    (hH : H ≫ q = diagonalBordisms.base.{u} E) :
    gammaDiagonal.SendsPushesToCoCartesian (bordisms.{u} E) q H := by
  have hi : InnerFibration q := hq.isCoCartesianFibration.1
  have := quasicategory_of_innerFibration q
  let W := (equivalencesOver S).inverseImage (isPerfectOver S).ι
  let leg := (SpanShape.initialFunctor.{u + 1} 1).map (homOfLE (Fin.zero_le (1 : Fin 2)))
  have edge : ∀ e : (diagonalBordisms.{u} E) _⦋1⦌, HasEqualCuts ((cellTuple E e.2).1.1 0) →
      IsCoCartesianEdge q (Φ.app _ (spanDiagramsOver.forward hadm (n := ⦋1⦌)
        (ComposableArrows.mk₁ ((elementsDiagram f hX hS E (targetChain e)).map leg)))) →
      IsCoCartesianEdge q (H.app _ e) := fun e he hfwd =>
    SpanDescent.isCoCartesianEdge_descended hi η₀ η₁ hη (Edge.mk' e)
      (spanDiagramsOver.isCoCartesianEdge_of_forward (W := W) Φ hinv hadm hi
        ((chainCorrespondences f hX hS E F hchains).app _ (targetChain e))
        (fun h hl i j hij =>
          equivalencesOver_elementsDiagram_of_last_eq f hX hS (targetChain e) he h hl hij) hfwd)
  have cuts : ∀ {a : FinPtd.{u + 2}} (z : ((gammaDiagonalDiagram (bordisms.{u} E)).obj a) _⦋0⦌),
      HasEqualCuts ((cellTuple E (((gammaDiagonalDiagram (bordisms.{u} E)).obj a).σ 0 z)).1.1 0) :=
    fun z => hasEqualCuts_cellTuple (SimplexCategory.σ 0).op z
  let tgt := (SpanShape.initialFunctor.{u + 1} 1).obj 1
  refine gammaDiagonal.sendsPushesToCoCartesian_of_folds hq hH (fun {a b} g hg z => ?_)
    (fun z => ?_) (fun z => ?_)
  · let e : (diagonalBordisms.{u} E) _⦋1⦌ :=
      ⟨ComposableArrows.mk₁ g, ((gammaDiagonalDiagram (bordisms.{u} E)).obj a).σ 0 z⟩
    exact edge e (cuts z) (spanDiagramsOver.isCoCartesianEdge_forward_of_isInert (W := W) Φ hinv
      hadm hi hpure _ hg fun i j hij => equivalencesOver_targetChain f hX hS e (cuts z)
        (fun γ γ' j' h h' => (hg j').unique h h') leg.le hij)
  · let e : (diagonalBordisms.{u} E) _⦋1⦌ :=
      ⟨ComposableArrows.mk₁ (FinPtd.fold 0),
        ((gammaDiagonalDiagram (bordisms.{u} E)).obj (FinPtd.of 0)).σ 0 z⟩
    refine edge e (cuts z) ?_
    exact @spanDiagramsOver.isCoCartesianEdge_forward_of_isEmpty _ _ _ _ _ Φ W hinv hadm hi _ one
      hone _ _ _ Fin.isEmpty
      (fun j => equivalencesOver_of_eq_mk_id hbase _ (isEquivalenceOver_proj_tupleDiagram f
        (cellChain ((targetChain e).obj 0).2 (elementsOperators E (targetChain e))) tgt
        Fin.isEmpty j))
      fun g' => @hunit _ _ Fin.isEmpty g' rfl
  · let e : (diagonalBordisms.{u} E) _⦋1⦌ :=
      ⟨ComposableArrows.mk₁ (FinPtd.fold 2),
        ((gammaDiagonalDiagram (bordisms.{u} E)).obj (FinPtd.of 2)).σ 0 z⟩
    refine edge e (cuts z) ?_
    have h01 : (0 : Fin 2) ≠ 1 := Fin.zero_ne_one
    have hall : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    exact hfold _ (0 : Fin 2) (1 : Fin 2) (0 : Fin 1) rfl rfl h01 hall
      (fun j' => Subsingleton.elim (α := Fin 1) _ _)
      (isProductOver_tupleDiagram f
        (cellChain ((targetChain e).obj 0).2 (elementsOperators E (targetChain e))) tgt
        (hasEqualCuts_cellChain _ (cuts z) _ _) leg.le h01 hall rfl rfl)

end Descended

end DerivedGeometry.SurfaceTFT
