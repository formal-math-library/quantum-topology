import Canon.Bridge.Proofs.InfinityCat.SpanDiagram.InvertedEdges
import Canon.Bridge.Proofs.IntegralTransform.Surface.ChainCorrespondences
import Canon.Lemmas.IntegralTransform.Surface.Proofs.ChainEdges

/-!
# Edges that fix first vertices give invertible correspondences

An operator between simplices of the diagonal bordisms that fixes first vertices keeps the pointed
sets and goes to equivalences of mapping stacks.  So if a functor on tuples of stacks sends
equivalences over the base to equivalences, the correspondence of such an edge is inverted in the
operad of presentable infinity-categories and in the modules over the units.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 6.

## Main results

* `DerivedGeometry.SurfaceTFT.isEquivalence_chainEntries`: the entries of such correspondences.
* `DerivedGeometry.SurfaceTFT.isInvertibleEdge_chainCorrespondences_lift`: the lift inverts them.
* `DerivedGeometry.SurfaceTFT.isInvertibleEdge_chainCorrespondences_toModules`: so does the map
  to modules.
-/

universe w u

open CategoryTheory Simplicial Opposite InfinityCat Bundle HigherBord IntegralTransform.Surface
open DerivedGeometry.Prestack
open SSet CobordismGeneral.FirstVertex CobordismGeneral.Localisation InfinityCat.SpanDescent

noncomputable section

namespace DerivedGeometry.SurfaceTFT

variable {k : Type u} [CommRing k] {X S : Prestack k} (f : X ⟶ S)
  (hX : IsPerfectQC X) (hS : IsPerfectQC S)
  {T : Type} [TopologicalSpace T] (E : T → Type)
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  (F : PointedTuple (PerfectOver S) ⥤ SSet.{u + 1})
  (hFe : ∀ {Y Y' : PerfectOver S} (g : Y ⟶ Y'),
    InfinityCat.IsEquivalenceOver Y.obj.left.obj.hom Y'.obj.left.obj.hom g.hom.left.hom.left →
      IsEquivalence (F.map ((PointedTuple.constant (C := PerfectOver S) 1).map g.op)))
  (hadm : ∀ (n : SimplexCategoryᵒᵖ) (c : (nerve (diagonalBordisms.{u} E).Elements).obj n),
    SpanShape.IsAdmissible F (elementsDiagram f hX hS E c))

/-- An edge that fixes first vertices keeps the pointed sets. -/
theorem isInvertibleEdge_firstVertexPositions {e : (nerve (diagonalBordisms.{u} E).Elements) _⦋1⦌}
    (he : FixesFirst _ e) :
    NFin.{u + 2}.IsInvertibleEdge ((firstVertexPositions E).app _ e) := by
  obtain ⟨x, hx⟩ := firstVertex_app_of_fixesFirst he
  change NFin.{u + 2}.IsInvertibleEdge
    ((diagonalBordisms.base.{u} E).app _ ((CobordismGeneral.FirstVertex.firstVertex _).app _ e))
  rw [hx, SSet.σ_naturality_apply]
  exact (isInvertibleEdge_iff_edge _).1 (isInvertibleEdge_id _)

/-- All operators of a chain of one edge that fixes first vertices fix them. -/
theorem operator_zero_of_fixesFirst {e : (nerve (diagonalBordisms.{u} E).Elements) _⦋1⦌}
    (he : FixesFirst _ e) {i j : Fin 2} (h : i ≤ j) :
    ((cellChain (e.obj 0).2 (elementsOperators E e)).operator h).toOrderHom 0 = 0 := by
  show (e.map (homOfLE h)).1.unop.toOrderHom 0 = 0
  fin_cases i <;> fin_cases j
  · rw [show homOfLE h = 𝟙 _ from rfl, e.map_id]
    rfl
  · exact he
  · exact absurd h (by decide)
  · rw [show homOfLE h = 𝟙 _ from rfl, e.map_id]
    rfl

include hFe

/-- **The entries of the correspondence of an edge that fixes first vertices act by
equivalences.** -/
theorem isEquivalence_chainEntries {e : (nerve (diagonalBordisms.{u} E).Elements) _⦋1⦌}
    (he : FixesFirst _ e) {a b : SpanShape.{u + 1} 1} (h : a ≤ b) (i j)
    (hij : ((elementsDiagram f hX hS E e).map (homOfLE h)).index i = some j) :
    IsEquivalence (F.map ((PointedTuple.constant (C := PerfectOver S) 1).map
      (((elementsDiagram f hX hS E e).map (homOfLE h)).map i j hij).op)) := by
  let C := cellChain (e.obj 0).2 (elementsOperators E e)
  let V := elementsVertices E e
  have hV : ∀ {p q : Fin 2} (φ : p ⟶ q), IsIso (V.map φ) := by
    intro p q φ
    fin_cases p <;> fin_cases q
    · rw [show φ = 𝟙 _ from Subsingleton.elim _ _, V.map_id]
      infer_instance
    · exact NFin.isIso_hom_of_isInvertibleEdge (isInvertibleEdge_firstVertexPositions E he)
    · exact absurd (leOfHom φ) (by decide)
    · rw [show φ = 𝟙 _ from Subsingleton.elim _ _, V.map_id]
      infer_instance
  let x : ChainEntry V := ChainEntry.ofShape a i
  let y : ChainEntry V := ChainEntry.ofShape b j
  let φ : x ⟶ y := homOfLE (ChainEntry.ofShape_le (V := V) h hij)
  refine hFe _ (C.isEquivalenceOver_chainStacks_map f φ (operator_zero_of_fixesFirst E he _)
    ((operator_zero_of_fixesFirst E he _).trans (operator_zero_of_fixesFirst E he _).symm) ?_)
  ext β
  have hβ : ∀ {l : Fin 2} (p : y.first ≤ x.first) (q : x.first ≤ l),
      V.map (homOfLE (p.trans q)) β = (V.map (homOfLE p) β).bind (V.map (homOfLE q)) :=
    fun p q => congrFun (V.map_comp (homOfLE p) (homOfLE q)) β
  have hy : V.map (homOfLE y.le) β =
      (V.map (homOfLE (h.1.trans x.le)) β).bind (V.map (homOfLE h.2)) :=
    congrFun (V.map_comp (homOfLE (h.1.trans x.le)) (homOfLE h.2)) β
  constructor
  · intro (hsel : V.map (homOfLE y.le) β = some y.entry)
    rw [hy] at hsel
    obtain ⟨c, hc, hcy⟩ := Option.bind_eq_some_iff.1 hsel
    have := hV (homOfLE h.2)
    have hcx : c = x.entry :=
      (FinPtd.isInert_of_isIso (V.map (homOfLE h.2)) j).unique hcy hij
    rw [hβ h.1 x.le, hcx] at hc
    obtain ⟨γ, hγ, hγx⟩ := Option.bind_eq_some_iff.1 hc
    exact ⟨γ, hγx, hγ⟩
  · rintro ⟨γ, (hγx : V.map (homOfLE x.le) γ = some x.entry), hγ⟩
    show V.map (homOfLE y.le) β = some y.entry
    rw [hy, hβ h.1 x.le, hγ, Option.bind_some, hγx, Option.bind_some]
    exact hij

variable (hF : ∀ Y, Quasicategory (F.obj Y)) {V : PerfectOver S → PresentableObj.{w, u + 1}}
  {ev : ∀ Y : PerfectOver S, F.obj ((PointedTuple.constant 1).obj (op Y)) ⟶ (V Y).carrier}
  (hev : ∀ Y, IsEquivalence (ev Y))
  (hψ : ∀ Y : PointedTuple (PerfectOver S),
    IsEquivalence (piSSetLift fun i => F.map (Y.inert i) ≫ ev (Y.obj i)))
  {Φ₀ : spanDiagramsOver F PointedTuple.toFinPtd ⟶ CatInfty.{u + 1}}
  (hΦ₀ : NatEquiv (CobordismGeneral.FirstVertex.firstVertex _ ≫ Φ₀)
    (diagram (spanDiagramsOver.sectionsFunctor F PointedTuple.toFinPtd)
      fun _ => spanDiagrams.quasicategory_sectionsFunctor hF _))
  {Φ : spanDiagramsOver F PointedTuple.toFinPtd ⟶ PrLTensor.{w, u + 1}}
  (hΦ : Φ ≫ PrLTensor.proj = (spanDiagramsOver.proj F PointedTuple.toFinPtd :
    spanDiagramsOver F PointedTuple.toFinPtd ⟶ NFin.{u + 2}))
  (hΦF : AreNaturallyEquivalent (Φ ≫ PrLTensor.inclusion ≫ CatInftyTimes.product) Φ₀)

include hev hψ hΦ₀ hΦ hΦF

/-- **The lift to the operad inverts the edges that fix first vertices.** -/
theorem isInvertibleEdge_chainCorrespondences_lift
    (e : (nerve (diagonalBordisms.{u} E).Elements) _⦋1⦌) (he : FixesFirst _ e) :
    PrLTensor.{w, u + 1}.IsInvertibleEdge ((chainCorrespondences f hX hS E F hadm ≫ Φ).app _ e) :=
  spanDiagramsOver.isInvertibleEdge_lift hF hev hψ hΦ₀ hΦ hΦF
    ((chainCorrespondences f hX hS E F hadm).app _ e) (isInvertibleEdge_firstVertexPositions E he)
    (isEquivalence_chainEntries f hX hS E F hFe he)

variable {one : PerfectOver S} (hone : Limits.IsTerminal one)
  (hunits : ∀ (n : ℕ) (a : ComposableArrows FinPtd.{u + 2} n),
    SpanShape.IsAdmissible F (SpanShape.lastFunctor.{u + 1} n ⋙ a ⋙ PointedTuple.units hone))
  (hpush : ∀ n (z : (spanDiagramsOver.Pairs F).obj n),
    SpanShape.IsAdmissible F (spanDiagramsOver.pushDiagram hone z))
  (hinert : ∀ (x : (spanDiagramsOver F PointedTuple.toFinPtd) _⦋0⦌)
    (p : (spanDiagramsOver.Pairs F) _⦋1⦌),
    p.1.1 = (spanDiagramsOver F PointedTuple.toFinPtd).σ 0 x →
      NFin.IsInertEdge (semiInertArrows.target.app _ p.1.2) →
        IsCoCartesianEdge PrLTensor.proj.{w, u + 1}
          (Φ.app _ ((spanDiagramsOver.push hone hpush).app _ p)))
  (hsec : IsOperadMap (𝟙 NFin.{u + 2}) PrLTensor.proj.{w, u + 1}
    (spanDiagramsOver.units hone hunits ≫ Φ))

/-- **The map to modules over the units inverts the edges that fix first vertices.** -/
theorem isInvertibleEdge_chainCorrespondences_toModules
    (e : (nerve (diagonalBordisms.{u} E).Elements) _⦋1⦌) (he : FixesFirst _ e) :
    (commutativeModulesOver PrLTensor.proj.{w, u + 1} (algebraOfOperadMap hsec) :
      SSet.{u + 2}).IsInvertibleEdge ((chainCorrespondences f hX hS E F hadm ≫
        spanDiagramsOver.toModules hone hunits hpush Φ hΦ hinert hsec).app _ e) :=
  spanDiagramsOver.isInvertibleEdge_toModules hF hev hψ hΦ₀ hΦ hΦF hone hunits hpush hinert hsec
    ((chainCorrespondences f hX hS E F hadm).app _ e) (isInvertibleEdge_firstVertexPositions E he)
    (isEquivalence_chainEntries f hX hS E F hFe he)

end DerivedGeometry.SurfaceTFT

end
