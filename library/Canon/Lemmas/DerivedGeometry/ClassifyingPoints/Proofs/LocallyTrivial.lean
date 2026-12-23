import Canon.DerivedGeometry.ClassifyingStack
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Proofs.ProductCoverings
import Canon.Lemmas.DerivedGeometry.EtaleLift.CoverBaseChange
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.InitialFibre

/-!
# The points of a classifying stack are étale locally trivial

Let `η : T ⟶ W` be universal among maps to derived stacks and `w₀` a point of `W` with an edge to
every point in the image of `η`.  When dg algebras model all animated algebras, every point of
`W` has an étale covering over which it receives an edge from `w₀`: coverings pull back, the
augmentation of the conerve of a covering is one, and a finite product of coverings is one, over
which both the given point and the translate of `w₀` restrict to the same points over the factors.
The classifying prestack has such a point, the trivial torsor over the ground ring.

## Main results

* `DerivedGeometry.exists_covering_edge_of_isUniversalMapTo`: universal maps.
* `DerivedGeometry.exists_covering_edge_trivialTorsor`: classifying stacks.
-/

universe u

open CategoryTheory Limits Simplicial SSet InfinityCat Opposite

noncomputable section

namespace SSet.leftFibrations

variable {X S : SSet.{u}} {p : X ⟶ S}

/-- Two edges out of a point over two sides of a triangle have an edge over its third side. -/
theorem exists_edge_over_compStruct (hp : leftFibrations p) {x y z : X _⦋0⦌} (e : Edge x y)
    (e' : Edge x z) {a b c : S _⦋0⦌} {g : Edge a b} {π : Edge b c} {h : Edge a c}
    (s : Edge.CompStruct g π h) (he : p.app _ e.edge = g.edge) (he' : p.app _ e'.edge = h.edge) :
    ∃ d : Edge y z, p.app _ d.edge = π.edge := by
  obtain ⟨τ, hτ₂, hτ₁, hτ⟩ := hp.exists_triangle e.edge e'.edge s.simplex
    (e.src_eq.trans e'.src_eq.symm) (s.d₂.trans he.symm) (s.d₁.trans he'.symm)
  refine ⟨Edge.mk (X.δ 0 τ)
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) τ).symm.trans
      ((congrArg (X.δ 0) hτ₂).trans e.tgt_eq))
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ).symm.trans
      ((congrArg (X.δ 0) hτ₁).trans e'.tgt_eq)), ?_⟩
  exact (δ_naturality_apply p 0 τ).trans ((congrArg (S.δ 0) hτ).trans s.d₀)

end SSet.leftFibrations

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **Every point of the target of a universal map to derived stacks receives an edge from a
common source of its image over an étale covering.** -/
theorem exists_covering_edge_of_isUniversalMapTo (hT : InfinityCat.IsEquivalence (toAnimated k))
    {T W : Over (animatedAlgebras k : SSet.{u + 1})} {η : T ⟶ W}
    (hη : IsUniversalMapTo IsDerivedStack η) (w₀ : W.left _⦋0⦌)
    (h₀ : ∀ t : T.left _⦋0⦌, Nonempty (Edge w₀ (η.left.app _ t))) (x : W.left _⦋0⦌) :
    ∃ (y : W.left _⦋0⦌) (e : Edge x y),
      W.hom.app _ e.edge ∈ etaleCoverings k ∧ Nonempty (Edge w₀ y) := by
  have := animatedAlgebras.quasicategory k
  have hW : leftFibrations W.hom := hη.1
  have := hW.innerFibration
  have : Quasicategory W.left := quasicategory_of_innerFibration W.hom
  have hP : ∀ x y : W.left _⦋0⦌, Edge x y → Nonempty (Edge w₀ x) → Nonempty (Edge w₀ y) :=
    fun _ _ e ⟨a⟩ => ⟨(InfinityCat.exists_compStruct a e).choose⟩
  refine mem_locallyIn_etaleCoverings hη {y | Nonempty (Edge w₀ y)} hP h₀
    (fun f g hf => exists_baseChange_etaleCoverings hT f g hf)
    (fun f hf X hX => augmentationEdge_mem_etaleCoverings f hf X hX) ?_ x
  intro n F hF b hb hi
  subst hb
  have hi' : ∀ i : ULift.{u + 1} (Fin n), b.app (op ⦋0⦌) (nerveEquiv.symm
      (op (WithTerminal.incl.obj (Discrete.mk i) : ProductShape.{u} n))) ∈
        locallyIn (etaleCoverings k) W {y | Nonempty (Edge w₀ y)} := fun i => by
    have e : (nerveMap (WithTerminal.incl (C := Discrete (ULift.{u + 1} (Fin n)))).op).app (op ⦋0⦌)
        (nerveEquiv.symm (op (Discrete.mk i))) = nerveEquiv.symm
          (op (WithTerminal.incl.obj (Discrete.mk i) : ProductShape.{u} n)) :=
      nerveEquiv.injective rfl
    exact (congrArg (fun z => b.app (op ⦋0⦌) z ∈
      locallyIn (etaleCoverings k) W {y | Nonempty (Edge w₀ y)}) e).mp (hi _)
  choose y e he hy using hi'
  choose G hG using fun i => InfinityCat.exists_compStruct (productLeg b i) (e i)
  obtain ⟨v, π, g, hπ, hg, hgπ⟩ :=
    exists_product_etaleCoverings hT hF (fun i => (e i).map W.hom) he
  obtain ⟨y', e', hy', he'⟩ := hW.exists_edge_lift
    (b.app (op ⦋0⦌) (nerveEquiv.symm (op (WithTerminal.star : ProductShape.{u} n)))) g
  have hs : ∀ i, Nonempty (Edge.CompStruct g (π i) ((G i).map W.hom)) := fun i =>
    (TwoCells.nonempty_compStruct_iff _ _ _).2 ((hgπ i).trans
      ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨(hG i).some.map W.hom⟩))
  choose p hp using fun i => hW.exists_edge_over_compStruct e' (G i) (hs i).some he' rfl
  obtain ⟨m, hm⟩ := (hπ (W.hom.app _ w₀)).2 fun i =>
    SSet.Truncated.HomotopyCategory.homMk ((hy i).some.map W.hom).toTruncated
  obtain ⟨φ, rfl⟩ := TwoCells.exists_homMk_eq m
  obtain ⟨w', d, hw', hd⟩ := hW.exists_edge_lift w₀ φ
  choose p' hp' using fun i => hW.exists_edge_over_compStruct d (hy i).some
    ((TwoCells.nonempty_compStruct_iff φ (π i) ((hy i).some.map W.hom)).2 (congrFun hm i)).some
    hd rfl
  obtain ⟨l⟩ := IsLocalAlong.nonempty_edge_of_legs hW π
    (hη.2.1.2.1 n _ (isProductDiagram_starDiagram π hπ)) hw' hy' p' p hp' hp
  exact ⟨y', e', he'.symm ▸ hg, hP _ _ l ⟨d⟩⟩

/-- **The points of a classifying stack are étale locally trivial.** -/
theorem exists_covering_edge_trivialTorsor (hT : InfinityCat.IsEquivalence (toAnimated k))
    {H : Type u} [CommRing H] [HopfAlgebra k H] {W : Over (animatedAlgebras k : SSet.{u + 1})}
    {η : classifyingPoints k H ⟶ W} (hη : IsUniversalMapTo IsDerivedStack η)
    (x : W.left _⦋0⦌) :
    ∃ (y : W.left _⦋0⦌) (e : Edge x y), W.hom.app _ e.edge ∈ etaleCoverings k ∧
      Nonempty (Edge (η.left.app (op ⦋0⦌) (trivialTorsor k H)) y) := by
  refine exists_covering_edge_of_isUniversalMapTo hT hη _ (fun t => ?_) x
  obtain ⟨o, rfl⟩ := nerveEquiv.symm.surjective t
  let m : (⟨CommAlgCat.of k k, PUnit.unit⟩ :
      ActedFunctor.QuotientPoint (ActedFunctor.point (affineGroupFunctor k H))) ⟶ o :=
    ⟨CommAlgCat.ofHom (Algebra.ofId k _), 1, rfl⟩
  exact ⟨((nerve.edgeMk m).ofEq rfl rfl).map η.left⟩

end DerivedGeometry

end
