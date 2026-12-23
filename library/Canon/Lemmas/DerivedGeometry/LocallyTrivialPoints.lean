import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.Stackification
import Canon.Lemmas.DerivedGeometry.FlatDescent.AnimatedMaps
import Canon.Lemmas.InfinityCat.LocalPoints

/-!
# Points of a stackification come from the prestack étale locally

Let `η : T ⟶ W` be universal among maps to derived stacks and `P` a set of points of `W` that is
closed under targets of edges and contains the image of `η`.  If étale coverings pull back along
maps of algebras, the edge from the apex of a descent cone of a covering is a covering, and the
points with a covering into `P` are closed under finite products, then every point of `W` has a
covering over which it lies in `P`.  For `P` the trivial torsors this says that the points of the
classifying stack are étale locally trivial.

## Main definitions and results

* `DerivedGeometry.etaleCoverings`: the edges that are étale coverings.
* `DerivedGeometry.id_mem_etaleCoverings`: identities are coverings.
* `DerivedGeometry.mem_locallyIn_etaleCoverings`: the result.
-/

universe u

open CategoryTheory Limits Simplicial SSet InfinityCat Opposite

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

variable (k) in
/-- The edges of animated algebras that are étale and faithfully flat. -/
def etaleCoverings : Set ((animatedAlgebras k : SSet.{u + 1}) _⦋1⦌) :=
  {e | animatedAlgebras.IsEtale e ∧ animatedAlgebras.IsFaithfullyFlat e}

/-- Identities are étale coverings. -/
theorem id_mem_etaleCoverings (a : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) :
    (Edge.id a).edge ∈ etaleCoverings k :=
  ⟨animatedAlgebras.isEtale_of_isInvertibleEdge _ (isInvertibleEdge_id a),
    animatedAlgebras.isFaithfullyFlat_of_isInvertibleEdge _ (isInvertibleEdge_id a)⟩

variable {T W : Over (animatedAlgebras k : SSet.{u + 1})} {η : T ⟶ W}

/-- The edge of the shape of augmented cosimplicial objects from the augmentation. -/
abbrev augmentationEdge (j : AsSmall.{u + 1} AugmentedSimplexCategory) :=
  nerve.edgeMk ((AsSmall.up.map (WithInitial.starInitial.to (AsSmall.down.obj j))) :
    AsSmall.up.obj WithInitial.star ⟶ j)

/-- **The points of a stackification lie in `P` étale locally.** -/
theorem mem_locallyIn_etaleCoverings (hη : IsUniversalMapTo IsDerivedStack η)
    (P : Set (W.left _⦋0⦌)) (hP : ∀ x y, Edge x y → x ∈ P → y ∈ P)
    (hT : ∀ t : T.left _⦋0⦌, η.left.app _ t ∈ P)
    (hbase : ∀ {a b a' : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌} (f : Edge a b)
      (g : Edge a a'), f.edge ∈ etaleCoverings k →
      ∃ (b' : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) (f' : Edge a' b') (h : Edge b b')
        (c : Edge a b'), f'.edge ∈ etaleCoverings k ∧ Nonempty (Edge.CompStruct f h c) ∧
          Nonempty (Edge.CompStruct g f' c))
    (haug : ∀ {A B : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌} (f : Edge A B),
      f.edge ∈ etaleCoverings k → ∀ X, IsAugmentedCechConerve f X →
        X.app _ (augmentationEdge (AsSmall.up.obj (WithInitial.of ⦋0⦌))).edge ∈ etaleCoverings k)
    (hprod : ∀ (n : ℕ) (F : nerve (ProductShape.{u} n)ᵒᵖ ⟶ animatedAlgebras k),
      IsProductDiagram F → ∀ b : nerve (ProductShape.{u} n)ᵒᵖ ⟶ W.left, b ≫ W.hom = F →
        (∀ i, b.app _ ((nerveMap WithTerminal.incl.op).app _ i) ∈
          locallyIn (etaleCoverings k) W P) →
        b.app (op ⦋0⦌) (ComposableArrows.mk₀ (op (WithTerminal.star : ProductShape.{u} n))) ∈
          locallyIn (etaleCoverings k) W P)
    (x : W.left _⦋0⦌) : x ∈ locallyIn (etaleCoverings k) W P := by
  have := animatedAlgebras.quasicategory k
  have hW : leftFibrations W.hom := hη.1
  have hfwd := locallyIn_forward hW hP hbase
  let S := locallyIn (etaleCoverings k) W P
  let W₀ : Over (animatedAlgebras k : SSet.{u + 1}) :=
    Over.mk ((InfinityCat.fullSubcomplex W.left S).ι ≫ W.hom)
  have hW₀ : leftFibrations W₀.hom :=
    MorphismProperty.comp_mem leftHornInclusions.rlp _ _
      (leftFibrations_fullSubcomplex_ι _ hfwd) hW
  refine hη.mem_locallyIn hP id_mem_etaleCoverings hbase ((isDerivedStack_iff hW₀).2 fun c => ?_)
    hT x
  refine (restricts_iff_isLocalAlong hW₀ _).1
    (restricts_fullSubcomplex c.inclusion S
      ((restricts_iff_isLocalAlong hW _).2 ((isDerivedStack_iff hW).1 hη.2.1 c)) ?_)
  rcases c with ⟨n, F⟩ | ⟨A, B, f, X⟩
  · intro b hb k'
    obtain ⟨j, rfl⟩ : ∃ j, k' = ComposableArrows.mk₀ j := ⟨_, ComposableArrows.ext₀ rfl⟩
    have hstar := hprod n F.1 F.2 b.left (Over.w b) hb
    exact hfwd _ _ ((nerve.edgeMk (WithTerminal.starTerminal.from j.unop).op).map b.left) hstar
  · intro b hb k'
    obtain ⟨j, rfl⟩ : ∃ j, k' = ComposableArrows.mk₀ j := ⟨_, ComposableArrows.ext₀ rfl⟩
    let e := (augmentationEdge (AsSmall.up.obj (WithInitial.of ⦋0⦌))).map b.left
    have he : W.hom.app _ e.edge ∈ etaleCoverings k := by
      have h := haug f.1 f.2 X.1 X.2
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w b) (op ⦋1⦌))
        (augmentationEdge (AsSmall.up.obj (WithInitial.of ⦋0⦌))).edge) ▸ h
    have hb0 := hb (ComposableArrows.mk₀ (AsSmall.up.obj ⦋0⦌))
    have e0 : (cosimplicialInclusion.{u}).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (AsSmall.up.obj ⦋0⦌)) =
        ComposableArrows.mk₀ (AsSmall.up.obj (WithInitial.of ⦋0⦌)) :=
      nerveMap_app_mk₀ _ _
    change b.left.app _ ((cosimplicialInclusion.{u}).app _ _) ∈ S at hb0
    rw [e0] at hb0
    have hstar := locallyIn_of_cover (cov := etaleCoverings k) (P := P) hW
      (fun s h₁ h₂ => ⟨animatedAlgebras.IsEtale.comp s h₁.1 h₂.1,
        animatedAlgebras.IsFaithfullyFlat.comp s h₁.2 h₂.2⟩) e he hb0
    exact hfwd _ _ ((augmentationEdge j).map b.left) hstar

end DerivedGeometry
