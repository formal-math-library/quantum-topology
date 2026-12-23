import Canon.DerivedGeometry.QuotientStack
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Proofs.LocallyTrivial

/-!
# Points of a quotient stack lift to the atlas over étale coverings

As torsors are étale locally trivial, every point of a quotient stack `X/G` comes from `X` over
an étale covering of its algebra.

## Main results

* `DerivedGeometry.IsQuotientStack.exists_covering_point`
-/

universe u

open CategoryTheory Simplicial CartesianMonoidalCategory Opposite SSet InfinityCat

namespace DerivedGeometry

variable {k : Type u}

/-- **Every point of a quotient stack lifts to the atlas over an étale covering of its
algebra.** -/
theorem IsQuotientStack.exists_covering_point [CommRing k] [Algebra ℚ k]
    (hT : InfinityCat.IsEquivalence (toAnimated k)) {H : Type u} [CommRing H] [HopfAlgebra k H]
    {X Z : Prestack k} {q : X ⟶ Z} (hq : IsQuotientStack k H q) (z : Z.points _⦋0⦌) :
    ∃ (c : X.points _⦋0⦌) (e : SSet.Edge z ((Prestack.Hom.points q).app _ c)),
      (e.map Z.proj).edge ∈ etaleCoverings k := by
  obtain ⟨-, BG, η, f, e, hη, he, hq⟩ := hq
  obtain ⟨hX, hY, g, -, hge⟩ := id he
  obtain ⟨h, h₀, h₁, hh⟩ := hge.symm
  have := animatedAlgebras.quasicategory k
  have : InnerFibration BG.obj.hom := BG.property.innerFibration
  have : Quasicategory BG.obj.left := quasicategory_of_innerFibration BG.obj.hom
  have : InnerFibration Z.obj.hom := Z.property.innerFibration
  have : Quasicategory Z.obj.left := quasicategory_of_innerFibration Z.obj.hom
  obtain ⟨y, ε, hε, ⟨a⟩⟩ := exists_covering_edge_trivialTorsor hT hη (f.left.app _ z)
  have hf : BG.obj.hom.app _ (f.left.app _ z) = Z.obj.hom.app _ z :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w f) (op ⦋0⦌)) z
  obtain ⟨z₁, d, -, hd⟩ := SSet.leftFibrations.exists_edge_lift (q := Z.obj.hom) Z.property z
    ((ε.map BG.obj.hom).ofEq hf rfl)
  obtain ⟨l, -⟩ := BG.property.exists_edge_over_compStruct ε (d.map f.left)
    (Edge.CompStruct.compId (ε.map BG.obj.hom)) rfl
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w f) (op ⦋1⦌)) d.edge).trans hd)
  obtain ⟨b, -⟩ := InfinityCat.exists_compStruct a l
  let w : (basePointFibre f (η.left.app _ (trivialTorsor k H))).left _⦋0⦌ :=
    ⟨(z₁, altSlice.coconeVertexOf (snd _ _ ≫ yonedaEquiv.symm b.edge) _
      (by rw [InfinityCat.ι₀_snd_yonedaEquiv_symm, b.src_eq])
      (by rw [InfinityCat.ι₁_snd_yonedaEquiv_symm, b.tgt_eq])), by
        change f.left.app _ z₁ = _
        exact (SSet.yonedaEquiv_const _).symm⟩
  let m := MapEdge.component h h₀ h₁ w
  have hm : IsInvertibleEdge m := isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (hh w)
  let m' : SSet.Edge z₁ ((Prestack.Hom.points q).app _ (g.app _ w)) :=
    (m.map (basePointFibre.fst f _).left).ofEq rfl
      (ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun φ => φ.left) hq) (op ⦋0⦌))
        (g.app _ w))
  obtain ⟨n, ⟨s⟩⟩ := InfinityCat.exists_compStruct d m'
  have hi : IsInvertibleEdge (m'.map Z.proj) :=
    isInvertibleEdge_of_edge_eq (f := (m.map (basePointFibre.fst f _).left).map Z.proj) rfl
      ((hm.map _).map _)
  exact ⟨g.app _ w, n, animatedAlgebras.IsEtale.comp (s.map Z.proj)
      ((congrArg animatedAlgebras.IsEtale hd).mpr hε.1)
      (animatedAlgebras.isEtale_of_isInvertibleEdge _ hi),
    animatedAlgebras.IsFaithfullyFlat.comp (s.map Z.proj)
      ((congrArg animatedAlgebras.IsFaithfullyFlat hd).mpr hε.2)
      (animatedAlgebras.isFaithfullyFlat_of_isInvertibleEdge _ hi)⟩

end DerivedGeometry
