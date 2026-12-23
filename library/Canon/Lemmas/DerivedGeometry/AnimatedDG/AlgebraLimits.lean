import Canon.Lemmas.FurtherTheory.AnimatedColimits.Limits
import Canon.Lemmas.InfinityCat.FullSubcomplex

/-!
# Limits of animated algebras

Being product preserving is expressed by homotopy products of spaces, which limits taken value by
value keep.  So the animated algebras are closed under small limits among all functors to spaces
on polynomial algebras, and have small limits, formed value by value (Lurie, *Higher topos
theory*, Proposition 5.5.8.10).

## Main results

* `DerivedGeometry.isProductPreservingAlgebra_of_isFinalCone`: limits taken value by value of
  product-preserving functors preserve products.
* `DerivedGeometry.animatedAlgebras.exists_isFinalCone`: small diagrams have final cones.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat InfinityCat.DiscreteDiagram

noncomputable section

namespace DerivedGeometry

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

variable {k : Type u} [CommRing k] {L : SSet.{u + 1}}

/-- A limit, taken value by value, of product-preserving functors to spaces preserves products. -/
theorem isProductPreservingAlgebra_of_isFinalCone
    {h : L ⊗ Δ[1] ⟶ (ihom (opIndex (PolynomialAlgebraCat k))).obj SSet.infinityCategoryOfSpaces.{u}}
    {x : ((ihom (opIndex (PolynomialAlgebraCat k))).obj SSet.infinityCategoryOfSpaces.{u}) _⦋0⦌}
    (h₀ : ι₀ ≫ h = SSet.const x)
    (hk : ∀ i : (opIndex (PolynomialAlgebraCat k)) _⦋0⦌,
      IsFinalCone (h ≫ SSet.evalAt _ i) ((SSet.evalAt _ i).app _ x))
    (hl : ∀ l : L _⦋0⦌,
      IsProductPreservingAlgebra k (SSet.homOfVertex ((ι₁ ≫ h).app _ l))) :
    IsProductPreservingAlgebra k (SSet.homOfVertex x) := by
  have hC : ∀ (S : Type (u + 1)) [Small.{u} S] (p : sset S ⟶ SSet.infinityCategoryOfSpaces.{u}),
      ∃ (c : sset S ⊗ Δ[1] ⟶ SSet.infinityCategoryOfSpaces.{u})
        (y : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌),
        ι₁ ≫ c = p ∧ ι₀ ≫ c = SSet.const y ∧ IsFinalCone c y := fun S _ p =>
    FurtherTheory.AnimatedColimits.exists_isFinalCone_spaces
      (fun _ => inferInstanceAs (Small.{u} S)) p
  let a : PEmpty.{u + 2} → (opIndex (PolynomialAlgebraCat k)) _⦋0⦌ := fun s => PEmpty.elim s
  let e : ∀ s, SSet.Edge (opVertex (⟨0⟩ : PolynomialAlgebraCat k)) (a s) := fun s => PEmpty.elim s
  refine ⟨(takesToPoint_iff_isHomotopyProduct _ _).2 ?_, fun R S => ?_⟩
  · exact (isHomotopyProduct_map_of_isFinalCone (hC _) h₀ hk e fun l =>
      ((takesToPoint_iff_isHomotopyProduct _ _).1 (hl l).1).congr rfl (fun s => s.elim)
        fun s => s.elim).congr rfl (fun s => s.elim) fun s => s.elim
  · exact (takesToProduct_iff_isHomotopyProduct _ _ _).2
      (isHomotopyProduct_map_of_isFinalCone (hC _) h₀ hk (pairEdge (R.inl S) (R.inr S))
        fun l => (takesToProduct_iff_isHomotopyProduct _ _ _).1 ((hl l).2 R S))

namespace animatedAlgebras

/-- **Animated algebras have small limits, formed value by value.** -/
theorem exists_isFinalCone (hL : ∀ n, Small.{u} (L.obj n)) (p : L ⟶ animatedAlgebras k) :
    ∃ (c : L ⊗ Δ[1] ⟶ animatedAlgebras k) (y : (animatedAlgebras k) _⦋0⦌),
      ι₁ ≫ c = p ∧ ι₀ ≫ c = SSet.const y ∧ IsFinalCone c y ∧
        ∀ i : (opIndex (PolynomialAlgebraCat k)) _⦋0⦌,
          IsFinalCone (c ≫ animatedAlgebras.ι k ≫ SSet.evalAt _ i)
            ((SSet.evalAt _ i).app _ ((animatedAlgebras.ι k).app _ y)) := by
  obtain ⟨h, x, h₁, h₀, hh, hk⟩ : ∃ (h : L ⊗ Δ[1] ⟶
        (ihom (opIndex (PolynomialAlgebraCat k))).obj SSet.infinityCategoryOfSpaces.{u})
      (x : ((ihom (opIndex (PolynomialAlgebraCat k))).obj SSet.infinityCategoryOfSpaces.{u}) _⦋0⦌),
      ι₁ ≫ h = p ≫ animatedAlgebras.ι k ∧ ι₀ ≫ h = SSet.const x ∧ IsFinalCone h x ∧
        ∀ i, IsFinalCone (h ≫ SSet.evalAt _ i) ((SSet.evalAt _ i).app _ x) :=
    exists_isFinalCone_evalAt (p ≫ animatedAlgebras.ι k)
      (FurtherTheory.AnimatedColimits.exists_isFinalCone_spaces hL)
  have hx : IsProductPreservingAlgebra k (SSet.homOfVertex x) := by
    refine isProductPreservingAlgebra_of_isFinalCone h₀ hk fun l => ?_
    rw [h₁]
    exact (vertex_mem_fullSubcomplex_iff _).1 (p.app _ l).2
  let y : (animatedAlgebras k) _⦋0⦌ := ⟨x, (vertex_mem_fullSubcomplex_iff _).2 hx⟩
  have hi : SSet.IsFullInclusion (animatedAlgebras.ι k) :=
    SSet.isFullInclusion_infinityCat_fullSubcomplex _
  have := hi.mono
  obtain ⟨c, hc⟩ := hi.exists_lift h fun z => by
    obtain ⟨l, t⟩ := z
    obtain ⟨j, rfl⟩ := (stdSimplex.obj₀Equiv (n := 1)).symm.surjective t
    fin_cases j
    · refine ⟨y, ?_⟩
      refine ((congrArg (fun φ : L ⟶ _ => φ.app _ l) h₀).trans (SSet.const_app_vertex _ _)).symm.trans
        (congrArg (h.app (op ⦋0⦌)) (Prod.ext rfl ?_))
      exact SSet.const_app_vertex (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) l
    · refine ⟨p.app _ l, ?_⟩
      refine (congrArg (fun φ : L ⟶ _ => φ.app _ l) h₁).symm.trans
        (congrArg (h.app (op ⦋0⦌)) (Prod.ext rfl ?_))
      exact SSet.const_app_vertex (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) l
  refine ⟨c, y, ?_, ?_, IsFinalCone.of_isFullInclusion hi (hc.symm ▸ hh), fun i => ?_⟩
  · rw [← cancel_mono (animatedAlgebras.ι k), Category.assoc, hc, h₁]
  · rw [← cancel_mono (animatedAlgebras.ι k), Category.assoc, hc, h₀, const_comp]
    rfl
  · rw [reassoc_of% hc]
    exact hk i

end animatedAlgebras

end DerivedGeometry

end
