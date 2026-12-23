import Canon.CategoryTheory.InfinityTwo.Basic
import Canon.InfinityCat.EquivalentFunctors
import Canon.InfinityCat.CompactlyGenerated
import Canon.InfinityCat.Dualisable
import Canon.InfinityCat.LeftTensored
import Canon.InfinityCat.LinearAdjunction
import Canon.InfinityCat.PresentablyMonoidal

/-!
# Adjoints over rigid infinity-categories are linear

For a compactly generated rigid symmetric monoidal infinity-category, the adjoints of a linear
functor between presentable stable modules are linear.
-/

universe w u

open CategoryTheory SSet Simplicial

namespace InfinityCat

/-- **Adjoints over rigid infinity-categories are linear.**  Let `A` be a compactly generated
presentable stable symmetric monoidal infinity-category whose tensor product preserves small
colimits in each variable, whose unit is compact and whose compact objects are dualisable.  Let
`F : M ⟶ N` be a linear colimit-preserving functor of presentable stable `A`-modules.

* The underlying functor of `F` has a right adjoint.  If a right adjoint `G` preserves small
  colimits, then for every `a` and `n` the comparison map `a ⊗ G n ⟶ G (a ⊗ n)` exists and
  every such map is invertible, and there is a linear functor with underlying functor `G` that is
  right adjoint to `F` among linear functors.
* If the underlying functor has a left adjoint `L`, then the comparison maps
  `L (a ⊗ n) ⟶ a ⊗ L n` exist and are invertible, and there is a linear functor with
  underlying functor `L` that is left adjoint to `F` among linear functors.

Catalogue: qt-thm-w-gl-adjoints-over-rigid-categories-are-linear
First proved or stated (we believe): Gaitsgory (2012), Notes on geometric Langlands: generalities on DG categories.
See more: gaitsgory-rozenblyum-vol1 p.120
Convention: modules are left modules over the monoidal infinity-category underlying `A`, in the model over `N(Δᵒᵖ)`; small means `w`-small, the infinity-categories living in a universe above `w`. -/
theorem adjoints_linear_of_rigid
    (C : SymmetricMonoidalInfinityCategory.{max u (w + 1)})
    (hC : C.IsPresentablySymmetricMonoidal.{w})
    (hgen : IsCompactlyGenerated.{w} (underlying C.proj : SSet.{max u (w + 1)}))
    (hst : IsStableCategory (underlying C.proj : SSet.{max u (w + 1)}))
    (hunit : ∀ e : (underlying C.proj : SSet.{max u (w + 1)}) _⦋0⦌, C.IsUnitObject e →
      IsCardinalCompact.{w} Cardinal.aleph0 e)
    (hdual : ∀ x : (underlying C.proj : SSet.{max u (w + 1)}) _⦋0⦌,
      IsCardinalCompact.{w} Cardinal.aleph0 x → IsDualisable C.proj x)
    (M N : QCat.{max u (w + 1)}) (r : M.obj ⟶ associativeMonoidalTotal C.proj)
    (r' : N.obj ⟶ associativeMonoidalTotal C.proj)
    (hM : IsPresentablyLeftTensored.{w} (associativeMonoidal C.proj) r)
    (hN : IsPresentablyLeftTensored.{w} (associativeMonoidal C.proj) r')
    (hMs : IsStableCategory (tensoredUnderlying (associativeMonoidal C.proj) r : SSet.{max u (w + 1)}))
    (hNs : IsStableCategory (tensoredUnderlying (associativeMonoidal C.proj) r' : SSet.{max u (w + 1)}))
    [hM₀ : Quasicategory (tensoredUnderlying (associativeMonoidal C.proj) r : SSet.{max u (w + 1)})]
    [hN₀ : Quasicategory (tensoredUnderlying (associativeMonoidal C.proj) r' : SSet.{max u (w + 1)})]
    (F : M ⟶ N) (hF : IsLinearFunctor (associativeMonoidal C.proj) r r' F.hom)
    (hFc : PreservesSmallColimits.{w} hF.underlying) :
    (∃ G : (⟨_, hN₀⟩ : QCat.{max u (w + 1)}) ⟶ ⟨_, hM₀⟩,
      Nonempty (Adjunction (ObjectProperty.homMk hF.underlying) G)) ∧
    (∀ (G : (⟨_, hN₀⟩ : QCat.{max u (w + 1)}) ⟶ ⟨_, hM₀⟩)
      (adj : Adjunction (ObjectProperty.homMk hF.underlying) G),
      PreservesSmallColimits.{w} G.hom →
      (∀ (a : (deltaUnderlying 1 (associativeMonoidal C.proj) : SSet.{max u (w + 1)}) _⦋0⦌)
          (n : (tensoredUnderlying (associativeMonoidal C.proj) r' : SSet.{max u (w + 1)}) _⦋0⦌),
        (∃ ψ, IsRightAdjointComparison hF G.hom adj.counit a n ψ) ∧
          ∀ ψ, IsRightAdjointComparison hF G.hom adj.counit a n ψ →
            SSet.IsInvertibleEdge _ ψ) ∧
      ∃ (G' : N ⟶ M) (adj' : Adjunction F G'),
        IsLinearAdjunction (associativeMonoidal C.proj) r r' adj' ∧
          ∃ hG' : IsLinearFunctor (associativeMonoidal C.proj) r' r G'.hom,
            AreEquivalentFunctors hG'.underlying G.hom) ∧
    ∀ (L : (⟨_, hN₀⟩ : QCat.{max u (w + 1)}) ⟶ ⟨_, hM₀⟩)
      (adj : Adjunction L (ObjectProperty.homMk hF.underlying)),
      (∀ (a : (deltaUnderlying 1 (associativeMonoidal C.proj) : SSet.{max u (w + 1)}) _⦋0⦌)
          (n : (tensoredUnderlying (associativeMonoidal C.proj) r' : SSet.{max u (w + 1)}) _⦋0⦌),
        (∃ ψ, IsLeftAdjointComparison hF L.hom adj.unit a n ψ) ∧
          ∀ ψ, IsLeftAdjointComparison hF L.hom adj.unit a n ψ →
            SSet.IsInvertibleEdge _ ψ) ∧
      ∃ (L' : N ⟶ M) (adj' : Adjunction L' F),
        IsLinearAdjunction (associativeMonoidal C.proj) r' r adj' ∧
          ∃ hL' : IsLinearFunctor (associativeMonoidal C.proj) r' r L'.hom,
            AreEquivalentFunctors hL'.underlying L.hom :=
  sorry

end InfinityCat
