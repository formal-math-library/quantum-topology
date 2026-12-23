import Canon.DerivedGeometry.DerivationComponents
import Canon.Lemmas.InfinityCat.LeftStraighten.Formal.Evaluation
import Canon.Lemmas.InfinityCat.MultilinearCurrying
import Canon.Lemmas.Quasicategory.EvalAtRestriction

/-!
# Split square-zero extensions of animated algebras

The split square-zero extension `B ⊕ M` of an animated algebra `B` by a connective `B`-module `M`
comes with its zero section `B ⟶ B ⊕ M` and its augmentation `B ⊕ M ⟶ B`, natural in the pair
`(B, M)`.

## Main definitions

* `ComplementaryLemmas.DeformationTheory.splitExtension k`: the triangle `B ⟶ B ⊕ M ⟶ B`.
* `ComplementaryLemmas.DeformationTheory.augmentation k`, `ComplementaryLemmas.DeformationTheory.zeroSection k`.
-/

universe u

open CategoryTheory Limits Opposite

noncomputable section

namespace ComplementaryLemmas.DeformationTheory

open Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed DerivedGeometry SSet

variable (k : Type u) [CommRing k]

/-- The triangle `B ⟶ B ⊕ M ⟶ B` starts at the algebra of the pair. -/
theorem squareZeroTriangle_vertex_zero :
    squareZeroTriangle k ≫ evalAt _ (stdSimplex.obj₀Equiv.symm 0) =
      animatedModules.toAlgebra k ≫ animatedAlgebras.ι k :=
  (squareZeroTriangle_vertex k 0).trans (Subcomplex.lift_ι _ _).symm

/-- The triangle `B ⟶ B ⊕ M ⟶ B` ends at the algebra of the pair. -/
theorem squareZeroTriangle_vertex_two :
    squareZeroTriangle k ≫ evalAt _ (stdSimplex.obj₀Equiv.symm 2) =
      animatedModules.toAlgebra k ≫ animatedAlgebras.ι k :=
  (squareZeroTriangle_vertex k 2).trans (Subcomplex.lift_ι _ _).symm

/-- The vertices of the triangle `B ⟶ B ⊕ M ⟶ B` are animated algebras. -/
theorem range_uncurry_squareZeroTriangle_le :
    Subcomplex.range (uncurry (squareZeroTriangle k)) ≤
      InfinityCat.fullSubcomplex (algebraPresheaves k)
        {F | IsProductPreservingAlgebra k (homOfVertex F)} := by
  refine InfinityCat.range_le_fullSubcomplex _ fun v => ?_
  obtain ⟨a, m⟩ := v
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
  have h : ∀ f : animatedModules k ⟶ animatedAlgebras k,
      squareZeroTriangle k ≫ evalAt _ (stdSimplex.obj₀Equiv.symm i) = f ≫ animatedAlgebras.ι k →
      (uncurry (squareZeroTriangle k)).app _ (stdSimplex.obj₀Equiv.symm i, m) ∈
        {F | IsProductPreservingAlgebra k (homOfVertex F)} := fun f hf => by
    rw [InfinityCat.uncurry_app_vertex, ← evalAt_app_eq_homOfVertex_app, ← NatTrans.comp_app_apply,
      hf]
    exact (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 (f.app _ m).2
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by
    clear h
    revert i
    decide
  exacts [h _ (squareZeroTriangle_vertex_zero k), h _ (squareZeroTriangle_vertex_one k),
    h _ (squareZeroTriangle_vertex_two k)]

/-- The split square-zero extension of an animated algebra `B` by a connective `B`-module `M`, as
the triangle `B ⟶ B ⊕ M ⟶ B` of the zero section and the augmentation.  It is the triangle
`squareZeroTriangle` of functors, read in the animated algebras.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves, §B.2.1, unnumbered.
Catalogue: rt-con-square-zero-extension. -/
def splitExtension : animatedModules k ⟶ (ihom (Δ[2] : SSet.{u + 1})).obj (animatedAlgebras k) :=
  curry (Subcomplex.lift _ (range_uncurry_squareZeroTriangle_le k))

/-- As functors, the triangle is `squareZeroTriangle`. -/
theorem splitExtension_comp :
    splitExtension k ≫ (ihom _).map (animatedAlgebras.ι k) = squareZeroTriangle k := by
  rw [splitExtension, ← curry_natural_right]
  exact (congrArg curry (Subcomplex.lift_ι _ _)).trans (curry_uncurry _)

/-- A vertex of the triangle. -/
theorem splitExtension_vertex (i : Fin 3) (f : animatedModules k ⟶ animatedAlgebras k)
    (h : squareZeroTriangle k ≫ evalAt _ (stdSimplex.obj₀Equiv.symm i) =
      f ≫ animatedAlgebras.ι k) :
    splitExtension k ≫ evalAt _ (stdSimplex.obj₀Equiv.symm i) = f := by
  have : Mono (animatedAlgebras.ι k) := inferInstanceAs (Mono (Subcomplex.ι _))
  rw [← cancel_mono (animatedAlgebras.ι k), ← h, ← splitExtension_comp, Category.assoc,
    Category.assoc]
  exact congrArg (splitExtension k ≫ ·) ((Category.assoc _ _ _).trans
    (ihom_map_comp_lift_const_ev _ _).symm)

/-- The augmentation `B ⊕ M ⟶ B` of a split square-zero extension. -/
def augmentation : animatedModules k ⟶ animatedAlgebraMaps k :=
  splitExtension k ≫ (pre (stdSimplex.δ (0 : Fin 3))).app _

/-- The zero section `B ⟶ B ⊕ M` of a split square-zero extension. -/
def zeroSection : animatedModules k ⟶ animatedAlgebraMaps k :=
  splitExtension k ≫ (pre (stdSimplex.δ (2 : Fin 3))).app _

/-- The augmentation ends at the algebra of the pair. -/
theorem augmentation_target :
    augmentation k ≫ evalAt _ (stdSimplex.obj₀Equiv.symm 1) = animatedModules.toAlgebra k := by
  rw [augmentation, Category.assoc, pre_app_comp_evalAt]
  exact splitExtension_vertex k 2 _ (squareZeroTriangle_vertex_two k)

/-- The zero section `B ⟶ B ⊕ M` starts at `B`. -/
theorem zeroSection_source :
    zeroSection k ≫ evalAt _ (stdSimplex.obj₀Equiv.symm 0) = animatedModules.toAlgebra k := by
  rw [zeroSection, Category.assoc, pre_app_comp_evalAt]
  exact splitExtension_vertex k 0 _ (squareZeroTriangle_vertex_zero k)

/-- The zero section `B ⟶ B ⊕ M` ends at the split square-zero extension. -/
theorem zeroSection_target :
    zeroSection k ≫ evalAt _ (stdSimplex.obj₀Equiv.symm 1) =
      animatedModules.trivialSquareZero k := by
  rw [zeroSection, Category.assoc, pre_app_comp_evalAt]
  exact splitExtension_vertex k 1 _ (squareZeroTriangle_vertex_one k)

/-- The augmentation `B ⊕ M ⟶ B` starts where the zero section `B ⟶ B ⊕ M` ends. -/
theorem augmentation_source :
    augmentation k ≫ evalAt _ (stdSimplex.obj₀Equiv.symm 0) =
      zeroSection k ≫ evalAt _ (stdSimplex.obj₀Equiv.symm 1) := by
  rw [augmentation, zeroSection, Category.assoc, Category.assoc, pre_app_comp_evalAt,
    pre_app_comp_evalAt]
  rfl

/-- The composite `B ⟶ B ⊕ M ⟶ B` is the identity. -/
theorem splitExtension_edge :
    splitExtension k ≫ (pre (stdSimplex.δ (1 : Fin 3))).app _ =
      animatedModules.toAlgebra k ≫ curry (snd _ _) := by
  have : Mono (animatedAlgebras.ι k) := inferInstanceAs (Mono (Subcomplex.ι _))
  rw [← cancel_mono ((ihom (Δ[1] : SSet.{u + 1})).map (animatedAlgebras.ι k)), Category.assoc,
    Category.assoc, ← (pre (stdSimplex.δ (1 : Fin 3))).naturality, ← Category.assoc,
    splitExtension_comp, squareZeroTriangle_edge, ← curry_natural_right, ← curry_natural_left,
    whiskerLeft_snd]

variable {k}

/-- The augmentation of a pair, as a functor on polynomial algebras. -/
theorem homOfVertex_augmentation (v : (animatedModules k) _⦋0⦌) :
    homOfVertex ((augmentation k).app _ v) ≫ animatedAlgebras.ι k =
      stdSimplex.δ (0 : Fin 3) ≫ homOfVertex ((squareZeroTriangle k).app _ v) := by
  rw [← splitExtension_comp]
  refine (congrArg (· ≫ animatedAlgebras.ι k) (homOfVertex_pre_app_vertex
    (stdSimplex.δ (0 : Fin 3)) ((splitExtension k).app _ v))).trans
      ((Category.assoc _ _ _).trans ?_)
  exact congrArg (_ ≫ ·) (InfinityCat.homOfVertex_map _ _).symm

end ComplementaryLemmas.DeformationTheory

end
