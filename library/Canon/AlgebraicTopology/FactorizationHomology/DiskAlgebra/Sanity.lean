import Canon.AlgebraicTopology.FactorizationHomology.DiskAlgebra
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Monoidal.OfHasFiniteProducts
import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.CategoryTheory.Presentable.StrongGenerator
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.Topology.Algebra.Group.Defs
import Canon.AlgebraicTopology.FactorizationHomology.Basic
import Mathlib.Topology.Instances.Matrix

noncomputable section

universe u

namespace DiskAlgebraSanity

open CategoryTheory Limits MonoidalCategory Topology TopologicalSpace

variable {n k : ℕ} [NeZero k] {M : TopMfld n} {N : TopMfldBd k}

/-- The empty open of `N` is a disk open (`a = b = 0`). -/
theorem isDiskOpen_bot : N.IsDiskOpen ⊥ :=
  have : IsEmpty (⊥ : Opens N) := ⟨fun ⟨x, hx⟩ ↦ by simp at hx⟩
  ⟨0, 0, ⟨Homeomorph.empty⟩⟩

/-- The half-space `ℝ_{≥0} × ℝᵏ⁻¹`, covered by itself, as a manifold with boundary. -/
def halfSpace (k : ℕ) [NeZero k] : TopMfldBd k where
  carrier := EuclideanHalfSpace k
  isFinitaryManifoldWithBoundary := ⟨by unfold EuclideanHalfSpace; infer_instance, Unit,
    inferInstance, fun _ ↦ ⊤, iSup_const,
    fun S _ _ ↦ by
      rw [show S.inf (fun _ ↦ ⊤) = ⊤ from eq_top_iff.2 (Finset.le_inf fun _ _ ↦ le_rfl)]
      exact Or.inr ⟨Homeomorph.Set.univ _⟩⟩

/-- The whole half-space is a disk open of itself (`a = 0`, `b = 1`): `IsDiskOpen` admits a
nonempty open. -/
theorem isDiskOpen_top_halfSpace : (halfSpace k).IsDiskOpen ⊤ :=
  ⟨0, 1, ⟨(Homeomorph.Set.univ _).trans <| (Homeomorph.uniqueProd (Fin 1) _).symm.trans <|
    (Homeomorph.emptySum _ _).symm⟩⟩

/-- The half-space is not compact. -/
theorem noncompactSpace_euclideanHalfSpace : NoncompactSpace (EuclideanHalfSpace k) := by
  refine ⟨fun h ↦ ?_⟩
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall 0).1
    (h.image continuous_subtype_val).isBounded
  let x : EuclideanSpace ℝ (Fin k) := (|r| + 1) • EuclideanSpace.single 0 1
  have hx : x ∈ Subtype.val '' (Set.univ : Set (EuclideanHalfSpace k)) :=
    ⟨⟨x, by simp [x]; positivity⟩, trivial, rfl⟩
  have := mem_closedBall_zero_iff.1 (hr hx)
  simp only [x, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs] at this
  rw [abs_of_pos (by positivity)] at this
  linarith [le_abs_self r]

/-- For `N` compact and nonempty, `N` itself is not a disk open: `IsDiskOpen` excludes an open
(finite unions of `ℝᵏ` and `ℝ_{≥0} × ℝᵏ⁻¹` are compact only when empty, as `k ≥ 1`). -/
theorem not_isDiskOpen_top_of_compactSpace (N : TopMfldBd k) [CompactSpace N] [Nonempty N] :
    ¬ N.IsDiskOpen ⊤ := by
  rintro ⟨a, b, ⟨e⟩⟩
  have : CompactSpace (⊤ : Opens N) :=
    isCompact_iff_compactSpace.1 (by simpa using isCompact_univ (X := N))
  obtain ⟨x⟩ := ‹Nonempty N›
  have hS := (isCompact_univ (X := (⊤ : Opens N))).image e.continuous
  rw [Set.image_univ_of_surjective e.surjective] at hS
  rcases e ⟨x, trivial⟩ with ⟨i, -⟩ | ⟨i, -⟩
  · have : Nonempty (Fin a) := ⟨i⟩
    refine noncompact_univ (EuclideanSpace ℝ (Fin k)) ?_
    simpa [Set.image_univ_of_surjective (Prod.snd_surjective (α := Fin a))] using
      (IsClosedEmbedding.inl.isCompact_preimage hS).image continuous_snd
  · have : Nonempty (Fin b) := ⟨i⟩
    have := noncompactSpace_euclideanHalfSpace (k := k)
    refine noncompact_univ (EuclideanHalfSpace k) ?_
    simpa [Set.image_univ_of_surjective (Prod.snd_surjective (α := Fin b))] using
      (IsClosedEmbedding.inr.isCompact_preimage hS).image continuous_snd

/-- `f⁻¹(∅) = ∅`. -/
theorem diskPreimage_bot (f : C(M, N)) :
    (TopMfld.diskPreimage f).obj ⟨⊥, isDiskOpen_bot⟩ = ⊥ := by
  ext x
  change f x ∈ (⊥ : Opens N) ↔ x ∈ (⊥ : Opens M)
  simp

/-- For `f` constant at `p ∉ U`, `f⁻¹U = ∅`. -/
theorem diskPreimage_const_of_notMem (p : N) (U : N.IsDiskOpen.FullSubcategory)
    (hp : p ∉ U.obj) : (TopMfld.diskPreimage (ContinuousMap.const M p)).obj U = ⊥ := by
  ext x
  change p ∈ U.obj ↔ x ∈ (⊥ : Opens M)
  simp [hp]

/-- For `f` constant at `p ∈ U`, `f⁻¹U = M`. -/
theorem diskPreimage_const_of_mem (p : N) (U : N.IsDiskOpen.FullSubcategory)
    (hp : p ∈ U.obj) : (TopMfld.diskPreimage (ContinuousMap.const M p)).obj U = ⊤ := by
  ext x
  change p ∈ U.obj ↔ x ∈ (⊤ : Opens M)
  simp [hp]

/-- Agreement (`IsotopyDiscAlgebra`; AF *Factorization homology of topological
manifolds*, Definition 3.1: a disk algebra is a symmetric monoidal functor out of disks under `⊔`): a
`IsotopyDiscAlgebra` is strong symmetric monoidal for `⊔` and isotopy invariant. Each disjoint cover
`Z = X ⊔ Y` gives an isomorphism `F X ⊗ F Y ≅ F Z` (its `mul`), compatible with the braiding;
each empty `X` gives `𝟙 ≅ F X`; isotopic embeddings act equally.
Catalogue: qt-def-disk-b-n-algebra. -/
theorem discAlgebra_agreement {n : ℕ} {D : Type*} [Category D] (U : D ⥤ SmoothMfld n)
    [∀ X Y : D, TopologicalSpace (X ⟶ Y)] {C : Type*} [Category C] [MonoidalCategory C]
    [SymmetricCategory C] (A : IsotopyDiscAlgebra U C) :
    (∀ {X Y Z : D} (i : X ⟶ Z) (j : Y ⟶ Z) (h : IsotopyDiscAlgebra.IsDisjointCover U i j)
        (h' : IsotopyDiscAlgebra.IsDisjointCover U j i),
      ∃ e : A.toFunctor.obj X ⊗ A.toFunctor.obj Y ≅ A.toFunctor.obj Z,
        e.hom = A.mul i j h ∧ (β_ _ _).hom ≫ A.mul j i h' = e.hom) ∧
    (∀ X : D, IsEmpty (U.obj X).carrier → Nonempty (𝟙_ C ≅ A.toFunctor.obj X)) ∧
    (∀ {X Y : D} {f g : X ⟶ Y}, Joined f g → A.toFunctor.map f = A.toFunctor.map g) :=
  ⟨fun i j h h' ↦ haveI := A.isIso_mul i j h; ⟨asIso (A.mul i j h), rfl, A.mul_comm i j h h'⟩,
    fun X hX ↦ haveI := A.isIso_unit X hX; ⟨asIso (A.unit X hX)⟩, A.isotopy⟩

end DiskAlgebraSanity

