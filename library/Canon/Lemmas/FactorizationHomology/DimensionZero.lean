import Canon.FactorizationHomology.DiskOperad
import Canon.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.FullSubcomplex

/-!
# Finitary manifolds of dimension zero are disks

* `FactorizationHomology.IsFinitaryManifold.exists_homeomorph_of_zero`: a finitary manifold of
  dimension `0` is a finite discrete space, a disjoint union of finitely many points.
* `FactorizationHomology.diskOp_zero_eq_top`: in dimension `0` the simplicial subset of disks is
  all of `MfldOp 0`.
* `InfinityCat.isCoCartesianEdge_ι_of_eq_top`: the inclusion of a simplicial subset that is
  everything preserves coCartesian edges.
-/

universe u

open CategoryTheory SSet Simplicial Opposite TopologicalSpace

namespace InfinityCat

/-- If a simplicial subset `A` of `X` is all of `X`, then its inclusion sends the edges that
are coCartesian for the restriction of `p : X ⟶ S` to `A` to `p`-coCartesian edges. -/
theorem isCoCartesianEdge_ι_of_eq_top {X S : SSet.{u}} (p : X ⟶ S) (A : X.Subcomplex)
    (hA : A = ⊤) (e : (A : SSet.{u}) _⦋1⦌) (he : IsCoCartesianEdge (A.ι ≫ p) e) :
    IsCoCartesianEdge p (A.ι.app _ e) := by
  intro n σ₀ τ h hσ
  have hle : Subcomplex.range σ₀ ≤ A := hA ▸ le_top
  obtain ⟨σ, hσ₁, hσ₂⟩ := he n (Subcomplex.lift σ₀ hle) τ
    (by rw [← Category.assoc, Subcomplex.lift_ι, h])
    (Subtype.ext hσ)
  refine ⟨σ ≫ A.ι, ?_, by rw [Category.assoc, hσ₂]⟩
  rw [← Category.assoc, hσ₁, Subcomplex.lift_ι]

end InfinityCat

namespace FactorizationHomology

/-- A finitary manifold of dimension `0` is homeomorphic to a disjoint union of finitely many
points: each non-empty member of its cover is a point, so the space is finite and discrete. -/
theorem IsFinitaryManifold.exists_homeomorph_of_zero {M : Type u} [TopologicalSpace M]
    (hM : IsFinitaryManifold 0 M) :
    ∃ m : ℕ, Nonempty (M ≃ₜ Fin m × EuclideanSpace ℝ (Fin 0)) := by
  obtain ⟨-, k, U, hU, h⟩ := hM
  -- every member of the cover has at most one point
  have hsub : ∀ i, (U i : Set M).Subsingleton := by
    intro i x hx y hy
    have hne : (⋂ j ∈ ({i} : Finset (Fin k)), (U j : Set M)).Nonempty :=
      ⟨x, by simpa using hx⟩
    obtain ⟨e⟩ := h {i} (Finset.singleton_nonempty i) hne
    have hx' : x ∈ ⋂ j ∈ ({i} : Finset (Fin k)), (U j : Set M) := by simpa using hx
    have hy' : y ∈ ⋂ j ∈ ({i} : Finset (Fin k)), (U j : Set M) := by simpa using hy
    have := e.injective (Subsingleton.elim (e ⟨x, hx'⟩) (e ⟨y, hy'⟩))
    exact congrArg Subtype.val this
  have hcov : ∀ x : M, ∃ i, x ∈ U i := by
    intro x
    have hx : x ∈ (⨆ i, U i : Opens M) := hU ▸ Opens.mem_top x
    exact Opens.mem_iSup.1 hx
  choose c hc using hcov
  have hinj : Function.Injective c := fun x y hxy => hsub (c x) (hc x) (hxy ▸ hc y)
  have : Finite M := Finite.of_injective c hinj
  have : DiscreteTopology M := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro x
    have : ({x} : Set M) = U (c x) :=
      Set.Subset.antisymm (Set.singleton_subset_iff.2 (hc x))
        fun y hy => hsub (c x) hy (hc x)
    rw [this]
    exact (U (c x)).isOpen
  have : DiscreteTopology (EuclideanSpace ℝ (Fin 0)) := Subsingleton.discreteTopology
  exact ⟨Nat.card M, ⟨Homeomorph.ofDiscrete
    ((Finite.equivFin M).trans (Equiv.prodUnique (Fin (Nat.card M)) _).symm)⟩⟩

/-- In dimension `0` every finite family of finitary manifolds is a family of disks: the
simplicial subset `DiskOp 0` is all of `MfldOp 0`. -/
theorem diskOp_zero_eq_top : DiskOp.{u} 0 = ⊤ := by
  refine top_unique ?_
  rintro Δ x - v
  exact fun i => ((MfldOp.family _).2 i).2.exists_homeomorph_of_zero

end FactorizationHomology
