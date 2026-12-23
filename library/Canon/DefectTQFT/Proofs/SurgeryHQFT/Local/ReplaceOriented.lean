/-
Replacing one system of a model ball by another keeps the orientation.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.FiveCoordinates
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.Map
import Canon.Lemmas.Bordism.FundamentalCycleBoundary
import Canon.Lemmas.Duality.ConvexChart
import Canon.Lemmas.Manifold.SphereFundamentalCycle
import Canon.Lemmas.SingularCohomology.Simplex

/-!
# The orientation after a replacement

The boundary of the chain of a system consists of its free faces, so two systems of a model ball
have the same boundary.  When the ball is contractible their difference bounds in it, and a system
made from an oriented one by the replacement is oriented.

## Main results

* `DefectTQFT.TetraSystem.boundary_chain`: the boundary of the chain of a system.
* `DefectTQFT.ModelBall.isOriented_of_replace`: the orientation after a replacement.
-/

open Set Function AlgebraicTopology CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace DefectTQFT

namespace TetraSystem

variable {W : Type} [TopologicalSpace W] {B : Set W}

/-- A face as a singular triangle. -/
def triangle (T : TetraSystem W B) (a : Fin T.card × Fin 4) : C(stdSimplex ℝ (Fin 3), W) :=
  (T.cell a.1).comp ⟨stdSimplex.map a.2.succAbove, stdSimplex.continuous_map _⟩

/-- **The boundary of the chain of a system** consists of its free faces, each with the sign of its
dual strand. -/
theorem boundary_chain (T : TetraSystem W B) :
    singularChainBoundary W 3 T.chain =
      ∑ a ∈ Finset.univ.filter fun a => T.mate a = none,
        Finsupp.single (SingularSimplex.ofMap (T.triangle a))
          (if T.outgoing a then (1 : ℤ) else -1) := by
  classical
  set f : Fin T.card × Fin 4 → singularChain W 2 := fun a =>
    Finsupp.single (SingularSimplex.ofMap (T.triangle a)) (if T.outgoing a then (1 : ℤ) else -1)
  have hsum : singularChainBoundary W 3 T.chain = ∑ a, f a := by
    rw [chain, map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [singularChainBoundary_single_eq_sum_single]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [SingularSimplex.δ_ofMap]
    refine congrArg₂ Finsupp.single rfl ?_
    fin_cases j <;> cases h : T.positive t <;>
      simp [outgoing, DualModel.isUpper, h]
  rw [hsum, ← Finset.sum_filter_add_sum_filter_not Finset.univ fun a => T.mate a = none]
  refine add_eq_left.2 ?_
  refine Finset.sum_involution (fun a ha => (T.mate a).get
    (Option.isSome_iff_ne_none.2 (Finset.mem_filter.1 ha).2)) (fun a ha => ?_)
    (fun a ha _ h => ?_) (fun a ha => ?_) fun a ha => ?_
  all_goals obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (Finset.mem_filter.1 ha).2
  · simp only [hb, Option.get_some, f]
    have htri : T.triangle b = T.triangle a := ContinuousMap.ext fun q => (T.cell_face a b hb q).symm
    rw [htri, T.outgoing_mate hb, ← Finsupp.single_add]
    cases T.outgoing b <;> simp
  · simp only [hb, Option.get_some] at h
    exact T.mate_ne a (h ▸ hb)
  · simp [hb, T.mate_symm a b hb]
  · simp [hb, T.mate_symm a b hb]

end TetraSystem

namespace ModelBall

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {ι : Type}
  {n : ℕ} (M : ModelBall C ι n)

/-- Two systems of a model ball have the same boundary. -/
theorem boundary_chain_eq (i i' : ι) :
    singularChainBoundary M.space 3 (M.system i).chain =
      singularChainBoundary M.space 3 (M.system i').chain := by
  classical
  have key : ∀ j, singularChainBoundary M.space 3 (M.system j).chain =
      ∑ x : Fin n, Finsupp.single (SingularSimplex.ofMap ((M.system j).triangle (M.outer j x)))
        (if (M.system j).outgoing (M.outer j x) then (1 : ℤ) else -1) := fun j => by
    rw [TetraSystem.boundary_chain]
    refine (Finset.sum_bij (fun x _ => M.outer j x)
      (fun x _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, (M.mate_eq_none_iff j _).2 ⟨x, rfl⟩⟩)
      (fun x _ y _ h => M.outer_injective j h) (fun a ha => ?_) fun x _ => rfl).symm
    obtain ⟨x, hx⟩ := (M.mate_eq_none_iff j a).1 (Finset.mem_filter.1 ha).2
    exact ⟨x, Finset.mem_univ _, hx⟩
  rw [key, key]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [M.outgoing_outer i i' x,
    show (M.system i).triangle (M.outer i x) = (M.system i').triangle (M.outer i' x) from
      ContinuousMap.ext (M.cell_outer i i' x)]

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 3) W]
  [IsManifold (𝓡∂ 3) ∞ W] {B : Set W} {o : Manifold.Orientation (𝓡∂ 3) W}

/-- **A replacement in an oriented system is oriented**, for a contractible ball. -/
theorem isOriented_of_replace [ContractibleSpace M.space] {T T' : TetraSystem W B}
    (hT : T.IsOriented o) (embed : C(M.space, W)) {i₀ i : ι} {m : ℕ}
    {inner₀ : Fin (M.system i₀).card ↪ Fin T.card} {outside₀ : Fin m ↪ Fin T.card}
    {inner : Fin (M.system i).card ↪ Fin T'.card} {outside : Fin m ↪ Fin T'.card}
    (range_outside₀ : range outside₀ = (range inner₀)ᶜ)
    (range_outside : range outside = (range inner)ᶜ)
    (cell_inner₀ : ∀ t y, T.cell (inner₀ t) y = embed ((M.system i₀).cell t y))
    (cell_inner : ∀ t y, T'.cell (inner t) y = embed ((M.system i).cell t y))
    (positive_inner₀ : ∀ t, T.positive (inner₀ t) = (M.system i₀).positive t)
    (positive_inner : ∀ t, T'.positive (inner t) = (M.system i).positive t)
    (cell_outside : ∀ x, T'.cell (outside x) = T.cell (outside₀ x))
    (positive_outside : ∀ x, T'.positive (outside x) = T.positive (outside₀ x)) :
    T'.IsOriented o := by
  classical
  have split : ∀ {R : TetraSystem W B} {j : ι} (inn : Fin (M.system j).card ↪ Fin R.card)
      (out : Fin m ↪ Fin R.card), range out = (range inn)ᶜ →
      (∀ t y, R.cell (inn t) y = embed ((M.system j).cell t y)) →
      (∀ t, R.positive (inn t) = (M.system j).positive t) →
      R.chain = singularChainPush 3 embed (M.system j).chain +
        ∑ x, Finsupp.single (SingularSimplex.ofMap (R.cell (out x)))
          (if R.positive (out x) then (-1 : ℤ) else 1) := by
    intro R j inn out hr hc hp
    have hu : (Finset.univ : Finset (Fin R.card)) =
        Finset.univ.map inn ∪ Finset.univ.map out := by
      ext t
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_map, true_and, true_iff]
      by_cases ht : t ∈ range inn
      · exact Or.inl ht
      · exact Or.inr (hr.symm.subset ht)
    rw [TetraSystem.chain, hu, Finset.sum_union (Finset.disjoint_left.2 fun t h h' => by
      obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 h
      obtain ⟨b, -, hb⟩ := Finset.mem_map.1 h'
      exact hr.subset ⟨b, hb⟩ ⟨a, rfl⟩), Finset.sum_map, Finset.sum_map, TetraSystem.chain,
      map_sum]
    refine congrArg (· + _) (Finset.sum_congr rfl fun t _ => ?_)
    rw [singularChainPush_single_ofMap, hp, show R.cell (inn t) = embed.comp ((M.system j).cell t)
      from ContinuousMap.ext (hc t)]
  have : ContractibleSpace (univ : Set M.space) := (Homeomorph.Set.univ M.space).contractibleSpace
  obtain ⟨w, -, hw⟩ := exists_boundary_eq_of_contractibleSpace (S := (univ : Set M.space))
    (z := (M.system i).chain - (M.system i₀).chain) (k := 2)
    ((mem_singularChainsIn_iff _).2 fun _ _ _ => mem_univ _)
    (by rw [map_sub, M.boundary_chain_eq i i₀, sub_self])
  have e : T'.chain = T.chain + singularChainBoundary W 4 (singularChainPush 4 embed w) := by
    rw [singularChainBoundary_singularChainPush, hw, map_sub, split inner outside range_outside
      cell_inner positive_inner, split inner₀ outside₀ range_outside₀ cell_inner₀ positive_inner₀]
    simp only [cell_outside, positive_outside]
    abel
  show Manifold.IsFundamentalCycle o T'.chain
  rw [e]
  exact hT.add_singularChainBoundary _ rfl

end ModelBall

end DefectTQFT

end
