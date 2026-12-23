/-
The fundamental class of a closed oriented smooth manifold is that of its orientation in local
homology.
-/
import Canon.Lemmas.Bordism.FundamentalClass
import Canon.Lemmas.Export.LocalDegreeAbsolute
import Canon.Lemmas.Export.LocalDegreePreserves
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Lemmas.Manifold.OrientationAlong
import Canon.Lemmas.SingularHomology.TorusDegree

/-!
# Fundamental classes of smooth and of topological orientations

A closed smooth manifold can be oriented by its tangent spaces, and it then has the fundamental
class `BordismB.ClosedOrientedManifold.fundamentalClass`, the class of the cycles made of small
positive simplices.  It can also be oriented by generators of the groups `H_m(M, M ∖ {x}; ℤ)`, and
a fundamental class is then a class that induces these generators
(`Export.Manifold.IsFundamentalClass`).  The two kinds of orientation correspond to each other one
to one, in every dimension, and corresponding orientations have the same fundamental class.

## Main results

* `Checks.FundamentalOrientation.existsUnique_rOrientation`: the generators that belong to an
  orientation of the tangent spaces.
* `Checks.FundamentalOrientation.isFundamentalClass_iff`: they have one fundamental class.
* `Checks.FundamentalOrientation.existsUnique_orientation`: the orientation of the tangent spaces
  that belongs to given generators.
-/

open CategoryTheory Simplicial Opposite Module AlgebraicTopology Set Manifold TopManifold
open scoped Manifold Topology

noncomputable section

namespace Checks.FundamentalOrientation

section Points

variable {X : Type} [TopologicalSpace X]

/-- The point `x` generates the homology of degree zero of `X` modulo the complement of `x`. -/
theorem span_relChainClass_single {x : X} {σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋0⦌}
    (hσ : ∀ t, SingularSimplex.toMap σ t = x) :
    Submodule.span ℤ {relChainClass ({x}ᶜ : Set X) 0 (Finsupp.single σ 1)} = ⊤ := by
  classical
  have hb : ∀ c : singularChain X 0,
      singularChainBoundary X 0 c ∈ singularChainsIn X ({x}ᶜ : Set X) (0 - 1) :=
    fun c => Submodule.zero_mem _
  rw [eq_top_iff]
  rintro κ -
  obtain ⟨y, -, rfl⟩ := exists_cycleClass ℤ 0 κ
  obtain ⟨z, rfl⟩ := toRelativeChain_surjective _ 0 y
  have hz : HomologousRel ({x}ᶜ : Set X) (z σ • Finsupp.single σ 1) z := by
    refine ⟨0, z - z σ • Finsupp.single σ 1, (mem_singularChainsIn_iff _).2 fun τ hτ t ht => ?_, ?_⟩
    · obtain rfl : τ = σ := SingularSimplex.ext_toMap fun s => by
        rw [hσ s, Subsingleton.elim s t]
        exact ht
      rw [Finsupp.mem_support_iff, Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.single_eq_same,
        smul_eq_mul, mul_one, sub_self] at hτ
      exact hτ rfl
    · rw [map_zero]
      abel
  refine Submodule.mem_span_singleton.2 ⟨z σ, ?_⟩
  refine ((int_smul_eq_zsmul _ _ _).trans (relChainClass_zsmul (n := 0) (hb _) _).symm).trans ?_
  exact relChainClass_eq_of_homologousRel (n := 0) (hb _) hz

/-- Cycles modulo a subset with the same class are homologous modulo it, in every degree. -/
theorem homologousRel_of_relChainClass_eq {S : Set X} {n : ℕ} {z z' : singularChain X n}
    (hz : singularChainBoundary X n z ∈ singularChainsIn X S (n - 1))
    (hz' : singularChainBoundary X n z' ∈ singularChainsIn X S (n - 1))
    (h : relChainClass S n z = relChainClass S n z') : HomologousRel S z z' := by
  obtain ⟨w, hw⟩ := (cycleClass_eq_cycleClass_iff ℤ n _ _
    (isCycle_toRelativeChain hz) (isCycle_toRelativeChain hz')).1 h
  obtain ⟨v, rfl⟩ := toRelativeChain_surjective S (n + 1) w
  rw [← toRelativeChain_singularChainBoundary, ← map_sub, ← sub_eq_zero, ← map_sub,
    toRelativeChain_eq_zero_iff] at hw
  have key : ∀ a b c : singularChain X n, -a = c - b - (a - (b - c)) := fun a b c => by abel
  exact ⟨-v, _, hw, (map_neg _ v).trans (key _ z z')⟩

/-- A finite chain which gives a cycle has no boundary. -/
theorem boundary_eq_zero_of_isCycle {n : ℕ} {c : singularChain X n}
    (h : IsCycle ℤ (singularChainComplexB ℤ X) n ((singularChainLinearEquivFinsupp ℤ X n).symm c)) :
    singularChainBoundary X n c = 0 := by
  cases n with
  | zero => rfl
  | succ j =>
    rw [isCycle_succ_iff, ← singularChainLinearEquivFinsupp_symm_singularChainBoundary] at h
    exact (LinearEquiv.map_eq_zero_iff _).1 h

end Points

section Cycles

variable {M : Type} [TopologicalSpace M] [T2Space M]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [ChartedSpace H M] [IsManifold I 1 M] [BoundarylessManifold I M]

/-- The class of a fundamental cycle at a point generates the local homology, in every
dimension. -/
theorem span_relChainClass {o : Manifold.Orientation I M} {n : ℕ} {z : singularChain M n}
    (hz : IsFundamentalCycle o z) (x : M) :
    Submodule.span ℤ {relChainClass ({x}ᶜ : Set M) n z} = ⊤ := by
  cases n with
  | succ j => exact hz.span_relChainClass x
  | zero =>
    obtain ⟨a, b, t₀, τ, w, u, c, -, hor, -, hsum, hτ, hu, hw⟩ :=
      hz.2.2 x BoundarylessManifold.isInteriorPoint
    have hb : ∀ c : singularChain M 0,
        singularChainBoundary M 0 c ∈ singularChainsIn M ({x}ᶜ : Set M) (0 - 1) :=
      fun c => Submodule.zero_mem _
    have hx : ∀ t, SingularSimplex.toMap τ t = x := fun t => by
      rw [Subsingleton.elim t t₀]
      refine ((hτ t₀).2).trans ?_
      rw [hsum]
      exact (extChartAt I x).left_inv (mem_extChartAt_source x)
    have h := span_relChainClass_single hx
    have h1 : relChainClass ({x}ᶜ : Set M) 0 (Finsupp.single τ c) =
        relChainClass ({x}ᶜ : Set M) 0 z :=
      relChainClass_eq_of_homologousRel (n := 0) (hb _) ⟨w, u, hu, hw⟩
    rw [← h1]
    rcases hor with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact h
    · have h2 := relChainClass_zsmul (n := 0) (hb (Finsupp.single τ 1)) (-1)
      rw [Finsupp.smul_single, smul_eq_mul, mul_one, neg_one_zsmul] at h2
      rw [h2, ← Set.neg_singleton, Submodule.span_neg]
      exact h

variable (I) in
include I in
omit [IsManifold I 1 M] in
/-- Two generators of the local homology of a manifold of dimension `n` are equal or opposite, and
never both. -/
theorem eq_or_eq_neg {n : ℕ} (hn : finrank ℝ E = n) {x : M}
    {κ κ' : homologyAlong ℤ ({x} : Set M) n} (hκ : Submodule.span ℤ {κ} = ⊤)
    (hκ' : Submodule.span ℤ {κ'} = ⊤) : (κ' = κ ∨ κ' = -κ) ∧ -κ ≠ κ := by
  subst hn
  have hx : I.IsInteriorPoint x := BoundarylessManifold.isInteriorPoint
  exact ⟨eq_or_eq_neg_of_span_eq_top hx hκ hκ', neg_ne_self_of_span_eq_top hx hκ⟩

/-- An orientation can be changed at the points where two locally consistent families of generators
differ. -/
theorem exists_orientation (o : Manifold.Orientation I M) {n : ℕ} (hn : finrank ℝ E = n)
    {κ μ : ∀ x : M, homologyAlong ℤ ({x} : Set M) n} (hκ : ∀ x, Submodule.span ℤ {κ x} = ⊤)
    (hμ : ∀ x, Submodule.span ℤ {μ x} = ⊤) (hκc : IsLocallyConsistent ℤ n κ)
    (hμc : IsLocallyConsistent ℤ n μ) :
    ∃ o' : Manifold.Orientation I M, ∀ x, o'.toFun x = o.toFun x ∧ μ x = κ x ∨
      o'.toFun x = -o.toFun x ∧ μ x = -κ x := by
  classical
  refine ⟨⟨fun x => if μ x = κ x then o.toFun x else -o.toFun x, fun x₀ => ?_⟩, fun x => ?_⟩
  · obtain ⟨U, hU, hx₀, z, hz⟩ := hμc x₀
    obtain ⟨U', hU', hx₀', z', hz'⟩ := hκc x₀
    obtain ⟨e, he⟩ := (Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph I x₀).1
      BoundarylessManifold.isInteriorPoint
    filter_upwards [homologyAlong.eventually_restrict_eq_iff ℤ e he (hU.mem_nhds hx₀)
      (hU'.mem_nhds hx₀') z z', hU.mem_nhds hx₀, hU'.mem_nhds hx₀', o.locally_const x₀]
      with x hx hxU hxU' hA
    obtain ⟨A, hA, hAo⟩ := hA
    have h := hx hxU hxU'
    rw [hz x hxU, hz' x hxU', hz x₀ hx₀, hz' x₀ hx₀'] at h
    refine ⟨A, hA, ?_⟩
    by_cases h0 : μ x₀ = κ x₀
    · rw [if_pos h0, if_pos (h.2 h0), hAo]
    · rw [if_neg h0, if_neg fun k => h0 (h.1 k), _root_.Orientation.map_neg, hAo]
  · by_cases h0 : μ x = κ x
    · exact Or.inl ⟨if_pos h0, h0⟩
    · exact Or.inr ⟨if_neg h0, (eq_or_eq_neg I hn (hκ x) (hμ x)).1.resolve_left h0⟩

omit [T2Space M] [FiniteDimensional ℝ E] in
/-- Where two orientations agree the classes of their fundamental cycles are equal, and where they
differ these classes are opposite. -/
theorem relChainClass_eq {o o' : Manifold.Orientation I M} {n : ℕ} {z z' : singularChain M n}
    (hz : IsFundamentalCycle o z) (hz' : IsFundamentalCycle o' z') (x : M) :
    (o'.toFun x = o.toFun x →
      relChainClass ({x}ᶜ : Set M) n z' = relChainClass ({x}ᶜ : Set M) n z) ∧
    (o'.toFun x = -o.toFun x →
      relChainClass ({x}ᶜ : Set M) n z' = -relChainClass ({x}ᶜ : Set M) n z) := by
  have hx : I.IsInteriorPoint x := BoundarylessManifold.isInteriorPoint
  have h0 : IsLocalCycleAt o z x := hz.2.2 x hx
  have h1 : IsLocalCycleAt o' z' x := hz'.2.2 x hx
  have hb : singularChainBoundary M n z' ∈ singularChainsIn M ({x}ᶜ : Set M) (n - 1) := by
    rw [hz'.boundary_eq_zero]
    exact Submodule.zero_mem _
  have hb' : singularChainBoundary M n z ∈ singularChainsIn M ({x}ᶜ : Set M) (n - 1) := by
    rw [hz.boundary_eq_zero]
    exact Submodule.zero_mem _
  refine ⟨fun ho => relChainClass_eq_of_homologousRel hb ?_, fun ho => ?_⟩
  · unfold IsLocalCycleAt at h1
    rw [ho] at h1
    exact IsLocalCycleAt.homologousRel hz.1 hx h1 h0
  · rw [relChainClass_eq_of_homologousRel hb
      (h1.homologousRel hz.1 hx (h0.neg_of_toFun_eq_neg ho)), ← neg_one_zsmul z,
      relChainClass_zsmul hb', neg_one_zsmul]

end Cycles

open Export.Manifold BordismB

variable {m : ℕ}

/-- The class of a cycle induces the generators of `μ` exactly when the cycle represents them at
every point. -/
theorem isFundamentalClass_cycleClass_iff {M : Type} [TopologicalSpace M]
    {z : singularChain M m} (hz : singularChainBoundary M m z = 0) (μ : ROrientation ℤ m M) :
    IsFundamentalClass μ (cycleClass ℤ (singularChainComplexB ℤ M) m
        ((singularChainLinearEquivFinsupp ℤ M m).symm z)) ↔
      ∀ x, relChainClass ({x}ᶜ : Set M) m z = (μ.toFun x).val := by
  have hcyc := isCycle_singularChainLinearEquivFinsupp_symm z hz
  have h1 : (Export.toAlong m M).hom (cycleClass ℤ (singularChainComplexB ℤ M) m
      ((singularChainLinearEquivFinsupp ℤ M m).symm z)) = relChainClass (univ : Set M)ᶜ m z := by
    rw [Export.toAlong, ModuleCat.hom_comp, LinearMap.comp_apply,
      homologyMap_cycleClass ℤ _ _ _ hcyc,
      relativeHomology.fromAbsolute_cycleClass ℤ _ _ _ _ _ (isCycle_map ℤ _ _ _ hcyc)]
    rfl
  refine (Export.isFundamentalClass_iff_restrict μ _).trans (forall_congr' fun x => ?_)
  rw [h1, restrict_relChainClass]
  rw [hz]
  exact Submodule.zero_mem _

/-- The fundamental class induces the generators of `μ` exactly when a fundamental cycle
represents them at every point. -/
theorem isFundamentalClass_iff_relChainClass (Y : ClosedOrientedManifold m)
    {z : singularChain Y.carrier m} (hz : IsFundamentalCycle Y.orientation z)
    (μ : ROrientation ℤ m Y.carrier) :
    IsFundamentalClass μ Y.fundamentalClass ↔
      ∀ x, relChainClass ({x}ᶜ : Set Y.carrier) m z = (μ.toFun x).val :=
  (iff_of_eq (congrArg (IsFundamentalClass μ) (Y.fundamentalClass_eq_cycleClass hz))).trans
    (isFundamentalClass_cycleClass_iff hz.boundary_eq_zero μ)

/-- Families of generators with the same members are equal. -/
theorem rOrientation_ext {M : Type} [TopologicalSpace M] {μ ν : ROrientation ℤ m M}
    (h : ∀ x, (μ.toFun x).val = (ν.toFun x).val) : μ = ν := by
  obtain ⟨f, hf⟩ := μ
  obtain ⟨g, hg⟩ := ν
  congr 1
  funext x
  have hx : (f x).val = (g x).val := h x
  generalize f x = a at hx ⊢
  generalize g x = b at hx ⊢
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  obtain rfl : a = b := hx
  rfl

/-- **The generators of an orientation of the tangent spaces.** The fundamental class of a closed
oriented smooth manifold is a fundamental class for exactly one orientation by generators of the
local homology groups. -/
theorem existsUnique_rOrientation (Y : ClosedOrientedManifold m) :
    ∃! μ : ROrientation ℤ m Y.carrier, IsFundamentalClass μ Y.fundamentalClass := by
  obtain ⟨y⟩ := FundamentalCycle.nonempty Y
  have hy := y.isFundamentalCycle
  have hb : singularChainBoundary Y.carrier m y.chain ∈
      singularChainsIn Y.carrier (univ : Set Y.carrier)ᶜ (m - 1) := by
    rw [hy.boundary_eq_zero]
    exact Submodule.zero_mem _
  refine ⟨⟨fun x => ⟨relChainClass {x}ᶜ m y.chain, span_relChainClass hy x⟩, fun x =>
      ⟨univ, isOpen_univ, mem_univ x, relChainClass univᶜ m y.chain, fun x' _ => ?_, fun x' _ =>
        restrict_relChainClass _ hb⟩⟩,
    (isFundamentalClass_iff_relChainClass Y hy _).2 fun _ => rfl, fun μ hμ =>
      rOrientation_ext fun x => ((isFundamentalClass_iff_relChainClass Y hy _).1 hμ x).symm⟩
  rw [restrict_relChainClass _ hb]
  exact span_relChainClass hy x'

/-- **They have one fundamental class.** For these generators the fundamental class of the oriented
manifold is the only class which induces them. -/
theorem isFundamentalClass_iff (Y : ClosedOrientedManifold m) {μ : ROrientation ℤ m Y.carrier}
    (hμ : IsFundamentalClass μ Y.fundamentalClass)
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of Y.carrier)) :
    IsFundamentalClass μ z ↔ z = Y.fundamentalClass := by
  refine ⟨fun h => ?_, fun h => h ▸ hμ⟩
  obtain ⟨y⟩ := FundamentalCycle.nonempty Y
  have hy := y.isFundamentalCycle
  obtain ⟨c, hc, rfl⟩ := exists_cycleClass ℤ m
    (K := singularChainComplexB ℤ Y.carrier) z
  obtain ⟨c, rfl⟩ := (singularChainLinearEquivFinsupp ℤ Y.carrier m).symm.surjective c
  have hcb := boundary_eq_zero_of_isCycle hc
  refine (Y.cycleClass_eq_fundamentalClass_iff hcb).2 ⟨hy.1, ?_, fun x hx => ?_⟩
  · rw [hcb]
    exact Submodule.zero_mem _
  · have h1 : IsLocalCycleAt Y.orientation y.chain x := hy.2.2 x hx
    refine h1.of_homologousRel (homologousRel_of_relChainClass_eq ?_ ?_
      (((isFundamentalClass_iff_relChainClass Y hy μ).1 hμ x).trans
        ((isFundamentalClass_cycleClass_iff hcb μ).1 h x).symm))
    · rw [hy.boundary_eq_zero]
      exact Submodule.zero_mem _
    · rw [hcb]
      exact Submodule.zero_mem _

/-- **The orientation of the tangent spaces of a family of generators.** On a closed smooth
manifold every orientation by generators of the local homology groups has the fundamental class of
exactly one orientation of the tangent spaces. -/
theorem existsUnique_orientation (Y : ClosedOrientedManifold m) (μ : ROrientation ℤ m Y.carrier) :
    ∃! o : Manifold.Orientation (𝓡 m) Y.carrier,
      IsFundamentalClass μ { Y with orientation := o }.fundamentalClass := by
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin m)) = m := finrank_euclideanSpace_fin
  -- the fundamental cycles of an orientation, at the points
  have key : ∀ o : Manifold.Orientation (𝓡 m) Y.carrier, ∃ z : singularChain Y.carrier m,
      IsFundamentalCycle o z ∧ (IsFundamentalClass μ { Y with orientation := o }.fundamentalClass ↔
        ∀ x, relChainClass ({x}ᶜ : Set Y.carrier) m z = (μ.toFun x).val) := fun o => by
    obtain ⟨y⟩ := FundamentalCycle.nonempty { Y with orientation := o }
    exact ⟨y.chain, y.isFundamentalCycle,
      isFundamentalClass_iff_relChainClass _ y.isFundamentalCycle μ⟩
  obtain ⟨ν, hν, -⟩ := existsUnique_rOrientation Y
  obtain ⟨y⟩ := FundamentalCycle.nonempty Y
  have hy := y.isFundamentalCycle
  have hνy := (isFundamentalClass_iff_relChainClass Y hy ν).1 hν
  obtain ⟨o, ho⟩ := exists_orientation Y.orientation hn (fun x => (ν.toFun x).span_eq_top)
    (fun x => (μ.toFun x).span_eq_top) (Export.isLocallyConsistent_toFun ν)
    (Export.isLocallyConsistent_toFun μ)
  obtain ⟨z, hz, hiff⟩ := key o
  have hμz : ∀ x, relChainClass ({x}ᶜ : Set Y.carrier) m z = (μ.toFun x).val := fun x => by
    rcases ho x with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [(relChainClass_eq hy hz x).1 h1, hνy, h2]
    · rw [(relChainClass_eq hy hz x).2 h1, hνy, h2]
  refine ⟨o, hiff.2 hμz, fun o' ho' => ?_⟩
  obtain ⟨z', hz', hiff'⟩ := key o'
  obtain ⟨f, hf⟩ := o
  obtain ⟨f', hf'⟩ := o'
  congr 1
  funext x
  have hor : ∀ ω ω' : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin m))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))), ω = ω' ∨ ω = -ω' :=
    fun ω ω' => ω.eq_or_eq_neg ω' (by simp)
  refine (hor (f' x) (f x)).resolve_right fun h => ?_
  refine (eq_or_eq_neg (𝓡 m) hn (μ.toFun x).span_eq_top (μ.toFun x).span_eq_top).2 ?_
  rw [← hμz x, ← (relChainClass_eq hz hz' x).2 h, hiff'.1 ho' x, hμz x]

end Checks.FundamentalOrientation
