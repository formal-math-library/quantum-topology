import Canon.Lemmas.Manifold.FundamentalCycleClosed
import Canon.Lemmas.Manifold.LocalCyclePush
import Canon.Lemmas.Manifold.OrientationAlong
import Canon.Manifold.Orientation.Prod

/-!
# Fundamental cycles of a product with a finite set of points

For a closed oriented manifold `S` with a fundamental cycle `c` and a closed oriented manifold `M`
of dimension zero with a fundamental cycle `y` the copies of `c` at the points of `M`, weighted by
`y`, are a fundamental cycle of `S × M`.
-/

open Set Module CategoryTheory Simplicial AlgebraicTopology Manifold
open scoped ContDiff

noncomputable section

namespace ComplementaryLemmas.Clutching

/-- With a positive point as second factor the product orientation is that of the first factor. -/
theorem congr_prodUnique {E F : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F] [Unique F]
    (c : Basis (Fin (finrank ℝ F)) ℝ F) (x : _root_.Orientation ℝ E (Fin (finrank ℝ E))) :
    _root_.Orientation.congr (LinearEquiv.prodUnique (R := ℝ) (M := E) (M₂ := F)).symm x =
      _root_.Orientation.prod x c.orientation := by
  have h (b : Basis (Fin (finrank ℝ E)) ℝ E) :
      _root_.Orientation.congr (LinearEquiv.prodUnique (R := ℝ) (M := E) (M₂ := F)).symm
        b.orientation = _root_.Orientation.prod b.orientation c.orientation := by
    rw [_root_.Orientation.congr_basis_orientation, _root_.Orientation.prod_basis_orientation]
    congr 1
    refine Basis.eq_of_apply_eq fun k => ?_
    obtain ⟨i | j, rfl⟩ := (_root_.Orientation.finSumFinrankEquiv ℝ E F).surjective k
    · rw [Basis.reindex_apply, Basis.reindex_apply, Equiv.symm_apply_apply, Basis.prod_apply,
        Basis.map_apply]
      refine Prod.ext (congrArg b (Fin.ext ?_)) (Subsingleton.elim _ _)
      simp [_root_.Orientation.finSumFinrankEquiv]
    · exact absurd j.isLt (by simp [finrank_zero_of_subsingleton])
  rcases (finBasis ℝ E).orientation_eq_or_eq_neg x with rfl | rfl
  · exact h _
  · rw [_root_.Orientation.congr_neg, h, _root_.Orientation.prod_neg_left]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold J 1 M]

/-- The slice of a product at a point of the second factor. -/
def slice (S : Type) [TopologicalSpace S] (m : M) : C(S, S × M) :=
  ⟨fun x => (x, m), by fun_prop⟩

/-- The slice at a positive point preserves the orientation. -/
theorem preservesAt_slice [Subsingleton F] {o : Orientation I S} {o' : Orientation J M} (x : S)
    {m : M} {c : Basis (Fin (finrank ℝ F)) ℝ (TangentSpace J m)} (hc : c.orientation = o'.toFun m) :
    o.PreservesAt (o.prod o') (slice S m) x := by
  let _ : Unique F := ⟨⟨0⟩, fun _ => Subsingleton.elim _ _⟩
  refine ⟨(LinearEquiv.prodUnique (R := ℝ) (M := E) (M₂ := F)).symm, fun v => ?_, ?_⟩
  · rw [slice, ContinuousMap.coe_mk, mfderiv_prod_left]
    exact Prod.ext rfl (Subsingleton.elim _ _)
  · exact (congr_prodUnique (E := E) (F := F) c _).trans (congrArg (_root_.Orientation.prod _) hc)

/-- The point of a simplex of dimension zero. -/
def pointOf (σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋0⦌) : M :=
  SingularSimplex.toMap σ default

/-- The copies of a chain at the points of a chain of dimension zero. -/
def copies {n : ℕ} (c : singularChain S n) : singularChain M 0 →ₗ[ℤ] singularChain (S × M) n :=
  Finsupp.linearCombination ℤ fun σ => singularChainPush n (slice S (pointOf σ)) c

omit [IsManifold J 1 M] [FiniteDimensional ℝ F] in
/-- A manifold of dimension zero is discrete. -/
theorem discreteTopology_of_subsingleton [Subsingleton F] (J : ModelWithCorners ℝ F G) :
    DiscreteTopology M := by
  have : Subsingleton G := J.injective.subsingleton
  exact ChartedSpace.discreteTopology G M

/-- In a discrete space the boundary of a chain of dimension one is zero. -/
theorem singularChainBoundary_one_eq_zero {X : Type} [TopologicalSpace X] [DiscreteTopology X]
    (w : singularChain X 1) : singularChainBoundary X 1 w = 0 := by
  induction w using Finsupp.induction_linear with
  | zero => exact map_zero _
  | add u v hu hv => rw [map_add, hu, hv, add_zero]
  | single e k =>
    have h (i j : Fin 2) : (TopCat.toSSet.obj (TopCat.of X)).δ i e =
        (TopCat.toSSet.obj (TopCat.of X)).δ j e := by
      refine SingularSimplex.ext_toMap fun t => ?_
      exact PreconnectedSpace.constant inferInstance (SingularSimplex.toMap e).continuous
    rw [singularChainBoundary_single_succ, Fin.sum_univ_two, h 1 0]
    simp

omit [IsManifold J 1 M] [FiniteDimensional ℝ F] [ChartedSpace G M] in
/-- The copy of a chain at one point. -/
theorem copies_single {n : ℕ} (c : singularChain S n)
    (σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋0⦌) (k : ℤ) :
    copies c (Finsupp.single σ k) = k • singularChainPush n (slice S (pointOf σ)) c :=
  Finsupp.linearCombination_single _ _ _

/-- **The fundamental cycle of a product with points.** -/
theorem isFundamentalCycle_copies [Subsingleton F] [BoundarylessManifold I S] {o : Orientation I S}
    {o' : Orientation J M} {n : ℕ} {c : singularChain S n} (hc : IsFundamentalCycle o c)
    {y : singularChain M 0} (hy : IsFundamentalCycle o' y) :
    IsFundamentalCycle (o.prod o') (copies c y) := by
  have : DiscreteTopology M := discreteTopology_of_subsingleton J
  have h0 (y : singularChain M 0) : singularChainBoundary (S × M) n (copies c y) = 0 := by
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => rw [map_add, map_add, hu, hv, add_zero]
    | single σ k =>
      rw [copies_single, map_smul, singularChainBoundary_singularChainPush, hc.boundary_eq_zero,
        map_zero, smul_zero]
  refine isFundamentalCycle_iff.2 ⟨?_, h0 y ▸ Submodule.zero_mem _, fun p hp => ?_⟩
  · rw [finrank_prod, hc.1, finrank_zero_of_subsingleton, add_zero]
  obtain ⟨x, m⟩ := p
  have hint := (Set.ext_iff.1 (ModelWithCorners.interior_prod (I := I) (J := J)) (x, m)).1 hp
  obtain ⟨a, b, t₀, τ, w, u, k, hb, hor, ht₀, hsum, hτ, hu, hw⟩ := hy.2.2 m hint.2
  have hτm : pointOf τ = m := by
    refine (hτ default).2.trans ?_
    rw [Subsingleton.elim (∑ _, _) (extChartAt J m m), extChartAt_to_inv]
  have hy' : y = Finsupp.single τ k + u := by
    rw [singularChainBoundary_one_eq_zero, sub_sub, eq_comm, sub_eq_zero] at hw
    exact hw
  have hrel : HomologousRel {(x, m)}ᶜ (k • singularChainPush n (slice S m) c) (copies c y) := by
    refine ⟨0, copies c u, ?_, ?_⟩
    · refine Submodule.sum_mem _ fun σ hσ => Submodule.smul_mem _ _ ?_
      exact singularChainPush_mem_singularChainsIn_of_forall n (slice S (pointOf σ))
        (T := {(x, m)}ᶜ) (fun z hz =>
          (mem_singularChainsIn_iff u).1 hu σ hσ default (congrArg Prod.snd hz)) c
    · rw [hy', map_add, copies_single, hτm, map_zero]
      abel
  refine IsLocalCycleAt.of_homologousRel ?_ hrel
  have hinj (z : S) (h : slice S m z = slice S m x) : z = x := congrArg Prod.fst h
  have hd : MDifferentiableAt I (I.prod J) (slice S m) x :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  rcases hor with ⟨hbo, rfl⟩ | ⟨hbo, rfl⟩
  · rw [one_smul]
    exact IsLocalCycleAt.push hc.1 (slice S m) hint.1 hp hd (preservesAt_slice x hbo) hinj
      (hc.2.2 x hint.1)
  · have h1 := IsLocalCycleAt.push hc.1 (slice S m) hint.1 hp hd
      (preservesAt_slice (o' := -o') x hbo) hinj (hc.2.2 x hint.1)
    rw [neg_smul, one_smul]
    have h2 (a : _root_.Orientation ℝ E (Fin (finrank ℝ E)))
        (b : _root_.Orientation ℝ F (Fin (finrank ℝ F))) :
        _root_.Orientation.prod a b = -_root_.Orientation.prod a (-b) := by
      rw [_root_.Orientation.prod_neg_right, _root_.Orientation.neg_neg_eq]
    exact IsLocalCycleAt.neg_of_toFun_eq_neg (o := o.prod (-o')) (h2 (o.toFun x) (o'.toFun m)) h1

end ComplementaryLemmas.Clutching
