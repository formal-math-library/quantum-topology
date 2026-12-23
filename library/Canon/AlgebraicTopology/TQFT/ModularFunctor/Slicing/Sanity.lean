import Canon.AlgebraicTopology.TQFT.ModularFunctor.Slicing
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Slicing.Witnesses.CubedRadius
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Slicing.Witnesses.Equivalence
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Slicing.Witnesses.Slices
import Canon.Lemmas.ComplementaryLemmas.Slicing.Ends
import Canon.Lemmas.ComplementaryLemmas.Slicing.HalfSpace

/-!
# Tests for Morse functions, slices and slicings

Smoothings, Morse functions, slicing functions and slices do not depend on the triangulation by
which a piecewise linear 3-manifold is given. The closed unit ball, given as a single tetrahedron,
has itself as a smoothing, but no longer when the radius is changed to its cube. The height is a
Morse function and a slicing function on the ball; the ball is a `0`-handle from the empty surface
to its whole boundary, and a trivial slice between two discs of its boundary. The coordinate `x₀` on
the half-space has a critical point of type `B0` but is not a Morse function. A slice has no end
that is a point.
-/

open Set Topology Manifold PLManifold
open scoped Manifold ContDiff

noncomputable section

local notation "𝓗" => EuclideanHalfSpace 3
local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

namespace SlicingSanity

/-- The coordinate `x₀ : ℍ³ → ℝ`, increasing into `ℍ³`. -/
def coordZero : 𝓗 → ℝ := fun x => x.1 0

theorem eqOn_written_coordZero (x : 𝓗) :
    EqOn (writtenInExtChartAt (𝓡∂ 3) 𝓘(ℝ) x coordZero) (EuclideanSpace.proj (0 : Fin 3))
      (range (𝓡∂ 3)) := by
  rintro _ ⟨y, rfl⟩
  change coordZero ((𝓡∂ 3).symm ((𝓡∂ 3) y)) = _
  rw [(𝓡∂ 3).left_inv]
  rfl

theorem mfderiv_coordZero (x : 𝓗) :
    mfderiv (𝓡∂ 3) 𝓘(ℝ) coordZero x = EuclideanSpace.proj (0 : Fin 3) := by
  have hx : (extChartAt (𝓡∂ 3) x) x ∈ range (𝓡∂ 3) := ⟨x, rfl⟩
  have hd : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ) coordZero x :=
    (mdifferentiableAt_iff _ _).2 ⟨((EuclideanSpace.proj (0 : Fin 3)).continuous.comp
      continuous_subtype_val).continuousAt,
      (EuclideanSpace.proj (0 : Fin 3)).differentiableWithinAt.congr
        (fun y hy => eqOn_written_coordZero x hy) (eqOn_written_coordZero x hx)⟩
  rw [hd.mfderiv, fderivWithin_congr' (eqOn_written_coordZero x) hx]
  exact (EuclideanSpace.proj (0 : Fin 3)).fderivWithin ((𝓡∂ 3).uniqueDiffOn _ hx)

theorem hessian_coordZero (x : 𝓗) : hessian (𝓡∂ 3) coordZero x = 0 := by
  have hx : (extChartAt (𝓡∂ 3) x) x ∈ range (𝓡∂ 3) := ⟨x, rfl⟩
  have h : EqOn (fderivWithin ℝ (writtenInExtChartAt (𝓡∂ 3) 𝓘(ℝ) x coordZero) (range (𝓡∂ 3)))
      (fun _ => EuclideanSpace.proj (0 : Fin 3)) (range (𝓡∂ 3)) := fun y hy => by
    rw [fderivWithin_congr' (eqOn_written_coordZero x) hy]
    exact (EuclideanSpace.proj (0 : Fin 3)).fderivWithin ((𝓡∂ 3).uniqueDiffOn _ hy)
  change fderivWithin ℝ _ _ _ = 0
  rw [fderivWithin_congr' h hx, fderivWithin_const_apply]

theorem mem_boundary_of_coord_eq_zero (y : 𝓗) (hy : y.1 0 = 0) : y ∈ (𝓡∂ 3).boundary 𝓗 := by
  change extChartAt (𝓡∂ 3) y y ∈ frontier (range (𝓡∂ 3))
  rw [frontier_range_modelWithCornersEuclideanHalfSpace]
  exact hy.symm

theorem isStratumCriticalPoint_coordZero (y : 𝓗) (hy : y.1 0 = 0) :
    IsStratumCriticalPoint coordZero y := fun v hv => by
  rw [mfderiv_coordZero]
  exact hv (mem_boundary_of_coord_eq_zero y hy)

/-- Test (Walker's letters): `x₀` on `ℍ³` has a boundary critical point at `0` with `grad x₀`
pointing into `ℍ³`, of type `B0`. -/
theorem hasCriticalPointType_coordZero :
    HasCriticalPointType coordZero (0 : 𝓗) (.bottom 0) := by
  refine ⟨mem_boundary_of_coord_eq_zero 0 rfl, isStratumCriticalPoint_coordZero 0 rfl, ?_, ?_⟩
  · have hS : {n | ∃ V : Submodule ℝ 𝔼, (V : Set 𝔼) ⊆ stratumTangent (0 : 𝓗) ∧
        Module.finrank ℝ V = n ∧ ∀ v ∈ V, v ≠ 0 → hessian (𝓡∂ 3) coordZero 0 v v < 0} = {0} := by
      ext n
      constructor
      · rintro ⟨V, -, rfl, hV⟩
        have hV0 : V = ⊥ := (Submodule.eq_bot_iff V).2 fun v hv => by
          by_contra hne
          have := hV v hv hne
          simp [hessian_coordZero] at this
        simp [hV0]
      · rintro rfl
        refine ⟨⊥, ?_, by simp, fun v hv hne => absurd ((Submodule.mem_bot ℝ).1 hv) hne⟩
        intro v hv _
        simp [(Submodule.mem_bot ℝ).1 hv]
    unfold stratumIndex
    rw [hS, csSup_singleton]
    rfl
  · rw [mfderiv_coordZero]
    show (0 : ℝ) < (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : 𝔼) 0
    simp

/-- At the origin of the half-space `-x₁²` has index one. -/
theorem stratumIndex_neg_sq :
    stratumIndex (fun x : 𝓗 => -x.1 1 ^ 2) 0 = 1 := by
  refine IsGreatest.csSup_eq ⟨⟨Submodule.span ℝ {EuclideanSpace.single 1 1}, ?_, ?_, ?_⟩, ?_⟩
  · intro v hv _
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
    simp
  · exact finrank_span_singleton (by simp)
  · intro v hv h0
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
    have hc : c ≠ 0 := fun h => h0 (by rw [h, zero_smul])
    rw [ComplementaryLemmas.hessian_neg_sq]
    simpa using sq_pos_of_ne_zero hc
  · rintro _ ⟨V, -, rfl, hV⟩
    refine (LinearMap.finrank_le_finrank_of_injective (f := (EuclideanSpace.proj (1 : Fin 3) :
      𝔼 →L[ℝ] ℝ).toLinearMap ∘ₗ V.subtype)
      ((injective_iff_map_eq_zero _).2 fun v hv => ?_)).trans (Module.finrank_self ℝ).le
    by_contra h0
    have := hV v v.2 fun h => h0 (Subtype.ext h)
    rw [ComplementaryLemmas.hessian_neg_sq, show (v : 𝔼) 1 = 0 from hv] at this
    norm_num at this

/-- Non-instance: `x₀` is not Morse on `ℍ³`: the whole plane `x₀ = 0` is critical for `f|∂ℍ³`. -/
theorem not_isBoundaryMorseOn_coordZero : ¬IsBoundaryMorseOn univ coordZero := by
  rintro ⟨-, -, hinj⟩
  let q : 𝓗 := ⟨EuclideanSpace.single 1 1, by simp⟩
  have hq : q.1 0 = 0 := by simp [q]
  have h := hinj ⟨mem_univ _, isStratumCriticalPoint_coordZero 0 rfl⟩
    ⟨mem_univ _, isStratumCriticalPoint_coordZero q hq⟩
    ((show coordZero (0 : 𝓗) = 0 from rfl).trans hq.symm)
  have h1 := congrArg (fun y : 𝓗 => y.1 1) h
  change (0 : 𝔼) 1 = (EuclideanSpace.single 1 1 : 𝔼) 1 at h1
  simp at h1

/-- Walker's list has ten types. -/
theorem card_criticalPointType : Fintype.card CriticalPointType = 10 := by decide

/-- A critical point has at most one type (interior/boundary, in/out, index are exclusive). -/
theorem hasCriticalPointType_unique {M : Type} [TopologicalSpace M] [ChartedSpace 𝓗 M]
    {f : M → ℝ} {p : M} {τ τ' : CriticalPointType} (h : HasCriticalPointType f p τ)
    (h' : HasCriticalPointType f p τ') : τ = τ' := by
  have hd := ModelWithCorners.disjoint_interior_boundary (I := 𝓡∂ 3) (M := M)
  rcases τ with k | k | k <;> rcases τ' with k' | k' | k'
  · exact congrArg _ (Fin.ext (h.2.2.symm.trans h'.2.2))
  · exact (hd.ne_of_mem h.1 h'.1 rfl).elim
  · exact (hd.ne_of_mem h.1 h'.1 rfl).elim
  · exact (hd.ne_of_mem h'.1 h.1 rfl).elim
  · exact congrArg _ (Fin.ext (h.2.2.1.symm.trans h'.2.2.1))
  · exact (lt_asymm h.2.2.2 h'.2.2.2).elim
  · exact (hd.ne_of_mem h'.1 h.1 rfl).elim
  · exact (lt_asymm h'.2.2.2 h.2.2.2).elim
  · exact congrArg _ (Fin.ext (h.2.2.1.symm.trans h'.2.2.1))

theorem isStratumCriticalPoint_of_hasCriticalPointType {M : Type} [TopologicalSpace M]
    [ChartedSpace 𝓗 M] {f : M → ℝ} {p : M} {τ : CriticalPointType}
    (h : HasCriticalPointType f p τ) : IsStratumCriticalPoint f p := by
  cases τ <;> exact h.2.1

open scoped Classical in
/-- The empty PL `n`-manifold, triangulated by the empty complex. -/
def emptyPL (n : ℕ) : PLManifold n Empty where
  N := 0
  complex := ⊥
  isCombinatorialManifoldWithBoundary :=
    ⟨Set.finite_empty, fun _ hv => (Set.notMem_empty _ hv).elim⟩
  homeo := by
    haveI : IsEmpty (⊥ : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 0))).space :=
      Set.isEmpty_coe_sort.2 Geometry.SimplicialComplex.space_bot
    exact Homeomorph.empty

/-- The (unique) charted space structure on `Empty`. -/
abbrev emptyChartedSpace : ChartedSpace 𝓗 Empty := ChartedSpace.empty _ _

attribute [local instance] emptyChartedSpace

theorem isSmoothing_emptyPL : (emptyPL 3).IsSmoothing :=
  ComplementaryLemmas.isSmoothing_of_subdivision (P := emptyPL 3) (T := ⊥) rfl Set.finite_empty
    (fun t ht => (Set.notMem_empty t ht).elim) fun s hs => (Set.notMem_empty s hs).elim

/-- Degenerate: the empty function on the empty 3-manifold is a Morse function. -/
theorem nonempty_morseFunction_emptyPL : Nonempty (emptyPL 3).MorseFunction :=
  ⟨⟨emptyChartedSpace, isSmoothing_emptyPL, fun x => x.elim,
    ⟨fun x => x.elim, fun p => p.elim, by intro a; exact a.elim⟩⟩⟩

/-- Degenerate: the empty 3-manifold has a slicing function, with `k = 0` and `t₀ = 0`. -/
theorem nonempty_slicingFunction_emptyPL : Nonempty (emptyPL 3).SlicingFunction :=
  ⟨{ toMorseFunction := nonempty_morseFunction_emptyPL.some
     k := 0
     t := fun _ => 0
     strictMono := fun i j h => (h.ne (Subsingleton.elim (α := Fin 1) i j)).elim
     regular := fun _ p => p.elim
     subsingleton := fun i => i.elim0
     below := fun p => p.elim
     above := fun p => p.elim }⟩

theorem isSliceOfType_emptyPL : (emptyPL 3).IsSliceOfType ∅ ∅ none :=
  ⟨emptyChartedSpace, fun x => x.elim, isSmoothing_emptyPL, fun x => x.elim,
    Set.eq_empty_of_isEmpty _, Set.eq_empty_of_isEmpty _, by intro a; exact a.elim,
    ComplementaryLemmas.isPLSurface_empty _, ComplementaryLemmas.isPLSurface_empty _,
    ⟨fun x => x.elim, fun p => p.elim, by intro a; exact a.elim⟩, fun p => p.elim⟩

/-- The empty slice `(∅; ∅, ∅)`. -/
def emptySlice : Slice where
  carrier := Empty
  pl := emptyPL 3
  incoming := ∅
  outgoing := ∅
  exists_isSliceOfType := ⟨none, isSliceOfType_emptyPL⟩

/-- Degenerate: the empty 3-manifold is a trivial slice. -/
theorem isTrivial_emptySlice : emptySlice.IsTrivial := isSliceOfType_emptyPL

/-- Degenerate: the empty slice is the cylinder `∅ × [0, 1]` (no handle). -/
theorem isHandleAttachment_emptySlice : emptySlice.IsHandleAttachment none :=
  ⟨Empty, inferInstance, emptyPL 2, by
    have : IsEmpty emptySlice.carrier := inferInstanceAs (IsEmpty Empty)
    exact ⟨Homeomorph.empty, Set.eq_empty_of_isEmpty _ |>.trans (Set.eq_empty_of_isEmpty _).symm,
      Set.eq_empty_of_isEmpty _ |>.trans (Set.eq_empty_of_isEmpty _).symm⟩⟩

/-- Non-instance: a `k`-handle attachment has a handle `h : Dᵏ × D³⁻ᵏ → N`, and `Dᵏ × D³⁻ᵏ` is
nonempty, so the empty slice is no `k`-handle attachment for any `k`. -/
theorem not_isHandleAttachment_some_emptySlice (k : Fin 4) :
    ¬emptySlice.IsHandleAttachment (some k) := by
  rintro ⟨Y, _, _, c, g, -⟩
  exact (g ⟨(0, 0), Set.mk_mem_prod (Metric.mem_closedBall_self zero_le_one)
    (Metric.mem_closedBall_self zero_le_one)⟩ : Empty).elim

/-- Degenerate: the empty 3-manifold has the one-piece slicing by the empty slice. -/
theorem nonempty_slicing_emptyPL : Nonempty (emptyPL 3).Slicing :=
  ⟨{ m := 0
     slice := fun _ => emptySlice
     incl := fun _ x => x
     isClosedEmbedding := fun _ => IsClosedEmbedding.id
     isPLMap := fun _ => ⟨Set.finite_empty, ⊥, Set.finite_empty, rfl,
       fun s hs => (Set.notMem_empty s hs).elim⟩
     cover := Set.eq_univ_of_forall fun x => x.elim
     seam := fun i => i.elim0
     overlap := fun _ _ _ => by intro x; exact x.elim }⟩

/-- `Δ¹` has a point. -/
theorem nonempty_space_stdSimplex_one :
    (Geometry.SimplicialComplex.stdSimplex 1).space.Nonempty :=
  ⟨Finsupp.single 0 1, Geometry.SimplicialComplex.mem_space_iff.2
    ⟨{Finsupp.single 0 1}, ⟨{0}, Finset.singleton_nonempty 0, by simp⟩,
      subset_convexHull ℝ _ (by simp)⟩⟩

/-- `∂Δ²` has a point. -/
theorem nonempty_space_stdSimplexBoundary_two :
    (Geometry.SimplicialComplex.stdSimplexBoundary 2).space.Nonempty :=
  ⟨Finsupp.single 0 1, Geometry.SimplicialComplex.mem_space_iff.2
    ⟨{Finsupp.single 0 1}, ⟨{0}, ⟨Finset.singleton_nonempty 0, by decide⟩, by simp⟩,
      subset_convexHull ℝ _ (by simp)⟩⟩

variable {M : Type} [TopologicalSpace M]

/-! ### The triangulation does not matter -/

/-- Two triangulations of one piecewise linear manifold have the same smoothings. -/
theorem isSmoothing_iff_of_isPLMap_id [ChartedSpace 𝓗 M] {P Q : PLManifold 3 M}
    (h : P.IsPLMap Q id) (h' : Q.IsPLMap P id) : P.IsSmoothing ↔ Q.IsSmoothing :=
  ComplementaryLemmas.isSmoothing_congr h h'

/-- Two triangulations of one piecewise linear manifold have the same Morse functions. -/
theorem exists_morseFunction_of_isPLMap_id {P Q : PLManifold 3 M} (h : P.IsPLMap Q id)
    (h' : Q.IsPLMap P id) (F : P.MorseFunction) :
    ∃ G : Q.MorseFunction, G.chartedSpace = F.chartedSpace ∧ G.toFun = F.toFun :=
  letI := F.chartedSpace
  ⟨⟨F.chartedSpace, (ComplementaryLemmas.isSmoothing_congr h h').1 F.isSmoothing, F.toFun,
    F.isBoundaryMorseOn⟩, rfl, rfl⟩

/-- Two triangulations of one piecewise linear manifold have the same slicing functions. -/
theorem exists_slicingFunction_of_isPLMap_id {P Q : PLManifold 3 M} (h : P.IsPLMap Q id)
    (h' : Q.IsPLMap P id) (F : P.SlicingFunction) :
    ∃ G : Q.SlicingFunction, G.chartedSpace = F.chartedSpace ∧ G.toFun = F.toFun :=
  letI := F.chartedSpace
  ⟨{ toMorseFunction := ⟨F.chartedSpace, (ComplementaryLemmas.isSmoothing_congr h h').1 F.isSmoothing,
       F.toFun, F.isBoundaryMorseOn⟩
     k := F.k
     t := F.t
     strictMono := F.strictMono
     regular := F.regular
     subsingleton := F.subsingleton
     below := F.below
     above := F.above }, rfl, rfl⟩

/-- Whether a piecewise linear manifold is a slice of a given type does not depend on the
triangulation. -/
theorem isSliceOfType_iff_of_isPLMap_id {P Q : PLManifold 3 M} (h : P.IsPLMap Q id)
    (h' : Q.IsPLMap P id) (N₀ N₁ : Set M) (τ : Option CriticalPointType) :
    P.IsSliceOfType N₀ N₁ τ ↔ Q.IsSliceOfType N₀ N₁ τ :=
  ComplementaryLemmas.isSliceOfType_congr h h' N₀ N₁ τ

/-! ### The ball, given as a single tetrahedron -/

open ComplementaryLemmas in
/-- The closed unit ball is a smoothing of the ball that is given as a single tetrahedron, though
the tetrahedron, not subdivided, is no smooth triangulation. -/
theorem isSmoothing_ball : TetrahedronBall.pl.IsSmoothing := by
  obtain ⟨T, h, hT, hsub, hsmooth⟩ := TetrahedronBall.exists_subdivision
  exact isSmoothing_of_subdivision (P := TetrahedronBall.pl) h hT hsub hsmooth

/-- A ball that is given as a single tetrahedron has a smoothing. -/
theorem exists_isSmoothing_tetrahedron :
    ∃ _ : ChartedSpace 𝓗 (Metric.closedBall (0 : 𝔼) 1),
      ComplementaryLemmas.TetrahedronBall.tetrahedron.IsSmoothing :=
  ⟨inferInstanceAs (ChartedSpace 𝓗 (ClosedBall 3)), isSmoothing_ball⟩

/-- The closed unit ball is not a smoothing of the tetrahedron that is mapped onto it with the cube
of the radius for the radius. -/
theorem not_isSmoothing_cubedPL : ¬ComplementaryLemmas.TetrahedronBall.cubedPL.IsSmoothing :=
  ComplementaryLemmas.TetrahedronBall.not_isSmoothing_cubedPL

/-- The height `x₀` is a Morse function on the ball. -/
def ballHeight : ComplementaryLemmas.TetrahedronBall.pl.MorseFunction where
  chartedSpace := inferInstance
  isSmoothing := isSmoothing_ball
  toFun := fun x => x.val 0
  isBoundaryMorseOn := ComplementaryLemmas.TetrahedronBall.isBoundaryMorseOn_height

/-- The height on the ball has two critical points: the lowest point, of type `B0`, and the highest,
of type `T2`. -/
theorem isStratumCriticalPoint_ballHeight (p : ClosedBall 3) :
    (IsStratumCriticalPoint ballHeight.toFun p ↔ p.val 0 = 1 ∨ p.val 0 = -1) ∧
      (p.val 0 = -1 → HasCriticalPointType ballHeight.toFun p (.bottom 0)) ∧
      (p.val 0 = 1 → HasCriticalPointType ballHeight.toFun p (.top 2)) :=
  ⟨ComplementaryLemmas.TetrahedronBall.isStratumCriticalPoint_height_iff p,
    ComplementaryLemmas.TetrahedronBall.hasCriticalPointType_height_bottom,
    ComplementaryLemmas.TetrahedronBall.hasCriticalPointType_height_top⟩

/-- The height on the ball with the two regular values `-1/2` and `1/2` is a slicing function. -/
theorem exists_slicingFunction_ball :
    ∃ F : ComplementaryLemmas.TetrahedronBall.pl.SlicingFunction, F.toMorseFunction = ballHeight ∧
      F.k = 1 := by
  have hc : ∀ p : ClosedBall 3, IsStratumCriticalPoint ballHeight.toFun p →
      ballHeight.toFun p = 1 ∨ ballHeight.toFun p = -1 := fun p =>
    (isStratumCriticalPoint_ballHeight p).1.1
  refine ⟨{ toMorseFunction := ballHeight
            k := 1
            t := ![-1 / 2, 1 / 2]
            strictMono := ?_
            regular := fun i p hp h => ?_
            subsingleton := fun i p hp => ?_
            below := fun p hp h => Or.inl ((isStratumCriticalPoint_ballHeight p).2.1 ?_)
            above := fun p hp h => Or.inl ((isStratumCriticalPoint_ballHeight p).2.2 ?_) },
    rfl, rfl⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    norm_num
  · rcases hc p hp with h' | h' <;> rw [h'] at h <;> fin_cases i <;> norm_num at h
  · obtain ⟨h1, h2, h3⟩ := hp
    fin_cases i
    rcases hc p h1 with h' | h'
    · rw [h'] at h3
      norm_num at h3
    · rw [h'] at h2
      norm_num at h2
  · refine (hc p hp).resolve_left fun h' => ?_
    rw [h'] at h
    norm_num at h
  · refine (hc p hp).resolve_right fun h' => ?_
    rw [h'] at h
    norm_num [Fin.last] at h

open ComplementaryLemmas.TetrahedronBall in
/-- The smooth structure of a Morse function is a smoothing: that of some Morse function on the
tetrahedron belongs to none on the tetrahedron with the cube of the radius. -/
theorem exists_morseFunction_tetrahedron : ∃ F : tetrahedron.MorseFunction,
    ∀ G : cubedTetrahedron.MorseFunction, G.chartedSpace ≠ F.chartedSpace := by
  refine ⟨ballHeight, fun ⟨A, hA, _, _⟩ h => ?_⟩
  obtain rfl : A = ClosedBall.instChartedSpace := h
  exact not_isSmoothing_cubedPL hA

/-- A point of the ball is its lowest or highest point if its height is `-1` or `1`. -/
theorem eq_of_height_sq {x : ClosedBall 3} {c : ℝ} (hc : c ^ 2 = 1) (hx : x.val 0 = c) :
    x.val = EuclideanSpace.single 0 c := by
  have h := x.norm_val_le
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_one, Fin.sum_univ_three] at h
  simp only [Real.norm_eq_abs, sq_abs, hx, hc] at h
  ext i
  fin_cases i
  · simpa using hx
  · simpa using pow_eq_zero_iff two_ne_zero |>.1
      (by nlinarith [sq_nonneg (x.val 1), sq_nonneg (x.val 2)])
  · simpa using pow_eq_zero_iff two_ne_zero |>.1
      (by nlinarith [sq_nonneg (x.val 1), sq_nonneg (x.val 2)])

open ComplementaryLemmas.TetrahedronBall in
/-- There is a Morse function on the ball whose only critical points are the lowest, of type `B0`
and value `-1`, and the highest, of type `T2` and value `1`. For each slicing function that it
gives, the first regular value lies below the highest point and the last one above the lowest
point. -/
theorem exists_morseFunction_levels : ∃ (F : tetrahedron.MorseFunction) (p q : _),
    letI := F.chartedSpace
    (∀ x, IsStratumCriticalPoint F.toFun x ↔ x = p ∨ x = q) ∧
      HasCriticalPointType F.toFun p (.bottom 0) ∧ HasCriticalPointType F.toFun q (.top 2) ∧
      F.toFun p = -1 ∧ F.toFun q = 1 ∧
      ∀ G : tetrahedron.SlicingFunction, G.toMorseFunction = F →
        G.t 0 < 1 ∧ -1 < G.t (Fin.last G.k) := by
  let p : ClosedBall 3 := ClosedBall.mk (EuclideanSpace.single 0 (-1)) (by simp)
  let q : ClosedBall 3 := ClosedBall.mk (EuclideanSpace.single 0 1) (by simp)
  have hp : ballHeight.toFun p = -1 := by
    change (EuclideanSpace.single 0 (-1) : 𝔼) 0 = -1
    simp
  have hq : ballHeight.toFun q = 1 := by
    change (EuclideanSpace.single 0 1 : 𝔼) 0 = 1
    simp
  have hbot := (isStratumCriticalPoint_ballHeight p).2.1 hp
  have htop := (isStratumCriticalPoint_ballHeight q).2.2 hq
  refine ⟨ballHeight, p, q, fun x => (isStratumCriticalPoint_ballHeight x).1.trans ⟨?_, ?_⟩, hbot,
    htop, hp, hq, ?_⟩
  · rintro (h | h)
    exacts [Or.inr (ClosedBall.ext (eq_of_height_sq (by norm_num) h)),
      Or.inl (ClosedBall.ext (eq_of_height_sq (by norm_num) h))]
  · rintro (rfl | rfl)
    exacts [Or.inr hp, Or.inl hq]
  · rintro ⟨_, k, t, -, hreg, -, hbelow, habove⟩ rfl
    refine ⟨lt_of_not_ge fun h => ?_, lt_of_not_ge fun h => ?_⟩
    · have hc := isStratumCriticalPoint_of_hasCriticalPointType htop
      rcases hbelow q hc ((hq.trans_le h).lt_of_ne (hreg 0 q hc)) with h' | h' <;>
        cases hasCriticalPointType_unique htop h'
    · have hc := isStratumCriticalPoint_of_hasCriticalPointType hbot
      rcases habove p hc ((h.trans_eq hp.symm).lt_of_ne (hreg _ p hc).symm) with h' | h' <;>
        cases hasCriticalPointType_unique hbot h'

open ComplementaryLemmas.TetrahedronBall in
/-- The piecewise linear boundary of the ball is the boundary of the smooth ball. -/
theorem boundary_ball : pl.boundary = (𝓡∂ 3).boundary (ClosedBall 3) := by
  rw [boundary_pl, ClosedBall.boundary_eq]

open ComplementaryLemmas.TetrahedronBall in
/-- The ball is a `0`-handle: a slice from the empty surface to its whole boundary with one critical
point, the centre, of type `I0`. -/
theorem isSliceOfType_ball : pl.IsSliceOfType ∅ pl.boundary (some (.interior 0)) := by
  refine ⟨inferInstance, radius, isSmoothing_ball, radius_mem_Icc, preimage_radius_zero,
    preimage_radius_one, ?_, ComplementaryLemmas.isPLSurface_empty _,
    ComplementaryLemmas.isPLSurface_of_exists pl exists_complex_boundary, isBoundaryMorseOn_radius, ?_⟩
  · rw [empty_union, boundary_ball]
  · have h0 : (ClosedBall.mk (0 : 𝔼) (by simp)).val = 0 := rfl
    refine ⟨ClosedBall.mk 0 (by simp), ?_, hasCriticalPointType_radius h0, fun q hq hc => ?_⟩
    · rw [mem_preimage, radius, h0]
      norm_num
    · exact ClosedBall.ext ((isStratumCriticalPoint_radius_iff hq).1 hc)

open ComplementaryLemmas.TetrahedronBall in
/-- The ball is a trivial slice between two disjoint discs of its boundary, as is the cylinder on a
disc. -/
theorem isSliceOfType_ball_none :
    pl.IsSliceOfType (cylinderHeight ⁻¹' {0}) (cylinderHeight ⁻¹' {1}) none := by
  refine ⟨inferInstance, cylinderHeight, isSmoothing_ball, cylinderHeight_mem_Icc, rfl, rfl, ?_,
    ComplementaryLemmas.isPLSurface_of_exists pl exists_complex_cylinderHeight_zero,
    ComplementaryLemmas.isPLSurface_of_exists pl exists_complex_cylinderHeight_one,
    isBoundaryMorseOn_cylinderHeight, fun p hp => not_isStratumCriticalPoint_cylinderHeight hp⟩
  exact preimage_cylinderHeight_union_subset.trans boundary_ball.subset

/-- The ball as a `0`-handle. -/
def ballSlice : Slice where
  carrier := ClosedBall 3
  pl := ComplementaryLemmas.TetrahedronBall.pl
  incoming := ∅
  outgoing := ComplementaryLemmas.TetrahedronBall.pl.boundary
  exists_isSliceOfType := ⟨_, isSliceOfType_ball⟩

/-- A `0`-handle has no vertical boundary. -/
theorem vertical_ballSlice : ballSlice.vertical = ∅ := by
  change closure (ComplementaryLemmas.TetrahedronBall.pl.boundary \
    (∅ ∪ ComplementaryLemmas.TetrahedronBall.pl.boundary)) = ∅
  rw [empty_union, sdiff_self, closure_empty]

/-- The ball as a cylinder on a disc. -/
def cylinderSlice : Slice where
  carrier := ClosedBall 3
  pl := ComplementaryLemmas.TetrahedronBall.pl
  incoming := ComplementaryLemmas.TetrahedronBall.cylinderHeight ⁻¹' {0}
  outgoing := ComplementaryLemmas.TetrahedronBall.cylinderHeight ⁻¹' {1}
  exists_isSliceOfType := ⟨_, isSliceOfType_ball_none⟩

/-- The cylinder on a disc is a trivial slice. -/
theorem isTrivial_cylinderSlice : cylinderSlice.IsTrivial := isSliceOfType_ball_none

/-! ### Slices -/

/-- `∂₀N = f⁻¹(0)` and `∂₁N = f⁻¹(1)` are disjoint. -/
theorem disjoint_of_isSliceFunctionOfType [ChartedSpace 𝓗 M] {P : PLManifold 3 M}
    {N₀ N₁ : Set M} {f : M → ℝ} {τ : Option CriticalPointType}
    (h : P.IsSliceFunctionOfType N₀ N₁ f τ) : Disjoint N₀ N₁ := by
  obtain ⟨-, -, h0, h1, -⟩ := h
  rw [← h0, ← h1]
  exact Disjoint.preimage f (Set.disjoint_singleton.2 zero_ne_one)

theorem Slice.disjoint_incoming_outgoing (N : Slice) : Disjoint N.incoming N.outgoing := by
  obtain ⟨τ, _, f, h⟩ := N.exists_isSliceOfType
  exact disjoint_of_isSliceFunctionOfType h

/-- A slice function without critical point has none of any type, boundary types included. -/
theorem not_isSliceFunctionOfType_some [ChartedSpace 𝓗 M] {P : PLManifold 3 M}
    {N₀ N₁ : Set M} {f : M → ℝ} (h : P.IsSliceFunctionOfType N₀ N₁ f none)
    (τ : CriticalPointType) : ¬P.IsSliceFunctionOfType N₀ N₁ f (some τ) := by
  rintro ⟨-, -, -, -, -, -, -, -, p, hp, hτ, -⟩
  exact h.2.2.2.2.2.2.2.2 p hp (isStratumCriticalPoint_of_hasCriticalPointType hτ)

/-- Non-instance: a one-point set is never an end of a slice function. An end is a surface; a
one-point complex has a vertex with empty link, which is neither a combinatorial 1-sphere nor a
1-ball. (Kills the round ball with polar ends.) -/
theorem not_isSliceFunctionOfType_singleton [ChartedSpace 𝓗 M] (P : PLManifold 3 M) (x : M)
    (N₁ : Set M) (f : M → ℝ) (τ : Option CriticalPointType) :
    ¬P.IsSliceFunctionOfType {x} N₁ f τ := by
  rintro ⟨-, -, -, -, -, ⟨Q, -⟩, -⟩
  have hss : Q.complex.space.Subsingleton := fun a ha b hb =>
    congrArg Subtype.val (Q.homeo.injective
      (Subsingleton.elim (Q.homeo ⟨a, ha⟩) (Q.homeo ⟨b, hb⟩)))
  obtain ⟨s, hs, -⟩ := Geometry.SimplicialComplex.mem_space_iff.1 (Q.homeo.symm ⟨x, rfl⟩).2
  obtain ⟨v, hv⟩ := Q.complex.nonempty_of_mem_faces hs
  have hvL : v ∈ Q.complex.vertices :=
    Q.complex.down_closed hs (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
  classical
  have hlink : ∀ z, z ∉ (Q.complex.link {v}).space := fun z hz => by
    obtain ⟨t, ⟨ht, hdisj, -⟩, -⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hz
    obtain ⟨w, hw⟩ := Q.complex.nonempty_of_mem_faces ht
    have hwv : w = v := hss (Q.complex.subset_space ht hw) (Q.complex.subset_space hs hv)
    exact Finset.disjoint_left.1 hdisj (Finset.mem_singleton_self v) (hwv ▸ hw)
  rcases Q.isCombinatorialManifoldWithBoundary.2 v hvL with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · obtain ⟨z, hz⟩ := nonempty_space_stdSimplexBoundary_two
    exact hlink _ (e.invFun ⟨z, hz⟩).2
  · obtain ⟨z, hz⟩ := nonempty_space_stdSimplex_one
    exact hlink _ (e.invFun ⟨z, hz⟩).2

/-- Non-instance: a one-point `∂₀N` is never a slice end, for any smoothing, `∂₁N` and type. In
particular the round ball with `∂₀N`, `∂₁N` its two poles is not a slice. -/
theorem not_isSliceOfType_singleton (P : PLManifold 3 M) (x : M) (N₁ : Set M)
    (τ : Option CriticalPointType) : ¬P.IsSliceOfType {x} N₁ τ := by
  rintro ⟨_, f, h⟩
  exact not_isSliceFunctionOfType_singleton P x N₁ f τ h

/-- A `0`-handle is attached along the empty set: `N` is the disjoint union of two closed pieces. -/
theorem Slice.IsHandleAttachment.zero {N : Slice} (h : N.IsHandleAttachment (some 0)) :
    ∃ U V : Set N.carrier, IsClosed U ∧ IsClosed V ∧ V.Nonempty ∧ Disjoint U V ∧ U ∪ V = univ := by
  obtain ⟨Y, _, _, c, g, hc, hg, hcov, hint, -⟩ := h
  refine ⟨range c, range g, hc.isClosed_range, hg.isClosed_range,
    ⟨g ⟨(0, 0), Set.mk_mem_prod (Metric.mem_closedBall_self zero_le_one)
      (Metric.mem_closedBall_self zero_le_one)⟩, mem_range_self _⟩, ?_, hcov⟩
  have h0 : ∀ v : EuclideanSpace ℝ (Fin 0), ‖v‖ = 0 := fun v => by simp [EuclideanSpace.norm_eq]
  rw [Set.disjoint_iff_inter_eq_empty, hint, Set.image_eq_empty, Set.eq_empty_iff_forall_notMem]
  intro x hx
  exact zero_ne_one ((h0 x.1.1).symm.trans hx)

/-- A slice that begins in the empty surface, such as the ball with its boundary sphere as outgoing
end, can attach a `0`-handle and no other. -/
theorem Slice.IsHandleAttachment.eq_zero_of_incoming_eq_empty {N : Slice} {k : Fin 4}
    (h : N.IsHandleAttachment (some k)) (h0 : N.incoming = ∅) : k = 0 := by
  obtain ⟨Y, _, _, c, g, -, -, -, -, hY, hin, -⟩ := h
  by_contra hk
  have hk' : 0 < (k : ℕ) := Nat.pos_of_ne_zero fun h => hk (Fin.ext h)
  let v : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single ⟨0, hk'⟩ 1
  have hv : ‖v‖ = 1 := by simp [v]
  obtain ⟨⟨y, t⟩, -, -⟩ := hY ⟨⟨(v, 0), Set.mk_mem_prod (mem_closedBall_zero_iff.2 hv.le)
    (Metric.mem_closedBall_self zero_le_one)⟩, hv, rfl⟩
  exact (h0 ▸ hin ▸ ⟨(y, 0), ⟨mem_univ _, rfl⟩, rfl⟩ : c (y, 0) ∈ (∅ : Set N.carrier))

/-- A nonempty slice that begins in the empty surface is no cylinder on its incoming end. -/
theorem Slice.IsHandleAttachment.isEmpty_of_incoming_eq_empty {N : Slice}
    (h : N.IsHandleAttachment none) (h0 : N.incoming = ∅) : IsEmpty N.carrier := by
  obtain ⟨Y, _, _, e, hin, -⟩ := h
  exact ⟨fun x => (h0 ▸ hin ▸ ⟨((e.symm x).1, 0), ⟨mem_univ _, rfl⟩, rfl⟩ :
    e ((e.symm x).1, 0) ∈ (∅ : Set N.carrier))⟩

/-- Critical points below `t₀` lie on `∂M` (types `B0`, `B1`). -/
theorem SlicingFunction.mem_boundary_of_lt {P : PLManifold 3 M} (F : P.SlicingFunction) {p : M}
    (hp : letI := F.chartedSpace; IsStratumCriticalPoint F.toFun p) (hlt : F.toFun p < F.t 0) :
    letI := F.chartedSpace; p ∈ (𝓡∂ 3).boundary M := by
  rcases F.below p hp hlt with h | h <;> exact h.1

/-- At a critical point below `t₀`, `grad f` points into `M`. -/
theorem SlicingFunction.inward_pos_of_lt {P : PLManifold 3 M} (F : P.SlicingFunction) {p : M}
    (hp : letI := F.chartedSpace; IsStratumCriticalPoint F.toFun p) (hlt : F.toFun p < F.t 0) :
    letI := F.chartedSpace;
    LT.lt (α := ℝ) 0 (mfderiv (𝓡∂ 3) 𝓘(ℝ) F.toFun p (EuclideanSpace.single 0 1)) := by
  rcases F.below p hp hlt with h | h <;> exact h.2.2.2

/-- At a critical point above `t_k`, `grad f` points out of `M`. -/
theorem SlicingFunction.inward_neg_of_gt {P : PLManifold 3 M} (F : P.SlicingFunction) {p : M}
    (hp : letI := F.chartedSpace; IsStratumCriticalPoint F.toFun p)
    (hgt : F.t (Fin.last F.k) < F.toFun p) :
    letI := F.chartedSpace;
    LT.lt (α := ℝ) (mfderiv (𝓡∂ 3) 𝓘(ℝ) F.toFun p (EuclideanSpace.single 0 1)) 0 := by
  rcases F.above p hp hgt with h | h <;> exact h.2.2.2

/-- With a single regular value `t₀` (`k = 0`) every critical point lies below or above it, so has
type `B0`, `B1`, `T2` or `T1`. -/
theorem SlicingFunction.hasCriticalPointType_of_k_eq_zero {P : PLManifold 3 M}
    (F : P.SlicingFunction) (hk : F.k = 0) {p : M}
    (hp : letI := F.chartedSpace; IsStratumCriticalPoint F.toFun p) :
    letI := F.chartedSpace;
    HasCriticalPointType F.toFun p (.bottom 0) ∨ HasCriticalPointType F.toFun p (.bottom 1) ∨
      HasCriticalPointType F.toFun p (.top 2) ∨ HasCriticalPointType F.toFun p (.top 1) := by
  have hl : F.t (Fin.last F.k) = F.t 0 := congrArg F.t (Fin.ext (by simp [hk]))
  rcases (F.regular 0 p hp).lt_or_gt with h | h
  · exact (F.below p hp h).elim Or.inl fun h' => Or.inr (Or.inl h')
  · exact Or.inr (Or.inr (F.above p hp (by rw [hl]; exact h)))

/-- `∂₀(M, s)` and `∂₁(M, s)` are disjoint. -/
theorem Slicing.disjoint_incoming_outgoing {P : PLManifold 3 M} (s : P.Slicing) :
    Disjoint s.incoming s.outgoing := by
  have hN := fun i => Slice.disjoint_incoming_outgoing (s.slice i)
  have key : ∀ (j : Fin (s.m + 1)) (a : (s.slice 0).carrier) (b : (s.slice j).carrier),
      a ∈ (s.slice 0).incoming → b ∈ (s.slice j).outgoing → s.incl j b = s.incl 0 a → False := by
    intro j a b ha hb hab
    by_cases hj : j = 0
    · subst hj
      exact Set.disjoint_left.1 (hN 0) ha (((s.isClosedEmbedding 0).injective hab) ▸ hb)
    · have hx := s.overlap 0 j ((Fin.pos_iff_ne_zero' j).2 hj) ⟨⟨a, rfl⟩, ⟨b, hab⟩⟩
      split_ifs at hx
      · obtain ⟨a', ha', he⟩ := hx
        exact Set.disjoint_left.1 (hN 0) ha (((s.isClosedEmbedding 0).injective he) ▸ ha')
      · exact hx
  rw [Set.disjoint_left]
  rintro x ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
  exact key _ a b ha hb hab

/-- The second conjunct of `IsSmoothing` is not obstructed at `∂ℍ³`: every polyhedron in the closed
half-space, including simplices meeting `x₀ = 0`, is a piecewise smooth immersion into `ℍ³`. -/
theorem isPiecewiseSmoothImmersion_halfSpace (K : Geometry.SimplicialComplex ℝ 𝔼)
    (hK : ∀ x ∈ K.space, 0 ≤ x 0) :
    K.IsPiecewiseSmoothImmersion (M := 𝓗) (𝓡∂ 3) (fun x => ⟨x, hK x x.2⟩) := by
  intro s _ x _
  refine ⟨id, univ, Filter.univ_mem, contDiff_id.contDiffOn, fun y _ => ⟨?_, ?_⟩, ?_⟩
  · simp [chartAt_self_eq]
  · rw [extChartAt_self_apply]; rfl
  · intro v _ hv
    simpa using hv

end SlicingSanity
