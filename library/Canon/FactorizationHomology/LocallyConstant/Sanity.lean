/-
Tests of locally constant factorization algebras.
-/
import Canon.FactorizationHomology.ConstructibleAlgebra.Sanity
import Canon.FactorizationHomology.CollarGluing
import Canon.FactorizationHomology.LocallyConstant
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.FactorizationHomology.ForgetTransformation
import Canon.FactorizationHomology.Models.OpenFamiliesSets
import Canon.Lemmas.InfinityCat.NerveMapping
import Canon.Lemmas.TopManifold.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct

/-!
# Tests of locally constant factorization algebras

For values in an ordered commutative monoid a factorization algebra is a function on opens that
adds up over disjoint opens and is determined on Weiss covers; it is locally constant when
comparable disks have equal values.  On `ℝⁿ` the algebra that records whether an open is
non-empty is locally constant; the open itself is a factorization algebra that is not; the
constant `⊤` and the value on infinite opens are no factorization algebras.  On a space
stratified by the single dimension `n`, locally constant algebras are the constructible ones.
With values in sets under the cartesian product, where nothing is thin, the finite subsets of the
opens of the integers are a locally constant factorization algebra, all subsets are not, and on
the line the finite subsets are not locally constant.

Local constancy is defined on manifolds alone, with their own dimension: the line is no manifold
of dimension `0`, a non-empty manifold has one dimension, and every neighbourhood of every point
contains a disk.  The value of the algebra of finite subsets of the integers at a point is the two
element set; the constant algebra at the unit is locally constant on every manifold, the plane
included.
-/

namespace FactorizationHomology

open CategoryTheory SSet Simplicial TopologicalSpace Topology InfinityCat Opposite MonoidalCategory
open CartesianMonoidalCategory

universe u

/-- With values in an ordered commutative monoid a factorization algebra adds up over disjoint
opens and is the least upper bound on Weiss covers. -/
theorem isFactorizationAlgebra_sum_iff {X : Type u} [TopologicalSpace X]
    {L : Type u} [AddCommMonoid L] [PartialOrder L] [IsOrderedAddMonoid L]
    {v : Opens X → L} (hv : IsSuperadditive v) :
    IsFactorizationAlgebra (sumCategory L) (sumAlgebra hv) ↔
      (∀ (k : ℕ) (U : Fin k → Opens X),
        (Pairwise fun a a' => Disjoint (U a : Set X) (U a')) → v (⨆ a, U a) ≤ ∑ a, v (U a)) ∧
      ∀ (U : Opens X) (S : Set (Opens X)), (∀ W ∈ S, W ≤ U) →
        (∀ t : Finset X, (t : Set X) ⊆ U → ∃ W ∈ S, (t : Set X) ⊆ W) →
        ∀ y, (∀ W, (∃ W' ∈ S, W ≤ W') → v W ≤ y) → v U ≤ y := by
  constructor
  · rintro ⟨-, hu, hw⟩
    exact ⟨fun k U hU => (isCoCartesianEdge_sumAlgebra_iff hv ⟨k, U⟩ hU).1 (hu ⟨k, U⟩ hU),
      fun U S hS hS' y hy => (exists_colimitCocone_sumAlgebra_iff hv hS).1 (hw U S hS hS') y
        fun W => hy _ W.exists_le⟩
  · rintro ⟨hu, hw⟩
    exact ⟨isOperadMap_sumAlgebra hv,
      fun U hU => (isCoCartesianEdge_sumAlgebra_iff hv U hU).2 (hu _ _ hU),
      fun U S hS hS' => (exists_colimitCocone_sumAlgebra_iff hv hS).2
        fun y hy => hw U S hS hS' y fun W hW => hy ⟨W, hW⟩⟩

/-- Codescent may be asked of the Weiss covers closed under finite intersections, over their
members alone. -/
theorem isFactorizationAlgebra_sum_iff_interClosed {X : Type u} [TopologicalSpace X]
    {L : Type u} [AddCommMonoid L] [PartialOrder L] [IsOrderedAddMonoid L]
    {v : Opens X → L} (hv : IsSuperadditive v) :
    IsFactorizationAlgebra (sumCategory L) (sumAlgebra hv) ↔
      (∀ (k : ℕ) (U : Fin k → Opens X),
        (Pairwise fun a a' => Disjoint (U a : Set X) (U a')) → v (⨆ a, U a) ≤ ∑ a, v (U a)) ∧
      ∀ (U : Opens X) (S : Set (Opens X)), (∀ W ∈ S, W ≤ U) →
        (∀ W ∈ S, ∀ W' ∈ S, W ⊓ W' ∈ S) →
        (∀ t : Finset X, (t : Set X) ⊆ U → ∃ W ∈ S, (t : Set X) ⊆ W) →
        IsLUB (v '' S) (v U) := by
  refine (isFactorizationAlgebra_sum_iff hv).trans (and_congr_right fun _ => ⟨?_, ?_⟩)
  · intro h U S hS _ hS'
    refine ⟨?_, fun y hy => h U S hS hS' y ?_⟩
    · rintro _ ⟨W, hW, rfl⟩
      exact hv.mono (hS W hW)
    · rintro W ⟨W', hW', hle⟩
      exact (hv.mono hle).trans (hy ⟨W', hW', rfl⟩)
  · intro h U S hS hS' y hy
    refine (h U {W | ∃ W' ∈ S, W ≤ W'} ?_ ?_ ?_).2 ?_
    · rintro W ⟨W', hW', hle⟩
      exact hle.trans (hS W' hW')
    · rintro W ⟨V, hV, hle⟩ W' -
      exact ⟨V, hV, inf_le_left.trans hle⟩
    · intro t ht
      obtain ⟨W, hW, htW⟩ := hS' t ht
      exact ⟨W, ⟨W, hW, le_rfl⟩, htW⟩
    · rintro _ ⟨W, hW, rfl⟩
      exact hy W hW

/-- Local constancy is equality of the values on comparable disks. -/
theorem isLocallyConstantFactorizationAlgebra_sum_iff {X : Type u} [TopologicalSpace X] (n : ℕ)
    [Fact (T2Space X ∧ SecondCountableTopology X ∧ Nonempty (ChartedSpace (Fin n → ℝ) X))]
    {L : Type u} [AddCommMonoid L] [PartialOrder L] [IsOrderedAddMonoid L]
    {v : Opens X → L} (hv : IsSuperadditive v) :
    IsLocallyConstantFactorizationAlgebra n (sumCategory L) (sumAlgebra hv) ↔
      IsFactorizationAlgebra (sumCategory L) (sumAlgebra hv) ∧
      ∀ U W : Opens X, U ≤ W → Nonempty (U ≃ₜ (Fin n → ℝ)) → Nonempty (W ≃ₜ (Fin n → ℝ)) →
        v W = v U :=
  ⟨fun h => ⟨h.1, fun U W hUW hU hW =>
      le_antisymm ((isInvertibleEdge_sumAlgebra_iff hv hUW).1 (h.2 U W hUW hU hW)) (hv.mono hUW)⟩,
    fun h => ⟨h.1, fun U W hUW hU hW =>
      (isInvertibleEdge_sumAlgebra_iff hv hUW).2 (h.2 U W hUW hU hW).le⟩⟩

/-- Recording the values of `s` on an open gives a factorization algebra. -/
theorem isFactorizationAlgebra_strataMet {X : Type} [TopologicalSpace X] {α : Type} (s : X → α) :
    IsFactorizationAlgebra (sumCategory (SetSemiring α))
      (sumAlgebra (isSuperadditive_strataMet s)) :=
  (isFactorizationAlgebra_sum_iff _).2 ⟨fun _ U _ => strataMet_iSup_le s U,
    fun _ _ _ hS _ hy => strataMet_le_of_weissCover s hS hy⟩

/-- Whether an open of `ℝⁿ` is non-empty is a locally constant factorization algebra. -/
theorem isLocallyConstantFactorizationAlgebra_nonempty (n : ℕ) :
    IsLocallyConstantFactorizationAlgebra n (sumCategory (SetSemiring Unit))
      (sumAlgebra (isSuperadditive_strataMet fun _ : Fin n → ℝ => ())) := by
  refine (isLocallyConstantFactorizationAlgebra_sum_iff n _).2
    ⟨isFactorizationAlgebra_strataMet _, fun U W _ ⟨e⟩ _ => ?_⟩
  refine le_antisymm ?_ (IsSuperadditive.mono (isSuperadditive_strataMet _) ‹_›)
  rintro p ⟨z, -, rfl⟩
  exact ⟨(e.symm 0).1, (e.symm 0).2, rfl⟩

/-- An open interval of the coordinate line is homeomorphic to the line. -/
theorem nonempty_homeomorph_ball (r : ℝ) (hr : 0 < r) :
    Nonempty ((⟨Metric.ball (0 : ℝ) r, Metric.isOpen_ball⟩ : Opens ℝ) ≃ₜ (Fin 1 → ℝ)) :=
  ⟨(ballHomeomorph 0 hr).trans (Homeomorph.funUnique (Fin 1) ℝ).symm⟩

/-- The open itself is a factorization algebra on the line that is not locally constant. -/
theorem not_isLocallyConstantFactorizationAlgebra_openItself :
    IsFactorizationAlgebra (sumCategory (SetSemiring ℝ))
        (sumAlgebra (isSuperadditive_strataMet fun x : ℝ => x)) ∧
      ¬ IsLocallyConstantFactorizationAlgebra 1 (sumCategory (SetSemiring ℝ))
        (sumAlgebra (isSuperadditive_strataMet fun x : ℝ => x)) := by
  refine ⟨isFactorizationAlgebra_strataMet _, fun h => ?_⟩
  have h12 := ((isLocallyConstantFactorizationAlgebra_sum_iff 1 _).1 h).2
    ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ ⟨Metric.ball 0 2, Metric.isOpen_ball⟩
    (Metric.ball_subset_ball one_le_two) (nonempty_homeomorph_ball 1 one_pos)
    (nonempty_homeomorph_ball 2 two_pos)
  obtain ⟨w, hw, rfl⟩ := h12.le ⟨(1 : ℝ), by simp, rfl⟩
  simp at hw

/-- The constant `⊤` does not take the empty family to the unit. -/
theorem not_isFactorizationAlgebra_top :
    ¬ IsFactorizationAlgebra (sumCategory ℕ∞)
      (sumAlgebra (isSuperadditive_top (X := Fin 2))) := by
  intro h
  simpa using ((isFactorizationAlgebra_sum_iff _).1 h).1 0 (fun a => a.elim0) fun a => a.elim0

/-- The value on infinite opens fails Weiss codescent on the cover by finite opens. -/
theorem not_isFactorizationAlgebra_infiniteValue :
    ¬ IsFactorizationAlgebra (sumCategory ℕ∞) (sumAlgebra isSuperadditive_infiniteValue) := by
  intro h
  have := ((isFactorizationAlgebra_sum_iff _).1 h).2 ⊤ {W | (W : Set ℕ).Finite}
    (fun _ _ => le_top)
    (fun t _ => ⟨⟨t, isOpen_discrete _⟩, t.finite_toSet, subset_rfl⟩) 0 ?_
  · simp [infiniteValue, Set.infinite_univ] at this
  · rintro W ⟨W', hW', hle⟩
    exact le_of_eq (if_neg fun h' => h' (hW'.subset hle))

/-- The constant map at the unit is no factorization algebra: it has a single value at the empty
family and at every pair of opens, so it does not lie over pointed finite sets. -/
theorem not_isFactorizationAlgebra_const {X : Type} [TopologicalSpace X] :
    ¬ IsFactorizationAlgebra (sumCategory ℕ∞)
      (nerveMap ((Functor.const (OpenFam X)).obj (⟨1, fun _ => 0⟩ : SumFam ℕ∞))) := fun h => by
  have h' := congrArg (fun F : nerve (OpenFam X) ⟶ NFin =>
    (F.app (op ⦋0⦌) (ComposableArrows.mk₀ (⟨0, Fin.elim0⟩ : OpenFam X))).obj 0) h.1.1
  exact one_ne_zero (congrArg ULift.down h')

/-- The number of points of a space of two points is a factorization algebra: only the finite
subsets, not the points alone, determine it. -/
theorem isFactorizationAlgebra_pointCount :
    IsFactorizationAlgebra (sumCategory ℕ∞)
      (sumAlgebra (isSuperadditive_pointCount (X := Fin 2))) := by
  refine (isFactorizationAlgebra_sum_iff _).2 ⟨fun k U hU => ?_, fun U S _ hS y hy => ?_⟩
  · simp only [pointCount]
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun x _ => pointIndicator_iSup_le x U
  · classical
    obtain ⟨W, hW, hWU⟩ := hS {x | x ∈ U} (by intro x hx; simpa using hx)
    refine le_trans ?_ (hy W ⟨W, hW, le_rfl⟩)
    exact isSuperadditive_pointCount.mono fun x hx => hWU (by simpa using hx)

/-- The number of points of a space of two points is locally constant in dimension `0`: a disk
there is one point. -/
theorem isLocallyConstantFactorizationAlgebra_pointCount :
    IsLocallyConstantFactorizationAlgebra 0 (sumCategory ℕ∞)
      (sumAlgebra (isSuperadditive_pointCount (X := Fin 2))) := by
  refine (isLocallyConstantFactorizationAlgebra_sum_iff 0 _).2
    ⟨isFactorizationAlgebra_pointCount, fun U W hUW ⟨eU⟩ ⟨eW⟩ => ?_⟩
  have hle : W ≤ U := fun x hx => by
    have : (⟨x, hx⟩ : W) = ⟨_, hUW (eU.symm default).2⟩ := eW.injective (Subsingleton.elim _ _)
    have hx' : x = (eU.symm default).1 := congrArg Subtype.val this
    rw [hx']
    exact (eU.symm default).2
  rw [le_antisymm hle hUW]

/-! ### The domain: manifolds and their own dimension -/

section Domain

/-- The hypothesis of local constancy is that `X` is a manifold of dimension `n`, with the
coordinate space as its model in place of Euclidean space. -/
theorem fact_isManifold_iff {X : Type u} [TopologicalSpace X] {n : ℕ} :
    (T2Space X ∧ SecondCountableTopology X ∧ Nonempty (ChartedSpace (Fin n → ℝ) X)) ↔
      IsCollarGluing.IsManifold n X := by
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun ⟨c⟩ => ⟨?_⟩, fun ⟨c⟩ => ⟨?_⟩⟩
  · let _ := c
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) (Fin n → ℝ) :=
      (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.chartedSpace
    exact ChartedSpace.comp (EuclideanSpace ℝ (Fin n)) (Fin n → ℝ) X
  · let _ := c
    let _ : ChartedSpace (Fin n → ℝ) (EuclideanSpace ℝ (Fin n)) :=
      (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.symm.chartedSpace
    exact ChartedSpace.comp (Fin n → ℝ) (EuclideanSpace ℝ (Fin n)) X

/-- In a manifold every neighbourhood of a point contains a disk around it, so local constancy is
never an empty condition there. -/
theorem exists_disk_le_of_mem {X : Type u} [TopologicalSpace X] {n : ℕ}
    [h : Fact (T2Space X ∧ SecondCountableTopology X ∧ Nonempty (ChartedSpace (Fin n → ℝ) X))]
    {V : Opens X} {x : X} (hx : x ∈ V) :
    ∃ U : Opens X, x ∈ U ∧ U ≤ V ∧ Nonempty (U ≃ₜ (Fin n → ℝ)) := by
  obtain ⟨-, -, ⟨c⟩⟩ := fact_isManifold_iff.1 h.out
  let Ψ := chartAt (EuclideanSpace ℝ (Fin n)) x
  have hmem : Ψ x ∈ Ψ.target ∩ Ψ.symm ⁻¹' (V : Set X) :=
    ⟨Ψ.map_source (mem_chart_source _ x), by
      show Ψ.symm (Ψ x) ∈ V
      rwa [Ψ.left_inv (mem_chart_source _ x)]⟩
  obtain ⟨r, hr, hball⟩ :=
    Metric.isOpen_iff.1 (Ψ.isOpen_inter_preimage_symm V.2) (Ψ x) hmem
  let Φ := (OpenPartialHomeomorph.univBall (Ψ x) r).trans Ψ.symm
  have hsrc : Φ.source = Set.univ := by
    refine Set.eq_univ_of_forall fun y => ?_
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.univBall_source]
    refine ⟨trivial, (hball ?_).1⟩
    rw [← OpenPartialHomeomorph.univBall_target _ hr]
    exact (OpenPartialHomeomorph.univBall (Ψ x) r).map_source (by simp)
  refine ⟨⟨Φ.target, Φ.open_target⟩, ?_, fun z hz => ?_,
    ⟨((((Homeomorph.setCongr hsrc).trans (Homeomorph.Set.univ _)).symm.trans
      Φ.toHomeomorphSourceTarget).symm).trans (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph⟩⟩
  · show x ∈ Φ.target
    refine ⟨mem_chart_source _ x, ?_⟩
    show Ψ x ∈ (OpenPartialHomeomorph.univBall (Ψ x) r).target
    rw [OpenPartialHomeomorph.univBall_target _ hr]
    exact Metric.mem_ball_self hr
  · obtain ⟨h1, h2⟩ := hz
    change Ψ z ∈ (OpenPartialHomeomorph.univBall (Ψ x) r).target at h2
    rw [OpenPartialHomeomorph.univBall_target _ hr] at h2
    have h3 : Ψ.symm (Ψ z) ∈ V := (hball h2).2
    rwa [Ψ.left_inv h1] at h3

/-- A non-empty manifold has one dimension: local constancy of another dimension is not defined
on it. -/
theorem isManifold_dim_unique {X : Type u} [TopologicalSpace X] [Nonempty X] {m n : ℕ}
    (hm : IsCollarGluing.IsManifold m X) (hn : IsCollarGluing.IsManifold n X) : m = n := by
  have key : ∀ d, IsCollarGluing.IsManifold d X → TopManifold.IsTopologicalManifold d X := by
    rintro d ⟨h1, h2, ⟨c⟩⟩
    exact ⟨h2, h1, fun x => Or.inl ⟨chartAt (EuclideanSpace ℝ (Fin d)) x, mem_chart_source _ x⟩⟩
  exact (key m hm).dim_unique (key n hn)

/-- The line is no manifold of dimension `0`, nor of any dimension but `1`. -/
theorem not_isManifold_real {n : ℕ} (hn : n ≠ 1) : ¬ IsCollarGluing.IsManifold n ℝ :=
  fun h => hn (isManifold_dim_unique h
    (fact_isManifold_iff.1 QuantisationTheory.fact_isManifold_real.out))

/-- The plane is a manifold of dimension `2` and of no other. -/
theorem isManifold_plane_iff {n : ℕ} :
    IsCollarGluing.IsManifold n (Fin 2 → ℝ) ↔ n = 2 :=
  have h2 := fact_isManifold_iff.1 (QuantisationTheory.fact_isManifold_pi 2).out
  ⟨fun h => isManifold_dim_unique h h2, fun h => h ▸ h2⟩

end Domain

/-! ### Constructible algebras for the one-stratum stratification -/

section Constructible

variable {X : Type u} [TopologicalSpace X] {n : ℕ} (C : SymmetricMonoidalInfinityCategory.{u})
  (A : nerve (OpenFam X) ⟶ C.total)

/-- A basic neighbourhood in a space of the one dimension `n` is a disk. -/
theorem nonempty_homeomorph_of_isStratifiedBasicNbhd {U : Opens X} {x : X}
    (h : IsStratifiedBasicNbhd (n + 1) (fun _ => n) U x) :
    Nonempty (U ≃ₜ (Fin n → ℝ)) := by
  obtain ⟨-, L, _, _, sL, e, hL, -, -⟩ := h
  rw [IsFilteredStratification] at hL
  have : IsEmpty L := ⟨fun l => by have := hL.2.2.1 l; dsimp only at this; omega⟩
  exact ⟨e.trans ((Homeomorph.prodUnique _ (OpenCone L)).trans
    (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph)⟩

/-- A disk is a basic neighbourhood centred at each of its points. -/
theorem isStratifiedBasicNbhd_of_homeomorph {U : Opens X} (e : U ≃ₜ (Fin n → ℝ)) (x : U) :
    IsStratifiedBasicNbhd (n + 1) (fun _ => n) U x := by
  refine ⟨x.2, PEmpty.{u + 1}, inferInstance, inferInstance, PEmpty.elim,
    ((e.trans (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.symm).trans
      (Homeomorph.addRight (-((EuclideanSpace.equiv (Fin n) ℝ).symm (e x))))).trans
      (Homeomorph.prodUnique _ (OpenCone PEmpty.{u + 1})).symm,
    isFilteredStratification_isEmpty _ _, fun y => ?_, ?_⟩
  · generalize hc : Prod.snd _ = c
    obtain rfl : c = OpenCone.apex := Subsingleton.elim _ _
    rfl
  · refine Prod.ext ?_ (Subsingleton.elim _ _)
    change (EuclideanSpace.equiv (Fin n) ℝ).symm (e x) +
      -(EuclideanSpace.equiv (Fin n) ℝ).symm (e x) = 0
    exact add_neg_cancel _

variable [Fact (T2Space X ∧ SecondCountableTopology X ∧ Nonempty (ChartedSpace (Fin n → ℝ) X))]

/-- On a manifold stratified by its one dimension `n` the locally constant factorization algebras
are the constructible ones. -/
theorem isLocallyConstantFactorizationAlgebra_iff_isConstructible
    (hX : IsFilteredStratification (n + 1) X fun _ => n) :
    IsLocallyConstantFactorizationAlgebra n C A ↔
      IsConstructibleFactorizationAlgebra (n + 1) (fun _ => n) C A := by
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    exact ⟨hX, h1, h2, h3, fun x y U W hUW _ hU hW => h4 U W hUW
      (nonempty_homeomorph_of_isStratifiedBasicNbhd hU)
      (nonempty_homeomorph_of_isStratifiedBasicNbhd hW)⟩
  · rintro ⟨-, h1, h2, h3, h4⟩
    refine ⟨⟨h1, h2, h3⟩, fun U W hUW ⟨eU⟩ ⟨eW⟩ => ?_⟩
    exact h4 (eU.symm 0).1 (eU.symm 0).1 U W hUW rfl
      (isStratifiedBasicNbhd_of_homeomorph eU (eU.symm 0))
      (isStratifiedBasicNbhd_of_homeomorph eW ⟨(eU.symm 0).1, hUW (eU.symm 0).2⟩)

/-- The objects of the ∞-category of locally constant factorization algebras are exactly
these algebras. -/
theorem homVertexEquiv_mem_locallyConstantFactorizationAlgebras_iff :
    homVertexEquiv _ C.total A ∈
        (locallyConstantFactorizationAlgebras X n C).obj (op ⦋0⦌) ↔
      IsLocallyConstantFactorizationAlgebra n C A := by
  constructor
  · rintro ⟨-, h⟩
    have h' := (vertex_mem_fullSubcomplex_iff _).1 h
    rw [Set.mem_ofPred_eq, Equiv.symm_apply_apply] at h'
    exact h'
  · intro h
    refine ⟨⟨?_, (vertex_mem_fullSubcomplex_iff _).2 ?_⟩, (vertex_mem_fullSubcomplex_iff _).2 ?_⟩
    · rw [vertex_mem_fibre_iff]
      exact congrArg (homVertexEquiv (nerve (OpenFam X)) NFin.{u}) h.1.1.1
    · rw [Set.mem_ofPred_eq, Equiv.symm_apply_apply]
      exact h.1.1
    · rw [Set.mem_ofPred_eq, Equiv.symm_apply_apply]
      exact h

/-- The ∞-category is full among all algebras: a simplex of algebras whose vertices are locally
constant factorization algebras lies in it. -/
theorem mem_locallyConstantFactorizationAlgebras_iff (d : SimplexCategoryᵒᵖ)
    (x : ((ihom (nerve (OpenFam X))).obj C.total).obj d) :
    x ∈ (locallyConstantFactorizationAlgebras X n C).obj d ↔
      x ∈ (operadAlgebras (OpenFam.proj X) C.proj).obj d ∧
        ∀ v : ⦋0⦌ ⟶ d.unop, IsLocallyConstantFactorizationAlgebra n C
          ((homVertexEquiv _ C.total).symm (((ihom (nerve (OpenFam X))).obj C.total).map v.op x)) :=
  Iff.rfl

end Constructible

/-! ### Values in sets with the cartesian product -/

section Sets

variable {X : Type 1} [TopologicalSpace X] {α : Type} (π : α → X)

/-- The finite sets of points of the opens form a factorization algebra in sets: a finite subset
of a disjoint union is one family of finite subsets, and lies in a member of every Weiss
cover. -/
theorem isFactorizationAlgebra_finitePoints :
    IsFactorizationAlgebra setsCategory (finitePoints π).algebra := by
  refine ⟨(finitePoints π).isOperadMap_algebra, fun U hU => ?_, fun U S hS hS' => ?_⟩
  · refine ((finitePoints π).isCoCartesianEdge_algebra_iff U hU).2 fun t => ?_
    refine ⟨fun a => ⟨t.1 ∩ {p | π p ∈ U.mem a}, t.2.1.subset Set.inter_subset_left,
      Set.inter_subset_right⟩, Set.ext fun p => ?_, fun x hx => funext fun a => ?_⟩
    · refine Set.mem_iUnion.trans ⟨fun ⟨_, hp, _⟩ => hp, fun hp => ?_⟩
      obtain ⟨a, ha⟩ := Opens.mem_iSup.1 (t.2.2 hp)
      exact ⟨a, hp, ha⟩
    · refine Subtype.ext (Set.ext fun p => ⟨fun hp => ⟨?_, (x a).2.2 hp⟩, ?_⟩)
      · exact hx.subset (Set.mem_iUnion.2 ⟨a, hp⟩)
      · rintro ⟨hp, ha⟩
        obtain ⟨b, hb⟩ := Set.mem_iUnion.1 (hx.symm.subset hp)
        obtain rfl : b = a := by
          by_contra h
          exact Set.disjoint_left.1 (hU h) ((x b).2.2 hb) ha
        exact hb
  · refine ((finitePoints π).exists_colimitCocone_algebra_iff hS fun _ _ _ h => h).2
      fun t ht htU => ?_
    classical
    obtain ⟨W, hW, htW⟩ := hS' (ht.toFinset.image π) (by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
      exact htU (ht.mem_toFinset.1 hp))
    exact ⟨⟨W, W, hW, le_rfl⟩,
      fun p hp => htW (Finset.mem_image_of_mem π (ht.mem_toFinset.2 hp))⟩

/-- On the integers the finite subsets form a locally constant algebra of dimension `0`: the
disks are the single points. -/
theorem isLocallyConstantFactorizationAlgebra_finiteSubsets :
    IsLocallyConstantFactorizationAlgebra 0 setsCategory
      (finitePoints fun z : ℤ => ULift.up.{1} z).algebra := by
  refine ⟨isFactorizationAlgebra_finitePoints _, fun U W hUW ⟨eU⟩ ⟨eW⟩ => ?_⟩
  refine ((finitePoints _).isInvertibleEdge_algebra_iff hUW).2 fun t _ htW p hp => ?_
  have hW : ∀ x y : W, x = y := fun x y => eW.injective (Subsingleton.elim _ _)
  have h1 : (⟨_, htW hp⟩ : W) = ⟨_, hUW (eU.symm default).2⟩ := hW _ _
  have h2 : ULift.up.{1} p = (eU.symm default).1 := congrArg Subtype.val h1
  change ULift.up.{1} p ∈ U
  rw [h2]
  exact (eU.symm default).2

/-- The finite subsets of the integers are an object of the ∞-category of locally constant
algebras. -/
theorem finiteSubsets_mem_locallyConstantFactorizationAlgebras :
    homVertexEquiv (nerve (OpenFam (ULift.{1} ℤ))) setsCategory.total
        (finitePoints fun z : ℤ => ULift.up.{1} z).algebra ∈
      (locallyConstantFactorizationAlgebras (ULift.{1} ℤ) 0 setsCategory).obj (op ⦋0⦌) :=
  (homVertexEquiv_mem_locallyConstantFactorizationAlgebras_iff _ _).2
    isLocallyConstantFactorizationAlgebra_finiteSubsets

/-- The algebra of finite subsets of the integers takes a point to a set with two elements. -/
theorem nonempty_value_point_equiv_bool (z : ℤ) :
    Nonempty ((finitePoints fun y : ℤ => ULift.up.{1} y).Value
      (⟨({ULift.up z} : Set (ULift.{1} ℤ)), isOpen_discrete _⟩ : Opens (ULift.{1} ℤ)) ≃ Bool) := by
  classical
  refine ⟨⟨fun t => decide (z ∈ t.1), fun b => ⟨(if b then {z} else ∅ : Set ℤ), ?_, ?_⟩, ?_, ?_⟩⟩
  · cases b <;> simp [finitePoints]
  · cases b <;> simp [finitePoints]
  · rintro ⟨t, ht, htU⟩
    refine Subtype.ext (Set.ext fun y => ?_)
    have hy : y ∈ t → y = z := fun h => congrArg ULift.down (htU h)
    by_cases hz : z ∈ t
    · simpa [hz] using ⟨fun h => h ▸ hz, hy⟩
    · simpa [hz] using fun h => hz (hy h ▸ h)
  · intro b
    cases b <;> simp

/-- The constant algebra at the unit, with one element at every open, is locally constant on
every manifold. -/
theorem isLocallyConstantFactorizationAlgebra_unit (n : ℕ)
    [Fact (T2Space X ∧ SecondCountableTopology X ∧ Nonempty (ChartedSpace (Fin n → ℝ) X))] :
    IsLocallyConstantFactorizationAlgebra n setsCategory
        (finitePoints (Empty.elim : Empty → X)).algebra ∧
      ∀ U : Opens X, Nonempty (Unique ((finitePoints (Empty.elim : Empty → X)).Value U)) :=
  ⟨⟨isFactorizationAlgebra_finitePoints _, fun _ _ hUW _ _ =>
      ((finitePoints _).isInvertibleEdge_algebra_iff hUW).2 fun _ _ _ p _ => p.elim⟩,
    fun _ => ⟨⟨⟨⟨(∅ : Set Empty), Set.finite_empty, Set.empty_subset _⟩⟩,
      fun t => Subtype.ext (Set.ext fun p => p.elim)⟩⟩⟩

/-- In particular on the plane, where the disks are the opens homeomorphic to `ℝ²`. -/
theorem isLocallyConstantFactorizationAlgebra_unit_plane :
    IsLocallyConstantFactorizationAlgebra 2 setsCategory
      (finitePoints (Empty.elim : Empty → ULift.{1} (Fin 2 → ℝ))).algebra :=
  (isLocallyConstantFactorizationAlgebra_unit 2).1

/-- All subsets of the opens of the integers multiply over disjoint opens, and are no
factorization algebra: an infinite subset lies in no finite open. -/
theorem not_isFactorizationAlgebra_allSubsets :
    ¬ IsFactorizationAlgebra setsCategory (allPoints fun z : ℤ => ULift.up.{1} z).algebra := by
  rintro ⟨-, -, h⟩
  obtain ⟨W, hW⟩ := ((allPoints _).exists_colimitCocone_algebra_iff
    (S := ({W | (W : Set (ULift.{1} ℤ)).Finite} : Set (Opens (ULift.{1} ℤ)))) (U := ⊤)
    (fun _ _ => le_top) fun _ _ _ h => h).1
    (h ⊤ _ (fun _ _ => le_top) fun t _ => ⟨⟨t, isOpen_discrete _⟩, t.finite_toSet, subset_rfl⟩)
    Set.univ trivial (fun _ _ => trivial)
  obtain ⟨W', hW', hle⟩ := W.exists_le
  exact Set.infinite_univ ((hW'.preimage ULift.up_injective.injOn).subset
    fun z hz => hle (hW hz))

/-- A cover by single points is not enough for codescent: the subset of both points of a space
of two lies in neither. -/
theorem not_exists_colimitCocone_pointCover :
    ¬ ∀ hS : (∀ W ∈ ({W | (W : Set (ULift.{1} (Fin 2))).Subsingleton} :
        Set (Opens (ULift.{1} (Fin 2)))),
        W ≤ (⊤ : Opens (ULift.{1} (Fin 2)))),
      ∃ (h : nerve (OpenFam.Sieve ({W |
          (W : Set (ULift.{1} (Fin 2))).Subsingleton} : Set (Opens (ULift.{1} (Fin 2))))) ⊗ Δ[1] ⟶
            (underlying setsCategory.proj : SSet.{1}))
        (c : (underlying setsCategory.proj : SSet.{1}) _⦋0⦌),
        h ≫ (underlying setsCategory.proj).ι = nerveHomotopy (OpenFam.toTop hS) ≫
            (finitePoints fun z : Fin 2 => ULift.up.{1} z).algebra ∧
          c.1 = (finitePoints fun z : Fin 2 => ULift.up.{1} z).algebra.app (op ⦋0⦌)
            (ComposableArrows.mk₀ (OpenFam.single.obj ⊤)) ∧ IsColimitCocone h c := by
  intro h
  obtain ⟨W, hW⟩ := ((finitePoints _).exists_colimitCocone_algebra_iff _ fun _ _ _ h => h).1
    (h fun _ _ => le_top) Set.univ Set.finite_univ (fun _ _ => trivial)
  obtain ⟨W', hW', hle⟩ := W.exists_le
  exact absurd (congrArg ULift.down (hW' (hle (hW (Set.mem_univ (0 : Fin 2))))
    (hle (hW (Set.mem_univ (1 : Fin 2)))))) (by decide)

/-- On the line the finite subsets are a factorization algebra that is not locally constant. -/
theorem not_isLocallyConstantFactorizationAlgebra_finiteSubsetsLine :
    IsFactorizationAlgebra setsCategory (finitePoints fun x : ℝ => ULift.up.{1} x).algebra ∧
      ¬ IsLocallyConstantFactorizationAlgebra 1 setsCategory
        (finitePoints fun x : ℝ => ULift.up.{1} x).algebra := by
  refine ⟨isFactorizationAlgebra_finitePoints _, fun h => ?_⟩
  let B : ℝ → Opens (ULift.{1} ℝ) := fun r =>
    ⟨ULift.down ⁻¹' Metric.ball 0 r, Metric.isOpen_ball.preimage continuous_uliftDown⟩
  have he : ∀ r : ℝ, 0 < r → Nonempty (B r ≃ₜ (Fin 1 → ℝ)) := fun r hr => by
    obtain ⟨e⟩ := nonempty_homeomorph_ball r hr
    exact ⟨(Homeomorph.ulift.subtype fun _ => Iff.rfl).trans e⟩
  have h12 := ((finitePoints _).isInvertibleEdge_algebra_iff _).1
    (h.2 (B 1) (B 2) (fun x hx => Metric.ball_subset_ball one_le_two hx) (he 1 one_pos)
      (he 2 two_pos)) {(1 : ℝ)} (Set.finite_singleton _)
    (by rintro _ rfl; simp [finitePoints, B])
  have h1 : (ULift.up.{1} (1 : ℝ)) ∈ B 1 := h12 rfl
  simp [B] at h1

end Sets

/-! ### The ∞-category -/

/-- The open itself is no object of the ∞-category of locally constant algebras. -/
theorem openItself_notMem_locallyConstantFactorizationAlgebras :
    homVertexEquiv (nerve (OpenFam ℝ)) (sumCategory (SetSemiring ℝ)).total
        (sumAlgebra (isSuperadditive_strataMet fun x : ℝ => x)) ∉
      (locallyConstantFactorizationAlgebras ℝ 1 (sumCategory (SetSemiring ℝ))).obj (op ⦋0⦌) :=
  fun h => not_isLocallyConstantFactorizationAlgebra_openItself.2
    ((homVertexEquiv_mem_locallyConstantFactorizationAlgebras_iff _ _).1 h)

/-- Whether an open of `ℝⁿ` is non-empty is an object of the ∞-category of locally constant
algebras. -/
theorem nonempty_mem_locallyConstantFactorizationAlgebras (n : ℕ) :
    homVertexEquiv (nerve (OpenFam (Fin n → ℝ))) (sumCategory (SetSemiring Unit)).total
        (sumAlgebra (isSuperadditive_strataMet fun _ : Fin n → ℝ => ())) ∈
      (locallyConstantFactorizationAlgebras (Fin n → ℝ) n
        (sumCategory (SetSemiring Unit))).obj (op ⦋0⦌) :=
  (homVertexEquiv_mem_locallyConstantFactorizationAlgebras_iff _ _).2
    (isLocallyConstantFactorizationAlgebra_nonempty n)

/-- Locally constant factorization algebras form an ∞-category. -/
theorem quasicategory_locallyConstantFactorizationAlgebras {X : Type u} [TopologicalSpace X]
    (n : ℕ) [Fact (T2Space X ∧ SecondCountableTopology X ∧ Nonempty (ChartedSpace (Fin n → ℝ) X))]
    (C : SymmetricMonoidalInfinityCategory.{u}) :
    Quasicategory (locallyConstantFactorizationAlgebras X n C : SSet.{u}) := by
  have : InnerFibration C.proj := C.isSymmetricMonoidal.isCoCartesianFibration.1
  have h : Quasicategory (operadAlgebras (OpenFam.proj X) C.proj : SSet.{u}) :=
    quasicategory_inf_fullSubcomplex _ _
  have := h
  exact quasicategory_inf_fullSubcomplex _ _

/-- Forgetting every member of every family is natural and is no morphism of algebras: it does
not lie over pointed finite sets. -/
theorem forgetEdge_notMem_locallyConstantFactorizationAlgebras :
    mapSimplex (nerveHomotopy
        (forgetTransformation (isSuperadditive_strataMet fun _ : Fin 1 → ℝ => ()))) ∉
      (locallyConstantFactorizationAlgebras (Fin 1 → ℝ) 1
        (sumCategory (SetSemiring Unit))).obj (op ⦋1⦌) := by
  rintro ⟨⟨hfib, -⟩, -⟩
  obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hfib
  obtain rfl : f = SimplexCategory.σ 0 := Subsingleton.elim _ _
  have h : nerveHomotopy
        (forgetTransformation (isSuperadditive_strataMet fun _ : Fin 1 → ℝ => ())) ≫
        SumFam.proj (SetSemiring Unit) = fst _ Δ[1] ≫ OpenFam.proj (Fin 1 → ℝ) := by
    apply mapSimplex_injective
    rw [← ihom_map_app_mapSimplex, ← σ_mapVertex]
    exact hf.symm
  have h1 := congrArg (fun g => g.app (op ⦋1⦌)
    ((ComposableArrows.mk₁ (𝟙 (OpenFam.single.obj (⊤ : Opens (Fin 1 → ℝ))))),
      yonedaEquiv (𝟙 (Δ[1] : SSet.{0})))) h
  have h2 := Functor.congr_hom h1 (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
  exact Option.some_ne_none (0 : Fin 1)
    ((congrFun h2 (0 : Fin 1)).symm : (some (0 : Fin 1) : Option (Fin 1)) = none)

end FactorizationHomology
