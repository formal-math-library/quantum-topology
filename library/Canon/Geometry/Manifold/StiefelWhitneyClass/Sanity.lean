/-
Tests for the Stiefel–Whitney classes of a manifold.
-/
import Canon.AlgebraicTopology.StiefelWhitneyClass.Sanity
import Canon.Geometry.Manifold.StiefelWhitneyClass
import Canon.Lemmas.Manifold.MoebiusStripLoop
import Canon.Lemmas.RelativeCohomology.ReversingLoop

/-!
# Tests for `Manifold.IsStiefelWhitneyClasses`

* At most one family of classes and one element of the cohomology ring are the Stiefel–Whitney
  classes and the total Stiefel–Whitney class of a manifold.
* The class `w_i(M)` is the class that the Thom isomorphism of the tangent bundle sends to
  `Sq^i u`; it vanishes for `i` above the dimension; `w_0(M)` is the unit of the cohomology ring.
* The component of degree `i` of `w(M)` is `w_i(M)`, for every `i`, and this describes `w(M)`;
  `w(M)` is the sum of the classes `w_i(M)` with `i` at most any bound above the dimension.
* The classes of `M` are those of any vector bundle over `M` isomorphic to the tangent bundle;
  a vector field without zeros makes the class of degree the dimension vanish.
* A real vector space `E` as a manifold: its tangent bundle has the topology of the trivial
  bundle `E × E`, so its classes are those of the trivial bundle.
* The point `ℝ^0`, a compact manifold, and the line `ℝ^1`: the classes are `w_0 = 1` and
  `w_i = 0` for `i ≥ 1`, and `w = 1`, nothing else; in particular `w` is not zero.
* The circle `S¹`, a compact manifold of dimension `1` that is not contractible: its tangent
  bundle is trivialised by an invariant vector field, so `w_0(S¹) = 1`, `w_i(S¹) = 0` for
  `i ≥ 1` and `w(S¹) = 1`, nothing else.
* The open Möbius strip, a surface whose tangent bundle is not trivial: its class `w_1` is not
  zero, so its total class is not the unit and its classes are not those of a trivial bundle.
-/

namespace Manifold

universe u w v

open AlgebraicTopology

open scoped Manifold ContDiff DirectSum

section General

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type w} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {w w' : ∀ i : ℕ, singularCohomologyB (ZMod 2) M (ZMod 2) i}
  {t t' : singularCohomologyRing (ZMod 2) M}

/-- **At most one.**  Two families of classes, with two elements of the cohomology ring, that are
the Stiefel–Whitney classes and the total Stiefel–Whitney class of `M` are equal. -/
theorem isStiefelWhitneyClasses_unique (h : IsStiefelWhitneyClasses I M w t)
    (h' : IsStiefelWhitneyClasses I M w' t') : w = w' ∧ t = t' := by
  have hw : w = w' := Bundle.isTotalStiefelWhitneyClass_unique _ E _ h.1 h'.1
  subst hw
  exact ⟨rfl, h.2.trans h'.2.symm⟩

/-- **Thom's formula for the tangent bundle.**  If `u` is a fundamental cohomology class of the
tangent bundle and `x` a class of `H^i(M)` with `π^* x ∪ u = Sq^i u`, then `w_i(M)` is `x`, read
as a class of the space `M`. -/
theorem isStiefelWhitneyClasses_apply_eq_forget (h : IsStiefelWhitneyClasses I M w t) (i : ℕ)
    {u : relativeCohomology (ZMod 2) (Bundle.TotalSpace E (TangentSpace I : M → Type u))
      (ZMod 2) (Bundle.deletedSpace E (TangentSpace I : M → Type u)) (Module.finrank ℝ E)}
    (hu : Bundle.IsModTwoFundamentalClass (Module.finrank ℝ E) E
      (TangentSpace I : M → Type u) u)
    (x : relativeCohomology (ZMod 2) M (ZMod 2) ∅ i)
    (hx : Bundle.modTwoCupMap E (TangentSpace I : M → Type u) u i x =
      steenrodSq i (Bundle.deletedSpace E (TangentSpace I : M → Type u))
        (Nat.add_comm (Module.finrank ℝ E) i) u) :
    w i = relativeCohomology.forget (ZMod 2) M (ZMod 2) ∅ i x := by
  obtain ⟨u', y, -, huniq, -, hyuniq, hy⟩ := h.1.apply i
  obtain rfl := huniq u hu
  rw [← hy, hyuniq x hx]

/-- **The classes of degree above the dimension vanish.** -/
theorem isStiefelWhitneyClasses_apply_eq_zero_of_lt (h : IsStiefelWhitneyClasses I M w t)
    {i : ℕ} (hi : Module.finrank ℝ E < i) : w i = 0 :=
  Bundle.isTotalStiefelWhitneyClass_apply_eq_zero_of_lt _ E _ h.1 hi

/-- **The class `w_0(M)` is the unit** of the cohomology ring. -/
theorem isStiefelWhitneyClasses_apply_zero (h : IsStiefelWhitneyClasses I M w t) :
    DirectSum.of (fun n : ℕ => singularCohomologyB (ZMod 2) M (ZMod 2) n) 0 (w 0) = 1 :=
  congrArg (DirectSum.of (fun n : ℕ => singularCohomologyB (ZMod 2) M (ZMod 2) n) 0)
    (Bundle.isTotalStiefelWhitneyClass_apply_zero _ E _ h.1)

/-- The component of degree `i` of the sum of the classes `w j`, over the degrees `j` up to a
bound `N`, is `w i` when `i ≤ N`, and zero otherwise. -/
theorem sum_of_apply (w : ∀ i : ℕ, singularCohomologyB (ZMod 2) M (ZMod 2) i) (N i : ℕ) :
    (∑ j ∈ Finset.range (N + 1),
      DirectSum.of (fun n : ℕ => singularCohomologyB (ZMod 2) M (ZMod 2) n) j (w j)) i =
      if i ≤ N then w i else 0 := by
  rw [DFinsupp.finsetSum_apply]
  split_ifs with hi
  · rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.2 (by omega))
      fun j _ hj => DirectSum.of_eq_of_ne _ _ _ hj.symm, DirectSum.of_eq_same]
  · exact Finset.sum_eq_zero fun j hj => DirectSum.of_eq_of_ne _ _ _ (by
      rw [Finset.mem_range] at hj
      omega)

/-- **The component of degree `i` of `w(M)` is `w_i(M)`**, for every `i`: also above the
dimension, where both are zero. -/
theorem isStiefelWhitneyClasses_component (h : IsStiefelWhitneyClasses I M w t) (i : ℕ) :
    (show ⨁ n : ℕ, singularCohomologyB (ZMod 2) M (ZMod 2) n from t) i = w i := by
  rw [h.2]
  refine (sum_of_apply M w _ i).trans ?_
  split_ifs with hi
  · rfl
  · exact (isStiefelWhitneyClasses_apply_eq_zero_of_lt I M h (by omega)).symm

/-- **The classes of `M` are those of the tangent bundle, and `w(M)` is the element with the
components `w_i(M)`.**  The family `w` and the element `t` are the Stiefel–Whitney classes and
the total class of `M` exactly when the series of the classes `w i` is the total
Stiefel–Whitney class of the tangent bundle and the component of degree `i` of `t` is `w i`,
for every `i`. -/
theorem isStiefelWhitneyClasses_iff_component
    (w : ∀ i : ℕ, singularCohomologyB (ZMod 2) M (ZMod 2) i)
    (t : singularCohomologyRing (ZMod 2) M) :
    IsStiefelWhitneyClasses I M w t ↔
      Bundle.IsTotalStiefelWhitneyClass (Module.finrank ℝ E) E (TangentSpace I : M → Type u)
          w ∧
        ∀ i, (show ⨁ n : ℕ, singularCohomologyB (ZMod 2) M (ZMod 2) n from t) i = w i := by
  constructor
  · exact fun h => ⟨h.1, isStiefelWhitneyClasses_component I M h⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    change (show ⨁ n : ℕ, singularCohomologyB (ZMod 2) M (ZMod 2) n from t) = _
    refine DFinsupp.ext fun i => (h2 i).trans ?_
    refine Eq.symm ((sum_of_apply M w _ i).trans ?_)
    split_ifs with hi
    · rfl
    · exact (Bundle.isTotalStiefelWhitneyClass_apply_eq_zero_of_lt _ E _ h1 (by omega)).symm

/-- **The total class is the sum of the classes** `w_i(M)` with `i` at most any bound `N` that
is at least the dimension, each put in its degree of the cohomology ring: the classes of degree
above the dimension add nothing. -/
theorem isStiefelWhitneyClasses_eq_sum (h : IsStiefelWhitneyClasses I M w t) {N : ℕ}
    (hN : Module.finrank ℝ E ≤ N) :
    t = (show ⨁ n : ℕ, singularCohomologyB (ZMod 2) M (ZMod 2) n from
      ∑ i ∈ Finset.range (N + 1),
        DirectSum.of (fun n : ℕ => singularCohomologyB (ZMod 2) M (ZMod 2) n) i (w i)) := by
  rw [h.2]
  refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun j _ hj => ?_
  rw [isStiefelWhitneyClasses_apply_eq_zero_of_lt I M h (by
    rw [Finset.mem_range] at hj
    omega)]
  exact map_zero _

/-- If the classes of `M` are `w_0 = 1` and `w_i = 0` for `i ≥ 1`, the total class of `M` is
the unit of the cohomology ring. -/
theorem isStiefelWhitneyClasses_eq_one (h : IsStiefelWhitneyClasses I M w t)
    (hw : w = (1 : CohomologySeries M)) : t = 1 := by
  rw [h.2, Finset.sum_range_succ', Finset.sum_eq_zero, zero_add]
  · exact congrArg (DirectSum.of (fun n : ℕ => singularCohomologyB (ZMod 2) M (ZMod 2) n) 0)
      (congrFun hw 0)
  · intro j _
    have hj : w (j + 1) = 0 := congrFun hw (j + 1)
    rw [hj, map_zero]

/-- **Any bundle isomorphic to the tangent bundle gives the classes of `M`.**  If a real vector
bundle over `M`, of rank the dimension of `M`, has a total space homeomorphic to the tangent
bundle of `M` by a homeomorphism that commutes with the projections and sends the zero vectors,
and only them, to zero vectors, then the Stiefel–Whitney classes of `M` are those of that
bundle. -/
theorem isStiefelWhitneyClasses_iff_of_homeomorph {F : Type v} {V : M → Type u}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [∀ b, AddCommMonoid (V b)] [∀ b, Module ℝ (V b)] [TopologicalSpace (Bundle.TotalSpace F V)]
    [∀ b, TopologicalSpace (V b)] [FiberBundle F V] [VectorBundle ℝ F V]
    (hF : Module.finrank ℝ E = Module.finrank ℝ F)
    (Φ : TangentBundle I M ≃ₜ Bundle.TotalSpace F V) (hproj : ∀ x, (Φ x).proj = x.proj)
    (hzero : ∀ x, (Φ x).2 = 0 ↔ x.2 = 0)
    (w : ∀ i : ℕ, singularCohomologyB (ZMod 2) M (ZMod 2) i)
    (t : singularCohomologyRing (ZMod 2) M) :
    IsStiefelWhitneyClasses I M w t ↔
      Bundle.IsTotalStiefelWhitneyClass (Module.finrank ℝ E) F V w ∧
        ∀ i, (show ⨁ n : ℕ, singularCohomologyB (ZMod 2) M (ZMod 2) n from t) i = w i := by
  rw [isStiefelWhitneyClasses_iff_component]
  exact and_congr_left' (Bundle.isTotalStiefelWhitneyClass_congr_homeomorph
    (Module.finrank ℝ E) hF Φ hproj hzero w)

/-- **A vector field without zeros makes the top class vanish.**  If `M`, of dimension `n`, has
a continuous vector field `σ` that takes no zero value, then `w_n(M) = 0`. -/
theorem isStiefelWhitneyClasses_apply_dim_eq_zero_of_vectorField (σ : C(M, TangentBundle I M))
    (hσ : ∀ x, (σ x).proj = x) (hσ0 : ∀ x, (σ x).2 ≠ 0) (h : IsStiefelWhitneyClasses I M w t) :
    w (Module.finrank ℝ E) = 0 :=
  Bundle.isTotalStiefelWhitneyClass_apply_rank_eq_zero_of_section _ E _ σ hσ hσ0 h.1

end General

section ModelSpace

/-- **A real vector space as a manifold.**  The tangent bundle of a real vector space `E` of
finite dimension has the topology of the trivial bundle `E × E`, so the Stiefel–Whitney classes
of `E` are those of the trivial bundle with fibre `E` over `E`. -/
theorem isStiefelWhitneyClasses_modelSpace_iff (E : Type u) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (w : ∀ i : ℕ, singularCohomologyB (ZMod 2) E (ZMod 2) i)
    (t : singularCohomologyRing (ZMod 2) E) :
    IsStiefelWhitneyClasses 𝓘(ℝ, E) E w t ↔
      Bundle.IsTotalStiefelWhitneyClass (Module.finrank ℝ E) E (Bundle.Trivial E E) w ∧
        ∀ i, (show ⨁ n : ℕ, singularCohomologyB (ZMod 2) E (ZMod 2) n from t) i = w i := by
  have ht : @Eq (TopologicalSpace (Bundle.TotalSpace E (Bundle.Trivial E E)))
      (instTopologicalSpaceTangentBundle (I := 𝓘(ℝ, E)) (M := E))
      (Bundle.Trivial.topologicalSpace E E) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).induced_eq.symm.trans
      (Bundle.Trivial.homeomorphProd E E).induced_eq
  rw [isStiefelWhitneyClasses_iff_component]
  exact and_congr_left' (@Bundle.isTotalStiefelWhitneyClass_congr_topology E _
    (Module.finrank ℝ E) E (Bundle.Trivial E E) _ _ (fun _ => inferInstance)
    (fun _ => inferInstance) (fun _ => inferInstance)
    (instTopologicalSpaceTangentBundle (I := 𝓘(ℝ, E)) (M := E))
    (Bundle.Trivial.topologicalSpace E E) (TangentSpace.fiberBundle (I := 𝓘(ℝ, E)) (M := E))
    (Bundle.Trivial.fiberBundle E E) (TangentSpace.vectorBundle (I := 𝓘(ℝ, E)) (M := E))
    (Bundle.Trivial.vectorBundle ℝ E E) ht w)

end ModelSpace

section Examples

/-- **The point.**  The Stiefel–Whitney classes of the point `ℝ^0`, a compact manifold of
dimension `0`, are `w_0 = 1` and `w_i = 0` for `i ≥ 1`, and its total Stiefel–Whitney class is
the unit of the cohomology ring; nothing else. -/
theorem isStiefelWhitneyClasses_point_iff
    (w : ∀ i : ℕ, singularCohomologyB (ZMod 2) (Fin 0 → ℝ) (ZMod 2) i)
    (t : singularCohomologyRing (ZMod 2) (Fin 0 → ℝ)) :
    IsStiefelWhitneyClasses 𝓘(ℝ, Fin 0 → ℝ) (Fin 0 → ℝ) w t ↔
      w = (1 : CohomologySeries (Fin 0 → ℝ)) ∧ t = 1 := by
  have key : Bundle.IsTotalStiefelWhitneyClass (Module.finrank ℝ (Fin 0 → ℝ)) (Fin 0 → ℝ)
      (Bundle.Trivial (Fin 0 → ℝ) (Fin 0 → ℝ)) w ↔ w = (1 : CohomologySeries (Fin 0 → ℝ)) := by
    rw [Module.finrank_fin_fun]
    exact Bundle.isTotalStiefelWhitneyClass_trivial_fin_zero_iff (Fin 0 → ℝ) w
  constructor
  · intro h
    have hw := key.1 ((isStiefelWhitneyClasses_modelSpace_iff (Fin 0 → ℝ) w t).1 h).1
    exact ⟨hw, isStiefelWhitneyClasses_eq_one _ _ h hw⟩
  · rintro ⟨hw, rfl⟩
    refine (isStiefelWhitneyClasses_modelSpace_iff (Fin 0 → ℝ) w 1).2 ⟨key.2 hw, fun i => ?_⟩
    subst hw
    match i with
    | 0 => rfl
    | k + 1 => rfl

/-- **The line.**  The Stiefel–Whitney classes of the line `ℝ^1` are `w_0 = 1` and `w_i = 0` for
`i ≥ 1`, and its total Stiefel–Whitney class is the unit of the cohomology ring; nothing
else. -/
theorem isStiefelWhitneyClasses_line_iff
    (w : ∀ i : ℕ, singularCohomologyB (ZMod 2) (Fin 1 → ℝ) (ZMod 2) i)
    (t : singularCohomologyRing (ZMod 2) (Fin 1 → ℝ)) :
    IsStiefelWhitneyClasses 𝓘(ℝ, Fin 1 → ℝ) (Fin 1 → ℝ) w t ↔
      w = (1 : CohomologySeries (Fin 1 → ℝ)) ∧ t = 1 := by
  have key : Bundle.IsTotalStiefelWhitneyClass (Module.finrank ℝ (Fin 1 → ℝ)) (Fin 1 → ℝ)
      (Bundle.Trivial (Fin 1 → ℝ) (Fin 1 → ℝ)) w ↔ w = (1 : CohomologySeries (Fin 1 → ℝ)) := by
    rw [Module.finrank_fin_fun]
    exact Bundle.isTotalStiefelWhitneyClass_trivialLine_iff (Fin 1 → ℝ) w
  constructor
  · intro h
    have hw := key.1 ((isStiefelWhitneyClasses_modelSpace_iff (Fin 1 → ℝ) w t).1 h).1
    exact ⟨hw, isStiefelWhitneyClasses_eq_one _ _ h hw⟩
  · rintro ⟨hw, rfl⟩
    refine (isStiefelWhitneyClasses_modelSpace_iff (Fin 1 → ℝ) w 1).2 ⟨key.2 hw, fun i => ?_⟩
    subst hw
    match i with
    | 0 => rfl
    | k + 1 => rfl

/-- **Example: the point.**  The classes `w_0 = 1`, `w_i = 0` for `i ≥ 1`, and the unit of the
cohomology ring are the Stiefel–Whitney classes and the total Stiefel–Whitney class of the
point. -/
theorem isStiefelWhitneyClasses_point :
    IsStiefelWhitneyClasses 𝓘(ℝ, Fin 0 → ℝ) (Fin 0 → ℝ)
      (1 : CohomologySeries (Fin 0 → ℝ)) 1 :=
  (isStiefelWhitneyClasses_point_iff _ _).2 ⟨rfl, rfl⟩

/-- **Example: the line.**  The classes `w_0 = 1`, `w_i = 0` for `i ≥ 1`, and the unit of the
cohomology ring are the Stiefel–Whitney classes and the total Stiefel–Whitney class of the
line. -/
theorem isStiefelWhitneyClasses_line :
    IsStiefelWhitneyClasses 𝓘(ℝ, Fin 1 → ℝ) (Fin 1 → ℝ)
      (1 : CohomologySeries (Fin 1 → ℝ)) 1 :=
  (isStiefelWhitneyClasses_line_iff _ _).2 ⟨rfl, rfl⟩

/-- The first Stiefel–Whitney class of the line vanishes. -/
theorem isStiefelWhitneyClasses_line_apply_one
    {w : ∀ i : ℕ, singularCohomologyB (ZMod 2) (Fin 1 → ℝ) (ZMod 2) i}
    {t : singularCohomologyRing (ZMod 2) (Fin 1 → ℝ)}
    (h : IsStiefelWhitneyClasses 𝓘(ℝ, Fin 1 → ℝ) (Fin 1 → ℝ) w t) : w 1 = 0 :=
  congrFun ((isStiefelWhitneyClasses_line_iff w t).1 h).1 1

/-- The unit of the cohomology ring of a real vector space is not zero: its component of
degree `0` is the class of the constant cocycle `1`. -/
theorem one_ne_zero_modelSpace (k : ℕ) :
    (1 : singularCohomologyRing (ZMod 2) (Fin k → ℝ)) ≠ 0 := by
  intro h
  have h0 := congrArg
    (fun x : ⨁ n : ℕ, singularCohomologyB (ZMod 2) (Fin k → ℝ) (ZMod 2) n => x 0) h
  exact CohomologySeries.one_apply_zero_ne_zero (X := Fin k → ℝ) h0

/-- **The total class of the point is not zero**: the zero element of the cohomology ring is not
the total Stiefel–Whitney class of the point, with any family of classes. -/
theorem not_isStiefelWhitneyClasses_point_zero
    (w : ∀ i : ℕ, singularCohomologyB (ZMod 2) (Fin 0 → ℝ) (ZMod 2) i) :
    ¬ IsStiefelWhitneyClasses 𝓘(ℝ, Fin 0 → ℝ) (Fin 0 → ℝ) w 0 :=
  fun h => one_ne_zero_modelSpace 0 ((isStiefelWhitneyClasses_point_iff w 0).1 h).2.symm

/-- **The total class of the line is not zero.** -/
theorem not_isStiefelWhitneyClasses_line_zero
    (w : ∀ i : ℕ, singularCohomologyB (ZMod 2) (Fin 1 → ℝ) (ZMod 2) i) :
    ¬ IsStiefelWhitneyClasses 𝓘(ℝ, Fin 1 → ℝ) (Fin 1 → ℝ) w 0 :=
  fun h => one_ne_zero_modelSpace 1 ((isStiefelWhitneyClasses_line_iff w 0).1 h).2.symm

/-- **The class `w_0` of the point is not zero**: the zero family is not the family of the
Stiefel–Whitney classes of the point. -/
theorem not_isStiefelWhitneyClasses_point_zero_left
    (t : singularCohomologyRing (ZMod 2) (Fin 0 → ℝ)) :
    ¬ IsStiefelWhitneyClasses 𝓘(ℝ, Fin 0 → ℝ) (Fin 0 → ℝ) (fun _ => 0) t := fun h =>
  CohomologySeries.one_apply_zero_ne_zero (X := Fin 0 → ℝ)
    (congrFun ((isStiefelWhitneyClasses_point_iff _ t).1 h).1 0).symm

end Examples

section Circle

/-- **The circle.**  The Stiefel–Whitney classes of the circle `S¹`, a compact manifold of
dimension `1` that is not contractible, are `w_0 = 1` and `w_i = 0` for `i ≥ 1`, and its total
Stiefel–Whitney class `w(S¹)` is the unit of the cohomology ring; nothing else.  The tangent
bundle of the circle is trivialised by an invariant vector field. -/
theorem isStiefelWhitneyClasses_circle_iff
    (w : ∀ i : ℕ, singularCohomologyB (ZMod 2) Circle (ZMod 2) i)
    (t : singularCohomologyRing (ZMod 2) Circle) :
    IsStiefelWhitneyClasses (𝓡 1) Circle w t ↔ w = (1 : CohomologySeries Circle) ∧ t = 1 := by
  have key : Bundle.IsTotalStiefelWhitneyClass (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)))
      (EuclideanSpace ℝ (Fin 1)) (TangentSpace (𝓡 1) : Circle → Type) w ↔
        w = (1 : CohomologySeries Circle) := by
    rw [finrank_euclideanSpace_fin]
    exact Bundle.isTotalStiefelWhitneyClass_tangent_circle_iff w
  constructor
  · intro h
    have hw := key.1 h.1
    exact ⟨hw, isStiefelWhitneyClasses_eq_one _ _ h hw⟩
  · rintro ⟨hw, rfl⟩
    refine (isStiefelWhitneyClasses_iff_component (𝓡 1) Circle w 1).2 ⟨key.2 hw, fun i => ?_⟩
    subst hw
    match i with
    | 0 => rfl
    | k + 1 => rfl

/-- **Example: the circle.**  `w(S¹) = 1`: the classes `w_0 = 1`, `w_i = 0` for `i ≥ 1`, and the
unit of the cohomology ring are the Stiefel–Whitney classes and the total Stiefel–Whitney class
of the circle. -/
theorem isStiefelWhitneyClasses_circle :
    IsStiefelWhitneyClasses (𝓡 1) Circle (1 : CohomologySeries Circle) 1 :=
  (isStiefelWhitneyClasses_circle_iff _ _).2 ⟨rfl, rfl⟩

/-- The first Stiefel–Whitney class of the circle vanishes: the circle is orientable. -/
theorem isStiefelWhitneyClasses_circle_apply_one
    {w : ∀ i : ℕ, singularCohomologyB (ZMod 2) Circle (ZMod 2) i}
    {t : singularCohomologyRing (ZMod 2) Circle}
    (h : IsStiefelWhitneyClasses (𝓡 1) Circle w t) : w 1 = 0 :=
  congrFun ((isStiefelWhitneyClasses_circle_iff w t).1 h).1 1

/-- **The total class of the circle is not zero.** -/
theorem not_isStiefelWhitneyClasses_circle_zero
    (w : ∀ i : ℕ, singularCohomologyB (ZMod 2) Circle (ZMod 2) i) :
    ¬ IsStiefelWhitneyClasses (𝓡 1) Circle w 0 := by
  intro h
  have h1 : (1 : singularCohomologyRing (ZMod 2) Circle) = 0 :=
    ((isStiefelWhitneyClasses_circle_iff w 0).1 h).2.symm
  have h0 := congrArg
    (fun x : ⨁ n : ℕ, singularCohomologyB (ZMod 2) Circle (ZMod 2) n => x 0) h1
  exact CohomologySeries.one_apply_zero_ne_zero (X := Circle) h0

end Circle

section MoebiusStrip

variable {w : ∀ i : ℕ, singularCohomologyB (ZMod 2) MoebiusStrip (ZMod 2) i}
  {t : singularCohomologyRing (ZMod 2) MoebiusStrip}

/-- **The open Möbius strip has `w_1 ≠ 0`.**  The Stiefel–Whitney class of degree `1` of the
open Möbius strip is not zero: going once around the core circle reflects the tangent plane, so
the Steenrod square `Sq^1` of the fundamental class of the tangent bundle is not zero. -/
theorem isStiefelWhitneyClasses_moebiusStrip_apply_one_ne_zero
    (h : IsStiefelWhitneyClasses 𝓘(ℝ, ℝ × ℝ) MoebiusStrip w t) : w 1 ≠ 0 := by
  have h1 := h.1.apply 1
  rw [Module.finrank_prod, Module.finrank_self] at h1
  exact Bundle.IsStiefelWhitneyClass.ne_zero_of_reversingLoop MoebiusStrip.tangentLoop
    (fun t _ hv => MoebiusStrip.tangentLoop_snd_ne_zero t hv) MoebiusStrip.tangentLoop_one
    (MoebiusStrip.core 0) (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)) MoebiusStrip.tangentLoop_zero h1

/-- **The total class of the open Möbius strip is not the unit**, with any family of classes:
its component of degree `1` is `w_1 ≠ 0`.  So the classes of the strip are not those of a
trivial plane bundle over it. -/
theorem not_isStiefelWhitneyClasses_moebiusStrip_one
    (w : ∀ i : ℕ, singularCohomologyB (ZMod 2) MoebiusStrip (ZMod 2) i) :
    ¬ IsStiefelWhitneyClasses 𝓘(ℝ, ℝ × ℝ) MoebiusStrip w 1 := fun h =>
  isStiefelWhitneyClasses_moebiusStrip_apply_one_ne_zero h
    (isStiefelWhitneyClasses_component _ _ h 1).symm

/-- The classes `w_0 = 1`, `w_i = 0` for `i ≥ 1` of a parallelisable manifold are not the
Stiefel–Whitney classes of the open Möbius strip, with any element as the total class. -/
theorem not_isStiefelWhitneyClasses_moebiusStrip_one_left
    (t : singularCohomologyRing (ZMod 2) MoebiusStrip) :
    ¬ IsStiefelWhitneyClasses 𝓘(ℝ, ℝ × ℝ) MoebiusStrip
      (1 : CohomologySeries MoebiusStrip) t :=
  fun h => isStiefelWhitneyClasses_moebiusStrip_apply_one_ne_zero h rfl

end MoebiusStrip

end Manifold
