/-
Homology of a Euclidean space relative to the complement of a compact convex set.
-/
import Canon.Lemmas.AlgebraicTopology.ChainPush
import Canon.Lemmas.AlgebraicTopology.LocalDetection
import Canon.Lemmas.AlgebraicTopology.PrismOperator

/-!
# Compact convex subsets of a Euclidean space

For a compact convex subset `K` of `ℝⁿ` and a point `x` of `K`, the complement of `x` deforms
into the complement of `K` (push radially away from `x`), so the homology of `ℝⁿ` relative to
the complement of `K` is the local homology at `x`: it vanishes above the degree `n`, and a
chain whose boundary misses `K` and which is homologous to zero relative to the complement of
`x` is homologous to zero relative to the complement of `K`.

## Main definitions

* `AlgebraicTopology.radialPush x R`: the homotopy which pushes the complement of `x` radially
  away from `x`, by the distance `R` at the time `1`.

## Main results

* `AlgebraicTopology.homologousRel_compl_zero_of_convex`: a chain which is homologous to zero
  relative to the complement of a point of `K` is so relative to the complement of `K`.
* `AlgebraicTopology.homologousRel_compl_zero_of_convex_of_lt`: the vanishing above the
  dimension.
-/

open CategoryTheory Simplicial Opposite

noncomputable section

namespace AlgebraicTopology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The map which pushes the complement of a point `x` of a normed space radially away from
`x`: the point `y` moves to `y + (t R / ‖y - x‖) (y - x)` at the time `t`. -/
def radialPush (x : E) (R : ℝ) :
    C(unitInterval × ↥({x}ᶜ : Set E), E) where
  toFun p := (p.2 : E) + ((p.1 : ℝ) * R / ‖(p.2 : E) - x‖) • ((p.2 : E) - x)
  continuous_toFun := by
    have h1 : Continuous fun p : unitInterval × ↥({x}ᶜ : Set E) => (p.2 : E) :=
      continuous_subtype_val.comp continuous_snd
    have h2 : Continuous fun p : unitInterval × ↥({x}ᶜ : Set E) => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    exact h1.add (((h2.mul continuous_const).div (h1.sub continuous_const).norm
      fun p => norm_ne_zero_iff.2 (sub_ne_zero.2 p.2.2)).smul (h1.sub continuous_const))

/-- The formula of the radial push. -/
theorem radialPush_apply (x : E) (R : ℝ) (t : unitInterval) (y : ↥({x}ᶜ : Set E)) :
    radialPush x R (t, y) = (y : E) + ((t : ℝ) * R / ‖(y : E) - x‖) • ((y : E) - x) :=
  rfl

/-- At the time `0` nothing has moved. -/
theorem homotopySlice_radialPush_zero (x : E) (R : ℝ) :
    homotopySlice (radialPush x R) 0 = (ContinuousMap.id E).restrict {x}ᶜ := by
  ext y
  change radialPush x R (0, y) = (y : E)
  rw [radialPush_apply]
  simp

/-- At the time `1` every point is at a distance greater than `R` from `x`. -/
theorem lt_dist_radialPush_one (x : E) {R : ℝ} (hR : 0 ≤ R) (y : ↥({x}ᶜ : Set E)) :
    R < dist (radialPush x R (1, y)) x := by
  have hv : 0 < ‖(y : E) - x‖ := norm_pos_iff.2 (sub_ne_zero.2 y.2)
  have h : radialPush x R (1, y) - x = (1 + R / ‖(y : E) - x‖) • ((y : E) - x) := by
    rw [radialPush_apply]
    simp only [Set.Icc.coe_one, one_mul]
    module
  rw [dist_eq_norm, h, norm_smul, Real.norm_of_nonneg (by positivity), add_mul, one_mul,
    div_mul_cancel₀ _ hv.ne']
  linarith

/-- A point outside a convex set which contains `x` stays outside it when it is pushed away
from `x`. -/
theorem radialPush_notMem {K : Set E} (hc : Convex ℝ K) {x : E} (hx : x ∈ K) {R : ℝ}
    (hR : 0 ≤ R) (t : unitInterval) {y : ↥({x}ᶜ : Set E)} (hy : (y : E) ∉ K) :
    radialPush x R (t, y) ∉ K := by
  intro hp
  have hv : 0 < ‖(y : E) - x‖ := norm_pos_iff.2 (sub_ne_zero.2 y.2)
  set c : ℝ := (t : ℝ) * R / ‖(y : E) - x‖ with hcdef
  have hc0 : 0 ≤ c := div_nonneg (mul_nonneg t.2.1 hR) hv.le
  have hc1 : 0 < 1 + c := by linarith
  refine hy ?_
  have hy' : (y : E) = (c / (1 + c)) • x + (1 / (1 + c)) • radialPush x R (t, y) := by
    rw [radialPush_apply, ← hcdef]
    have h1 : (1 + c) • (y : E) = c • x + ((y : E) + c • ((y : E) - x)) := by module
    have h2 : (y : E) = (1 + c)⁻¹ • ((1 + c) • (y : E)) := by
      rw [smul_smul, inv_mul_cancel₀ hc1.ne', one_smul]
    conv_lhs => rw [h2, h1]
    rw [smul_add, smul_smul, div_eq_inv_mul, one_div]
  rw [hy']
  exact hc hx hp (div_nonneg hc0 hc1.le) (by positivity)
    (by rw [← add_div, add_comm, div_self hc1.ne'])

/-- **Convex compact subsets of a Euclidean space**: a chain of any degree whose boundary
misses the compact convex set `K` and which is homologous to zero relative to the complement of
one point of `K` is homologous to zero relative to the complement of `K`. -/
theorem homologousRel_compl_zero_of_convex {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K) (hc : Convex ℝ K) {i : ℕ}
    (z : singularChain (EuclideanSpace ℝ (Fin n)) i)
    (hz : singularChainBoundary (EuclideanSpace ℝ (Fin n)) i z ∈
      singularChainsIn (EuclideanSpace ℝ (Fin n)) Kᶜ (i - 1))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ K) (h : HomologousRel {x}ᶜ z 0) :
    HomologousRel Kᶜ z 0 := by
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall x
  obtain ⟨w, u, ⟨u₀, rfl⟩, hw⟩ := h
  set R : ℝ := max r 0 with hRdef
  have hR : 0 ≤ R := le_max_right _ _
  set H := radialPush x R with hH
  set ι : C(↥({x}ᶜ : Set (EuclideanSpace ℝ (Fin n))), EuclideanSpace ℝ (Fin n)) :=
    (ContinuousMap.id _).restrict {x}ᶜ with hι
  -- the end of the push misses `K`
  have h1 : ∀ y, homotopySlice H 1 y ∈ Kᶜ := fun y hyK => by
    have h2 := lt_dist_radialPush_one x hR y
    have h3 : dist (radialPush x R (1, y)) x ≤ r := Metric.mem_closedBall.1 (hr hyK)
    exact absurd (h2.trans_le h3) (not_lt.2 (le_max_left _ _))
  have hu : Finsupp.lmapDomain ℤ ℤ ((TopCat.toSSet.map (TopCat.ofHom ι)).app (op ⦋i⦌)) u₀ =
      singularChainPush i ι u₀ := rfl
  rw [hu] at hw
  cases i with
  | zero =>
    have hp := singularChainBoundary_prismOperator_zero H u₀
    rw [homotopySlice_radialPush_zero] at hp
    refine ⟨w - prismOperator H 0 u₀, singularChainPush 0 (homotopySlice H 1) u₀,
      singularChainPush_mem_singularChainsIn_of_forall 0 _ h1 u₀, ?_⟩
    rw [map_sub, hw, hp]
    abel
  | succ j =>
    have hp := singularChainBoundary_prismOperator_succ H j u₀
    rw [homotopySlice_radialPush_zero] at hp
    -- the boundary of the chain in the punctured space misses `K`
    have hS : ι '' (ι ⁻¹' Kᶜ) = Kᶜ := by
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact hq
      · intro hp
        exact ⟨⟨p, fun hpx => hp (Set.mem_singleton_iff.1 hpx ▸ hx)⟩, hp, rfl⟩
    have hb : singularChainBoundary _ (j + 1) u₀ ∈ singularChainsIn _ (ι ⁻¹' Kᶜ) j := by
      refine mem_singularChainsIn_of_singularChainPush_mem (f := ι)
        (fun a b hab => Subtype.ext hab) ?_
      have h2 := congrArg (singularChainBoundary (EuclideanSpace ℝ (Fin n)) (j + 1)) hw
      rw [singularChainBoundary_singularChainBoundary j w, map_sub, map_sub, map_zero,
        singularChainBoundary_singularChainPush] at h2
      have h3 : singularChainPush j ι (singularChainBoundary _ (j + 1) u₀) =
          -singularChainBoundary (EuclideanSpace ℝ (Fin n)) (j + 1) z := by
        have h4 := h2.symm
        rw [zero_sub, sub_eq_zero] at h4
        exact h4.symm
      rw [hS, h3]
      exact Submodule.neg_mem _ hz
    have hP := prismOperator_mem_singularChainsIn H j (S := ι ⁻¹' Kᶜ) (T := Kᶜ)
      (fun y hy t => radialPush_notMem hc hx hR t hy) hb
    refine ⟨w - prismOperator H (j + 1) u₀,
      singularChainPush (j + 1) (homotopySlice H 1) u₀ -
        prismOperator H j (singularChainBoundary _ (j + 1) u₀),
      Submodule.sub_mem _ (singularChainPush_mem_singularChainsIn_of_forall (j + 1) _ h1 u₀) hP,
      ?_⟩
    rw [map_sub, hw, hp]
    abel

/-- The complement of a point of a Euclidean space of positive dimension has no singular
homology in the degrees above the dimension of its unit sphere: it is homotopy equivalent to
that sphere. -/
theorem subsingleton_singularHomology_compl_singleton {d k : ℕ} (hk : k ≠ 0) (hkd : k ≠ d)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of ↥({x}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))))) := by
  let τ : ↥({x}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) ≃ₜ
      ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
    (Homeomorph.addRight (-x)).subtype fun y => by
      simp [sub_eq_zero, ← sub_eq_add_neg]
  obtain ⟨e⟩ := Metric.nonempty_homotopyEquiv_compl_zero_sphere
    (F := EuclideanSpace ℝ (Fin (d + 1)))
  have h := subsingleton_singularHomology_sphere (R := ℤ) (M := ModuleCat.of ℤ (ULift.{0} ℤ))
    hk hkd
  exact (singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of ℤ (ULift.{0} ℤ)) k
    (τ.toHomotopyEquiv.trans e)).toEquiv.subsingleton

/-- A chain of a Euclidean space of degree above the dimension whose boundary misses a point
`x` is homologous to zero relative to the complement of `x`: its boundary bounds in the
punctured space, which has the homology of a sphere, and the space itself is contractible. -/
theorem homologousRel_compl_singleton_zero_of_lt {n : ℕ} {i : ℕ} (hi : n < i)
    (z : singularChain (EuclideanSpace ℝ (Fin n)) i) (x : EuclideanSpace ℝ (Fin n))
    (hz : singularChainBoundary (EuclideanSpace ℝ (Fin n)) i z ∈
      singularChainsIn (EuclideanSpace ℝ (Fin n)) {x}ᶜ (i - 1)) :
    HomologousRel {x}ᶜ z 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  -- a chain carried by the punctured space with the boundary of `z`
  obtain ⟨e, he, hez⟩ : ∃ e ∈ singularChainsIn (EuclideanSpace ℝ (Fin n)) {x}ᶜ (j + 1),
      singularChainBoundary (EuclideanSpace ℝ (Fin n)) (j + 1) e =
        singularChainBoundary (EuclideanSpace ℝ (Fin n)) (j + 1) z := by
    obtain ⟨v, hv⟩ := hz
    change singularChainPush j ((ContinuousMap.id (EuclideanSpace ℝ (Fin n))).restrict {x}ᶜ) v =
      singularChainBoundary (EuclideanSpace ℝ (Fin n)) (j + 1) z at hv
    rcases n with _ | d
    · -- the space is a point and the punctured space is empty
      have hemp : IsEmpty ↥({x}ᶜ : Set (EuclideanSpace ℝ (Fin 0))) :=
        ⟨fun y => y.2 (Subsingleton.elim _ _)⟩
      have hsimp := isEmpty_singularSimplex (X := ↥({x}ᶜ : Set (EuclideanSpace ℝ (Fin 0)))) j
      have hv0 : v = 0 := Finsupp.ext fun σ => (hsimp.false σ).elim
      refine ⟨0, Submodule.zero_mem _, ?_⟩
      rw [map_zero, ← hv, hv0, map_zero]
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have hinj : Function.Injective
          ((ContinuousMap.id (EuclideanSpace ℝ (Fin (d + 1)))).restrict {x}ᶜ) :=
        fun y y' h => Subtype.ext h
      have hcyc : singularChainBoundary ↥({x}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1))))
          (j' + 1) v = 0 := by
        have h1 := congrArg (singularChainBoundary (EuclideanSpace ℝ (Fin (d + 1))) (j' + 1)) hv
        rw [singularChainBoundary_singularChainPush,
          singularChainBoundary_singularChainBoundary j' z] at h1
        exact Finsupp.mapDomain_injective (singularSimplexMap_injective j' hinj)
          (h1.trans Finsupp.mapDomain_zero.symm)
      obtain ⟨b, hb⟩ := exists_boundary_eq_of_subsingleton_homology j'
        (subsingleton_singularHomology_compl_singleton (k := j' + 1) ((Nat.succ_pos _).ne')
            ((Nat.lt_of_succ_lt_succ hi).ne') x)
        hcyc
      refine ⟨singularChainPush (j' + 2)
        ((ContinuousMap.id (EuclideanSpace ℝ (Fin (d + 1)))).restrict {x}ᶜ) b, ⟨b, rfl⟩, ?_⟩
      rw [singularChainBoundary_singularChainPush]
      change singularChainPush (j' + 1) _ (singularChainBoundary _ (j' + 2) b) = _
      rw [hb, hv]
  -- the difference is a cycle of a contractible space
  have hcyc : singularChainBoundary (EuclideanSpace ℝ (Fin n)) (j + 1) (z - e) = 0 := by
    rw [map_sub, hez, sub_self]
  obtain ⟨w, hw⟩ := exists_boundary_eq_of_subsingleton_homology j
    (subsingleton_singularHomology_of_contractibleSpace (ModuleCat.of ℤ (ULift.{0} ℤ))
      (n := j + 1) ((Nat.succ_pos _).ne') (EuclideanSpace ℝ (Fin n))) hcyc
  exact ⟨-w, -e, Submodule.neg_mem _ he, by rw [map_neg, hw]; abel⟩

/-- **Convex compact subsets of a Euclidean space**: the homology relative to the complement of
a compact convex set vanishes above the dimension. -/
theorem homologousRel_compl_zero_of_convex_of_lt {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K) (hc : Convex ℝ K) {i : ℕ} (hi : n < i)
    (z : singularChain (EuclideanSpace ℝ (Fin n)) i)
    (hz : singularChainBoundary (EuclideanSpace ℝ (Fin n)) i z ∈
      singularChainsIn (EuclideanSpace ℝ (Fin n)) Kᶜ (i - 1)) :
    HomologousRel Kᶜ z 0 := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · refine HomologousRel.of_mem ((mem_singularChainsIn_iff z).2 fun σ _ t => ?_)
    simp
  · exact homologousRel_compl_zero_of_convex hK hc z hz hx
      (homologousRel_compl_singleton_zero_of_lt hi z x
        (singularChainsIn_mono (Set.compl_subset_compl.2 (Set.singleton_subset_iff.2 hx)) _ hz))

end AlgebraicTopology
