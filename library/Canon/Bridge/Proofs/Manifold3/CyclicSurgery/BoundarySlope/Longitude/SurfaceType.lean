/-
The type of a surface that meets the boundary torus in the circles over the roots of one value.
-/
import Canon.Bridge.Proofs.TwistedAlexander.NormSurface
import Canon.Lemmas.StableMappingClass.SeparatingCurve.BorderPiece
import Canon.Lemmas.Topology.FinitePieces
import Canon.Manifold3.BoundaryTori
import Canon.Surface.Basic.Witnesses.Invariants

/-!
# The type of a coherent surface

A connected two-sided surface in an oriented manifold bounded by one torus, which meets the torus
in the circles `z ^ d = c` of some coordinates, is of type `(g, |d|, 0)`, and these circles, in
the order of the angle of `z`, are its boundary.  When it is planar the circles generate its group
and their product in this order is one, each up to inversion and conjugation.

## Main results

* `Manifold3.CyclicSurgery.exists_angles_zpow_eq`: the roots in the order of their angles.
* `Manifold3.CyclicSurgery.exists_isOfType_circles`: the type and the circles.
* `Surface.exists_generators_of_genus_zero`: the group of a planar surface.
-/

noncomputable section

open Set Function Topology Real
open scoped Manifold ContDiff

namespace Surface

/-- The disjoint circles that make up the points without a planar neighbourhood are as many as
the boundary circles of the type. -/
theorem IsOfType.eq_of_circles {S : Type*} [TopologicalSpace S] {g n p k : ℕ}
    (h : IsOfType S g n p) (γ : Fin k → C(Circle, S))
    (hd : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)))
    (hb : ∀ y, ¬ IsPlanarAt y ↔ ∃ i u, γ i u = y) : n = k := by
  have := h.t2Space
  have hset : {s : S | ¬ IsPlanarAt s} = ⋃ i, range (γ i) := by
    ext y
    simp [hb y]
  rw [← h.card_connectedComponents_not_isPlanarAt]
  refine (FinitePieces.card_connectedComponents_congr (Homeomorph.setCongr hset)).trans ?_
  rw [FinitePieces.card_connectedComponents (fun i => isConnected_range (γ i).continuous)
    (fun i => (isCompact_range (γ i).continuous).isClosed) hd, Nat.card_fin]

/-- **The group of a planar surface.**  In a space of type `(0, m + 1, 0)` representatives of
given disjoint boundary circles, each up to inversion, generate and have product one, in any given
order of the circles. -/
theorem exists_generators_of_genus_zero {B : Type*} [TopologicalSpace B] {m : ℕ}
    (hB : IsOfType B 0 (m + 1) 0) (γ : Fin (m + 1) → C(Circle, B)) (hγi : ∀ j, Injective (γ j))
    (hγb : ∀ j z, ¬ IsPlanarAt (γ j z))
    (hγd : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j))) (p : B) :
    ∃ x : Fin (m + 1) → FundamentalGroup B p,
      (List.ofFn x).prod = 1 ∧ Subgroup.closure (range x) = ⊤ ∧
        ∀ j, ∃ y, FundamentalGroup.RepresentsLoop y (γ j) ∧ (x j = y ∨ x j = y⁻¹) := by
  obtain ⟨Φ, hΦ⟩ := StableMappingClass.exists_mulEquiv_circles hB γ hγi hγb hγd p
  refine ⟨fun j => Φ.symm (peripheralWord 0 m j), ?_, ?_, fun j => ?_⟩
  · rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton,
      peripheralWord_last, surfaceRelator_zero, map_one, one_mul, map_inv, map_list_prod,
      List.map_ofFn]
    simp [Function.comp_def, peripheralWord_castSucc]
  · rw [eq_top_iff]
    intro y _
    rw [← Φ.symm_apply_apply y]
    induction Φ y using FreeGroup.induction_on with
    | C1 => exact (map_one Φ.symm).symm ▸ one_mem _
    | of a =>
      rcases a with a | j
      · exact (a.elim Fin.elim0 Fin.elim0)
      · refine Subgroup.subset_closure ⟨j.castSucc, ?_⟩
        simp [peripheralWord_castSucc]
    | inv_of a ha => rw [map_inv]; exact inv_mem ha
    | mul a b ha hb => rw [map_mul]; exact mul_mem ha hb
  · obtain ⟨δ, y, hy, hΦy⟩ := hΦ j
    refine ⟨y, hy, ?_⟩
    rcases Int.units_eq_one_or δ with rfl | rfl
    · left
      exact Φ.symm_apply_eq.2 (by simp [hΦy])
    · right
      exact Φ.symm_apply_eq.2 (by simp [hΦy])

end Surface

namespace Manifold3.CyclicSurgery

/-- The roots of a point of the circle in the order of their angles. -/
theorem exists_angles_zpow_eq {d : ℤ} (hd : d ≠ 0) (c : Circle) :
    ∃ β : ℝ, Injective (fun i : Fin d.natAbs => Circle.exp (β + 2 * π * i / d.natAbs)) ∧
      ∀ z : Circle, z ^ d = c ↔
        ∃ i : Fin d.natAbs, Circle.exp (β + 2 * π * i / d.natAbs) = z := by
  obtain ⟨α, rfl⟩ := Circle.exp_surjective c
  have hk : 0 < d.natAbs := Int.natAbs_pos.2 hd
  have habs : (d.natAbs : ℝ) = d.sign * d := by
    have h := congrArg (Int.cast : ℤ → ℝ) (Int.sign_mul_self_eq_natAbs d)
    rw [Int.cast_mul, Int.cast_natCast] at h
    exact h.symm
  generalize d.natAbs = k at hk habs ⊢
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have hd' : (d : ℝ) ≠ 0 := Int.cast_ne_zero.2 hd
  have hs : (d.sign : ℝ) * d.sign = 1 := by
    rcases lt_or_gt_of_ne hd with h | h <;>
      simp [Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos, h]
  have hdiv : ∀ a : ℝ, a / k = d.sign * a / d := fun a => by
    rw [div_eq_div_iff hk' hd', habs]
    linear_combination (-a * d) * hs
  have hpow : ∀ x : ℝ, Circle.exp x ^ d = Circle.exp (d * x) := fun x => by
    rw [← Circle.exp_zsmul, zsmul_eq_mul]
  refine ⟨α / d, fun i j hij => ?_, fun z => ?_⟩
  · obtain ⟨q, hq⟩ := Circle.exp_eq_exp.1 hij
    have h : ((i : ℤ) : ℝ) = ((j + q * k : ℤ) : ℝ) := by
      push_cast
      refine mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) ?_
      have h2 := congrArg (· * (k : ℝ)) hq
      simp only [add_mul, div_mul_cancel₀ _ hk'] at h2
      linarith
    have h' : (i : ℤ) = j + q * k := Int.cast_injective h
    have hi : (i : ℤ) < k := Int.ofNat_lt.2 i.2
    have hj : (j : ℤ) < k := Int.ofNat_lt.2 j.2
    rcases lt_trichotomy q 0 with hq0 | rfl | hq0
    · exfalso
      nlinarith [(i : ℕ).cast_nonneg (α := ℤ)]
    · exact Fin.ext (by omega)
    · exfalso
      nlinarith [(j : ℕ).cast_nonneg (α := ℤ)]
  · obtain ⟨x, rfl⟩ := Circle.exp_surjective z
    rw [hpow]
    constructor
    · intro h
      obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h
      have h0 := Int.emod_nonneg (d.sign * n) (Int.natCast_ne_zero.2 hk.ne' : (k : ℤ) ≠ 0)
      have h1 := Int.emod_lt_of_pos (d.sign * n) (Int.natCast_pos.2 hk : (0 : ℤ) < k)
      refine ⟨⟨((d.sign * n) % k).toNat, by omega⟩,
        Circle.exp_eq_exp.2 ⟨-((d.sign * n) / k), ?_⟩⟩
      have hc : (((d.sign * n) % k).toNat : ℝ) = (((d.sign * n) % k : ℤ) : ℝ) := by
        exact_mod_cast congrArg (Int.cast : ℤ → ℝ) (Int.toNat_of_nonneg h0)
      have he := congrArg (Int.cast : ℤ → ℝ) (Int.emod_add_mul_ediv (d.sign * n) k)
      rw [Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast] at he
      have hx : x = α / d + n * (2 * π) / d := by field_simp; linarith
      have hn' : (n : ℝ) * (2 * π) / d = 2 * π * (d.sign * n) / k := by
        rw [hdiv]
        congr 1
        linear_combination (-(2 * π * n)) * hs
      rw [hc, Int.cast_neg, hx, hn', ← he]
      field_simp
      ring
    · rintro ⟨i, hi⟩
      rw [← hpow, ← hi, hpow, hdiv]
      refine Circle.exp_eq_exp.2 ⟨d.sign * i, ?_⟩
      push_cast
      field_simp

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]

/-- **The type of a coherent surface.**  A connected two-sided surface in an oriented manifold
bounded by one torus that meets it in the circles over the roots of `c` is of type `(g, |d|, 0)`,
and its boundary consists of these circles, in the order of the angle of the root. -/
theorem exists_isOfType_circles (o : Manifold.Orientation (𝓡∂ 3) M) (T : BoundaryTori M 1)
    {S : Set M} (hS : Canon.IsSmoothTwoSidedSurface S) (hc : IsConnected S)
    (ψ : (Circle × Circle) ≃ₜ (Circle × Circle)) {d : ℤ} (hd : d ≠ 0) {c : Circle}
    (hlev : ∀ z u, T.torus 0 (ψ (z, u)) ∈ S ↔ z ^ d = c) :
    ∃ (g : ℕ) (β : ℝ) (γ : Fin d.natAbs → C(Circle, S)),
      Surface.IsOfType S g d.natAbs 0 ∧
      (∀ z : Circle, z ^ d = c ↔
        ∃ i : Fin d.natAbs, Circle.exp (β + 2 * π * i / d.natAbs) = z) ∧
      (∀ i u, (γ i u : M) = T.torus 0 (ψ (Circle.exp (β + 2 * π * i / d.natAbs), u))) ∧
      (∀ i, Injective (γ i)) ∧ (∀ y, ¬ Surface.IsPlanarAt y ↔ ∃ i u, γ i u = y) ∧
      Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)) := by
  obtain ⟨β, hinj, hroot⟩ := exists_angles_zpow_eq hd c
  obtain ⟨g, n, htype⟩ := hS.exists_isOfType o hc
  let γ : Fin d.natAbs → C(Circle, S) := fun i =>
    ⟨fun u => ⟨T.torus 0 (ψ (Circle.exp (β + 2 * π * i / d.natAbs), u)),
        (hlev _ u).2 ((hroot _).2 ⟨i, rfl⟩)⟩,
      ((T.isEmbedding 0).continuous.comp (by fun_prop)).subtype_mk _⟩
  have hγ : ∀ i j u v, γ i u = γ j v → i = j ∧ u = v := fun i j u v h => by
    have h' := Prod.ext_iff.1 (ψ.injective ((T.isEmbedding 0).injective (congrArg Subtype.val h)))
    exact ⟨hinj h'.1, h'.2⟩
  have hdisj : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)) := fun i j hij =>
    disjoint_left.2 fun y ⟨u, hu⟩ ⟨v, hv⟩ => hij (hγ i j u v (hu.trans hv.symm)).1
  have hbd : ∀ y : S, ¬ Surface.IsPlanarAt y ↔ ∃ i u, γ i u = y := fun y => by
    rw [show ¬ Surface.IsPlanarAt y ↔ y ∈ Canon.manifoldBoundary 2 S by
        rw [← htype.isTopologicalManifold.boundary_eq_other,
          htype.topManifold_boundary_eq_setOf_not_isPlanarAt]
        rfl,
      hS.mem_boundary_iff, Canon.manifoldBoundary_eq_boundary, ← T.iUnion_range, mem_iUnion]
    refine ⟨fun ⟨k, q, hq⟩ => ?_, fun ⟨i, u, hu⟩ =>
      ⟨0, ψ (Circle.exp (β + 2 * π * i / d.natAbs), u), congrArg Subtype.val hu⟩⟩
    obtain rfl := Subsingleton.elim k 0
    obtain ⟨⟨z, u⟩, rfl⟩ := ψ.surjective q
    obtain ⟨i, rfl⟩ := (hroot z).1 ((hlev z u).1 (hq ▸ y.2))
    exact ⟨i, u, Subtype.ext hq⟩
  exact ⟨g, β, γ, htype.eq_of_circles γ hdisj hbd ▸ htype, hroot, fun i u => rfl,
    fun i u v h => (hγ i i u v h).2, hbd, hdisj⟩

end Manifold3.CyclicSurgery

end
