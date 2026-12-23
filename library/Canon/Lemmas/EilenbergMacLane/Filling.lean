/-
Filling simplices and prisms when the higher homotopy groups vanish.
-/
import Canon.Lemmas.AlgebraicTopology.Prism
import Canon.Lemmas.HomotopyGroup.Sphere
import Canon.Lemmas.SingularCohomology.Simplex
import Canon.Lemmas.Topology.PathSquare
import Canon.Lemmas.Topology.SimplexBall.Basic
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Filling simplices and prisms

A continuous map from the boundary of a compact convex body of dimension `k + 1 ≥ 2` into a
space with trivial `k`-th homotopy groups extends to the body.  Applied to the standard simplex
and to the prism over it this gives the fillings from which a singular model of an
Eilenberg–MacLane space is built.  In dimension two the fillings of a triangle and of a square
are read off from a homotopy of paths.

## Main results

* `ContinuousMap.exists_extend_of_convex_body`: the extension to a convex body.
* `stdSimplex.exists_extend_boundary`, `stdSimplex.exists_extend_prism_boundary`: the extensions
  to the standard simplex and to the prism over it.
* `Path.Homotopic.exists_triangle`: a homotopy between the two ways round a triangle fills it.
-/

open Metric Set unitInterval Topology

universe u

namespace ContinuousMap

variable {X : Type*} [TopologicalSpace X]

/-- A null-homotopic map of the unit sphere of a finite-dimensional normed space extends to the
closed unit ball: the ball is the cone on the sphere. -/
theorem exists_extend_closedBall_of_nullhomotopic {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V] {f : C(sphere (0 : V) 1, X)}
    (hf : f.Nullhomotopic) :
    ∃ g : C(closedBall (0 : V) 1, X),
      ∀ x : sphere (0 : V) 1, g ⟨x.1, sphere_subset_closedBall x.2⟩ = f x := by
  obtain ⟨y₀, ⟨H⟩⟩ := hf
  let q : C(I × sphere (0 : V) 1, closedBall (0 : V) 1) :=
    ⟨fun p => ⟨(1 - (p.1 : ℝ)) • (p.2 : V), by
      rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere p.2, mul_one,
        Real.norm_of_nonneg (one_minus_nonneg p.1)]
      exact one_minus_le_one p.1⟩, by fun_prop⟩
  obtain ⟨s₀⟩ : Nonempty (sphere (0 : V) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have hsurj : Function.Surjective q := by
    rintro ⟨x, hx⟩
    rw [mem_closedBall_zero_iff] at hx
    by_cases h0 : x = 0
    · exact ⟨(1, s₀), Subtype.ext (by simp [q, h0])⟩
    · refine ⟨(⟨1 - ‖x‖, by linarith [norm_nonneg x], by linarith [norm_nonneg x]⟩,
        ⟨‖x‖⁻¹ • x, ?_⟩), Subtype.ext ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
      · simp [q, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h0)]
  have hq : IsQuotientMap q := by
    have : CompactSpace (sphere (0 : V) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
    exact q.continuous.isClosedMap.isQuotientMap q.continuous hsurj
  have hF : Function.FactorsThrough H.toContinuousMap q := fun a b hab => by
    have h := congrArg Subtype.val hab
    simp only [q, ContinuousMap.coe_mk] at h
    have ht : a.1 = b.1 := by
      have hn := congrArg norm h
      rw [norm_smul, norm_smul, norm_eq_of_mem_sphere a.2, norm_eq_of_mem_sphere b.2, mul_one,
        mul_one, Real.norm_of_nonneg (one_minus_nonneg a.1),
        Real.norm_of_nonneg (one_minus_nonneg b.1)] at hn
      exact Subtype.ext (by linarith)
    change H (a.1, a.2) = H (b.1, b.2)
    by_cases h1 : b.1 = 1
    · rw [ht, h1, H.apply_one, H.apply_one]
      rfl
    · rw [ht] at h ⊢
      rw [Subtype.ext (smul_right_injective V
        (sub_ne_zero.2 fun h' : (1 : ℝ) = b.1 => h1 (Subtype.ext h'.symm)) h)]
  refine ⟨hq.lift H.toContinuousMap hF, fun x => ?_⟩
  have e : (⟨x.1, sphere_subset_closedBall x.2⟩ : closedBall (0 : V) 1) = q (0, x) :=
    Subtype.ext (by simp [q])
  rw [e]
  exact (DFunLike.congr_fun (hq.lift_comp H.toContinuousMap hF) (0, x)).trans (H.apply_zero x)

/-- In a space with trivial `k`-th homotopy groups, `k ≥ 1`, every map of the `k`-sphere is
null-homotopic. -/
theorem nullhomotopic_of_subsingleton_homotopyGroup {k : ℕ} (hk : 0 < k)
    (hπ : ∀ x : X, Subsingleton (HomotopyGroup (Fin k) X x))
    (g : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, X)) : g.Nullhomotopic :=
  by_contra fun hg =>
    EuclideanSpace.not_subsingleton_homotopyGroup_of_not_nullhomotopic hk g hg (hπ _)

/-- **Extension to a convex body.** In a space with trivial `k`-th homotopy groups, `k ≥ 1`, a
map defined on the frontier of a compact convex set with interior points in a real vector space
of dimension `k + 1`, or on a space homeomorphic to it, extends to the whole. -/
theorem exists_extend_of_convex_body {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {k : ℕ} (hk : 0 < k) (hE : Module.finrank ℝ E = k + 1)
    (hπ : ∀ x : X, Subsingleton (HomotopyGroup (Fin k) X x)) {K : Set E} (hc : Convex ℝ K)
    (hcpt : IsCompact K) (hne : (interior K).Nonempty) {Y : Type*} [TopologicalSpace Y]
    (e : Y ≃ₜ K) (B : Set Y) (hB : ∀ y, y ∈ B ↔ (e y : E) ∈ frontier K) (f : C(B, X)) :
    ∃ g : C(Y, X), ∀ y : B, g y = f y := by
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [hE, finrank_euclideanSpace_fin])
  have hfr : frontier (L.toHomeomorph '' K) = L.toHomeomorph '' frontier K :=
    (L.toHomeomorph.image_frontier K).symm
  have hc' : Convex ℝ (L '' K) :=
    hc.linear_image (L : E →ₗ[ℝ] EuclideanSpace ℝ (Fin (k + 1)))
  have hne' : (interior (L '' K)).Nonempty := by
    have := L.toHomeomorph.image_interior K
    exact (hne.image L).mono this.subset
  have hcpt' : IsCompact (L '' K) := hcpt.image L.continuous
  obtain ⟨h, -, hcl, hfro⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc' hne' hcpt'.isBounded
  rw [hcpt'.isClosed.closure_eq] at hcl
  let T : E ≃ₜ EuclideanSpace ℝ (Fin (k + 1)) := L.toHomeomorph.trans h
  have hTK : T '' K = closedBall 0 1 := by
    rw [← hcl, ← Set.image_comp]
    rfl
  have hTF : T '' frontier K = sphere 0 1 := by
    rw [← hfro]
    refine Eq.trans ?_ (congrArg (h '' ·) hfr.symm)
    rw [← Set.image_comp]
    rfl
  let d : Y ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 :=
    e.trans ((T.image K).trans (Homeomorph.setCongr hTK))
  have hd : ∀ y, (d y : EuclideanSpace ℝ (Fin (k + 1))) = T (e y) := fun _ => rfl
  have hdB : ∀ y, y ∈ B ↔ (d y : EuclideanSpace ℝ (Fin (k + 1))) ∈ sphere 0 1 := fun y => by
    rw [hB, hd, ← hTF, T.injective.mem_set_image]
  let i : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, B) :=
    ⟨fun x => ⟨d.symm ⟨x.1, sphere_subset_closedBall x.2⟩, (hdB _).2 (by simp)⟩, by fun_prop⟩
  obtain ⟨g, hg⟩ := exists_extend_closedBall_of_nullhomotopic
    (nullhomotopic_of_subsingleton_homotopyGroup hk hπ (f.comp i))
  refine ⟨g.comp d, fun y => ?_⟩
  rw [comp_apply]
  refine (hg ⟨_, (hdB _).1 y.2⟩).trans ?_
  simp [i]

end ContinuousMap

namespace stdSimplex

variable {X : Type*} [TopologicalSpace X] {n : ℕ}

/-- The standard simplex is homeomorphic to the solid simplex of `ℝⁿ` by forgetting the first
coordinate. -/
noncomputable def homeomorphSolid (n : ℕ) :
    stdSimplex ℝ (Fin (n + 1)) ≃ₜ SimplexBall.solid n :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun x => ⟨SimplexBall.tail x, SimplexBall.tail_mem_solid x⟩)
      ⟨fun _ _ h => SimplexBall.tail_injective (congrArg Subtype.val h), fun y =>
        (SimplexBall.exists_tail_eq y.2).imp fun _ h => Subtype.ext h⟩)
    (SimplexBall.continuous_tail.subtype_mk _)

/-- The value of `stdSimplex.homeomorphSolid`. -/
theorem coe_homeomorphSolid (x : stdSimplex ℝ (Fin (n + 1))) :
    (homeomorphSolid n x : EuclideanSpace ℝ (Fin n)) = SimplexBall.tail x :=
  rfl

/-- The frontier of the solid simplex corresponds to the boundary of the standard simplex. -/
theorem tail_mem_frontier_iff (x : stdSimplex ℝ (Fin (n + 1))) :
    SimplexBall.tail x ∈ frontier (SimplexBall.solid n) ↔ ∃ a, x.1 a = 0 := by
  rw [SimplexBall.isClosed_solid.frontier_eq, mem_sdiff, SimplexBall.tail_mem_interior_iff]
  simp [SimplexBall.tail_mem_solid]

/-- The solid simplex is compact. -/
theorem isCompact_solid (n : ℕ) : IsCompact (SimplexBall.solid n) :=
  isCompact_of_isClosed_isBounded SimplexBall.isClosed_solid SimplexBall.isBounded_solid

/-- In a space with trivial `k`-th homotopy groups, `k ≥ 1`, a map of the boundary of the
standard `(k + 1)`-simplex extends to the simplex. -/
theorem exists_extend_boundary {k : ℕ} (hk : 0 < k)
    (hπ : ∀ x : X, Subsingleton (HomotopyGroup (Fin k) X x))
    (f : C({x : stdSimplex ℝ (Fin (k + 2)) | ∃ a, x.1 a = 0}, X)) :
    ∃ g : C(stdSimplex ℝ (Fin (k + 2)), X), ∀ x, g x.1 = f x :=
  ContinuousMap.exists_extend_of_convex_body hk finrank_euclideanSpace_fin hπ
    SimplexBall.convex_solid (isCompact_solid _) SimplexBall.interior_solid_nonempty
    (homeomorphSolid (k + 1)) _ (fun x => by
      rw [coe_homeomorphSolid, tail_mem_frontier_iff]
      rfl) f

/-- In a space with trivial `k`-th homotopy groups, `k ≥ 1`, a map of the boundary of the prism
over the standard `k`-simplex extends to the prism. -/
theorem exists_extend_prism_boundary {k : ℕ} (hk : 0 < k)
    (hπ : ∀ x : X, Subsingleton (HomotopyGroup (Fin k) X x))
    (f : C({p : stdSimplex ℝ (Fin (k + 1)) × I | (∃ a, p.1.1 a = 0) ∨ p.2 = 0 ∨ p.2 = 1}, X)) :
    ∃ g : C(stdSimplex ℝ (Fin (k + 1)) × I, X), ∀ x, g x.1 = f x := by
  refine ContinuousMap.exists_extend_of_convex_body (E := EuclideanSpace ℝ (Fin k) × ℝ)
    (K := SimplexBall.solid k ×ˢ Icc (0 : ℝ) 1) hk (by simp) hπ
    (SimplexBall.convex_solid.prod (convex_Icc 0 1)) ((isCompact_solid _).prod isCompact_Icc)
    ?_ (((homeomorphSolid k).prodCongr (Homeomorph.refl _)).trans
      (Homeomorph.Set.prod _ _).symm) _ (fun p => ?_) f
  · rw [interior_prod_eq, interior_Icc]
    exact SimplexBall.interior_solid_nonempty.prod (nonempty_Ioo.2 zero_lt_one)
  · change _ ↔ ((SimplexBall.tail p.1, (p.2 : ℝ)) : EuclideanSpace ℝ (Fin k) × ℝ) ∈ _
    rw [frontier_prod_eq, SimplexBall.isClosed_solid.closure_eq, closure_Icc,
      frontier_Icc zero_le_one, mem_ofPred_eq]
    simp only [mem_union, mem_prod, SimplexBall.tail_mem_solid, p.2.2, true_and, and_true,
      tail_mem_frontier_iff, mem_insert_iff, mem_singleton_iff, Subtype.ext_iff,
      Set.Icc.coe_zero, Set.Icc.coe_one]
    tauto

end stdSimplex

namespace Path.Homotopic

variable {X : Type*} [TopologicalSpace X]

/-- A homotopy between the two ways round a triangle fills the triangle, each side read through
its second barycentric coordinate. -/
theorem exists_triangle {a b c : X} {e₀₁ : Path a b} {e₁₂ : Path b c} {e₀₂ : Path a c}
    (h : (e₀₁.trans e₁₂).Homotopic e₀₂) :
    ∃ g : C(stdSimplex ℝ (Fin 3), X), ∀ y : stdSimplex ℝ (Fin 2),
      g (stdSimplex.map (Fin.succAbove 2) y) = e₀₁ ⟨y 1, SingularSimplex.coord_one_mem y⟩ ∧
      g (stdSimplex.map (Fin.succAbove 0) y) = e₁₂ ⟨y 1, SingularSimplex.coord_one_mem y⟩ ∧
      g (stdSimplex.map (Fin.succAbove 1) y) = e₀₂ ⟨y 1, SingularSimplex.coord_one_mem y⟩ := by
  have h' : (e₀₁.trans e₁₂).Homotopic ((Path.refl a).trans e₀₂) :=
    h.trans (Path.Homotopic.refl_trans e₀₂).symm
  obtain ⟨G, hbot, htop, hleft, hright⟩ := exists_square h'
  -- the square is collapsed onto the triangle along its left side
  let w : I × I → Fin 3 → ℝ := fun p => ![1 - p.1, p.1 * (1 - p.2), p.1 * p.2]
  have hw : ∀ p, w p ∈ stdSimplex ℝ (Fin 3) := fun p => by
    have h1 := one_minus_nonneg p.1
    have h2 := one_minus_nonneg p.2
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> simp [w] <;> nlinarith [p.1.2.1, p.2.2.1, mul_nonneg p.1.2.1 h2]
    · simp [w, Fin.sum_univ_three]
      ring
  let q : C(I × I, stdSimplex ℝ (Fin 3)) := ⟨fun p => ⟨w p, hw p⟩, by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i <;> simp [w] <;> fun_prop⟩
  have hsurj : Function.Surjective q := by
    intro x
    have hs := stdSimplex.sum_eq_one x
    rw [Fin.sum_univ_three] at hs
    have h0 := stdSimplex.zero_le x 0
    have h1 := stdSimplex.zero_le x 1
    have h2 := stdSimplex.zero_le x 2
    let v : ℝ := if x 1 + x 2 = 0 then 0 else x 2 / (x 1 + x 2)
    have hv : v ∈ Icc (0 : ℝ) 1 ∧ (x 1 + x 2) * v = x 2 := by
      by_cases h : x 1 + x 2 = 0
      · simp only [v, if_pos h, h]
        exact ⟨⟨le_rfl, zero_le_one⟩, by linarith⟩
      · simp only [v, if_neg h]
        have hp : 0 < x 1 + x 2 := lt_of_le_of_ne (by linarith) (Ne.symm h)
        exact ⟨⟨div_nonneg h2 hp.le, (div_le_one hp).2 (by linarith)⟩, mul_div_cancel₀ _ h⟩
    refine ⟨(⟨x 1 + x 2, by linarith, by linarith⟩, ⟨v, hv.1⟩), Subtype.ext (funext fun i => ?_)⟩
    have := hv.2
    fin_cases i
    · change 1 - (x 1 + x 2) = x 0
      linarith
    · change (x 1 + x 2) * (1 - v) = x 1
      linarith
    · change (x 1 + x 2) * v = x 2
      linarith
  have hQ : IsQuotientMap q := q.continuous.isClosedMap.isQuotientMap q.continuous hsurj
  have hF : Function.FactorsThrough G q := by
    rintro ⟨s, t⟩ ⟨s', t'⟩ hp
    have hp' : ∀ i, w (s, t) i = w (s', t') i := fun i =>
      congrArg (fun x : stdSimplex ℝ (Fin 3) => x.1 i) hp
    have hs : s = s' := Subtype.ext (by have := hp' 0; simp [w] at this; linarith)
    subst hs
    by_cases hs0 : s = 0
    · subst hs0
      rw [hleft, hleft]
      simp
    · have := hp' 2
      simp only [w, Matrix.cons_val] at this
      rw [Subtype.ext (mul_left_cancel₀ (fun h => hs0 (Subtype.ext h)) this)]
  have hg : ∀ p, hQ.lift G hF (q p) = G p := fun p =>
    DFunLike.congr_fun (hQ.lift_comp G hF) p
  refine ⟨hQ.lift G hF, fun y => ?_⟩
  have hy := stdSimplex.add_eq_one y
  let u : I := ⟨y 1, SingularSimplex.coord_one_mem y⟩
  have hm : ∀ (k : Fin 3) (p : I × I), (∀ i, w p (k.succAbove i) = y i) → w p k = 0 →
      stdSimplex.map k.succAbove y = q p := fun k p hi hk => Subtype.ext (funext fun j => by
    rcases eq_or_ne j k with rfl | hj
    · exact (AlgebraicTopology.stdSimplex_map_apply_eq_zero _ y j fun i =>
        Fin.succAbove_ne j i).trans hk.symm
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
      rw [show (stdSimplex.map k.succAbove y).1 (k.succAbove i) = _ from
        AlgebraicTopology.stdSimplex_map_apply _ y _]
      rw [show (Finset.univ.filter fun j => k.succAbove j = k.succAbove i) = {i} by
        ext j; simp, Finset.sum_singleton]
      exact (hi i).symm)
  refine ⟨?_, ?_, ?_⟩
  · rw [hm 2 (u, 0) (fun i => by fin_cases i <;> simp [w, u, Fin.succAbove]; linarith)
      (by simp [w]), hg, hbot]
  · rw [hm 0 (1, u) (fun i => by fin_cases i <;> simp [w, u, Fin.succAbove]; linarith)
      (by simp [w]), hg, hright]
  · rw [hm 1 (u, 1) (fun i => by fin_cases i <;> simp [w, u, Fin.succAbove]; linarith)
      (by simp [w]), hg, htop]

end Path.Homotopic
