/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Casson.Heegaard
import Canon.Lemmas.Casson.PuncturedSurfaceSurjective
import Canon.Lemmas.FundamentalGroup.Torus
import Canon.Lemmas.HomologySphere.ThreeSphere
import Canon.Lemmas.Manifold3.CliffordTorusChart
import Canon.Lemmas.SU2Rep.Character
import Canon.Lemmas.Casson.PolygonLoop

/-!
# Casson's conventions for the Clifford splitting of the 3-sphere

The Clifford torus splits the 3-sphere into two solid tori. The Clifford chart and the two
coordinate circles of the torus give a marking of genus one: the fundamental group of the
punctured torus is free on two circles whose commutator is the boundary loop of the chart, and
they wind once around the first and around the second solid torus. For every marking the images
of the basis are standard generators of the group of the torus, since they generate a free
abelian group of rank two. So the splitting satisfies Casson's conventions.

## Main results

* `Casson.CliffordSplitting.exists_isMarking`: the marking, with the winding numbers of its basis.
* `Casson.CliffordSplitting.exists_isCassonOrientation`: the conventions hold.
-/

noncomputable section

open scoped Manifold ContDiff unitInterval
open Set Topology Manifold3
open Casson.IsCassonOrientation

namespace Casson.CliffordSplitting

/-! ### Loops of the torus that avoid a point -/

/-- Every class of the torus at `(exp a, exp b)` is the class of a loop that misses a given other
point. -/
theorem exists_loop_avoiding (a b : ℝ) {c : Circle × Circle}
    (hc : c ≠ (Circle.exp a, Circle.exp b))
    (α : FundamentalGroup (Circle × Circle) (Circle.exp a, Circle.exp b)) :
    ∃ q : Path (Circle.exp a, Circle.exp b) (Circle.exp a, Circle.exp b),
      (∀ t, q t ≠ c) ∧ FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q) = α := by
  obtain ⟨p, hp⟩ : ∃ p, (FundamentalGroup.torusEquiv _ _ α).1 = Multiplicative.ofAdd p :=
    ⟨_, (ofAdd_toAdd _).symm⟩
  obtain ⟨k, hk⟩ : ∃ k, (FundamentalGroup.torusEquiv _ _ α).2 = Multiplicative.ofAdd k :=
    ⟨_, (ofAdd_toAdd _).symm⟩
  -- a loop of one factor, conjugated by an excursion of the other one
  have key : ∀ (x y : ℝ) (m n : ℤ) (d : Circle),
      ∃ (P : Path (Circle.exp x) (Circle.exp x)) (Q : Path (Circle.exp y) (Circle.exp y)),
        (∀ t, P t = Circle.exp x ∨ Q t = d) ∧
        Path.Homotopic.Quotient.mk P = Path.Homotopic.Quotient.mk (Circle.loop x m) ∧
        Path.Homotopic.Quotient.mk Q = Path.Homotopic.Quotient.mk (Circle.loop y n) := by
    intro x y m n d
    let δ : Path (Circle.exp y) d := PathConnectedSpace.somePath _ _
    refine ⟨((Path.refl _).trans (Circle.loop x m)).trans (Path.refl _),
      (δ.trans (Path.refl d)).trans (δ.symm.trans (Circle.loop y n)), fun t => ?_, ?_, ?_⟩
    · simp only [Path.trans_apply]
      split_ifs <;> simp
    · simp [Path.Homotopic.Quotient.mk_trans]
    · simp [Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.trans_assoc]
  by_cases h1 : c.1 = Circle.exp a
  · have h2 : c.2 ≠ Circle.exp b := fun h2 => hc (Prod.ext h1 h2)
    obtain ⟨d, hd⟩ : ∃ d : Circle, d ≠ c.1 :=
      ⟨Circle.exp Real.pi * c.1, fun h => Circle.exp_pi_ne_one (mul_eq_right.1 h)⟩
    obtain ⟨Q, P, hPQ, hQ, hP⟩ := key b a k p d
    refine ⟨P.prod Q, fun t ht => ?_, (FundamentalGroup.torusEquiv _ _).injective ?_⟩
    · rcases hPQ t with h | h
      · exact h2 (((congrArg Prod.snd ht).symm.trans h))
      · exact hd (h.symm.trans (congrArg Prod.fst ht))
    · show Prod.map _ _ (FundamentalGroup.prodMulEquiv _ _ _) = _
      rw [FundamentalGroup.prodMulEquiv_mk_prod, hP, hQ]
      exact Prod.ext ((Circle.fundamentalGroupEquiv_loop a p).trans hp.symm)
        ((Circle.fundamentalGroupEquiv_loop b k).trans hk.symm)
  · obtain ⟨d, hd⟩ : ∃ d : Circle, d ≠ c.2 :=
      ⟨Circle.exp Real.pi * c.2, fun h => Circle.exp_pi_ne_one (mul_eq_right.1 h)⟩
    obtain ⟨P, Q, hPQ, hP, hQ⟩ := key a b p k d
    refine ⟨P.prod Q, fun t ht => ?_, (FundamentalGroup.torusEquiv _ _).injective ?_⟩
    · rcases hPQ t with h | h
      · exact h1 ((congrArg Prod.fst ht).symm.trans h)
      · exact hd (h.symm.trans (congrArg Prod.snd ht))
    · show Prod.map _ _ (FundamentalGroup.prodMulEquiv _ _ _) = _
      rw [FundamentalGroup.prodMulEquiv_mk_prod, hP, hQ]
      exact Prod.ext ((Circle.fundamentalGroupEquiv_loop a p).trans hp.symm)
        ((Circle.fundamentalGroupEquiv_loop b k).trans hk.symm)

/-- A map of a free group on two generators onto a group isomorphic to `ℤ²` has as kernel the
normal closure of the commutator of the two generators. -/
theorem ker_eq_normalClosure_commutator {G : Type*} [Group G]
    (e : G ≃* Multiplicative ℤ × Multiplicative ℤ) {ι : Type*} (i j : ι)
    (hι : ∀ k : ι, k = i ∨ k = j) (f : FreeGroup ι →* G) (hf : Function.Surjective f) :
    f.ker = Subgroup.normalClosure
      {FreeGroup.of i * FreeGroup.of j * (FreeGroup.of i)⁻¹ * (FreeGroup.of j)⁻¹} := by
  set w := FreeGroup.of i * FreeGroup.of j * (FreeGroup.of i)⁻¹ * (FreeGroup.of j)⁻¹
  set N := Subgroup.normalClosure {w}
  have hGc : ∀ x y : G, x * y = y * x := fun x y => e.injective (by
    rw [map_mul, map_mul, mul_comm])
  have hN : N ≤ f.ker := Subgroup.normalClosure_le_normal (by
    rintro x rfl
    simp [w, MonoidHom.mem_ker, hGc (f (FreeGroup.of i)) (f (FreeGroup.of j))])
  refine le_antisymm ?_ hN
  -- the quotient is generated by two commuting elements
  let π := QuotientGroup.mk' N
  set u := π (FreeGroup.of i) with hu
  set v := π (FreeGroup.of j) with hv
  have huv : Commute u v := by
    have h : π w = 1 := (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure rfl)
    simp only [w, map_mul, map_inv] at h
    rw [← hu, ← hv, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h
    exact h
  let ν : Multiplicative ℤ × Multiplicative ℤ →* FreeGroup ι ⧸ N :=
    MonoidHom.noncommCoprod (zpowersHom _ u) (zpowersHom _ v) fun m n =>
      huv.zpow_zpow m.toAdd n.toAdd
  have hgen : ∀ z, π z ∈ ν.range := by
    intro z
    induction z using FreeGroup.induction_on with
    | C1 => simp
    | of k =>
      rcases hι k with rfl | rfl
      · exact ⟨(Multiplicative.ofAdd 1, 1), by simp [ν, hu]⟩
      · exact ⟨(1, Multiplicative.ofAdd 1), by simp [ν, hv]⟩
    | inv_of k h => rw [map_inv]; exact inv_mem h
    | mul x y hx hy => rw [map_mul]; exact mul_mem hx hy
  let fb : FreeGroup ι ⧸ N →* G := QuotientGroup.lift N f hN
  let Φ : Multiplicative ℤ × Multiplicative ℤ →* Multiplicative ℤ × Multiplicative ℤ :=
    e.toMonoidHom.comp (fb.comp ν)
  have hΦ : Function.Surjective Φ := by
    intro y
    obtain ⟨z, hz⟩ := hf (e.symm y)
    obtain ⟨m, hm⟩ := hgen z
    refine ⟨m, ?_⟩
    show e (fb (ν m)) = y
    rw [hm]
    show e (f z) = y
    rw [hz, MulEquiv.apply_symm_apply]
  have hinj : Function.Injective Φ := by
    let A : (ℤ × ℤ) →+ (ℤ × ℤ) :=
      { toFun := fun m => ((Φ (.ofAdd m.1, .ofAdd m.2)).1.toAdd,
          (Φ (.ofAdd m.1, .ofAdd m.2)).2.toAdd)
        map_zero' := by
          simp only [Prod.fst_zero, Prod.snd_zero, ofAdd_zero, Prod.mk_one_one, map_one]
          rfl
        map_add' := fun m n => by
          simp only [Prod.fst_add, Prod.snd_add, ofAdd_add, ← Prod.mk_mul_mk, map_mul]
          rfl }
    have hA : Function.Injective A.toIntLinearMap := by
      refine OrzechProperty.injective_of_surjective_endomorphism _ fun y => ?_
      obtain ⟨m, hm⟩ := hΦ (.ofAdd y.1, .ofAdd y.2)
      exact ⟨(m.1.toAdd, m.2.toAdd), by
        show ((Φ (m.1, m.2)).1.toAdd, (Φ (m.1, m.2)).2.toAdd) = y
        rw [hm]
        rfl⟩
    intro m n h
    have := @hA (m.1.toAdd, m.2.toAdd) (n.1.toAdd, n.2.toAdd) (by
      show ((Φ (m.1, m.2)).1.toAdd, (Φ (m.1, m.2)).2.toAdd) =
        ((Φ (n.1, n.2)).1.toAdd, (Φ (n.1, n.2)).2.toAdd)
      rw [h])
    exact Prod.ext (congrArg (fun p : ℤ × ℤ => Multiplicative.ofAdd p.1) this)
      (congrArg (fun p : ℤ × ℤ => Multiplicative.ofAdd p.2) this)
  intro z hz
  obtain ⟨m, hm⟩ := hgen z
  have hm1 : Φ m = Φ 1 := by
    rw [map_one]
    show e (fb (ν m)) = 1
    rw [hm]
    show e (f z) = 1
    rw [MonoidHom.mem_ker.1 hz, map_one]
  rw [hinj hm1, map_one] at hm
  exact (QuotientGroup.eq_one_iff z).1 hm.symm

/-! ### The base point, the punctured torus and the windings -/

/-- The point `(-1, -1)` of the torus, as the base point of the coordinate circles. -/
abbrev torusBase : Circle × Circle := (Circle.exp Real.pi * 1, Circle.exp Real.pi * 1)

/-- The base point of the marking. -/
abbrev base : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := cliffordTorusMap torusBase

/-- The punctured surface of the Clifford chart is the image of the punctured torus. -/
theorem mem_puncturedSurface_iff (p : Circle × Circle) :
    cliffordTorusMap p ∈ puncturedSurface cliffordLowerSide cliffordUpperSide
        (cliffordChart (one_mul (1 : ℝ)) (one_mul (1 : ℝ))) ↔
      p ∈ FundamentalGroup.puncturedTorus := by
  refine ⟨fun h => ?_, fun h => ⟨cliffordTorusMap_mem p, ?_⟩⟩
  · by_contra hp
    have hre : -1 < (p.1 : ℂ).re ∧ -1 < (p.2 : ℂ).re := by
      have hp' : ¬ (1 + 3 * (p.1 : ℂ).re) * (1 + 3 * (p.2 : ℂ).re) ≤ 4 := hp
      have a1 := Circle.re_mem_Icc p.1
      have a2 := Circle.re_mem_Icc p.2
      constructor <;> by_contra hcon <;>
        nlinarith [a1.1, a1.2, a2.1, a2.2]
    have hx := Circle.ofTan_tanHalf hre.1
    have hy := Circle.ofTan_tanHalf hre.2
    refine h.2 ⟨!₂[Circle.tanHalf p.1, Circle.tanHalf p.2, 0], ⟨by simp, ?_⟩, ?_⟩
    · have h1 : ¬ 1 ≤ Circle.tanHalf p.1 ^ 2 + Circle.tanHalf p.2 ^ 2 := by
        rw [← FundamentalGroup.ofTan_mem_puncturedTorus_iff, hx, hy]
        exact hp
      rw [← sq_lt_one_iff₀ (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simpa using not_le.1 h1
    · rw [cliffordChart_eq_torusMap (by simp)]
      simp [hx, hy]
  · rintro ⟨v, ⟨hv2, hv⟩, hvp⟩
    rw [cliffordChart_eq_torusMap hv2] at hvp
    obtain rfl := cliffordTorusMap_injective hvp
    rw [FundamentalGroup.ofTan_mem_puncturedTorus_iff] at h
    rw [← sq_lt_one_iff₀ (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
      hv2] at hv
    linarith

/-- The punctured torus is the punctured surface of the Clifford chart. -/
def puncturedHomeomorph : FundamentalGroup.puncturedTorus ≃ₜ
    ↥(puncturedSurface cliffordLowerSide cliffordUpperSide
      (cliffordChart (one_mul (1 : ℝ)) (one_mul (1 : ℝ)))) where
  toFun p := ⟨cliffordTorusMap p, (mem_puncturedSurface_iff p).2 p.2⟩
  invFun x := ⟨cliffordTorusHomeomorph.symm ⟨x, x.2.1⟩, by
    rw [← mem_puncturedSurface_iff, ← coe_cliffordTorusHomeomorph, Homeomorph.apply_symm_apply]
    exact x.2⟩
  left_inv p := Subtype.ext (cliffordTorusHomeomorph.symm_apply_apply _)
  right_inv x := Subtype.ext (congrArg Subtype.val
    (cliffordTorusHomeomorph.apply_symm_apply ⟨x, x.2.1⟩) :)
  continuous_toFun := (cliffordTorusMap.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact cliffordTorusHomeomorph.symm.continuous.comp
      (continuous_subtype_val.subtype_mk fun x => x.2.1)

/-- The winding number of a loop under a map to the circle. -/
def winding {X : Type*} [TopologicalSpace X] (r : C(X, Circle)) (x : X) :
    FundamentalGroup X x →* Multiplicative ℤ :=
  (Circle.fundamentalGroupEquiv (r x)).toMonoidHom.comp (FundamentalGroup.map r x)

theorem winding_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (r : C(Y, Circle))
    (f : C(X, Y)) (x : X) (α : FundamentalGroup X x) :
    winding r (f x) (FundamentalGroup.map f x α) = winding (r.comp f) x α :=
  congrArg (Circle.fundamentalGroupEquiv _) (FundamentalGroup.map_comp_apply r f x α).symm

theorem winding_congr {X : Type*} [TopologicalSpace X] {r r' : C(X, Circle)} (h : r = r') (x : X)
    (α : FundamentalGroup X x) : winding r x α = winding r' x α := by
  subst h
  rfl

/-- A bijective winding number stays bijective under a homeomorphism. -/
theorem bijective_winding_comp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (r : C(Y, Circle)) (e : X ≃ₜ Y) (x : X) (h : Function.Bijective (winding r (e x))) :
    Function.Bijective (winding (r.comp (e : C(X, Y))) x) := by
  have he : ⇑(winding (r.comp (e : C(X, Y))) x) =
      winding r (e x) ∘ FundamentalGroup.map (e : C(X, Y)) x :=
    funext fun α => (winding_map r (e : C(X, Y)) x α).symm
  rw [he]
  exact h.comp (FundamentalGroup.map_homeomorph_bijective e x)

/-- The winding number of the circle factor of a solid torus is bijective. -/
theorem bijective_winding_fst {D : Type*} [TopologicalSpace D] [SimplyConnectedSpace D]
    (p : Circle × D) : Function.Bijective (winding (ContinuousMap.fst : C(Circle × D, Circle)) p) :=
  (FundamentalGroup.circleProdEquiv p.1 p.2).bijective

/-- The direction of the second pair of coordinates is a bijection on fundamental groups. -/
theorem bijective_winding_lower (x : cliffordLowerSide) :
    Function.Bijective (winding cliffordLowerAngle x) := by
  have : SimplyConnectedSpace (Metric.closedBall (0 : ℂ) 1) :=
    Metric.simplyConnectedSpace_closedBall 0 zero_le_one
  have h : cliffordLowerAngle = (ContinuousMap.fst : C(Circle × Metric.closedBall (0 : ℂ) 1,
      Circle)).comp (cliffordLowerHomeomorph : C(_, _)) := ContinuousMap.ext fun _ => rfl
  rw [h]
  exact bijective_winding_comp _ _ _ (bijective_winding_fst _)

/-- The direction of the first pair of coordinates on the upper solid torus. -/
def upperAngle : C(cliffordUpperSide, Circle) :=
  cliffordLowerAngle.comp (cliffordSideSwap : C(cliffordUpperSide, cliffordLowerSide))

/-- The direction of the first pair of coordinates is a bijection on fundamental groups. -/
theorem bijective_winding_upper (x : cliffordUpperSide) :
    Function.Bijective (winding upperAngle x) :=
  bijective_winding_comp cliffordLowerAngle cliffordSideSwap x (bijective_winding_lower _)

/-- A free basis with one element from a bijective winding number, and its exponent sums. -/
theorem exists_basis_of_bijective {G : Type*} [Group G] (W : G →* Multiplicative ℤ)
    (hW : Function.Bijective W) :
    ∃ x : FreeGroupBasis (Fin 1) G, ∀ γ, exponentSum x γ 0 = (W γ).toAdd := by
  refine ⟨⟨(MulEquiv.ofBijective W hW).trans FreeGroup.mulEquivIntOfUnique.symm⟩, fun γ => ?_⟩
  let E : FreeGroup (Fin 1) →* Multiplicative (Fin 1 → ℤ) :=
    FreeGroup.lift fun j : Fin 1 => Multiplicative.ofAdd (Pi.single j (1 : ℤ))
  show (E (FreeGroup.mulEquivIntOfUnique.symm (W γ))).toAdd 0 = _
  obtain ⟨n, hn⟩ : ∃ n : ℤ, W γ = Multiplicative.ofAdd n := ⟨_, (ofAdd_toAdd _).symm⟩
  have h : FreeGroup.mulEquivIntOfUnique.symm (Multiplicative.ofAdd n) =
      (FreeGroup.of (0 : Fin 1)) ^ n := rfl
  rw [hn, h, map_zpow]
  simp [E]

/-- **The Clifford chart and the two coordinate circles give a marking of genus one.** The
product of the two exponent matrices has the sign asked by the orientation of the sphere. -/
theorem exists_isMarking :
    ∃ (hψ : base ∈ puncturedSurface cliffordLowerSide cliffordUpperSide
        (cliffordChart (one_mul (1 : ℝ)) (one_mul (1 : ℝ))))
      (ℓ : C(Circle, ↥(puncturedSurface cliffordLowerSide cliffordUpperSide
        (cliffordChart (one_mul (1 : ℝ)) (one_mul (1 : ℝ))))))
      (c : FreeGroupBasis (Fin (2 * 1)) (FundamentalGroup
        ↥(puncturedSurface cliffordLowerSide cliffordUpperSide
          (cliffordChart (one_mul (1 : ℝ)) (one_mul (1 : ℝ)))) ⟨base, hψ⟩))
      (x₁ : FreeGroupBasis (Fin 1) (FundamentalGroup ↥cliffordLowerSide
        ⟨base, (cliffordTorusMap_mem torusBase).1⟩))
      (x₂ : FreeGroupBasis (Fin 1) (FundamentalGroup ↥cliffordUpperSide
        ⟨base, (cliffordTorusMap_mem torusBase).2⟩)),
      IsMarking (Manifold.sphereOrientation 3) cliffordLowerSide cliffordUpperSide base
        (cliffordTorusMap_mem torusBase) (cliffordChart (one_mul (1 : ℝ)) (one_mul (1 : ℝ))) hψ ℓ c
        x₁ x₂ := by
  let ψ := cliffordChart (one_mul (1 : ℝ)) (one_mul (1 : ℝ))
  have hψ : base ∈ puncturedSurface cliffordLowerSide cliffordUpperSide ψ :=
    (mem_puncturedSurface_iff torusBase).2 (FundamentalGroup.mem_puncturedTorus_left _)
  have hdisc : IsDiscChart (Manifold.sphereOrientation 3) cliffordLowerSide cliffordUpperSide ψ :=
    ⟨isOpenEmbedding_cliffordChart_one, fun v => cliffordMap_mem_lower_iff (one_mul 1) (one_mul 1) v,
      fun v => cliffordMap_mem_upper_iff (one_mul 1) (one_mul 1) v,
      fun v _ => ⟨(contMDiff_cliffordChart _ _).contMDiffAt, cliffordChart_preserves _ _ v⟩⟩
  obtain ⟨c, hc0, hc1, hcom⟩ := FundamentalGroup.exists_freeGroupBasis_puncturedTorus
  let y : FundamentalGroup.puncturedTorus :=
    FundamentalGroup.holedTorusLoopFst FundamentalGroup.mem_puncturedTorus_left 1
  let eP : C(FundamentalGroup.puncturedTorus,
    ↥(puncturedSurface cliffordLowerSide cliffordUpperSide ψ)) :=
    (puncturedHomeomorph : C(_, _))
  let c' : FreeGroupBasis (Fin 2) (FundamentalGroup
      ↥(puncturedSurface cliffordLowerSide cliffordUpperSide ψ) ⟨base, hψ⟩) :=
    c.map (show _ ≃* FundamentalGroup _ (eP y) from MulEquiv.ofBijective (FundamentalGroup.map eP y)
      (FundamentalGroup.map_homeomorph_bijective puncturedHomeomorph y))
  have hc' : ∀ i, c' i = FundamentalGroup.map eP y (c i) := fun i => rfl
  let ℓ := eP.comp FundamentalGroup.puncturedTorusBoundary
  -- the winding numbers of the basis
  let val : C(FundamentalGroup.puncturedTorus, Circle × Circle) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  let i₁ : C(↥(puncturedSurface cliffordLowerSide cliffordUpperSide ψ), ↥cliffordLowerSide) :=
    ⟨Set.inclusion fun _ hy => hy.1.1, continuous_inclusion fun _ hy => hy.1.1⟩
  let i₂ : C(↥(puncturedSurface cliffordLowerSide cliffordUpperSide ψ), ↥cliffordUpperSide) :=
    ⟨Set.inclusion fun _ hy => hy.1.2, continuous_inclusion fun _ hy => hy.1.2⟩
  have hpos : ∀ u : Circle, ((1 / √2 : ℝ) : ℂ) * (u : ℂ) = ⟨(u : ℂ).re / √2, (u : ℂ).im / √2⟩ := by
    intro u
    refine Complex.ext ?_ ?_
    · rw [Complex.re_ofReal_mul]
      exact (mul_comm _ _).trans (mul_one_div _ _)
    · rw [Complex.im_ofReal_mul]
      exact (mul_comm _ _).trans (mul_one_div _ _)
  have hr₁ : cliffordLowerAngle.comp (i₁.comp eP) = ContinuousMap.snd.comp val := by
    refine ContinuousMap.ext fun p => ?_
    obtain ⟨hv, he⟩ := Circle.eq_unitVector (u := p.1.2) (c := 1 / √2) (by positivity)
      (v := cliffordLowerPair (i₁ (eP p))) (by rw [hpos]; rfl)
    exact he.symm
  have hr₂ : upperAngle.comp (i₂.comp eP) = ContinuousMap.fst.comp val := by
    refine ContinuousMap.ext fun p => ?_
    obtain ⟨hv, he⟩ := Circle.eq_unitVector (u := p.1.1) (c := 1 / √2) (by positivity)
      (v := cliffordLowerPair (cliffordSideSwap (i₂ (eP p)))) (by rw [hpos]; rfl)
    exact he.symm
  have hw₁ : ∀ α, winding cliffordLowerAngle _ (FundamentalGroup.map i₁ ⟨base, hψ⟩
      (FundamentalGroup.map eP y α)) =
      (FundamentalGroup.torusEquiv _ _ (FundamentalGroup.map val y α)).2 := fun α => by
    refine (winding_map cliffordLowerAngle i₁ ⟨base, hψ⟩ _).trans ?_
    refine (winding_map (cliffordLowerAngle.comp i₁) eP y α).trans ?_
    refine ((winding_congr hr₁ y α).trans (winding_map ContinuousMap.snd val y α).symm).trans ?_
    exact (FundamentalGroup.torusEquiv_snd _ _ _).symm
  have hw₂ : ∀ α, winding upperAngle _ (FundamentalGroup.map i₂ ⟨base, hψ⟩
      (FundamentalGroup.map eP y α)) =
      (FundamentalGroup.torusEquiv _ _ (FundamentalGroup.map val y α)).1 := fun α => by
    refine (winding_map upperAngle i₂ ⟨base, hψ⟩ _).trans ?_
    refine (winding_map (upperAngle.comp i₂) eP y α).trans ?_
    refine ((winding_congr hr₂ y α).trans (winding_map ContinuousMap.fst val y α).symm).trans ?_
    exact (FundamentalGroup.torusEquiv_fst _ _ _).symm
  have hT0 : FundamentalGroup.torusEquiv _ _ (FundamentalGroup.map val y (c 0)) =
      ((Multiplicative.ofAdd (0 : ℤ))⁻¹, (Multiplicative.ofAdd (1 : ℤ))⁻¹) := by
    rw [hc0]
    refine (map_inv ((FundamentalGroup.torusEquiv _ _).toMonoidHom.comp
      (FundamentalGroup.map val y)) _).trans ?_
    exact congrArg Inv.inv (FundamentalGroup.holedTorus_torusEquiv_snd _ _)
  have hT1 : FundamentalGroup.torusEquiv _ _ (FundamentalGroup.map val y (c 1)) =
      (Multiplicative.ofAdd (1 : ℤ), Multiplicative.ofAdd (0 : ℤ)) := by
    rw [hc1]
    exact FundamentalGroup.holedTorus_torusEquiv_fst _
  -- the bases of the solid tori, the first one reversed
  obtain ⟨x₁, hx₁⟩ := exists_basis_of_bijective
    ((MulEquiv.inv (Multiplicative ℤ)).toMonoidHom.comp
      (winding cliffordLowerAngle ⟨base, (cliffordTorusMap_mem torusBase).1⟩))
    ((MulEquiv.inv (Multiplicative ℤ)).bijective.comp (bijective_winding_lower _))
  obtain ⟨x₂, hx₂⟩ := exists_basis_of_bijective
    (winding upperAngle ⟨base, (cliffordTorusMap_mem torusBase).2⟩) (bijective_winding_upper _)
  refine ⟨hψ, ℓ, c', x₁, x₂, hdisc, fun z => ?_, ?_, ?_⟩
  · show cliffordTorusMap _ = ψ _
    refine Eq.trans ?_ (cliffordChart_eq_torusMap
      (v := !₂[(z : ℂ).re, -(z : ℂ).im, 0]) (by simp)).symm
    simp [FundamentalGroup.puncturedTorusBoundary]
  · have h : commutatorWord (g := 1) c' =
        FundamentalGroup.map eP y (c 0 * c 1 * (c 0)⁻¹ * (c 1)⁻¹) := by
      simp only [commutatorWord, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
        mul_one, map_mul, map_inv, ← hc']
      rfl
    rw [fromPath_symm_polygonLoop, h]
    exact hcom.map eP
  · show 0 < Matrix.det _
    have e10 : exponentSum x₁ (FundamentalGroup.map i₁ ⟨base, hψ⟩ (c' 0)) 0 = 1 := by
      rw [hx₁, hc']
      refine (congrArg (fun t => Multiplicative.toAdd t⁻¹) ((hw₁ _).trans (congrArg Prod.snd hT0))).trans ?_
      rfl
    have e11 : exponentSum x₁ (FundamentalGroup.map i₁ ⟨base, hψ⟩ (c' 1)) 0 = 0 := by
      rw [hx₁, hc']
      refine (congrArg (fun t => Multiplicative.toAdd t⁻¹) ((hw₁ _).trans (congrArg Prod.snd hT1))).trans ?_
      rfl
    have e20 : exponentSum x₂ (FundamentalGroup.map i₂ ⟨base, hψ⟩ (c' 0)) 0 = 0 := by
      rw [hx₂, hc']
      refine (congrArg Multiplicative.toAdd (hw₂ _)).trans ?_
      rw [hT0]
      rfl
    have e21 : exponentSum x₂ (FundamentalGroup.map i₂ ⟨base, hψ⟩ (c' 1)) 0 = 1 := by
      rw [hx₂, hc']
      refine (congrArg Multiplicative.toAdd (hw₂ _)).trans ?_
      rw [hT1]
      rfl
    rw [Matrix.det_fin_two]
    simp only [homologyMatrix, Matrix.of_apply, show ((0 : Fin (2 * 1)) : ℕ) < 1 from zero_lt_one,
      show ¬ ((1 : Fin (2 * 1)) : ℕ) < 1 from lt_irrefl 1, dif_pos, dif_neg, not_false_iff]
    show 0 < exponentSum x₁ _ 0 * exponentSum x₂ _ 0 - exponentSum x₁ _ 0 * exponentSum x₂ _ 0
    rw [e10, e11, e20, e21]
    decide

/-- Every class of the Clifford torus is the class of a loop that misses a given other point. -/
theorem exists_loop_avoiding_point {P : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hP : P ∈ cliffordLowerSide ∩ cliffordUpperSide) (hne : P ≠ base)
    (α : FundamentalGroup ↥(cliffordLowerSide ∩ cliffordUpperSide)
      ⟨base, cliffordTorusMap_mem torusBase⟩) :
    ∃ q : Path (X := ↥(cliffordLowerSide ∩ cliffordUpperSide))
      ⟨base, cliffordTorusMap_mem torusBase⟩ ⟨base, cliffordTorusMap_mem torusBase⟩,
      (∀ t, (q t : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≠ P) ∧
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q) = α := by
  obtain ⟨β, rfl⟩ := (FundamentalGroup.map_homeomorph_bijective cliffordTorusHomeomorph
    torusBase).2 α
  obtain ⟨c, rfl⟩ := exists_cliffordTorusMap_eq hP
  have hπ : Circle.exp Real.pi * 1 = Circle.exp Real.pi := mul_one _
  have key : ∀ (z w : Circle), z = Circle.exp Real.pi → w = Circle.exp Real.pi → c ≠ (z, w) →
      ∀ γ : FundamentalGroup (Circle × Circle) (z, w), ∃ q : Path (z, w) (z, w),
        (∀ t, q t ≠ c) ∧ FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q) = γ := by
    rintro z w rfl rfl hc γ
    exact exists_loop_avoiding _ _ hc γ
  obtain ⟨q, hq, rfl⟩ := key _ _ hπ hπ (fun h => hne (congrArg cliffordTorusMap h)) β
  refine ⟨q.map cliffordTorusHomeomorph.continuous,
    fun t h => hq t (cliffordTorusMap_injective h), rfl⟩

/-- The fundamental group of the Clifford torus is `ℤ²`. -/
theorem nonempty_mulEquiv :
    Nonempty (FundamentalGroup ↥(cliffordLowerSide ∩ cliffordUpperSide)
      ⟨base, cliffordTorusMap_mem torusBase⟩ ≃* Multiplicative ℤ × Multiplicative ℤ) :=
  ⟨(MulEquiv.ofBijective _ (FundamentalGroup.map_homeomorph_bijective cliffordTorusHomeomorph
    torusBase)).symm.trans (FundamentalGroup.torusEquiv _ _)⟩

/-- For every marking the images of the basis are standard generators of the group of the
torus. -/
theorem isStandardGenerators_of_isMarking
    {ψ : EuclideanSpace ℝ (Fin 3) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {hψ : base ∈ puncturedSurface cliffordLowerSide cliffordUpperSide ψ}
    {ℓ : C(Circle, ↥(puncturedSurface cliffordLowerSide cliffordUpperSide ψ))}
    {c : FreeGroupBasis (Fin (2 * 1)) (FundamentalGroup
      ↥(puncturedSurface cliffordLowerSide cliffordUpperSide ψ) ⟨base, hψ⟩)}
    {x₁ : FreeGroupBasis (Fin 1) (FundamentalGroup ↥cliffordLowerSide
      ⟨base, (cliffordTorusMap_mem torusBase).1⟩)}
    {x₂ : FreeGroupBasis (Fin 1) (FundamentalGroup ↥cliffordUpperSide
      ⟨base, (cliffordTorusMap_mem torusBase).2⟩)}
    (hm : IsMarking (Manifold.sphereOrientation 3) cliffordLowerSide cliffordUpperSide base
      (cliffordTorusMap_mem torusBase) ψ hψ ℓ c x₁ x₂) :
    SU2Rep.IsStandardGenerators
      (fun i => FundamentalGroup.map
        (⟨Set.inclusion fun _ hy => hy.1, continuous_inclusion fun _ hy => hy.1⟩ :
          C(↥(puncturedSurface cliffordLowerSide cliffordUpperSide ψ),
            ↥(cliffordLowerSide ∩ cliffordUpperSide))) ⟨base, hψ⟩ (evenTerms c i))
      (fun i => FundamentalGroup.map
        (⟨Set.inclusion fun _ hy => hy.1, continuous_inclusion fun _ hy => hy.1⟩ :
          C(↥(puncturedSurface cliffordLowerSide cliffordUpperSide ψ),
            ↥(cliffordLowerSide ∩ cliffordUpperSide))) ⟨base, hψ⟩ (oddTerms c i)) := by
  have hz : ψ 0 ∈ cliffordLowerSide ∩ cliffordUpperSide :=
    ⟨(hm.1.2.1 0).2 (by simp), (hm.1.2.2.1 0).2 (by simp)⟩
  have hne : ψ 0 ≠ base := fun h => hψ.2 ⟨0, by simp, h⟩
  have hJ := surjective_map_puncturedSurface hm.1 (cliffordTorusMap_mem torusBase) hψ
    (exists_loop_avoiding_point hz hne)
  set J := FundamentalGroup.map
    (⟨Set.inclusion fun _ hy => hy.1, continuous_inclusion fun _ hy => hy.1⟩ :
      C(↥(puncturedSurface cliffordLowerSide cliffordUpperSide ψ),
        ↥(cliffordLowerSide ∩ cliffordUpperSide))) ⟨base, hψ⟩
  let s : Fin 1 ⊕ Fin 1 → Fin (2 * 1) := Sum.elim (fun _ => 0) fun _ => 1
  have hL : FreeGroup.lift (Sum.elim (fun i => J (evenTerms c i)) fun i => J (oddTerms c i)) =
      J.comp (c.repr.symm.toMonoidHom.comp (FreeGroup.map s)) := by
    ext (i | i) <;> fin_cases i <;>
      simp [s, evenTerms, oddTerms] <;> rfl
  have hs : Function.Surjective (FreeGroup.map s) :=
    FreeGroup.map_surjective fun k => by
      fin_cases k
      · exact ⟨Sum.inl 0, rfl⟩
      · exact ⟨Sum.inr 0, rfl⟩
  have hsurj : Function.Surjective
      (FreeGroup.lift (Sum.elim (fun i => J (evenTerms c i)) fun i => J (oddTerms c i))) := by
    rw [hL]
    exact hJ.comp (c.repr.symm.surjective.comp hs)
  obtain ⟨e⟩ := nonempty_mulEquiv
  refine ⟨hsurj, (ker_eq_normalClosure_commutator e (Sum.inl 0) (Sum.inr 0) (fun k => ?_) _
    hsurj).trans ?_⟩
  · rcases k with k | k <;> fin_cases k <;> simp
  · simp [SU2Rep.commutatorProd, List.ofFn_succ]

/-- The irreducible locus of a commutative group is empty. -/
theorem isEmpty_locus {Γ : Type*} [Group Γ] (h : ∀ x y : Γ, x * y = y * x) :
    IsEmpty (SU2Rep.irreducibleLocus Γ) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨ρ, -, hirr⟩ := x.2
  obtain ⟨γ, δ, hne⟩ := (SU2Rep.forall_invariant_iff_exists_not_commute ρ).1 hirr
  exact hne (by rw [← map_mul, ← map_mul, h γ δ])

/-- The group of the lower solid torus is commutative. -/
theorem mul_comm_lower (x : cliffordLowerSide) (a b : FundamentalGroup ↥cliffordLowerSide x) :
    a * b = b * a :=
  (bijective_winding_lower x).1 (by rw [map_mul, map_mul, mul_comm])

/-- The group of the upper solid torus is commutative. -/
theorem mul_comm_upper (x : cliffordUpperSide) (a b : FundamentalGroup ↥cliffordUpperSide x) :
    a * b = b * a :=
  (bijective_winding_upper x).1 (by rw [map_mul, map_mul, mul_comm])

/-- On an empty locus every free basis induces every orientation. -/
theorem isPresentationOrientation_of_isEmpty {Γ : Type*} [Group Γ] {m n : ℕ}
    [IsEmpty (SU2Rep.irreducibleLocus Γ)]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) (SU2Rep.irreducibleLocus Γ)]
    [IsManifold (𝓡 n) ∞ (SU2Rep.irreducibleLocus Γ)] (c : FreeGroupBasis (Fin m) Γ)
    (o : Manifold.Orientation (𝓡 n) (SU2Rep.irreducibleLocus Γ)) :
    IsPresentationOrientation c (fun i : Fin 0 => i.elim0) (MonoidHom.id Γ) o := by
  refine ⟨Function.surjective_id, ?_, fun ρ hρ => isEmptyElim (⟨_, hρ⟩ :
    SU2Rep.irreducibleLocus Γ)⟩
  simp [Set.range_eq_empty, Subgroup.normalClosure_empty]

/-- **The Clifford splitting of the 3-sphere, of genus one, satisfies Casson's conventions.** -/
theorem exists_isCassonOrientation :
    ∃ (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (hx₀ : x₀ ∈ cliffordLowerSide ∩ cliffordUpperSide)
      (_ : SU2Rep.HasTraceCharts (FundamentalGroup ↥cliffordLowerSide ⟨x₀, hx₀.1⟩) (3 * 1 - 3))
      (_ : SU2Rep.HasTraceCharts (FundamentalGroup ↥cliffordUpperSide ⟨x₀, hx₀.2⟩) (3 * 1 - 3))
      (_ : SU2Rep.HasTraceCharts
        (FundamentalGroup ↥(cliffordLowerSide ∩ cliffordUpperSide) ⟨x₀, hx₀⟩) (6 * 1 - 6))
      (o₁ : Manifold.Orientation (𝓡 (3 * 1 - 3))
        (SU2Rep.irreducibleLocus (FundamentalGroup ↥cliffordLowerSide ⟨x₀, hx₀.1⟩)))
      (o₂ : Manifold.Orientation (𝓡 (3 * 1 - 3))
        (SU2Rep.irreducibleLocus (FundamentalGroup ↥cliffordUpperSide ⟨x₀, hx₀.2⟩)))
      (oS : Manifold.Orientation (𝓡 (6 * 1 - 6))
        (SU2Rep.irreducibleLocus
          (FundamentalGroup ↥(cliffordLowerSide ∩ cliffordUpperSide) ⟨x₀, hx₀⟩))),
      IsCassonOrientation 1 (Manifold.sphereOrientation 3) cliffordLowerSide cliffordUpperSide
        x₀ hx₀ isHeegaardSplitting_clifford_sphere o₁ o₂ oS := by
  obtain ⟨e⟩ := nonempty_mulEquiv
  have eS := isEmpty_locus (Γ := FundamentalGroup ↥(cliffordLowerSide ∩ cliffordUpperSide)
    ⟨base, cliffordTorusMap_mem torusBase⟩) fun a b => e.injective (by
      rw [map_mul, map_mul, mul_comm])
  have e₁ := isEmpty_locus (mul_comm_lower ⟨base, (cliffordTorusMap_mem torusBase).1⟩)
  have e₂ := isEmpty_locus (mul_comm_upper ⟨base, (cliffordTorusMap_mem torusBase).2⟩)
  have c₁ : SU2Rep.HasTraceCharts (FundamentalGroup ↥cliffordLowerSide
    ⟨base, (cliffordTorusMap_mem torusBase).1⟩) (3 * 1 - 3) := ⟨isEmptyElim⟩
  have c₂ : SU2Rep.HasTraceCharts (FundamentalGroup ↥cliffordUpperSide
    ⟨base, (cliffordTorusMap_mem torusBase).2⟩) (3 * 1 - 3) := ⟨isEmptyElim⟩
  have cS : SU2Rep.HasTraceCharts (FundamentalGroup ↥(cliffordLowerSide ∩ cliffordUpperSide)
    ⟨base, cliffordTorusMap_mem torusBase⟩) (6 * 1 - 6) := ⟨isEmptyElim⟩
  refine ⟨base, cliffordTorusMap_mem torusBase, c₁, c₂, cS,
    ⟨isEmptyElim, isEmptyElim⟩, ⟨isEmptyElim, isEmptyElim⟩, ⟨isEmptyElim, isEmptyElim⟩,
    HomologySphere.isIntegralHomologySphere_unitSphere, ?_, fun ψ hψ ℓ c x₁ x₂ hm => ?_⟩
  · obtain ⟨hψ, ℓ, c, x₁, x₂, h⟩ := exists_isMarking
    exact ⟨_, hψ, ℓ, c, x₁, x₂, h⟩
  · exact ⟨Or.inl ⟨isPresentationOrientation_of_isEmpty x₁ _,
      isPresentationOrientation_of_isEmpty x₂ _⟩, isStandardGenerators_of_isMarking hm,
      fun ρ hρ => (eS.false ⟨_, hρ⟩).elim⟩

end Casson.CliffordSplitting
