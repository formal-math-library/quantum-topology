/-
The open cone on the projective plane as a quotient of `ℝ³`.
-/
import Canon.Lemmas.ComparisonTheorems.IdealTriangulation.ConePoint
import Canon.Lemmas.Topology.OpenCone
import Canon.Surface.ProjectivePlane
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# The open cone on the projective plane

The open cone on a projective plane is the quotient of `ℝ³` in which opposite vectors are
identified: the vector `x` goes to the point at radius `‖x‖` over the class of `x / ‖x‖`.  So a
point with a neighbourhood homeomorphic to such a cone, the point being the apex, has no chart
with values in the closed half-space.

## Main results

* `ComparisonTheorems.IdealTriangulation.exists_isOpenQuotientMap_openCone`: the quotient map from `ℝ³`
  onto the cone.
* `ComparisonTheorems.IdealTriangulation.exists_isOpen_homeomorph_openCone`: small cones, from a map that
  identifies exactly the opposite points of a ball.
* `ComparisonTheorems.IdealTriangulation.notMem_source_of_homeomorph_openCone`: an apex has no chart.
-/

open Set Topology Metric
open scoped NNReal

namespace ComparisonTheorems.IdealTriangulation

/-- Two quotients of a space in which the same points are identified are homeomorphic. -/
theorem exists_homeomorph_of_isQuotientMap {Z A B : Type*} [TopologicalSpace Z]
    [TopologicalSpace A] [TopologicalSpace B] {f : Z → A} {g : Z → B} (hf : IsQuotientMap f)
    (hg : IsQuotientMap g) (h : ∀ x y, f x = f y ↔ g x = g y) :
    ∃ e : A ≃ₜ B, ∀ z, e (f z) = g z := by
  have hfg : ∀ z, g (Function.surjInv hf.surjective (f z)) = g z := fun z =>
    (h _ _).1 (Function.surjInv_eq hf.surjective (f z))
  have hgf : ∀ z, f (Function.surjInv hg.surjective (g z)) = f z := fun z =>
    (h _ _).2 (Function.surjInv_eq hg.surjective (g z))
  refine ⟨⟨⟨fun a => g (Function.surjInv hf.surjective a),
    fun b => f (Function.surjInv hg.surjective b), fun a => ?_, fun b => ?_⟩, ?_, ?_⟩, hfg⟩
  · obtain ⟨z, rfl⟩ := hf.surjective a
    simp only [hfg, hgf]
  · obtain ⟨z, rfl⟩ := hg.surjective b
    simp only [hfg, hgf]
  · exact hf.continuous_iff.2 (hg.continuous.congr fun z => (hfg z).symm)
  · exact hg.continuous_iff.2 (hf.continuous.congr fun z => (hgf z).symm)

variable {P : Type*} [TopologicalSpace P]

/-- **The open cone on the projective plane is the quotient of `ℝ³`** in which opposite vectors are
identified, and the image of zero is the apex. -/
theorem exists_isOpenQuotientMap_openCone (hP : Surface.IsProjectivePlane P) :
    ∃ c : EuclideanSpace ℝ (Fin 3) → OpenCone P, IsOpenQuotientMap c ∧
      (∀ x y, c x = c y ↔ x = y ∨ x = -y) ∧ c 0 = OpenCone.apex := by
  classical
  obtain ⟨q, hq, hqq⟩ := hP
  have : CompactSpace P := hq.surjective.compactSpace hq.continuous
  -- the projection of the sphere is open
  have hqo : IsOpenMap q := fun U hU => by
    refine hq.isOpen_preimage.1 ?_
    have : q ⁻¹' (q '' U) = U ∪ (fun v => -v) ⁻¹' U := by
      ext v
      constructor
      · rintro ⟨w, hw, hwv⟩
        rcases (hqq w v).1 hwv with rfl | rfl
        · exact Or.inl hw
        · exact Or.inr hw
      · rintro (h | h)
        · exact ⟨v, h, rfl⟩
        · exact ⟨-v, h, (hqq _ _).2 (Or.inr rfl)⟩
    rw [this]
    exact hU.union (hU.preimage continuous_neg)
  obtain ⟨u₀⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  -- the direction of a vector
  let n : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun x =>
    if h : x = 0 then u₀ else ⟨‖x‖⁻¹ • x, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]⟩
  have hn : ∀ x, x ≠ 0 → (n x : EuclideanSpace ℝ (Fin 3)) = ‖x‖⁻¹ • x := fun x hx => by
    simp only [n, dif_neg hx]
  have hpolar : ∀ x, ‖x‖ • (n x : EuclideanSpace ℝ (Fin 3)) = x := fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · rw [hn x hx, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx), one_smul]
  let c : EuclideanSpace ℝ (Fin 3) → OpenCone P := fun x => OpenCone.mk ‖x‖₊ (q (n x))
  -- the vector `t • u` goes to the point at radius `t` over `q u`
  have hc : ∀ (t : ℝ≥0) (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      c ((t : ℝ) • (u : EuclideanSpace ℝ (Fin 3))) = OpenCone.mk t (q u) := fun t u => by
    have ht : ‖(t : ℝ) • (u : EuclideanSpace ℝ (Fin 3))‖ = t := by
      rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg t.coe_nonneg]
    have ht' : ‖(t : ℝ) • (u : EuclideanSpace ℝ (Fin 3))‖₊ = t := NNReal.eq ht
    refine OpenCone.mk_eq_mk_iff.2 ?_
    rcases eq_or_ne t 0 with h0 | h0
    · exact Or.inr ⟨ht'.trans h0, h0⟩
    · have h0' : (t : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 h0
      refine Or.inl ⟨ht', congrArg q (Subtype.ext ?_)⟩
      rw [hn _ (norm_ne_zero_iff.1 (ht.symm ▸ h0')), ht, smul_smul, inv_mul_cancel₀ h0', one_smul]
  have hcont : Continuous c := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    rcases eq_or_ne x 0 with rfl | hx
    · refine continuousAt_def.2 fun U hU => ?_
      obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.1 hU
      rw [show c 0 = OpenCone.apex from OpenCone.mk_eq_apex_iff.2 nnnorm_zero] at hxV
      obtain ⟨B, A, hB, -, hB0, hA, hAB⟩ := generalized_tube_lemma (s := {(0 : ℝ≥0)})
        (t := (univ : Set P)) isCompact_singleton isCompact_univ (OpenCone.isOpen_iff.1 hV)
        fun p hp => by
          rw [mem_ofPred_eq, mem_singleton_iff.1 hp.1, OpenCone.mk_zero]
          exact hxV
      refine Filter.mem_of_superset ((hB.preimage continuous_nnnorm).mem_nhds
        (show ‖(0 : EuclideanSpace ℝ (Fin 3))‖₊ ∈ B by
          rw [nnnorm_zero]; exact hB0 rfl)) fun y hy => hVU ?_
      exact hAB (mk_mem_prod hy (hA (mem_univ (q (n y)))))
    · have hnx : ContinuousAt n x := by
        rw [IsInducing.subtypeVal.continuousAt_iff]
        refine ((continuousAt_id.norm.inv₀ (norm_ne_zero_iff.2 hx)).smul continuousAt_id).congr ?_
        filter_upwards [isOpen_ne.mem_nhds hx] with y hy
        exact (hn y hy).symm
      exact OpenCone.continuous_mk.continuousAt.comp
        (continuous_nnnorm.continuousAt.prodMk (hq.continuous.continuousAt.comp hnx))
  have hopen : IsOpenMap c := fun W hW => by
    refine OpenCone.isOpen_iff.2 ?_
    let m : ℝ≥0 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3) := fun a =>
      (a.1 : ℝ) • (a.2 : EuclideanSpace ℝ (Fin 3))
    have hm : Continuous m := (NNReal.continuous_coe.comp continuous_fst).smul
      (continuous_subtype_val.comp continuous_snd)
    have : {p : ℝ≥0 × P | OpenCone.mk p.1 p.2 ∈ c '' W} = Prod.map id q '' (m ⁻¹' W) := by
      ext ⟨t, p⟩
      constructor
      · rintro ⟨x, hx, hxp⟩
        rcases OpenCone.mk_eq_mk_iff.1 hxp with ⟨rfl, rfl⟩ | ⟨h, rfl⟩
        · exact ⟨(‖x‖₊, n x), by rwa [mem_preimage, show m (‖x‖₊, n x) = x from hpolar x], rfl⟩
        · obtain ⟨u, rfl⟩ := hq.surjective p
          refine ⟨(0, u), ?_, rfl⟩
          rwa [mem_preimage, show m (0, u) = x by simp [m, nnnorm_eq_zero.1 h]]
      · rintro ⟨⟨s, u⟩, hu, he⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        exact ⟨m (s, u), hu, hc s u⟩
    rw [this]
    exact (IsOpenMap.id.prodMap hqo) _ (hW.preimage hm)
  refine ⟨c, ⟨fun z => ?_, hcont, hopen⟩, fun x y => ⟨fun h => ?_, ?_⟩,
    OpenCone.mk_eq_apex_iff.2 nnnorm_zero⟩
  · rcases OpenCone.eq_apex_or_eq_mk z with rfl | ⟨t, p, -, rfl⟩
    · exact ⟨0, OpenCone.mk_eq_apex_iff.2 nnnorm_zero⟩
    · obtain ⟨u, rfl⟩ := hq.surjective p
      exact ⟨_, hc t u⟩
  · rcases OpenCone.mk_eq_mk_iff.1 h with ⟨hxy, h⟩ | ⟨hx, hy⟩
    · have hxy' : ‖x‖ = ‖y‖ := congrArg NNReal.toReal hxy
      rcases (hqq _ _).1 h with h | h
      · left
        rw [← hpolar x, ← hpolar y, hxy', h]
      · right
        calc x = ‖y‖ • ((-n y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
              EuclideanSpace ℝ (Fin 3)) := by rw [← h, ← hxy', hpolar]
          _ = -(‖y‖ • (n y : EuclideanSpace ℝ (Fin 3))) := smul_neg _ _
          _ = -y := by rw [hpolar]
    · exact Or.inl ((nnnorm_eq_zero.1 hx).trans (nnnorm_eq_zero.1 hy).symm)
  · rintro (rfl | rfl)
    · rfl
    · have hy : -y = ((‖y‖₊ : ℝ≥0) : ℝ) • ((-n y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
          EuclideanSpace ℝ (Fin 3)) := by
        rw [coe_nnnorm]
        exact ((congrArg Neg.neg (hpolar y)).symm.trans (smul_neg _ _).symm)
      rw [hy, hc]
      exact congrArg (OpenCone.mk ‖y‖₊) ((hqq _ _).2 (Or.inr rfl))

variable {X : Type*} [TopologicalSpace X]

/-- **Small open cones.**  Let `f` be continuous and open on a ball about zero in `ℝ³`, and let it
identify exactly the opposite points of the ball.  Then every neighbourhood of `f 0` contains an
open neighbourhood that is homeomorphic to the open cone on any given projective plane, with `f 0`
at the apex. -/
theorem exists_isOpen_homeomorph_openCone (hP : Surface.IsProjectivePlane P)
    {f : EuclideanSpace ℝ (Fin 3) → X} {r : ℝ} (hr : 0 < r) (hf : ContinuousOn f (ball 0 r))
    (ho : ∀ U ⊆ ball 0 r, IsOpen U → IsOpen (f '' U))
    (h : ∀ x ∈ ball 0 r, ∀ y ∈ ball 0 r, f x = f y ↔ x = y ∨ x = -y) {N : Set X}
    (hN : N ∈ 𝓝 (f 0)) :
    ∃ V ⊆ N, IsOpen V ∧ ∃ (h0 : f 0 ∈ V) (e : V ≃ₜ OpenCone P), e ⟨f 0, h0⟩ = OpenCone.apex := by
  obtain ⟨c, hc, hcc, hc0⟩ := exists_isOpenQuotientMap_openCone hP
  obtain ⟨δ, hδ, hδN⟩ := Metric.mem_nhds_iff.1
    ((hf.continuousAt (ball_mem_nhds 0 hr)).preimage_mem_nhds hN)
  set ε := min δ r
  have hε : 0 < ε := lt_min hδ hr
  have hεr : ball (0 : EuclideanSpace ℝ (Fin 3)) ε ⊆ ball 0 r := ball_subset_ball (min_le_right _ _)
  -- an odd homeomorphism from space onto a ball
  let s : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x =>
    ε • (Homeomorph.unitBall x : EuclideanSpace ℝ (Fin 3))
  have hs : IsOpenEmbedding s := (Homeomorph.smulOfNeZero ε hε.ne').isOpenEmbedding.comp
    (isOpen_ball.isOpenEmbedding_subtypeVal.comp Homeomorph.unitBall.isOpenEmbedding)
  have hsneg : ∀ x, s (-x) = -s x := fun x => by
    simp [s, Homeomorph.unitBall_apply_coe, OpenPartialHomeomorph.univUnitBall_apply]
  have hs0 : s 0 = 0 := by simp [s]
  have hrange : range s = ball 0 ε := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hε.le]
      exact mul_lt_of_lt_one_right hε (mem_ball_zero_iff.1 (Homeomorph.unitBall x).2)
    · intro hy
      refine ⟨Homeomorph.unitBall.symm ⟨ε⁻¹ • y, ?_⟩, ?_⟩
      · rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hε.le, inv_mul_lt_iff₀ hε,
          mul_one]
        exact mem_ball_zero_iff.1 hy
      · simp [s, smul_smul, mul_inv_cancel₀ hε.ne']
  have hmem : ∀ x, s x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) ε := fun x =>
    hrange ▸ mem_range_self x
  let g : EuclideanSpace ℝ (Fin 3) → f '' ball 0 ε := fun x => ⟨f (s x), _, hmem x, rfl⟩
  have hg : IsOpenQuotientMap g := by
    refine ⟨?_, (hf.comp_continuous hs.continuous fun x => hεr (hmem x)).subtype_mk _,
      fun W hW => ?_⟩
    · rintro ⟨_, y, hy, rfl⟩
      obtain ⟨x, rfl⟩ : y ∈ range s := hrange ▸ hy
      exact ⟨x, rfl⟩
    · have hsub : s '' W ⊆ ball 0 r := image_subset_iff.2 fun x _ => hεr (hmem x)
      convert (ho _ hsub (hs.isOpenMap W hW)).preimage continuous_subtype_val using 1
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, he⟩
        exact ⟨x, hx, Subtype.ext he⟩
  obtain ⟨e, he⟩ := exists_homeomorph_of_isQuotientMap hg.isQuotientMap hc.isQuotientMap
    fun x y => by
      rw [hcc, Subtype.ext_iff, h _ (hεr (hmem x)) _ (hεr (hmem y)), ← hsneg, hs.injective.eq_iff,
        hs.injective.eq_iff]
  have h0 : f 0 ∈ f '' ball 0 ε := ⟨0, mem_ball_self hε, rfl⟩
  refine ⟨f '' ball 0 ε, image_subset_iff.2 ((ball_subset_ball (min_le_left _ _)).trans hδN),
    ho _ hεr isOpen_ball, h0, e, ?_⟩
  rw [← hc0, ← he]
  exact congrArg e (Subtype.ext (congrArg f hs0.symm))

/-- **An apex is not a manifold point.**  If the point `p` has an open neighbourhood homeomorphic
to the open cone on a projective plane, with `p` at the apex, then `p` lies in the domain of no
chart with values in the closed half-space of dimension at least three. -/
theorem notMem_source_of_homeomorph_openCone (hP : Surface.IsProjectivePlane P) {V : Set X}
    (hV : IsOpen V) (e : V ≃ₜ OpenCone P) {p : V} (hp : e p = OpenCone.apex) {n : ℕ} [NeZero n]
    (hn : 2 < n) (Φ : OpenPartialHomeomorph X (EuclideanHalfSpace n)) : (p : X) ∉ Φ.source := by
  obtain ⟨c, hc, hcc, hc0⟩ := exists_isOpenQuotientMap_openCone hP
  rw [← e.symm_apply_apply p, hp, ← hc0]
  refine notMem_source_of_eq_iff (f := fun x => (e.symm (c x) : X)) ?_
    (continuous_subtype_val.comp (e.symm.continuous.comp hc.continuous))
    (hV.isOpenMap_subtype_val.comp (e.symm.isOpenMap.comp hc.isOpenMap)) (fun x y => ?_) hn Φ
  · rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
    simp
  · rw [← Subtype.ext_iff, e.symm.injective.eq_iff, hcc]

end ComparisonTheorems.IdealTriangulation
