/-
The degree of a twist along the components of a link in space.
-/
import Canon.Bridge.Proofs.CGP.Torsion.Phase.HasDegree
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CollarFields
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TurnedFieldCrossing
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.SmallChains

/-!
# The degree of a twist

A field which runs along the components of a link in their tubes is twisted there by turning it
over through the radial vectors.  On a two-chain with boundary off the tubes the classes of the
twisted field and of the field differ by a cycle whose degree is minus the sum of the linking
numbers of the boundary with the components.

## Main results

* `Canon.FieldDegree.exists_hasDegree_twist`
-/

noncomputable section

open Set Filter Topology
open scoped Real ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Subtracting multiples of the first vector from the other two and scaling it scales the triple
product. -/
private theorem tripleProduct_smul_shear (c r s : ℝ) (x a b : E3) :
    tripleProduct (c • x) (a - r • x) (b - s • x) = c * tripleProduct x a b := by
  simp [tripleProduct, Matrix.det_fin_three]
  ring

namespace Link.IsOpenTubeFamily

variable {L : Link} {τ : Fin L.numComponents → ℝ × ℂ → E3}

/-- At the core the radial vector of a tube has as derivative the projection along the tangent. -/
private theorem exists_hasFDerivAt_radial (hτ : L.IsOpenTubeFamily τ) (j : Fin L.numComponents)
    (t : ℝ) {w : E3 → E3} (hw : ∀ p, w (τ j p) = fderiv ℝ (τ j) p (0, p.2)) :
    ∃ (D : E3 →L[ℝ] E3) (φ : E3 → ℝ), HasFDerivAt w D (L.curve j t) ∧
      ∀ a, D a = a - φ a • deriv (L.curve j) t := by
  let T := (LinearEquiv.ofBijective (fderiv ℝ (τ j) (t, 0)).toLinearMap
    (hτ.deriv_bijective j (t, 0))).toContinuousLinearEquiv
  have hT : HasStrictFDerivAt (τ j) (T : ℝ × ℂ →L[ℝ] E3) (t, 0) :=
    ((hτ.smooth j).contDiffAt.hasStrictFDerivAt (by simp)).congr_fderiv
      (ContinuousLinearMap.ext fun _ => rfl)
  let P : ℝ × ℂ →L[ℝ] ℝ × ℂ := (0 : ℝ × ℂ →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℂ)
  have hwT : HasFDerivAt (fun p => fderiv ℝ (τ j) p (0, p.2))
      ((T : ℝ × ℂ →L[ℝ] E3).comp P) (t, 0) := by
    have h1 : HasFDerivAt (fderiv ℝ (τ j)) (fderiv ℝ (fderiv ℝ (τ j)) (t, 0)) (t, 0) :=
      (((hτ.smooth j).fderiv_right (m := 1) (show ((1 : ℕ∞) : WithTop ℕ∞) + 1 ≤ ∞ by
        exact_mod_cast (le_top : ((1 : ℕ∞) + 1) ≤ ⊤))).differentiable
        (by simp) _).hasFDerivAt
    refine (h1.clm_apply ((hasFDerivAt_const (0 : ℝ) (t, (0 : ℂ))).prodMk
      hasFDerivAt_snd)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun q => ?_
    simp [P, T, LinearEquiv.toContinuousLinearEquiv, LinearEquiv.ofBijective_apply,
      Prod.mk_zero_zero]
  refine ⟨((T : ℝ × ℂ →L[ℝ] E3).comp P).comp (T.symm : E3 →L[ℝ] ℝ × ℂ),
    fun a => (T.symm a).1, ?_, fun a => ?_⟩
  · rw [← hτ.core j t]
    refine HasFDerivAt.congr_of_eventuallyEq
      (HasFDerivAt.comp (g := fun p => fderiv ℝ (τ j) p (0, p.2)) (τ j (t, 0))
        (by rw [hT.localInverse_apply_image]; exact hwT) hT.to_localInverse.hasFDerivAt) ?_
    filter_upwards [hT.eventually_right_inverse] with y hy
    rw [Function.comp_apply, ← hw, hy]
  · have hcore : deriv (L.curve j) t = T (1, 0) := by
      have := hT.hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℂ)))
      refine Eq.trans ?_ this.deriv
      exact congrArg (fun f => deriv f t) (funext fun t => (hτ.core j t).symm)
    rw [hcore]
    show T (P (T.symm a)) = a - (T.symm a).1 • T (1, 0)
    conv_rhs => arg 1; rw [← T.apply_symm_apply a]
    rw [← map_smul, ← map_sub]
    exact congrArg T (Prod.ext (by simp [P]) (by simp [P]))

end Link.IsOpenTubeFamily

namespace FieldDegree

/-- **The degree of a twist along a link.**  A field along the components in their tubes, turned
there over through the radial vectors, differs from the field on a suitable two-chain with a
given boundary off the tubes by a cycle of degree minus the linking of the boundary with the
components. -/
theorem exists_hasDegree_twist (C : Link) {tau : Fin C.numComponents → ℝ × ℂ → E3}
    (htau : C.IsOpenTubeFamily tau) {R : Set E3} {f f' : E3 → E3} (hf : ContinuousOn f R)
    (hf' : ContinuousOn f' R) (hne : ∀ x ∈ R, f x ≠ 0) (hne' : ∀ x ∈ R, f' x ≠ 0)
    (hin : ∀ j t z, ‖z‖ < 1 → tau j (t, z) ∈ R) {c : ℝ} (hc : 0 < c)
    (hlong : ∀ j t z, ‖z‖ < 1 → f (tau j (t, z)) = fderiv ℝ (tau j) (t, z) (c, 0))
    (hturn : ∀ j t z, ‖z‖ < 1 → f' (tau j (t, z)) =
      Real.cos (π * max 0 (min 1 (3 - 4 * ‖z‖))) • f (tau j (t, z)) +
        Real.sin (π * max 0 (min 1 (3 - 4 * ‖z‖))) • fderiv ℝ (tau j) (t, z) (0, z))
    (hoff : ∀ x ∈ R, (∀ j t z, ‖z‖ ≤ 3 / 4 → x ≠ tau j (t, z)) → f' x = f x)
    {zc : singularChains E3 1} (y : singularChains C.complement 1)
    (hy : pushChain (subtypeInclusion C.complement) 1 y = zc)
    (hzc : zc ∈ chainsWithin
      (R \ ⋃ j, tau j '' (univ ×ˢ Metric.closedBall (0 : ℂ) (3 / 4))) 1)
    {S₀ : singularChains E3 2} (hS₀ : S₀ ∈ chainsWithin R 2)
    (hS₀b : singularBoundary E3 1 S₀ = zc) :
    ∃ S ∈ chainsWithin R 2, singularBoundary E3 1 S = zc ∧
      HasDegree (degreeClass (fieldPush f' 2 S) - degreeClass (fieldPush f 2 S))
        (-∑ j, evalChain (C.linkingCocycle j) (pushChain C.complementMap 1 y)) := by
  -- the open unit tubes and the closed tubes of radius three quarters
  set A : Set E3 := {x | ∃ j p, ‖p.2‖ < 1 ∧ tau j p = x} with hA
  set T : Set E3 := ⋃ j, tau j '' (univ ×ˢ Metric.closedBall (0 : ℂ) (3 / 4)) with hT
  have hAR : A ⊆ R := by
    rintro _ ⟨j, p, hp, rfl⟩
    exact hin j p.1 p.2 hp
  have hAo : IsOpen A := isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨j, p, hp, rfl⟩
    rw [← htau.map_nhds_eq j p, mem_map]
    filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds hp] with q hq
    exact ⟨j, q, hq, rfl⟩
  have hTA : T ⊆ A := fun x hx => by
    obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hx
    exact ⟨j, p, lt_of_le_of_lt (mem_closedBall_zero_iff.1 hp.2) (by norm_num), rfl⟩
  have hTc : IsClosed T := by
    rw [show T = ⋃ j, tau j '' (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) (3 / 4)) from ?_]
    · exact isClosed_iUnion_of_finite fun j => ((isCompact_Icc.prod
        (isCompact_closedBall _ _)).image (htau.smooth j).continuous).isClosed
    refine subset_antisymm (iUnion_mono fun j => ?_)
      (iUnion_mono fun j => image_mono (prod_mono (subset_univ _) subset_rfl))
    rintro _ ⟨⟨t, z⟩, ⟨-, hz⟩, rfl⟩
    refine ⟨(Int.fract t, z), ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, hz⟩, ?_⟩
    have hP : Function.Periodic (fun s => tau j (s, z)) 1 := fun s => htau.periodic j s z
    simpa [Int.self_sub_floor] using hP.sub_int_mul_eq ⌊t⌋ (x := t)
  have hCT : C.image ⊆ T := fun x hx => by
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨j, (t, 0), ⟨trivial, Metric.mem_closedBall_self (by norm_num)⟩,
      htau.core j t⟩
  have hnT : ∀ x, x ∉ T → ∀ j t z, ‖z‖ ≤ 3 / 4 → x ≠ tau j (t, z) := fun x hx j t z hz e =>
    hx (mem_iUnion.2 ⟨j, (t, z), ⟨trivial, mem_closedBall_zero_iff.2 hz⟩, e.symm⟩)
  -- the spanning chain cut along the two
  obtain ⟨S, hS, hSb, a, ha, b, hb, rfl⟩ : ∃ S ∈ chainsWithin R 2,
      singularBoundary E3 1 S = zc ∧
        ∃ a ∈ chainsWithin A 2, ∃ b ∈ chainsWithin (R \ T) 2, a + b = S := by
    set U : Bool → Set R := fun i => cond i (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' Tᶜ)
    set u := chainRestriction R 2 S₀
    have hu : pushChain (subtypeInclusion R) 1 (singularBoundary R 1 u) = zc := by
      rw [pushChain_singularBoundary, pushChain_chainRestriction hS₀, hS₀b]
    have hz : singularBoundary R 1 u ∈ smallChains U 1 := by
      refine chainsWithin_le_smallChains U false ?_
      have := chainRestriction_mem_preimage (U := R)
        (chainsWithin_mono (B := Tᶜ) (fun x hx => hx.2) hzc)
      rw [← hu, chainRestriction_pushChain] at this
      exact this
    obtain ⟨w, hw, hwz⟩ := exists_smallChains_boundary_eq (U := U)
      (by rintro (_ | _)
          · exact hTc.isOpen_compl.preimage continuous_subtype_val
          · exact hAo.preimage continuous_subtype_val)
      (fun x => (em ((x : E3) ∈ T)).elim (fun hx => ⟨true, hTA hx⟩) fun hx => ⟨false, hx⟩) hz
      (c := u) rfl
    obtain ⟨a, ha, b, hb, rfl⟩ :=
      mem_smallChains_pair (A := (Subtype.val ⁻¹' A : Set R)) (B := Subtype.val ⁻¹' Tᶜ) hw
    refine ⟨pushChain (subtypeInclusion R) 2 (a + b), ?_, ?_, pushChain (subtypeInclusion R) 2 a,
      ?_, pushChain (subtypeInclusion R) 2 b, ?_, ?_⟩
    · exact pushChain_mem (subtypeInclusion R) (fun x => x.2) _
    · rw [← pushChain_singularBoundary, hwz, hu]
    · exact pushChain_mem_chainsWithin (subtypeInclusion R)
        (A := (Subtype.val ⁻¹' A : Set R)) (fun x hx => hx) ha
    · exact pushChain_mem_chainsWithin (subtypeInclusion R)
        (A := (Subtype.val ⁻¹' Tᶜ : Set R)) (B := R \ T) (fun x hx => ⟨x.2, hx⟩) hb
    · rw [map_add]
  refine ⟨_, hS, hSb, ?_⟩
  have hoff' : EqOn f' f (R \ T) := fun x hx => hoff x hx.1 (hnT x hx.2)
  -- the turn in the tubes
  set w := Link.tubeExtend tau (fun j p => fderiv ℝ (tau j) p (0, p.2)) (0 : E3)
  set rho := Link.tubeExtend tau (fun _ p => max 0 (min 1 (3 - 4 * ‖p.2‖))) (0 : ℝ)
  have hper : ∀ j t z, fderiv ℝ (tau j) (t + 1, z) (0, z) = fderiv ℝ (tau j) (t, z) (0, z) :=
    fun j t z => by rw [htau.fderiv_add_one]
  have hw : ∀ j p, w (tau j p) = fderiv ℝ (tau j) p (0, p.2) := fun j p =>
    htau.tubeExtend_apply hper j p
  have hrho : ∀ j p, rho (tau j p) = max 0 (min 1 (3 - 4 * ‖p.2‖)) := fun j p =>
    htau.tubeExtend_apply (fun _ _ _ => rfl) j p
  have hh : IsTurn A C.image f w rho :=
    { continuousOn_left := hf.mono hAR
      continuousOn_right := by
        rintro _ ⟨j, p, -, rfl⟩
        exact (htau.continuousAt_tubeExtend hper
          (((htau.smooth j).continuous_fderiv (by simp)).clm_apply
            (by fun_prop)).continuousAt).continuousWithinAt
      continuousOn_weight := by
        rintro _ ⟨j, p, -, rfl⟩
        exact (htau.continuousAt_tubeExtend (fun _ _ _ => rfl)
          (Continuous.continuousAt (by fun_prop))).continuousWithinAt
      ne_zero := fun x hx => hne x (hAR hx)
      independent := by
        rintro _ ⟨j, p, hp, rfl⟩ hpC
        rw [show f (tau j p) = fderiv ℝ (tau j) p (c, 0) from hlong j p.1 p.2 hp, hw,
          LinearIndependent.pair_iff]
        intro r s hrs
        rw [← map_smul, ← map_smul, ← map_add] at hrs
        have h0 := (htau.deriv_bijective j p).1 (hrs.trans (map_zero _).symm)
        simp [Prod.ext_iff, hc.ne'] at h0
        exact ⟨h0.1, h0.2.resolve_right fun hz => hpC (mem_iUnion.2
          ⟨j, p.1, by rw [← htau.core]; exact congrArg (tau j) (Prod.ext rfl hz.symm)⟩)⟩
      weight_eq_one := by
        intro x hx
        obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hx
        rw [← htau.core j t, EventuallyEq, ← htau.map_nhds_eq j (t, 0), eventually_map]
        filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds
          (show ‖((t, (0 : ℂ)) : ℝ × ℂ).2‖ < 1 / 2 by norm_num)] with q (hq : ‖q.2‖ < 1 / 2)
        rw [hrho, min_eq_left (by linarith), max_eq_right zero_le_one] }
  have hturned : EqOn f' (turnedField f w rho) A := by
    rintro _ ⟨j, p, hp, rfl⟩
    rw [turnedField, hrho, hw]
    exact hturn j p.1 p.2 hp
  have hrho0 : ∀ x ∈ A \ T, rho x = 0 := by
    rintro _ ⟨⟨j, p, hp, rfl⟩, hxT⟩
    have h34 : 3 / 4 < ‖p.2‖ := not_le.1 fun h => hnT _ hxT j p.1 p.2 h rfl
    rw [hrho, min_eq_right (by linarith), max_eq_left (by linarith)]
  -- the boundary of the part in the tubes
  have hab : singularBoundary E3 1 a = zc - singularBoundary E3 1 b := by
    rw [← hSb, map_add, add_sub_cancel_right]
  have haK : singularBoundary E3 1 a ∈ chainsWithin (A \ T) 1 := by
    refine chainsWithin_mono (A := A ∩ Tᶜ) (fun x hx => hx) (mem_chainsWithin_inter
      (singularBoundary_mem_chainsWithin ha) ?_)
    rw [hab]
    exact sub_mem (chainsWithin_mono (fun x hx => hx.2) hzc)
      (singularBoundary_mem_chainsWithin (chainsWithin_mono (fun x hx => hx.2) hb))
  set a' := chainRestriction A 2 a
  have ha' : pushChain (subtypeInclusion A) 2 a' = a := pushChain_chainRestriction ha
  have hmain := hh.sphereDegree_fieldPush_sub_turned hrho0
    (disjoint_left.2 fun x hx hxC => hx.2 (hCT hxC)) (S := a')
    (by rw [pushChain_singularBoundary, ha']; exact haK)
  rw [ha', ← fieldPush_congr hturned ha] at hmain
  -- the linking of that boundary
  have hb' : b ∈ chainsWithin C.complement 2 :=
    chainsWithin_mono (B := C.complement) (fun x (hx : x ∈ R \ T) h => hx.2 (hCT h)) hb
  set b' := chainRestriction C.complement 2 b
  have hlk : hh.degree a' =
      -∑ j, evalChain (C.linkingCocycle j) (pushChain C.complementMap 1 y) := by
    rw [hh.degree_eq_neg_sum_linkingCocycle hAo (hCT.trans hTA)
      (fun j t => by rw [← htau.core j t, hw]; exact map_zero _) ?_ a'
      (y := y - singularBoundary _ 1 b')
      (by rw [map_sub, pushChain_singularBoundary, pushChain_singularBoundary,
        pushChain_chainRestriction hb', ha', hy, hab])]
    · refine congrArg Neg.neg (Finset.sum_congr rfl fun j _ => ?_)
      rw [map_sub, map_sub, pushChain_singularBoundary, C.evalChain_linkingCocycle_boundary,
        sub_zero]
    intro j t
    obtain ⟨D, φ, hD, hDa⟩ := htau.exists_hasFDerivAt_radial j t (hw j)
    refine ⟨D, hD, fun u v huv => ?_⟩
    have hft : f (C.curve j t) = c • deriv (C.curve j) t := by
      have := ((htau.smooth j).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℂ)))
      rw [show deriv (C.curve j) t = fderiv ℝ (tau j) (t, 0) (1, 0) from
          (congrArg (fun g => deriv g t) (funext fun s => (htau.core j s).symm)).trans this.deriv,
        ← htau.core j t, hlong j t 0 (by simp), ← map_smul]
      simp
    rw [hft, hDa, hDa, tripleProduct_smul_shear]
    exact mul_pos hc huv
  -- the class
  have h1 : fieldPush f 2 a - fieldPush f' 2 a ∈ chainsWithin ({0}ᶜ : Set E3) 2 :=
    sub_mem (fieldPush_mem hf (fun x hx => hne x hx) (chainsWithin_mono hAR ha))
      (fieldPush_mem hf' (fun x hx => hne' x hx) (chainsWithin_mono hAR ha))
  have h2 : singularBoundary E3 1 (fieldPush f 2 a - fieldPush f' 2 a) = 0 := by
    rw [map_sub, singularBoundary_fieldPush hf (chainsWithin_mono hAR ha),
      singularBoundary_fieldPush hf' (chainsWithin_mono hAR ha),
      fieldPush_congr hoff' (chainsWithin_mono (B := R \ T)
        (fun x (hx : x ∈ A \ T) => ⟨hAR hx.1, hx.2⟩) haK), sub_self]
  have hd : HasDegree (degreeClass (fieldPush f 2 a - fieldPush f' 2 a)) (-hh.degree a') :=
    ⟨_, h1, h2, hmain, rfl⟩
  rw [← hlk, ← neg_neg (hh.degree a')]
  convert hd.neg using 1
  rw [map_add, map_add, fieldPush_congr hoff' hb, degreeClass, ← QuotientAddGroup.mk_sub,
    ← QuotientAddGroup.mk_neg, neg_sub, add_sub_add_right_eq_sub]

end FieldDegree

end Canon
