/-
The exterior of the box read as a star in space, and shrunk.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.SphereBox
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.FiniteTypeFoundations.Topology.RelativeKirby.ShrinkSupport
import Canon.Other.Proofs.Lemmas.Manifold.DomainComplement
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The exterior of the box

Seen from a point of the open box the exterior of the box is a compact star about the point at
infinity.  So a diffeomorphism of the sphere that takes that point to infinity reads the exterior
as a compact star of space, and a star is shrunk into any ball about its centre by a diffeomorphism
supported near it.

## Main results

* `FiniteTypeFoundations.RelativeKirby.exists_diffeomorph_shrink`
* `FiniteTypeFoundations.RelativeKirby.exists_anchor`
-/

open Set Filter Topology Metric Function
open Canon (SphereThree toSphereThree ofSphereThree)
open Canon.Tie (inversion farPoint)
open scoped Manifold ContDiff NNReal RealInnerProductSpace

noncomputable section

namespace FiniteTypeFoundations.RelativeKirby

/-- Three-space. -/
private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- **A compact star is shrunk into a ball about its centre** by a diffeomorphism supported near
it. -/
theorem exists_diffeomorph_shrink {S U : Set E} (hS : IsCompact S) (hU : IsOpen U) (hSU : S ⊆ U)
    (hstar : ∀ x ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, t • x ∈ S) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (h : E ≃ₘ⟮𝓡 3, 𝓡 3⟯ E) (C : Set E), IsCompact C ∧ C ⊆ U ∧ (∀ x ∉ C, h x = x) ∧
      MapsTo h S (ball 0 δ) := by
  obtain ⟨C, hC, hSC, hCU⟩ := exists_compact_between hS hU hSU
  obtain ⟨β, h0, h1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, E) (n := (⊤ : ℕ∞))
    (isOpen_interior (s := C)).isClosed_compl hS.isClosed
    (disjoint_left.2 fun x hx hx' => hx (hSC hx'))
  have hout : ∀ x ∉ C, β x • x = 0 := fun x hx => by
    rw [show β x = 0 from h0 fun h => hx (interior_subset h), zero_smul]
  have hsm : ContDiff ℝ ∞ fun p : ℝ × E => -(p.1 • (β p.2 • p.2)) :=
    (contDiff_fst.smul ((β.contMDiff.contDiff.comp contDiff_snd).smul contDiff_snd)).neg
  obtain ⟨σ, hσ, hL⟩ := SmoothPerturbation.exists_forall_lipschitzWith hsm hC
    (fun u x hx => by simp [hout x hx]) (u₀ := 0) (by simp) (c := 1 / 2) (by norm_num)
  obtain ⟨u, hu0, hu1, huσ⟩ : ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧ |u - 0| < σ :=
    ⟨min 1 (σ / 2), lt_min one_pos (half_pos hσ), min_le_left _ _, by
      rw [sub_zero, abs_of_pos (lt_min one_pos (half_pos hσ))]
      exact (min_le_right _ _).trans_lt (half_lt_self hσ)⟩
  let D := SmoothPerturbation.diffeomorph (fun x => -(u • (β x • x))) (hL u huσ)
    (by rw [one_div]; exact inv_lt_one_of_one_lt₀ one_lt_two)
    (hsm.comp (contDiff_const.prodMk contDiff_id))
  have hD : ∀ x ∈ S, D x = (1 - u) • x := fun x hx => by
    show x + -(u • (β x • x)) = _
    rw [show β x = 1 from h1 hx, one_smul, ← sub_eq_add_neg, sub_smul, one_smul]
  have hiter : ∀ n : ℕ, ∃ h : E ≃ₘ⟮𝓡 3, 𝓡 3⟯ E, (∀ x ∉ C, h x = x) ∧
      ∀ x ∈ S, h x = (1 - u) ^ n • x := by
    intro n
    induction n with
    | zero => exact ⟨Diffeomorph.refl (𝓡 3) E ∞, fun _ _ => rfl, fun x _ => by simp⟩
    | succ n ih =>
      obtain ⟨h, hfix, hh⟩ := ih
      refine ⟨h.trans D, fun x hx => ?_, fun x hx => ?_⟩
      · show D (h x) = x
        rw [hfix x hx]
        show x + -(u • (β x • x)) = x
        rw [hout x hx, smul_zero, neg_zero, add_zero]
      · show D (h x) = _
        rw [hh x hx, hD _ (hstar x hx _ ⟨pow_nonneg (sub_nonneg.2 hu1) n,
          pow_le_one₀ (sub_nonneg.2 hu1) (by linarith)⟩), smul_smul, pow_succ']
  obtain ⟨R, hR0, hR⟩ := hS.isBounded.subset_closedBall_lt 0 0
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (x := δ / R) (div_pos hδ hR0)
    (show 1 - u < 1 by linarith)
  obtain ⟨h, hfix, hh⟩ := hiter n
  refine ⟨h, C, hC, hCU, hfix, fun x hx => ?_⟩
  have hxR := mem_closedBall_zero_iff.1 (hR hx)
  rw [mem_ball_zero_iff, hh x hx, norm_smul, norm_pow,
    Real.norm_of_nonneg (sub_nonneg.2 hu1)]
  calc (1 - u) ^ n * ‖x‖ ≤ (1 - u) ^ n * R :=
        mul_le_mul_of_nonneg_left hxR (pow_nonneg (sub_nonneg.2 hu1) n)
    _ < δ / R * R := mul_lt_mul_of_pos_right hn hR0
    _ = δ := div_mul_cancel₀ _ hR0.ne'

/-- The sphere seen from the point `c` of space: the origin is the point at infinity, and every
other point is its inversion moved by `c`. -/
def seenFrom (c x : E) : SphereThree :=
  open Classical in if x = 0 then SphereThree.northPole else toSphereThree (c + inversion x)

/-- It is a local diffeomorphism. -/
theorem isLocalDiffeomorph_seenFrom (c : E) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (seenFrom c) := by
  intro p
  by_cases hp : p = 0
  · subst hp
    let d : E → ℝ := fun x => 1 + 2 * ⟪Canon.GenusSum.reflectX c, x⟫ + ‖c‖ ^ 2 * ‖x‖ ^ 2
    let N : E → E := fun x => x + ‖x‖ ^ 2 • Canon.GenusSum.reflectX c
    have hdc : ContDiff ℝ ∞ d :=
      (contDiff_const.add (contDiff_const.mul (contDiff_const.inner ℝ contDiff_id))).add
        (contDiff_const.mul (contDiff_norm_sq ℝ))
    have hU : IsOpen {x : E | d x ≠ 0} := isOpen_ne_fun hdc.continuous continuous_const
    have h0 : (0 : E) ∈ {x : E | d x ≠ 0} := by simp [d]
    have hsm : ContDiffOn ℝ ∞ (fun x => (d x)⁻¹ • N x) {x : E | d x ≠ 0} :=
      (hdc.contDiffOn.inv fun x hx => hx).smul
        ((contDiff_id.add ((contDiff_norm_sq ℝ).smul contDiff_const)).contDiffOn)
    have hN : HasFDerivAt N (ContinuousLinearMap.id ℝ E) 0 := by
      have h := (hasFDerivAt_id (𝕜 := ℝ) (0 : E)).add
        ((hasStrictFDerivAt_norm_sq (0 : E)).hasFDerivAt.smul_const (Canon.GenusSum.reflectX c))
      exact h.congr_fderiv (by ext v; simp)
    have hd : HasFDerivAt (fun x => (d x)⁻¹) (fderiv ℝ (fun x => (d x)⁻¹) 0) (0 : E) :=
      ((hdc.differentiable (by simp) 0).inv h0).hasFDerivAt
    have hT : HasFDerivAt (fun x => (d x)⁻¹ • N x) (ContinuousLinearMap.id ℝ E) 0 :=
      (hd.smul hN).congr_fderiv (by ext v; simp [d, N])
    have hloc := Canon.isLocalDiffeomorphAt_of_bijective_mfderiv hU hsm.contMDiffOn h0
      (by rw [mfderiv_eq_fderiv, hT.fderiv]; exact bijective_id)
    refine (hloc.comp (hg := Canon.Tie.isLocalDiffeomorph_farPoint _)).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds h0] with x hx
    show seenFrom c x = farPoint _
    by_cases hx0 : x = 0
    · subst hx0
      simp [seenFrom, N, Canon.Tie.farPoint_zero]
    rw [seenFrom, if_neg hx0]
    have hn : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hx0)
    have hR : ∀ v : E, Canon.GenusSum.reflectX v = !₂[-v 0, v 1, v 2] :=
      Canon.GenusSum.reflectX_apply
    have hsq : ‖c + inversion x‖ ^ 2 = d x / ‖x‖ ^ 2 := by
      rw [inversion, norm_add_sq_real, real_inner_smul_right, norm_smul, Canon.Tie.norm_reflect,
        mul_pow, norm_inv, norm_pow, norm_norm]
      simp only [d, hR, PiLp.inner_apply, Fin.sum_univ_three]
      simp
      field_simp
      ring
    have hinv : inversion (c + inversion x) = (d x)⁻¹ • N x := by
      rw [inversion, hsq]
      ext j
      fin_cases j <;> simp [N, hR, inversion, smul_eq_mul] <;> field_simp <;> ring
    have hne : (d x)⁻¹ • N x ≠ 0 := by
      rw [← hinv]
      intro e
      have e' := congrArg inversion e
      rw [Canon.Tie.inversion_inversion] at e'
      have hz : c + inversion x = 0 := by simpa [inversion] using e'
      rw [hz, norm_zero] at hsq
      exact hx (by simpa [hn] using hsq.symm)
    rw [← Canon.Tie.toSphereThree_inversion hne, ← hinv, Canon.Tie.inversion_inversion]
  · have h1 := (Canon.Tie.isLocalDiffeomorphAt_inversion hp).comp
      (hg := ({ toEquiv := Equiv.addLeft c
                contMDiff_toFun := (contDiff_const.add contDiff_id).contMDiff
                contMDiff_invFun := (contDiff_const.add contDiff_id).contMDiff } :
              E ≃ₘ⟮𝓡 3, 𝓡 3⟯ E).isLocalDiffeomorph (inversion p))
    refine (h1.comp (hg := Canon.CircleSurgery.isLocalDiffeomorphAt_toSphereThree _))
      |>.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hp] with x hx
    exact if_neg hx

/-- **The exterior of the box is a star in a chart of space.** A diffeomorphism of the sphere
that places the exterior of the box in space reads it as the image of a compact star. -/
theorem exists_anchor {w h : ℝ} (A : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree)
    (hfin : ∀ q ∈ boxExterior w h, A q ≠ SphereThree.northPole) :
    ∃ (a : E ≃ₘ⟮𝓡 3, 𝓡 3⟯ E) (S : Set E), IsCompact S ∧
      (∀ x ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, t • x ∈ S) ∧
      a '' S = {y | toSphereThree y ∈ A '' boxExterior w h} := by
  obtain ⟨p₀, hp₀, hA⟩ : A.symm SphereThree.northPole ∈ boxSphere '' TangleB.openBox w h := by
    by_contra hn
    exact hfin _ hn (A.apply_symm_apply _)
  set c := spaceEquiv p₀ with hc
  have hpole : A (toSphereThree c) = SphereThree.northPole :=
    (congrArg A hA).trans (A.apply_symm_apply _)
  have hnot : ∀ x, seenFrom c x ≠ toSphereThree c := fun x e => by
    by_cases hx : x = 0
    · rw [seenFrom, if_pos hx] at e
      exact Canon.toSphereThree_ne_northPole c e.symm
    · rw [seenFrom, if_neg hx] at e
      exact Canon.Tie.inversion_ne_zero hx (by simpa using Canon.toSphereThree_injective e)
  have hne : ∀ x, A (seenFrom c x) ≠ SphereThree.northPole := fun x e =>
    hnot x (A.injective (e.trans hpole.symm))
  have hsurj : ∀ q ≠ toSphereThree c, ∃ x, seenFrom c x = q := fun q hq => by
    by_cases hqN : q = SphereThree.northPole
    · exact ⟨0, by rw [seenFrom, if_pos rfl, hqN]⟩
    have hy : ofSphereThree q - c ≠ 0 := sub_ne_zero.2 fun e => hq (by
      rw [← e, Canon.toSphereThree_ofSphereThree hqN])
    exact ⟨inversion (ofSphereThree q - c), by
      rw [seenFrom, if_neg (Canon.Tie.inversion_ne_zero hy), Canon.Tie.inversion_inversion,
        add_sub_cancel, Canon.toSphereThree_ofSphereThree hqN]⟩
  have hinj : Injective (seenFrom c) := fun x y e => by
    by_cases hx : x = 0 <;> by_cases hy : y = 0
    · rw [hx, hy]
    · rw [seenFrom, seenFrom, if_pos hx, if_neg hy] at e
      exact absurd e.symm (Canon.toSphereThree_ne_northPole _)
    · rw [seenFrom, seenFrom, if_neg hx, if_pos hy] at e
      exact absurd e (Canon.toSphereThree_ne_northPole _)
    · rw [seenFrom, seenFrom, if_neg hx, if_neg hy] at e
      simpa [Canon.Tie.inversion_inversion] using
        congrArg inversion (add_left_cancel (Canon.toSphereThree_injective e))
  have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ fun x => ofSphereThree (A (seenFrom c x)) :=
    fun x => ((isLocalDiffeomorph_seenFrom c x).comp (hg := A.isLocalDiffeomorph _)).comp
      (hg := (Canon.isLocalDiffeomorphAt_ofSphereThree (hne x)).1)
  let a := hloc.diffeomorphOfBijective ⟨fun x y e => hinj (A.injective
      ((Canon.toSphereThree_ofSphereThree (hne x)).symm.trans ((congrArg toSphereThree e).trans
        (Canon.toSphereThree_ofSphereThree (hne y))))), fun y => by
    obtain ⟨x, hx⟩ := hsurj (A.symm (toSphereThree y)) fun e => Canon.toSphereThree_ne_northPole y
      (by rw [← A.apply_symm_apply (toSphereThree y), e, hpole])
    exact ⟨x, by simp only [hx, A.apply_symm_apply, Canon.ofSphereThree_toSphereThree]⟩⟩
  have ha : ∀ x, toSphereThree (a x) = A (seenFrom c x) := fun x =>
    Canon.toSphereThree_ofSphereThree (hne x)
  obtain ⟨hX, hNX⟩ := isCompact_boxExterior w h
  set K := {y | toSphereThree y ∈ A '' boxExterior w h} with hK
  have hKc : IsCompact K :=
    Canon.isOpenEmbedding_toSphereThree.isInducing.isCompact_preimage' (hX.image A.contMDiff.continuous)
      fun q hq => by
        obtain ⟨p, hp, rfl⟩ := hq
        exact ⟨_, Canon.toSphereThree_ofSphereThree (hfin p hp)⟩
  refine ⟨a, a.symm '' K, hKc.image a.symm.contMDiff.continuous, ?_, by
    rw [← image_comp]; simp⟩
  have hmem : ∀ x, x ∈ a.symm '' K ↔ seenFrom c x ∈ boxExterior w h := fun x => by
    refine ⟨fun ⟨y, hy, e⟩ => ?_, fun hx => ⟨a x, ?_, a.symm_apply_apply x⟩⟩
    · obtain ⟨q, hq, e'⟩ := hy
      rwa [← e, ← A.injective (e'.trans ((congrArg toSphereThree (a.apply_symm_apply y)).symm.trans
        (ha _)))]
    · exact ⟨_, hx, (ha x).symm⟩
  intro x hx t ht
  rw [hmem] at hx ⊢
  by_cases h0 : t • x = 0
  · rwa [seenFrom, if_pos h0]
  obtain ⟨ht0, hx0⟩ := smul_ne_zero_iff.1 h0
  rw [seenFrom, if_neg hx0] at hx
  rw [seenFrom, if_neg h0]
  rintro ⟨p, hp, e⟩
  refine hx ⟨spaceEquiv.symm (c + inversion x), ?_, by simp [boxSphere]⟩
  have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  have hp' : spaceEquiv p = c + t⁻¹ • inversion x := by
    rw [Canon.toSphereThree_injective e, inversion, inversion, norm_smul, mul_pow,
      Real.norm_of_nonneg ht.1, smul_smul]
    congr 1
    ext j
    fin_cases j <;> simp <;> field_simp
  have hmid : spaceEquiv.symm (c + inversion x) = p₀ + t • (p - p₀) := by
    apply spaceEquiv.injective
    rw [ContinuousLinearEquiv.apply_symm_apply, map_add, map_smul, map_sub, hp', ← hc,
      add_sub_cancel_left, smul_inv_smul₀ ht0]
  rw [hmid]
  exact (convex_openBox w h).add_smul_sub_mem hp₀ hp ⟨ht.1, ht.2⟩

end FiniteTypeFoundations.RelativeKirby

end
