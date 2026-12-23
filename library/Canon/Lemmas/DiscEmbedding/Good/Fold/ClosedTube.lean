/-
A dual disc closed up through the puncture of its level.
-/
import Canon.Lemmas.Analysis.ThinTube
import Canon.Lemmas.DiscEmbedding.Good.DualSystem
import Canon.Lemmas.DiscEmbedding.Grope.StageSet
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph

/-!
# A dual disc closed up by its small disc

Beyond its rim a dual disc goes on as the punctured small disc of its torus, turned inside out.
Together they are a tube over the whole plane, the plane being the sphere less the puncture.

## Main definitions and results

* `DiscEmbedding.DualDisc.closedTube`: the tube.
* `DiscEmbedding.DualDisc.isLocalDiffeomorph_closedTube`: it is a local diffeomorphism.
* `DiscEmbedding.DualDisc.closedTube_eq_iff`: the double points of its core.
-/

open Set Filter Metric Function Complex Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

/-- The contraction of the plane onto a small disc multiplies by a positive number. -/
theorem exists_pos_univBall_eq {r : ℝ} (hr : 0 < r) (v : ℂ) :
    ∃ k : ℝ, 0 < k ∧ OpenPartialHomeomorph.univBall (0 : ℂ) r v = k • v := by
  refine ⟨r * (√(1 + ‖v‖ ^ 2))⁻¹, mul_pos hr (inv_pos.2 (Real.sqrt_pos.2 (by positivity))), ?_⟩
  rw [OpenPartialHomeomorph.univBall, dif_pos hr]
  show OpenPartialHomeomorph.unitBallBall (0 : ℂ) r hr
    (OpenPartialHomeomorph.univUnitBall v) = _
  simp [OpenPartialHomeomorph.univUnitBall_apply, mul_assoc]

/-- The contraction vanishes at `0` alone. -/
theorem univBall_ne_zero {r : ℝ} (hr : 0 < r) {v : ℂ} (hv : v ≠ 0) :
    OpenPartialHomeomorph.univBall (0 : ℂ) r v ≠ 0 := by
  obtain ⟨k, hk, he⟩ := exists_pos_univBall_eq hr v
  rw [he]
  exact smul_ne_zero hk.ne' hv

/-- The contraction keeps points off the real line. -/
theorem im_univBall_ne_zero {r : ℝ} (hr : 0 < r) {v : ℂ} (hv : v.im ≠ 0) :
    (OpenPartialHomeomorph.univBall (0 : ℂ) r v).im ≠ 0 := by
  obtain ⟨k, hk, he⟩ := exists_pos_univBall_eq hr v
  rw [he, smul_im, smul_eq_mul]
  exact mul_ne_zero hk.ne' hv

/-- The contraction has bijective differentials. -/
theorem bijective_fderiv_univBall {r : ℝ} (hr : 0 < r) (v : ℂ) :
    Bijective (fderiv ℝ (OpenPartialHomeomorph.univBall (0 : ℂ) r) v) :=
  have h := ThinTube.injective_fderiv_univBall (c := (0 : ℂ)) hr v
  ⟨h, (LinearMap.injective_iff_surjective
    (f := (fderiv ℝ (OpenPartialHomeomorph.univBall (0 : ℂ) r) v : ℂ →ₗ[ℝ] ℂ))).1 h⟩

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {W : Set M} {ι : Type*}
  {S : DualSystem J W ι} {i : ι}

namespace DualDisc

/-- The dual disc closed up by its small disc, as a tube over the plane. -/
def closedTube (δ : DualDisc S i) (q : ℂ × ℂ) : M :=
  if ‖q.1‖ < 1 then
    δ.disc.toFun () (q.1, OpenPartialHomeomorph.univBall 0 δ.disc.radius q.2)
  else S.torus i (δ.holeRadius / q.1,
    δ.level + OpenPartialHomeomorph.univBall 0 δ.disc.radius q.2)

/-- Outside the open unit disc it is the torus. -/
theorem closedTube_of_one_le (δ : DualDisc S i) {b : ℂ} (hb : 1 ≤ ‖b‖) (v : ℂ) :
    δ.closedTube (b, v) = S.torus i (δ.holeRadius / b,
      δ.level + OpenPartialHomeomorph.univBall 0 δ.disc.radius v) :=
  if_neg (not_lt.2 hb)

/-- On the closed unit disc it is the disc. -/
theorem closedTube_of_le_one (δ : DualDisc S i) {b : ℂ} (hb : ‖b‖ ≤ 1) (v : ℂ) :
    δ.closedTube (b, v) =
      δ.disc.toFun () (b, OpenPartialHomeomorph.univBall 0 δ.disc.radius v) := by
  rcases hb.lt_or_eq with h | h
  · exact if_pos h
  obtain ⟨r', hr', hg⟩ := δ.germ
  rw [δ.closedTube_of_one_le h.ge, hg b _ (by linarith) (by linarith)
    (mem_ball_zero_iff.1 (ThinTube.univBall_mem_ball δ.disc.radius_pos v))]

/-- The core of the disc. -/
theorem closedTube_zero_of_le_one (δ : DualDisc S i) {b : ℂ} (hb : ‖b‖ ≤ 1) :
    δ.closedTube (b, 0) = δ.disc.toFun () (b, 0) := by
  rw [δ.closedTube_of_le_one hb, OpenPartialHomeomorph.univBall_apply_zero]

/-- The core of the small disc. -/
theorem closedTube_zero_of_one_le (δ : DualDisc S i) {b : ℂ} (hb : 1 ≤ ‖b‖) :
    δ.closedTube (b, 0) = S.torus i (δ.holeRadius / b, (δ.level : ℂ)) := by
  rw [δ.closedTube_of_one_le hb, OpenPartialHomeomorph.univBall_apply_zero, add_zero]

variable [IsManifold J ∞ M] [FiniteDimensional ℝ EM]

/-- The tube is a local diffeomorphism. -/
theorem isLocalDiffeomorph_closedTube (δ : DualDisc S i) :
    IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) J ∞ δ.closedTube := by
  rintro ⟨b, v⟩
  suffices h : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ δ.closedTube (b, v) by
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  set ρ := δ.disc.radius with hρ
  set φ := OpenPartialHomeomorph.univBall (0 : ℂ) ρ with hφ
  have hρ0 : 0 < ρ := δ.disc.radius_pos
  have hφd : ∀ w, HasFDerivAt φ (fderiv ℝ φ w) w := fun w =>
    ((OpenPartialHomeomorph.contDiff_univBall (n := 1)).differentiable one_ne_zero w).hasFDerivAt
  have hφs : ContDiff ℝ ∞ φ := OpenPartialHomeomorph.contDiff_univBall
  by_cases hb : ‖b‖ < 1
  · have hF : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (Prod.map id φ) (b, v) :=
      Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
        (Eventually.of_forall fun _ =>
          (contDiff_fst.prodMk (hφs.comp contDiff_snd)).contDiffAt)
        (f' := (ContinuousLinearMap.id ℝ ℂ).prodMap (fderiv ℝ φ v))
        ((hasFDerivAt_id b).prodMap (b, v) (hφd v))
        (bijective_id.prodMap (bijective_fderiv_univBall hρ0 v))
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp (g := δ.disc.toFun ()) _ _ hF
        (δ.disc.isLocalDiffeomorphAt_toFun ()
          ⟨mem_ball_zero_iff.2 (hb.trans one_lt_two), ThinTube.univBall_mem_ball hρ0 v⟩)) ?_
    filter_upwards [(isOpen_lt continuous_fst.norm continuous_const).mem_nhds
      (show ‖(b, v).1‖ < (1 : ℝ) from hb)] with q hq
    exact (if_pos hq).symm
  · rw [not_lt] at hb
    have hb0 : b ≠ 0 := norm_pos_iff.1 (one_pos.trans_le hb)
    obtain ⟨r', hr', hg⟩ := δ.germ
    set F : ℂ × ℂ → ℂ × ℂ := fun q => ((δ.holeRadius : ℂ) / q.1, (δ.level : ℂ) + φ q.2) with hF
    have h1 : HasDerivAt (fun x : ℂ => (δ.holeRadius : ℂ) / x)
        ((δ.holeRadius : ℂ) * -(b ^ 2)⁻¹) b := by
      simpa [div_eq_mul_inv] using (hasDerivAt_inv hb0).const_mul (δ.holeRadius : ℂ)
    have hd0 : (δ.holeRadius : ℂ) * -(b ^ 2)⁻¹ ≠ 0 :=
      mul_ne_zero (ofReal_ne_zero.2 δ.holeRadius_mem.1.ne')
        (neg_ne_zero.2 (inv_ne_zero (pow_ne_zero _ hb0)))
    have hFd : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ F (b, v) := by
      refine Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective ?_
        (h1.complexToReal_fderiv.prodMap (b, v) ((hφd v).const_add (δ.level : ℂ))) ?_
      · filter_upwards [continuousAt_fst.eventually_ne (x := (b, v)) hb0] with q hq
        simp only [hF, div_eq_mul_inv]
        exact (contDiffAt_const.mul ((contDiffAt_fst (p := q)).inv hq)).prodMk
          (contDiffAt_const.add (hφs.comp contDiff_snd).contDiffAt)
      · refine ⟨fun x y h => Prod.ext (mul_left_cancel₀ hd0 (congrArg Prod.fst h))
          ((bijective_fderiv_univBall hρ0 v).1 (congrArg Prod.snd h)), fun x => ?_⟩
        obtain ⟨y, hy⟩ := (bijective_fderiv_univBall hρ0 v).2 x.2
        exact ⟨(x.1 / ((δ.holeRadius : ℂ) * -(b ^ 2)⁻¹), y), Prod.ext (mul_div_cancel₀ _ hd0) hy⟩
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp (g := S.torus i) _ _ hFd
        ((S.isTube i).isLocalDiffeomorphAt _)) ?_
    filter_upwards [(isOpen_lt continuous_const continuous_fst.norm).mem_nhds
      (show r' < ‖(b, v).1‖ from hr'.trans_le hb)] with q hq
    unfold closedTube
    split_ifs with h
    · exact (hg q.1 _ hq (h.trans one_lt_two)
        (mem_ball_zero_iff.1 (ThinTube.univBall_mem_ball hρ0 q.2))).symm
    · rfl

omit [IsManifold J ∞ M] [FiniteDimensional ℝ EM] in
/-- The small disc is injective. -/
theorem div_eq_of_torus_eq (δ : DualDisc S i) {a b u w : ℂ} (ha : 1 ≤ ‖a‖) (hb : 1 ≤ ‖b‖)
    (h : S.torus i (δ.holeRadius / a, u) = S.torus i (δ.holeRadius / b, w)) : u = w ∧ a = b := by
  obtain ⟨hw, hl⟩ := ((S.isTube i).eq_iff _ _).1 h
  refine ⟨hw, ?_⟩
  have hn : ∀ x : ℂ, 1 ≤ ‖x‖ → ‖(δ.holeRadius : ℂ) / x‖ ≤ δ.holeRadius := fun x hx => by
    rw [norm_div, Complex.norm_of_nonneg δ.holeRadius_mem.1.le]
    exact div_le_self δ.holeRadius_mem.1.le hx
  have h0 : (δ.holeRadius : ℂ) / a - δ.holeRadius / b = 0 := by
    by_contra h0
    have h1 : 1 ≤ ‖(δ.holeRadius : ℂ) / a - δ.holeRadius / b‖ :=
      one_le_norm_of_mem_gaussLattice (by simpa using neg_mem hl) h0
    linarith [hn a ha, hn b hb,
      norm_sub_le ((δ.holeRadius : ℂ) / a) (δ.holeRadius / b), δ.holeRadius_mem.2]
  rw [sub_eq_zero, div_eq_mul_inv, div_eq_mul_inv] at h0
  exact inv_injective (mul_left_cancel₀ (ofReal_ne_zero.2 δ.holeRadius_mem.1.ne') h0)

omit [IsManifold J ∞ M] [FiniteDimensional ℝ EM] in
/-- The disc meets its small disc in the rim alone. -/
theorem closedTube_ne (δ : DualDisc S i) {a b : ℂ} (ha : ‖a‖ < 1) (hb : 1 ≤ ‖b‖) :
    δ.closedTube (a, 0) ≠ δ.closedTube (b, 0) := by
  intro h
  rw [δ.closedTube_zero_of_le_one ha.le] at h
  rcases hb.lt_or_eq with hb' | hb'
  · rw [δ.closedTube_zero_of_one_le hb] at h
    refine δ.torus_mem _ ?_ (mem_iUnion.2 ⟨(), a, mem_closedBall_zero_iff.2 ha.le, h⟩)
    rw [norm_div, Complex.norm_of_nonneg δ.holeRadius_mem.1.le]
    exact div_lt_self δ.holeRadius_mem.1 hb'
  · rw [δ.closedTube_zero_of_le_one hb'.ge] at h
    rcases δ.disc.eq_imp () () a (mem_closedBall_zero_iff.2 ha.le) b
      (mem_closedBall_zero_iff.2 hb'.ge) 0 0 (by simpa using δ.disc.radius_pos)
      (by simpa using δ.disc.radius_pos) h with ⟨-, he, -⟩ | ⟨pq, hpq, h' | h'⟩
    · exact ha.ne (he ▸ hb'.symm)
    · linarith [h'.2.2.2, (δ.disc.norm_pairs pq hpq).2, norm_sub_norm_le b pq.2.2]
    · linarith [h'.2.2.2, (δ.disc.norm_pairs pq hpq).1, norm_sub_norm_le b pq.1.2]

omit [IsManifold J ∞ M] [FiniteDimensional ℝ EM] in
/-- **The double points** of the closed-up core are the two orders of the pairs of the disc. -/
theorem closedTube_eq_iff (δ : DualDisc S i) {a b : ℂ} :
    a ≠ b ∧ δ.closedTube (a, 0) = δ.closedTube (b, 0) ↔
      ∃ pq ∈ δ.disc.pairs, (a = pq.1.2 ∧ b = pq.2.2) ∨ (a = pq.2.2 ∧ b = pq.1.2) := by
  have hρ := δ.disc.radius_pos
  constructor
  · rintro ⟨hne, h⟩
    rcases lt_or_ge ‖a‖ 1 with ha | ha <;> rcases lt_or_ge ‖b‖ 1 with hb | hb
    · rw [δ.closedTube_zero_of_le_one ha.le, δ.closedTube_zero_of_le_one hb.le] at h
      have h0 : ‖(0 : ℂ)‖ < δ.disc.radius := by simpa using hρ
      rcases δ.disc.eq_cases (mem_closedBall_zero_iff.2 ha.le) (mem_closedBall_zero_iff.2 hb.le)
        h0 h0 h with ⟨-, he, -⟩ | ⟨pq, hpq, h' | h'⟩
      · exact absurd he hne
      · exact ⟨pq, hpq, Or.inl (by simpa [sheetFlip_zero] using h'.2.2)⟩
      · exact ⟨pq, hpq, Or.inr (by simpa [sheetFlip_zero, and_comm] using h'.2.2)⟩
    · exact absurd h (δ.closedTube_ne ha hb)
    · exact absurd h.symm (δ.closedTube_ne hb ha)
    · rw [δ.closedTube_zero_of_one_le ha, δ.closedTube_zero_of_one_le hb] at h
      exact absurd (δ.div_eq_of_torus_eq ha hb h).2 hne
  · rintro ⟨pq, hpq, h⟩
    obtain ⟨hp, hq⟩ := δ.disc.norm_pairs pq hpq
    have hsep := (δ.disc.separated pq hpq pq hpq).2.2 rfl
    have hne : pq.1.2 ≠ pq.2.2 := fun h' => by
      rw [h', sub_self, norm_zero] at hsep
      linarith
    have he : δ.closedTube (pq.1.2, 0) = δ.closedTube (pq.2.2, 0) := by
      have h0 : ‖(0 : ℂ)‖ < δ.disc.radius := by simpa using hρ
      rw [δ.closedTube_zero_of_le_one (by linarith), δ.closedTube_zero_of_le_one (by linarith)]
      simpa [sheetFlip_zero] using δ.disc.plumbed pq hpq 0 0 h0 h0
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨hne, he⟩, ⟨hne.symm, he.symm⟩]

end DualDisc

end DiscEmbedding
