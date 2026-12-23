/-
Dual discs in general position.
-/
import Canon.Lemmas.DiscEmbedding.Good.CommutatorKer
import Canon.Lemmas.DiscEmbedding.Good.ImmersedGeneric
import Canon.Lemmas.DiscEmbedding.Good.PreDual
import Canon.Lemmas.DiscEmbedding.Grope.FingerCommute.Step.Crossing

/-!
# Dual discs in general position

A dual disc before general position is changed off its rim into a plumbed one.  The change keeps
the germ at the rim and is made inside a compact neighbourhood of the core, away from the hole and
from the compact sets on which the memberships in the commutator subgroup of the kernel live.  So
the curves of still deeper tori lie off the new block in that subgroup.

## Main results

* `DiscEmbedding.PreDual.exists_dualDisc`: the dual disc.
-/

open Set Filter Metric Function Complex Topology
open Module (finrank)
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J ∞ M]
  {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))} {o : Manifold.Orientation J M}
  {W : Set M} {ι : Type*} {S : DualSystem J W ι} {i : ι}

/-- The turning inside out of the hole preserves the orientation at the point `1` of the rim. -/
theorem preservesAt_rim {R : ℂ × ℂ → M} (hR : IsTube J gaussLattice R)
    (hpos : ∀ p, (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o R p) {c : ℝ}
    (hc : c ≠ 0) (N : ℂ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o
      (fun q : ℂ × ℂ => R ((c : ℂ) / q.1, N + q.2)) (1, 0) := by
  set F : ℂ × ℂ → ℂ × ℂ := fun q => ((c : ℂ) / q.1, N + q.2) with hF
  set L : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
    ((-c) • ContinuousLinearMap.id ℝ ℂ).prodMap (ContinuousLinearMap.id ℝ ℂ)
  have hd : HasFDerivAt F L (1, 0) := by
    have h1 : HasDerivAt (fun x : ℂ => (c : ℂ) / x) (-(c : ℂ)) 1 := by
      simpa [div_eq_mul_inv] using (hasDerivAt_inv (one_ne_zero (α := ℂ))).const_mul (c : ℂ)
    have h2 := (h1.complexToReal_fderiv.comp ((1 : ℂ), (0 : ℂ)) (f := Prod.fst)
      hasFDerivAt_fst).prodMk ((hasFDerivAt_snd (𝕜 := ℝ) (p := ((1 : ℂ), (0 : ℂ)))).const_add N)
    simp only [Function.comp_def] at h2
    refine h2.congr_fderiv ?_
    ext v <;> simp [L]
  have hdet : 0 < LinearMap.det (L : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) := by
    have : (L : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) =
        ((-c) • LinearMap.id (M := ℂ)).prodMap (LinearMap.id (M := ℂ)) := rfl
    rw [this, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id, Complex.finrank_real_complex]
    simp [sq_pos_iff, hc]
  have hFp : (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν) F (1, 0) :=
    Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl rfl
      hd.hasMFDerivAt.mfderiv hdet
  exact (hpos (F (1, 0))).comp hFp (hR.contMDiff.mdifferentiableAt (by simp))
    hd.hasMFDerivAt.mdifferentiableAt

/-- A dual disc before general position preserves the orientation when its torus does. -/
theorem PreDual.preservesAt [FiniteDimensional ℝ EM] (P : PreDual S i)
    (hpos : ∀ p, (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o (S.torus i) p)
    {p : ℂ × ℂ} (hp : p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) P.radius) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o P.toFun p := by
  refine Manifold.Orientation.PreservesAt.of_isPreconnected
    ((convex_ball (0 : ℂ) 2).prod (convex_ball (0 : ℂ) P.radius)).isPreconnected
    (fun q hq =>
      (P.contMDiffOn.contMDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds hq)).of_le (by simp))
    P.bijective_mfderiv (x₀ := (1, 0)) ⟨by simp, mem_ball_self P.radius_pos⟩ ?_ hp
  refine (preservesAt_rim (S.isTube i) hpos P.holeRadius_mem.1.ne' P.level).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_const continuous_fst.norm).mem_nhds
    (show (3 / 4 : ℝ) < ‖((1 : ℂ), (0 : ℂ)).1‖ by norm_num),
    (isOpen_lt continuous_snd.norm continuous_const).mem_nhds
      (show ‖((1 : ℂ), (0 : ℂ)).2‖ < P.radius by simpa using P.radius_pos)] with q h1 h2
  exact (P.germ q.1 q.2 h1 h2).symm

omit [IsManifold J ∞ M] in
/-- The rim of a dual disc before general position is the circle of the hole. -/
theorem PreDual.rim_mem (P : PreDual S i) {x : ℂ} (hx : ‖x‖ = 1) :
    P.toFun (x, 0) ∈ W ∧
      P.toFun (x, 0) ∈ (fun z => S.torus i (z, (P.level : ℂ))) '' closedBall 0 P.holeRadius := by
  have hn : ‖(P.holeRadius : ℂ) / x‖ = P.holeRadius := by
    rw [norm_div, hx, div_one, Complex.norm_of_nonneg P.holeRadius_mem.1.le]
  rw [P.germ x 0 (by rw [hx]; norm_num) (by simpa using P.radius_pos), add_zero]
  refine ⟨(S.mem_iff i _ _ (by simpa using P.level_nonpos)).2 fun hl => ?_,
    _, mem_closedBall_zero_iff.2 hn.le, rfl⟩
  rcases eq_or_ne ((P.holeRadius : ℂ) / x) 0 with h | h
  · rw [h, norm_zero] at hn
    exact P.holeRadius_mem.1.ne hn
  · linarith [one_le_norm_of_mem_gaussLattice hl h, P.holeRadius_mem.2]

omit [IsManifold J ∞ M] in
/-- Near the rim a dual disc before general position has no double points. -/
theorem PreDual.exists_coincidences_lt [T2Space M] (P : PreDual S i) :
    ∃ r₁ < (1 : ℝ), ∀ z ∈ Plumbing.coincidences (fun _ : Unit => P.toFun), ‖z.1.2‖ < r₁ := by
  set c := P.holeRadius
  obtain ⟨hc, hc4⟩ : 0 < c ∧ c < 1 / 4 := P.holeRadius_mem
  set K := (fun x => P.toFun (x, (0 : ℂ))) '' closedBall 0 (3 / 4) with hK
  have hDc : ∀ {a : ℝ}, a < 2 → ContinuousOn (fun x => P.toFun (x, (0 : ℂ))) (closedBall 0 a) :=
    fun ha => P.contMDiffOn.continuousOn.comp (by fun_prop) fun x hx =>
      ⟨mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hx).trans_lt ha),
        mem_ball_self P.radius_pos⟩
  have hKc : IsClosed K :=
    ((isCompact_closedBall _ _).image_of_continuousOn (hDc (by norm_num))).isClosed
  have hS : IsCompact (closedBall (0 : ℂ) 1 ∩ (fun x => P.toFun (x, (0 : ℂ))) ⁻¹' K) :=
    (isCompact_closedBall _ _).of_isClosed_subset
      ((hDc one_lt_two).preimage_isClosed_of_isClosed isClosed_closedBall hKc) inter_subset_left
  obtain ⟨r₂, hr₂, hr₂'⟩ : ∃ r₂ < (1 : ℝ), ∀ x : ℂ, ‖x‖ ≤ 1 → P.toFun (x, 0) ∈ K → ‖x‖ ≤ r₂ := by
    rcases (closedBall (0 : ℂ) 1 ∩ (fun x => P.toFun (x, (0 : ℂ))) ⁻¹' K).eq_empty_or_nonempty
      with h | h
    · exact ⟨0, one_pos, fun x hx hK => (h.subset ⟨mem_closedBall_zero_iff.2 hx, hK⟩).elim⟩
    · obtain ⟨x₀, hx₀, hmax⟩ := hS.exists_isMaxOn h continuous_norm.continuousOn
      refine ⟨‖x₀‖, (mem_closedBall_zero_iff.1 hx₀.1).lt_of_ne fun h1 => ?_,
        fun x hx hK => hmax ⟨mem_closedBall_zero_iff.2 hx, hK⟩⟩
      obtain ⟨x', hx', heq⟩ := hx₀.2
      exact (P.mem_diff x' ((mem_closedBall_zero_iff.1 hx').trans_lt (by norm_num))).2
        ((show P.toFun (x', 0) = P.toFun (x₀, 0) from heq) ▸ (P.rim_mem h1).2)
  refine ⟨max (7 / 8) ((r₂ + 1) / 2), max_lt (by norm_num) (by linarith), ?_⟩
  rintro ⟨⟨k, x⟩, k', x'⟩ ⟨hne, hx, hx', heq⟩
  simp only at hx hx' heq ⊢
  by_contra hge
  rw [not_lt, max_le_iff] at hge
  rcases le_or_gt ‖x'‖ (3 / 4) with h | h
  · linarith [hr₂' x hx ⟨x', mem_closedBall_zero_iff.2 h, heq.symm⟩]
  · rw [P.germ x 0 (by linarith [hge.1]) (by simpa using P.radius_pos),
      P.germ x' 0 h (by simpa using P.radius_pos)] at heq
    obtain ⟨-, hl⟩ := ((S.isTube i).eq_iff _ _).1 heq
    have hsmall : ∀ y : ℂ, 3 / 4 < ‖y‖ → ‖(c : ℂ) / y‖ < 1 / 3 := fun y hy => by
      rw [norm_div, Complex.norm_of_nonneg hc.le, div_lt_iff₀ (by linarith)]
      linarith
    have hz : (c : ℂ) / x' - c / x = 0 := by
      by_contra h0
      have := one_le_norm_of_mem_gaussLattice hl h0
      linarith [norm_sub_le ((c : ℂ) / x') (c / x), hsmall x' h, hsmall x (by linarith [hge.1])]
    rw [sub_eq_zero, div_eq_mul_inv, div_eq_mul_inv] at hz
    exact hne (Prod.ext rfl (inv_injective (mul_left_cancel₀ (ofReal_ne_zero.2 hc.ne') hz)).symm)

variable [FiniteDimensional ℝ EM] [T2Space M]

/-- **A dual disc.** A dual disc before general position becomes one by a small change: it keeps
the orientation, deep tori miss the new block, and their curves lie off it in the commutator
subgroup of the kernel over the complement of the hole.  If it is foldable the dual disc has signed
self count zero. -/
theorem PreDual.exists_dualDisc [LocallyCompactSpace M] [Finite ι] (hM : finrank ℝ EM = 4)
    (hW : IsOpen W)
    (hpos : ∀ p, (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o (S.torus i) p)
    (P : PreDual S i) :
    ∃ δ : DualDisc S i, ∃ N₁ ≤ (0 : ℝ), δ.disc.PreservesOrientation ν o ∧
      (IsFoldable J W (S.torus i) P.level P.holeRadius (fun p => P.toFun (p, 0)) →
        δ.disc.selfCount () = 0) ∧
      (∀ k z w, w.re ≤ N₁ → z ∉ gaussLattice → S.torus k (z, w) ∉ δ.block) ∧
      ∀ k, IsInCommutatorKer
          (sdiff_subset_sdiff_right subset_union_right : W \ δ.block ⊆ W \ δ.hole)
          (S.torus k) (I / 2) 1 (N₁ : ℂ) ∧
        IsInCommutatorKer
          (sdiff_subset_sdiff_right subset_union_right : W \ δ.block ⊆ W \ δ.hole)
          (S.torus k) (1 / 2) I (N₁ : ℂ) := by
  classical
  set hole : Set M := (fun z => S.torus i (z, (P.level : ℂ))) '' closedBall 0 P.holeRadius
    with hhole
  set core : Set M := (fun p => P.toFun (p, (0 : ℂ))) '' closedBall 0 1 with hcore
  have hholec : IsClosed hole := ((isCompact_closedBall _ _).image
    ((S.isTube i).contMDiff.continuous.comp (by fun_prop))).isClosed
  have hcorec : IsCompact core := (isCompact_closedBall _ _).image_of_continuousOn
    (P.contMDiffOn.continuousOn.comp (by fun_prop) fun x hx =>
      ⟨mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hx).trans_lt one_lt_two),
        mem_ball_self P.radius_pos⟩)
  have hcoreW : core ⊆ W := by
    rintro _ ⟨x, hx, rfl⟩
    rcases (mem_closedBall_zero_iff.1 hx).lt_or_eq with h | h
    exacts [(P.mem_diff x h).1, (P.rim_mem h).1]
  -- a deep level
  obtain ⟨Kn, hKn, hKncore, hKnW⟩ := exists_compact_between hcorec hW hcoreW
  obtain ⟨Na, hNa⟩ := S.thin Kn hKnW hKn
  set N₁ := min P.deepLevel (Na - 1) with hN₁
  have hN₁d : N₁ ≤ P.deepLevel := min_le_left _ _
  have hN₁a : N₁ < Na := (min_le_right _ _).trans_lt (by linarith)
  -- the curves there live on a compact set
  let cd : Bool → ℂ × ℂ := fun b => if b then (I / 2, 1) else (1 / 2, I)
  have hcd : ∀ (b : Bool) (s : ℝ), (cd b).1 + s * (cd b).2 ∉ gaussLattice := by
    intro b s
    cases b
    · exact half_add_notMem s
    · exact half_I_add_notMem s
  have hper : ∀ b, (cd b).2 ∈ gaussLattice := by
    intro b
    cases b
    exacts [mem_gaussLattice.2 ⟨⟨0, by simp [cd]⟩, 1, by simp [cd]⟩,
      mem_gaussLattice.2 ⟨⟨1, by simp [cd]⟩, 0, by simp [cd]⟩]
  have hex : ∀ kb : ι × Bool, ∃ C, IsCompact C ∧ C ⊆ (W \ hole) \ core ∧
      ∀ (S' : Set M) (h' : S' ⊆ W \ hole), C ⊆ S' →
        IsInCommutatorKer h' (S.torus kb.1) (cd kb.2).1 (cd kb.2).2 (N₁ : ℂ) := by
    rintro ⟨k, b⟩
    refine IsInCommutatorKer.exists_isCompact (h := (sdiff_subset : (W \ hole) \ core ⊆ W \ hole))
      (IsInCommutatorKer.of_homotopy (R := S.torus k) (c := (cd b).1) (d := (cd b).2)
        (w := (P.deepLevel : ℂ)) ?_
        (fun q : ℝ × ℝ => S.torus k ((cd b).1 + q.2 * (cd b).2,
          (((1 - q.1) * P.deepLevel + q.1 * N₁ : ℝ) : ℂ)))
        ((S.isTube k).contMDiff.continuous.comp (by fun_prop)).continuousOn (fun t ht s => ?_)
        (fun t _ s => ?_) (fun s => by simp) fun s => by simp)
    · cases b
      exacts [(P.commutatorKer k).2, (P.commutatorKer k).1]
    · have hle : (1 - t) * P.deepLevel + t * N₁ ≤ P.deepLevel := by nlinarith [ht.1]
      have hnot := P.notMem_deep k _ (((1 - t) * P.deepLevel + t * N₁ : ℝ) : ℂ)
        (by rw [ofReal_re]; exact hle) (hcd b s)
      exact ⟨⟨(S.mem_iff k _ _ (by rw [ofReal_re]; exact hle.trans P.deepLevel_nonpos)).2 (hcd b s),
        fun h => hnot (Or.inr h)⟩, fun h => hnot (Or.inl h)⟩
    · refine ((S.isTube k).eq_iff _ _).2 ⟨rfl, ?_⟩
      show (cd b).1 + (s : ℂ) * (cd b).2 - ((cd b).1 + ((s + 1 : ℝ) : ℂ) * (cd b).2) ∈ gaussLattice
      convert neg_mem (hper b) using 1
      push_cast
      ring
  choose C hC hCsub hCker using hex
  have : Fintype ι := Fintype.ofFinite ι
  set Ct := ⋃ kb, C kb with hCt
  have hCtc : IsClosed Ct := (isCompact_iUnion hC).isClosed
  -- general position
  obtain ⟨r₁, hr₁, hrim⟩ := P.exists_coincidences_lt
  obtain ⟨D, hDr, ⟨r', hr', hDeq⟩, hDO, hDor, hpath⟩ := exists_plumbedDiscs_near (J := J)
    (h := fun _ : Unit => P.toFun) (r₀ := P.radius) (ν := ν) (o := o) hM P.radius_pos
    (fun _ => P.contMDiffOn) (fun _ => P.bijective_mfderiv) (fun _ => P.mem_interior)
    (fun _ p hp => P.preservesAt hpos hp) hr₁ hrim
    ((isOpen_interior (s := Kn)).sdiff (hholec.union hCtc)) (fun _ x hx => by
      have hmem : P.toFun (x, 0) ∈ core := ⟨x, mem_closedBall_zero_iff.2 hx.le, rfl⟩
      refine ⟨hKncore hmem, not_or.2 ⟨(P.mem_diff x hx).2, fun h => ?_⟩⟩
      obtain ⟨kb, hkb⟩ := mem_iUnion.1 h
      exact (hCsub kb hkb).2 hmem)
  have hrimD : ∀ x : ℂ, ‖x‖ = 1 → D.toFun () (x, 0) = P.toFun (x, 0) := fun x hx =>
    hDeq () x 0 (by linarith)
  have hsupp : ∀ y ∈ D.support,
      (y ∈ Kn ∧ y ∉ hole ∧ y ∉ Ct) ∨ ∃ x : ℂ, ‖x‖ = 1 ∧ y = P.toFun (x, 0) := by
    intro y hy
    obtain ⟨⟨⟩, hy⟩ := mem_iUnion.1 hy
    obtain ⟨x, hx, rfl⟩ := hy
    rcases (mem_closedBall_zero_iff.1 hx).lt_or_eq with h | h
    · exact Or.inl ⟨interior_subset (hDO () x h).1, fun h' => (hDO () x h).2 (Or.inl h'),
        fun h' => (hDO () x h).2 (Or.inr h')⟩
    · exact Or.inr ⟨x, h, hrimD x h⟩
  let δ : DualDisc S i :=
    { level := P.level
      holeRadius := P.holeRadius
      disc := D
      level_nonpos := P.level_nonpos
      holeRadius_mem := P.holeRadius_mem
      germ := ⟨max r' (3 / 4), max_lt hr' (by norm_num), fun x v hx _ hv => by
        obtain ⟨h1, h2⟩ := max_lt_iff.1 hx
        rw [hDeq () x v h1.le]
        exact P.germ x v h2 (hv.trans_le hDr)⟩
      support_subset := fun y hy => by
        rcases hsupp y hy with ⟨h, -, -⟩ | ⟨x, hx, rfl⟩
        exacts [hKnW h, (P.rim_mem hx).1]
      torus_mem := fun z hz hmem => by
        rcases hsupp _ hmem with ⟨-, h, -⟩ | ⟨x, hx, he⟩
        · exact h ⟨z, mem_closedBall_zero_iff.2 hz.le, rfl⟩
        rw [P.germ x 0 (by rw [hx]; norm_num) (by simpa using P.radius_pos), add_zero] at he
        obtain ⟨-, hl⟩ := ((S.isTube i).eq_iff _ _).1 he
        have hn : ‖(P.holeRadius : ℂ) / x‖ = P.holeRadius := by
          rw [norm_div, hx, div_one, Complex.norm_of_nonneg P.holeRadius_mem.1.le]
        have h0 : (P.holeRadius : ℂ) / x - z ≠ 0 := fun h0 => by
          rw [sub_eq_zero] at h0
          rw [h0] at hn
          linarith
        linarith [one_le_norm_of_mem_gaussLattice hl h0,
          norm_sub_le ((P.holeRadius : ℂ) / x) z, P.holeRadius_mem.2] }
  have hblock : ∀ y ∈ δ.block, y ∈ hole ∨ y ∈ Kn ∧ y ∉ Ct := by
    rintro y (hy | hy)
    · rcases hsupp y hy with ⟨h1, -, h3⟩ | ⟨x, hx, rfl⟩
      exacts [Or.inr ⟨h1, h3⟩, Or.inl (P.rim_mem hx).2]
    · exact Or.inl hy
  have hcount : IsFoldable J W (S.torus i) P.level P.holeRadius (fun p => P.toFun (p, 0)) →
      δ.disc.selfCount () = 0 := fun hfold => by
    obtain ⟨Ψ, r, hr, hΨ, hΨ0, hΨ1, hΨfix, hΨmem⟩ := hpath ()
    have hfix : ∀ t (a : ℂ), max r (3 / 4) < ‖a‖ →
        P.toFun (Ψ (t, a)) = S.torus i ((P.holeRadius : ℂ) / a, (P.level : ℂ)) := fun t a ha => by
      obtain ⟨ha1, ha2⟩ := max_lt_iff.1 ha
      rw [hΨfix t a ha1.le, P.germ a 0 ha2 (by simpa using P.radius_pos), add_zero]
    have h1max : max r (3 / 4) < 1 := max_lt hr (by norm_num)
    have hsm : ContMDiff 𝓘(ℝ, ℝ × ℂ) J ∞ fun q : ℝ × ℂ => P.toFun (Ψ (1 - q.1, q.2)) := by
      rintro ⟨t, a⟩
      rcases lt_or_ge ‖a‖ 2 with ha | ha
      · have hmem : Ψ (1 - t, a) ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) P.radius := by
          rcases le_or_gt ‖a‖ 1 with h | h
          · exact (hΨmem _ a h).1
          · rw [hΨfix _ a (by linarith)]
            exact ⟨mem_ball_zero_iff.2 ha, mem_ball_self P.radius_pos⟩
        exact (P.contMDiffOn.contMDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds hmem)).comp (t, a)
          (f := fun q : ℝ × ℂ => Ψ (1 - q.1, q.2))
          (hΨ.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)).contMDiff.contMDiffAt
      · have ha0 : a ≠ 0 := norm_pos_iff.1 (by linarith)
        refine ContMDiffAt.congr_of_eventuallyEq
          (f := fun q : ℝ × ℂ => S.torus i ((P.holeRadius : ℂ) / q.2, (P.level : ℂ)))
          ((S.isTube i).contMDiff.contMDiffAt.comp (t, a)
            (f := fun q : ℝ × ℂ => ((P.holeRadius : ℂ) / q.2, (P.level : ℂ))) ?_) ?_
        · simp only [div_eq_mul_inv]
          exact ((contDiffAt_const.mul ((contDiffAt_snd (p := (t, a))).inv ha0)).prodMk
            contDiffAt_const).contMDiffAt
        · filter_upwards [(isOpen_lt continuous_const continuous_snd.norm).mem_nhds
            (show max r (3 / 4) < ‖(t, a).2‖ from h1max.trans (by show 1 < ‖a‖; linarith))] with q hq
          exact hfix _ _ hq
    refine δ.selfCount_eq_zero_of_isFoldable hW o hfold
      (H := fun q : ℝ × ℂ => P.toFun (Ψ (1 - q.1, q.2))) ?_ one_lt_two
      (fun t a ha => hfix _ a (by linarith)) (fun t a h => ?_) (fun a => ?_) fun a => ?_
    · rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    · rcases lt_or_ge ‖a‖ 1 with ha | ha
      · have hW' : P.toFun (Ψ (1 - t, a)) ∈ W :=
          hKnW (interior_subset ((hΨmem (1 - t) a ha.le).2 ha).1)
        exact (S.mem_iff i 0 _ (by simpa using P.level_nonpos)).1 (h ▸ hW') (zero_mem _)
      · rw [hfix _ a (h1max.trans_le ha)] at h
        have ha0 : a ≠ 0 := norm_pos_iff.1 (by linarith)
        have hne : (P.holeRadius : ℂ) / a ≠ 0 :=
          div_ne_zero (ofReal_ne_zero.2 P.holeRadius_mem.1.ne') ha0
        have h1 := one_le_norm_of_mem_gaussLattice
          (by simpa using neg_mem (((S.isTube i).eq_iff _ _).1 h).2) hne
        rw [norm_div, Complex.norm_of_nonneg P.holeRadius_mem.1.le] at h1
        linarith [div_le_self P.holeRadius_mem.1.le ha, P.holeRadius_mem.2]
    · rcases le_or_gt ‖a‖ 1 with ha | ha
      · rw [δ.closedTube_zero_of_le_one ha, sub_zero]
        exact (hΨ1 a ha).symm
      · rw [δ.closedTube_zero_of_one_le ha.le]
        exact hfix _ a (h1max.trans ha)
    · rw [sub_self, hΨ0]
  refine ⟨δ, N₁, hN₁d.trans P.deepLevel_nonpos, hDor, hcount, fun k z w hw hz h => ?_, fun k => ?_⟩
  · rcases hblock _ h with h | ⟨h, -⟩
    · exact P.notMem_deep k z w (hw.trans hN₁d) hz (Or.inr h)
    · exact hNa k z w (hw.trans_lt hN₁a) h
  · have hsub : ∀ b, C (k, b) ⊆ W \ δ.block := fun b y hy => ⟨(hCsub _ hy).1.1, fun h => by
      rcases hblock y h with h | ⟨-, h⟩
      exacts [(hCsub _ hy).1.2 h, h (mem_iUnion.2 ⟨(k, b), hy⟩)]⟩
    exact ⟨hCker (k, true) _ _ (hsub true), hCker (k, false) _ _ (hsub false)⟩

end DiscEmbedding
