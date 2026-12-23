/-
A stage squeezes onto the grid of its tori and an arc union.
-/
import Canon.Lemmas.DiscEmbedding.Grope.Collapse.Planar
import Canon.Lemmas.DiscEmbedding.Grope.StageChart

/-!
# A stage squeezes onto a graph

The kept disc of a stage squeezes onto the feet of its tubes and arcs; each tube then squeezes up
onto its top and the segments over the ends of the arcs, and each punctured torus outwards onto
the boundary of its square and radial segments.  The boundaries of the squares, the grid, carry
whatever is attached to the stage and stay fixed.

## Main definitions and results

* `DiscEmbedding.squareEdge`, `DiscEmbedding.TubedDiscs.grid`: where the next stages are attached.
* `DiscEmbedding.TubedDiscs.exists_squeezesOnto_stage`: the squeeze of one stage.
-/

open Set Metric Function Filter Complex
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

/-- The boundary of the square of side one about `0`. -/
def squareEdge : Set ℂ :=
  {z | |z.re| ≤ 1 / 2 ∧ |z.im| ≤ 1 / 2 ∧ (|z.re| = 1 / 2 ∨ |z.im| = 1 / 2)}

/-- The distance from `0` in the norm of the square. -/
private def squareNorm (z : ℂ) : ℝ := max |z.re| |z.im|

private theorem continuous_squareNorm : Continuous squareNorm := by unfold squareNorm; fun_prop

private theorem squareNorm_le_norm (z : ℂ) : squareNorm z ≤ ‖z‖ :=
  max_le (abs_re_le_norm z) (abs_im_le_norm z)

private theorem norm_le_squareNorm {z : ℂ} : ‖z‖ ≤ 3 / 2 * squareNorm z := by
  have h1 : |z.re| ≤ squareNorm z := le_max_left _ _
  have h2 : |z.im| ≤ squareNorm z := le_max_right _ _
  rw [← sq_le_sq₀ (norm_nonneg _) (by linarith [abs_nonneg z.re]), Complex.sq_norm,
    Complex.normSq_apply]
  nlinarith [sq_abs z.re, sq_abs z.im, abs_nonneg z.re, abs_nonneg z.im]

private theorem squareNorm_smul {r : ℝ} (hr : 0 ≤ r) (z : ℂ) :
    squareNorm (r • z) = r * squareNorm z := by
  simp [squareNorm, abs_mul, abs_of_nonneg hr, mul_max_of_nonneg, hr]

private theorem mem_squareEdge_iff {z : ℂ} : z ∈ squareEdge ↔ squareNorm z = 1 / 2 := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine le_antisymm (max_le h1 h2) ?_
    rcases h3 with h | h
    · exact h.ge.trans (le_max_left _ _)
    · exact h.ge.trans (le_max_right _ _)
  · intro h
    refine ⟨h ▸ le_max_left _ _, h ▸ le_max_right _ _, ?_⟩
    rcases max_choice |z.re| |z.im| with he | he
    · exact Or.inl (he.symm.trans h)
    · exact Or.inr (he.symm.trans h)

/-- A lattice translate of a point inside the square is not in the closed square. -/
private theorem eq_zero_of_squareNorm {l z : ℂ} (hl : l ∈ gaussLattice)
    (hz : squareNorm z < 1 / 2) (hzl : squareNorm (z + l) ≤ 1 / 2) : l = 0 := by
  obtain ⟨⟨m, hm⟩, k, hk⟩ := mem_gaussLattice.1 hl
  obtain ⟨h1, h2⟩ := max_lt_iff.1 hz
  obtain ⟨h3, h4⟩ := max_le_iff.1 hzl
  simp only [Complex.add_re, Complex.add_im, hm, hk, abs_le, abs_lt] at h1 h2 h3 h4
  have hm0 : m = 0 := by
    by_contra h
    rcases lt_or_gt_of_ne h with h | h
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
      linarith [h1.1, h1.2, h3.1, h3.2]
    · have : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      linarith [h1.1, h1.2, h3.1, h3.2]
  have hk0 : k = 0 := by
    by_contra h
    rcases lt_or_gt_of_ne h with h | h
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      linarith [h2.1, h2.2, h4.1, h4.2]
    · have : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      linarith [h2.1, h2.2, h4.1, h4.2]
  exact Complex.ext (by simp [hm, hm0]) (by simp [hk, hk0])

/-- Tents about the points of a finite set, thinner as `n` grows. -/
private def tents (F : Finset ℂ) (n : ℕ) (z : ℂ) : ℝ :=
  ‖fun f : ↥F => max 0 (1 - (n : ℝ) * ‖z - f‖)‖

private theorem continuous_tents (F : Finset ℂ) (n : ℕ) : Continuous (tents F n) :=
  continuous_norm.comp (continuous_pi fun f => by fun_prop)

private theorem tents_nonneg (F : Finset ℂ) (n : ℕ) (z : ℂ) : 0 ≤ tents F n z := norm_nonneg _

private theorem tents_le_one (F : Finset ℂ) (n : ℕ) (z : ℂ) : tents F n z ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun f => ?_
  rw [Real.norm_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (norm_nonneg (z - (f : ℂ)))
    linarith)

private theorem tents_eq_one {F : Finset ℂ} (n : ℕ) {z : ℂ} (hz : z ∈ F) : tents F n z = 1 := by
  refine le_antisymm (tents_le_one F n z) ?_
  have := norm_le_pi_norm (fun f : ↥F => max 0 (1 - (n : ℝ) * ‖z - f‖)) ⟨z, hz⟩
  simpa [tents] using this

private theorem tents_anti (F : Finset ℂ) {m n : ℕ} (h : m ≤ n) (z : ℂ) :
    tents F n z ≤ tents F m z := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun f => le_trans ?_
    (norm_le_pi_norm (fun f : ↥F => max 0 (1 - (m : ℝ) * ‖z - f‖)) f)
  rw [Real.norm_of_nonneg (le_max_left _ _), Real.norm_of_nonneg (le_max_left _ _)]
  exact max_le_max le_rfl (sub_le_sub_left (mul_le_mul_of_nonneg_right (by exact_mod_cast h)
    (norm_nonneg _)) _)

private theorem exists_tents_eq_zero {F : Finset ℂ} {z : ℂ} (hz : z ∉ F) :
    ∃ n, tents F n z = 0 := by
  obtain ⟨n, hn⟩ := ((Finset.eventually_all F).2 fun f hf => (tendsto_natCast_atTop_atTop
    (R := ℝ)).atTop_mul_const (norm_pos_iff.2 (sub_ne_zero.2 fun h : z = f => hz (h ▸ hf)))
      |>.eventually_ge_atTop 1).exists
  refine ⟨n, norm_eq_zero.2 (funext fun f => ?_)⟩
  exact max_eq_left (by linarith [hn f f.2])

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- A map of the plane times a line, regular, is regular along the plane. -/
private theorem injective_mfderiv_slice {f : ℂ × ℂ → M} {x : ℂ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) J f (x, 0))
    (h : Injective (mfderiv 𝓘(ℝ, ℂ × ℂ) J f (x, 0))) :
    Injective (mfderiv 𝓘(ℝ, ℂ) J (fun y => f (y, 0)) x) := by
  have hd : HasFDerivAt (fun y : ℂ => (y, (0 : ℂ)))
      ((ContinuousLinearMap.id ℝ ℂ).prod 0) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const (0 : ℂ) x)
  change Injective (mfderiv 𝓘(ℝ, ℂ) J (f ∘ fun y : ℂ => (y, (0 : ℂ))) x)
  rw [mfderiv_comp x hf hd.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hd.fderiv]
  exact h.comp fun a b hab => congrArg Prod.fst hab

namespace PlumbedDiscs

variable [CompleteSpace EM] [IsManifold J ∞ M] {ι : Type*} (D : PlumbedDiscs J M ι)

omit [CompleteSpace EM] [IsManifold J ∞ M] in
/-- The disc itself is smooth and regular where the thickening is. -/
theorem contMDiffAt_disc (i : ι) {x : ℂ} (hx : ‖x‖ < 2) :
    ContMDiffAt 𝓘(ℝ, ℂ) J ∞ (fun y => D.toFun i (y, 0)) x ∧
      Injective (mfderiv 𝓘(ℝ, ℂ) J (fun y => D.toFun i (y, 0)) x) := by
  have hp : ((x, 0) : ℂ × ℂ) ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) D.radius :=
    ⟨mem_ball_zero_iff.2 hx, by simpa using D.radius_pos⟩
  have hc := (D.contMDiffOn i).contMDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds hp)
  exact ⟨hc.comp x (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt,
    injective_mfderiv_slice (hc.mdifferentiableAt (by simp)) (D.bijective_mfderiv i _ hp).1⟩

end PlumbedDiscs

namespace TubedDiscs

variable {ι : Type*} (T : TubedDiscs J M ι) {pq : (ι × ℂ) × (ι × ℂ)}

/-- The images of the edges of the squares of the tori of a stage. -/
def grid (i : ι) : Set M :=
  ⋃ pq ∈ T.pairs, ⋃ (_ : pq.1.1 = i), (fun z => T.torus pq (z, 0)) '' squareEdge

/-- The two middle lines of a torus lie in the grid. -/
theorem mem_grid (h : pq ∈ T.pairs) {z : ℂ}
    (hz : (∃ m : ℤ, z.re = m + 1 / 2) ∨ ∃ m : ℤ, z.im = m + 1 / 2) :
    T.torus pq (z, 0) ∈ T.grid pq.1.1 := by
  refine mem_iUnion₂.2 ⟨pq, h, mem_iUnion.2 ⟨rfl, ?_⟩⟩
  set l : ℂ := (round z.re : ℂ) + (round z.im : ℂ) * I
  have hl : l ∈ gaussLattice :=
    mem_gaussLattice.2 ⟨⟨round z.re, by simp [l]⟩, round z.im, by simp [l]⟩
  refine ⟨z - l, ⟨?_, ?_, ?_⟩, ?_⟩
  · simpa [l] using abs_sub_round z.re
  · simpa [l] using abs_sub_round z.im
  · have key : ∀ x : ℝ, (∃ m : ℤ, x = m + 1 / 2) → |x - round x| = 1 / 2 := by
      rintro x ⟨m, rfl⟩
      have hr : round ((m : ℝ) + 1 / 2) = m + 1 := by
        rw [round_eq, show (m : ℝ) + 1 / 2 + 1 / 2 = ((m + 1 : ℤ) : ℝ) by push_cast; ring,
          Int.floor_intCast]
      rw [hr]
      push_cast
      rw [show (m : ℝ) + 1 / 2 - ((m : ℝ) + 1) = -(1 / 2) by ring, abs_neg]
      norm_num
    rcases hz with hz | hz
    · exact Or.inl (by simpa [l] using key _ hz)
    · exact Or.inr (by simpa [l] using key _ hz)
  · have := (T.isTube_torus pq h).apply_add hl (z - l) 0
    rw [sub_add_cancel] at this
    exact this.symm

private theorem squareEdge_subset_squareAbout : squareEdge ⊆ T.squareAbout 0 := fun z hz => by
  have hsq := mem_squareEdge_iff.1 hz
  refine ⟨mem_puncturedPlane T.tubeRadius_pos.2.2.le ?_ ?_, by simpa using hz.1,
    by simpa using hz.2.1⟩
  · linarith [squareNorm_le_norm z, T.tubeRadius_pos.2.2]
  · linarith [norm_le_squareNorm (z := z)]

/-- The grid lies on the punctured tori. -/
theorem grid_subset_stage (i : ι) : T.grid i ⊆ T.stage i := fun y hy => by
  simp only [grid, mem_iUnion, exists_prop] at hy
  obtain ⟨pq, h, hi, hy⟩ := hy
  exact T.mem_stage_iff.2 (Or.inr ⟨pq, h, hi, Or.inr
    (T.punctured_eq h 0 ▸ image_mono T.squareEdge_subset_squareAbout hy)⟩)

variable [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M]

/-- The kept disc squeezes onto the feet and an arc union through given points. -/
private theorem exists_squeezesOnto_keptImage (i : ι) (F : Finset ℂ) :
    ∃ A : Set ℂ, IsArcUnion 𝓘(ℝ, ℂ) A ∧ A ⊆ T.kept i ∧
      (∀ pq ∈ T.pairs, pq.1.1 = i → (sphere pq.1.2 T.tubeRadius ∩ A).Finite) ∧
      (∀ f ∈ F, f ∈ T.kept i →
        f ∈ A ∨ ∃ pq ∈ T.pairs, pq.1.1 = i ∧ ‖f - pq.1.2‖ = T.tubeRadius) ∧
      SqueezesOnto J (T.keptImage i) ((fun x => T.toFun i (x, 0)) '' (A ∪
        ⋃ pq ∈ T.pairs, ⋃ (_ : pq.1.1 = i), sphere pq.1.2 T.tubeRadius)) := by
  classical
  set P : Finset ℂ := (T.pairs.filter fun pq => pq.1.1 = i).image fun pq => pq.1.2 with hP
  have hk : T.kept i = keptDisc P T.tubeRadius := by
    ext x
    simp only [kept, keptDisc, hP, Finset.forall_mem_image, Finset.mem_filter, and_imp]
  have hfeet : (⋃ p ∈ P, sphere p T.tubeRadius) =
      ⋃ pq ∈ T.pairs, ⋃ (_ : pq.1.1 = i), sphere pq.1.2 T.tubeRadius := by
    ext x
    simp [hP]
  have hin : ∀ p ∈ P, ‖p‖ + T.tubeRadius < 1 := fun p hp => by
    obtain ⟨pq, hpq, rfl⟩ := Finset.mem_image.1 hp
    linarith [(T.norm_pairs pq (Finset.mem_filter.1 hpq).1).1, T.tubeRadius_lt_radius]
  have hsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 2 * T.tubeRadius < ‖p - q‖ := fun p hp q hq hne => by
    obtain ⟨pq, hpq, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨pq', hpq', rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨h, hi⟩ := Finset.mem_filter.1 hpq
    obtain ⟨h', hi'⟩ := Finset.mem_filter.1 hpq'
    linarith [(T.separated pq h pq' h').1 (hi.trans hi'.symm) fun e => hne (by rw [e]),
      T.tubeRadius_lt_radius]
  obtain ⟨L, ⟨-, hLk, -, hLF, A, hA, hL, hfin⟩, hsq⟩ :=
    exists_isDiscSpine F T.tubeRadius_pos.1.le hin hsep
  refine ⟨A, hA, fun x hx => hk.symm ▸ hLk (hL ▸ Or.inr hx), fun pq h hi =>
    hfin _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨h, hi⟩)), fun f hf hfk => ?_, ?_⟩
  · rcases hL ▸ hLF f hf (hk ▸ hfk) with h | h
    · obtain ⟨pq, h, hi, hx⟩ : ∃ pq ∈ T.pairs, pq.1.1 = i ∧ f ∈ sphere pq.1.2 T.tubeRadius := by
        rw [hfeet] at h
        simpa using h
      exact Or.inr ⟨pq, h, hi, by rwa [mem_sphere, dist_eq_norm] at hx⟩
    · exact Or.inl h
  · have himg : ∀ B : Set ℂ, T.toFun i '' (B ×ˢ ({0} : Set ℂ)) =
        (fun x => T.toFun i (x, 0)) '' B := fun B => by
      rw [prod_singleton, image_image]
    have h0 : ‖(0 : ℂ)‖ < T.radius := by simpa using T.radius_pos
    have := hsq.image_of_injOn ((isCompact_keptDisc P T.tubeRadius).prod isCompact_singleton)
      (q := T.toFun i) (by
        rintro ⟨x, _⟩ ⟨hx, rfl⟩ ⟨y, _⟩ ⟨hy, rfl⟩ he
        exact Prod.ext (T.eq_of_kept (hk.symm ▸ hx) (hk.symm ▸ hy) he).2 rfl)
      (isOpen_ball.prod isOpen_ball)
      (fun z hz => ⟨mem_ball_zero_iff.2 (hz.1.1.trans_lt one_lt_two), by
        rw [show z.2 = 0 from hz.2]; simpa using T.radius_pos⟩)
      (fun z hz => T.toPlumbedDiscs.isLocalDiffeomorphAt_toFun i hz) (prod_mono hLk subset_rfl)
    rw [himg, himg, hL, hfeet, union_comm, ← hk] at this
    exact this

/-- The parameters left by the squeeze of a tube: its top and the segments over `Fc`. -/
private def tubeSpine (Fc : Finset ℂ) : Set (ℂ × ℝ) :=
  {k | k ∈ T.tubeDomain ∧ (k.2 = T.height ∨ k.1 ∈ Fc)}

/-- A tube squeezes onto its top and segments. -/
private theorem squeezesOnto_tube (h : pq ∈ T.pairs) (Fc : Finset ℂ) :
    SqueezesOnto J (T.tube pq) (T.tubePoint pq '' T.tubeSpine Fc) := by
  set S : Set (ℂ × ℂ) := (fun k : ℂ × ℝ => (pq.1.2 + k.1, (k.2 : ℂ))) '' T.tubeDomain with hS
  have hScpt : IsCompact S :=
    ((isCompact_sphere 0 _).prod isCompact_Icc).image (by fun_prop)
  have key := squeezesOnto_of_distance (E := ℂ × ℂ)
    (P := fun r z => (z.1, z.2 + (r : ℂ))) (v := fun _ => (0, 1)) contDiff_const
    (fun z => by simp)
    (fun z => contDiff_const.prodMk (contDiff_const.add Complex.ofRealCLM.contDiff))
    (fun r z => (hasDerivAt_const r z.1).prodMk
      (by simpa using ((hasDerivAt_id r).ofReal_comp.const_add z.2)))
    hScpt (dn := fun n z => T.height - z.2.re - T.height * tents Fc n (z.1 - pq.1.2))
    (fun n => (continuous_const.sub (continuous_re.comp continuous_snd)).sub
      (continuous_const.mul ((continuous_tents Fc n).comp
        (continuous_fst.sub continuous_const))))
    (fun m n hmn z => sub_le_sub_left
      (mul_le_mul_of_nonneg_left (tents_anti Fc hmn _) T.height_pos.1.le) _)
    (fun n z hz r hr => by
      obtain ⟨⟨a, t⟩, ⟨ha, ht⟩, rfl⟩ := hz
      simp only [add_sub_cancel_left, Complex.ofReal_re] at hr ⊢
      refine ⟨⟨(a, t + r), ⟨ha, by linarith [ht.1, hr.1],
        by linarith [hr.2, mul_nonneg T.height_pos.1.le (tents_nonneg Fc n a)]⟩, by simp⟩, ?_⟩
      simp only [Complex.add_re, Complex.ofReal_re]
      ring)
  have hL : {z | z ∈ S ∧ ∀ n : ℕ, T.height - z.2.re - T.height * tents Fc n (z.1 - pq.1.2) ≤ 0} =
      (fun k : ℂ × ℝ => (pq.1.2 + k.1, (k.2 : ℂ))) '' T.tubeSpine Fc := by
    ext z
    constructor
    · rintro ⟨⟨⟨a, t⟩, ⟨ha, ht⟩, rfl⟩, hz⟩
      refine ⟨(a, t), ⟨⟨ha, ht⟩, or_iff_not_imp_right.2 fun haF => ?_⟩, rfl⟩
      obtain ⟨n, hn⟩ := exists_tents_eq_zero haF
      have := hz n
      simp only [add_sub_cancel_left, Complex.ofReal_re, hn, mul_zero, sub_zero] at this
      exact le_antisymm ht.2 (by linarith)
    · rintro ⟨⟨a, t⟩, ⟨hat, hor⟩, rfl⟩
      refine ⟨⟨(a, t), hat, rfl⟩, fun n => ?_⟩
      simp only [add_sub_cancel_left, Complex.ofReal_re]
      rcases hor with hth | haF
      · dsimp only at hth
        subst hth
        linarith [mul_nonneg T.height_pos.1.le (tents_nonneg Fc n a)]
      · rw [tents_eq_one n haF]
        linarith [hat.2.1]
  rw [hL] at key
  have hbox : ∀ z ∈ S, z ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) T.radius := by
    rintro _ ⟨⟨a, t⟩, ⟨ha, ht⟩, rfl⟩
    exact T.mk_mem_domain (PlumbedDiscs.add_mem_closedBall_fst h
      ((mem_sphere_zero_iff_norm.1 ha).trans_lt T.tubeRadius_lt_radius))
      (T.norm_ofReal_lt_radius ht)
  have hinj : InjOn (T.toFun pq.1.1) S := by
    rintro _ ⟨k, hk, rfl⟩ _ ⟨k', hk', rfl⟩ he
    rw [T.injOn_tubePoint h hk hk' he]
  have := key.image_of_injOn hScpt hinj (isOpen_ball.prod isOpen_ball) hbox
    (fun z hz => T.toPlumbedDiscs.isLocalDiffeomorphAt_toFun pq.1.1 hz)
    (image_mono fun k hk => hk.1)
  rwa [image_image, image_image] at this

/-- The direction of a point, at the radius of the puncture. -/
private def direction (z : ℂ) : ℂ := (T.tubeRadius / max ‖z‖ (T.tubeRadius / 2)) • z

/-- The parameters left by the squeeze of a punctured torus. -/
private def torusSpine (Fc : Finset ℂ) : Set ℂ :=
  {z | z ∈ T.squareAbout 0 ∧ (squareNorm z = 1 / 2 ∨ T.direction z ∈ Fc)}

omit [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M] in
private theorem mem_squareAbout_zero {z : ℂ} :
    z ∈ T.squareAbout 0 ↔ T.tubeRadius ≤ ‖z‖ ∧ squareNorm z ≤ 1 / 2 := by
  simp only [squareAbout, mem_inter_iff, mem_ofPred_eq, sub_zero, squareNorm, max_le_iff]
  refine ⟨fun h => ⟨by simpa using h.1 0 gaussLattice.zero_mem, h.2⟩, fun h => ⟨?_, h.2⟩⟩
  refine mem_puncturedPlane T.tubeRadius_pos.2.2.le h.1 ?_
  have : squareNorm z ≤ 1 / 2 := max_le h.2.1 h.2.2
  linarith [norm_le_squareNorm (z := z)]

omit [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M] in
private theorem direction_of_le {z : ℂ} (hz : T.tubeRadius ≤ ‖z‖) :
    T.direction z = (T.tubeRadius / ‖z‖) • z := by
  rw [direction, max_eq_left (by linarith [T.tubeRadius_pos.1])]

omit [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M] in
private theorem direction_smul {z : ℂ} (hz : T.tubeRadius ≤ ‖z‖) {r : ℝ} (hr : 1 ≤ r) :
    T.direction (r • z) = T.direction z := by
  have hn : ‖r • z‖ = r * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg (by linarith)]
  have hz0 : 0 < ‖z‖ := T.tubeRadius_pos.1.trans_le hz
  rw [T.direction_of_le hz, T.direction_of_le (hn.symm ▸ hz.trans (le_mul_of_one_le_left hz0.le hr)),
    hn, smul_smul]
  congr 1
  field_simp

/-- A punctured torus squeezes onto the edge of its square and radial segments. -/
private theorem squeezesOnto_punctured (h : pq ∈ T.pairs) (Fc : Finset ℂ) :
    SqueezesOnto J (T.punctured pq) ((fun z => T.torus pq (z, 0)) '' T.torusSpine Fc) := by
  set ε := T.tubeRadius with hε
  have hε0 : 0 < ε := T.tubeRadius_pos.1
  have hε4 : ε < 1 / 4 := T.tubeRadius_pos.2.2
  set S : Set (ℂ × ℂ) := T.squareAbout 0 ×ˢ ({0} : Set ℂ) with hS
  have hScpt : IsCompact S := (T.isCompact_squareAbout 0).prod isCompact_singleton
  set N : ℂ → ℝ := fun z => max (squareNorm z) (ε / 2) with hN
  have hNpos : ∀ z, 0 < N z := fun z => lt_max_of_lt_right (half_pos hε0)
  have hsqS : ∀ z ∈ T.squareAbout 0, ε / 2 ≤ squareNorm z := fun z hz => by
    linarith [norm_le_squareNorm (z := z), (T.mem_squareAbout_zero.1 hz).1]
  have hlogε : Real.log ε < 0 := Real.log_neg hε0 (by linarith)
  have hlog : ∀ z ∈ T.squareAbout 0, Real.log ε ≤ Real.log (2 * N z) := fun z hz =>
    Real.log_le_log hε0 (by linarith [le_max_right (squareNorm z) (ε / 2)])
  have key := squeezesOnto_of_distance (E := ℂ × ℂ)
    (P := fun r z => (Real.exp r • z.1, z.2)) (v := fun z => (z.1, 0))
    (contDiff_fst.prodMk contDiff_const) (fun z => by simp)
    (fun z => (Real.contDiff_exp.smul contDiff_const).prodMk contDiff_const)
    (fun r z => ((Real.hasDerivAt_exp r).smul_const z.1).prodMk (hasDerivAt_const r z.2))
    hScpt (dn := fun n z => -Real.log (2 * N z.1) + Real.log ε * tents Fc n (T.direction z.1))
    (fun n => ((Continuous.log ((continuous_const.mul
        ((continuous_squareNorm.comp continuous_fst).max continuous_const)))
        fun z => (mul_pos two_pos (hNpos z.1)).ne').neg).add
      (continuous_const.mul ((continuous_tents Fc n).comp
        (((continuous_const.div ((continuous_norm.comp continuous_fst).max continuous_const)
          fun z => (lt_max_of_lt_right (half_pos hε0)).ne').smul continuous_fst)))))
    (fun m n hmn z => add_le_add le_rfl
      (mul_le_mul_of_nonpos_left (tents_anti Fc hmn _) hlogε.le))
    (fun n z hz r hr => by
      obtain ⟨hzS, hz2⟩ := hz
      obtain ⟨hzn, hzsq⟩ := T.mem_squareAbout_zero.1 hzS
      have he1 : 1 ≤ Real.exp r := Real.one_le_exp hr.1
      have hnz : N z.1 = squareNorm z.1 := max_eq_left (hsqS _ hzS)
      have hsq0 : 0 < squareNorm z.1 := (half_pos hε0).trans_le (hsqS _ hzS)
      have hsm := squareNorm_smul (Real.exp_pos r).le z.1
      have hle : Real.exp r * squareNorm z.1 ≤ 1 / 2 := by
        have h2 : r ≤ -Real.log (2 * N z.1) := le_trans hr.2 (add_le_of_nonpos_right
          (mul_nonpos_of_nonpos_of_nonneg hlogε.le (tents_nonneg _ _ _)))
        rw [hnz] at h2
        have h3 := Real.exp_le_exp.2 h2
        rw [Real.exp_neg, Real.exp_log (by positivity)] at h3
        rw [le_inv_comm₀ (Real.exp_pos r) (by positivity)] at h3
        calc Real.exp r * squareNorm z.1 = Real.exp r * (2 * squareNorm z.1) / 2 := by ring
          _ ≤ Real.exp r * (Real.exp r)⁻¹ / 2 := by gcongr
          _ = 1 / 2 := by rw [mul_inv_cancel₀ (Real.exp_pos r).ne']
      have hmem : Real.exp r • z.1 ∈ T.squareAbout 0 := T.mem_squareAbout_zero.2 ⟨by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos r).le]
        exact hzn.trans (le_mul_of_one_le_left (norm_nonneg _) he1), hsm.symm ▸ hle⟩
      refine ⟨⟨hmem, hz2⟩, ?_⟩
      dsimp only
      rw [T.direction_smul hzn he1, hnz,
        show N (Real.exp r • z.1) = Real.exp r * squareNorm z.1 from
          (max_eq_left (hsqS _ hmem)).trans hsm,
        mul_left_comm, Real.log_mul (Real.exp_pos r).ne' (by positivity), Real.log_exp]
      ring)
  have hL : {z | z ∈ S ∧ ∀ n : ℕ,
      -Real.log (2 * N z.1) + Real.log ε * tents Fc n (T.direction z.1) ≤ 0} =
      T.torusSpine Fc ×ˢ ({0} : Set ℂ) := by
    ext ⟨z, w⟩
    constructor
    · rintro ⟨⟨hz, hw⟩, hall⟩
      refine ⟨⟨hz, or_iff_not_imp_right.2 fun hzF => ?_⟩, hw⟩
      obtain ⟨n, hn⟩ := exists_tents_eq_zero hzF
      have h1 := hall n
      simp only [hn, mul_zero, add_zero, neg_nonpos] at h1
      refine le_antisymm (T.mem_squareAbout_zero.1 hz).2 ?_
      rw [Real.log_nonneg_iff (mul_pos two_pos (hNpos z)), hN] at h1
      dsimp only at h1
      rw [max_eq_left (hsqS z hz)] at h1
      linarith
    · rintro ⟨⟨hz, hor⟩, hw⟩
      refine ⟨⟨hz, hw⟩, fun n => ?_⟩
      dsimp only
      rcases hor with hh | hF
      · rw [show N z = 1 / 2 from (max_eq_left (hsqS z hz)).trans hh]
        norm_num
        exact mul_nonpos_of_nonpos_of_nonneg hlogε.le (tents_nonneg _ _ _)
      · rw [tents_eq_one n hF]
        linarith [hlog z hz]
  rw [hL] at key
  set W : Set (ℂ × ℂ) := {z | squareNorm z.1 < 1 / 2} with hW
  have hWo : IsOpen W := isOpen_lt (continuous_squareNorm.comp continuous_fst) continuous_const
  have htube := T.isTube_torus pq h
  have hback : ∀ z ∈ W, ∀ z' : ℂ × ℂ, squareNorm z'.1 ≤ 1 / 2 →
      T.torus pq z = T.torus pq z' → z = z' := fun z hz z' hz' he => by
    obtain ⟨h2, hl⟩ := (htube.eq_iff z z').1 he
    have h0 := eq_zero_of_squareNorm hl hz (by rwa [add_sub_cancel])
    exact Prod.ext (sub_eq_zero.1 h0).symm h2
  have := key.image (q := T.torus pq) isOpen_univ hWo
    (fun z _ => htube.isLocalDiffeomorphAt z) (subset_univ _)
    (fun z hz z' hz' he => hback z hz z' (le_of_lt hz') he)
    (prod_mono (fun z hz => hz.1) subset_rfl) (subset_univ _)
    (fun z hz => (T.mem_squareAbout_zero.1 hz.1.1).2.lt_of_ne fun he =>
      hz.2 (mk_mem_prod (⟨hz.1.1, Or.inl he⟩ : z.1 ∈ T.torusSpine Fc) hz.1.2))
    (fun z hz hzL => by
      obtain ⟨z', hz', he⟩ := hzL
      rw [hback z hz z' (T.mem_squareAbout_zero.1 hz'.1.1).2 he.symm]
      exact hz')
  rw [prod_singleton, prod_singleton, image_image, image_image, ← T.punctured_eq h 0] at this
  exact this

/-- The radial segments from the points of `Fc` to the edge of the square. -/
private def spokes (Fc : Finset ℂ) : Set ℂ :=
  ⋃ f ∈ Fc, segment ℝ f ((1 / (2 * squareNorm f) : ℝ) • f)

omit [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M] in
/-- The torus is left with the edge and the spokes. -/
private theorem torusSpine_eq (Fc : Finset ℂ) (hFc : ∀ f ∈ Fc, ‖f‖ = T.tubeRadius) :
    T.torusSpine Fc = squareEdge ∪ spokes Fc := by
  have hε0 : 0 < T.tubeRadius := T.tubeRadius_pos.1
  have hseg : ∀ f ∈ Fc, ∀ z, z ∈ segment ℝ f ((1 / (2 * squareNorm f) : ℝ) • f) ↔
      ∃ s : ℝ, 1 ≤ s ∧ s * squareNorm f ≤ 1 / 2 ∧ z = s • f := fun f hf z => by
    have hfn := hFc f hf
    have hsq0 : 0 < squareNorm f := by linarith [norm_le_squareNorm (z := f)]
    have hb : 1 < 1 / (2 * squareNorm f) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith [squareNorm_le_norm f, T.tubeRadius_pos.2.2]
    rw [segment_eq_image']
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      refine ⟨1 + θ * (1 / (2 * squareNorm f) - 1), by nlinarith [hθ.1], ?_, ?_⟩
      · rw [← le_div_iff₀ hsq0, div_div]
        nlinarith [hθ.2]
      · rw [add_smul, one_smul, mul_smul, sub_smul, one_smul]
    · rintro ⟨s, hs1, hs2, rfl⟩
      refine ⟨(s - 1) / (1 / (2 * squareNorm f) - 1),
        ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 ?_⟩, ?_⟩
      · rw [sub_le_sub_iff_right, le_div_iff₀ (by positivity)]
        linarith
      · dsimp only
        rw [smul_sub, smul_smul, ← sub_smul, ← mul_sub_one,
          div_mul_cancel₀ _ (by linarith : 1 / (2 * squareNorm f) - 1 ≠ 0), sub_smul, one_smul,
          add_sub_cancel]
  ext z
  simp only [torusSpine, spokes, mem_ofPred_eq, mem_union, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨hz, he | hd⟩
    · exact Or.inl (mem_squareEdge_iff.2 he)
    · obtain ⟨hzn, hzsq⟩ := T.mem_squareAbout_zero.1 hz
      refine Or.inr ⟨_, hd, (hseg _ hd z).2 ⟨‖z‖ / T.tubeRadius, (one_le_div hε0).2 hzn, ?_, ?_⟩⟩
      · rw [← squareNorm_smul (by positivity)]
        rwa [T.direction_of_le hzn, smul_smul, div_mul_div_cancel₀ hε0.ne',
          div_self (by linarith : ‖z‖ ≠ 0), one_smul]
      · rw [T.direction_of_le hzn, smul_smul, div_mul_div_cancel₀ hε0.ne',
          div_self (by linarith : ‖z‖ ≠ 0), one_smul]
  · rintro (he | ⟨f, hf, hzf⟩)
    · exact ⟨T.squareEdge_subset_squareAbout he, Or.inl (mem_squareEdge_iff.1 he)⟩
    · obtain ⟨s, hs1, hs2, rfl⟩ := (hseg f hf z).1 hzf
      have hfn := hFc f hf
      have hn : T.tubeRadius ≤ ‖f‖ := hfn.ge
      refine ⟨T.mem_squareAbout_zero.2 ⟨?_, ?_⟩, Or.inr ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (by linarith), hfn]
        exact le_mul_of_one_le_left hε0.le hs1
      · rwa [squareNorm_smul (by linarith)]
      · rw [T.direction_smul hn hs1, T.direction_of_le hn, hfn, div_self hε0.ne', one_smul]
        exact hf

omit [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M] in
/-- A spoke runs inside the punctured square in its direction, to the edge. -/
private theorem mem_spokes {Fc : Finset ℂ} (hFc : ∀ f ∈ Fc, ‖f‖ = T.tubeRadius) {f z : ℂ}
    (hf : f ∈ Fc) (hz : z ∈ segment ℝ f ((1 / (2 * squareNorm f) : ℝ) • f)) :
    squareNorm z ≤ 1 / 2 ∧ T.direction z = f ∧
      (squareNorm z = 1 / 2 →
        z ∈ (fun f : ℂ => (1 / (2 * squareNorm f) : ℝ) • f) '' (Fc : Set ℂ)) := by
  have hε0 : 0 < T.tubeRadius := T.tubeRadius_pos.1
  have hfn := hFc f hf
  have hsq0 : 0 < squareNorm f := by linarith [norm_le_squareNorm (z := f)]
  rw [segment_eq_image'] at hz
  obtain ⟨θ, hθ, rfl⟩ := hz
  have hb : 1 < 1 / (2 * squareNorm f) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith [squareNorm_le_norm f, T.tubeRadius_pos.2.2]
  set b := 1 / (2 * squareNorm f) with hbdef
  have he : f + θ • (b • f - f) = (1 + θ * (b - 1)) • f := by
    rw [add_smul, one_smul, mul_smul, sub_smul, one_smul]
  have hs1 : 1 ≤ 1 + θ * (b - 1) := by nlinarith [hθ.1]
  have hbs : b * squareNorm f = 1 / 2 := by rw [hbdef]; field_simp
  simp only [he]
  refine ⟨?_, ?_, fun hh => ⟨f, hf, ?_⟩⟩
  · rw [squareNorm_smul (by linarith), ← hbs]
    exact mul_le_mul_of_nonneg_right (by nlinarith [hθ.2]) hsq0.le
  · rw [T.direction_smul hfn.ge hs1, T.direction_of_le hfn.ge, hfn, div_self hε0.ne', one_smul]
  · rw [squareNorm_smul (by linarith), ← hbs] at hh
    rw [mul_right_cancel₀ hsq0.ne' hh]

/-- The segments of a tube over `Fc`. -/
private def verticals (pq : (ι × ℂ) × (ι × ℂ)) (Fc : Finset ℂ) : Set M :=
  T.tubePoint pq '' ((Fc : Set ℂ) ×ˢ Icc 0 T.height)

/-- The images of the spokes on a torus. -/
private def spokeImage (pq : (ι × ℂ) × (ι × ℂ)) (Fc : Finset ℂ) : Set M :=
  (fun z => T.torus pq (z, 0)) '' spokes Fc

omit [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M] in
private theorem mem_tubeDomain {Fc : Finset ℂ} (hFc : ∀ f ∈ Fc, ‖f‖ = T.tubeRadius)
    {k : ℂ × ℝ} (hk : k ∈ (Fc : Set ℂ) ×ˢ Icc 0 T.height) : k ∈ T.tubeDomain :=
  ⟨mem_sphere_zero_iff_norm.2 (hFc k.1 hk.1), hk.2⟩

omit [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M] in
private theorem verticals_subset {Fc : Finset ℂ} (hFc : ∀ f ∈ Fc, ‖f‖ = T.tubeRadius) :
    T.verticals pq Fc ⊆ T.tube pq :=
  image_mono fun _ => T.mem_tubeDomain hFc

omit [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M] in
private theorem spokeImage_subset (h : pq ∈ T.pairs) {Fc : Finset ℂ}
    (hFc : ∀ f ∈ Fc, ‖f‖ = T.tubeRadius) : T.spokeImage pq Fc ⊆ T.punctured pq := by
  rw [T.punctured_eq h 0]
  refine image_mono fun z hz => ?_
  exact ((Set.ext_iff.1 (T.torusSpine_eq Fc hFc) z).2 (Or.inr hz)).1

omit [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M] in
private theorem tubePoint_height (h : pq ∈ T.pairs) {a : ℂ} (ha : ‖a‖ = T.tubeRadius) :
    T.tubePoint pq (a, T.height) = T.torus pq (a, 0) := by
  rw [T.torus_eq pq h a 0 ha.le (by simpa using T.tubeRadius_pos.1.le), add_zero]
  rfl

omit [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M] in
/-- The segments of a tube form an arc union. -/
private theorem isArcUnion_verticals (h : pq ∈ T.pairs) {Fc : Finset ℂ}
    (hFc : ∀ f ∈ Fc, ‖f‖ = T.tubeRadius) : IsArcUnion J (T.verticals pq Fc) := by
  set G : ℂ → Set (ℂ × ℂ) := fun f =>
    segment ℝ ((pq.1.2 + f, 0) : ℂ × ℂ) (pq.1.2 + f, (T.height : ℂ)) with hG
  have hG' : ∀ f, G f = (fun t : ℝ => ((pq.1.2 + f, (t : ℂ)) : ℂ × ℂ)) '' Icc 0 T.height := by
    intro f
    simp only [hG, segment_eq_image']
    ext z
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      exact ⟨θ * T.height, ⟨mul_nonneg hθ.1 T.height_pos.1.le,
        mul_le_of_le_one_left T.height_pos.1.le hθ.2⟩, by simp⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t / T.height, ⟨div_nonneg ht.1 T.height_pos.1.le,
        (div_le_one T.height_pos.1).2 ht.2⟩, by simp [T.height_pos.1.ne']⟩
  have hU : IsArcUnion 𝓘(ℝ, ℂ × ℂ) (⋃ f ∈ Fc, G f) :=
    IsArcUnion.biUnion _ (fun f _ => isArcUnion_segment _ _) fun f _ f' _ hne => by
      refine finite_empty.subset ?_
      rw [hG', hG']
      rintro _ ⟨⟨t, -, rfl⟩, t', -, he⟩
      exact (hne (add_left_cancel (congrArg Prod.fst he)).symm).elim
  have hmemU : ∀ z ∈ ⋃ f ∈ Fc, G f, ∃ k ∈ (Fc : Set ℂ) ×ˢ Icc 0 T.height,
      ((pq.1.2 + k.1, (k.2 : ℂ)) : ℂ × ℂ) = z := fun z hz => by
    obtain ⟨f, hf, hz⟩ := mem_iUnion₂.1 hz
    rw [hG'] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    exact ⟨(f, t), ⟨hf, ht⟩, rfl⟩
  have hbox : ∀ z ∈ ⋃ f ∈ Fc, G f, z ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) T.radius := by
    intro z hz
    obtain ⟨⟨f, t⟩, ⟨hf, ht⟩, rfl⟩ := hmemU z hz
    exact T.mk_mem_domain (PlumbedDiscs.add_mem_closedBall_fst h
      ((hFc f hf).trans_lt T.tubeRadius_lt_radius)) (T.norm_ofReal_lt_radius ht)
  have := hU.image (q := T.toFun pq.1.1)
    (fun z hz => (T.contMDiffOn _).contMDiffAt
      ((isOpen_ball.prod isOpen_ball).mem_nhds (hbox z hz)))
    (fun z hz => (T.bijective_mfderiv _ z (hbox z hz)).1)
    (finite_empty.subset fun z ⟨hz, z', hz', hne, he⟩ => by
      obtain ⟨k, hk, rfl⟩ := hmemU z hz
      obtain ⟨k', hk', rfl⟩ := hmemU z' hz'
      rw [T.injOn_tubePoint h (T.mem_tubeDomain hFc hk') (T.mem_tubeDomain hFc hk) he] at hne
      exact (hne rfl).elim)
  convert this using 1
  simp only [verticals, hG', image_iUnion₂, image_image]
  ext y
  simp only [mem_image, mem_iUnion, Prod.exists, mem_prod, Finset.mem_coe, exists_prop]
  exact ⟨fun ⟨a, t, ⟨ha, ht⟩, he⟩ => ⟨a, ha, t, ht, he⟩,
    fun ⟨a, ha, t, ht, he⟩ => ⟨a, t, ⟨ha, ht⟩, he⟩⟩

omit [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M] in
/-- The spokes on a torus form an arc union. -/
private theorem isArcUnion_spokeImage (h : pq ∈ T.pairs) {Fc : Finset ℂ}
    (hFc : ∀ f ∈ Fc, ‖f‖ = T.tubeRadius) : IsArcUnion J (T.spokeImage pq Fc) := by
  have htube := T.isTube_torus pq h
  have hU : IsArcUnion 𝓘(ℝ, ℂ) (spokes Fc) :=
    IsArcUnion.biUnion _ (fun f _ => isArcUnion_segment _ _) fun f hf f' hf' hne =>
      finite_empty.subset fun z hz =>
        (hne ((T.mem_spokes hFc hf hz.1).2.1.symm.trans (T.mem_spokes hFc hf' hz.2).2.1)).elim
  refine hU.image
    (fun z _ => htube.contMDiff.contMDiffAt.comp z
      (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt)
    (fun z _ => injective_mfderiv_slice (htube.contMDiff.mdifferentiableAt (by simp))
      (htube.bijective_mfderiv _).1)
    ((Fc.finite_toSet.image fun f : ℂ => (1 / (2 * squareNorm f) : ℝ) • f).subset
      fun z ⟨hz, z', hz', hne, he⟩ => ?_)
  obtain ⟨f, hf, hzf⟩ := mem_iUnion₂.1 hz
  obtain ⟨f', hf', hzf'⟩ := mem_iUnion₂.1 hz'
  obtain ⟨hsq, -, hend⟩ := T.mem_spokes hFc hf hzf
  refine hend (hsq.eq_of_not_lt fun hlt => hne ?_)
  have h0 := eq_zero_of_squareNorm ((htube.eq_iff _ _).1 he.symm).2 hlt
    (by rw [add_sub_cancel]; exact (T.mem_spokes hFc hf' hzf').1)
  exact sub_eq_zero.1 h0

/-- The pairs whose first sheet is the disc `i`. -/
private def pairsOf (i : ι) : Finset ((ι × ℂ) × (ι × ℂ)) :=
  open Classical in T.pairs.filter fun pq => pq.1.1 = i

omit [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M] in
private theorem mem_pairsOf {i : ι} : pq ∈ T.pairsOf i ↔ pq ∈ T.pairs ∧ pq.1.1 = i := by
  simp [pairsOf]

omit [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M] in
private theorem stage_eq (i : ι) : T.stage i = T.keptImage i ∪
    ((⋃ pq ∈ T.pairsOf i, T.tube pq) ∪ ⋃ pq ∈ T.pairsOf i, T.punctured pq) := by
  ext y
  simp only [T.mem_stage_iff, mem_union, mem_iUnion, T.mem_pairsOf, keptImage, mem_image,
    exists_prop, and_or_left, exists_or, and_assoc]

omit [CompleteSpace EM] [IsManifold J ∞ M] in
/-- The first step: the kept disc has gone to the feet and arcs. -/
private theorem squeezesOnto_kept_step {i : ι} {A : Set ℂ} (hAk : A ⊆ T.kept i)
    (hsq : SqueezesOnto J (T.keptImage i) ((fun x => T.toFun i (x, 0)) '' (A ∪
      ⋃ pq ∈ T.pairs, ⋃ (_ : pq.1.1 = i), sphere pq.1.2 T.tubeRadius))) :
    SqueezesOnto J (T.stage i) ((fun x => T.toFun i (x, 0)) '' A ∪
      ((⋃ pq ∈ T.pairsOf i, T.tube pq) ∪ ⋃ pq ∈ T.pairsOf i, T.punctured pq)) := by
  set q : ℂ → M := fun x => T.toFun i (x, 0) with hq
  set feet := ⋃ pq ∈ T.pairs, ⋃ (_ : pq.1.1 = i), sphere pq.1.2 T.tubeRadius with hfeet
  set R₂ := ⋃ pq ∈ T.pairsOf i, T.tube pq with hR₂
  set R₃ := ⋃ pq ∈ T.pairsOf i, T.punctured pq with hR₃
  have hR : IsCompact (R₂ ∪ R₃) :=
    ((T.pairsOf i).isCompact_biUnion fun pq h => T.isCompact_tube (T.mem_pairsOf.1 h).1).union
      ((T.pairsOf i).isCompact_biUnion fun pq h =>
        T.isCompact_punctured (T.mem_pairsOf.1 h).1)
  have hfeetR : q '' feet ⊆ R₂ := by
    rintro _ ⟨x, hx, rfl⟩
    simp only [hfeet, mem_iUnion, exists_prop] at hx
    obtain ⟨pq, h, rfl, hx⟩ := hx
    rw [mem_sphere, dist_eq_norm] at hx
    exact mem_iUnion₂.2 ⟨pq, T.mem_pairsOf.2 ⟨h, rfl⟩, (x - pq.1.2, 0),
      ⟨mem_sphere_zero_iff_norm.2 hx, left_mem_Icc.2 T.height_pos.1.le⟩, by simp [hq]⟩
  have hfeetk : feet ⊆ T.kept i := fun x hx => by
    simp only [hfeet, mem_iUnion, exists_prop] at hx
    obtain ⟨pq, h, rfl, hx⟩ := hx
    rw [mem_sphere, dist_eq_norm] at hx
    simpa using T.foot_mem_kept h hx
  have := hsq.union (SqueezesOnto.refl (J := J) (R₂ ∪ R₃))
    (image_mono (union_subset hAk hfeetk)) subset_rfl
    ((T.isCompact_kept i).image_of_continuousOn (T.continuousOn_kept i)).isClosed hR.isClosed
    ?_ (by simp)
  · rw [T.stage_eq]
    convert this using 1
    rw [image_union, union_assoc, ← union_assoc (q '' feet), union_eq_right.2 hfeetR]
  rw [disjoint_left]
  rintro _ ⟨⟨x, hx, rfl⟩, hn⟩ hR
  simp only [hR₂, hR₃, mem_union, mem_iUnion, exists_prop] at hR
  rcases hR with ⟨pq, h, ⟨a, t⟩, ⟨ha, ht⟩, he⟩ | ⟨pq, h, z, hz, he⟩
  · obtain ⟨hi, rfl, -⟩ := T.eq_of_kept_tube (T.mem_pairsOf.1 h).1 hx
      (mem_sphere_zero_iff_norm.1 ha) ht he.symm
    refine hn ⟨pq.1.2 + a, Or.inr ?_, rfl⟩
    simp only [hfeet, mem_iUnion, exists_prop]
    exact ⟨pq, (T.mem_pairsOf.1 h).1, hi.symm, by simpa [mem_sphere, dist_eq_norm] using ha⟩
  · exact T.kept_ne_punctured (T.mem_pairsOf.1 h).1 hx hz he.symm

variable {Fc : (ι × ℂ) × (ι × ℂ) → Finset ℂ}

/-- The second step: the tubes have gone up. -/
private theorem squeezesOnto_tube_step {i : ι} {A : Set ℂ} (hA : IsCompact A)
    (hAk : A ⊆ T.kept i) (hFc : ∀ pq, ∀ f ∈ Fc pq, ‖f‖ = T.tubeRadius)
    (hend : ∀ pq ∈ T.pairsOf i, ∀ a : ℂ, ‖a‖ = T.tubeRadius → pq.1.2 + a ∈ A → a ∈ Fc pq) :
    SqueezesOnto J ((fun x => T.toFun i (x, 0)) '' A ∪
        ((⋃ pq ∈ T.pairsOf i, T.tube pq) ∪ ⋃ pq ∈ T.pairsOf i, T.punctured pq))
      ((⋃ pq ∈ T.pairsOf i, T.punctured pq) ∪ ((fun x => T.toFun i (x, 0)) '' A ∪
        ⋃ pq ∈ T.pairsOf i, T.verticals pq (Fc pq))) := by
  set s := T.pairsOf i
  set A₁ := (fun x => T.toFun i (x, 0)) '' A
  set R₂ := ⋃ pq ∈ s, T.tube pq
  set R₃ := ⋃ pq ∈ s, T.punctured pq
  have hs : ∀ {pq}, pq ∈ s → pq ∈ T.pairs := fun h => (T.mem_pairsOf.1 h).1
  have hA₁ : IsCompact A₁ := hA.image_of_continuousOn ((T.continuousOn_kept i).mono hAk)
  have h2 : SqueezesOnto J R₂ (⋃ pq ∈ s, T.tubePoint pq '' T.tubeSpine (Fc pq)) :=
    SqueezesOnto.biUnion s (fun pq h => T.squeezesOnto_tube (hs h) (Fc pq))
      (fun pq _ => image_mono fun k hk => hk.1)
      (fun pq h => (T.isCompact_tube (hs h)).isClosed) fun pq h pq' h' hne =>
        disjoint_left.2 fun y hy hy' =>
          hne (T.eq_of_mem_tube_or_punctured (hs h) (hs h') (Or.inl hy.1) (Or.inl hy'))
  have := h2.union (SqueezesOnto.refl (J := J) (A₁ ∪ R₃))
    (iUnion₂_mono fun pq _ => image_mono fun k hk => hk.1) subset_rfl
    (s.isCompact_biUnion fun pq h => T.isCompact_tube (hs h)).isClosed
    (hA₁.union (s.isCompact_biUnion fun pq h => T.isCompact_punctured (hs h))).isClosed ?_ (by simp)
  · convert this using 1
    · rw [union_left_comm]
    · refine Subset.antisymm ?_ ?_
      · rintro y (hy | hy | hy)
        · exact Or.inr (Or.inr hy)
        · exact Or.inr (Or.inl hy)
        · obtain ⟨pq, h, k, hk, rfl⟩ := mem_iUnion₂.1 hy
          exact Or.inl (mem_iUnion₂.2
            ⟨pq, h, k, ⟨T.mem_tubeDomain (hFc pq) hk, Or.inr hk.1⟩, rfl⟩)
      · rintro y (hy | hy | hy)
        · obtain ⟨pq, h, ⟨a, t⟩, ⟨⟨ha, ht⟩, hat | haF⟩, rfl⟩ := mem_iUnion₂.1 hy
          · dsimp only at hat
            subst hat
            rw [mem_sphere_zero_iff_norm] at ha
            exact Or.inl (mem_iUnion₂.2 ⟨pq, h, a, T.mem_puncturedPlane_of_norm ha,
              (T.tubePoint_height (hs h) ha).symm⟩)
          · exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨pq, h, (a, t), ⟨haF, ht⟩, rfl⟩))
        · exact Or.inr (Or.inl hy)
        · exact Or.inl hy
  rw [disjoint_left]
  rintro y ⟨hy, hn⟩ hy'
  obtain ⟨pq, h, ⟨a, t⟩, ⟨ha, ht⟩, rfl⟩ := mem_iUnion₂.1 hy
  rw [mem_sphere_zero_iff_norm] at ha
  refine hn (mem_iUnion₂.2 ⟨pq, h, (a, t), ⟨⟨mem_sphere_zero_iff_norm.2 ha, ht⟩, ?_⟩, rfl⟩)
  rcases hy' with ⟨x, hx, he⟩ | hy'
  · obtain ⟨-, rfl, -⟩ := T.eq_of_kept_tube (hs h) (hAk hx) ha ht he
    exact Or.inr (hend pq h a ha hx)
  · obtain ⟨pq', h', z, -, he⟩ := mem_iUnion₂.1 hy'
    exact Or.inl (T.torus_mem_tube pq' (hs h') pq (hs h) z a t ht ha.le he).2.1

/-- The third step: the tori have gone out. -/
private theorem squeezesOnto_torus_step {i : ι} {A : Set ℂ} (hA : IsCompact A)
    (hAk : A ⊆ T.kept i) (hFc : ∀ pq, ∀ f ∈ Fc pq, ‖f‖ = T.tubeRadius) :
    SqueezesOnto J ((⋃ pq ∈ T.pairsOf i, T.punctured pq) ∪ ((fun x => T.toFun i (x, 0)) '' A ∪
        ⋃ pq ∈ T.pairsOf i, T.verticals pq (Fc pq)))
      (T.grid i ∪ ((fun x => T.toFun i (x, 0)) '' A ∪
        (⋃ pq ∈ T.pairsOf i, T.verticals pq (Fc pq)) ∪
        ⋃ pq ∈ T.pairsOf i, T.spokeImage pq (Fc pq))) := by
  set s := T.pairsOf i
  set B := (fun x => T.toFun i (x, 0)) '' A ∪ ⋃ pq ∈ s, T.verticals pq (Fc pq)
  have hs : ∀ {pq}, pq ∈ s → pq ∈ T.pairs := fun h => (T.mem_pairsOf.1 h).1
  have hB : IsCompact B := (hA.image_of_continuousOn ((T.continuousOn_kept i).mono hAk)).union
    (s.isCompact_biUnion fun pq h => (T.isArcUnion_verticals (hs h) (hFc pq)).isCompact)
  have h3 : SqueezesOnto J (⋃ pq ∈ s, T.punctured pq)
      (⋃ pq ∈ s, (fun z => T.torus pq (z, 0)) '' T.torusSpine (Fc pq)) :=
    SqueezesOnto.biUnion s (fun pq h => T.squeezesOnto_punctured (hs h) (Fc pq))
      (fun pq h => T.punctured_eq (hs h) 0 ▸ image_mono fun k hk => hk.1)
      (fun pq h => (T.isCompact_punctured (hs h)).isClosed) fun pq h pq' h' hne =>
        disjoint_left.2 fun y hy hy' =>
          hne (T.eq_of_mem_tube_or_punctured (hs h) (hs h') (Or.inr hy.1) (Or.inr hy'))
  have := h3.union (SqueezesOnto.refl (J := J) B)
    (iUnion₂_mono fun pq h => T.punctured_eq (hs h) 0 ▸ image_mono fun k hk => hk.1)
    subset_rfl (s.isCompact_biUnion fun pq h => T.isCompact_punctured (hs h)).isClosed
    hB.isClosed ?_ (by simp)
  · convert this using 1
    have hspine : ∀ pq, (fun z => T.torus pq (z, 0)) '' T.torusSpine (Fc pq) =
        (fun z => T.torus pq (z, 0)) '' squareEdge ∪ T.spokeImage pq (Fc pq) := fun pq => by
      rw [T.torusSpine_eq _ (hFc pq), image_union, spokeImage]
    simp only [hspine, iUnion_union_distrib]
    rw [show T.grid i = ⋃ pq ∈ s, (fun z => T.torus pq (z, 0)) '' squareEdge by
      ext y; simp [grid, s, T.mem_pairsOf, and_assoc], union_comm B, union_assoc]
  rw [disjoint_left]
  rintro y ⟨hy, hn⟩ (⟨x, hx, rfl⟩ | hy')
  · obtain ⟨pq, h, z, hz, he⟩ := mem_iUnion₂.1 hy
    exact T.kept_ne_punctured (hs h) (hAk hx) hz he.symm
  · obtain ⟨pq', h', ⟨a, t⟩, ⟨ha, ht⟩, rfl⟩ := mem_iUnion₂.1 hy'
    obtain ⟨pq, h, z, -, he⟩ := mem_iUnion₂.1 hy
    obtain ⟨rfl, rfl, -⟩ := T.torus_mem_tube pq (hs h) pq' (hs h') z a t ht (hFc pq' a ha).le he
    refine hn (mem_iUnion₂.2 ⟨pq, h, a, ?_, (T.tubePoint_height (hs h) (hFc pq a ha)).symm⟩)
    rw [T.torusSpine_eq _ (hFc pq)]
    exact Or.inr (mem_iUnion₂.2 ⟨a, ha, left_mem_segment ℝ _ _⟩)

omit [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M] in
/-- The arcs of the three steps form an arc union meeting the grid only at the ends of spokes. -/
private theorem isArcUnion_stageArcs {i : ι} {A : Set ℂ} (hA : IsArcUnion 𝓘(ℝ, ℂ) A)
    (hAk : A ⊆ T.kept i) (hFc : ∀ pq, ∀ f ∈ Fc pq, ‖f‖ = T.tubeRadius) :
    IsArcUnion J ((fun x => T.toFun i (x, 0)) '' A ∪
        (⋃ pq ∈ T.pairsOf i, T.verticals pq (Fc pq)) ∪
        ⋃ pq ∈ T.pairsOf i, T.spokeImage pq (Fc pq)) ∧
      (((fun x => T.toFun i (x, 0)) '' A ∪
        (⋃ pq ∈ T.pairsOf i, T.verticals pq (Fc pq)) ∪
        ⋃ pq ∈ T.pairsOf i, T.spokeImage pq (Fc pq)) ∩ T.grid i).Finite := by
  set s := T.pairsOf i with hsdef
  have hs : ∀ {pq}, pq ∈ s → pq ∈ T.pairs := fun h => (T.mem_pairsOf.1 h).1
  have hVs : ∀ pq ∈ s, ∀ pq' ∈ s, (T.verticals pq (Fc pq) ∩ T.spokeImage pq' (Fc pq')).Finite := by
    intro pq h pq' h'
    refine (((Fc pq).finite_toSet.prod (finite_singleton T.height)).image (T.tubePoint pq)).subset ?_
    rintro _ ⟨⟨⟨a, t⟩, ⟨ha, ht⟩, rfl⟩, z, -, he⟩
    obtain ⟨-, rfl, -⟩ :=
      T.torus_mem_tube pq' (hs h') pq (hs h) z a t ht (hFc pq a ha).le he
    exact ⟨(a, T.height), ⟨ha, rfl⟩, rfl⟩
  have hA₁ : IsArcUnion J ((fun x => T.toFun i (x, 0)) '' A) :=
    hA.image (fun x hx => (T.toPlumbedDiscs.contMDiffAt_disc i
        ((hAk hx).1.trans_lt one_lt_two)).1)
      (fun x hx => (T.toPlumbedDiscs.contMDiffAt_disc i ((hAk hx).1.trans_lt one_lt_two)).2)
      (finite_empty.subset fun x ⟨hx, y, hy, hne, he⟩ =>
        (hne (T.eq_of_kept (hAk hy) (hAk hx) he).2).elim)
  refine ⟨(hA₁.union (IsArcUnion.biUnion s (fun pq h => T.isArcUnion_verticals (hs h) (hFc pq))
      fun pq h pq' h' hne => finite_empty.subset fun y hy =>
        (hne (T.eq_of_mem_tube_or_punctured (hs h) (hs h')
          (Or.inl (T.verticals_subset (hFc pq) hy.1))
          (Or.inl (T.verticals_subset (hFc pq') hy.2)))).elim) ?_).union
    (IsArcUnion.biUnion s (fun pq h => T.isArcUnion_spokeImage (hs h) (hFc pq))
      fun pq h pq' h' hne => finite_empty.subset fun y hy =>
        (hne (T.eq_of_mem_tube_or_punctured (hs h) (hs h')
          (Or.inr (T.spokeImage_subset (hs h) (hFc pq) hy.1))
          (Or.inr (T.spokeImage_subset (hs h') (hFc pq') hy.2)))).elim) ?_, ?_⟩
  · rw [inter_iUnion₂]
    refine s.finite_toSet.biUnion fun pq h =>
      (((Fc pq).finite_toSet.prod (finite_singleton (0 : ℝ))).image (T.tubePoint pq)).subset ?_
    rintro _ ⟨⟨x, hx, rfl⟩, ⟨a, t⟩, ⟨ha, ht⟩, he⟩
    obtain ⟨-, -, rfl⟩ := T.eq_of_kept_tube (hs h) (hAk hx) (hFc pq a ha) ht he.symm
    exact ⟨(a, 0), ⟨ha, rfl⟩, he⟩
  · rw [union_inter_distrib_right, inter_iUnion₂, iUnion₂_inter]
    refine (s.finite_toSet.biUnion fun pq h => finite_empty.subset ?_).union
      (s.finite_toSet.biUnion fun pq h => ?_)
    · rintro _ ⟨⟨x, hx, rfl⟩, hy⟩
      obtain ⟨z, hz, he⟩ := T.spokeImage_subset (hs h) (hFc pq) hy
      exact T.kept_ne_punctured (hs h) (hAk hx) hz he.symm
    · rw [inter_iUnion₂]
      exact s.finite_toSet.biUnion fun pq' h' => hVs pq h pq' h'
  · refine (s.finite_toSet.biUnion fun pq _ =>
      ((Fc pq).finite_toSet.image fun f =>
        T.torus pq ((1 / (2 * squareNorm f) : ℝ) • f, 0))).subset ?_
    rintro y ⟨hy, hg⟩
    simp only [grid, mem_iUnion, exists_prop] at hg
    obtain ⟨pq, h, hi, e, he, rfl⟩ := hg
    have hes : pq ∈ s := T.mem_pairsOf.2 ⟨h, hi⟩
    have hep : T.torus pq (e, 0) ∈ T.punctured pq :=
      T.punctured_eq h 0 ▸ mem_image_of_mem _ (T.squareEdge_subset_squareAbout he)
    rcases hy with (⟨x, hx, hxe⟩ | hy) | hy
    · obtain ⟨z, hz, hze⟩ := hep
      exact (T.kept_ne_punctured h (hAk hx) hz (hxe.trans hze.symm)).elim
    · obtain ⟨pq', h', ⟨a, t⟩, ⟨ha, ht⟩, hta⟩ := mem_iUnion₂.1 hy
      obtain ⟨-, -, l, hl, hla⟩ :=
        T.torus_mem_tube pq h pq' (hs h') e a t ht (hFc pq' a ha).le hta.symm
      have ha' : squareNorm a < 1 / 2 := by
        linarith [squareNorm_le_norm a, hFc pq' a ha, T.tubeRadius_pos.2.2]
      have h0 := eq_zero_of_squareNorm hl ha'
        (by rw [← hla, sub_add_cancel]; exact (mem_squareEdge_iff.1 he).le)
      rw [h0, sub_zero] at hla
      exact absurd (mem_squareEdge_iff.1 he) (by rw [hla]; exact ha'.ne)
    · obtain ⟨pq', h', hy⟩ := mem_iUnion₂.1 hy
      obtain rfl := T.eq_of_mem_tube_or_punctured (hs h') h
        (Or.inr (T.spokeImage_subset (hs h') (hFc pq') hy)) (Or.inr hep)
      obtain ⟨z, hz, hze⟩ := hy
      obtain ⟨f, hf, hzf⟩ := mem_iUnion₂.1 hz
      obtain ⟨hsq, -, hend⟩ := T.mem_spokes (hFc pq') hf hzf
      have hhalf : squareNorm z = 1 / 2 := hsq.eq_of_not_lt fun hlt => by
        have h0 := eq_zero_of_squareNorm (((T.isTube_torus pq' h).eq_iff _ _).1 hze).2 hlt
          (by rw [add_sub_cancel]; exact (mem_squareEdge_iff.1 he).le)
        rw [sub_eq_zero] at h0
        exact absurd (mem_squareEdge_iff.1 he) (by rw [show e = z from h0]; exact hlt.ne)
      obtain ⟨f', hf', hf'e⟩ := hend hhalf
      exact mem_iUnion₂.2 ⟨pq', hes, f', hf', by rw [← hze, ← hf'e]⟩

/-- **A stage squeezes onto its grid and an arc union**, which meets the grid in finitely many
points and passes through the given points of the kept disc. -/
theorem exists_squeezesOnto_stage (i : ι) (F : Finset ℂ) :
    ∃ A : Set M, IsArcUnion J A ∧ A ⊆ T.stage i ∧ (A ∩ T.grid i).Finite ∧
      (∀ f ∈ F, f ∈ T.kept i → T.toFun i (f, 0) ∈ A) ∧
      SqueezesOnto J (T.stage i) (T.grid i ∪ A) := by
  classical
  obtain ⟨A₀, hA₀, hA₀k, hA₀fin, hA₀F, hsq₁⟩ := T.exists_squeezesOnto_keptImage i F
  set s := T.pairsOf i with hsdef
  -- the feet of the segments over the ends of the arcs
  let Fc : (ι × ℂ) × (ι × ℂ) → Finset ℂ := fun pq =>
    if h : pq ∈ s then
      ((hA₀fin pq (T.mem_pairsOf.1 h).1 (T.mem_pairsOf.1 h).2).toFinset ∪
        F.filter fun f => ‖f - pq.1.2‖ = T.tubeRadius).image fun x => x - pq.1.2
    else ∅
  have hFc : ∀ pq, ∀ f ∈ Fc pq, ‖f‖ = T.tubeRadius := fun pq f hf => by
    by_cases hpq : pq ∈ s
    · simp only [Fc, dif_pos hpq, Finset.mem_image, Finset.mem_union, Finite.mem_toFinset,
        Finset.mem_filter] at hf
      obtain ⟨x, ⟨hx, -⟩ | ⟨-, hx⟩, rfl⟩ := hf
      · rwa [mem_sphere, dist_eq_norm] at hx
      · exact hx
    · simp [Fc, hpq] at hf
  have hend : ∀ pq ∈ s, ∀ a : ℂ, ‖a‖ = T.tubeRadius → pq.1.2 + a ∈ A₀ → a ∈ Fc pq := by
    intro pq h a ha hx
    simp only [Fc, dif_pos h, Finset.mem_image, Finset.mem_union, Finite.mem_toFinset]
    exact ⟨pq.1.2 + a, Or.inl ⟨by simpa [mem_sphere, dist_eq_norm] using ha, hx⟩, by simp⟩
  obtain ⟨hAU, hgrid⟩ := T.isArcUnion_stageArcs hA₀ hA₀k hFc
  have h₁ := T.squeezesOnto_kept_step hA₀k hsq₁
  have h₂ := T.squeezesOnto_tube_step hA₀.isCompact hA₀k hFc hend
  have h₃ := T.squeezesOnto_torus_step hA₀.isCompact hA₀k hFc
  have hsub₁ : (fun x => T.toFun i (x, 0)) '' A₀ ⊆ T.keptImage i := image_mono hA₀k
  have hVsub : (⋃ pq ∈ s, T.verticals pq (Fc pq)) ⊆ ⋃ pq ∈ s, T.tube pq :=
    iUnion₂_mono fun pq _ => T.verticals_subset (hFc pq)
  have hSsub : (⋃ pq ∈ s, T.spokeImage pq (Fc pq)) ⊆ ⋃ pq ∈ s, T.punctured pq :=
    iUnion₂_mono fun pq h => T.spokeImage_subset (T.mem_pairsOf.1 h).1 (hFc pq)
  have hL₁ : (fun x => T.toFun i (x, 0)) '' A₀ ∪
      ((⋃ pq ∈ s, T.tube pq) ∪ ⋃ pq ∈ s, T.punctured pq) ⊆ T.stage i := by
    rw [T.stage_eq]
    exact union_subset_union_left _ hsub₁
  have hL₂ : (⋃ pq ∈ s, T.punctured pq) ∪ ((fun x => T.toFun i (x, 0)) '' A₀ ∪
      ⋃ pq ∈ s, T.verticals pq (Fc pq)) ⊆ (fun x => T.toFun i (x, 0)) '' A₀ ∪
      ((⋃ pq ∈ s, T.tube pq) ∪ ⋃ pq ∈ s, T.punctured pq) :=
    union_subset (subset_union_right.trans subset_union_right)
      (union_subset subset_union_left
        (hVsub.trans (subset_union_left.trans subset_union_right)))
  have hL₃ : T.grid i ∪ ((fun x => T.toFun i (x, 0)) '' A₀ ∪
      (⋃ pq ∈ s, T.verticals pq (Fc pq)) ∪ ⋃ pq ∈ s, T.spokeImage pq (Fc pq)) ⊆
      (⋃ pq ∈ s, T.punctured pq) ∪ ((fun x => T.toFun i (x, 0)) '' A₀ ∪
      ⋃ pq ∈ s, T.verticals pq (Fc pq)) := by
    refine union_subset (fun y hy => ?_)
      (union_subset subset_union_right (hSsub.trans subset_union_left))
    simp only [grid, mem_iUnion, exists_prop] at hy
    obtain ⟨pq, h, hi, e, he, rfl⟩ := hy
    exact Or.inl (mem_iUnion₂.2 ⟨pq, T.mem_pairsOf.2 ⟨h, hi⟩,
      T.punctured_eq h 0 ▸ mem_image_of_mem _ (T.squareEdge_subset_squareAbout he)⟩)
  refine ⟨_, hAU, (subset_union_right.trans hL₃).trans (hL₂.trans hL₁), hgrid,
    fun f hf hfk => ?_, (h₁.trans h₂ hL₁ hL₂).trans h₃ (hL₂.trans hL₁) hL₃⟩
  rcases hA₀F f hf hfk with h | ⟨pq, h, hi, hn⟩
  · exact Or.inl (Or.inl (mem_image_of_mem _ h))
  · have hes : pq ∈ s := T.mem_pairsOf.2 ⟨h, hi⟩
    refine Or.inl (Or.inr (mem_iUnion₂.2 ⟨pq, hes, (f - pq.1.2, 0), ⟨?_,
      left_mem_Icc.2 T.height_pos.1.le⟩, ?_⟩))
    · simp only [Fc, dif_pos hes, Finset.coe_image]
      exact mem_image_of_mem _ (Finset.mem_coe.2 (Finset.mem_union_right _
        (Finset.mem_filter.2 ⟨hf, hn⟩)))
    · simp [tubePoint, hi]

end TubedDiscs

end DiscEmbedding
