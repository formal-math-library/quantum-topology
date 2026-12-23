/-
The two truncated tetrahedra of the figure-eight knot.
-/
import Canon.TuraevViro.IdealTriangulation
import Canon.Bridge.Proofs.TuraevViro.FigureEightCusp

/-!
# The truncated tetrahedra of the figure-eight orbit space

Moving the weights of a point towards the corner where one of them exceeds one half carries the
two truncated tetrahedra, glued by the face pairings, onto the orbits of depth at least `1/100`.

## Main results

* `Canon.UpperHalfSpace3.FigureEight.nonempty_isIdeal_core`: the space of the orbits of depth at
  least `1/100` has an ideal triangulation by two tetrahedra.
-/

noncomputable section

open Set Topology Finset

namespace Canon.UpperHalfSpace3.FigureEight

open Surgery TuraevViro

/-- The share moved to a corner so that its weight `t` becomes `c t`; none below one half. -/
def cornerShare (c : ℝ → ℝ) (t : ℝ) : ℝ := if 1 / 2 < t then (c t - t) / (1 - t) else 0

/-- The weights moved towards the corner whose weight exceeds one half. -/
def reweigh (c : ℝ → ℝ) (x : Fin 4 → ℝ) (j : Fin 4) : ℝ :=
  x j * (1 - ∑ i, cornerShare c (x i)) + cornerShare c (x j)

theorem cornerShare_of_le_half {c : ℝ → ℝ} {t : ℝ} (h : t ≤ 1 / 2) : cornerShare c t = 0 :=
  if_neg h.not_gt

theorem reweigh_comp (c : ℝ → ℝ) (x : Fin 4 → ℝ) (σ : Equiv.Perm (Fin 4)) :
    reweigh c (x ∘ σ) = reweigh c x ∘ σ := by
  funext j
  simp only [reweigh, Function.comp_apply, Equiv.sum_comp σ fun i => cornerShare c (x i)]

theorem reweigh_eq_zero {c : ℝ → ℝ} {x : Fin 4 → ℝ} {j : Fin 4} (h : x j = 0) :
    reweigh c x j = 0 := by
  rw [reweigh, h, cornerShare_of_le_half (by norm_num), zero_mul, zero_add]

theorem le_half_of_half_lt {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) {k j : Fin 4}
    (hk : 1 / 2 < x k) (hj : j ≠ k) : x j < 1 / 2 := by
  have h := Finset.add_le_sum (f := x) (s := Finset.univ) (fun l _ => hx.1 l)
    (Finset.mem_univ j) (Finset.mem_univ k) hj
  rw [hx.2] at h
  linarith

theorem reweigh_of_le_half {c : ℝ → ℝ} {x : Fin 4 → ℝ} (h : ∀ j, x j ≤ 1 / 2) :
    reweigh c x = x := by
  funext j
  simp [reweigh, fun i => cornerShare_of_le_half (c := c) (h i)]

theorem reweigh_of_half_lt (c : ℝ → ℝ) {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4))
    {k : Fin 4} (hk : 1 / 2 < x k) (hk1 : x k ≠ 1) (j : Fin 4) :
    reweigh c x j = if j = k then c (x k) else x j * ((1 - c (x k)) / (1 - x k)) := by
  have h1 : 1 - x k ≠ 0 := sub_ne_zero.2 (Ne.symm hk1)
  have hsum : ∑ i, cornerShare c (x i) = (c (x k) - x k) / (1 - x k) := by
    rw [Finset.sum_eq_single k
      (fun i _ hi => cornerShare_of_le_half (le_half_of_half_lt hx hk hi).le)
      fun h => absurd (Finset.mem_univ k) h, cornerShare, if_pos hk]
  by_cases hj : j = k
  · subst hj
    rw [if_pos rfl, reweigh, hsum, cornerShare, if_pos hk]
    field_simp
    ring
  · rw [if_neg hj, reweigh, hsum, cornerShare_of_le_half (le_half_of_half_lt hx hk hj).le,
      add_zero]
    field_simp
    ring

/-- Weights moved keep a bound above one half. -/
theorem reweigh_mem {c : ℝ → ℝ} {b : ℝ} (hb : 1 / 2 ≤ b) {x : Fin 4 → ℝ}
    (hx : x ∈ stdSimplex ℝ (Fin 4)) (hx1 : ∀ k, x k ≠ 1)
    (hc : ∀ k, 1 / 2 < x k → 1 / 2 < c (x k) ∧ c (x k) ≤ min b 1) :
    reweigh c x ∈ stdSimplex ℝ (Fin 4) ∧ ∀ j, reweigh c x j ≤ b := by
  by_cases h : ∀ j, x j ≤ 1 / 2
  · rw [reweigh_of_le_half h]
    exact ⟨hx, fun j => (h j).trans hb⟩
  push Not at h
  obtain ⟨k, hk⟩ := h
  obtain ⟨hlo, hhi⟩ := hc k hk
  have hxk : x k < 1 := lt_of_le_of_ne (hx.2 ▸ Finset.single_le_sum (fun l _ => hx.1 l)
    (Finset.mem_univ k)) (hx1 k)
  have hsum : ∑ j ∈ Finset.univ.erase k, x j = 1 - x k := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ k), hx.2]
  have hs : 0 ≤ (1 - c (x k)) / (1 - x k) :=
    div_nonneg (by linarith [min_le_right b 1]) (by linarith)
  have hval := reweigh_of_half_lt c hx hk (hx1 k)
  have hnn : ∀ j, 0 ≤ reweigh c x j := fun j => by
    rw [hval]; split_ifs
    · linarith
    · exact mul_nonneg (hx.1 j) hs
  have hsum' : ∑ j, reweigh c x j = 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hval, if_pos rfl,
      Finset.sum_congr rfl fun j hj => (hval j).trans (if_neg (Finset.ne_of_mem_erase hj)),
      ← Finset.sum_mul, hsum, mul_div_cancel₀ _ (by linarith)]
    ring
  refine ⟨⟨hnn, hsum'⟩, fun j => ?_⟩
  by_cases hj : j = k
  · rw [hj, hval, if_pos rfl]; exact hhi.trans (min_le_left _ _)
  · have h2 := Finset.add_le_sum (f := reweigh c x) (fun l _ => hnn l)
      (Finset.mem_univ j) (Finset.mem_univ k) hj
    rw [hsum', hval k, if_pos rfl] at h2
    linarith

theorem reweigh_reweigh {c d : ℝ → ℝ} {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4))
    (hx1 : ∀ k, x k ≠ 1)
    (hc : ∀ k, 1 / 2 < x k → 1 / 2 < c (x k) ∧ c (x k) < 1 ∧ d (c (x k)) = x k) :
    reweigh d (reweigh c x) = x := by
  by_cases h : ∀ j, x j ≤ 1 / 2
  · rw [reweigh_of_le_half h, reweigh_of_le_half h]
  push Not at h
  obtain ⟨k, hk⟩ := h
  obtain ⟨hlo, hhi, hdc⟩ := hc k hk
  have hy := (reweigh_mem (by norm_num : (1 : ℝ) / 2 ≤ 1) hx hx1 fun i hi =>
    ⟨(hc i hi).1, by simpa using (hc i hi).2.1.le⟩).1
  have hval := reweigh_of_half_lt c hx hk (hx1 k)
  have hyk : reweigh c x k = c (x k) := by rw [hval, if_pos rfl]
  funext j
  rw [reweigh_of_half_lt d hy (hyk.symm ▸ hlo) (hyk.symm ▸ hhi.ne), hyk, hdc]
  split_ifs with hj
  · rw [hj]
  · rw [hval, if_neg hj]
    have : 1 - x k ≠ 0 := sub_ne_zero.2 (Ne.symm (hx1 k))
    have : 1 - c (x k) ≠ 0 := by linarith
    field_simp

/-- A weight in `[1/2, 2/3]` carried onto `[1/2, 99/100]`. -/
def sharpen (t : ℝ) : ℝ := 1 / 2 + (t - 1 / 2) * (147 / 50)

/-- A weight carried back, and cut at `2/3`. -/
def blunt (t : ℝ) : ℝ := min (2 / 3) (1 / 2 + (t - 1 / 2) * (50 / 147))

theorem blunt_mem {t : ℝ} (h : 1 / 2 < t) : 1 / 2 < blunt t ∧ blunt t ≤ 2 / 3 :=
  ⟨lt_min (by norm_num) (by linarith), min_le_left _ _⟩

theorem sharpen_spec {t : ℝ} (h : 1 / 2 < t) (h' : t ≤ 2 / 3) :
    1 / 2 < sharpen t ∧ sharpen t ≤ 99 / 100 ∧ blunt (sharpen t) = t := by
  unfold sharpen blunt
  refine ⟨by linarith, by linarith, ?_⟩
  rw [min_eq_right (by linarith)]
  ring

theorem sharpen_blunt {t : ℝ} (h : t ≤ 99 / 100) : sharpen (blunt t) = t := by
  unfold sharpen blunt
  rw [min_eq_right (by linarith)]
  ring

/-- The sides of the four faces: the face `f` joins the side opposite `f` of the first
tetrahedron to the side opposite `f + 1` of the second. -/
def coreSide : Fin 4 × Bool ≃ Fin 2 × Fin 4 where
  toFun p := bif p.2 then (1, p.1 + 1) else (0, p.1)
  invFun q := if q.1 = 0 then (q.2, false) else (q.2 - 1, true)
  left_inv := by decide
  right_inv := by decide

/-- A tetrahedron with all four corners cut off. -/
abbrev CorePoint : Type :=
  Σ _ : Fin 2, truncatedTetrahedron fun _ => True

theorem ne_one_of_mem_truncated (p : CorePoint) (k : Fin 4) : (p.2 : Fin 4 → ℝ) k ≠ 1 :=
  fun h => absurd (h ▸ p.2.2.2 k trivial) (by norm_num)

theorem isWeight_sharpened (p : CorePoint) :
    IsWeight (reweigh sharpen p.2) ∧ ∀ k, reweigh sharpen p.2 k ≤ 99 / 100 := by
  have h := reweigh_mem (b := 99 / 100) (by norm_num) p.2.2.1 (ne_one_of_mem_truncated p)
    fun k hk => ⟨(sharpen_spec hk (p.2.2.2 k trivial)).1,
      le_min (sharpen_spec hk (p.2.2.2 k trivial)).2.1
        ((sharpen_spec hk (p.2.2.2 k trivial)).2.1.trans (by norm_num))⟩
  exact ⟨⟨h.1.1, h.1.2, fun k hk => absurd (hk ▸ h.2 k) (by norm_num)⟩, h.2⟩

theorem blunted_mem {u : Fin 4 → ℝ} (hu : IsWeight u) :
    reweigh blunt u ∈ truncatedTetrahedron fun _ => True := by
  have h := reweigh_mem (b := 2 / 3) (by norm_num) ⟨hu.nonneg, hu.sum_eq_one⟩ hu.ne_one
    fun k hk => ⟨(blunt_mem hk).1, le_min (blunt_mem hk).2 ((blunt_mem hk).2.trans (by norm_num))⟩
  exact ⟨h.1, fun k _ => h.2 k⟩

/-- The weighted point of a point of the truncated tetrahedra. -/
def sharpened (p : CorePoint) : WeightedPoint :=
  ⟨(p.1, reweigh sharpen p.2), (isWeight_sharpened p).1⟩

/-- The point of the truncated tetrahedra of a weighted point. -/
def blunted (p : WeightedPoint) : CorePoint := ⟨p.1.1, _, blunted_mem p.2⟩

theorem blunted_sharpened (p : CorePoint) : blunted (sharpened p) = p := by
  obtain ⟨i, x, hx⟩ := p
  refine congrArg (Sigma.mk i) (Subtype.ext ?_)
  exact reweigh_reweigh hx.1 (fun k => ne_one_of_mem_truncated ⟨i, x, hx⟩ k) fun k hk =>
    ⟨(sharpen_spec hk (hx.2 k trivial)).1,
      (sharpen_spec hk (hx.2 k trivial)).2.1.trans_lt (by norm_num),
      (sharpen_spec hk (hx.2 k trivial)).2.2⟩

theorem continuous_sharpened : Continuous sharpened := by
  refine continuous_sigma fun i => Continuous.subtype_mk ?_ _
  refine continuous_const.prodMk ?_
  let a : ℝ → ℝ := fun t => max 0 (sharpen t - t) / max (1 / 3) (1 - t)
  have ha : Continuous a := (by unfold sharpen; fun_prop : Continuous fun t => max 0 (sharpen t - t)).div
    (by fun_prop) fun t => (lt_of_lt_of_le (by norm_num) (le_max_left _ _)).ne'
  have hshare : ∀ t : ℝ, t ≤ 2 / 3 → cornerShare sharpen t = a t := fun t ht => by
    simp only [cornerShare, a, max_eq_right (show (1 : ℝ) / 3 ≤ 1 - t by linarith)]
    split_ifs with h
    · rw [max_eq_right (by unfold sharpen; linarith)]
    · rw [max_eq_left (by unfold sharpen; linarith), zero_div]
  have heq : (fun x : truncatedTetrahedron fun _ => True => reweigh sharpen (x : Fin 4 → ℝ)) =
      fun (x : truncatedTetrahedron fun _ => True) (j : Fin 4) =>
        x.1 j * (1 - ∑ k, a (x.1 k)) + a (x.1 j) := by
    funext x j
    simp only [reweigh, fun k => hshare _ (x.2.2 k trivial)]
  rw [heq]
  have hx : ∀ k, Continuous fun x : truncatedTetrahedron fun _ => True => x.1 k := fun k =>
    (continuous_apply k).comp continuous_subtype_val
  exact continuous_pi fun j => ((hx j).mul (continuous_const.sub
    (continuous_finsetSum _ fun k _ => ha.comp (hx k)))).add (ha.comp (hx j))

/-- The orbit of a point of the truncated tetrahedra. -/
def coreOrbit (p : CorePoint) : OrbitSpace := toOrbit (sharpened p)

/-- Points glued in the truncated tetrahedra have one orbit. -/
theorem coreOrbit_eq_of_glueStep {p q : CorePoint}
    (h : GlueStep coreSide pairingEquiv (fun _ _ => True) p q) : coreOrbit p = coreOrbit q := by
  obtain ⟨f, hp, hp0, hq, hqx⟩ := h
  refine (toOrbit_eq_iff _ _).2 (.rel _ _ ⟨f, reweigh sharpen p.2, ?_, ?_,
    (isWeight_sharpened p).1, reweigh_eq_zero hp0⟩)
  · exact Prod.ext hp rfl
  · exact Prod.ext hq ((congrArg (reweigh sharpen) hqx).trans (reweigh_comp _ _ _))

/-- Points of one orbit are glued. -/
theorem mk_eq_mk_of_coreOrbit_eq {p q : CorePoint} (h : coreOrbit p = coreOrbit q) :
    (Quot.mk (GlueStep coreSide pairingEquiv fun _ _ => True) p) = Quot.mk _ q := by
  have key : ∀ x y : WeightedPoint, GlueRel x y →
      GlueStep coreSide pairingEquiv (fun _ _ => True) (blunted x) (blunted y) := by
    rintro x y ⟨m, u, hx, hy, -, hu⟩
    refine ⟨m, congrArg Prod.fst hx, ?_, congrArg Prod.fst hy, ?_⟩
    · show reweigh blunt x.1.2 m = 0
      rw [hx]
      exact reweigh_eq_zero hu
    · show reweigh blunt y.1.2 = reweigh blunt x.1.2 ∘ _
      rw [hx, hy, reweigh_comp]
  simpa [Quot.map, blunted_sharpened] using
    congrArg (Quot.map blunted key) (Quot.eqvGen_sound ((toOrbit_eq_iff _ _).1 h))

theorem orbitDepth_toOrbit (p : WeightedPoint) :
    orbitDepth (toOrbit p) = 1 - Finset.univ.sup' Finset.univ_nonempty p.1.2 :=
  (congrArg depth (one_smul _ _).symm).trans (depth_eq 1 p.1.1 p.2)

/-- The orbits of depth at least `1/100`. -/
def deepCore : Set OrbitSpace := {y | 1 / 100 ≤ orbitDepth y}

theorem range_coreOrbit : range coreOrbit = deepCore := by
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨p, rfl⟩
    show 1 / 100 ≤ orbitDepth (toOrbit _)
    rw [orbitDepth_toOrbit]
    have := Finset.sup'_le Finset.univ_nonempty (sharpened p).1.2
      fun k _ => (isWeight_sharpened p).2 k
    linarith
  · obtain ⟨⟨⟨i, u⟩, hu⟩, rfl⟩ := surjective_toOrbit y
    have hle : ∀ k, u k ≤ 99 / 100 := fun k => by
      change 1 / 100 ≤ orbitDepth (toOrbit _) at hy
      rw [orbitDepth_toOrbit] at hy
      linarith [Finset.le_sup' u (Finset.mem_univ k)]
    refine ⟨blunted ⟨(i, u), hu⟩, congrArg toOrbit (Subtype.ext (Prod.ext rfl ?_))⟩
    exact reweigh_reweigh ⟨hu.nonneg, hu.sum_eq_one⟩ hu.ne_one fun k hk =>
      ⟨(blunt_mem hk).1, (blunt_mem hk).2.trans_lt (by norm_num), sharpen_blunt (hle k)⟩

theorem compactSpace_corePoint : CompactSpace CorePoint := by
  have : CompactSpace (truncatedTetrahedron fun _ => True) := isCompact_iff_compactSpace.1 (by
    rw [show (truncatedTetrahedron fun _ => True) =
        stdSimplex ℝ (Fin 4) ∩ {x | ∀ a, x a ≤ 2 / 3} by ext x; simp [truncatedTetrahedron]]
    refine (isCompact_stdSimplex _ _).inter_right ?_
    rw [ofPred_forall]
    exact isClosed_iInter fun a => isClosed_le (continuous_apply a) continuous_const)
  infer_instance

/-- The orbits of depth at least `1/100` form the space of the two truncated tetrahedra. -/
theorem nonempty_homeomorph_deepCore :
    Nonempty (GluedSpace coreSide pairingEquiv (fun _ _ => True) ≃ₜ deepCore) := by
  have := compactSpace_corePoint
  have := t2Space_orbitSpace
  have : CompactSpace (GluedSpace coreSide pairingEquiv fun _ _ => True) := Quot.compactSpace
  let f : CorePoint → deepCore := fun p => ⟨coreOrbit p, range_coreOrbit ▸ mem_range_self p⟩
  have hf : Continuous f := (continuous_toOrbit.comp continuous_sharpened).subtype_mk _
  let F : GluedSpace coreSide pairingEquiv (fun _ _ => True) → deepCore :=
    Quot.lift f fun p q h => Subtype.ext (coreOrbit_eq_of_glueStep h)
  have hF : Function.Bijective F := by
    refine ⟨fun x y => ?_, fun y => ?_⟩
    · induction x using Quot.ind with
      | _ p => induction y using Quot.ind with
        | _ q => exact fun h => mk_eq_mk_of_coreOrbit_eq (congrArg Subtype.val h)
    · obtain ⟨p, hp⟩ := range_coreOrbit.ge y.2
      exact ⟨Quot.mk _ p, Subtype.ext hp⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hF)
    (continuous_quot_lift _ hf)⟩

/-- The directed edges on one side of the two edges. -/
def forwardEdges : List (Fin 2 × Fin 4 × Fin 4) :=
  [(0, 0, 1), (0, 0, 2), (0, 3, 1), (1, 0, 1), (1, 2, 1), (1, 2, 3),
    (0, 0, 3), (0, 2, 1), (0, 2, 3), (1, 0, 2), (1, 0, 3), (1, 1, 3)]

/-- The orbits of depth at least `1/100` have an ideal triangulation. -/
theorem nonempty_isIdeal_core {M : Type*} [TopologicalSpace M] (e : deepCore ≃ₜ M) :
    ∃ T : GluedTetrahedra M, T.IsIdeal := by
  obtain ⟨e₀⟩ := nonempty_homeomorph_deepCore
  let T : GluedTetrahedra M :=
    { Tet := Fin 2
      Face := Fin 4
      side := coreSide
      perm := pairingEquiv
      perm_apex := fun f => (pairingEquiv_apply f f).trans (pairing_spec f).2.1
      ideal := fun _ _ => True
      ideal_perm := fun _ _ _ => Iff.rfl
      homeo := e₀.trans e }
  refine ⟨T, fun _ _ => trivial, ?_⟩
  rintro ⟨t, b, c, hbc, h⟩
  have hswap : ∀ (t : Fin 2) (b c : Fin 4), b ≠ c →
      decide ((t, b, c) ∈ forwardEdges) ≠ decide ((t, c, b) ∈ forwardEdges) := by decide +kernel
  have hdata : ∀ f b c : Fin 4, b ≠ f → c ≠ f →
      decide ((0, b, c) ∈ forwardEdges) =
        decide ((1, pairingPerm f b, pairingPerm f c) ∈ forwardEdges) := by decide +kernel
  refine hswap t b c hbc ?_
  suffices key : ∀ x y, Relation.EqvGen T.DirectedEdgeStep x y →
      decide (x ∈ forwardEdges) = decide (y ∈ forwardEdges) from key _ _ h
  intro x y hxy
  induction hxy with
  | rel x y hr =>
    obtain ⟨f, hx, hb, hc, rfl⟩ := hr
    obtain ⟨i, b, c⟩ := x
    obtain rfl : i = 0 := hx
    exact hdata f b c hb hc
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end Canon.UpperHalfSpace3.FigureEight

end
