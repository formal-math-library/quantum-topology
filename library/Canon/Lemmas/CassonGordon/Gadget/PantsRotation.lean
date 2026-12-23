/-
The rotation of the part of the pants centre round an end.
-/
import Canon.Lemmas.CassonGordon.Gadget.PantsJumps

/-!
# The rotation round an end

Turning the coordinate of an end `k` times, with the root carried along, deforms the identity of
the part of the centre over the disc round the end into the root of unity `exp (2π i m k / n)`.
So when `m` is prime to `n` every root of unity is homotopic to the identity there and the part is
path connected.

## Main definitions and results

* `CassonGordon.PantsCentre.near`: the part over the disc.
* `CassonGordon.PantsCentre.exists_homotopy_smul`: the homotopy.
* `CassonGordon.PantsCentre.isPathConnected_near`.
* `CassonGordon.PantsCentre.sub_mem_coboundariesOn_near`: roots of unity keep the classes.
-/

open Set Function Topology Complex AlgebraicTopology
open Knot.CassonGordon.SquareSurface (pairEquiv)
open scoped unitInterval

noncomputable section

namespace CassonGordon

namespace PantsCentre

variable {n : ℕ} {a b : ℤ}

/-- The part of the centre over the disc round an end. -/
def near (e : PantsEnd) : Set (PantsCentre n a b) := x ⁻¹' e.disc

theorem isOpen_near (e : PantsEnd) : IsOpen (near (n := n) (a := a) (b := b) e) :=
  e.isOpen_disc.preimage continuous_x

theorem disjoint_near : Pairwise (onFun Disjoint (near (n := n) (a := a) (b := b))) := by
  refine fun e e' hne => Set.disjoint_left.2 fun p h h' => hne ?_
  refine PantsEnd.eq_of_point_eq (PantsEnd.coord_ne_zero h.1 h.2.1) h.2.2
    (PantsEnd.coord_ne_zero h'.1 h'.2.1) h'.2.2 ?_
  rw [PantsEnd.point_coord, PantsEnd.point_coord]

theorem smul_mem_near {e : PantsEnd} {g : rootsOfUnity n ℂ} {p : PantsCentre n a b}
    (h : p ∈ near e) : g • p ∈ near e := by
  simpa [near] using h

/-- A root of unity on the part over a disc. -/
def nearSMul (e : PantsEnd) (g : rootsOfUnity n ℂ) :
    C(↥(near (n := n) (a := a) (b := b) e), ↥(near (n := n) (a := a) (b := b) e)) :=
  ⟨fun p => ⟨g • p.1, smul_mem_near p.2⟩,
    ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _⟩

variable [NeZero n]

/-- The turned coordinate. -/
def turn (k : ℤ) (e : PantsEnd) (t : ℝ) (z : ℂ) : ℂ :=
  exp (2 * Real.pi * Complex.I * (k * t)) * e.coord z

omit [NeZero n] in
theorem norm_turn (k : ℤ) (e : PantsEnd) (t : ℝ) (z : ℂ) : ‖turn k e t z‖ = ‖e.coord z‖ := by
  have h : (2 * Real.pi * Complex.I * (k * t) : ℂ).re = 0 := by simp
  rw [turn, norm_mul, norm_exp, h, Real.exp_zero, one_mul]

omit [NeZero n] in
theorem point_turn_mem {k : ℤ} {e : PantsEnd} {t : ℝ} {z : ℂ} (hz : z ∈ e.disc) :
    turn k e t z ≠ 0 ∧ e.point (turn k e t z) ∈ e.disc := by
  have h0 : turn k e t z ≠ 0 := mul_ne_zero (exp_ne_zero _) (PantsEnd.coord_ne_zero hz.1 hz.2.1)
  have h1 : ‖turn k e t z‖ < 1 / 4 := (norm_turn k e t z).trans_lt hz.2.2
  exact ⟨h0, (e.point_ne h0 h1).1, (e.point_ne h0 h1).2, by rw [PantsEnd.coord_point]; exact h1⟩

/-- The turned root. -/
def turnRoot (k : ℤ) (e : PantsEnd) (t : ℝ) (p : PantsCentre n a b) : ℂ :=
  exp (2 * Real.pi * Complex.I * (e.order a b * (k * t)) / n) * p.root *
    e.rest n a b (turn k e t p.x) / e.rest n a b (e.coord p.x)

theorem turnRoot_pow (k : ℤ) {e : PantsEnd} (t : ℝ) {p : PantsCentre n a b} (hp : p ∈ near e) :
    turnRoot k e t p ^ n = pantsFunction a b (e.point (turn k e t p.x)) := by
  obtain ⟨h0, h1⟩ := point_turn_mem (k := k) (t := t) hp
  have hv : ‖e.coord p.x‖ < 1 := hp.2.2.trans (by norm_num)
  have hr : e.rest n a b (e.coord p.x) ^ n ≠ 0 := pow_ne_zero _ (e.rest_ne_zero _)
  have h3 : p.root ^ n = e.coord p.x ^ e.order a b * e.rest n a b (e.coord p.x) ^ n := by
    rw [e.rest_pow (PantsEnd.coord_ne_zero p.x_ne_zero p.x_ne_one) hv, PantsEnd.point_coord,
      p.root_pow]
  rw [← e.rest_pow (n := n) h0 ((norm_turn k e t p.x).trans_lt hv), turnRoot, div_pow, mul_pow,
    mul_pow, h3, ← exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (NeZero.ne n)), turn,
    mul_zpow, ← exp_int_mul, div_eq_iff hr]
  ring_nf

/-- The rotation. -/
def rotate (k : ℤ) (e : PantsEnd) :
    C(I × ↥(near (n := n) (a := a) (b := b) e), ↥(near (n := n) (a := a) (b := b) e)) where
  toFun q := ⟨mk (e.point (turn k e q.1 q.2.1.x)) q.2.1.fibre (turnRoot k e q.1 q.2.1)
      (point_turn_mem q.2.2).2.1 (point_turn_mem q.2.2).2.2.1 (turnRoot_pow k q.1 q.2.2),
    by show _ ∈ e.disc; rw [x_mk]; exact (point_turn_mem q.2.2).2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hq : Continuous fun q : I × ↥(near (n := n) (a := a) (b := b) e) => q.2.1 :=
      continuous_subtype_val.comp continuous_snd
    have hx : Continuous fun q : I × ↥(near (n := n) (a := a) (b := b) e) => q.2.1.x :=
      continuous_x.comp hq
    have ht : Continuous fun q : I × ↥(near (n := n) (a := a) (b := b) e) => ((q.1 : ℝ) : ℂ) :=
      continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
    have hc : Continuous fun q : I × ↥(near (n := n) (a := a) (b := b) e) => e.coord q.2.1.x :=
      continuous_iff_continuousAt.2 fun q =>
        ContinuousAt.comp' (e.continuousAt_coord q.2.2.1) hx.continuousAt
    have hturn : Continuous fun q : I × ↥(near (n := n) (a := a) (b := b) e) =>
        turn k e q.1 q.2.1.x :=
      ((continuous_const.mul (continuous_const.mul ht)).cexp).mul hc
    refine continuous_induced_rng.2 (Continuous.prodMk
      (pairEquiv.continuous.comp (Continuous.prodMk ?_ (continuous_fibre.comp hq))) ?_)
    · exact continuous_iff_continuousAt.2 fun q => ContinuousAt.comp'
        (e.contDiffAt_point (point_turn_mem q.2.2).1).continuousAt hturn.continuousAt
    · refine Continuous.div₀ ?_ (continuous_iff_continuousAt.2 fun q => ContinuousAt.comp'
        (e.continuousAt_rest (q.2.2.2.2.trans (by norm_num))) hc.continuousAt)
        fun q => e.rest_ne_zero _
      refine Continuous.mul (((continuous_const.mul (continuous_const.mul
        (continuous_const.mul ht))).div_const _).cexp.mul (continuous_root.comp hq)) ?_
      exact continuous_iff_continuousAt.2 fun q => ContinuousAt.comp'
        (e.continuousAt_rest ((norm_turn k e q.1 q.2.1.x).trans_lt (q.2.2.2.2.trans (by norm_num))))
        hturn.continuousAt

/-- **A root of unity is homotopic to the identity round an end of monodromy prime to `n`.** -/
theorem exists_homotopy_smul {e : PantsEnd} (he : IsUnit (e.order a b : ZMod n))
    (g : rootsOfUnity n ℂ) :
    Nonempty ((ContinuousMap.id ↥(near (n := n) (a := a) (b := b) e)).Homotopy (nearSMul e g)) := by
  obtain ⟨j, -, hj⟩ := (Complex.mem_rootsOfUnity n (g : ℂˣ)).1 g.2
  obtain ⟨u, hu⟩ := he
  let k : ℤ := ((↑u⁻¹ * j : ZMod n)).val
  obtain ⟨l, hl⟩ : (n : ℤ) ∣ e.order a b * k - j := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [k, ← hu]
  refine ⟨⟨rotate k e, fun p => Subtype.ext (ext ?_ ?_ ?_), fun p => Subtype.ext (ext ?_ ?_ ?_)⟩⟩
  · simp [rotate, turn]
  · simp [rotate]
  · simp [rotate, turnRoot, turn, mul_div_assoc, div_self (e.rest_ne_zero _)]
  · show (rotate k e (1, p)).1.x = (g • p.1).x
    simp [rotate, turn, mul_comm (2 * Real.pi * Complex.I : ℂ), exp_int_mul_two_pi_mul_I]
  · show (rotate k e (1, p)).1.fibre = (g • p.1).fibre
    simp [rotate]
  · show (rotate k e (1, p)).1.root = (g • p.1).root
    have hg : ((g : ℂˣ) : ℂ) = exp (2 * Real.pi * Complex.I * ((e.order a b : ℂ) * k) / n) := by
      rw [← hj]
      have : ((e.order a b : ℂ) * k) = (j : ℂ) + (n : ℂ) * (l : ℂ) := by
        rw [← sub_eq_iff_eq_add']
        exact_mod_cast hl
      rw [this, mul_add, add_div, exp_add, show 2 * Real.pi * Complex.I * ((n : ℂ) * l) / n =
        l * (2 * Real.pi * Complex.I) by field_simp [NeZero.ne n], exp_int_mul_two_pi_mul_I,
        mul_one]
      ring_nf
    have hone : exp (2 * Real.pi * Complex.I * k) = 1 := by
      rw [mul_comm]
      exact exp_int_mul_two_pi_mul_I k
    simp [rotate, turnRoot, turn, hone, mul_div_assoc, div_self (e.rest_ne_zero _)]
    rw [hg]
    left
    ring_nf

/-- Roots of unity keep the classes round such an end. -/
theorem sub_mem_coboundariesOn_near {e : PantsEnd} (he : IsUnit (e.order a b : ZMod n))
    (g : rootsOfUnity n ℂ) {Θ : singularCochain (PantsCentre n a b) ℚ 1}
    (hΘ : Θ ∈ cocyclesOn (near e) 1) :
    singularCochainMap ℚ ℚ 1 ((Homeomorph.smul g : PantsCentre n a b ≃ₜ PantsCentre n a b) :
        C(PantsCentre n a b, PantsCentre n a b)) Θ - Θ ∈ coboundariesOn (near e) 1 := by
  obtain ⟨H⟩ := exists_homotopy_smul he g
  have hz : singularCochainMap ℚ ℚ 1 (subsetInclusion (near e)) Θ ∈
      singularCocyclesB ℚ ↥(near (n := n) (a := a) (b := b) e) ℚ 1 := by
    rw [mem_singularCocycles_iff, ← singularCochainMap_singularCoboundary,
      ← isVanishingOn_iff_restriction_eq_zero]
    exact mem_cocyclesOn.1 hΘ
  have h := LinearMap.congr_fun (singularCohomologyB.map_eq_of_homotopy ℚ ℚ 1 H)
    (Submodule.Quotient.mk ⟨_, hz⟩)
  rw [singularCohomologyB.map_id, singularCohomologyB.map_mk] at h
  have h := (Submodule.Quotient.eq _).1 h
  obtain ⟨u, hu⟩ := mem_singularCoboundaries_succ_iff.1 h
  refine mem_coboundariesOn_succ.2 ⟨-extendByZero (near e) u, ?_⟩
  rw [isVanishingOn_iff_restriction_eq_zero (R := ℚ)]
  simp only [map_sub, map_neg, singularCochainMap_singularCoboundary,
    singularCochainMap_subsetInclusion_extendByZero, hu]
  have hc : singularCochainMap ℚ ℚ 1 (subsetInclusion (near e))
      (singularCochainMap ℚ ℚ 1 ((Homeomorph.smul g : PantsCentre n a b ≃ₜ PantsCentre n a b) :
        C(PantsCentre n a b, PantsCentre n a b)) Θ) =
      singularCochainMap ℚ ℚ 1 (nearSMul e g) (singularCochainMap ℚ ℚ 1
        (subsetInclusion (near e)) Θ) := by
    rw [← LinearMap.comp_apply, ← singularCochainMap_comp, ← LinearMap.comp_apply,
      ← singularCochainMap_comp]
    rfl
  rw [hc]
  simp [coe_singularCocycleMap]

omit [NeZero n] in
theorem exists_path_smul {e : PantsEnd} {g : rootsOfUnity n ℂ}
    (H : (ContinuousMap.id ↥(near (n := n) (a := a) (b := b) e)).Homotopy (nearSMul e g))
    {p : PantsCentre n a b} (hp : p ∈ near e) : JoinedIn (near e) p (g • p) :=
  (joinedIn_iff_joined hp (smul_mem_near hp)).2 ⟨H.evalAt ⟨p, hp⟩⟩

/-- **The part round an end of monodromy prime to `n` is path connected.** -/
theorem isPathConnected_near {e : PantsEnd} (he : IsUnit (e.order a b : ZMod n)) :
    IsPathConnected (near (n := n) (a := a) (b := b) e) := by
  obtain ⟨e', f, h, hf, hf'⟩ : ∃ e' f : PantsEnd, e' ≠ e ∧ f ≠ e ∧ f ≠ e' := by
    cases e
    exacts [⟨.one, .infty, by decide, by decide, by decide⟩,
      ⟨.zero, .infty, by decide, by decide, by decide⟩,
      ⟨.zero, .one, by decide, by decide, by decide⟩]
  have := PantsEnd.contractibleSpace_slit_inter_disc h
  have := PantsEnd.contractibleSpace_strip_inter_disc hf
  have := PantsEnd.contractibleSpace_half_inter_strip_inter_disc hf 0
  obtain ⟨z₀, ⟨hz₀, hz₀'⟩, hz₀d⟩ :
      Nonempty ↥((half 0 ∩ f.strip) ∩ e.disc) := inferInstance
  have hP : z₀ ∈ e'.slit ∩ e.disc := ⟨Or.inl (Or.inl hz₀), hz₀d⟩
  have hQ : z₀ ∈ f.strip ∩ e.disc := ⟨hz₀', hz₀d⟩
  have h₀ : ∀ z ∈ e'.slit ∩ e.disc, z ≠ 0 ∧ z ≠ 1 := fun z hz => PantsEnd.slit_ne hz.1
  obtain ⟨s, -, hs⟩ := exists_root (n := n) a b (e'.isOpen_slit.inter e.isOpen_disc) h₀
  -- every point is joined to a point over `z₀` and these are joined by rotations
  let p₀ := sheetPoint (n := n) (a := a) (b := b) h₀ hs 1 hP
  have hp₀ : p₀ ∈ near e := by simpa [p₀, sheetPoint, near] using hz₀d
  have hfib : ∀ q : PantsCentre n a b, q.x = z₀ → q.fibre = 0 → JoinedIn (near e) p₀ q := by
    intro q hq hq'
    obtain ⟨H⟩ := exists_homotopy_smul he (index s q)
    have e1 : (index s q) • p₀ = q := ext (by simp [p₀, sheetPoint, hq]) (by
      simp [p₀, sheetPoint, hq']) (by
      rw [root_smul, root_eq_index_mul h₀ hs (p := q) (hq ▸ hP)]
      simp [p₀, sheetPoint, hq])
    exact e1 ▸ exists_path_smul H hp₀
  refine ⟨p₀, hp₀, fun {q} hq => ?_⟩
  -- move into one of the two pieces, inside a sheet
  suffices ∀ (D : Set ℂ) [ContractibleSpace ↥D], IsOpen D → D ⊆ e.disc → z₀ ∈ D → q.x ∈ D →
      JoinedIn (near e) p₀ q by
    rcases PantsEnd.disc_subset h hf hf' hq with h1 | h1
    exacts [this _ (e'.isOpen_slit.inter e.isOpen_disc) inter_subset_right hP ⟨h1, hq⟩,
      this _ (f.isOpen_strip.inter e.isOpen_disc) inter_subset_right hQ ⟨h1, hq⟩]
  intro D _ hDo hsub hz hqD
  have hD0 : ∀ z ∈ D, z ≠ 0 ∧ z ≠ 1 := fun z hz => ⟨(hsub hz).1, (hsub hz).2.1⟩
  obtain ⟨r, hrc, hr⟩ := exists_root (n := n) a b hDo hD0
  let q₀ := sheetPoint (n := n) (a := a) (b := b) hD0 hr (index r q) hz
  refine (hfib q₀ (by simp [q₀, sheetPoint]) (by simp [q₀, sheetPoint])).trans ?_
  have := contractibleSpace_sheet (n := n) (a := a) (b := b) hD0 hrc hr (index r q)
  exact ((isPathConnected_iff_pathConnectedSpace.2 inferInstance).joinedIn q₀
    (sheetPoint_mem hD0 hr (index r q) hz) q ⟨hqD, root_eq_index_mul hD0 hr hqD⟩).mono
      fun p hp => hsub hp.1

end PantsCentre

end CassonGordon
