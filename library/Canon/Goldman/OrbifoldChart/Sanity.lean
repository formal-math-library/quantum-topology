/-
Tests for orbifold charts of classes of representations.
-/
import Canon.Goldman.OrbifoldChart
import Canon.Lemmas.Goldman.Ergodicity.OrbifoldChartStructure
import Canon.Lemmas.Goldman.Representation.ConeJumps
import Canon.Lemmas.Goldman.Representation.QuaternionUnits
import Canon.Lemmas.Goldman.Representation.SwappedSheets
import Canon.Lemmas.Goldman.Representation.TorusLogarithms

/-!
# Tests for `Goldman.IsOrbifoldChart`

* The torus: the exponentials of the pairs of logarithms are a chart at every positive
  representation of `ℤ × ℤ` in the real units, with two parameters and the trivial action, and
  there is none with no parameters.
* Failing examples: a family through another point or out of the set, a bijective family with a
  critical point, where smooth families do not lift, a family with a class twice, and sheets over one
  strip that the negative numbers exchange, where the centre acts.
* A cone point of order four: the plane with the four turns is a chart.  It is none with the
  inverse turns, with maps that are no action, with an action or a family that jumps, or without a
  point.
* The trivial representation is no chart without parameters where it is a limit of signs, nor with
  the quaternionic units, where an infinite group acts.
* Consequences: the classes of a chart are an open set around the class of the centre, the
  identity acts trivially and inverses invert, and where the centraliser is central the classes
  are parametrised injectively, as for a manifold.
* The source's setting: a surface group, a compact connected group and an invariant inner product
  have a chart at every representation with minimal infinitesimal centraliser.
-/

namespace Goldman.OrbifoldChartSanity

open CharacterVariety (HomConj)
open Goldman.TorusLog
open LieGroup.ChartCalculus (chartAd)
open scoped Manifold ContDiff Topology

noncomputable section

/-! ### The torus -/

/-- In a commutative group every centraliser is trivial modulo the centre. -/
theorem finite_of_comm {G π : Type*} [CommGroup G] [Group π] {φ : π →* G} :
    ((QuotientGroup.mk : G → G ⧸ Subgroup.center G) ''
      {h | (MulAut.conj h).toMonoidHom.comp φ = φ}).Finite :=
  (Set.finite_singleton 1).subset fun _ ⟨h, _, e⟩ => e ▸
    (QuotientGroup.eq_one_iff h).2 (Subgroup.mem_center_iff.2 fun g => mul_comm g h)

/-- The exponentials are a chart at every positive representation. -/
theorem torus_isOrbifoldChart (p : Plane) :
    IsOrbifoldChart 𝓘(ℝ, ℝ) positive (rep p) ⊤ (fun q => rep (q + p)) fun _ => id where
  zero_mem := trivial
  map_zero := by rw [zero_add]
  mapsTo q _ := rep_mem_positive _
  contMDiffOn γ q _ := (contMDiffAt_rep (f := fun q : Plane => q + p)
    (contDiffAt_id.add contDiffAt_const) γ).contMDiffWithinAt
  isOpen_image O _ hO := by
    have h := isOpen_image_mk_rep (S := (fun q : Plane => q + p) '' O)
      ((Homeomorph.addRight p).isOpenMap _ hO)
    rwa [Set.image_image] at h
  finite_centralizer := finite_of_comm
  action h _ := ⟨fun q hq => hq, contDiffOn_id, rfl⟩
  eqOn_center h _ q _ := rfl
  eqOn_mul h k _ _ q _ := rfl
  mk_eq_mk_iff q _ q' _ :=
    ⟨fun h => ⟨1, conj_comp 1 _, add_right_cancel (mk_rep_eq_iff.1 h)⟩,
      fun ⟨_, _, h⟩ => congrArg (fun z => HomConj.mk (rep (z + p))) h⟩
  exists_lift τ y hτ q hq hy :=
    exists_lift_rep (f := fun q : Plane => q + p) (g := fun q : Plane => q + p) (fun x => x - p)
      (contDiff_id.sub contDiff_const) (add_sub_cancel_right q p) isOpen_univ hq
      (Filter.Eventually.of_forall fun _ => rfl) (fun x => sub_add_cancel x p) τ y hτ hy
  existsUnique_velocity u :=
    existsUnique_velocity_rep (f := fun q : Plane => q + p)
      (differentiableAt_id.add_const p)
      (by rw [fderiv_add_const, fderiv_fun_id]; exact Function.bijective_id) _ u
  velocity_equivariant h _ v := velocity_equivariant_rep (fun q => rep (q + p)) (rep p) h v

/-- The torus has no chart without parameters. -/
theorem not_isOrbifoldChart_no_parameters {D : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 0))}
    (σ : EuclideanSpace ℝ (Fin 0) → (Z2 →* ℝˣ))
    (a : ℝˣ → EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 0)) :
    ¬ IsOrbifoldChart 𝓘(ℝ, ℝ) positive (rep 0) D σ a := by
  intro h
  have hc : ∀ q, σ q = rep 0 := fun q => by rw [Subsingleton.elim q 0, h.map_zero]
  have hu : (fun γ => lin (EuclideanSpace.single 0 1) γ) ∈ groupCohomology.cocycles₁
      (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, ℝ) ℝˣ).comp (rep 0))) :=
    (groupCohomology.mem_cocycles₁_iff _).2 fun γ δ =>
      ((lin_mul _ γ δ).trans (add_comm _ _)).trans
        (congrArg (fun z : ℝ => z + lin (EuclideanSpace.single 0 1) γ) (ad_eq _ _).symm)
  obtain ⟨v, ⟨X, hX⟩, -⟩ := h.existsUnique_velocity ⟨_, hu⟩
  have hv := velocity_rep (f := fun _ : EuclideanSpace ℝ (Fin 0) => (0 : Plane))
    (differentiableAt_const _) v genA
  have hA := hX genA
  rw [ad_eq, sub_self, add_zero] at hA
  simp only [hc] at hA
  have e : lin (EuclideanSpace.single 0 1) genA =
      lin (fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 0) => (0 : Plane)) 0 v) genA :=
    (congrArg (@id ℝ) hA).trans hv
  simp [lin] at e

/-! ### Families that are no charts -/

/-- The family translated off the centre is no chart. -/
theorem not_isOrbifoldChart_translate :
    ¬ IsOrbifoldChart 𝓘(ℝ, ℝ) positive (rep 0) ⊤
      (fun q => rep (q + EuclideanSpace.single 0 1)) fun _ => id := fun h => by
  simpa using congrArg (fun x : Plane => x 0) (rep_injective h.map_zero)

/-- The bijective family with a critical point at `1` in the first logarithm is no chart: the
family `rep` has no smooth lift there. -/
theorem not_isOrbifoldChart_cubic :
    ¬ IsOrbifoldChart 𝓘(ℝ, ℝ) positive (rep 0) ⊤ (fun q => rep (cubicLogs q))
      fun _ => id := by
  intro h
  let y : Plane := EuclideanSpace.single 0 1
  have hy : cubicLogs y = y := by
    ext i
    fin_cases i <;> simp [cubicLogs, y]
  obtain ⟨s, hs, hsy, hev⟩ := h.exists_lift (fun w => rep w) y
    (fun γ => contMDiffAt_rep contDiffAt_id γ) y trivial (by rw [hy])
  have hl : HasDerivAt (fun t : ℝ => y + t • y) y 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const y).const_add y
  have hd : DifferentiableAt ℝ (fun t : ℝ => s (y + t • y) 0) 0 := by
    have h1 := (hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl
      (by simp)
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt 0
      h1).differentiableAt
  have h1 : HasDerivAt (fun t : ℝ => (s (y + t • y) 0 - 1) ^ 3 + 1) 0 0 := by
    refine HasDerivAt.congr_deriv (((hd.hasDerivAt.sub_const 1).pow 3).add_const 1) ?_
    simp [hsy, y]
  have h2 : (fun t : ℝ => (s (y + t • y) 0 - 1) ^ 3 + 1) =ᶠ[𝓝 0] fun t => 1 + t := by
    have ht : Filter.Tendsto (fun t : ℝ => y + t • y) (𝓝 0) (𝓝 y) := by
      simpa using hl.continuousAt.tendsto
    filter_upwards [ht.eventually hev] with t ht
    have e := congrArg (fun x : Plane => x 0) (mk_rep_eq_iff.1 ht.2)
    simpa [cubicLogs, y] using e.symm
  have h3 := h1.congr_of_eventuallyEq h2.symm
  exact one_ne_zero (((hasDerivAt_id (0 : ℝ)).const_add 1).unique h3)

/-- A family with a strip of classes twice and the trivial action is no chart. -/
theorem not_isOrbifoldChart_sheets :
    ¬ IsOrbifoldChart 𝓘(ℝ, ℝ) positive (rep 0) sheetDomain
      (fun q => rep (sheetLogs q)) fun _ => id := by
  intro h
  let q : Plane := EuclideanSpace.single 0 (1 / 2)
  let q' : Plane := EuclideanSpace.single 0 (5 / 2)
  have e : sheetLogs q = sheetLogs q' := by
    ext i
    fin_cases i <;> norm_num [sheetLogs, q, q']
  obtain ⟨k, -, hk⟩ := (h.mk_eq_mk_iff q (Or.inl (by norm_num [q])) q'
    (Or.inr (by norm_num [q']))).1 (congrArg (fun z => HomConj.mk (rep z)) e)
  exact absurd (congrArg (fun x : Plane => x 0) hk) (by norm_num [q, q'])

/-- Two sheets over one strip, exchanged by the negative numbers, are no chart: the centre acts. -/
theorem not_isOrbifoldChart_swapped :
    ¬ IsOrbifoldChart 𝓘(ℝ, ℝ) positive (rep 0) SwappedSheets.domain
      (fun q => rep (SwappedSheets.logs q)) SwappedSheets.act := fun h =>
  SwappedSheets.act_neg_one_ne.2 (h.eqOn_center (-1)
    (Subgroup.mem_center_iff.2 fun g => mul_comm g (-1)) SwappedSheets.act_neg_one_ne.1)

/-- A family without parameters near the centre is no chart. -/
theorem not_isOrbifoldChart_empty :
    ¬ IsOrbifoldChart 𝓘(ℝ, ℝ) positive (rep 0) ⊥ (fun q => rep q) fun _ => id := fun h =>
  (h.zero_mem : (0 : Plane) ∈ (⊥ : TopologicalSpace.Opens Plane))

/-- The family has to stay in the set: the exponentials are no chart of the trivial representation
alone. -/
theorem not_isOrbifoldChart_outside :
    ¬ IsOrbifoldChart 𝓘(ℝ, ℝ) {rep 0} (rep 0) ⊤ (fun q => rep q) fun _ => id := fun h => by
  have e : (EuclideanSpace.single 0 1 : Plane) = 0 := rep_injective (h.mapsTo trivial)
  simpa using congrArg (fun x : Plane => x 0) e

/-! ### A cone point of order four -/

section ConePoint

open ConePoint (FreeTwo Motion Space rot rotate mk)

/-- The centraliser of the apex is finite: the four turns. -/
theorem finite_centralizer_apex : ((QuotientGroup.mk : Motion → Motion ⧸ Subgroup.center Motion) ''
    {h | (MulAut.conj h).toMonoidHom.comp ConePoint.apex = ConePoint.apex}).Finite :=
  (((Set.finite_range fun r : ConePoint.Rot => mk 0 r)).subset fun h hh =>
    ⟨h.2, ConePoint.ext_parts ((ConePoint.conj_comp_apex_iff h).1 hh).symm rfl⟩).image _

/-- **A non-trivial action**: the plane with the four turns by right angles is a chart at the
representation of the free group on two letters in the motions of the plane that sends both
letters to the quarter turn, and the turns move parameters. -/
theorem cone_isOrbifoldChart :
    IsOrbifoldChart ConePoint.model Set.univ ConePoint.apex ⊤ ConePoint.rep ConePoint.act ∧
      ∃ h q, ConePoint.act h q ≠ q := by
  refine ⟨?_, ?_⟩
  · exact
    { zero_mem := trivial
      map_zero := rfl
      mapsTo := fun _ _ => trivial
      contMDiffOn := fun γ => (ConePoint.contMDiff_rep γ).contMDiffOn
      isOpen_image := fun O _ hO => ConePoint.isOpen_image_mk_rep hO
      finite_centralizer := finite_centralizer_apex
      action := fun h _ => ⟨fun q hq => hq, (rotate h.2).contDiff.contDiffOn, map_zero _⟩
      eqOn_center := fun h hh q _ => by
        rw [ConePoint.eq_one_of_mem_center hh]
        exact ConePoint.rotate_one q
      eqOn_mul := fun h k _ _ q _ => ConePoint.rotate_mul h.2 k.2 q
      mk_eq_mk_iff := fun q _ q' _ => (ConePoint.mk_rep_eq_iff q q').trans
        ⟨fun ⟨r, hr⟩ => ⟨mk 0 r, (ConePoint.conj_comp_apex_iff _).2 rfl, hr⟩,
          fun ⟨h, _, hh⟩ => ⟨h.2, hh⟩⟩
      exists_lift := fun τ y hτ q _ e =>
        (ConePoint.exists_lift_rep τ y hτ e).elim fun s ⟨hs, hy, hev⟩ =>
          ⟨s, hs, hy, hev.mono fun w hw => ⟨trivial, hw⟩⟩
      existsUnique_velocity := ConePoint.existsUnique_velocity_rep
      velocity_equivariant := fun h _ v => by
        rw [ConePoint.fderiv_act]
        exact ConePoint.velocity_equivariant_rep h v }
  · refine ⟨mk 0 rot, ConePoint.coord.symm 1, fun e => ?_⟩
    have e' := congrArg ConePoint.coord e
    rw [ConePoint.act, ConePoint.coord_rotate, ContinuousLinearEquiv.apply_symm_apply] at e'
    simpa [ConePoint.turn_rot] using congrArg Complex.re e'

theorem turn_rot_inv : ConePoint.turn rot⁻¹ = -Complex.I := by
  have h := ConePoint.turn_mul_inv rot
  rw [ConePoint.turn_rot] at h
  linear_combination (-Complex.I) * h + ConePoint.turn rot⁻¹ * Complex.I_mul_I

/-- With the inverse turns the velocities are not equivariant. -/
theorem not_isOrbifoldChart_twist :
    ¬ IsOrbifoldChart ConePoint.model Set.univ ConePoint.apex ⊤ ConePoint.rep ConePoint.twist :=
  fun h => by
  obtain ⟨X, hX⟩ := h.velocity_equivariant (mk 0 rot) ((ConePoint.conj_comp_apex_iff _).2 rfl)
    (ConePoint.coord.symm 1)
  have e : ∀ b, ConePoint.turn rot * ConePoint.weight (FreeGroup.of b) =
      ConePoint.turn rot⁻¹ * ConePoint.weight (FreeGroup.of b) +
        (ConePoint.turn (ConePoint.rotation (FreeGroup.of b)) * ConePoint.part X -
          ConePoint.part X) := fun b => by
    have h1 := congrArg ConePoint.part (hX (FreeGroup.of b))
    rw [ConePoint.part_ad, ConePoint.part_add, ConePoint.part_velocity, ConePoint.part_velocity,
      ConePoint.part_coboundary, ContinuousLinearEquiv.apply_symm_apply,
      show fderiv ℝ (ConePoint.twist (mk 0 rot)) 0 = rotate rot⁻¹ from
        ContinuousLinearMap.fderiv _,
      ConePoint.coord_rotate, ContinuousLinearEquiv.apply_symm_apply] at h1
    simpa using h1
  have hb : ∀ b, ConePoint.weight (FreeGroup.of b) = (if b then 1 else 0) ∧
      ConePoint.rotation (FreeGroup.of b) = rot := fun b => by
    rw [ConePoint.weight, ConePoint.rotation, ConePoint.repC, FreeGroup.lift_apply_of]
    exact ⟨rfl, rfl⟩
  have ht := e true
  have hf := e false
  simp only [(hb _).1, (hb _).2, turn_rot_inv, ConePoint.turn_rot, if_true, if_false,
    Bool.false_eq_true] at ht hf
  have : (2 : ℂ) * Complex.I = 0 := by linear_combination ht - hf
  simp at this

/-- With two turns exchanged far from the origin the maps are no action. -/
theorem not_isOrbifoldChart_bend :
    ¬ IsOrbifoldChart ConePoint.model Set.univ ConePoint.apex ConePoint.twoPieces ConePoint.rep
        ConePoint.bend := fun h => by
  let q : Space := ConePoint.coord.symm 3
  have hn : ‖q‖ = 3 := by simp [← ConePoint.norm_coord, q]
  have hq : q ∈ ConePoint.twoPieces := Or.inr (by rw [hn]; norm_num)
  have hc := (ConePoint.conj_comp_apex_iff (mk 0 rot)).2 rfl
  have e := h.eqOn_mul (mk 0 rot) (mk 0 rot) hc hc hq
  have hfar : ∀ p : Space, ‖p‖ = 3 → ∀ k : Motion,
      ConePoint.bend k p = rotate (Equiv.swap rot (rot * rot) k.2) p := fun p hp k =>
    if_neg (by rw [hp]; norm_num)
  have h2 : (mk 0 rot * mk 0 rot : Motion).2 = rot * rot := rfl
  have h1 : (mk 0 rot : Motion).2 = rot := rfl
  rw [Function.comp_apply, hfar q hn, hfar q hn, hfar _ (by rw [ConePoint.norm_rotate, hn]), h2, h1,
    Equiv.swap_apply_left, Equiv.swap_apply_right] at e
  have e' := congrArg (fun p => (ConePoint.coord p).re) e
  simp [ConePoint.coord_rotate, ConePoint.turn_rot, q] at e'

/-- Continuous functions that agree inside the unit circle agree at a point of it. -/
theorem eq_at_one {X : Type*} [TopologicalSpace X] [T2Space X] {f g : Space → X}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ q, ‖q‖ < 1 → f q = g q) :
    f (ConePoint.coord.symm 1) = g (ConePoint.coord.symm 1) := by
  have hc : closure (Metric.ball (0 : Space) 1) = Metric.closedBall 0 1 :=
    closure_ball 0 one_ne_zero
  refine Set.EqOn.closure (s := Metric.ball (0 : Space) 1)
    (fun q hq => h q (mem_ball_zero_iff.1 hq)) hf hg (hc ▸ mem_closedBall_zero_iff.2 ?_)
  simp [← ConePoint.norm_coord]

/-- A family that jumps by a translation at the unit circle is no chart, though it has the classes
of the chart. -/
theorem not_isOrbifoldChart_jump :
    ¬ IsOrbifoldChart ConePoint.model Set.univ ConePoint.apex ⊤ ConePoint.jump ConePoint.act :=
  fun h => by
  have hc := (contMDiffOn_univ.1 (h.contMDiffOn (FreeGroup.of false))).continuous
  have e := eq_at_one (ConePoint.contMDiff_translationPart.continuous.comp hc)
    (continuous_const (y := (0 : ℂ))) fun q hq => by
      rw [Function.comp_apply, ConePoint.jump, if_pos hq, ConePoint.rep_false, ConePoint.mk_fst]
  rw [Function.comp_apply, ConePoint.jump, if_neg (by simp [← ConePoint.norm_coord])] at e
  have e' := (congrArg Prod.fst (ConePoint.conj_eq (mk 1 1) (mk 0 rot))).symm.trans
    ((congrArg (fun g => (mk 1 1 * g * (mk 1 1)⁻¹).1) (ConePoint.rep_false _).symm).trans e)
  exact ConePoint.one_sub_I_ne (by simpa [ConePoint.turn_rot] using e')

/-- An action that changes from the turns to the inverse turns at the unit circle makes no chart. -/
theorem not_isOrbifoldChart_mixed :
    ¬ IsOrbifoldChart ConePoint.model Set.univ ConePoint.apex ⊤ ConePoint.rep ConePoint.mixed :=
  fun h => by
  have hc := (contDiffOn_univ.1 (h.action (mk 0 rot)
    ((ConePoint.conj_comp_apex_iff _).2 rfl)).2.1).continuous
  have e := eq_at_one hc (rotate rot).continuous fun q hq => if_pos hq
  rw [ConePoint.mixed, if_neg (by simp [← ConePoint.norm_coord]), ConePoint.twist] at e
  have e' := congrArg (fun p => (ConePoint.coord p).im) e
  simp only [ConePoint.coord_rotate, ConePoint.mk_snd, turn_rot_inv, ConePoint.turn_rot,
    ContinuousLinearEquiv.apply_symm_apply] at e'
  norm_num at e'

/-- The plane without a point off the apex is no chart: the turns do not keep it. -/
theorem not_isOrbifoldChart_punctured :
    ¬ IsOrbifoldChart ConePoint.model Set.univ ConePoint.apex
        ⟨{ConePoint.coord.symm 1}ᶜ, isOpen_compl_singleton⟩ ConePoint.rep ConePoint.act :=
  fun h => by
  have hm := (h.action (mk 0 rot) ((ConePoint.conj_comp_apex_iff _).2 rfl)).1
    (show ConePoint.coord.symm (-Complex.I) ∈ ({ConePoint.coord.symm 1}ᶜ : Set Space) from
      fun e => by simpa using congrArg Complex.re (ConePoint.coord.symm.injective e))
  refine hm (ConePoint.coord.injective ?_)
  rw [ConePoint.act, ConePoint.coord_rotate]
  simp [ConePoint.turn_rot]

end ConePoint

/-! ### Signs -/

/-- The trivial representation of an infinite sum of groups of order two in the real units has no
first cohomology, but it is a limit of signs, and its class alone is no chart. -/
theorem not_isOrbifoldChart_signs :
    ¬ IsOrbifoldChart 𝓘(ℝ, ℝ) Set.univ (1 : Multiplicative (ℕ →₀ ZMod 2) →* ℝˣ) ⊤
        (fun _ : EuclideanSpace ℝ (Fin 0) => 1) fun _ => id := fun h => by
  let χ : ℕ → (Multiplicative (ℕ →₀ ZMod 2) →* ℝˣ) := fun n =>
    MonoidHom.mk' (fun γ => Units.map (Int.castRingHom ℝ) ((-1 : ℤˣ) ^ γ.toAdd n)) fun γ δ => by
      rw [toAdd_mul, Finsupp.add_apply, uzpow_add, map_mul]
  let _ := homTopology (Multiplicative (ℕ →₀ ZMod 2)) ℝˣ
  have hχ : Filter.Tendsto χ Filter.atTop (𝓝 1) := by
    rw [nhds_induced, Filter.tendsto_comap_iff]
    refine tendsto_pi_nhds.2 fun γ => tendsto_const_nhds.congr' ?_
    filter_upwards [γ.toAdd.support.finite_toSet.eventually_cofinite_notMem.filter_mono
      Nat.cofinite_eq_atTop.ge] with n hn
    have h0 : γ.toAdd n = 0 := Finsupp.notMem_support_iff.1 hn
    simp [χ, h0]
  obtain ⟨n, q, -, hq⟩ := (hχ.eventually_mem ((isOpen_coinduced.1
    (h.isOpen_image _ subset_rfl isOpen_univ)).mem_nhds ⟨0, trivial, rfl⟩)).exists
  obtain ⟨g, hg⟩ := Quotient.exact hq
  have e := congrArg Units.val (DFunLike.congr_fun hg (Multiplicative.ofAdd (Finsupp.single n 1)))
  simp [χ] at e
  norm_num at e

/-! ### An infinite group -/

section Quaternions

open QuaternionLine (Line)
open scoped Quaternion

/-- **The group of a chart is finite**: at the trivial representation of `ℤ` in the quaternionic
units the classes near it are the quaternions modulo conjugation by the rotations, which is no
orbifold chart. -/
theorem not_isOrbifoldChart_quaternion :
    ¬ IsOrbifoldChart 𝓘(ℝ, ℍ[ℝ]) Set.univ (1 : Line →* ℍ[ℝ]ˣ) QuaternionLine.domain
        QuaternionLine.rep QuaternionLine.act := fun h => by
  let u : ℝ → ℍ[ℝ]ˣ := fun t => Units.mk0 (1 + t • (QuaternionLine.unitI : ℍ[ℝ])) fun e => by
    simpa [QuaternionLine.units_apply] using congrArg QuaternionAlgebra.re e
  have hv : ∀ t, ((u t : ℍ[ℝ]ˣ) : ℍ[ℝ]) = 1 + t • (QuaternionLine.unitI : ℍ[ℝ]) := fun t => rfl
  refine Set.infinite_univ (α := ℝ) (Set.Finite.of_finite_image
    (f := fun t => (QuotientGroup.mk (u t) : ℍ[ℝ]ˣ ⧸ Subgroup.center ℍ[ℝ]ˣ))
    (h.finite_centralizer.subset ?_) fun s _ t _ e => ?_)
  · rintro _ ⟨t, -, rfl⟩
    exact ⟨u t, MonoidHom.ext fun γ => by simp, rfl⟩
  · have hc := Subgroup.mem_center_iff.1 (QuotientGroup.eq.1 e) QuaternionLine.unitJ
    have hc' := congrArg Units.val hc
    have hm := congrArg Units.val (mul_inv_cancel_left (u s) (u t))
    simp only [Units.val_mul, hv] at hc' hm
    generalize ((↑(u s)⁻¹ : ℍ[ℝ]) * (1 + t • (QuaternionLine.unitI : ℍ[ℝ]))) = c at hc' hm
    have k1 := congrArg QuaternionAlgebra.imK hc'
    have m0 := congrArg QuaternionAlgebra.re hm
    have m1 := congrArg QuaternionAlgebra.imI hm
    simp [QuaternionLine.units_apply] at k1 m0 m1
    have hI : c.imI = 0 := by linarith
    rw [hI] at m0 m1
    simp at m0 m1
    rw [m0] at m1
    simpa using m1

end Quaternions

/-! ### Consequences -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] {π : Type} [Group π] {d : ℕ} {U : Set (π →* G)} {φ : π →* G}
  {D : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))} {σ : EuclideanSpace ℝ (Fin d) → (π →* G)}
  {a : G → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- The classes of a chart are an open set around the class of the centre, inside those of `U`. -/
theorem image_mem (h : IsOrbifoldChart I U φ D σ a) :
    IsOpen[homConjTopology π G] ((fun q => HomConj.mk (σ q)) '' (D : Set _)) ∧
      HomConj.mk φ ∈ (fun q => HomConj.mk (σ q)) '' (D : Set _) ∧
      (fun q => HomConj.mk (σ q)) '' (D : Set _) ⊆ HomConj.mk '' U :=
  ⟨h.isOpen_image _ subset_rfl D.isOpen, ⟨0, h.zero_mem, by simp [h.map_zero]⟩,
    fun _ ⟨q, hq, e⟩ => ⟨σ q, h.mapsTo hq, e⟩⟩

/-- The identity acts trivially and the inverse of an element of the centraliser inverts it. -/
theorem action_inv (h : IsOrbifoldChart I U φ D σ a) {k : G}
    (hk : (MulAut.conj k).toMonoidHom.comp φ = φ) :
    Set.EqOn (a 1) id (D : Set _) ∧ Set.EqOn (a k⁻¹ ∘ a k) id (D : Set _) := by
  have h1 := h.eqOn_center 1 (Subgroup.one_mem _)
  have hk' : (MulAut.conj k⁻¹).toMonoidHom.comp φ = φ := by
    refine MonoidHom.ext fun γ => ?_
    have e : k * φ γ * k⁻¹ = φ γ := DFunLike.congr_fun hk γ
    show k⁻¹ * φ γ * k⁻¹⁻¹ = φ γ
    calc k⁻¹ * φ γ * k⁻¹⁻¹ = k⁻¹ * (k * φ γ * k⁻¹) * k := by rw [e, inv_inv]
      _ = φ γ := by group
  refine ⟨h1, fun q hq => ?_⟩
  rw [← h.eqOn_mul k⁻¹ k hk' hk hq, inv_mul_cancel]
  exact h1 hq

/-- The finite group of the chart: each class is that of finitely many parameters. -/
theorem finite_fiber (h : IsOrbifoldChart I U φ D σ a) {q : EuclideanSpace ℝ (Fin d)}
    (hq : q ∈ D) : {q' ∈ (D : Set _) | HomConj.mk (σ q') = HomConj.mk (σ q)}.Finite := by
  refine ((h.finite_centralizer.image fun x => a x.out q)).subset fun q' ⟨hq', e⟩ => ?_
  obtain ⟨k, hk, rfl⟩ := (h.mk_eq_mk_iff q hq q' hq').1 e.symm
  refine ⟨_, ⟨k, hk, rfl⟩, ?_⟩
  obtain ⟨⟨z, hz⟩, hout⟩ := QuotientGroup.mk_out_eq_mul (Subgroup.center G) k
  have hz' : (MulAut.conj z).toMonoidHom.comp φ = φ := MonoidHom.ext fun γ => by
    show z * φ γ * z⁻¹ = φ γ
    rw [← Subgroup.mem_center_iff.1 hz (φ γ), mul_inv_cancel_right]
  show a _ q = a k q
  rw [hout, h.eqOn_mul k z hk hz' hq, Function.comp_apply, h.eqOn_center z hz hq]
  rfl

/-- Where the centraliser is central the classes are parametrised injectively. -/
theorem injOn_of_centralizer_le_center (h : IsOrbifoldChart I U φ D σ a)
    (hφ : φ ∈ centralLocus π G) : Set.InjOn (fun q => HomConj.mk (σ q)) (D : Set _) :=
  fun q hq q' hq' e => by
  obtain ⟨k, hk, rfl⟩ := (h.mk_eq_mk_iff q hq q' hq').1 e
  exact (h.eqOn_center k (hφ k hk) hq).symm

/-- The source's setting. -/
theorem exists_chart_of_surfaceGroup {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] {G : Type*} [TopologicalSpace G] [T2Space G]
    [CompactSpace G] [ConnectedSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G] {g : ℕ} (hg : 1 ≤ g) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ (k : G) (a b : E), B (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = B a b)
    (hsym : ∀ a b : E, B a b = B b a) (hnd : ∀ a, (∀ b, B a b = 0) → a = 0)
    {φ : SurfaceGroup g →* G}
    (hφ : φ ∈ minimalInfinitesimalCentralizer 𝓘(ℝ, E) G (SurfaceGroup g)) :
    ∃ (d : ℕ) (D : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (σ : EuclideanSpace ℝ (Fin d) → _)
      (a : G → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      IsOrbifoldChart 𝓘(ℝ, E) (minimalInfinitesimalCentralizer 𝓘(ℝ, E) G (SurfaceGroup g))
        φ D σ a :=
  ⟨_, exists_isOrbifoldChart (MulEquiv.refl _) hg B hB hsym hnd hφ⟩

end

end Goldman.OrbifoldChartSanity
