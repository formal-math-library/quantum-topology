/-
Ambient isotopies from motions of turned polar graphs with heights.
-/
import Canon.Bridge.Proofs.Clasper.Polar.Core
import Canon.Lemmas.Clasper.TreeSurgery.Carry

/-!
# Moving turned polar graphs

A motion of a polar graph `φ ↦ (R v φ, H v φ)` that starts from the standard core and keeps the
copies turned to chosen slots apart extends, radially and vertically, to a motion of a
neighbourhood of the cores, and so is induced by an ambient isotopy.

## Main definitions and results

* `Clasper.Polar.movingRegion`: where the motions of this bridge take place.
* `Clasper.Polar.shiftMap`: the radial and vertical extension.
* `Clasper.Polar.exists_stage`: the isotopy.
-/

open Set Function Real Filter Metric
open scoped ContDiff Topology Manifold

noncomputable section

namespace Clasper.Polar

/-- The bound on the radii of the graphs to which the cores are moved: a little outside the core,
and `219 / 100` where the core is nearer to the origin. -/
def radiusBound (φ : ℝ) : ℝ := max (coreRadius φ + 1 / 200) (219 / 100)

theorem coreRadius_le_radiusBound (φ : ℝ) : coreRadius φ ≤ radiusBound φ :=
  le_max_of_le_left (by linarith)

/-- The standard cores at the slots in `K`, and the points turned to these slots that lie within
`Clasper.Polar.radiusBound` away from the band, at heights less than `1`. -/
def movingRegion (K : Set (Fin 3)) : Set (ℝ × ℂ) :=
  {p | ∃ k ∈ K, ∃ φ ρ h, p = slotRot k (polarPoint φ ρ h) ∧
    ((ρ = coreRadius φ ∧ h = coreHeight φ) ∨
      (cos φ < 9 / 10 ∧ |h| < 1 ∧ 1 / 2 < ρ ∧ ρ ≤ radiusBound φ))}

/-- The core at a slot. -/
def slotCore (k : Fin 3) : Set (ℝ × ℂ) := slotRot k '' range fun t => stdTube (t, 0)

/-- The map that moves the point with angle `φ` by `δ φ` along its ray and by `η` upwards. -/
def shiftMap (δ : ℝ → ℝ) (η : ℂ → ℝ) (q : ℝ × ℂ) : ℝ × ℂ :=
  polarPoint q.2.arg (‖q.2‖ + δ q.2.arg) (q.1 + η q.2)

theorem shiftMap_zero (q : ℝ × ℂ) : shiftMap (fun _ => 0) (fun _ => 0) q = q := by
  simp [shiftMap, polarPoint, Complex.norm_mul_exp_arg_mul_I]

theorem exp_arg_polarPoint {φ ρ : ℝ} (h : 0 < ρ) :
    Complex.exp (((ρ : ℂ) * Complex.exp (φ * Complex.I)).arg * Complex.I) =
      Complex.exp (φ * Complex.I) := by
  have h' := Complex.norm_mul_exp_arg_mul_I ((ρ : ℂ) * Complex.exp (φ * Complex.I))
  rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
    Real.norm_of_nonneg h.le] at h'
  exact mul_left_cancel₀ (by exact_mod_cast h.ne') h'

theorem contDiffAt_argFamily {R : ℝ → ℝ → ℝ} (hR : ContDiff ℝ ∞ (uncurry R))
    (hRp : ∀ v, Periodic (R v) (2 * π)) {v : ℝ} {ζ : ℂ} (h : ζ ≠ 0) :
    ContDiffAt ℝ ∞ (fun x : ℝ × ℂ => R x.1 x.2.arg) (v, ζ) := by
  obtain ⟨θ, hθ, he⟩ := exists_argBranch h
  refine (hR.contDiffAt.comp (v, ζ)
    (contDiffAt_fst.prodMk (hθ.comp (v, ζ) contDiffAt_snd))).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd.eventually he] with x hx
  exact periodic_eq (hRp x.1) hx.symm

/-- A motion along the rays is smooth off the origin. -/
theorem contDiffAt_radial {δ : ℝ → ℝ → ℝ} (hδ : ContDiff ℝ ∞ (uncurry δ))
    (hδp : ∀ v, Periodic (δ v) (2 * π)) {v : ℝ} {ζ : ℂ} (h : ζ ≠ 0) :
    ContDiffAt ℝ ∞ (fun x : ℝ × ℂ => ((‖x.2‖ + δ x.1 x.2.arg : ℝ) : ℂ) *
      Complex.exp (x.2.arg * Complex.I)) (v, ζ) := by
  have he : ContDiff ℝ ∞ fun φ : ℝ => Complex.exp (φ * Complex.I) :=
    (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
  have hep : Periodic (fun φ : ℝ => Complex.exp (φ * Complex.I)) (2 * π) := fun φ => by
    push_cast
    rw [add_mul, Complex.exp_periodic]
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp (v, ζ)
    ((contDiffAt_snd.norm ℝ h).add (contDiffAt_argFamily hδ hδp h))).mul
    (ContDiffAt.comp (v, ζ) (g := fun η : ℂ => Complex.exp (η.arg * Complex.I))
      (contDiffAt_comp_arg he hep h) contDiffAt_snd)

theorem isCompact_slotCore (k : Fin 3) : IsCompact (slotCore k) := by
  have hp : Periodic (fun t : ℝ => stdTube (t, 0)) (2 * π) := fun t => by
    refine Prod.ext ?_ ?_
    · simp only [stdTube]
      rw [show 3 * (t + 2 * π) = 3 * t + (3 : ℕ) * (2 * π) by push_cast; ring,
        sin_add_nat_mul_two_pi]
    · simp only [stdTube]
      push_cast
      rw [add_mul (t : ℂ), Complex.exp_periodic]
  have hc : Continuous fun t : ℝ => stdTube (t, 0) :=
    contDiff_stdTube.continuous.comp (continuous_id.prodMk continuous_const)
  exact (hp.compact_of_continuous (by positivity) hc).image (contDiff_slotRot k).continuous

theorem mem_slotCore {k : Fin 3} {p : ℝ × ℂ} :
    p ∈ slotCore k ↔ ∃ φ, p = slotRot k (polarPoint φ (coreRadius φ) (coreHeight φ)) := by
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨_, congrArg _ (polarPoint_arg t).symm⟩
  · rintro ⟨φ, rfl⟩
    obtain ⟨t, ht⟩ := exists_stdTube_eq φ
    exact ⟨_, ⟨t, rfl⟩, congrArg _ ht⟩

/-- The points nearer to one core than to the other two. -/
def coreZone (k : Fin 3) : Set (ℝ × ℂ) :=
  {p | ∀ k', k' ≠ k → infDist p (slotCore k) < infDist p (slotCore k')} ∩
    {p | (slotRotInv k p).2 ≠ 0 ∧ (slotRotInv k p).2 ≠ 1}

theorem isOpen_coreZone (k : Fin 3) : IsOpen (coreZone k) := by
  refine IsOpen.inter ?_ ?_
  · simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun k' => isOpen_iInter_of_finite fun _ =>
      isOpen_lt (continuous_infDist_pt _) (continuous_infDist_pt _)
  · have hc : Continuous fun p : ℝ × ℂ => (slotRotInv k p).2 :=
      continuous_const.mul continuous_snd
    exact (isOpen_ne.preimage hc).inter (isOpen_ne.preimage hc)

theorem slotCore_subset_coreZone (k : Fin 3) : slotCore k ⊆ coreZone k := by
  intro p hp
  refine ⟨fun k' hk' => ?_, ?_⟩
  · rw [infDist_zero_of_mem hp]
    refine (isCompact_slotCore k').isClosed.notMem_iff_infDist_pos
      (range_nonempty _ |>.image _) |>.1 ?_
    rintro ⟨_, ⟨t', rfl⟩, h'⟩
    obtain ⟨_, ⟨t, rfl⟩, rfl⟩ := hp
    exact slotRot_stdTube_ne_of_ne hk'.symm t t' (w := 0) (w' := 0) (by simp) (by simp) h'.symm
  · obtain ⟨φ, rfl⟩ := mem_slotCore.1 hp
    simp only [mem_ofPred_eq, slotRotInv_slotRot, polarPoint]
    refine ⟨mul_ne_zero (by exact_mod_cast (coreRadius_pos φ).ne') (Complex.exp_ne_zero _),
      fun e => ?_⟩
    have := norm_coreRadius_sub_one φ
    rw [e] at this
    norm_num at this

theorem eq_of_mem_coreZone {k k' : Fin 3} {p : ℝ × ℂ} (h : p ∈ coreZone k)
    (h' : p ∈ coreZone k') : k = k' := by
  by_contra hne
  exact (h.1 k' (Ne.symm hne)).asymm (h'.1 k hne)

/-- **A stage of the isotopy.**  The motion `(R, H)` of the polar graph with heights, where `H` is
that of the core raised by `η`, keeps in the moving region and keeps the copies at the slots in
`K` apart.  Then an isotopy supported in an open set around the moving region carries, near each
core, the position at time `0` of the shift to the position at time `1`. -/
theorem exists_stage {K : Set (Fin 3)} {R : ℝ → ℝ → ℝ} (hR : ContDiff ℝ ∞ (uncurry R))
    (hRp : ∀ v, Periodic (R v) (2 * π)) {η : ℝ → ℂ → ℝ}
    (hη : ∀ v ζ, ζ ≠ 0 → ζ ≠ 1 → ContDiffAt ℝ ∞ (uncurry η) (v, ζ))
    {H : ℝ → ℝ → ℝ} (hH : ∀ v φ,
      H v φ = coreHeight φ + η v (coreRadius φ * Complex.exp (φ * Complex.I)))
    (hband : ∀ v ∈ Icc (0 : ℝ) 1, ∀ φ, 9 / 10 ≤ cos φ →
      R v φ = coreRadius φ ∧ H v φ = coreHeight φ)
    (hin : ∀ v ∈ Icc (0 : ℝ) 1, ∀ φ, 1 / 2 < R v φ ∧ R v φ ≤ radiusBound φ ∧ |H v φ| < 1)
    (hsep : K.Subsingleton ∨ ∀ v ∈ Icc (0 : ℝ) 1, ∀ φ,
      R v φ = R v (φ - 2 * π / 3) → H v φ ≠ H v (φ - 2 * π / 3))
    {V : Set (ℝ × ℂ)} (hV : IsOpen V) (hKV : movingRegion K ⊆ V) :
    ∃ ψ : SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ), ψ.support ⊆ V ∧
      ∃ N, IsOpen N ∧ ∀ k ∈ K, slotCore k ⊆ N ∧ ∀ q, slotRot k q ∈ N ∩ coreZone k →
        ψ.toFun 1 (slotRot k (shiftMap (fun φ => R 0 φ - coreRadius φ) (η 0) q)) =
          slotRot k (shiftMap (fun φ => R 1 φ - coreRadius φ) (η 1) q) := by
  classical
  set δ : ℝ → ℝ → ℝ := fun v φ => R v φ - coreRadius φ with hδdef
  have hδ : ContDiff ℝ ∞ (uncurry δ) := hR.sub (contDiff_coreRadius.comp contDiff_snd)
  have hδp : ∀ v, Periodic (δ v) (2 * π) := fun v φ => by
    simp [hδdef, hRp v φ, periodic_coreRadius φ]
  have hHp : ∀ v, Periodic (H v) (2 * π) := fun v φ => by
    rw [hH, hH, periodic_coreHeight, periodic_coreRadius]
    congr 3
    push_cast
    rw [add_mul, Complex.exp_periodic]
  -- the piece at each core
  let m : Fin 3 → ℝ → ℝ × ℂ → ℝ × ℂ := fun k v p =>
    slotRot k (shiftMap (δ v) (η v) (slotRotInv k p))
  let piece : ℝ × ℂ → Fin 3 := fun p =>
    if p ∈ coreZone 0 then 0 else if p ∈ coreZone 1 then 1 else 2
  have hpiece : ∀ k, ∀ p ∈ coreZone k, piece p = k := fun k p hp => by
    have h0 := fun h : p ∈ coreZone 0 => eq_of_mem_coreZone h hp
    have h1 := fun h : p ∈ coreZone 1 => eq_of_mem_coreZone h hp
    simp only [piece]
    split_ifs with a b
    · exact h0 a
    · exact h1 b
    · fin_cases k <;> first | rfl | exact absurd hp (by assumption)
  let κ : ℝ → ℝ × ℂ → ℝ × ℂ := fun v p => m (piece p) v p
  set O : Set (ℝ × ℂ) := ⋃ k ∈ K, coreZone k with hOdef
  have hO : IsOpen O := isOpen_biUnion fun k _ => isOpen_coreZone k
  have hzone : ∀ p ∈ O, ∃ k ∈ K, p ∈ coreZone k ∧ ∀ᶠ x in 𝓝 p, ∀ v, κ v x = m k v x := by
    intro p hp
    obtain ⟨k, hk, hpk⟩ := mem_iUnion₂.1 hp
    exact ⟨k, hk, hpk, ((isOpen_coreZone k).eventually_mem hpk).mono fun x hx v => by
      simp only [κ, hpiece k x hx]⟩
  -- smoothness
  have hm : ∀ k v p, p ∈ coreZone k →
      ContDiffAt ℝ ∞ (fun x : ℝ × (ℝ × ℂ) => m k x.1 x.2) (v, p) := by
    intro k v p hp
    have hq : ContDiffAt ℝ ∞ (fun x : ℝ × (ℝ × ℂ) => (x.1, (slotRotInv k x.2).2)) (v, p) :=
      contDiffAt_fst.prodMk (contDiffAt_const.mul contDiffAt_snd.snd)
    have h1 := contDiffAt_radial hδ hδp (v := v) hp.2.1
    exact (contDiff_slotRot k).contDiffAt.comp (v, p)
      ((contDiffAt_snd.fst.add ((hη v _ hp.2.1 hp.2.2).comp (v, p) hq)).prodMk (h1.comp (v, p) hq))
  have hκ : ContDiffOn ℝ ∞ (fun x : ℝ × (ℝ × ℂ) => κ x.1 x.2) (univ ×ˢ O) := fun x hx => by
    obtain ⟨k, -, hk, he⟩ := hzone x.2 hx.2
    exact ((hm k x.1 x.2 hk).congr_of_eventuallyEq
      ((continuousAt_snd.eventually he).mono fun y hy => hy y.1)).contDiffWithinAt
  -- the set on which the radii stay positive and the images stay in `V`
  set F : ℝ × (ℝ × ℂ) → ℝ × (ℝ × ℂ) := fun x => (x.1, κ x.1 x.2)
  set P : Set (ℝ × (ℝ × ℂ)) := ({x | ∃ k ∈ K, x.2 ∈ coreZone k ∧
    0 < ‖(slotRotInv k x.2).2‖ + δ x.1 (slotRotInv k x.2).2.arg}) with hPdef
  have hP : IsOpen P := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨v, p⟩ ⟨k, hk, hp, hpos⟩
    have hc : ContinuousAt
        (fun x : ℝ × (ℝ × ℂ) => ‖(slotRotInv k x.2).2‖ + δ x.1 (slotRotInv k x.2).2.arg)
        (v, p) := by
      have hq : ContinuousAt (fun x : ℝ × (ℝ × ℂ) => (x.1, (slotRotInv k x.2).2)) (v, p) :=
        (continuous_fst.prodMk (continuous_const.mul continuous_snd.snd)).continuousAt
      exact hq.snd.norm.add (ContinuousAt.comp (f := fun x : ℝ × (ℝ × ℂ) =>
        (x.1, (slotRotInv k x.2).2)) (contDiffAt_argFamily hδ hδp hp.2.1).continuousAt hq)
    filter_upwards [hc.eventually (lt_mem_nhds hpos),
      continuousAt_snd.eventually ((isOpen_coreZone k).eventually_mem hp)] with x hx hx'
    exact ⟨k, hk, hx', hx⟩
  have hPO : P ⊆ univ ×ˢ O := by
    rintro x ⟨k, hk, hx, -⟩
    exact ⟨mem_univ _, mem_biUnion hk hx⟩
  -- a left inverse near each point
  have hleft : ∀ x ∈ P, ∃ L : ℝ × (ℝ × ℂ) → ℝ × (ℝ × ℂ), DifferentiableAt ℝ L (F x) ∧
      ∀ᶠ y in 𝓝 x, L (F y) = y := by
    rintro ⟨v, p⟩ hx
    obtain ⟨k, hk, hp, hpos⟩ := hx
    let back : ℝ × ℂ → ℂ := fun x =>
      ((‖x.2‖ + -δ x.1 x.2.arg : ℝ) : ℂ) * Complex.exp (x.2.arg * Complex.I)
    let L : ℝ × (ℝ × ℂ) → ℝ × (ℝ × ℂ) := fun y =>
      (y.1, slotRot k ((slotRotInv k y.2).1 - η y.1 (back (y.1, (slotRotInv k y.2).2)),
        back (y.1, (slotRotInv k y.2).2)))
    have hLF : ∀ y : ℝ × (ℝ × ℂ), y.2 ∈ coreZone k →
        0 < ‖(slotRotInv k y.2).2‖ + δ y.1 (slotRotInv k y.2).2.arg → L (F y) = y := by
      rintro ⟨u, q⟩ hy hyp
      have e : (F (u, q)).2 = m k u q := by simp only [F, κ, hpiece k q hy]
      simp only [L]
      rw [e]
      simp only [F, m, slotRotInv_slotRot, shiftMap, polarPoint]
      set z := (slotRotInv k q).2 with hz
      set r := ‖z‖ + δ u z.arg with hr
      have hn : ‖(r : ℂ) * Complex.exp (z.arg * Complex.I)‖ = r := by
        rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
          Real.norm_of_nonneg hyp.le]
      have hb : back (u, (r : ℂ) * Complex.exp (z.arg * Complex.I)) = z := by
        simp only [back]
        rw [hn, exp_arg_polarPoint hyp, periodic_eq (hδp u) (exp_arg_polarPoint hyp), hr,
          ← sub_eq_add_neg, add_sub_cancel_right, Complex.norm_mul_exp_arg_mul_I]
      rw [hb, add_sub_cancel_right]
      exact Prod.ext rfl (slotRot_slotRotInv k q)
    refine ⟨L, ?_, ?_⟩
    · set y := F (v, p) with hy
      have hy' : L y = (v, p) := hLF (v, p) hp hpos
      have hz : (slotRotInv k y.2).2 ≠ 0 := by
        simp only [hy, F, κ, hpiece k p hp, m, slotRotInv_slotRot, shiftMap, polarPoint]
        exact mul_ne_zero (by exact_mod_cast hpos.ne') (Complex.exp_ne_zero _)
      have hb : back (y.1, (slotRotInv k y.2).2) = (slotRotInv k p).2 := by
        have := congrArg (fun a : ℝ × (ℝ × ℂ) => (slotRotInv k a.2).2) hy'
        simpa [L, slotRotInv_slotRot] using this
      have hq : ContDiffAt ℝ ∞ (fun x : ℝ × (ℝ × ℂ) => (x.1, (slotRotInv k x.2).2)) y :=
        contDiffAt_fst.prodMk (contDiffAt_const.mul contDiffAt_snd.snd)
      have hbk : ContDiffAt ℝ ∞
          (fun x : ℝ × (ℝ × ℂ) => back (x.1, (slotRotInv k x.2).2)) y :=
        ContDiffAt.comp y (g := back)
          (contDiffAt_radial (δ := fun v φ => -δ v φ) hδ.neg
            (fun v φ => by simp only [hδp v φ]) hz) hq
      have hη' : ContDiffAt ℝ ∞ (uncurry η) (y.1, back (y.1, (slotRotInv k y.2).2)) := by
        rw [hb]; exact hη _ _ hp.2.1 hp.2.2
      exact (contDiffAt_fst.prodMk ((contDiff_slotRot k).contDiffAt.comp y
        ((contDiffAt_snd.fst.sub (hη'.comp y (contDiffAt_fst.prodMk hbk))).prodMk
          hbk))).differentiableAt (by simp)
    · have : IsOpen {y : ℝ × (ℝ × ℂ) | y.2 ∈ coreZone k} :=
        (isOpen_coreZone k).preimage continuous_snd
      filter_upwards [hP.eventually_mem (show (v, p) ∈ P from ⟨k, hk, hp, hpos⟩),
        this.eventually_mem hp] with y hy hy'
      obtain ⟨k', -, hk', hpos'⟩ := hy
      obtain rfl := eq_of_mem_coreZone hk' hy'
      exact hLF y hk' hpos'
  have hFs : ContDiffOn ℝ ∞ F P := (contDiff_fst.contDiffOn.prodMk hκ).mono hPO
  have hder : ∀ x ∈ P, Bijective (fderiv ℝ F x) := by
    intro x hx
    obtain ⟨L, hL, he⟩ := hleft x hx
    have hF := ((hFs.contDiffAt (hP.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have h := (hL.hasFDerivAt.comp x hF).unique ((hasFDerivAt_id x).congr_of_eventuallyEq
      (f₁ := L ∘ F) he)
    have hinj := LeftInverse.injective (g := fderiv ℝ L (F x)) (f := fderiv ℝ F x)
      fun a => DFunLike.congr_fun h a
    exact ⟨hinj, LinearMap.injective_iff_surjective
      (f := (fderiv ℝ F x).toLinearMap) |>.1 hinj⟩
  -- the tracks
  set C : Set (ℝ × ℂ) := ⋃ k ∈ K, slotCore k with hCdef
  have hC : IsCompact C := (toFinite K).isCompact_biUnion fun k _ => isCompact_slotCore k
  have htrack : ∀ v, ∀ k ∈ K, ∀ φ, κ v (slotRot k (polarPoint φ (coreRadius φ) (coreHeight φ))) =
      slotRot k (polarPoint φ (R v φ) (H v φ)) := by
    intro v k hk φ
    simp only [κ, hpiece k _ (slotCore_subset_coreZone k (mem_slotCore.2 ⟨φ, rfl⟩)), m,
      slotRotInv_slotRot, shiftMap]
    simp only [polarPoint]
    rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.norm_of_nonneg (coreRadius_pos φ).le, exp_arg_polarPoint (coreRadius_pos φ),
      periodic_eq (hδp v) (exp_arg_polarPoint (coreRadius_pos φ)), hH]
    simp [hδdef]
  have hCP : Icc (0 : ℝ) 1 ×ˢ C ⊆ P ∩ F ⁻¹' (univ ×ˢ V) := by
    rintro ⟨v, p⟩ ⟨hv, hp⟩
    obtain ⟨k, hk, hpk⟩ := mem_iUnion₂.1 hp
    obtain ⟨φ, rfl⟩ := mem_slotCore.1 hpk
    obtain ⟨h1, h2, h3⟩ := hin v hv φ
    refine ⟨⟨k, hk, slotCore_subset_coreZone k hpk, ?_⟩, mem_univ _, hKV ?_⟩
    · simp only [slotRotInv_slotRot, polarPoint]
      rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
        Real.norm_of_nonneg (coreRadius_pos φ).le,
        periodic_eq (hδp v) (exp_arg_polarPoint (coreRadius_pos φ))]
      simp only [hδdef, add_sub_cancel]
      linarith
    · show κ v _ ∈ movingRegion K
      rw [htrack v k hk]
      refine ⟨k, hk, φ, _, _, rfl, ?_⟩
      rcases le_or_gt (9 / 10) (cos φ) with hc | hc
      · exact Or.inl (hband v hv φ hc)
      · exact Or.inr ⟨hc, h3, h1, h2⟩
  have hinjC : InjOn F (Icc (0 : ℝ) 1 ×ˢ C) := by
    rintro ⟨v, p⟩ ⟨hv, hp⟩ ⟨v', p'⟩ ⟨hv', hp'⟩ h
    obtain ⟨rfl, h2⟩ := Prod.mk_inj.1 h
    obtain ⟨k, hk, hpk⟩ := mem_iUnion₂.1 hp
    obtain ⟨φ, rfl⟩ := mem_slotCore.1 hpk
    obtain ⟨k', hk', hpk'⟩ := mem_iUnion₂.1 hp'
    obtain ⟨φ', rfl⟩ := mem_slotCore.1 hpk'
    simp only at h2
    rw [htrack v k hk, htrack v k' hk'] at h2
    obtain ⟨hh, hz⟩ := Prod.mk_inj.1 h2
    simp only [polarPoint] at hh hz
    have e : ∀ (j : Fin 3) (x r : ℝ), slotDir j * ((r : ℂ) * Complex.exp (x * Complex.I)) =
        (r : ℂ) * Complex.exp ((x + 2 * π * ((j : ℕ) : ℝ) / 3 : ℝ) * Complex.I) := fun j x r => by
      rw [slotDir]
      push_cast
      rw [add_mul, Complex.exp_add]
      ring
    have hr : R v φ = R v φ' := by
      have := congrArg (‖·‖) hz
      simpa [norm_mul, show ∀ j, ‖slotDir j‖ = 1 from fun j => Complex.norm_exp_ofReal_mul_I _,
        Complex.norm_exp_ofReal_mul_I, abs_of_pos (a := R v φ) (by
        linarith [(hin v hv φ).1]), abs_of_pos (a := R v φ') (by linarith [(hin v hv φ').1])]
        using this
    have hang : Complex.exp ((φ + 2 * π * ((k : ℕ) : ℝ) / 3 : ℝ) * Complex.I) =
        Complex.exp ((φ' + 2 * π * ((k' : ℕ) : ℝ) / 3 : ℝ) * Complex.I) := by
      rw [e, e, ← hr] at hz
      exact mul_left_cancel₀ (by
        exact_mod_cast (show R v φ ≠ 0 by linarith [(hin v hv φ).1])) hz
    have hkk : k = k' := by
      by_contra hne
      rcases hsep with hs | hs
      · exact hne (hs hk hk')
      · have hf : ∀ x y, Complex.exp ((x : ℝ) * Complex.I) = Complex.exp ((y : ℝ) * Complex.I) →
            R v x = R v y ∧ H v x = H v y := fun x y he =>
          ⟨periodic_eq (hRp v) he, periodic_eq (hHp v) he⟩
        have h3 : Complex.exp ((φ' : ℝ) * Complex.I) =
            Complex.exp ((φ + 2 * π * (((k : ℕ) : ℝ) - ((k' : ℕ) : ℝ)) / 3 : ℝ) * Complex.I) := by
          have := congrArg
            (· * Complex.exp ((-(2 * π * ((k' : ℕ) : ℝ) / 3) : ℝ) * Complex.I)) hang
          simp only [← Complex.exp_add] at this
          refine (Eq.trans ?_ this.symm).trans ?_ <;> congr 1 <;> push_cast <;> ring
        have turn : ∀ x : ℝ, Complex.exp ((x + 2 * π : ℝ) * Complex.I) =
            Complex.exp (x * Complex.I) := fun x => by
          push_cast
          rw [add_mul, Complex.exp_periodic]
        obtain ⟨h4, h5⟩ | ⟨h4, h5⟩ :
            (R v φ' = R v (φ - 2 * π / 3) ∧ H v φ' = H v (φ - 2 * π / 3)) ∨
              (R v φ = R v (φ' - 2 * π / 3) ∧ H v φ = H v (φ' - 2 * π / 3)) := by
          fin_cases k <;> fin_cases k'
          all_goals first | exact absurd rfl hne | skip
          · left; refine hf _ _ (h3.trans ?_); congr 1; push_cast; ring
          · right
            refine hf _ _ ?_
            rw [← turn (φ' - 2 * π / 3)]
            have := congrArg (· * Complex.exp ((4 * π / 3 : ℝ) * Complex.I)) h3
            simp only [← Complex.exp_add] at this
            refine (Eq.trans ?_ this.symm).trans ?_ <;> congr 1 <;> push_cast <;> ring
          · right
            refine hf _ _ ?_
            have := congrArg (· * Complex.exp ((-(2 * π / 3) : ℝ) * Complex.I)) h3
            simp only [← Complex.exp_add] at this
            refine (Eq.trans ?_ this.symm).trans ?_ <;> congr 1 <;> push_cast <;> ring
          · left; refine hf _ _ (h3.trans ?_); congr 1; push_cast; ring
          · left
            refine hf _ _ (h3.trans ?_)
            rw [← turn (φ - 2 * π / 3)]
            congr 1; push_cast; ring
          · right
            refine hf _ _ ?_
            have := congrArg (· * Complex.exp ((-(2 * π / 3) : ℝ) * Complex.I)) h3
            simp only [← Complex.exp_add] at this
            refine (Eq.trans ?_ this.symm).trans ?_ <;> congr 1 <;> push_cast <;> ring
        · exact hs v hv φ (hr.trans h4) (hh.trans h5)
        · exact hs v hv φ' (hr.symm.trans h4) (hh.symm.trans h5)
    subst hkk
    have hang' : Complex.exp ((φ : ℝ) * Complex.I) = Complex.exp ((φ' : ℝ) * Complex.I) := by
      have := congrArg (· * Complex.exp ((-(2 * π * ((k : ℕ) : ℝ) / 3) : ℝ) * Complex.I)) hang
      simp only [← Complex.exp_add] at this
      refine (Eq.trans ?_ this).trans ?_ <;> congr 1 <;> push_cast <;> ring
    simp only [Prod.mk.injEq, true_and]
    rw [polarPoint, polarPoint, hang', periodic_eq periodic_coreRadius hang',
      periodic_eq periodic_coreHeight hang']
  obtain ⟨U, hU, hCU, hUinj⟩ := hinjC.exists_isOpen_superset (isCompact_Icc.prod hC)
    (fun x hx => (hFs.contDiffAt (hP.mem_nhds (hCP hx).1)).continuousAt) fun x hx => by
      obtain ⟨L, -, he⟩ := hleft x (hCP hx).1
      obtain ⟨S, hS, hS'⟩ := he.exists_mem
      exact ⟨S, hS, LeftInvOn.injOn (f₁' := L) hS'⟩
  set W : Set (ℝ × (ℝ × ℂ)) := P ∩ F ⁻¹' (univ ×ˢ V) ∩ U with hWdef
  have hW : IsOpen W := by
    refine IsOpen.inter ?_ hU
    exact hFs.continuousOn.isOpen_inter_preimage hP (isOpen_univ.prod hV)
  obtain ⟨u, N₀, -, hN₀, hu, hCN, huN⟩ := generalized_tube_lemma isCompact_Icc hC hW
    (fun x hx => ⟨hCP hx, hCU hx⟩)
  obtain ⟨A, hA, hCA, hAN⟩ := exists_compact_between hC hN₀ hCN
  obtain ⟨ψ, hψ, -, -, hψA⟩ := SupportedIsotopy.exists_carryOn hO hW
    (fun x hx => hPO hx.1.1) hκ (hUinj.mono fun x hx => hx.2) (fun x hx => hder x hx.1.1)
    zero_le_one hA (fun x hx => huN ⟨hu hx.1, hAN hx.2⟩) isClosed_empty hV
    (fun _ _ _ _ => notMem_empty _)
    (fun v hv p hp => (huN (show (v, p) ∈ u ×ˢ N₀ from ⟨hu hv, hAN hp⟩)).1.2.2)
  refine ⟨ψ, hψ, interior A, isOpen_interior, fun k hk => ⟨?_, ?_⟩⟩
  · exact fun p hp => hCA (mem_biUnion hk hp)
  · rintro q ⟨hqA, hqk⟩
    have := hψA _ (interior_subset hqA)
    simpa only [κ, hpiece k _ hqk, m, slotRotInv_slotRot] using this

end Clasper.Polar
