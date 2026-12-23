/-
The linking of the corner lines of twisted tubes with the rounded polygon.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Exteriors.MeridianTurn
import Canon.Diagram.MoveBound.Proofs.Tower.Exteriors.OffsetFields

/-!
# The twist of a tube is read by linking

The corner line of a tube with `t` whole turns more links the rounded polygon `t` times more: the
turns can be made in a short stretch in the middle of one edge, where each adds a meridian.  So
these linking numbers do not depend on the refinement, and for no turns they are bounded through
the Gauss integral of polygons.

## Main results

* `LowDimensionalTopology.Tower.eventually_linksTimes_ramp_add`: each turn adds one.
* `LowDimensionalTopology.Tower.exists_linking_cornerLine`: the linking numbers of all corner lines.
-/

open Set Filter Reidemeister
open scoped Topology RealInnerProductSpace

noncomputable section

namespace LowDimensionalTopology.Tower

open Tube

variable {k m : ℕ} {v b c : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)}
  {n : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ} {i : Fin k}

/-- The profile that turns in the second quarter of an edge. -/
def ramp (s : ℝ) : ℝ :=
  max 0 (min 1 (4 * s - 1))

/-- The profile is continuous. -/
theorem continuous_ramp : Continuous ramp := by
  unfold ramp
  fun_prop

/-- Nothing turns in the first quarter. -/
theorem ramp_eq_zero {s : ℝ} (h : s ≤ 1 / 4) : ramp s = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

/-- All has turned in the second half. -/
theorem ramp_eq_one {s : ℝ} (h : 1 / 2 ≤ s) : ramp s = 1 := by
  rw [ramp, min_eq_left (by linarith), max_eq_right zero_le_one]

variable (hout : ∀ a, IsSection (edgeVec (cyclicNext (Fin k) m) v a) (n a) (b a) (c a))
  (hin : ∀ a, IsSection (edgeVec (cyclicNext (Fin k) m) v a) (n (cyclicNext (Fin k) m a))
    (b (cyclicNext (Fin k) m a)) (c (cyclicNext (Fin k) m a)))

include hout hin in
/-- Off the second quarter of the first edge the turns make no difference. -/
theorem turnField_ramp_congr [NeZero m] (t : Fin k → ℤ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) m)
    (hout' : x ≤ 1 / 4 ∨ 1 / 2 ≤ x) :
    turnField v b t i ramp x = turnField v b 0 i ramp x := by
  have h0 : ramp 0 = 0 := ramp_eq_zero (by norm_num)
  have h1 : ramp 1 = 1 := ramp_eq_one (by norm_num)
  rcases le_total x 1 with hx1 | hx1
  · have hj : x ∈ Icc ((0 : ℤ) : ℝ) ((0 : ℤ) + 1) := by simp [hx.1, hx1]
    rw [turnField_eq hout hin h0 h1 0 hj, turnField_eq hout hin h0 h1 0 hj]
    simp only [Int.cast_zero, sub_zero]
    rcases hout' with h | h
    · simp [ramp_eq_zero h]
    · simp only [ramp_eq_one h, mul_one, turn_edgeAngle hout hin]
  · rcases hx.2.lt_or_eq with hxm | rfl
    · have hne : ((⌊x⌋ : ℤ) : ZMod m) ≠ 0 := fun h => by
        obtain ⟨z, hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h
        have h2 : (1 : ℤ) ≤ ⌊x⌋ := Int.le_floor.2 (by exact_mod_cast hx1)
        have h3 : ⌊x⌋ < (m : ℤ) := Int.floor_lt.2 (by exact_mod_cast hxm)
        have hm : (0 : ℤ) < m := by exact_mod_cast NeZero.pos m
        have hz0 : 0 < z := pos_of_mul_pos_right (a := (m : ℤ)) (by omega) hm.le
        nlinarith
      simp [turnField, edgeAngle, hne]
    · simp [turnField, h0]

include hout hin in
/-- Offsets turning by the ramp are continuous. -/
theorem continuous_turnField_ramp (t : Fin k → ℤ) : Continuous (turnField v b t i ramp) := by
  have h := (continuous_turnField (t := t) (i := i) hout hin (Ψ := fun _ => ramp)
    (continuous_ramp.comp continuous_snd) (fun _ => ramp_eq_zero (by norm_num))
      fun _ => ramp_eq_one (by norm_num)).comp (f := fun y : ℝ => ((0 : ℝ), y)) (by fun_prop)
  simp only [Function.comp_def] at h
  exact h

include hout hin in
/-- Past the middle of an edge the solid angle rises by the turns. -/
theorem linkingWith_ramp_add [NeZero m] (t : Fin k → ℤ) {ε : ℝ}
    {K : ℝ → EuclideanSpace ℝ (Fin 3)} (hK : ContDiff ℝ 1 K)
    (hKp : Function.Periodic K (2 * Real.pi))
    (hstrip : ∀ x ∈ Icc (1 / 4 : ℝ) (1 / 2), ∀ φ, polyCurve v i x +
      ε • Tube.turn (edgeDir v (i, 0)) (b (i, 0)) φ ∉ range K)
    {ℓ ℓ₀' ℓμ' : C(Circle, EuclideanSpace ℝ (Fin 3))} (hℓmiss : ∀ w, ℓ w ∉ range K)
    (hℓ : ∀ u, ℓ (Circle.exp u) = offsetCurve v i ε (turnField v b t i ramp) u)
    (hℓ₀ : ∀ u, ℓ₀' (Circle.exp u) = offsetCurve v i ε (turnField v b 0 i ramp) u)
    (hℓμ : ∀ u, ℓμ' (Circle.exp u) = meridian v b i ε u) {z : ℤ}
    (h₀ : ∀ w, ℓ₀' w ∉ range K) (e₀ : Knot.linkingWith hK hKp ℓ₀' h₀ = z)
    (hμ' : ∀ w, ℓμ' w ∉ range K) (eμ : Knot.linkingWith hK hKp ℓμ' hμ' = 1) :
    Knot.linkingWith hK hKp ℓ hℓmiss = z + t i := by
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 (NeZero.pos m)
  have hrate : 2 * Real.pi * ((m : ℝ) / (2 * Real.pi)) = m := by field_simp
  have h0 : ramp 0 = 0 := ramp_eq_zero (by norm_num)
  have h1 : ramp 1 = 1 := ramp_eq_one (by norm_num)
  set a₀ : Fin k × ZMod m := (i, 0)
  set p : ℝ → ℝ := fun s => max (1 / 4) (min (1 / 2) s)
  have hp : ∀ s, p s ∈ Icc (1 / 4 : ℝ) (1 / 2) := fun s =>
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  set g := Knot.solidAngleCircle hK hKp
  set pt : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun q =>
    polyCurve v i (p q.1) + ε • Tube.turn (edgeDir v a₀) (b a₀) q.2
  have hpt : ∀ q, pt q ∉ range K := fun q => hstrip _ (hp _) _
  let Q : C(ℝ × ℝ, ↥(range K)ᶜ) := ⟨fun q => ⟨pt q, hpt q⟩, by
    refine Continuous.subtype_mk ?_ _
    have := continuous_polyCurve v i
    simp only [pt, p, Tube.turn]
    fun_prop⟩
  obtain ⟨w₀, hw₀⟩ := Circle.exp_surjective (g (Q (0, 0)))
  obtain ⟨G, ⟨-, hG⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (g.comp Q) ((0 : ℝ), (0 : ℝ)) w₀ hw₀
  replace hG : ∀ q, Circle.exp (G q) = g (Q q) := fun q => congrFun hG q
  let ℓ₁ : C(Circle, ↥(range K)ᶜ) := ⟨fun w => ⟨ℓ w, hℓmiss w⟩, ℓ.continuous.subtype_mk _⟩
  let ℓ₀ : C(Circle, ↥(range K)ᶜ) :=
    ⟨fun w => ⟨ℓ₀' w, h₀ w⟩, ℓ₀'.continuous.subtype_mk _⟩
  let ℓμ : C(Circle, ↥(range K)ᶜ) :=
    ⟨fun w => ⟨ℓμ' w, hμ' w⟩, ℓμ'.continuous.subtype_mk _⟩
  obtain ⟨F₁, hF₁⟩ := Circle.exists_lift (g.comp ℓ₁)
  obtain ⟨F₀, hF₀⟩ := Circle.exists_lift (g.comp ℓ₀)
  have hd₁' : Circle.degree (g.comp ℓ₁) = Knot.linkingWith hK hKp ℓ hℓmiss := rfl
  have hd₀' : Circle.degree (g.comp ℓ₀) = z := e₀
  have hdμ : Circle.degree (g.comp ℓμ) = 1 := eμ
  have hGμ : ∀ (φ : ℝ) (N : ℤ),
      G (1 / 2, φ + N * (2 * Real.pi)) = G (1 / 2, φ) + N * (2 * Real.pi) := fun φ N => by
    have h := Circle.lift_add_int_mul (f := g.comp ℓμ) (F := fun y => G (1 / 2, y)) (by fun_prop)
      (fun y => by
        rw [hG]
        refine congrArg g (Subtype.ext ?_)
        show pt (1 / 2, y) = ℓμ' (Circle.exp y)
        rw [hℓμ]
        simp only [pt, p, meridian, edgeDir, a₀]
        norm_num) φ N
    rwa [hdμ, Int.cast_one, mul_one] at h
  set A₀ := edgeAngle v b (0 : Fin k → ℤ) a₀
  set A₁ := edgeAngle v b t a₀
  have hA : A₁ = A₀ + t i * (2 * Real.pi) := by simp [A₀, A₁, edgeAngle, a₀]
  set D : ℝ → ℝ := fun u =>
    G (p (u * (m / (2 * Real.pi))), A₁ * ramp (p (u * (m / (2 * Real.pi))))) -
    G (p (u * (m / (2 * Real.pi))), A₀ * ramp (p (u * (m / (2 * Real.pi))))) with hD
  have hD0 : ∀ x : ℝ, x ≤ 1 / 4 → G (p x, A₁ * ramp (p x)) - G (p x, A₀ * ramp (p x)) = 0 :=
    fun x hx => by
    have : p x = 1 / 4 := by simp only [p]; rw [min_eq_right (by linarith), max_eq_left hx]
    rw [this, ramp_eq_zero le_rfl, mul_zero, mul_zero, sub_self]
  have hD1 : ∀ x : ℝ, 1 / 2 ≤ x →
      G (p x, A₁ * ramp (p x)) - G (p x, A₀ * ramp (p x)) = t i * (2 * Real.pi) := fun x hx => by
    have : p x = 1 / 2 := by simp only [p]; rw [min_eq_left hx, max_eq_right (by norm_num)]
    rw [this, ramp_eq_one le_rfl, mul_one, mul_one, hA, hGμ, add_sub_cancel_left]
  have hDc : Continuous D := by
    have := continuous_ramp
    simp only [hD, p]
    fun_prop
  have key : ∀ u ∈ Icc (0 : ℝ) (2 * Real.pi),
      Circle.exp (F₁ u) = Circle.exp (F₀ u + D u) := fun u hu => by
    set x := u * ((m : ℝ) / (2 * Real.pi)) with hx
    have hxm : x ∈ Icc (0 : ℝ) m := ⟨mul_nonneg hu.1 (by positivity),
      (mul_le_mul_of_nonneg_right hu.2 (by positivity)).trans_eq hrate⟩
    rw [Circle.exp_add, hF₁, hF₀]
    show g (ℓ₁ (Circle.exp u)) = g (ℓ₀ (Circle.exp u)) * Circle.exp (D u)
    by_cases hmid : x ≤ 1 / 4 ∨ 1 / 2 ≤ x
    · have he : ℓ₁ (Circle.exp u) = ℓ₀ (Circle.exp u) := Subtype.ext (by
        show ℓ (Circle.exp u) = ℓ₀' (Circle.exp u)
        rw [hℓ, hℓ₀, offsetCurve, offsetCurve, ← hx,
          turnField_ramp_congr hout hin t hxm hmid])
      have hone : Circle.exp (D u) = 1 := by
        rcases hmid with h | h
        · rw [show D u = 0 from hD0 x h, Circle.exp_zero]
        · rw [show D u = t i * (2 * Real.pi) from hD1 x h, Circle.exp_int_mul_two_pi]
      rw [he, hone, mul_one]
    · push Not at hmid
      have hp' : p x = x := by
        simp only [p]; rw [min_eq_right hmid.2.le, max_eq_right hmid.1.le]
      have hval : ∀ s, offsetCurve v i ε (turnField v b s i ramp) u =
          pt (x, edgeAngle v b s a₀ * ramp x) := fun s => by
        rw [offsetCurve, ← hx, turnField_eq hout hin h0 h1 0 ⟨by simpa using hxm.1,
          by simp only [Int.cast_zero]; linarith⟩]
        simp [pt, hp', a₀]
      have e₁' : ℓ₁ (Circle.exp u) = Q (x, A₁ * ramp x) := Subtype.ext (by
        show ℓ (Circle.exp u) = pt (x, A₁ * ramp x)
        rw [hℓ, hval])
      have e₀' : ℓ₀ (Circle.exp u) = Q (x, A₀ * ramp x) := Subtype.ext (by
        show ℓ₀' (Circle.exp u) = pt (x, A₀ * ramp x)
        rw [hℓ₀, hval])
      rw [e₁', e₀', ← hG, ← hG, ← Circle.exp_add]
      simp only [hD, ← hx, hp', add_sub_cancel]
  have hD00 : D 0 = 0 := hD0 _ (by norm_num)
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) (2 * Real.pi) := ⟨le_rfl, by positivity⟩
  have hexp : Circle.exp (F₁ 0 - F₀ 0) = 1 := by
    have := key 0 hzero
    rw [hD00, add_zero] at this
    rw [Circle.exp_sub, this, div_self']
  have : PreconnectedSpace (Icc (0 : ℝ) (2 * Real.pi)) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  have hfun := Circle.eq_of_exp_eq (A := Icc (0 : ℝ) (2 * Real.pi)) (F := fun u => F₁ u)
    (G := fun u => F₀ u + D u + (F₁ 0 - F₀ 0)) (by fun_prop) (by fun_prop)
    (fun u => by rw [Circle.exp_add, hexp, mul_one]; exact key u u.2)
    ⟨0, hzero⟩ (by simp [hD00])
  have hend := congrFun hfun ⟨2 * Real.pi, ⟨by positivity, le_rfl⟩⟩
  simp only at hend
  have l1 := Circle.lift_add_two_pi F₁.continuous hF₁ 0
  have l0 := Circle.lift_add_two_pi F₀.continuous hF₀ 0
  have hDe : D (2 * Real.pi) = t i * (2 * Real.pi) := by
    refine hD1 _ ?_
    rw [hrate]; linarith
  rw [zero_add] at l1 l0
  rw [hd₁'] at l1
  rw [hd₀'] at l0
  rw [l1, l0, hDe] at hend
  have : (Knot.linkingWith hK hKp ℓ hℓmiss : ℝ) = ((z + t i : ℤ) : ℝ) := by
    push_cast
    exact mul_right_cancel₀ Real.two_pi_pos.ne' (by linarith)
  exact_mod_cast this

include hout hin in
/-- **Each turn adds one.** -/
theorem eventually_linksTimes_ramp_add [NeZero m] (hv : IsEmbedded (cyclicNext (Fin k) m) v)
    (t : Fin k → ℤ) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z,
      LinksTimes v i (offsetCurve v i ε (turnField v b 0 i ramp)) z →
        LinksTimes v i (offsetCurve v i ε (turnField v b t i ramp)) (z + t i) := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (NeZero.pos m)
  have h0 : ramp 0 = 0 := ramp_eq_zero (by norm_num)
  have h1 : ramp 1 = 1 := ramp_eq_one (by norm_num)
  set a₀ : Fin k × ZMod m := (i, 0)
  set S : Set (ℝ × EuclideanSpace ℝ (Fin 3)) :=
    (fun q : ℝ × ℝ => (q.1, Tube.turn (edgeDir v a₀) (b a₀) q.2)) ''
      (Icc (1 / 4) (1 / 2) ×ˢ Icc 0 (2 * Real.pi))
  have hcont : ∀ s, Continuous (turnField v b s i ramp) := fun s =>
    continuous_turnField_ramp hout hin s
  have hS : IsCompact S :=
    (isCompact_Icc.prod isCompact_Icc).image (by unfold Tube.turn; fun_prop)
  obtain ⟨ε₁, hε₁, hmiss₁⟩ := exists_pos_forall_offset_notMem hv (i := i) hS (by
    rintro _ ⟨⟨s, φ⟩, ⟨hs, -⟩, rfl⟩
    refine ⟨fun h => ?_, fun j hj => ?_⟩
    · have h1 := (turn_edge hout a₀ φ).1
      rw [show Tube.turn (edgeDir v a₀) (b a₀) φ = 0 from h, norm_zero] at h1
      exact zero_ne_one h1
    · have h3 : (j : ℝ) < 1 := by linarith [hj.1, hs.2]
      have h4 : (-1 : ℝ) < j := by linarith [hj.2, hs.1]
      have : j < 1 := by exact_mod_cast h3
      have : -1 < j := by exact_mod_cast h4
      obtain rfl : j = 0 := by omega
      simpa using (turn_edge hout a₀ φ).2)
  obtain ⟨ε₂, hε₂, hmiss₂⟩ := exists_pos_forall_offset_notMem hv (i := i)
    (S := (fun x => (x, turnField v b t i ramp x)) '' Icc (0 : ℝ) m)
    (isCompact_Icc.image (continuous_id.prodMk (hcont t)))
    (by rintro _ ⟨x, -, rfl⟩; exact isAcross_turnField hout hin h0 h1 x)
  filter_upwards [eventually_linksTimes_meridian hv (hout a₀).norm_eq (hout a₀).inner_eq,
    Ioc_mem_nhdsGT hε₁, Ioc_mem_nhdsGT hε₂] with ε hμ hεS hεT z hz
  have hrate : 2 * Real.pi * ((m : ℝ) / (2 * Real.pi)) = m := by field_simp
  have hcurve : ∀ s, Continuous (offsetCurve v i ε (turnField v b s i ramp)) := fun s => by
    unfold offsetCurve
    exact ((continuous_polyCurve v i).comp (by fun_prop)).add
      (((hcont s).comp (by fun_prop)).const_smul ε)
  have hper : ∀ s, Function.Periodic (offsetCurve v i ε (turnField v b s i ramp)) (2 * Real.pi) :=
    fun s u => by simp only [offsetCurve, add_mul, hrate, periodic_polyCurve v i _,
      periodic_turnField ramp _]
  have hμp : Function.Periodic (meridian v b i ε) (2 * Real.pi) := fun φ => by
    simp [meridian, Tube.turn]
  have hμc : Continuous (meridian v b i ε) := by unfold meridian Tube.turn; fun_prop
  have hC₁ : IsCompact ((fun q => polyCurve v i q.1 + ε • q.2) '' S) :=
    hS.image (by have := continuous_polyCurve v i; fun_prop)
  have hC₂ : IsCompact (offsetCurve v i ε (turnField v b t i ramp) '' Icc 0 (2 * Real.pi)) :=
    isCompact_Icc.image (hcurve t)
  have hd₁ : Disjoint ((fun q => polyCurve v i q.1 + ε • q.2) '' S) (range (polyCurve v i)) :=
    Set.disjoint_left.2 (by rintro _ ⟨q, hq, rfl⟩; exact hmiss₁ ε hεS q hq)
  have hd₂ : Disjoint (offsetCurve v i ε (turnField v b t i ramp) '' Icc 0 (2 * Real.pi))
      (range (polyCurve v i)) := Set.disjoint_left.2 (by
    rintro _ ⟨u, hu, rfl⟩
    refine hmiss₂ ε hεT (u * (m / (2 * Real.pi)), _)
      ⟨_, ⟨mul_nonneg hu.1 (by positivity), ?_⟩, rfl⟩
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm (m : ℝ)]
    exact mul_le_mul_of_nonneg_right hu.2 hm.le)
  filter_upwards [hz, hμ, eventually_roundedCurve_notMem hC₁ hd₁,
    eventually_roundedCurve_notMem hC₂ hd₂] with δ hz hμ hav₁ hav₂ K hK hKp hKe ℓ hℓ
  obtain ⟨h₀, e₀⟩ := hz K hK hKp hKe _ (Knot.curveLoop_exp _ (hcurve 0) (hper 0))
  obtain ⟨hμ', eμ⟩ := hμ K hK hKp hKe _ (Knot.curveLoop_exp _ hμc hμp)
  have hℓmiss : ∀ w, ℓ w ∉ range K := fun w ⟨s, hs⟩ => by
    obtain ⟨u, rfl⟩ := Knot.exists_exp_eq w
    obtain ⟨u', hu', hue⟩ := (hper t).exists_mem_Ico₀ Real.two_pi_pos u
    rw [hℓ, hue, hKe] at hs
    exact hav₂ _ ⟨u', ⟨hu'.1, hu'.2.le⟩, hs.symm⟩
  refine ⟨hℓmiss, linkingWith_ramp_add hout hin t hK hKp (fun x hx φ ⟨s, hs⟩ => ?_) hℓmiss hℓ
    (Knot.curveLoop_exp _ (hcurve 0) (hper 0)) (Knot.curveLoop_exp _ hμc hμp) h₀ e₀ hμ' eμ⟩
  obtain ⟨φ', hφ, hφe⟩ := (show Function.Periodic (Tube.turn (edgeDir v a₀) (b a₀))
    (2 * Real.pi) from fun y => by simp [Tube.turn]).exists_mem_Ico₀ Real.two_pi_pos φ
  rw [hKe] at hs
  refine hav₁ (s * (m / (2 * Real.pi))) ⟨(x, Tube.turn (edgeDir v a₀) (b a₀) φ'),
    ⟨(x, φ'), ⟨hx, hφ.1, hφ.2.le⟩, rfl⟩, ?_⟩
  rw [hs]
  exact congrArg (fun w => polyCurve v i x + ε • w) hφe.symm

include hout hin in
/-- **The linking numbers of the corner lines.**  They grow with the twist one by one, do not
depend on the refinement or the thickness, and without twist are at most `7000 m²`. -/
theorem exists_linking_cornerLine [NeZero m] (hv : IsEmbedded (cyclicNext (Fin k) m) v) :
    ∃ N : Fin k → ℤ, (∀ i, (N i).natAbs ≤ 7000 * m * m) ∧
      ∀ (t : Fin k → ℤ) (r : ℕ) [NeZero r], (∀ i, 7000 * ((t i).natAbs + 1) ≤ r) →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, LinksTimes v i (cornerLine v b c t r ε i) (N i + t i) := by
  have : NeZero (7000 : ℕ) := ⟨by norm_num⟩
  have hr₀ : ∀ i : Fin k, 7000 * (((0 : Fin k → ℤ) i).natAbs + 1) ≤ 7000 := fun i => by simp
  have hN : ∀ i, ∃ N : ℤ, N.natAbs ≤ 7000 * m * m ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), LinksTimes v i (offsetCurve v i ε (turnField v b 0 i ramp)) N := by
    intro i
    obtain ⟨ε₁, hε₁, h₁⟩ := exists_pos_linksTimes_cornerLine (i := i) hout hin hv hr₀
    obtain ⟨ε₂, hε₂, h₂⟩ := exists_pos_linksTimes_turnField (i := i) (t := 0) hout hin hv
      continuous_id continuous_ramp rfl rfl (ramp_eq_zero (by norm_num)) (ramp_eq_one (by norm_num))
    obtain ⟨ε₃, hε₃, h₃⟩ := exists_pos_forall_cornerLine_notMem (i := i) hout hin hv hr₀
    obtain ⟨ε, hε', hε⟩ : ∃ ε, ε ∈ Ioc (0 : ℝ) ε₁ ∧ ε ∈ Ioc (0 : ℝ) ε₃ :=
      ⟨min ε₁ ε₃, ⟨lt_min hε₁ hε₃, min_le_left _ _⟩, lt_min hε₁ hε₃, min_le_right _ _⟩
    have hoff : ∀ x, polyCurve (fun y => poly (m' := m * 7000) v (fun _ => uniformPlaces 7000) y +
        ε • refinedOffset v b c 0 7000 y 0) i x ∉ range (polyCurve v i) := fun x => by
      have h := h₃ ε hε (x / ((m * 7000 : ℕ) / (2 * Real.pi)))
      have hne : ((m * 7000 : ℕ) : ℝ) / (2 * Real.pi) ≠ 0 :=
        div_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne _)) (by positivity)
      rwa [cornerLine, Tube.cornerLoop, div_mul_cancel₀ _ hne] at h
    obtain ⟨N, hNb, hN⟩ := exists_linksTimes_polygon (v := v) (i := i) hoff
    refine ⟨N, hNb.trans_eq (by ring), ?_⟩
    filter_upwards [Ioc_mem_nhdsGT (lt_min hε₁ hε₂)] with η hη
    exact h₂ η ⟨hη.1, hη.2.trans (min_le_right _ _)⟩ η ⟨hη.1, hη.2.trans (min_le_right _ _)⟩ N
      ((h₁ ε hε' η ⟨hη.1, hη.2.trans (min_le_left _ _)⟩ N).1 hN)
  choose N hNb hN using hN
  refine ⟨N, hNb, fun t r _ hr => eventually_all.2 fun i => ?_⟩
  obtain ⟨ε₁, hε₁, h₁⟩ := exists_pos_linksTimes_cornerLine (i := i) hout hin hv hr
  obtain ⟨ε₂, hε₂, h₂⟩ := exists_pos_linksTimes_turnField (i := i) (t := t) hout hin hv
    continuous_ramp continuous_id (ramp_eq_zero (by norm_num)) (ramp_eq_one (by norm_num)) rfl rfl
  filter_upwards [hN i, eventually_linksTimes_ramp_add (i := i) hout hin hv t,
    Ioc_mem_nhdsGT (lt_min hε₁ hε₂)] with ε hNε hadd hε
  exact (h₁ ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩ ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩ _).2
    (h₂ ε ⟨hε.1, hε.2.trans (min_le_right _ _)⟩ ε ⟨hε.1, hε.2.trans (min_le_right _ _)⟩ _
      (hadd _ hNε))

end LowDimensionalTopology.Tower
