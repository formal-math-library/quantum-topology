/-
The lift of a capped body to a covering.
-/
import Canon.Lemmas.DiscEmbedding.Good.CopyInput
import Mathlib.Algebra.Module.PUnit
import Mathlib.Analysis.Convex.Star
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting

/-!
# Lifting a capped body to a covering

A capped body in `N` is a `CopyInput` for the trivial group.  For a quotient covering `p : E → N`
by `G` it lifts to one in `E`: the thickened surfaces lift as soon as the surfaces do, the caps
always do, the children and caps may be moved to the position of their parents, and then all
coincidences other than plumbings have the element `1`; each plumbing gets the element by which
the lifts of its two sheets differ.

## Main definitions

* `DiscEmbedding.CopyInput.IsLift`: lifts of the coordinates glued as below.
* `DiscEmbedding.CopyInput.IsLift.input`: the lifted body.

## Main results

* `DiscEmbedding.CopyInput.exists_isLift`: lifts exist once the cores lift.
* `DiscEmbedding.CopyInput.IsLift.exists_colour`: each plumbing has its element.
-/

open Set Complex

namespace DiscEmbedding

attribute [local instance] CopyInput.topΩ₀ CopyInput.topΩ₁

/-- A translation of the trivial group does nothing. -/
theorem unit_smul_eq {N : Type*} (g : Unit) (x : N) : g • x = x := rfl

variable {E N : Type*} [TopologicalSpace E] [TopologicalSpace N] {p : E → N}

/-- A thickening of a space whose core lifts, lifts. -/
theorem exists_lift_collar (hp : IsCoveringMap p) {A : Type*} [TopologicalSpace A] {δ : ℝ}
    (hδ : 0 < δ) {F : A × ℂ → N} (hF : ContinuousOn F {u | squareNorm u.2 < δ}) {ℓ : A → E}
    (hℓ : Continuous ℓ) (hpℓ : ∀ a, p (ℓ a) = F (a, 0)) :
    ∃ Φ : A × ℂ → E, ContinuousOn Φ {u | squareNorm u.2 < δ} ∧
      (∀ u : A × ℂ, squareNorm u.2 < δ → p (Φ u) = F u) ∧ ∀ a, Φ (a, 0) = ℓ a := by
  classical
  let S := {u : A × ℂ | squareNorm u.2 < δ}
  have hmem : ∀ (t : unitInterval) (u : S), (((u : A × ℂ).1, (t : ℝ) • (u : A × ℂ).2) : A × ℂ) ∈ S := by
    intro t u
    refine lt_of_le_of_lt ?_ (show squareNorm (u : A × ℂ).2 < δ from u.2)
    simp only [squareNorm, smul_re, smul_im, smul_eq_mul, abs_mul, abs_of_nonneg t.2.1]
    exact max_le_max (mul_le_of_le_one_left (abs_nonneg _) t.2.2)
      (mul_le_of_le_one_left (abs_nonneg _) t.2.2)
  let H : C(unitInterval × S, N) :=
    ⟨fun v => F ((v.2 : A × ℂ).1, (v.1 : ℝ) • (v.2 : A × ℂ).2),
      hF.comp_continuous (by fun_prop) fun v => hmem v.1 v.2⟩
  let f : C(S, E) := ⟨fun u => ℓ (u : A × ℂ).1, by fun_prop⟩
  have h0 : ∀ u, H (0, u) = p (f u) := fun u => by simp [H, f, hpℓ]
  refine ⟨fun u => if h : u ∈ S then hp.liftHomotopy H f h0 (1, ⟨u, h⟩) else ℓ u.1,
    ?_, fun u hu => ?_, fun a => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (show Continuous fun u : S => hp.liftHomotopy H f h0 (1, u) by fun_prop).congr fun u => ?_
    simp only [Set.domRestrict]
    rw [dif_pos u.2]
  · dsimp only
    rw [dif_pos (show u ∈ S from hu)]
    have h := congrFun (hp.liftHomotopy_lifts H f h0) (1, ⟨u, hu⟩)
    simpa [H] using h
  · have ha : (a, (0 : ℂ)) ∈ S := by simpa [S, squareNorm] using hδ
    dsimp only
    rw [dif_pos ha]
    have hc : ∀ t : unitInterval, hp.liftHomotopy H f h0 (t, ⟨(a, 0), ha⟩) = ℓ a := fun t => by
      rw [hp.const_of_comp (g := fun t : unitInterval => hp.liftHomotopy H f h0 (t, ⟨(a, 0), ha⟩))
        (by fun_prop) (fun t t' => ?_) t 0]
      · exact hp.liftHomotopy_zero H f h0 _
      · have h := congrFun (hp.liftHomotopy_lifts H f h0)
        simp only [Function.comp_apply] at h
        rw [h, h]
        simp [H]
    exact hc 1

/-- A map on a star-shaped set lifts. -/
theorem exists_lift_starConvex (hp : IsCoveringMap p) {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [ContinuousSMul ℝ V] {S : Set V} (hS : StarConvex ℝ 0 S) (h0S : (0 : V) ∈ S)
    {F : V → N} (hF : ContinuousOn F S) {e : E} (he : p e = F 0) :
    ∃ Φ : V → E, ContinuousOn Φ S ∧ (∀ u ∈ S, p (Φ u) = F u) ∧ Φ 0 = e := by
  classical
  have hmem : ∀ (t : unitInterval) (u : S), (t : ℝ) • (u : V) ∈ S := fun t u =>
    hS.smul_mem u.2 t.2.1 t.2.2
  let H : C(unitInterval × S, N) := ⟨fun v => F ((v.1 : ℝ) • (v.2 : V)),
    hF.comp_continuous (by fun_prop) fun v => hmem v.1 v.2⟩
  let f : C(S, E) := ⟨fun _ => e, continuous_const⟩
  have h0 : ∀ u, H (0, u) = p (f u) := fun u => by simp [H, f, he]
  refine ⟨fun u => if h : u ∈ S then hp.liftHomotopy H f h0 (1, ⟨u, h⟩) else e,
    ?_, fun u hu => ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (show Continuous fun u : S => hp.liftHomotopy H f h0 (1, u) by fun_prop).congr fun u => ?_
    simp only [Set.domRestrict]
    rw [dif_pos u.2]
  · dsimp only
    rw [dif_pos hu]
    have h := congrFun (hp.liftHomotopy_lifts H f h0) (1, ⟨u, hu⟩)
    simpa [H] using h
  · dsimp only
    rw [dif_pos h0S]
    rw [hp.const_of_comp (g := fun t : unitInterval => hp.liftHomotopy H f h0 (t, ⟨0, h0S⟩)) (by fun_prop)
      (fun t t' => ?_) 1 0]
    · exact hp.liftHomotopy_zero H f h0 _
    · have h := congrFun (hp.liftHomotopy_lifts H f h0)
      simp only [Function.comp_apply] at h
      rw [h, h]
      simp [H]

namespace CopyInput

variable (A : CopyInput Unit N)

/-- **Lifts of the coordinates** of a capped body, glued as below. -/
structure IsLift (p : E → N) (Φ₀ : A.Ω₀ × ℂ → E) (Φ₁ : ∀ c, A.Ω₁ c × ℂ → E)
    (Φ₂ : (Σ c, A.J c × Bool) → ℂ × ℂ → E) : Prop where
  /-- The lift of the root surface is continuous. -/
  continuous_root : ContinuousOn Φ₀ {u | squareNorm u.2 < A.δ}
  /-- The lifts of the children are continuous. -/
  continuous_child : ∀ c, ContinuousOn (Φ₁ c) {u | squareNorm u.2 < A.δ}
  /-- The lifts of the caps are continuous. -/
  continuous_cap : ∀ k, ContinuousOn (Φ₂ k) {u | ‖u.1‖ ≤ 1 ∧ squareNorm u.2 < A.δ}
  /-- The root surface is lifted. -/
  map_root : ∀ u, squareNorm u.2 < A.δ → p (Φ₀ u) = A.φ₀ u
  /-- The children are lifted. -/
  map_child : ∀ c u, squareNorm u.2 < A.δ → p (Φ₁ c u) = A.φ₁ c u
  /-- The caps are lifted. -/
  map_cap : ∀ k u, ‖u.1‖ ≤ 1 → squareNorm u.2 < A.δ → p (Φ₂ k u) = A.φ₂ k u
  /-- The lift of a cap is glued to that of its child. -/
  glue_cap : ∀ k z ρ t, z ∈ torusSquare → |acrossCoord k.2.2 z| < A.δ → ρ ∈ Ico 0 A.δ →
    |t| < A.δ → Φ₂ k (collarPoint (alongCoord k.2.2 z) ρ, ⟨acrossCoord k.2.2 z, t⟩) =
      Φ₁ k.1 (A.τ k.1 k.2.1 z, sideFlip k.2.2 ⟨ρ, t⟩)
  /-- The lift of a child is glued to that of the root surface. -/
  glue_child : ∀ c z ρ t, z ∈ torusSquare → |acrossCoord c.2 z| < A.δ → ρ ∈ Ico 0 A.δ →
    |t| < A.δ → Φ₁ c (A.rim c (alongCoord c.2 z) ρ, ⟨acrossCoord c.2 z, t⟩) =
      Φ₀ (A.σ c.1 z, sideFlip c.2 ⟨ρ, t⟩)

/-- The parameters of a collar along the curve of half `h` of a torus. -/
def collarBox (δ : ℝ) (h : Bool) : Set (ℂ × ℂ) :=
  {u | u.1 ∈ torusSquare ∧ |acrossCoord h u.1| < δ ∧ u.2.re ∈ Ico 0 δ ∧ |u.2.im| < δ}

theorem convex_collarBox (δ : ℝ) (h : Bool) : Convex ℝ (collarBox δ h) := by
  intro u hu v hv a b ha hb hab
  obtain ⟨⟨⟨u1, u2⟩, u3, u4⟩, u5, ⟨u6, u7⟩, u8⟩ := hu
  obtain ⟨⟨⟨v1, v2⟩, v3, v4⟩, v5, ⟨v6, v7⟩, v8⟩ := hv
  have hI : ∀ {x y l r : ℝ}, l < x → x ≤ r → l < y → y ≤ r →
      a * x + b * y ∈ Ioc l r := fun hx hx' hy hy' =>
    convex_Ioc _ _ ⟨hx, hx'⟩ ⟨hy, hy'⟩ ha hb hab
  have hJ : ∀ {x y : ℝ}, |x| < δ → |y| < δ → |a * x + b * y| < δ := fun hx hy =>
    abs_lt.2 (convex_Ioo (-δ) δ (abs_lt.1 hx) (abs_lt.1 hy) ha hb hab)
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · simpa using hI u1 u2 v1 v2
  · simpa using hI u3 u4 v3 v4
  · cases h <;> simpa [acrossCoord] using hJ u5 v5
  · simpa using convex_Ico (0 : ℝ) δ ⟨u6, u7⟩ ⟨v6, v7⟩ ha hb hab
  · simpa using hJ u8 v8

/-- The origin is a parameter of every collar. -/
theorem zero_mem_collarBox {δ : ℝ} (hδ : 0 < δ) (h : Bool) : (0 : ℂ × ℂ) ∈ collarBox δ h := by
  refine ⟨by simp [torusSquare], ?_, by simpa using hδ, by simpa using hδ⟩
  cases h <;> simpa [acrossCoord] using hδ

theorem squareNorm_sideFlip_mk_lt {δ ρ t : ℝ} (h : Bool) (hρ : ρ ∈ Ico 0 δ) (ht : |t| < δ) :
    squareNorm (sideFlip h ⟨ρ, t⟩) < δ := by
  rw [squareNorm_sideFlip]
  exact max_lt (by rw [abs_of_nonneg hρ.1]; exact hρ.2) ht

theorem norm_collarPoint_le (s : ℝ) {ρ : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) : ‖collarPoint s ρ‖ ≤ 1 := by
  rw [collarPoint, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
    Real.norm_of_nonneg (by linarith), mul_one]
  linarith

theorem continuous_collarPoint : Continuous fun u : ℝ × ℝ => collarPoint u.1 u.2 := by
  unfold collarPoint
  fun_prop

theorem continuous_alongCoord (h : Bool) : Continuous (alongCoord h) := by
  cases h
  exacts [Complex.continuous_re, Complex.continuous_im]

theorem continuous_acrossCoord (h : Bool) : Continuous (acrossCoord h) := by
  cases h
  exacts [Complex.continuous_im, Complex.continuous_re]

theorem continuous_sideFlip (h : Bool) : Continuous (sideFlip h) := by
  cases h
  · exact continuous_id
  · exact Complex.equivRealProdCLM.symm.continuous.comp
      (Complex.continuous_re.neg.prodMk Complex.continuous_im)

theorem continuous_acrossPoint (h : Bool) :
    Continuous fun u : ℂ × ℂ => (⟨acrossCoord h u.1, u.2.im⟩ : ℂ) :=
  Complex.equivRealProdCLM.symm.continuous.comp
    (((continuous_acrossCoord h).comp continuous_fst).prodMk (Complex.continuous_im.comp continuous_snd))

variable {G : Type*} [Group G] [MulAction G E]

/-- Two lifts of one map on a connected set differ by one element of the deck group. -/
theorem exists_smul_eqOn (hp : IsQuotientCoveringMap p G) {S : Set (ℂ × ℂ)}
    (hS : IsPreconnected S) {a : ℂ × ℂ} (ha : a ∈ S) {g₁ g₂ : ℂ × ℂ → E} (h₁ : ContinuousOn g₁ S)
    (h₂ : ContinuousOn g₂ S) (he : ∀ u ∈ S, p (g₁ u) = p (g₂ u)) :
    ∃ g : G, ∀ u ∈ S, g₁ u = g • g₂ u := by
  obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1 (he a ha)
  exact ⟨g, hp.isCoveringMap.eqOn_of_comp_eqOn hS h₁
    ((hp.toContinuousConstSMul.continuous_const_smul g).comp_continuousOn h₂)
    (fun u hu => (he u hu).trans (hp.map_smul g).symm) ha hg.symm⟩

/-- **Lifts exist** once the cores lift: the children and caps are moved to the position of their
parents. -/
theorem exists_isLift (hp : IsQuotientCoveringMap p G) {ℓ₀ : A.Ω₀ → E} (hℓ₀ : Continuous ℓ₀)
    (hpℓ₀ : ∀ ω, p (ℓ₀ ω) = A.φ₀ (ω, 0)) (h₁ : ∀ c, ∃ ℓ : A.Ω₁ c → E, Continuous ℓ ∧
      ∀ ω, p (ℓ ω) = A.φ₁ c (ω, 0)) :
    ∃ Φ₀ Φ₁ Φ₂, A.IsLift p Φ₀ Φ₁ Φ₂ ∧ ∀ ω, Φ₀ (ω, 0) = ℓ₀ ω := by
  have hδ := A.δ_pos.1
  have hδ1 : A.δ < 1 := by linarith [A.δ_pos.2]
  obtain ⟨Φ₀, hc₀, hm₀, hl₀⟩ :=
    exists_lift_collar hp.isCoveringMap hδ A.continuous_φ₀ hℓ₀ hpℓ₀
  choose ℓ hℓ hpℓ using h₁
  choose Ψ₁ hc₁ hm₁ _ using fun c =>
    exists_lift_collar hp.isCoveringMap hδ (A.continuous_φ₁ c) (hℓ c) (hpℓ c)
  -- the children at the position of the root
  have hsw : ∀ (h : Bool), ∀ u ∈ collarBox A.δ h,
      squareNorm (sideFlip h u.2) < A.δ ∧
        squareNorm (⟨acrossCoord h u.1, u.2.im⟩ : ℂ) < A.δ := fun h u hu =>
    ⟨squareNorm_sideFlip_mk_lt h (ρ := u.2.re) (t := u.2.im) hu.2.2.1 hu.2.2.2,
      max_lt hu.2.1 hu.2.2.2⟩
  have hnear : ∀ (h : Bool), ∀ u ∈ collarBox A.δ h,
      u.1 ∈ {z : ℂ | ∃ l ∈ gaussLattice, z - l ∈ nearCurves A.δ} := fun h u hu =>
    ⟨0, gaussLattice.zero_mem, by
      rw [sub_zero]
      cases h
      exacts [Or.inr hu.2.1, Or.inl hu.2.1]⟩
  have hchild : ∀ c, ∃ g : G, ∀ u ∈ collarBox A.δ c.2,
      Φ₀ (A.σ c.1 u.1, sideFlip c.2 u.2) =
        g • Ψ₁ c (A.rim c (alongCoord c.2 u.1) u.2.re, ⟨acrossCoord c.2 u.1, u.2.im⟩) := by
    intro c
    refine exists_smul_eqOn hp (convex_collarBox _ _).isPreconnected (zero_mem_collarBox hδ _)
      (hc₀.comp (((A.continuous_σ c.1).comp continuousOn_fst (hnear c.2)).prodMk
        ((continuous_sideFlip c.2).comp_continuousOn continuousOn_snd)) fun u hu => (hsw _ u hu).1)
      ((hc₁ c).comp (((A.continuous_rim c).comp
        ((((continuous_alongCoord c.2).comp continuous_fst).prodMk
          (Complex.continuous_re.comp continuous_snd)).continuousOn)
        fun u hu => ⟨trivial, hu.2.2.1.1, hu.2.2.1.2.le⟩).prodMk
          (continuous_acrossPoint c.2).continuousOn) fun u hu => (hsw _ u hu).2)
      fun u hu => ?_
    rw [hm₀ _ (hsw _ u hu).1, hm₁ c _ (hsw _ u hu).2]
    exact (A.glue_child c u.1 u.2.re u.2.im hu.1 hu.2.1 hu.2.2.1 hu.2.2.2).symm
  choose a ha using hchild
  -- the caps at the position of their children
  let Φ₁ : ∀ c, A.Ω₁ c × ℂ → E := fun c u => a c • Ψ₁ c u
  have hc₁' : ∀ c, ContinuousOn (Φ₁ c) {u | squareNorm u.2 < A.δ} := fun c =>
    (hp.toContinuousConstSMul.continuous_const_smul (a c)).comp_continuousOn (hc₁ c)
  have hm₁' : ∀ c u, squareNorm u.2 < A.δ → p (Φ₁ c u) = A.φ₁ c u := fun c u hu =>
    (hp.map_smul _).trans (hm₁ c u hu)
  have hstar : StarConvex ℝ 0 {u : ℂ × ℂ | ‖u.1‖ ≤ 1 ∧ squareNorm u.2 < A.δ} := by
    refine starConvex_zero_iff.2 fun u hu t ht ht' => ⟨?_, ?_⟩
    · rw [Prod.smul_fst, norm_smul, Real.norm_of_nonneg ht]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht').trans hu.1
    · refine lt_of_le_of_lt ?_ hu.2
      simp only [squareNorm, Prod.smul_snd, smul_re, smul_im, smul_eq_mul, abs_mul,
        abs_of_nonneg ht]
      exact max_le_max (mul_le_of_le_one_left (abs_nonneg _) ht')
        (mul_le_of_le_one_left (abs_nonneg _) ht')
  have hdisc : ∀ k, ∃ Ψ : ℂ × ℂ → E, ContinuousOn Ψ {u | ‖u.1‖ ≤ 1 ∧ squareNorm u.2 < A.δ} ∧
      ∀ u : ℂ × ℂ, ‖u.1‖ ≤ 1 → squareNorm u.2 < A.δ → p (Ψ u) = A.φ₂ k u := by
    intro k
    obtain ⟨e, he⟩ := hp.surjective (A.φ₂ k 0)
    obtain ⟨Ψ, h1, h2, -⟩ := exists_lift_starConvex hp.isCoveringMap hstar
      ⟨by simp, by simpa [squareNorm] using hδ⟩ (A.continuous_φ₂ k) he
    exact ⟨Ψ, h1, fun u hu hu' => h2 u ⟨hu, hu'⟩⟩
  choose Ψ₂ hc₂ hm₂ using hdisc
  have hcap : ∀ k : Σ c, A.J c × Bool, ∃ g : G, ∀ u ∈ collarBox A.δ k.2.2,
      Φ₁ k.1 (A.τ k.1 k.2.1 u.1, sideFlip k.2.2 u.2) =
        g • Ψ₂ k (collarPoint (alongCoord k.2.2 u.1) u.2.re,
          ⟨acrossCoord k.2.2 u.1, u.2.im⟩) := by
    intro k
    refine exists_smul_eqOn hp (convex_collarBox _ _).isPreconnected (zero_mem_collarBox hδ _)
      ((hc₁' k.1).comp (((A.continuous_τ k.1 k.2.1).comp continuousOn_fst (hnear k.2.2)).prodMk
        ((continuous_sideFlip k.2.2).comp_continuousOn continuousOn_snd))
          fun u hu => (hsw _ u hu).1)
      ((hc₂ k).comp ((continuous_collarPoint.comp
        (((continuous_alongCoord k.2.2).comp continuous_fst).prodMk
          (Complex.continuous_re.comp continuous_snd))).prodMk
            (continuous_acrossPoint k.2.2)).continuousOn
        fun u hu => ⟨norm_collarPoint_le _ hu.2.2.1.1 (by linarith [hu.2.2.1.2]),
          (hsw _ u hu).2⟩)
      fun u hu => ?_
    rw [hm₁' _ _ (hsw _ u hu).1, hm₂ k _ (norm_collarPoint_le _ hu.2.2.1.1
      (by linarith [hu.2.2.1.2])) (hsw _ u hu).2]
    exact (A.glue_cap k u.1 u.2.re u.2.im hu.1 hu.2.1 hu.2.2.1 hu.2.2.2).symm
  choose b hb using hcap
  refine ⟨Φ₀, Φ₁, fun k u => b k • Ψ₂ k u, ⟨hc₀, hc₁', fun k =>
    (hp.toContinuousConstSMul.continuous_const_smul (b k)).comp_continuousOn (hc₂ k), hm₀, hm₁',
    fun k u hu hu' => (hp.map_smul _).trans (hm₂ k u hu hu'),
    fun k z ρ t hz hac hρ ht => (hb k (z, ⟨ρ, t⟩) ⟨hz, hac, hρ, ht⟩).symm,
    fun c z ρ t hz hac hρ ht => (ha c (z, ⟨ρ, t⟩) ⟨hz, hac, hρ, ht⟩).symm⟩, hl₀⟩

namespace IsLift

variable {A} {Φ₀ : A.Ω₀ × ℂ → E} {Φ₁ : ∀ c, A.Ω₁ c × ℂ → E}
  {Φ₂ : (Σ c, A.J c × Bool) → ℂ × ℂ → E}

/-- Equal translates of equal points come from equal elements. -/
theorem eq_of_smul_eq (hp : IsQuotientCoveringMap p G) {g g' : G} {x : E} (h : g • x = g' • x) :
    g = g' :=
  have := hp.isCancelSMul
  IsCancelSMul.right_cancel _ _ x h

theorem eq_one_of_smul (hp : IsQuotientCoveringMap p G) {g : G} {x : E} (h : x = g • x) : g = 1 :=
  eq_of_smul_eq hp (h.symm.trans (one_smul G x).symm)

/-- The box at a plumbing lies in the disc. -/
theorem norm_add_le_one {k k'} {x y u : ℂ} {b : Bool} (hs : (k, x, k', y, 1, b) ∈ A.pairs)
    (hu : squareNorm u < A.δ) : ‖x + u‖ ≤ 1 := by
  have h1 := A.pairs_norm _ _ _ _ _ _ hs
  have h2 : ‖u‖ ≤ |u.re| + |u.im| := Complex.norm_le_abs_re_add_abs_im u
  linarith [norm_add_le x u, A.δ_pos.1, (le_max_left _ _).trans_lt hu, (le_max_right _ _).trans_lt hu]

/-- **Each plumbing has its element.** -/
theorem exists_colour (h : A.IsLift p Φ₀ Φ₁ Φ₂) (hp : IsQuotientCoveringMap p G) {k k'} {x y : ℂ}
    {b : Bool} (hs : (k, x, k', y, 1, b) ∈ A.pairs) :
    ∃ g : G, ∀ u v : ℂ, squareNorm u < A.δ → squareNorm v < A.δ →
      Φ₂ k (x + u, v) = g • Φ₂ k' (y + sheetFlip b v, sheetFlip b u) := by
  have hs' := A.rev_mem _ _ _ _ _ _ hs
  rw [inv_one] at hs'
  let S : Set (ℂ × ℂ) := {u | squareNorm u.1 < A.δ ∧ squareNorm u.2 < A.δ}
  have hconv : Convex ℝ S := by
    intro u hu v hv a a' ha ha' haa
    have hJ : ∀ {x y : ℝ}, |x| < A.δ → |y| < A.δ → |a * x + a' * y| < A.δ := fun hx hy =>
      abs_lt.2 (convex_Ioo (-A.δ) A.δ (abs_lt.1 hx) (abs_lt.1 hy) ha ha' haa)
    simp only [S, mem_ofPred_eq, squareNorm, max_lt_iff] at hu hv ⊢
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp
    exacts [hJ hu.1.1 hv.1.1, hJ hu.1.2 hv.1.2, hJ hu.2.1 hv.2.1, hJ hu.2.2 hv.2.2]
  have hflip : Continuous (sheetFlip b) := by
    cases b
    · exact Complex.continuous_conj
    · exact continuous_id
  obtain ⟨g, hg⟩ := exists_smul_eqOn hp hconv.isPreconnected
    (show (0 : ℂ × ℂ) ∈ S by simp [S, squareNorm, A.δ_pos.1])
    (g₁ := fun u => Φ₂ k (x + u.1, u.2))
    (g₂ := fun u => Φ₂ k' (y + sheetFlip b u.2, sheetFlip b u.1))
    ((h.continuous_cap k).comp (by fun_prop) fun u hu => ⟨norm_add_le_one hs hu.1, hu.2⟩)
    ((h.continuous_cap k').comp
      ((continuous_const.add (hflip.comp continuous_snd)).prodMk
        (hflip.comp continuous_fst)).continuousOn
      fun u hu => ⟨norm_add_le_one hs' (by rw [squareNorm_sheetFlip]; exact hu.2),
        (squareNorm_sheetFlip b u.1).trans_lt hu.1⟩)
    fun u hu => by
      rw [h.map_cap k (x + u.1, u.2) (norm_add_le_one hs hu.1) hu.2,
        h.map_cap k' (y + sheetFlip b u.2, sheetFlip b u.1)
          (norm_add_le_one hs' (by rw [squareNorm_sheetFlip]; exact hu.2))
          ((squareNorm_sheetFlip b u.1).trans_lt hu.1),
        A.plumbed _ _ _ _ _ _ hs u.1 u.2 hu.1 hu.2, unit_smul_eq]
  exact ⟨g, fun u v hu hv => hg (u, v) ⟨hu, hv⟩⟩

/-- The element of a plumbing read at its centres. -/
theorem eq_at_plumbing (h : A.IsLift p Φ₀ Φ₁ Φ₂) (hp : IsQuotientCoveringMap p G) {k k'}
    {x y : ℂ} {b : Bool} (hs : (k, x, k', y, 1, b) ∈ A.pairs) {g : G}
    (hg : Φ₂ k (x, 0) = g • Φ₂ k' (y, 0)) {u v : ℂ} (hu : squareNorm u < A.δ)
    (hv : squareNorm v < A.δ) :
    Φ₂ k (x + u, v) = g • Φ₂ k' (y + sheetFlip b v, sheetFlip b u) := by
  obtain ⟨g', hg'⟩ := h.exists_colour hp hs
  have h0 : squareNorm (0 : ℂ) < A.δ := by simp [squareNorm, A.δ_pos.1]
  have h1 := hg' 0 0 h0 h0
  have hf : sheetFlip b 0 = 0 := by cases b <;> simp [sheetFlip]
  rw [hf, add_zero, add_zero, hg] at h1
  rw [eq_of_smul_eq hp h1]
  exact hg' u v hu hv

/-- **The lifted body.** -/
def input (h : A.IsLift p Φ₀ Φ₁ Φ₂) (hp : IsQuotientCoveringMap p G) : CopyInput G E where
  ι := A.ι
  Ω₀ := A.Ω₀
  Ω₁ := A.Ω₁
  J := A.J
  δ := A.δ
  φ₀ := Φ₀
  φ₁ := Φ₁
  φ₂ := Φ₂
  σ := A.σ
  τ := A.τ
  rim := A.rim
  pairs := {s | (s.1, s.2.1, s.2.2.1, s.2.2.2.1, (1 : Unit), s.2.2.2.2.2) ∈ A.pairs ∧
    Φ₂ s.1 (s.2.1, 0) = s.2.2.2.2.1 • Φ₂ s.2.2.1 (s.2.2.2.1, 0)}
  δ_pos := A.δ_pos
  continuous_φ₀ := h.continuous_root
  continuous_φ₁ := h.continuous_child
  continuous_φ₂ := h.continuous_cap
  eq_root_root g u u' hu hu' he := by
    have hN := congrArg p he
    rw [hp.map_smul, h.map_root u hu, h.map_root u' hu'] at hN
    obtain ⟨-, rfl⟩ := A.eq_root_root 1 u u' hu hu' (hN.trans (unit_smul_eq 1 _).symm)
    exact ⟨eq_one_of_smul hp he, rfl⟩
  eq_child_child g c c' u u' hu hu' he := by
    have hN := congrArg p he
    rw [hp.map_smul, h.map_child c u hu, h.map_child c' u' hu'] at hN
    obtain ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, z, hz, t, hzr, hzi, h1, h2, h3, h4⟩⟩ :=
      A.eq_child_child 1 c c' u u' hu hu' (hN.trans (unit_smul_eq 1 _).symm)
    · exact ⟨eq_one_of_smul hp he, Or.inl ⟨rfl, rfl⟩⟩
    · refine ⟨?_, Or.inr ⟨rfl, z, hz, t, hzr, hzi, h1, h2, h3, h4⟩⟩
      have ht : |t| < A.δ := by
        rw [show t = u.2.im by rw [h2]]
        exact (le_max_right _ _).trans_lt hu
      have key : ∀ d : Bool, |acrossCoord d z| < A.δ ∧ sideFlip d ⟨0, t⟩ = (⟨0, t⟩ : ℂ) := by
        rintro (_ | _) <;> simp [acrossCoord, sideFlip, hzr, hzi]
      rw [show u = (A.rim c (alongCoord c.2 z) 0, (⟨acrossCoord c.2 z, t⟩ : ℂ)) from
          Prod.ext h1 h2,
        show u' = (A.rim (c.1, !c.2) (alongCoord (!c.2) z) 0, (⟨acrossCoord (!c.2) z, t⟩ : ℂ)) from
          Prod.ext h3 h4,
        h.glue_child c z 0 t hz (key _).1 ⟨le_rfl, A.δ_pos.1⟩ ht,
        h.glue_child (c.1, !c.2) z 0 t hz (key _).1 ⟨le_rfl, A.δ_pos.1⟩ ht,
        (key _).2, (key _).2] at he
      exact eq_one_of_smul hp he
  eq_child_root g c u u' hu hu' he := by
    have hN := congrArg p he
    rw [hp.map_smul, h.map_child c u hu, h.map_root u' hu'] at hN
    obtain ⟨-, z, hz, hac, h0, h1, h2, h3⟩ :=
      A.eq_child_root 1 c u u' hu hu' (hN.trans (unit_smul_eq 1 _).symm)
    refine ⟨?_, z, hz, hac, h0, h1, h2, h3⟩
    have him : |u'.2.im| < A.δ := (le_max_right _ _).trans_lt hu'
    have hre : (sideFlip c.2 u'.2).re ∈ Ico 0 A.δ :=
      ⟨h0, ((le_abs_self _).trans_eq (abs_sideFlip_re _ _)).trans_lt
        ((le_max_left _ _).trans_lt hu')⟩
    have hflip : sideFlip c.2 (⟨(sideFlip c.2 u'.2).re, u'.2.im⟩ : ℂ) = u'.2 := by
      cases c.2 <;> simp [sideFlip]
    rw [show u = (A.rim c (alongCoord c.2 z) (sideFlip c.2 u'.2).re,
        (⟨acrossCoord c.2 z, u'.2.im⟩ : ℂ)) from Prod.ext h2 h3,
      h.glue_child c z _ _ hz hac hre him, hflip, ← h1] at he
    exact eq_one_of_smul hp he
  eq_cap_root g k u u' h₁ h₂ hu' he := by
    have hN := congrArg p he
    rw [hp.map_smul, h.map_cap k u h₁ h₂, h.map_root u' hu'] at hN
    exact A.eq_cap_root 1 k u u' h₁ h₂ hu' (hN.trans (unit_smul_eq 1 _).symm)
  eq_cap_child g k c u u' h₁ h₂ hu' he := by
    have hN := congrArg p he
    rw [hp.map_smul, h.map_cap k u h₁ h₂, h.map_child c u' hu'] at hN
    obtain ⟨-, rfl, z, hz, hac, h0, ha, hb, hc⟩ :=
      A.eq_cap_child 1 k c u u' h₁ h₂ hu' (hN.trans (unit_smul_eq 1 _).symm)
    refine ⟨?_, rfl, z, hz, hac, h0, ha, hb, hc⟩
    have him : |u'.2.im| < A.δ := (le_max_right _ _).trans_lt hu'
    have hre : (sideFlip k.2.2 u'.2).re ∈ Ico 0 A.δ :=
      ⟨h0, ((le_abs_self _).trans_eq (abs_sideFlip_re _ _)).trans_lt
        ((le_max_left _ _).trans_lt hu')⟩
    have hflip : sideFlip k.2.2 (⟨(sideFlip k.2.2 u'.2).re, u'.2.im⟩ : ℂ) = u'.2 := by
      cases k.2.2 <;> simp [sideFlip]
    rw [show u = (collarPoint (alongCoord k.2.2 z) (sideFlip k.2.2 u'.2).re,
        (⟨acrossCoord k.2.2 z, u'.2.im⟩ : ℂ)) from Prod.ext hb hc,
      h.glue_cap k z _ _ hz hac hre him, hflip,
      show A.τ k.1 k.2.1 z = u'.1 from ha.symm] at he
    exact eq_one_of_smul hp he
  eq_cap_cap g k k' u u' h₁ h₂ h₁' h₂' he := by
    have hN := congrArg p he
    rw [hp.map_smul, h.map_cap k u h₁ h₂, h.map_cap k' u' h₁' h₂'] at hN
    rcases A.eq_cap_cap 1 k k' u u' h₁ h₂ h₁' h₂' (hN.trans (unit_smul_eq 1 _).symm) with
      ⟨-, rfl, rfl⟩ | ⟨x, y, b, hs, hnear, hsw⟩ | ⟨-, rfl, z, hz, t, hzr, hzi, ha, hb, hc, hd⟩
    · exact Or.inl ⟨eq_one_of_smul hp he, rfl, rfl⟩
    · refine Or.inr (Or.inl ⟨x, y, b, ⟨hs, ?_⟩, hnear, hsw⟩)
      obtain ⟨g', hg'⟩ := h.exists_colour hp hs
      have hu'1 : u'.1 = y + sheetFlip b u.2 := by
        rw [← show u'.1 - y = sheetFlip b u.2 from congrArg Prod.fst hsw, add_sub_cancel]
      have hu'2 : u'.2 = sheetFlip b (u.1 - x) := congrArg Prod.snd hsw
      have heq := hg' (u.1 - x) u.2 hnear h₂
      rw [add_sub_cancel, ← hu'1, ← hu'2] at heq
      have hgg : g = g' := eq_of_smul_eq hp (he.symm.trans heq)
      have h0 : squareNorm (0 : ℂ) < A.δ := by simp [squareNorm, A.δ_pos.1]
      have hf : sheetFlip b 0 = 0 := by cases b <;> simp [sheetFlip]
      simpa [hgg, hf] using hg' 0 0 h0 h0
    · refine Or.inr (Or.inr ⟨?_, rfl, z, hz, t, hzr, hzi, ha, hb, hc, hd⟩)
      have ht : |t| < A.δ := by
        rw [show t = u.2.im by rw [hb]]
        exact (le_max_right _ _).trans_lt h₂
      have key : ∀ d : Bool, |acrossCoord d z| < A.δ ∧ sideFlip d ⟨0, t⟩ = (⟨0, t⟩ : ℂ) := by
        rintro (_ | _) <;> simp [acrossCoord, sideFlip, hzr, hzi]
      rw [show u = (collarPoint (alongCoord k.2.2 z) 0, (⟨acrossCoord k.2.2 z, t⟩ : ℂ)) from
          Prod.ext ha hb,
        show u' = (collarPoint (alongCoord (!k.2.2) z) 0, (⟨acrossCoord (!k.2.2) z, t⟩ : ℂ)) from
          Prod.ext hc hd,
        h.glue_cap k z 0 t hz (key _).1 ⟨le_rfl, A.δ_pos.1⟩ ht,
        h.glue_cap ⟨k.1, k.2.1, !k.2.2⟩ z 0 t hz (key _).1 ⟨le_rfl, A.δ_pos.1⟩ ht,
        (key _).2, (key _).2] at he
      exact eq_one_of_smul hp he
  plumbed k x k' y g b hs u v hu hv := h.eq_at_plumbing hp hs.1 hs.2 hu hv
  rev_mem k x k' y g b hs := by
    refine ⟨?_, ?_⟩
    · simpa using A.rev_mem _ _ _ _ _ _ hs.1
    · show Φ₂ k' (y, 0) = g⁻¹ • Φ₂ k (x, 0)
      rw [show Φ₂ k (x, 0) = g • Φ₂ k' (y, 0) from hs.2, inv_smul_smul]
  pairs_norm k x k' y g b hs := A.pairs_norm k x k' y 1 b hs.1
  glue_cap := h.glue_cap
  glue_child := h.glue_child
  σ_periodic := A.σ_periodic
  τ_periodic := A.τ_periodic
  continuous_σ := A.continuous_σ
  continuous_τ := A.continuous_τ
  continuous_rim := A.continuous_rim
  isOpen_rim := A.isOpen_rim
  σ_inj := A.σ_inj
  τ_inj := A.τ_inj
  rim_inj := A.rim_inj
  rim_ne_τ := A.rim_ne_τ

end IsLift

end CopyInput

end DiscEmbedding
