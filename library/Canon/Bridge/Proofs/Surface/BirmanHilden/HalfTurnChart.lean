/-
Charts in which a continuous involution of a surface is a half turn.
-/
import Canon.Bridge.Proofs.Surface.BirmanHilden.InvariantCircle
import Canon.Lemmas.Jordan.Mesh
import Canon.Lemmas.Jordan.PlaneSchoenflies
import Canon.Other.Proofs.Lemmas.Manifold.Surface.OpenPlane
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Half turns at isolated fixed points

An involution of a surface is a half turn in a chart round each isolated fixed point.  An
invariant circle round the point turns the involution into one of the plane which is `z ↦ -z`
outside the unit disc and has one fixed point; after an inversion it is `z ↦ -z` near its fixed
point, so its orbit space is a simply connected open surface, hence a plane, and the square root
of the orbit map conjugates it to the negation.

## Main results

* `Canon.PlaneInvolution.exists_homeomorph_antipodal`: free involutions of the circle.
* `Canon.PlaneInvolution.exists_sqrt_homeomorph`: the square root of an orbit map.
* `Canon.PlaneInvolution.exists_conj_neg`: involutions of the plane with one fixed point.
* `Canon.PlaneInvolution.exists_halfTurn_chart`: the chart.
-/

noncomputable section

open Set Filter Function Topology Metric
open scoped Real

namespace Canon.PlaneInvolution

/-! ### The circle -/

/-- **Free involutions of the circle** are conjugate to the antipodal map. -/
theorem exists_homeomorph_antipodal {a : Circle → Circle} (hc : Continuous a)
    (hinv : ∀ z, a (a z) = z) (hfix : ∀ z, a z ≠ z) :
    ∃ h : Circle ≃ₜ Circle, ∀ z, (h (a z) : ℂ) = -(h z : ℂ) := by
  have hcov := Circle.isCoveringMap_exp
  -- a lift which moves every point forward by less than a turn
  obtain ⟨β₀, ⟨-, hβ₀⟩, -⟩ := hcov.existsUnique_continuousMap_lifts
    (⟨fun x => a (Circle.exp x), hc.comp Circle.exp.continuous⟩ : C(ℝ, Circle)) 0
    ((a (Circle.exp 0) : ℂ).arg) (Circle.exp_arg _)
  have hne : ∀ x : ℝ, ∀ k : ℤ, β₀ x - x ≠ k * (2 * π) := fun x k hk =>
    hfix (Circle.exp x) ((congrFun hβ₀ x).symm.trans (Circle.exp_eq_exp.2 ⟨k, by linarith⟩))
  set k₀ : ℤ := ⌊(β₀ 0 - 0) / (2 * π)⌋ with hk₀
  set β : ℝ → ℝ := fun x => β₀ x - k₀ * (2 * π) with hβdef
  have hβc : Continuous β := β₀.continuous.sub continuous_const
  have hexp : ∀ x, Circle.exp (β x) = a (Circle.exp x) := fun x =>
    (Circle.exp_eq_exp.2 ⟨-k₀, by simp [hβdef]; ring⟩).trans (congrFun hβ₀ x)
  have hπ : 0 < 2 * π := by positivity
  have hband : ∀ x, β x - x ∈ Ioo 0 (2 * π) := by
    have h0 : β 0 - 0 ∈ Ioo 0 (2 * π) := by
      have h1 := Int.floor_le ((β₀ 0 - 0) / (2 * π))
      have h2 := Int.lt_floor_add_one ((β₀ 0 - 0) / (2 * π))
      rw [← hk₀, le_div_iff₀ hπ] at h1
      rw [← hk₀, div_lt_iff₀ hπ] at h2
      have h3 := hne 0 k₀
      refine ⟨?_, by simp only [hβdef]; linarith⟩
      rcases h1.lt_or_eq with h | h
      · simp only [hβdef]; linarith
      · exact absurd h.symm h3
    have hcb : Continuous fun x => β x - x := hβc.sub continuous_id
    intro x
    constructor <;> by_contra hx <;> push Not at hx
    · obtain ⟨y, hy⟩ := intermediate_value_univ x 0 hcb ⟨hx, h0.1.le⟩
      exact hne y k₀ (by simp only [hβdef] at hy; linarith)
    · obtain ⟨y, hy⟩ := intermediate_value_univ 0 x hcb ⟨h0.2.le, hx⟩
      exact hne y (k₀ + 1) (by simp only [hβdef] at hy; push_cast; linarith)
  -- periodicity and the square of the lift
  have hkey : ∀ {u v : ℝ}, Circle.exp u = Circle.exp v → u - v ∈ Ioo (-(2 * π)) (2 * π) →
      u = v := fun {u v} he hb => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
    have h1 : m = 0 := by
      have h2 : ((-1 : ℤ) : ℝ) < m ∧ (m : ℝ) < ((1 : ℤ) : ℝ) := by
        push_cast
        constructor <;> nlinarith [hb.1, hb.2]
      obtain ⟨h3, h4⟩ : -1 < m ∧ m < 1 := ⟨Int.cast_lt.1 h2.1, Int.cast_lt.1 h2.2⟩
      omega
    rw [hm, h1, Int.cast_zero, zero_mul, add_zero]
  have hper : ∀ x, β (x + 2 * π) = β x + 2 * π := fun x => hkey
    (by rw [hexp, Circle.exp_add_two_pi, Circle.exp_add_two_pi, hexp])
    (by obtain ⟨h1, h2⟩ := hband x; obtain ⟨h3, h4⟩ := hband (x + 2 * π); constructor <;> linarith)
  have hββ : ∀ x, β (β x) = x + 2 * π := fun x => hkey
    (by rw [hexp, hexp, hinv, Circle.exp_add_two_pi])
    (by obtain ⟨h1, h2⟩ := hband x; obtain ⟨h3, h4⟩ := hband (β x); constructor <;> linarith)
  have hmono : StrictMono β := by
    have hinj : Injective β := fun x y h => by
      have := congrArg β h
      rw [hββ, hββ] at this
      linarith
    rcases hβc.strictMono_of_inj hinj with h | h
    · exact h
    · have h1 := h (show (0 : ℝ) < 0 + 2 * π by linarith)
      rw [hper] at h1
      linarith
  -- the average of a point and its image
  set η : ℝ → ℝ := fun x => (x + β x) / 2 with hη
  have hηc : Continuous η := (continuous_id.add hβc).div_const 2
  have hηm : StrictMono η := fun x y h => by have := hmono h; simp only [hη]; linarith
  have hηp : ∀ (x : ℝ) (m : ℤ), η (x + m * (2 * π)) = η x + m * (2 * π) := by
    have h1 : Periodic (fun x => η x - x) (2 * π) := fun x => by
      simp only [hη, hper]; ring
    intro x m
    have := h1.int_mul m x
    linarith
  let h₀ : Circle → Circle := fun z => Circle.exp (η (z : ℂ).arg)
  have hh₀ : ∀ x, h₀ (Circle.exp x) = Circle.exp (η x) := fun x => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp x))
    exact Circle.exp_eq_exp.2 ⟨m, by rw [hm, hηp]⟩
  have hsurjexp : Surjective Circle.exp := fun z => ⟨_, Circle.exp_arg z⟩
  have hh₀c : Continuous h₀ := by
    rw [(Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.isQuotientMap
      Circle.exp.continuous hsurjexp).continuous_iff]
    exact (Circle.exp.continuous.comp hηc).congr fun x => (hh₀ x).symm
  have hbij : Bijective h₀ := by
    refine ⟨fun z w h => ?_, fun z => ?_⟩
    · obtain ⟨x, rfl⟩ := hsurjexp z
      obtain ⟨y, rfl⟩ := hsurjexp w
      rw [hh₀, hh₀, Circle.exp_eq_exp] at h
      obtain ⟨m, hm⟩ := h
      rw [← hηp] at hm
      exact Circle.exp_eq_exp.2 ⟨m, hηm.injective hm⟩
    · obtain ⟨t, rfl⟩ := hsurjexp z
      have hlow : η (t - π) ≤ t ∧ t ≤ η t := by
        constructor
        · have := (hband (t - π)).2; simp only [hη]; linarith
        · have := (hband t).1; simp only [hη]; linarith
      obtain ⟨y, hy⟩ := intermediate_value_univ (t - π) t hηc hlow
      exact ⟨Circle.exp y, by rw [hh₀, hy]⟩
  let h : Circle ≃ₜ Circle := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective h₀ hbij)
    hh₀c
  refine ⟨h, fun z => ?_⟩
  obtain ⟨x, rfl⟩ := hsurjexp z
  show (h₀ (a (Circle.exp x)) : ℂ) = -(h₀ (Circle.exp x) : ℂ)
  rw [← hexp, hh₀, hh₀]
  simp only [Circle.coe_exp, hη, hββ]
  rw [show (((β x + (x + 2 * π)) / 2 : ℝ) : ℂ) * Complex.I =
    (((x + β x) / 2 : ℝ) : ℂ) * Complex.I + (π : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]

/-! ### The square root of an orbit map -/

/-- A square root of a map of the plane whose fibres are the orbits of an involution that is the
negation near its fixed point is a homeomorphism conjugating the involution to the negation. -/
theorem exists_sqrt_homeomorph {g τ : ℂ → ℂ} (hg : IsOpenQuotientMap g) (hg0 : g 0 = 0)
    (hτ : Continuous τ) (hτneg : ∀ z ∈ ball (0 : ℂ) 1, τ z = -z)
    (hfib : ∀ a b, g a = g b ↔ b = a ∨ b = τ a) :
    ∃ s : ℂ ≃ₜ ℂ, s 0 = 0 ∧ (∀ z, s z ^ 2 = g z) ∧ ∀ z, s (τ z) = -s z := by
  have hτ0 : τ 0 = 0 := by simpa using hτneg 0 (mem_ball_self one_pos)
  have hz : ∀ z, g z = 0 → z = 0 := fun z h => by
    rcases (hfib 0 z).1 (hg0.trans h.symm) with h1 | h1
    · exact h1
    · rw [h1, hτ0]
  -- a logarithm of the pullback along the exponential map
  have hgne : ∀ ζ, g (Complex.exp ζ) ≠ 0 := fun ζ h => Complex.exp_ne_zero ζ (hz _ h)
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨fun ζ => ⟨g (Complex.exp ζ), hgne ζ⟩,
      (hg.continuous.comp Complex.continuous_exp).subtype_mk _⟩ : C(ℂ, {z : ℂ // z ≠ 0})) 0
    (Complex.log (g (Complex.exp 0))) (Subtype.ext (Complex.exp_log (hgne 0)))
  have hLexp : ∀ ζ, Complex.exp (L ζ) = g (Complex.exp ζ) := fun ζ =>
    congrArg Subtype.val (congrFun hL ζ)
  set S : ℂ → ℂ := fun ζ => Complex.exp (L ζ / 2) with hS
  have hSc : Continuous S := Complex.continuous_exp.comp (L.continuous.div_const 2)
  have hS2 : ∀ ζ, S ζ ^ 2 = g (Complex.exp ζ) := fun ζ => by
    simp only [hS]
    rw [← hLexp, sq, ← Complex.exp_add, add_halves]
  have hSne : ∀ ζ, S ζ ≠ 0 := fun ζ => Complex.exp_ne_zero _
  -- two continuous square roots differ by a constant sign on a connected set
  have hsign : ∀ {X : Type} [TopologicalSpace X] {A B : X → ℂ} {D : Set X}, IsPreconnected D →
      ContinuousOn A D → ContinuousOn B D → (∀ x ∈ D, A x ^ 2 = B x ^ 2 ∧ B x ≠ 0) →
      EqOn A B D ∨ EqOn A (fun x => -B x) D := fun {X} _ A B D hD hA hB h => by
    exact hD.eq_or_eq_neg_of_sq_eq hA hB (fun x hx => (h x hx).1) fun hx => (h _ hx).2
  -- the root is periodic
  set P : Set ℂ := {ζ | ζ.re < 0} with hP
  have hPc : IsPreconnected P := (convex_halfSpace_re_lt 0).isPreconnected
  have hPneg : ∀ ζ ∈ P, Complex.exp (ζ + π * Complex.I) = τ (Complex.exp ζ) := fun ζ hζ => by
    rw [Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one,
      hτneg _ (by rw [mem_ball_zero_iff, Complex.norm_exp]; exact Real.exp_lt_one_iff.2 hζ)]
  have hgτ : ∀ z, g (τ z) = g z := fun z => ((hfib z (τ z)).2 (.inr rfl)).symm
  obtain ⟨ε, hε, hShalf⟩ : ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∀ ζ ∈ P,
      S (ζ + π * Complex.I) = ε * S ζ := by
    rcases hsign hPc (hSc.comp (continuous_add_const _)).continuousOn hSc.continuousOn
      (fun ζ hζ => ⟨by
        show S (ζ + π * Complex.I) ^ 2 = S ζ ^ 2
        rw [hS2, hS2, hPneg ζ hζ, hgτ], hSne ζ⟩) with h | h
    · exact ⟨1, .inl rfl, fun ζ hζ => by simpa using h hζ⟩
    · exact ⟨-1, .inr rfl, fun ζ hζ => by simpa using h hζ⟩
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hPadd : ∀ ζ ∈ P, ζ + π * Complex.I ∈ P := fun ζ hζ => by simpa [hP] using hζ
  have hSper : ∀ ζ, S (ζ + 2 * π * Complex.I) = S ζ := by
    have h1 : ∀ ζ ∈ P, S (ζ + 2 * π * Complex.I) = S ζ := fun ζ hζ => by
      rw [show ζ + 2 * π * Complex.I = ζ + π * Complex.I + π * Complex.I by ring,
        hShalf _ (hPadd ζ hζ), hShalf ζ hζ, ← mul_assoc, hεε, one_mul]
    rcases hsign isPreconnected_univ (hSc.comp (continuous_add_const _)).continuousOn
      hSc.continuousOn (fun ζ _ => ⟨by
        show S (ζ + 2 * π * Complex.I) ^ 2 = S ζ ^ 2
        rw [hS2, hS2, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one], hSne ζ⟩) with h | h
    · exact fun ζ => h (mem_univ ζ)
    · exfalso
      have h2 := h1 (-1) (by simp [hP])
      have h3 : S (-1 + 2 * π * Complex.I) = -S (-1) := h (mem_univ (-1))
      rw [h2] at h3
      exact hSne _ (CharZero.eq_neg_self_iff.1 h3)
  -- the root descends to the punctured plane
  classical
  set s : ℂ → ℂ := fun z => if z = 0 then 0 else S (Complex.log z) with hs
  have hsexp : ∀ ζ, s (Complex.exp ζ) = S ζ := fun ζ => by
    simp only [hs, Complex.exp_ne_zero, if_false]
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1
      (Complex.exp_log (Complex.exp_ne_zero ζ))
    rw [hm]
    have h1 : Periodic S (2 * π * Complex.I) := hSper
    exact (h1.int_mul m) ζ
  have hs0 : s 0 = 0 := if_pos rfl
  have hs2 : ∀ z, s z ^ 2 = g z := fun z => by
    by_cases hz0 : z = 0
    · simp [hz0, hs0, hg0]
    · rw [← Complex.exp_log hz0, hsexp, hS2]
  have hcat : ∀ z, z ≠ 0 → ContinuousAt s z := fun z hz0 => by
    have h1 : ContinuousOn s {w | w ≠ 0} := by
      rw [continuousOn_iff_continuous_domRestrict]
      show Continuous fun w : {w : ℂ // w ≠ 0} => s w
      rw [(Complex.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.isQuotientMap
        Complex.isCoveringMap_exp.continuous fun w =>
          ⟨Complex.log w, Subtype.ext (Complex.exp_log w.2)⟩).continuous_iff]
      exact hSc.congr fun ζ => (hsexp ζ).symm
    exact h1.continuousAt (isOpen_compl_singleton.mem_nhds hz0)
  have hsc : Continuous s := continuous_iff_continuousAt.2 fun z => by
    by_cases hz0 : z = 0
    · subst hz0
      rw [ContinuousAt, hs0, tendsto_zero_iff_norm_tendsto_zero]
      have h1 : Tendsto (fun z => Real.sqrt ‖g z‖) (𝓝 0) (𝓝 0) := by
        simpa [hg0] using (hg.continuous.norm.sqrt).tendsto 0
      refine h1.congr fun z => ?_
      rw [← hs2, norm_pow, Real.sqrt_sq (norm_nonneg _)]
    · exact hcat z hz0
  -- the involution changes the sign of the root
  have hsne : ∀ z, z ≠ 0 → s z ≠ 0 := fun z hz0 h => hz0 (hz z (by rw [← hs2, h]; simp))
  have hanti : ∀ z, s (τ z) = -s z := by
    have hDc : IsPreconnected ({0}ᶜ : Set ℂ) :=
      (isConnected_compl_singleton_of_one_lt_rank (by simp) (0 : ℂ)).isPreconnected
    rcases hsign hDc (hsc.comp hτ).continuousOn hsc.continuousOn
      (fun z hz0 => ⟨by show s (τ z) ^ 2 = s z ^ 2; rw [hs2, hs2, hgτ], hsne z hz0⟩) with h | h
    · exfalso
      -- otherwise the root would descend to a square root of every number
      have hinvar : ∀ a b, g a = g b → s a = s b := fun a b hab => by
        rcases (hfib a b).1 hab with rfl | rfl
        · rfl
        · by_cases ha : a = 0
          · simp [ha, hτ0]
          · exact (h ha).symm
      choose sec hsec using hg.surjective
      set ρ : ℂ → ℂ := s ∘ sec
      have hρg : ∀ z, ρ (g z) = s z := fun z => hinvar _ _ (hsec (g z))
      have hρc : Continuous ρ :=
        hg.continuous_comp_iff.1 (hsc.congr fun z => (hρg z).symm)
      have hρ2 : ∀ w, ρ w ^ 2 = w := fun w => (hs2 _).trans (hsec w)
      have hw : Continuous fun t : ℝ => Complex.exp (t * Complex.I) := by fun_prop
      rcases hsign isPreconnected_univ
        (hρc.comp (hw.comp (continuous_id.const_smul (2 : ℝ)))).continuousOn hw.continuousOn
        (fun t _ => ⟨by
          show ρ (Complex.exp (((2 : ℝ) • t : ℝ) * Complex.I)) ^ 2 = _
          rw [hρ2, sq, ← Complex.exp_add, smul_eq_mul]
          push_cast
          ring_nf, Complex.exp_ne_zero _⟩) with h1 | h1 <;>
      · have h2 := h1 (mem_univ 0)
        have h3 := h1 (mem_univ π)
        simp only [comp_apply, Pi.smul_apply, id_eq, smul_eq_mul, mul_zero, Complex.ofReal_zero,
          zero_mul, Complex.exp_zero, Complex.ofReal_mul, Complex.ofReal_ofNat,
          Complex.exp_two_pi_mul_I,
          Complex.exp_pi_mul_I] at h2 h3
        norm_num [h2] at h3
    · intro z
      by_cases hz0 : z = 0
      · simp [hz0, hτ0, hs0]
      · exact h hz0
  -- the root is a homeomorphism
  have hbij : Bijective s := by
    refine ⟨fun a b hab => ?_, fun w => ?_⟩
    · rcases (hfib a b).1 (by rw [← hs2, ← hs2, hab]) with rfl | rfl
      · rfl
      · rw [hanti] at hab
        have h1 : a = 0 := by
          by_contra ha
          exact hsne a ha (CharZero.eq_neg_self_iff.1 hab)
        rw [h1, hτ0]
    · obtain ⟨z, hz'⟩ := hg.surjective (w ^ 2)
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 ((hs2 z).trans hz') with h | h
      · exact ⟨z, h⟩
      · exact ⟨τ z, by rw [hanti, h, neg_neg]⟩
  have hopen : IsOpenMap s := fun U hU =>
    isOpen_image_of_planeCharts hasPlaneCharts_plane hasPlaneCharts_plane hU hsc.continuousOn
      hbij.1.injOn
  exact ⟨(Equiv.ofBijective s hbij).toHomeomorphOfContinuousOpen hsc hopen, hs0, hs2, hanti⟩

/-! ### The orbit space -/

/-- Lifts of a path along a covering map over an open convex set of parameters. -/
private theorem exists_lift_of_convex {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {f : E → X} {s : Set X} (hf : IsCoveringMapOn f s) (hsurj : Surjective f) {D : Set ℝ}
    (hDo : IsOpen D) (hDc : Convex ℝ D) (hne : D.Nonempty) {γ : ℝ → X} (hγ : ContinuousOn γ D)
    (hm : MapsTo γ D s) :
    ∃ Φ : ℝ → E, ContinuousOn Φ D ∧ ∀ t ∈ D, f (Φ t) = γ t := by
  classical
  have : ContractibleSpace D := hDc.contractibleSpace hne
  have : LocallyPathConnectedSpace D := hDo.locallyPathConnectedSpace
  obtain ⟨t₀, ht₀⟩ := hne
  obtain ⟨e₀, he₀⟩ := hsurj (γ t₀)
  obtain ⟨F, ⟨-, hF⟩, -⟩ :=
    hf.isCoveringMap_restrictPreimage.existsUnique_continuousMap_lifts
      (⟨fun t : D => ⟨γ t, hm t.2⟩, hγ.domRestrict.subtype_mk _⟩ : C(D, s)) ⟨t₀, ht₀⟩
      ⟨e₀, by rw [mem_preimage, he₀]; exact hm ht₀⟩ (Subtype.ext he₀)
  refine ⟨fun t => if h : t ∈ D then (F ⟨t, h⟩ : E) else e₀, ?_, fun t ht => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp F.continuous).congr fun t => by simp [t.2]
  · simp only [dif_pos ht]
    exact congrArg Subtype.val (congrFun hF ⟨t, ht⟩)

/-- The orbit map of an involution of the plane that is the negation near its only fixed point,
followed by a homeomorphism of the orbit space with the plane. -/
theorem exists_orbit_map {τ : ℂ → ℂ} (hτ : Continuous τ) (hinv : Involutive τ)
    (hτneg : ∀ z ∈ ball (0 : ℂ) 1, τ z = -z) (hfix : ∀ z, τ z = z → z = 0) :
    ∃ g : ℂ → ℂ, IsOpenQuotientMap g ∧ g 0 = 0 ∧ ∀ a b, g a = g b ↔ b = a ∨ b = τ a := by
  have hτ0 : τ 0 = 0 := by simpa using hτneg 0 (mem_ball_self one_pos)
  let R : Setoid ℂ := ⟨fun a b => b = a ∨ b = τ a, ⟨fun _ => .inl rfl,
    fun {a b} h => by rcases h with rfl | rfl; exacts [.inl rfl, .inr (hinv a).symm],
    fun {a b c} h h' => by
      rcases h with rfl | rfl
      · exact h'
      · rcases h' with rfl | rfl; exacts [.inr rfl, .inl (hinv a)]⟩⟩
  set pr : ℂ → Quotient R := Quotient.mk R with hpr
  have hprc : Continuous pr := continuous_quotient_mk'
  have hpreq : ∀ a b, pr a = pr b ↔ b = a ∨ b = τ a := fun a b => Quotient.eq
  have hprsurj : Surjective pr := Quotient.mk_surjective
  have hpre : ∀ A : Set ℂ, pr ⁻¹' (pr '' A) = A ∪ τ ⁻¹' A := fun A => by
    ext z
    simp only [mem_preimage, mem_image, mem_union]
    constructor
    · rintro ⟨a, ha, h⟩
      rcases (hpreq a z).1 h with rfl | rfl
      · exact .inl ha
      · exact .inr (show τ (τ a) ∈ A by rwa [hinv a])
    · rintro (h | h)
      · exact ⟨z, h, rfl⟩
      · exact ⟨τ z, h, (hpreq _ _).2 (.inr (hinv z).symm)⟩
  have hpro : IsOpenMap pr := fun U hU => by
    show IsOpen (pr ⁻¹' (pr '' U))
    rw [hpre]
    exact hU.union (hU.preimage hτ)
  have hprcl : IsClosedMap pr := fun U hU => by
    refine isOpen_compl_iff.1 ?_
    show IsOpen (pr ⁻¹' (pr '' U)ᶜ)
    rw [preimage_compl, hpre]
    exact (hU.union (hU.preimage hτ)).isOpen_compl
  have hprq : IsOpenQuotientMap pr := ⟨hprsurj, hprc, hpro⟩
  -- the orbit space is a surface
  have : T2Space (Quotient R) := by
    refine ⟨fun y y' hne => ?_⟩
    obtain ⟨a, rfl⟩ := hprsurj y
    obtain ⟨b, rfl⟩ := hprsurj y'
    have hab : a ≠ b := fun h => hne (by rw [h])
    have haτb : a ≠ τ b := fun h => hne ((hpreq _ _).2 (.inr (by rw [h, hinv b])))
    obtain ⟨U, U', hU, hU', haU, hbU', hd⟩ := t2_separation hab
    obtain ⟨V, W, hV, hW, haV, hbW, hd'⟩ := t2_separation haτb
    refine ⟨pr '' (U ∩ V), pr '' (U' ∩ τ ⁻¹' W), hpro _ (hU.inter hV),
      hpro _ (hU'.inter (hW.preimage hτ)), ⟨a, ⟨haU, haV⟩, rfl⟩, ⟨b, ⟨hbU', hbW⟩, rfl⟩,
      disjoint_left.2 ?_⟩
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, huv⟩
    rcases (hpreq v u).1 huv with rfl | rfl
    · exact disjoint_left.1 hd hu.1 hv.1
    · exact disjoint_left.1 hd' hu.2 hv.2
  have hball : ∀ {a b}, a ∈ ball (0 : ℂ) 1 → b ∈ ball (0 : ℂ) 1 → pr a = pr b →
      a ^ 2 = b ^ 2 := fun {a b} ha _ h => by
    rcases (hpreq a b).1 h with rfl | rfl
    · rfl
    · rw [hτneg a ha, neg_sq]
  have hballpre : ∀ ε ≤ (1 : ℝ), pr ⁻¹' (pr '' ball 0 ε) = ball 0 ε := fun ε hε => by
    rw [hpre, union_eq_left]
    intro z hz
    rw [mem_preimage] at hz
    have h := hτneg _ (ball_subset_ball hε hz)
    rw [hinv z] at h
    rw [h, mem_ball_zero_iff, norm_neg]
    exact mem_ball_zero_iff.1 hz
  have hinjloc : ∀ a, a ≠ 0 → ∃ V : Set ℂ, IsOpen V ∧ a ∈ V ∧ InjOn pr V := fun a ha => by
    obtain ⟨U, W, hU, hW, haU, haW, hd⟩ := t2_separation (fun h => ha (hfix a h.symm) : a ≠ τ a)
    refine ⟨U ∩ τ ⁻¹' W, hU.inter (hW.preimage hτ), ⟨haU, haW⟩, fun u hu v hv h => ?_⟩
    rcases (hpreq u v).1 h with rfl | rfl
    · rfl
    · exact absurd hu.2 (disjoint_left.1 hd hv.1)
  let chart : ∀ V : Set ℂ, IsOpen V → InjOn pr V → OpenPartialHomeomorph ℂ (Quotient R) :=
    fun V hV hi =>
      OpenPartialHomeomorph.ofContinuousOpen hi.toPartialEquiv hprc.continuousOn hpro hV
  have hY : HasPlaneCharts (Quotient R) := fun y => by
    obtain ⟨a, rfl⟩ := hprsurj y
    by_cases ha : a = 0
    · subst ha
      classical
      choose out hout using hprsurj
      -- the square of a representative near the fixed point
      set F : Quotient R → ℂ := fun y => out y ^ 2 with hF
      have hFpr : ∀ z ∈ ball (0 : ℂ) 1, F (pr z) = z ^ 2 := fun z hz => by
        have h1 : out (pr z) ∈ pr ⁻¹' (pr '' ball 0 1) := ⟨z, hz, (hout _).symm⟩
        rw [hballpre 1 le_rfl] at h1
        exact hball h1 hz (hout _)
      let e : PartialEquiv (Quotient R) ℂ :=
        { toFun := F
          invFun := fun w => pr (w ^ ((2 : ℕ) : ℂ)⁻¹)
          source := pr '' ball 0 1
          target := ball 0 1
          map_source' := by
            rintro _ ⟨z, hz, rfl⟩
            rw [hFpr z hz, mem_ball_zero_iff, norm_pow]
            exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hz) two_ne_zero
          map_target' := fun w hw => ⟨_, by
            rw [mem_ball_zero_iff, ← pow_lt_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
              ← norm_pow, Complex.cpow_nat_inv_pow w two_ne_zero]
            exact mem_ball_zero_iff.1 hw, rfl⟩
          left_inv' := by
            rintro _ ⟨z, hz, rfl⟩
            rw [hFpr z hz]
            rcases sq_eq_sq_iff_eq_or_eq_neg.1
              (Complex.cpow_nat_inv_pow (z ^ 2) two_ne_zero) with h | h
            · rw [h]
            · rw [h, ← hτneg z hz]
              exact (hpreq _ _).2 (.inr (hinv z).symm)
          right_inv' := fun w hw => by
            show F (pr (w ^ ((2 : ℕ) : ℂ)⁻¹)) = w
            rw [hFpr _ (by
              rw [mem_ball_zero_iff, ← pow_lt_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
                ← norm_pow, Complex.cpow_nat_inv_pow w two_ne_zero]
              exact mem_ball_zero_iff.1 hw), Complex.cpow_nat_inv_pow w two_ne_zero] }
      have hso : IsOpen e.source := hpro _ isOpen_ball
      refine ⟨.ofContinuousOpenRestrict e ?_ ?_ hso, ⟨0, mem_ball_self one_pos, rfl⟩⟩
      · rw [continuousOn_open_iff hso]
        intro O hO
        convert hpro _ (isOpen_ball.inter (hO.preimage (continuous_pow 2)) :
          IsOpen (ball (0 : ℂ) 1 ∩ (fun z : ℂ => z ^ 2) ⁻¹' O)) using 1
        ext y
        constructor
        · rintro ⟨⟨z, hz, rfl⟩, h⟩
          exact ⟨z, ⟨hz, by rwa [mem_preimage, show e (pr z) = z ^ 2 from hFpr z hz] at h⟩, rfl⟩
        · rintro ⟨z, ⟨hz, h⟩, rfl⟩
          exact ⟨⟨z, hz, rfl⟩, by rwa [mem_preimage, show e (pr z) = z ^ 2 from hFpr z hz]⟩
      · intro O hO
        obtain ⟨U, hU, rfl⟩ := hO
        convert (Complex.isOpenQuotientMap_pow 2).isOpenMap _
          (isOpen_ball.inter (hU.preimage hprc) : IsOpen (ball (0 : ℂ) 1 ∩ pr ⁻¹' U)) using 1
        ext w
        constructor
        · rintro ⟨⟨_, z, hz, rfl⟩, hzU, rfl⟩
          exact ⟨z, ⟨hz, hzU⟩, (hFpr z hz).symm⟩
        · rintro ⟨z, ⟨hz, hzU⟩, rfl⟩
          exact ⟨⟨pr z, z, hz, rfl⟩, hzU, hFpr z hz⟩
    · obtain ⟨V, hV, haV, hi⟩ := hinjloc a ha
      exact ⟨(chart V hV hi).symm, ⟨a, haV, rfl⟩⟩
  have : SigmaCompactSpace (Quotient R) := by
    refine ⟨?_⟩
    rw [← hprsurj.range_eq]
    exact isSigmaCompact_range hprc
  have : PathConnectedSpace (Quotient R) := hprsurj.pathConnectedSpace hprc
  -- it is not compact
  have hnc : ¬ CompactSpace (Quotient R) := fun _ => by
    obtain ⟨N, hN⟩ := isCompact_univ.elim_finite_subcover (fun n : ℕ => pr '' ball 0 n)
      (fun n => hpro _ isOpen_ball) fun y _ => by
        obtain ⟨a, rfl⟩ := hprsurj y
        obtain ⟨n, hn⟩ := exists_nat_gt ‖a‖
        exact mem_iUnion.2 ⟨n, a, mem_ball_zero_iff.2 hn, rfl⟩
    set n := N.sup id
    have hK : IsCompact (closedBall (0 : ℂ) n ∪ τ '' closedBall 0 n) :=
      (isCompact_closedBall _ _).union ((isCompact_closedBall _ _).image hτ)
    refine noncompact_univ ℂ (hK.of_isClosed_subset isClosed_univ fun z _ => ?_)
    obtain ⟨k, hk, a, ha, h⟩ := mem_iUnion₂.1 (hN (mem_univ (pr z)))
    have ha' : a ∈ closedBall (0 : ℂ) n := ball_subset_closedBall
      (ball_subset_ball (Nat.cast_le.2 (Finset.le_sup (f := id) hk)) ha)
    rcases (hpreq a z).1 h with rfl | rfl
    · exact .inl ha'
    · exact .inr ⟨a, ha', rfl⟩
  -- away from the fixed point the orbit map is a covering
  have hcov : IsCoveringMapOn pr ({pr 0}ᶜ) := by
    refine hprcl.isCoveringMapOn_of_isLocalHomeomorphOn (fun y _ => ?_) fun a ha => ?_
    · obtain ⟨a, rfl⟩ := hprsurj y
      exact (toFinite {a, τ a}).subset fun b hb => by simpa using (hpreq a b).1 (Eq.symm hb)
    · have ha0 : a ≠ 0 := fun h => ha (by rw [h]; rfl)
      obtain ⟨V, hV, haV, hi⟩ := hinjloc a ha0
      exact ⟨chart V hV hi, haV, rfl⟩
  -- loops at the image of the fixed point lift, so they are null homotopic
  have hloop : ∀ γ : Path (pr 0) (pr 0), γ.Homotopic (Path.refl _) := fun γ => by
    classical
    set O : Set ℝ := γ.extend ⁻¹' ({pr 0}ᶜ) with hO
    have hOo : IsOpen O := isOpen_compl_singleton.preimage γ.continuous_extend
    have hlift : ∀ C : Set ℝ, ∃ Φ : ℝ → ℂ, IsOpen C → IsPreconnected C → C ⊆ O →
        ContinuousOn Φ C ∧ ∀ t ∈ C, pr (Φ t) = γ.extend t := fun C => by
      by_cases h : IsOpen C ∧ IsPreconnected C ∧ C ⊆ O ∧ C.Nonempty
      · obtain ⟨h1, h2, h3, h4⟩ := h
        obtain ⟨Φ, hΦ⟩ := exists_lift_of_convex hcov hprsurj h1 h2.ordConnected.convex h4
          γ.continuous_extend.continuousOn fun t ht => h3 ht
        exact ⟨Φ, fun _ _ _ => hΦ⟩
      · refine ⟨0, fun h1 h2 h3 => ⟨continuousOn_const, fun t ht => ?_⟩⟩
        exact absurd ⟨h1, h2, h3, t, ht⟩ h
    choose Φ hΦ using hlift
    set c : ℝ → ℂ := fun t => if t ∈ O then Φ (connectedComponentIn O t) t else 0 with hc
    have hΦC : ∀ t ∈ O, ContinuousOn (Φ (connectedComponentIn O t)) (connectedComponentIn O t) ∧
        ∀ u ∈ connectedComponentIn O t, pr (Φ (connectedComponentIn O t) u) = γ.extend u :=
      fun t _ => hΦ _ hOo.connectedComponentIn isPreconnected_connectedComponentIn
        (connectedComponentIn_subset _ _)
    have hprc' : ∀ t, pr (c t) = γ.extend t := fun t => by
      by_cases ht : t ∈ O
      · simp only [hc, if_pos ht]
        exact (hΦC t ht).2 t (mem_connectedComponentIn ht)
      · simp only [hc, if_neg ht]
        exact (not_not.1 ht).symm
    have hc0 : ∀ t, γ.extend t = pr 0 → c t = 0 := fun t h => if_neg fun ht => ht h
    have hcc : Continuous c := continuous_iff_continuousAt.2 fun t => by
      by_cases ht : t ∈ O
      · refine (((hΦC t ht).1).congr fun u hu => ?_).continuousAt
          (hOo.connectedComponentIn.mem_nhds (mem_connectedComponentIn ht))
        simp only [hc, if_pos (connectedComponentIn_subset _ _ hu), ← connectedComponentIn_eq hu]
      · have htq : γ.extend t = pr 0 := not_not.1 ht
        rw [ContinuousAt, hc0 t htq, Metric.tendsto_nhds]
        intro ε hε
        set δ := min ε 1
        have hn : pr '' ball 0 δ ∈ 𝓝 (γ.extend t) := by
          rw [htq]
          exact (hpro _ isOpen_ball).mem_nhds ⟨0, mem_ball_self (lt_min hε one_pos), rfl⟩
        filter_upwards [γ.continuous_extend.continuousAt.preimage_mem_nhds hn] with u hu
        have h1 : c u ∈ pr ⁻¹' (pr '' ball 0 δ) := by rw [mem_preimage, hprc']; exact hu
        rw [hballpre δ (min_le_right _ _)] at h1
        exact (mem_ball.1 h1).trans_le (min_le_left _ _)
    let Γ : Path (0 : ℂ) 0 :=
      { toFun := fun t => c t
        continuous_toFun := hcc.comp continuous_subtype_val
        source' := hc0 _ (by simp)
        target' := hc0 _ (by simp) }
    have h1 := (SimplyConnectedSpace.paths_homotopic Γ (Path.refl 0)).map ⟨pr, hprc⟩
    have e1 : Γ.map hprc = γ := by
      ext t
      show pr (c t) = γ t
      rw [hprc', Path.extend_apply]
    have e2 : (Path.refl (0 : ℂ)).map hprc = Path.refl (pr 0) := by ext; rfl
    exact e1 ▸ e2 ▸ h1
  have : SimplyConnectedSpace (Quotient R) := by
    refine simply_connected_iff_loops_nullhomotopic.2 ⟨inferInstance, fun y γ => ?_⟩
    have h0 : Subsingleton (FundamentalGroup (Quotient R) (pr 0)) :=
      ⟨fun u v => by
        induction u using Quotient.inductionOn with
        | h a => induction v using Quotient.inductionOn with
          | h b => exact Quotient.sound ((hloop a).trans (hloop b).symm)⟩
    have : Subsingleton (FundamentalGroup (Quotient R) y) :=
      (FundamentalGroup.fundamentalGroupMulEquivOfPath
        (PathConnectedSpace.somePath y (pr 0))).toEquiv.subsingleton
    exact Quotient.exact (Subsingleton.elim
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl y))))
  obtain ⟨φ⟩ := hY.nonempty_homeomorph_complex hnc
  let φ' : Quotient R ≃ₜ ℂ := φ.symm.trans (Homeomorph.addRight (-φ.symm (pr 0)))
  refine ⟨φ' ∘ pr, φ'.isOpenQuotientMap.comp hprq, add_neg_cancel _, fun a b => ?_⟩
  exact φ'.injective.eq_iff.trans (hpreq a b)

/-! ### The chart -/

/-- The inversion of a homeomorphism of the plane that fixes zero. -/
private theorem exists_homeomorph_inversion (e : ℂ ≃ₜ ℂ) (h0 : e 0 = 0) :
    ∃ Φ : ℂ ≃ₜ ℂ, ∀ u, Φ u = (e u⁻¹)⁻¹ := by
  have key : ∀ f : ℂ ≃ₜ ℂ, f 0 = 0 → Continuous fun u => (f u⁻¹)⁻¹ := fun f hf =>
    continuous_iff_continuousAt.2 fun u => by
      by_cases hu : u = 0
      · subst hu
        rw [← continuousWithinAt_compl_self, ContinuousWithinAt, inv_zero, hf, inv_zero]
        refine tendsto_inv₀_cobounded.comp ?_
        rw [cobounded_eq_cocompact]
        refine f.isClosedEmbedding.tendsto_cocompact.comp ?_
        rw [← cobounded_eq_cocompact]
        exact Filter.tendsto_inv₀_nhdsNE_zero
      · have hne : f u⁻¹ ≠ 0 := fun h => inv_ne_zero hu (f.injective (h.trans hf.symm))
        exact (f.continuous.continuousAt.comp (continuousAt_inv₀ hu)).inv₀ hne
  have h0' : e.symm 0 = 0 := by rw [e.symm_apply_eq, h0]
  exact ⟨{ toFun := fun u => (e u⁻¹)⁻¹
           invFun := fun u => (e.symm u⁻¹)⁻¹
           left_inv := fun u => by simp
           right_inv := fun u => by simp
           continuous_toFun := key e h0
           continuous_invFun := key e.symm h0' }, fun u => rfl⟩

/-- An involution of the plane with one fixed point that is the negation off the unit disc is
conjugate to the negation. -/
theorem exists_conj_neg {τ : ℂ → ℂ} (hτ : Continuous τ) (hinv : Involutive τ)
    (hτneg : ∀ z, 1 < ‖z‖ → τ z = -z) (hτ0 : τ 0 = 0) (hfix : ∀ z, τ z = z → z = 0) :
    ∃ Φ : ℂ ≃ₜ ℂ, Φ 0 = 0 ∧ ∀ z, Φ (τ z) = -Φ z := by
  set τ' : ℂ → ℂ := fun u => (τ u⁻¹)⁻¹ with hτ'
  have hinv' : Involutive τ' := fun u => by simp [hτ', hinv u⁻¹]
  have hneg' : ∀ u ∈ ball (0 : ℂ) 1, τ' u = -u := fun u hu => by
    by_cases h : u = 0
    · simp [hτ', h, hτ0]
    · simp only [hτ']
      rw [hτneg _ (by
        rw [norm_inv]
        exact (one_lt_inv₀ (norm_pos_iff.2 h)).2 (mem_ball_zero_iff.1 hu)), inv_neg, inv_inv]
  have hfix' : ∀ u, τ' u = u → u = 0 := fun u h => by
    have := hfix u⁻¹ (by simpa [hτ'] using congrArg (·⁻¹) h)
    simpa using this
  have hτ'c : Continuous τ' := continuous_iff_continuousAt.2 fun u => by
    by_cases hu : u = 0
    · subst hu
      exact continuous_neg.continuousAt.congr
        (eventually_of_mem (ball_mem_nhds 0 one_pos) fun v hv => (hneg' v hv).symm)
    · have hne : τ u⁻¹ ≠ 0 := fun h => inv_ne_zero hu (by rw [← hinv u⁻¹, h, hτ0])
      exact (hτ.continuousAt.comp (continuousAt_inv₀ hu)).inv₀ hne
  obtain ⟨g, hg, hg0, hfib⟩ := exists_orbit_map hτ'c hinv' hneg' hfix'
  obtain ⟨s, hs0, -, hs⟩ := exists_sqrt_homeomorph hg hg0 hτ'c hneg' hfib
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_inversion s hs0
  refine ⟨Φ, by rw [hΦ, inv_zero, hs0, inv_zero], fun z => ?_⟩
  rw [hΦ, hΦ, show (τ z)⁻¹ = τ' z⁻¹ by simp [hτ'], hs, inv_neg]

/-- A homeomorphism of the plane moves the centre of the unit disc to any of its points and fixes
what lies outside. -/
private theorem exists_homeomorph_shift {p : ℂ} (hp : ‖p‖ < 1) :
    ∃ ψ : ℂ ≃ₜ ℂ, ψ 0 = p ∧ ∀ z, 1 ≤ ‖z‖ → ψ z = z := by
  set f : ℂ → ℂ := fun z => z + (max 0 (1 - ‖z‖) : ℝ) • p with hf
  have happ : ApproximatesLinearOn f (ContinuousLinearEquiv.refl ℝ ℂ : ℂ →L[ℝ] ℂ) univ
      ‖p‖₊ := fun x _ y _ => by
      simp only [hf, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.refl_apply, coe_nnnorm]
      rw [show x + max 0 (1 - ‖x‖) • p - (y + max 0 (1 - ‖y‖) • p) - (x - y) =
        (max 0 (1 - ‖x‖) - max 0 (1 - ‖y‖)) • p by rw [sub_smul]; abel, norm_smul,
        Real.norm_eq_abs]
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg p)
      calc |max 0 (1 - ‖x‖) - max 0 (1 - ‖y‖)| ≤ |(1 - ‖x‖) - (1 - ‖y‖)| := by
            simpa [max_comm] using abs_max_sub_max_le_abs (1 - ‖x‖) (1 - ‖y‖) 0
        _ = |‖y‖ - ‖x‖| := by ring_nf
        _ ≤ ‖x - y‖ := by rw [abs_sub_comm]; exact abs_norm_sub_norm_le x y
  refine ⟨happ.toHomeomorph f (.inr ?_), ?_, fun z hz => ?_⟩
  · simpa [← NNReal.coe_lt_coe] using hp
  · show f 0 = p
    simp [hf]
  · show f z = z
    simp [hf, hz]

/-- **Half turns.** An involution of a surface is a half turn in a chart round an isolated fixed
point, with the open unit disc for target. -/
theorem exists_halfTurn_chart {S : Type*} [TopologicalSpace S] (hS : HasPlaneCharts S)
    {σ : S → S} (hσ : Continuous σ) (hinv : Involutive σ) {x : S} (hx : σ x = x)
    (hiso : ∀ᶠ y in 𝓝 x, σ y = y → y = x) :
    ∃ c : OpenPartialHomeomorph S ℂ, x ∈ c.source ∧ c x = 0 ∧ c.target = ball 0 1 ∧
      ∀ y ∈ c.source, σ y ∈ c.source ∧ c (σ y) = -c y := by
  obtain ⟨e₀, he₀⟩ := hS x
  set e := e₀.trans (Homeomorph.addRight (-e₀ x)).toOpenPartialHomeomorph with he
  have hxe : x ∈ e.source := by simpa [he] using he₀
  have hex : e x = 0 := by simp [he]
  -- the involution read in the chart
  set σ' : ℂ → ℂ := fun z => e (σ (e.symm z)) with hσ'
  have h0t : (0 : ℂ) ∈ e.target := hex ▸ e.map_source hxe
  have hsymm0 : e.symm 0 = x := by rw [← hex, e.left_inv hxe]
  have hσ'0 : σ' 0 = 0 := by simp [hσ', hsymm0, hx, hex]
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ e.target ∧ σ (e.symm z) ∈ e.source ∧
      (σ (e.symm z) = e.symm z → e.symm z = x) := by
    have ht : Tendsto e.symm (𝓝 0) (𝓝 x) := hsymm0 ▸ (e.continuousAt_symm h0t).tendsto
    have ht' : Tendsto (fun z => σ (e.symm z)) (𝓝 0) (𝓝 x) := by
      simpa [hx, Function.comp_def] using (hσ.tendsto x).comp ht
    exact (e.open_target.eventually_mem h0t).and
      ((ht'.eventually (e.open_source.eventually_mem hxe)).and (ht.eventually hiso))
  obtain ⟨R, hR, hRball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hc : ContinuousOn σ' (ball 0 R) := e.continuousOn.comp
    (hσ.comp_continuousOn (e.continuousOn_symm.mono fun z hz => (hRball z hz).1))
    fun z hz => (hRball z hz).2.1
  have hfix : ∀ z ∈ ball (0 : ℂ) R, σ' z = z → z = 0 := fun z hz h => by
    obtain ⟨h1, h2, h3⟩ := hRball z hz
    have h4 : σ (e.symm z) = e.symm z := by rw [← e.left_inv h2]; exact congrArg e.symm h
    rw [← e.right_inv h1, h3 h4, hex]
  obtain ⟨r, hr, hrR, hrball⟩ : ∃ r > 0, r ≤ R ∧ ∀ z ∈ ball (0 : ℂ) r, σ' z ∈ ball (0 : ℂ) R := by
    have ht : Tendsto σ' (𝓝 0) (𝓝 0) := by
      simpa [hσ'0] using (hc.continuousAt (ball_mem_nhds 0 hR)).tendsto
    obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1 (ht.eventually (ball_mem_nhds 0 hR))
    exact ⟨min r R, lt_min hr hR, min_le_right _ _,
      fun z hz => h z (ball_subset_ball (min_le_left _ _) hz)⟩
  have hinv' : ∀ z ∈ ball (0 : ℂ) r, σ' z ∈ ball (0 : ℂ) R ∧ σ' (σ' z) = z := fun z hz => by
    obtain ⟨h1, h2, -⟩ := hRball z (ball_subset_ball hrR hz)
    refine ⟨hrball z hz, ?_⟩
    show e (σ (e.symm (e (σ (e.symm z))))) = z
    rw [e.left_inv h2, hinv, e.right_inv h1]
  -- the invariant disc becomes the unit disc, the involution the negation on its boundary
  obtain ⟨γ, hγc, hγi, hγr, h0in, hσrange, hσin⟩ :=
    exists_invariant_jordanCurve (half_pos hr) ((half_le_self hr.le).trans hrR) hc hσ'0
      (fun z hz => hinv' z (ball_subset_ball (half_le_self hr.le) hz)) hfix
  set D := Jordan.inside (range γ)
  have hγball : range γ ⊆ ball 0 r := hγr.trans (ball_subset_ball (half_le_self hr.le))
  have hDball : D ⊆ ball 0 r := (Jordan.inside_subset_closedBall
    (hγr.trans ball_subset_closedBall)).trans (closedBall_subset_ball (half_lt_self hr))
  have hmem : ∀ z : Circle, σ' (γ z) ∈ range γ := fun z =>
    hσrange.subset ⟨_, mem_range_self z, rfl⟩
  choose a ha using hmem
  obtain ⟨h, hh⟩ := exists_homeomorph_antipodal (a := a)
    (by
      have hγe := (hγc.isClosedEmbedding hγi).isEmbedding
      rw [hγe.continuous_iff, show γ ∘ a = fun z => σ' (γ z) from funext ha]
      exact hc.comp_continuous hγc fun z => ball_subset_ball hrR (hγball (mem_range_self z)))
    (fun z => hγi (by rw [ha, ha, (hinv' _ (hγball (mem_range_self z))).2]))
    fun z hz => by
      have h1 := hfix _ (ball_subset_ball hrR (hγball (mem_range_self z))) (by rw [← ha, hz])
      exact Jordan.inside_subset_compl h0in ⟨z, h1⟩
  set h₀ : ℂ → ℂ := fun w => (h (Function.invFun γ w) : ℂ) with hh₀
  have hh₀γ : ∀ z, h₀ (γ z) = h z := fun z => by simp only [hh₀, leftInverse_invFun hγi z]
  have hJ' : Jordan.IsJordanCurve (sphere (0 : ℂ) 1) :=
    ⟨fun z : Circle => (z : ℂ), continuous_subtype_val, Subtype.val_injective, Subtype.range_coe⟩
  obtain ⟨G, hG⟩ := Jordan.exists_homeomorph_plane (h₀ := h₀)
    (⟨γ, hγc, hγi, rfl⟩ : Jordan.IsJordanCurve (range γ)) hJ'
    (by
      rw [← image_univ]
      refine ((hγc.isClosedEmbedding hγi).isEmbedding.isInducing.continuousOn_image_iff).2 ?_
      exact ((continuous_subtype_val.comp h.continuous).congr fun z =>
        (hh₀γ z).symm).continuousOn)
    (by
      rintro _ ⟨z, rfl⟩ _ ⟨w, rfl⟩ hzw
      rw [hh₀γ, hh₀γ] at hzw
      rw [h.injective (Subtype.val_injective hzw)])
    (by
      rw [← range_comp, show h₀ ∘ γ = (fun z : Circle => (z : ℂ)) ∘ h from funext hh₀γ,
        h.surjective.range_comp]
      exact Subtype.range_coe)
  have hGγ : G '' range γ = sphere 0 1 := by
    rw [← range_comp, show G ∘ γ = (fun z : Circle => (z : ℂ)) ∘ h from
      funext fun z => (hG (mem_range_self z)).trans (hh₀γ z), h.surjective.range_comp]
    exact Subtype.range_coe
  have hGD : G '' D = ball 0 1 := by
    rw [← Jordan.inside_image, hGγ]
    simpa using Jordan.inside_image_sphere (γ := id) continuousOn_id (injOn_id _)
  have hsymmball : ∀ w ∈ closedBall (0 : ℂ) 1, G.symm w ∈ D ∪ range γ := fun w hw => by
    rw [← ball_union_sphere, ← hGD, ← hGγ, ← image_union] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    rwa [G.symm_apply_apply]
  have hK : ∀ w ∈ closedBall (0 : ℂ) 1, G.symm w ∈ ball (0 : ℂ) r := fun w hw =>
    (hsymmball w hw).elim (fun h => hDball h) fun h => hγball h
  have hmaps : ∀ w ∈ closedBall (0 : ℂ) 1, G (σ' (G.symm w)) ∈ closedBall (0 : ℂ) 1 :=
    fun w hw => by
      rw [← ball_union_sphere, ← hGD, ← hGγ, ← image_union]
      refine mem_image_of_mem G ((hsymmball w hw).imp (fun h => ?_) fun h => ?_)
      · exact hσin.subset ⟨_, h, rfl⟩
      · exact hσrange.subset ⟨_, h, rfl⟩
  have hbd : ∀ w : ℂ, ‖w‖ = 1 → G (σ' (G.symm w)) = -w := fun w hw => by
    obtain ⟨v, ⟨z, rfl⟩, rfl⟩ := hGγ.ge (mem_sphere_zero_iff_norm.2 hw)
    rw [G.symm_apply_apply, ← ha, hG (mem_range_self _), hh₀γ, hG (mem_range_self _), hh₀γ, hh]
  classical
  set τ₀ : ℂ → ℂ := fun w => if ‖w‖ ≤ 1 then G (σ' (G.symm w)) else -w with hτ₀
  have hτ₀c : Continuous τ₀ := continuous_if_le continuous_norm continuous_const
    (G.continuous.comp_continuousOn (hc.comp G.symm.continuous.continuousOn fun w hw =>
      ball_subset_ball hrR (hK w (mem_closedBall_zero_iff.2 hw))))
    continuous_neg.continuousOn hbd
  have hτ₀out : ∀ w, 1 ≤ ‖w‖ → τ₀ w = -w := fun w hw => by
    simp only [hτ₀]
    split_ifs with h1
    · exact hbd w (le_antisymm h1 hw)
    · rfl
  have hτ₀inv : Involutive τ₀ := fun w => by
    by_cases h1 : ‖w‖ ≤ 1
    · have hw := mem_closedBall_zero_iff.2 h1
      simp only [hτ₀, if_pos h1, mem_closedBall_zero_iff.1 (hmaps w hw), G.symm_apply_apply,
        (hinv' _ (hK w hw)).2, G.apply_symm_apply, if_true]
    · have h2 := (not_le.1 h1).le
      rw [hτ₀out w h2, hτ₀out (-w) (by rwa [norm_neg]), neg_neg]
  have hG0 : G 0 ∈ ball (0 : ℂ) 1 := hGD ▸ mem_image_of_mem G h0in
  obtain ⟨ψ, hψ0, hψout⟩ := exists_homeomorph_shift (mem_ball_zero_iff.1 hG0)
  have hψsymm : ∀ w, 1 ≤ ‖w‖ → ψ.symm w = w := fun w hw => by
    rw [ψ.symm_apply_eq, hψout w hw]
  obtain ⟨Φ, hΦ0, hΦ⟩ := exists_conj_neg (τ := fun w => ψ.symm (τ₀ (ψ w)))
    (ψ.symm.continuous.comp (hτ₀c.comp ψ.continuous))
    (fun w => by simp [hτ₀inv (ψ w)])
    (fun w hw => by
      rw [hψout w hw.le, hτ₀out w hw.le, hψsymm (-w) (by rw [norm_neg]; exact hw.le)])
    (by
      show ψ.symm (τ₀ (ψ 0)) = 0
      rw [ψ.symm_apply_eq, hψ0]
      simp only [hτ₀, if_pos (mem_ball_zero_iff.1 hG0).le, G.symm_apply_apply, hσ'0])
    fun w hw => by
      rw [ψ.symm_apply_eq] at hw
      apply ψ.injective
      rw [hψ0]
      by_cases h1 : ‖ψ w‖ ≤ 1
      · simp only [hτ₀, if_pos h1] at hw
        rw [← hfix _ (ball_subset_ball hrR (hK _ (mem_closedBall_zero_iff.2 h1)))
          (by rw [← G.symm_apply_apply (σ' _), hw]), G.apply_symm_apply]
      · rw [hτ₀out _ (not_le.1 h1).le] at hw
        exact absurd (norm_eq_zero.2 (CharZero.eq_neg_self_iff.1 hw.symm))
          (by linarith [not_le.1 h1])
  -- the conjugation and a symmetric disc in its image of the invariant disc
  set K : ℂ ≃ₜ ℂ := G.trans (ψ.symm.trans Φ)
  have hKσ : ∀ z ∈ D, K (σ' z) = -K z := fun z hz => by
    have h1 : G z ∈ ball (0 : ℂ) 1 := hGD ▸ mem_image_of_mem G hz
    have h2 := hΦ (ψ.symm (G z))
    simp only [ψ.apply_symm_apply, hτ₀, if_pos (mem_ball_zero_iff.1 h1).le,
      G.symm_apply_apply] at h2
    exact h2
  have hK0 : K 0 = 0 := by
    show Φ (ψ.symm (G 0)) = 0
    rw [← hψ0, ψ.symm_apply_apply, hΦ0]
  have hDo : IsOpen D := (G.isOpen_image).1 (hGD ▸ isOpen_ball)
  obtain ⟨ρ, hρ, hρD⟩ := Metric.isOpen_iff.1 (K.isOpenMap _ hDo) 0 ⟨0, h0in, hK0⟩
  let L : ℂ ≃ₜ ℂ := K.trans (Homeomorph.mulLeft₀ ((ρ : ℂ)⁻¹)
    (inv_ne_zero (Complex.ofReal_ne_zero.2 hρ.ne')))
  have hLball : ∀ z, L z ∈ ball (0 : ℂ) 1 → z ∈ D := fun z hz => by
    have h1 : K z ∈ ball (0 : ℂ) ρ := by
      simp only [L, Homeomorph.trans_apply, Homeomorph.coe_mulLeft₀, mem_ball_zero_iff, norm_mul,
        norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ, inv_mul_lt_iff₀ hρ,
        mul_one] at hz
      exact mem_ball_zero_iff.2 hz
    obtain ⟨v, hv, hvz⟩ := hρD h1
    rwa [← K.injective hvz]
  have hDt : D ⊆ e.target := fun z hz => (hRball z (ball_subset_ball hrR (hDball hz))).1
  refine ⟨e.trans (L.toOpenPartialHomeomorphOfImageEq (L.symm '' ball 0 1)
    (L.symm.isOpenMap _ isOpen_ball) (ball 0 1) (L.image_symm_image _)), ?_, ?_, ?_, ?_⟩
  · exact ⟨hxe, 0, mem_ball_self one_pos, by rw [L.symm_apply_eq]; simp [L, hex, hK0]⟩
  · show L (e x) = 0
    simp [L, hex, hK0]
  · refine inter_eq_left.2 fun w hw => hDt (hLball (L.symm w) ?_)
    rwa [L.apply_symm_apply]
  · rintro y ⟨hy, w, hw, hwy⟩
    have hwy' : e y = L.symm w := hwy.symm
    have hLy : L (e y) = w := by rw [hwy', L.apply_symm_apply]
    have hyD : e y ∈ D := hLball _ (hLy ▸ hw)
    have h2 := (hRball _ (ball_subset_ball hrR (hDball hyD))).2.1
    rw [e.left_inv hy] at h2
    have h3 : L (e (σ y)) = -L (e y) := by
      have h4 := hKσ _ hyD
      simp only [hσ', e.left_inv hy] at h4
      simp [L, h4]
    refine ⟨⟨h2, -w, by simpa using hw, ?_⟩, h3⟩
    rw [L.symm_apply_eq]
    exact (h3.trans (congrArg Neg.neg hLy)).symm

end Canon.PlaneInvolution
