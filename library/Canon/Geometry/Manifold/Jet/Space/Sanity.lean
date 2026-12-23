/-
Tests of the jet space `RJet` of two smooth manifolds.
-/
import Canon.Geometry.Manifold.Jet.Space
import Canon.Lemmas.Manifold.JetGerm

noncomputable section

namespace RJetSanity

open Filter Set Topology TopologicalSpace smoothGermAt JetGerm
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-! ### The relation on triples, read on functions -/

/-- On its domain `U`, the continued map of a triple `(x, U, f)` is `f`. -/
theorem extend_coe (p : JetTriple I M I' N) (u : p.1) : p.extend u = p.2.2.1 u :=
  dif_pos u.2

/-- For two triples with the same point and the same value, and `φ` smooth near the
value, the function `φ ∘ f - φ ∘ f'` is smooth near the point. -/
theorem eventually_contMDiffAt_sub (p q : JetTriple I M I' N) (hx : p.point = q.point)
    (hy : p.value = q.value) {φ : N → ℝ} (hφ : ∀ᶠ z in 𝓝 p.value, ContMDiffAt I' 𝓘(ℝ) ∞ φ z) :
    ∀ᶠ z in 𝓝 p.point, ContMDiffAt I 𝓘(ℝ) ∞ (φ ∘ p.extend - φ ∘ q.extend) z :=
  ((eventually_contMDiffAt_comp p.eventually_contMDiffAt_extend p.extend_point hφ).and
    (eventually_contMDiffAt_comp (hx ▸ q.eventually_contMDiffAt_extend)
      (by rw [hx, hy]; exact q.extend_point) hφ)).mono fun _ h => h.1.sub h.2

section

variable [IsManifold I ∞ M] [IsManifold I' ∞ N]

/-- Two triples have the same `r`-jet exactly when they have the same point, the same value and
the same induced map of truncated germ algebras, packed together. -/
theorem mk_eq_mk_iff_jetData (r : ℕ) (p q : JetTriple I M I' N) :
    RJet.mk r p = RJet.mk r q ↔ JetTriple.jetData I I' r p = JetTriple.jetData I I' r q :=
  Quotient.eq (r := JetTriple.setoid I I' r)

/-- The relation of the source, on functions: two triples `(x, U, f)`, `(x', U', f')` have the
same `r`-jet exactly when `x = x'`, `f x = f' x'`, and for every real function `φ` smooth near
this value the germ at `x` of `φ ∘ f - φ ∘ f'` lies in the `(r + 1)`-st power of the maximal
ideal: `f` and `f'` pull the truncated germ algebra back in the same way. -/
theorem mk_eq_mk_iff (r : ℕ) (p q : JetTriple I M I' N) :
    RJet.mk r p = RJet.mk r q ↔ p.point = q.point ∧ p.value = q.value ∧
      ∀ φ : N → ℝ, (∀ᶠ z in 𝓝 p.value, ContMDiffAt I' 𝓘(ℝ) ∞ φ z) →
        ∃ g ∈ maximalIdeal I p.point ^ (r + 1), (g : Germ (𝓝 p.point) ℝ) =
          ((φ ∘ p.extend - φ ∘ q.extend : M → ℝ) : Germ (𝓝 p.point) ℝ) := by
  rw [mk_eq_mk_iff_jetData, JetTriple.jetData, JetTriple.jetData,
    sigma_truncatedPullback_eq_iff]
  exact ⟨fun ⟨hx, hy, h⟩ => ⟨hx, hy, (truncatedPullback_eq_iff r _ _ _ _).1 h⟩,
    fun ⟨hx, hy, h⟩ => ⟨hx, hy, (truncatedPullback_eq_iff r _ _ _ _).2 h⟩⟩

/-- Order zero: two triples have the same `0`-jet exactly when they have the same point and the
same value there. -/
theorem mk_zero_eq_mk_zero_iff (p q : JetTriple I M I' N) :
    RJet.mk 0 p = RJet.mk 0 q ↔ p.point = q.point ∧ p.value = q.value := by
  rw [mk_eq_mk_iff]
  refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun φ hφ => ?_⟩⟩
  refine (germOf_mem_iff (eventually_contMDiffAt_sub p q h.1 h.2 hφ) _).1 ?_
  rw [zero_add, pow_one, germOf_mem_maximalIdeal_iff]
  simp only [Pi.sub_apply, Function.comp_apply, p.extend_point]
  rw [h.1, q.extend_point, h.2, sub_self]

/-- A jet of order `r` determines the jets of lower order: triples with the same `r`-jet have
the same `s`-jet for `s ≤ r`. -/
theorem mk_eq_mk_of_le {s r : ℕ} (hsr : s ≤ r) {p q : JetTriple I M I' N}
    (h : RJet.mk r p = RJet.mk r q) : RJet.mk s p = RJet.mk s q := by
  rw [mk_eq_mk_iff] at h ⊢
  refine ⟨h.1, h.2.1, fun φ hφ => ?_⟩
  obtain ⟨g, hg, hgφ⟩ := h.2.2 φ hφ
  exact ⟨g, Ideal.pow_le_pow_right (Nat.succ_le_succ hsr) hg, hgφ⟩

/-- The jet depends only on the germ of the map at the point: two triples with the same point
whose maps agree near it have the same `r`-jet, for every `r`. -/
theorem mk_eq_mk_of_eventuallyEq (r : ℕ) {p q : JetTriple I M I' N} (hx : p.point = q.point)
    (h : ∀ᶠ z in 𝓝 p.point, p.extend z = q.extend z) : RJet.mk r p = RJet.mk r q := by
  have hy : p.value = q.value := by
    rw [← p.extend_point, h.self_of_nhds, hx, q.extend_point]
  refine (mk_eq_mk_iff r p q).2 ⟨hx, hy, fun φ _ => ⟨0, zero_mem _, ?_⟩⟩
  refine (Germ.coe_eq.2 (h.mono fun z hz => ?_)).symm
  simp only [Pi.sub_apply, Function.comp_apply, hz, sub_self]

/-- Shrinking the domain does not change the jet: `(x, V, f|V)` and `(x, U, f)` have the same
`r`-jet when `x ∈ V ⊆ U`. -/
theorem mk_restrict_eq (r : ℕ) (p : JetTriple I M I' N) (V : Opens M) (hV : V ≤ p.1)
    (hx : p.point ∈ V) :
    RJet.mk r (⟨V, ⟨p.point, hx⟩, p.2.2.1 ∘ Set.inclusion hV,
      p.2.2.2.comp (contMDiff_inclusion hV)⟩ : JetTriple I M I' N) = RJet.mk r p := by
  refine mk_eq_mk_of_eventuallyEq r rfl ?_
  filter_upwards [V.isOpen.mem_nhds hx] with z hz
  exact (dif_pos hz).trans (extend_coe p ⟨z, hV hz⟩).symm

/-- The base point of a jet: the point shared by all triples of the class. -/
def basePoint {r : ℕ} : RJet I M I' N r → M :=
  Quotient.lift JetTriple.point fun _ _ h => congrArg Sigma.fst h

/-- The base point of the jet of a triple `(x, U, f)` is `x`. -/
theorem basePoint_mk (r : ℕ) (p : JetTriple I M I' N) : basePoint (RJet.mk r p) = p.point :=
  rfl

/-- Every jet is the jet of a triple. -/
theorem mk_surjective (r : ℕ) : Function.Surjective (RJet.mk (I := I) (M := M) (I' := I')
    (N := N) r) :=
  Quotient.mk_surjective

end

/-! ### Jets of functions of the real line -/

/-- The triple `(t, ℝ, f)` of a smooth function of the real line at the point `t`. -/
def lineTriple (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (t : ℝ) : JetTriple 𝓘(ℝ) ℝ 𝓘(ℝ) ℝ :=
  ⟨⊤, ⟨t, trivial⟩, fun u => f u, hf.contMDiff.comp contMDiff_subtype_val⟩

/-- The continued map of the triple `(t, ℝ, f)` is `f`. -/
theorem lineTriple_extend (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    (lineTriple f hf t).extend = f :=
  funext fun _ => dif_pos trivial

/-- Order one on the line: two smooth functions have the same `1`-jet at `t` exactly when they
have the same value and the same derivative at `t`. -/
theorem mk_one_lineTriple_eq_iff (f g : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (t : ℝ) : RJet.mk 1 (lineTriple f hf t) = RJet.mk 1 (lineTriple g hg t) ↔
      f t = g t ∧ deriv f t = deriv g t := by
  have hfd : DifferentiableAt ℝ f t := hf.differentiable (by simp) t
  have hgd : DifferentiableAt ℝ g t := hg.differentiable (by simp) t
  have hsm : ∀ {φ : ℝ → ℝ}, (∀ᶠ z in 𝓝 (f t), ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ φ z) → f t = g t →
      ∀ᶠ z in 𝓝 t, ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ (φ ∘ f - φ ∘ g) z := fun {φ} hφ hv =>
    ((eventually_contMDiffAt_comp (.of_forall fun _ => hf.contMDiff.contMDiffAt) rfl hφ).and
      (eventually_contMDiffAt_comp (.of_forall fun _ => hg.contMDiff.contMDiffAt) hv.symm
        hφ)).mono fun _ h => h.1.sub h.2
  rw [mk_eq_mk_iff, lineTriple_extend, lineTriple_extend]
  change t = t ∧ f t = g t ∧ (∀ φ : ℝ → ℝ, (∀ᶠ z in 𝓝 (f t), ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ φ z) →
    ∃ u ∈ maximalIdeal 𝓘(ℝ) t ^ 2, (u : Germ (𝓝 t) ℝ) = ((φ ∘ f - φ ∘ g : ℝ → ℝ) : Germ (𝓝 t) ℝ)) ↔
      f t = g t ∧ deriv f t = deriv g t
  constructor
  · rintro ⟨-, hv, h⟩
    refine ⟨hv, ?_⟩
    have hid : ∀ᶠ z in 𝓝 (f t), ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ (id : ℝ → ℝ) z :=
      .of_forall fun _ => contMDiffAt_id
    have h2 := ((germOf_mem_maximalIdeal_sq_iff (hsm hid hv)).1
      ((germOf_mem_iff (hsm hid hv) _).2 (h id hid))).2
    have h3 : deriv (id ∘ f - id ∘ g) t = deriv f t - deriv g t := deriv_sub hfd hgd
    rw [h3] at h2
    linarith
  · rintro ⟨hv, hd⟩
    refine ⟨rfl, hv, fun φ hφ => (germOf_mem_iff (hsm hφ hv) _).1
      ((germOf_mem_maximalIdeal_sq_iff (hsm hφ hv)).2 ⟨?_, ?_⟩)⟩
    · simp only [Pi.sub_apply, Function.comp_apply, hv, sub_self]
    · have hφd : DifferentiableAt ℝ φ (f t) := differentiableAt_of_eventually hφ
      have h1 : deriv (φ ∘ f) t = deriv φ (f t) * deriv f t := deriv_comp t hφd hfd
      have h2 : deriv (φ ∘ g) t = deriv φ (g t) * deriv g t := deriv_comp t (hv ▸ hφd) hgd
      have h3 : deriv (φ ∘ f - φ ∘ g) t = deriv (φ ∘ f) t - deriv (φ ∘ g) t :=
        deriv_sub (hφd.comp t hfd) ((hv ▸ hφd : DifferentiableAt ℝ φ (g t)).comp t hgd)
      rw [h3, h1, h2, hv, hd, sub_self]

/-- Every order on the line: two smooth functions have the same `r`-jet at `t` exactly when they
agree to order `r` there, that is, when their difference is `O((s - t) ^ (r + 1))` near `t`. -/
theorem mk_lineTriple_eq_iff_isBigO (r : ℕ) (f g : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (t : ℝ) :
    RJet.mk r (lineTriple f hf t) = RJet.mk r (lineTriple g hg t) ↔
      (fun s => f s - g s) =O[𝓝 t] fun s => (s - t) ^ (r + 1) := by
  have hsm : ∀ {φ : ℝ → ℝ}, (∀ᶠ z in 𝓝 (f t), ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ φ z) → f t = g t →
      ∀ᶠ z in 𝓝 t, ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ (φ ∘ f - φ ∘ g) z := fun {φ} hφ hv =>
    ((eventually_contMDiffAt_comp (.of_forall fun _ => hf.contMDiff.contMDiffAt) rfl hφ).and
      (eventually_contMDiffAt_comp (.of_forall fun _ => hg.contMDiff.contMDiffAt) hv.symm
        hφ)).mono fun _ h => h.1.sub h.2
  rw [mk_eq_mk_iff, lineTriple_extend, lineTriple_extend]
  change t = t ∧ f t = g t ∧ (∀ φ : ℝ → ℝ, (∀ᶠ z in 𝓝 (f t), ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ φ z) →
    ∃ u ∈ maximalIdeal 𝓘(ℝ) t ^ (r + 1),
      (u : Germ (𝓝 t) ℝ) = ((φ ∘ f - φ ∘ g : ℝ → ℝ) : Germ (𝓝 t) ℝ)) ↔
      (fun s => f s - g s) =O[𝓝 t] fun s => (s - t) ^ (r + 1)
  constructor
  · rintro ⟨-, hv, h⟩
    have hid : ∀ᶠ z in 𝓝 (f t), ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ (id : ℝ → ℝ) z :=
      .of_forall fun _ => contMDiffAt_id
    exact isBigO_of_germOf_mem_pow (r + 1) (hsm hid hv)
      ((germOf_mem_iff (hsm hid hv) _).2 (h id hid))
  · intro hO
    have hv : f t = g t := by
      obtain ⟨c, hc⟩ := hO.bound
      have := hc.self_of_nhds
      simp only [sub_self, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
        zero_pow, norm_zero, mul_zero, norm_le_zero_iff] at this
      linarith
    refine ⟨rfl, hv, fun φ hφ => (germOf_mem_iff (hsm hφ hv) _).1
      (germOf_mem_pow_of_isBigO (r + 1) (hsm hφ hv) ?_)⟩
    exact (isBigO_comp_sub_comp hf.continuous.continuousAt hg.continuous.continuousAt hv
      hφ).trans hO

/-- The `r`-jets at `0` of `s ↦ s ^ (r + 1)` and of the zero function coincide, for every `r`:
for `r = 2`, the `2`-jet at `0` of the cube is that of `0`. -/
theorem mk_pow_succ_eq_mk_zero (r : ℕ) :
    RJet.mk r (lineTriple (fun s => s ^ (r + 1)) (contDiff_id.pow (r + 1)) 0) =
      RJet.mk r (lineTriple (fun _ => 0) contDiff_const 0) := by
  rw [mk_lineTriple_eq_iff_isBigO]
  simp only [sub_zero]
  exact Asymptotics.isBigO_refl _ _

/-- The `r`-jets at `0` of `s ↦ s ^ r` and of the zero function differ, for every `r`: for
`r = 2`, the `2`-jet at `0` of the square is not that of `0`, although their `1`-jets agree. -/
theorem mk_pow_ne_mk_zero (r : ℕ) :
    RJet.mk r (lineTriple (fun s => s ^ r) (contDiff_id.pow r) 0) ≠
      RJet.mk r (lineTriple (fun _ => 0) contDiff_const 0) := by
  rw [Ne, mk_lineTriple_eq_iff_isBigO]
  simp only [sub_zero]
  intro hO
  obtain ⟨c, hc⟩ := hO.bound
  have h1 : ∀ᶠ s : ℝ in 𝓝[≠] 0, ‖s ^ r‖ ≤ c * ‖s ^ (r + 1)‖ := hc.filter_mono nhdsWithin_le_nhds
  have h2 : ∀ᶠ s : ℝ in 𝓝[≠] 0, c * ‖s‖ < 1 := by
    have hcont : Tendsto (fun s : ℝ => c * ‖s‖) (𝓝[≠] 0) (𝓝 (c * ‖(0 : ℝ)‖)) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    rw [norm_zero, mul_zero] at hcont
    exact hcont.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨s, ⟨hs1, hs2⟩, hs0⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
  have hpos : 0 < ‖s ^ r‖ := norm_pos_iff.2 (pow_ne_zero r hs0)
  have h3 : ‖s ^ (r + 1)‖ = ‖s ^ r‖ * ‖s‖ := by rw [pow_succ, norm_mul]
  rw [h3] at hs1
  nlinarith

/-- Adding a multiple of `(s - t) ^ (r + 1)` does not change the `r`-jet at `t`. -/
theorem mk_lineTriple_add_pow_mul (r : ℕ) (f h : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hh : ContDiff ℝ ∞ h) (t : ℝ) :
    RJet.mk r (lineTriple (fun s => f s + (s - t) ^ (r + 1) * h s)
        (hf.add (((contDiff_id.sub contDiff_const).pow (r + 1)).mul hh)) t) =
      RJet.mk r (lineTriple f hf t) := by
  rw [mk_lineTriple_eq_iff_isBigO]
  simp only [add_sub_cancel_left]
  have h1 : (fun s : ℝ => (s - t) ^ (r + 1) * h s) =O[𝓝 t] fun s => (s - t) ^ (r + 1) * 1 :=
    (Asymptotics.isBigO_refl _ _).mul (hh.continuous.continuousAt.isBigO_one ℝ)
  simpa only [mul_one] using h1

/-- The `1`-jets at `0` of `t ↦ t ^ 2` and of the zero function coincide: both vanish at `0` with
vanishing derivative. -/
theorem mk_one_sq_eq_mk_one_zero :
    RJet.mk 1 (lineTriple (fun t => t ^ 2) (contDiff_id.pow 2) 0) =
      RJet.mk 1 (lineTriple (fun _ => 0) contDiff_const 0) := by
  rw [mk_one_lineTriple_eq_iff]
  simp

/-- The `1`-jets at `0` of the identity and of the zero function differ: their derivatives at
`0` are `1` and `0`. -/
theorem mk_one_id_ne_mk_one_zero :
    RJet.mk 1 (⟨⊤, ⟨0, trivial⟩, fun u => (u : ℝ), contMDiff_subtype_val⟩ :
        JetTriple 𝓘(ℝ) ℝ 𝓘(ℝ) ℝ) ≠
      RJet.mk 1 ⟨⊤, ⟨0, trivial⟩, fun _ => 0, contMDiff_const⟩ := by
  change RJet.mk 1 (lineTriple (fun t => t) contDiff_id 0) ≠
    RJet.mk 1 (lineTriple (fun _ => 0) contDiff_const 0)
  rw [Ne, mk_one_lineTriple_eq_iff]
  rintro ⟨-, h⟩
  have h1 : deriv (fun t : ℝ => t) 0 = 1 := congrFun deriv_id'' 0
  rw [h1, deriv_const] at h
  exact one_ne_zero h

/-- The `0`-jets at `0` of the identity and of the zero function coincide: order zero only sees
the value. -/
theorem mk_zero_id_eq_mk_zero_zero :
    RJet.mk 0 (⟨⊤, ⟨0, trivial⟩, fun u => (u : ℝ), contMDiff_subtype_val⟩ :
        JetTriple 𝓘(ℝ) ℝ 𝓘(ℝ) ℝ) =
      RJet.mk 0 ⟨⊤, ⟨0, trivial⟩, fun _ => 0, contMDiff_const⟩ :=
  (mk_zero_eq_mk_zero_iff _ _).2 ⟨rfl, rfl⟩

/-- Jets at different points differ, whatever the maps and the order. -/
theorem mk_lineTriple_ne_of_ne (r : ℕ) (f g : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) {t t' : ℝ} (h : t ≠ t') :
    RJet.mk r (lineTriple f hf t) ≠ RJet.mk r (lineTriple g hg t') := fun h' =>
  h (congrArg basePoint h')

/-- Jets with different values differ: the constants `0` and `1` have different `r`-jets at every
point, for every `r`. -/
theorem mk_const_zero_ne_mk_const_one (r : ℕ) (t : ℝ) :
    RJet.mk r (lineTriple (fun _ => 0) contDiff_const t) ≠
      RJet.mk r (lineTriple (fun _ => 1) contDiff_const t) := fun h =>
  zero_ne_one ((mk_eq_mk_iff r _ _).1 h).2.1

/-- Every jet of functions of the line is the jet of a function smooth on the whole line: the
`1`-jets at `t`, with their value and derivative, are the points of the plane `ℝ × ℝ`. -/
theorem exists_eq_mk_lineTriple (r : ℕ) (j : RJet 𝓘(ℝ) ℝ 𝓘(ℝ) ℝ r) :
    ∃ (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (t : ℝ), j = RJet.mk r (lineTriple f hf t) := by
  obtain ⟨p, rfl⟩ := mk_surjective r j
  have hp : ∀ᶠ z in 𝓝 p.point, ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ p.extend z :=
    p.eventually_contMDiffAt_extend
  obtain ⟨ψ, hψ, hψp⟩ := exists_contDiff_eventuallyEq hp
  refine ⟨ψ, hψ, p.point, mk_eq_mk_of_eventuallyEq r rfl ?_⟩
  rw [lineTriple_extend]
  exact hψp.mono fun z hz => hz.symm

/-- Every pair of real numbers is the value and derivative at `t` of a smooth function: with
`mk_one_lineTriple_eq_iff`, the `1`-jets at `t` correspond to the pairs `(value, derivative)`. -/
theorem exists_lineTriple_value_deriv (t a b : ℝ) :
    ∃ (f : ℝ → ℝ) (_ : ContDiff ℝ ∞ f), f t = a ∧ deriv f t = b := by
  refine ⟨fun s => a + b * (s - t), contDiff_const.add (contDiff_const.mul
    (contDiff_id.sub contDiff_const)), by simp, ?_⟩
  have h : HasDerivAt (fun s : ℝ => a + b * (s - t)) (b * 1) t :=
    (((hasDerivAt_id t).sub_const t).const_mul b).const_add a
  rw [h.deriv, mul_one]

/-! ### The topology of the jet space -/

section Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I ∞ M] [IsManifold I' ∞ N]

/-- The jets of a smooth family of maps on an open set are continuous in parameter and point. -/
theorem continuous_mk_ofFamily (r : ℕ) {n : ℕ} {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) S] [IsManifold (𝓡 n) ∞ S] (U : Opens M)
    (F : C^∞⟮(𝓡 n).prod I, S × U; I', N⟯) :
    Continuous fun q => RJet.mk r (JetTriple.ofFamily U F q) :=
  continuous_def.2 fun _ hO => hO n S U F

/-- A map out of the jet space is continuous as soon as it is on the jets of every family. -/
theorem continuous_of_comp_ofFamily (r : ℕ) {Z : Type*} [TopologicalSpace Z]
    {φ : RJet I M I' N r → Z}
    (h : ∀ (n : ℕ) (S : Type) [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin n)) S]
      [IsManifold (𝓡 n) ∞ S] (U : Opens M) (F : C^∞⟮(𝓡 n).prod I, S × U; I', N⟯),
      Continuous fun q => φ (RJet.mk r (JetTriple.ofFamily U F q))) : Continuous φ :=
  continuous_def.2 fun O hO n S _ _ _ U F => (h n S U F).isOpen_preimage O hO

/-- The value of a jet. -/
def baseValue {r : ℕ} : RJet I M I' N r → N :=
  Quotient.lift JetTriple.value fun _ _ h => congrArg (fun d => d.2.1) h

/-- The projection of a jet to its point and value is continuous, as in the tower of the
source over `X × Y`. -/
theorem continuous_basePoint_baseValue (r : ℕ) :
    Continuous fun σ : RJet I M I' N r => (basePoint σ, baseValue σ) :=
  continuous_of_comp_ofFamily r fun _ _ _ _ _ _ F =>
    (continuous_subtype_val.comp continuous_snd).prodMk
      (F.contMDiff.continuous : Continuous F)

/-- The jets of one smooth map on an open set form a continuous section over it. -/
theorem continuous_mk_section (r : ℕ) (U : Opens M) (f : C^∞⟮I, U; I', N⟯) :
    Continuous fun u : U => RJet.mk r (⟨U, u, f, f.contMDiff⟩ : JetTriple I M I' N) :=
  (continuous_mk_ofFamily r (S := EuclideanSpace ℝ (Fin 0)) (n := 0) U
    ⟨fun q => f q.2, f.contMDiff.comp contMDiff_snd⟩).comp
    (continuous_const (y := (0 : EuclideanSpace ℝ (Fin 0))) |>.prodMk continuous_id)

end Topology

/-- On the line the jets of order `0` form the plane `ℝ × ℝ`, by point and value. -/
theorem isHomeomorph_line_zero :
    IsHomeomorph fun σ : RJet 𝓘(ℝ) ℝ 𝓘(ℝ) ℝ 0 => (basePoint σ, baseValue σ) := by
  let F : C^∞⟮(𝓡 1).prod 𝓘(ℝ), EuclideanSpace ℝ (Fin 1) × (⊤ : Opens ℝ); 𝓘(ℝ), ℝ⟯ :=
    ⟨fun q => q.1 0, (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.contMDiff.comp
      contMDiff_fst⟩
  let g : ℝ × ℝ → RJet 𝓘(ℝ) ℝ 𝓘(ℝ) ℝ 0 := fun p => RJet.mk 0
    (JetTriple.ofFamily ⊤ F ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 1 => ℝ).symm fun _ => p.2, ⟨p.1, trivial⟩))
  have hg : Continuous g := (continuous_mk_ofFamily 0 ⊤ F).comp
    (Continuous.prodMk (by fun_prop) (continuous_fst.subtype_mk _))
  have hright : ∀ p, (basePoint (g p), baseValue (g p)) = p := fun p => by
    refine Prod.ext rfl ?_
    change (((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 1 => ℝ).symm fun _ => p.2) (0 : Fin 1)) = p.2
    simp
  have hleft : ∀ σ, g (basePoint σ, baseValue σ) = σ := fun σ => by
    obtain ⟨p, rfl⟩ := mk_surjective 0 σ
    refine (mk_zero_eq_mk_zero_iff _ _).2 ⟨rfl, ?_⟩
    change (((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 1 => ℝ).symm fun _ => p.value) (0 : Fin 1)) = p.value
    simp
  exact (Homeomorph.mk ⟨fun σ => (basePoint σ, baseValue σ), g, hleft, hright⟩
    (continuous_basePoint_baseValue 0) hg).isHomeomorph

end RJetSanity

end
