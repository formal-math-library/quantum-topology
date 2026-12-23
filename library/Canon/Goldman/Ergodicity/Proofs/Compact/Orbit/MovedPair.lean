/-
Small twists separate the fixed spaces of a regular element and another element.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.Torus.Regular

/-!
# Small twists make pairs irreducible

Let `k` be regular, let `C` be any element and let `γ` be the one-parameter subgroup of a vector
`τ` whose centraliser is fixed by `h`.  If only central vectors are fixed by `k`, `C` and `h`
together, then for all small non-zero times `s` only central vectors are fixed by `k` and
`C * γ s`: the derivative at a common fixed vector `μ` is a bracket, which is orthogonal to the
abelian space fixed by `k`, so it is not in the range of `Ad C - 1` on that space unless `τ`
commutes with `μ`.

Applied twice, this shows that after small twists of a pair `(a, b)`, `(c, d)` one of whose
handles fixes only central vectors, only central vectors are fixed by `d` and by a product
`a * c` with any prescribed `a`; for the generators adapted to the curve `b⁻¹ * c * d * c⁻¹` this
is the condition on the second handle under which the value of the curve is a submersion.

## Main results

* `Goldman.CompactErgodicity.eventually_forall_fixed_mem_center`: the lemma.
* `Goldman.CompactErgodicity.exists_regular_fixed_vector`,
  `Goldman.CompactErgodicity.eventually_commute_imp_fixed`: the admissible vectors `τ`.
* `Goldman.CompactErgodicity.eventually_moved_right`,
  `Goldman.CompactErgodicity.eventually_moved_left`: the pair `a * c`, `d` of moved values.
-/

open Filter Function Module Set LieGroup LieGroup.ChartCalculus
open scoped Manifold ContDiff Topology

noncomputable section

namespace Goldman.CompactErgodicity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- A curve of operators whose derivative is injective on the kernel modulo the range is
injective at small non-zero times. -/
theorem eventually_injective_of_hasDerivAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {T : ℝ → V →ₗ[ℝ] E}
    (hT : ∀ v, Tendsto (fun t => T t v) (𝓝 0) (𝓝 (T 0 v))) (D : V →ₗ[ℝ] E)
    (hD : ∀ v, T 0 v = 0 → HasDerivAt (fun t => T t v) (D v) 0)
    (hinj : ∀ v w, T 0 v = 0 → T 0 w + D v = 0 → v = 0) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ v, T t v = 0 → v = 0 := by
  set K₀ := LinearMap.ker (T 0)
  obtain ⟨P, hP⟩ := Submodule.exists_isCompl K₀
  set p := K₀.projection P hP
  set q := P.projection K₀ hP.symm
  have hsum : ∀ v, p v + q v = v := Submodule.projection_add_projection_eq_self hP
  have hp : ∀ v, T 0 (p v) = 0 := fun v => (K₀.projectionOnto P hP v).2
  have hqP : ∀ v, q v ∈ P := fun v => (P.projectionOnto K₀ hP.symm v).2
  have hpp' : ∀ v, p (p v) = p v ∧ q (q v) = q v ∧ p (q v) = 0 ∧ q (p v) = 0 := fun v =>
    ⟨Submodule.projection_apply_left hP ⟨p v, Submodule.projection_apply_mem hP v⟩,
      Submodule.projection_apply_left hP.symm ⟨q v, hqP v⟩,
      (Submodule.projection_apply_eq_zero_iff hP).2 (hqP v),
      (Submodule.projection_apply_eq_zero_iff hP.symm).2 (Submodule.projection_apply_mem hP v)⟩
  let L : V →ₗ[ℝ] E := T 0 ∘ₗ q + D ∘ₗ p
  let S : ℝ → V →ₗ[ℝ] E := fun t => T t ∘ₗ q + t⁻¹ • (T t ∘ₗ p)
  have hS : ∀ v, Tendsto (fun t => S t v) (𝓝[≠] 0) (𝓝 (L v)) := fun v => by
    have h := ((hT (q v)).mono_left nhdsWithin_le_nhds).add (hD _ (hp v)).tendsto_slope_zero
    simpa [S, L, hp v] using h
  have hL : LinearMap.ker L = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun v hv => ?_
    have hp0 : p v = 0 := hinj _ (q v) (hp v) (by simpa [L] using hv)
    have hq0 : T 0 (q v) = 0 := by simpa [L, hp0] using hv
    have hq' : q v = 0 :=
      (Submodule.disjoint_def.1 hP.disjoint) _ (LinearMap.mem_ker.2 hq0) (hqP v)
    rw [← hsum v, hp0, hq', add_zero]
  filter_upwards [eventually_finrank_ker_le hS, self_mem_nhdsWithin] with t ht (ht0 : t ≠ 0) v hv
  have hker : LinearMap.ker (S t) = ⊥ := by
    rw [hL, finrank_bot] at ht
    exact Submodule.finrank_eq_zero.1 (Nat.le_zero.1 ht)
  obtain ⟨h1, h2, h3, h4⟩ := hpp' v
  have hqq : q (q v + t • p v) = q v := by simp [h2, h4]
  have hpp : p (q v + t • p v) = t • p v := by simp [h1, h3]
  have h : q v + t • p v = 0 := by
    refine (Submodule.eq_bot_iff _).1 hker _ (LinearMap.mem_ker.2 ?_)
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      hqq, hpp, map_smul, smul_smul, inv_mul_cancel₀ ht0, one_smul, ← map_add, add_comm (q v),
      hsum, hv]
  rw [h, map_zero] at hqq hpp
  rw [← hsum v, ← hqq, (smul_eq_zero.1 hpp.symm).resolve_left ht0, add_zero]

variable {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [T2Space G]
  [CompactSpace G] [LieGroup 𝓘(ℝ, E) ∞ G] (Bc : E →L[ℝ] E →L[ℝ] ℝ)
  (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
  (hsym : ∀ a b : E, Bc a b = Bc b a) (hpos : ∀ a : E, a ≠ 0 → 0 < Bc a a)

omit [T2Space G] [CompactSpace G] in
include hB hsym hpos in
/-- **Small twists separate fixed spaces.**  If only central vectors are fixed by `k`, `C` and
`h`, the centraliser of `τ` is fixed by `h` and `k` is regular, then only central vectors are
fixed by `k` and `C * γ s` for small non-zero `s`. -/
theorem eventually_forall_fixed_mem_center [ConnectedSpace G] {k C h : G}
    (hk : ∀ x y, chartAd 𝓘(ℝ, E) k x = x → chartAd 𝓘(ℝ, E) k y = y →
      structureForm 𝓘(ℝ, E) G x y = 0)
    {τ : E} (hτ : ∀ y, structureForm 𝓘(ℝ, E) G τ y = 0 → chartAd 𝓘(ℝ, E) h y = y)
    (hfix : ∀ μ, chartAd 𝓘(ℝ, E) k μ = μ → chartAd 𝓘(ℝ, E) C μ = μ →
      chartAd 𝓘(ℝ, E) h μ = μ → μ ∈ centerSubmodule 𝓘(ℝ, E) G)
    {γ : ℝ → G} (h0 : γ 0 = 1)
    (hd : ∀ w s, HasDerivAt (fun r => chartAd 𝓘(ℝ, E) (γ r) w)
      (-structureForm 𝓘(ℝ, E) G τ (chartAd 𝓘(ℝ, E) (γ s) w)) s) :
    ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ μ, chartAd 𝓘(ℝ, E) k μ = μ →
      chartAd 𝓘(ℝ, E) (C * γ s) μ = μ → μ ∈ centerSubmodule 𝓘(ℝ, E) G := by
  set Z := centerSubmodule 𝓘(ℝ, E) G
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl Z
  let A : Submodule ℝ E := LinearMap.ker ((chartAd 𝓘(ℝ, E) k).toLinearMap - LinearMap.id) ⊓ K
  have hA : ∀ {x}, x ∈ A ↔ chartAd 𝓘(ℝ, E) k x = x ∧ x ∈ K := fun {x} => by
    simp [A, sub_eq_zero]
  let T : ℝ → A →ₗ[ℝ] E := fun s =>
    ((chartAd 𝓘(ℝ, E) (C * γ s)).toLinearMap - LinearMap.id) ∘ₗ A.subtype
  let D : A →ₗ[ℝ] E := (-(chartAd 𝓘(ℝ, E) C ∘L structureForm 𝓘(ℝ, E) G τ)).toLinearMap ∘ₗ A.subtype
  have hcomp : ∀ (s : ℝ) (w : E), chartAd 𝓘(ℝ, E) (C * γ s) w =
      chartAd 𝓘(ℝ, E) C (chartAd 𝓘(ℝ, E) (γ s) w) := fun s w => by
    rw [chartAd_mul, ContinuousLinearMap.comp_apply]
  have hderiv : ∀ w, HasDerivAt (fun s => chartAd 𝓘(ℝ, E) (C * γ s) w - w)
      (-(chartAd 𝓘(ℝ, E) C (structureForm 𝓘(ℝ, E) G τ w))) 0 := fun w => by
    simpa [hcomp, h0, Function.comp_def] using
      (((chartAd 𝓘(ℝ, E) C).hasFDerivAt.comp_hasDerivAt 0 (hd w 0)).sub_const w)
  have key : ∀ v w : A, T 0 v = 0 → T 0 w + D v = 0 → v = 0 := fun v w hv hw => by
    obtain ⟨hkv, hvK⟩ := hA.1 v.2
    obtain ⟨hkw, -⟩ := hA.1 w.2
    set x : E := structureForm 𝓘(ℝ, E) G τ v
    have hCv : chartAd 𝓘(ℝ, E) C v = v := by simpa [T, hcomp, h0, sub_eq_zero] using hv
    have hw' : chartAd 𝓘(ℝ, E) C (w - x) = w := by
      simp only [T, D, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
        Submodule.coe_subtype, ContinuousLinearMap.coe_coe, neg_apply, h0, mul_one] at hw
      rw [map_sub, ← sub_eq_zero, ← hw]
      simp only [ContinuousLinearMap.comp_apply, x]
      abel
    -- the bracket is orthogonal to what `k` fixes
    have horth : Bc x w = 0 := by
      have h := structureForm_invariant 𝓘(ℝ, E) Bc hB (v : E) τ w
      rw [hk _ _ hkv hkw, map_zero, add_zero, structureForm_swap _ _ (v : E) τ, map_neg, neg_apply,
        neg_eq_zero] at h
      exact h
    have hx : x = 0 := by
      by_contra hne
      have h := hB C (w - x) (w - x)
      rw [hw'] at h
      have hx' := hpos x hne
      simp only [map_sub, sub_apply, hsym (w : E) x, horth] at h
      linarith
    exact Subtype.ext ((Submodule.disjoint_def.1 hK.disjoint) _ (hfix _ hkv hCv (hτ _ hx)) hvK)
  filter_upwards [eventually_injective_of_hasDerivAt (T := T)
    (fun v => (hderiv v).continuousAt.tendsto) D (fun v _ => hderiv v) key] with s hs μ hkμ hsμ
  obtain ⟨z, hz, x, hx, rfl⟩ := Submodule.mem_sup.1 (hK.sup_eq_top ▸ Submodule.mem_top (x := μ))
  have hzfix : ∀ g : G, chartAd 𝓘(ℝ, E) g z = z :=
    fun g => chartAd_apply_of_mem_centerSubmodule _ hz g
  rw [map_add, hzfix, add_right_inj] at hkμ hsμ
  have := congrArg Subtype.val
    (hs ⟨x, hA.2 ⟨hkμ, hx⟩⟩ (show chartAd 𝓘(ℝ, E) (C * γ s) x - x = 0 from sub_eq_zero.2 hsμ))
  simp only [Submodule.coe_zero] at this
  rwa [this, add_zero]

include hB hpos in
/-- A regular element fixes a vector whose centraliser it fixes. -/
theorem exists_regular_fixed_vector [ConnectedSpace G] {h : G}
    (hreg : ∀ x y, chartAd 𝓘(ℝ, E) h x = x → chartAd 𝓘(ℝ, E) h y = y →
      structureForm 𝓘(ℝ, E) G x y = 0) :
    ∃ τ, chartAd 𝓘(ℝ, E) h τ = τ ∧
      ∀ y, structureForm 𝓘(ℝ, E) G τ y = 0 → chartAd 𝓘(ℝ, E) h y = y := by
  let t := LinearMap.ker ((chartAd 𝓘(ℝ, E) h).toLinearMap - LinearMap.id)
  have ht : ∀ {x}, x ∈ t ↔ chartAd 𝓘(ℝ, E) h x = x := fun {x} => by simp [t, sub_eq_zero]
  obtain ⟨X, hX, hXt⟩ := exists_regular_vector Bc hB hpos (t := t)
    (fun x hx y hy => hreg x y (ht.1 hx) (ht.1 hy))
    fun y hy => ht.2 (chartAd_eq_self_of_commute_fixed Bc hB hpos fun x hx => hy x (ht.2 hx))
  exact ⟨X, ht.1 hX, fun y hy => ht.1 ((hXt y).1 hy)⟩

omit [T2Space G] [CompactSpace G] [LieGroup 𝓘(ℝ, E) ∞ G] in
/-- Those vectors are open among the vectors fixed by the element. -/
theorem eventually_commute_imp_fixed {h : G}
    (hreg : ∀ x y, chartAd 𝓘(ℝ, E) h x = x → chartAd 𝓘(ℝ, E) h y = y →
      structureForm 𝓘(ℝ, E) G x y = 0) {τ : E}
    (hτ : ∀ y, structureForm 𝓘(ℝ, E) G τ y = 0 → chartAd 𝓘(ℝ, E) h y = y) :
    ∀ᶠ v in 𝓝 τ, chartAd 𝓘(ℝ, E) h v = v →
      ∀ y, structureForm 𝓘(ℝ, E) G v y = 0 → chartAd 𝓘(ℝ, E) h y = y := by
  let t := LinearMap.ker ((chartAd 𝓘(ℝ, E) h).toLinearMap - LinearMap.id)
  have ht : ∀ {x}, x ∈ t ↔ chartAd 𝓘(ℝ, E) h x = x := fun {x} => by simp [t, sub_eq_zero]
  let β := structureForm 𝓘(ℝ, E) G
  have hle : LinearMap.ker (β τ).toLinearMap ≤ t := fun y hy => ht.2 (hτ y (by simpa [β] using hy))
  filter_upwards [eventually_finrank_ker_le (T := fun v : E => (β v).toLinearMap)
    (L := (β τ).toLinearMap)
    fun w => (show Continuous fun v : E => β v w by fun_prop).tendsto τ] with v hv hfix y hy
  have hsub : t ≤ LinearMap.ker (β v).toLinearMap := fun x hx => by
    simpa [β] using hreg v x hfix (ht.1 hx)
  refine ht.1 ?_
  rw [Submodule.eq_of_le_of_finrank_le hsub (hv.trans (Submodule.finrank_mono hle))]
  simpa [β] using hy

section Moved

variable [ConnectedSpace G] {a b c d : G}

omit [T2Space G] [CompactSpace G] in
include hB hsym hpos in
/-- **The first twist, on the second pair.**  If `b` is regular, `τ` is fixed by `c` with
centraliser fixed by `c` and `c`, `d` fix only central vectors, then moving `d` to `d * γ s`
leaves only central vectors fixed by `b` and `c * d * c⁻¹`. -/
theorem eventually_moved_right
    (hb : ∀ x y, chartAd 𝓘(ℝ, E) b x = x → chartAd 𝓘(ℝ, E) b y = y →
      structureForm 𝓘(ℝ, E) G x y = 0)
    {τ : E} (hτ : ∀ y, structureForm 𝓘(ℝ, E) G τ y = 0 → chartAd 𝓘(ℝ, E) c y = y)
    (hcd : ∀ μ, chartAd 𝓘(ℝ, E) c μ = μ → chartAd 𝓘(ℝ, E) d μ = μ →
      μ ∈ centerSubmodule 𝓘(ℝ, E) G)
    {γ : ℝ → G} (h0 : γ 0 = 1) (hγ : ∀ s, Commute c (γ s))
    (hd : ∀ w s, HasDerivAt (fun r => chartAd 𝓘(ℝ, E) (γ r) w)
      (-structureForm 𝓘(ℝ, E) G τ (chartAd 𝓘(ℝ, E) (γ s) w)) s) :
    ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ μ, chartAd 𝓘(ℝ, E) b μ = μ →
      chartAd 𝓘(ℝ, E) (c * (d * γ s) * c⁻¹) μ = μ → μ ∈ centerSubmodule 𝓘(ℝ, E) G := by
  refine (eventually_forall_fixed_mem_center Bc hB hsym hpos (C := c * d * c⁻¹) hb hτ
    (fun μ _ hq hc => hcd μ hc ?_) h0 hd).mono fun s hs μ hbμ hμ => hs μ hbμ ?_
  · have h := congrArg (chartAd 𝓘(ℝ, E) c⁻¹) hq
    have hc' : chartAd 𝓘(ℝ, E) c⁻¹ μ = μ := by
      conv_lhs => rw [← hc]
      simpa using chartAd_apply_inv 𝓘(ℝ, E) c⁻¹ μ
    rw [hc', ← ContinuousLinearMap.comp_apply, ← chartAd_mul,
      show c⁻¹ * (c * d * c⁻¹) = d * c⁻¹ by group, chartAd_mul, ContinuousLinearMap.comp_apply,
      hc'] at h
    exact h
  · rwa [show c * d * c⁻¹ * γ s = c * (d * γ s) * c⁻¹ by
      rw [mul_assoc _ c⁻¹, (hγ s).inv_left.eq]; group]

omit [T2Space G] [CompactSpace G] in
include hB hsym hpos in
/-- **The first twist, on the first pair.**  If `d` is regular, `τ` has centraliser fixed by `a`
and `a`, `b` fix only central vectors, then moving `b` to `b * γ s` leaves only central vectors
fixed by `b` and `c * d * c⁻¹`. -/
theorem eventually_moved_left
    (hd' : ∀ x y, chartAd 𝓘(ℝ, E) (c * d * c⁻¹) x = x → chartAd 𝓘(ℝ, E) (c * d * c⁻¹) y = y →
      structureForm 𝓘(ℝ, E) G x y = 0)
    {τ : E} (hτ : ∀ y, structureForm 𝓘(ℝ, E) G τ y = 0 → chartAd 𝓘(ℝ, E) a y = y)
    (hab : ∀ μ, chartAd 𝓘(ℝ, E) a μ = μ → chartAd 𝓘(ℝ, E) b μ = μ →
      μ ∈ centerSubmodule 𝓘(ℝ, E) G)
    {γ : ℝ → G} (h0 : γ 0 = 1)
    (hd : ∀ w s, HasDerivAt (fun r => chartAd 𝓘(ℝ, E) (γ r) w)
      (-structureForm 𝓘(ℝ, E) G τ (chartAd 𝓘(ℝ, E) (γ s) w)) s) :
    ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ μ, chartAd 𝓘(ℝ, E) (b * γ s) μ = μ →
      chartAd 𝓘(ℝ, E) (c * d * c⁻¹) μ = μ → μ ∈ centerSubmodule 𝓘(ℝ, E) G :=
  (eventually_forall_fixed_mem_center Bc hB hsym hpos hd' hτ
    (fun μ _ hb ha => hab μ ha hb) h0 hd).mono fun _ hs μ hbμ hμ => hs μ hμ hbμ

omit [T2Space G] [CompactSpace G] in
include hB hsym hpos in
/-- **The second twist.**  If `d` is regular, only central vectors are fixed by `b` and
`c * d * c⁻¹`, and `τ` has centraliser fixed by `b`, then moving `a` to `a * γ s` leaves only
central vectors fixed by `a * c` and `d`. -/
theorem eventually_moved_pair
    (hd' : ∀ x y, chartAd 𝓘(ℝ, E) d x = x → chartAd 𝓘(ℝ, E) d y = y →
      structureForm 𝓘(ℝ, E) G x y = 0)
    (hbq : ∀ μ, chartAd 𝓘(ℝ, E) b μ = μ → chartAd 𝓘(ℝ, E) (c * d * c⁻¹) μ = μ →
      μ ∈ centerSubmodule 𝓘(ℝ, E) G)
    {τ : E} (hτ : ∀ y, structureForm 𝓘(ℝ, E) G τ y = 0 → chartAd 𝓘(ℝ, E) b y = y)
    {γ : ℝ → G} (h0 : γ 0 = 1)
    (hd : ∀ w s, HasDerivAt (fun r => chartAd 𝓘(ℝ, E) (γ r) w)
      (-structureForm 𝓘(ℝ, E) G τ (chartAd 𝓘(ℝ, E) (γ s) w)) s) :
    ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ μ, chartAd 𝓘(ℝ, E) (a * γ s * c) μ = μ →
      chartAd 𝓘(ℝ, E) d μ = μ → μ ∈ centerSubmodule 𝓘(ℝ, E) G := by
  set Z := centerSubmodule 𝓘(ℝ, E) G
  have hcz : ∀ {μ : E}, chartAd 𝓘(ℝ, E) c μ ∈ Z → μ ∈ Z := fun {μ} h => by
    have h' := chartAd_apply_of_mem_centerSubmodule 𝓘(ℝ, E) h (c⁻¹ : G)
    rw [show chartAd 𝓘(ℝ, E) c⁻¹ (chartAd 𝓘(ℝ, E) c μ) = μ by
      simpa using chartAd_apply_inv 𝓘(ℝ, E) c⁻¹ μ] at h'
    exact h' ▸ h
  have hcd : ∀ {μ}, chartAd 𝓘(ℝ, E) d μ = μ →
      chartAd 𝓘(ℝ, E) (c * d * c⁻¹) (chartAd 𝓘(ℝ, E) c μ) = chartAd 𝓘(ℝ, E) c μ := fun {μ} h => by
    rw [← ContinuousLinearMap.comp_apply, ← chartAd_mul, inv_mul_cancel_right, chartAd_mul,
      ContinuousLinearMap.comp_apply, h]
  -- read at `c μ`, the vector is fixed by `c * d * c⁻¹` and by `c * a * γ s`
  refine (eventually_forall_fixed_mem_center Bc hB hsym hpos (k := c * d * c⁻¹) (C := c * a) ?_
    hτ (fun μ hq _ hb => hbq μ hb hq) h0 hd).mono fun s hs μ hμ hdμ => hcz (hs _ (hcd hdμ) ?_)
  · intro x y hx hy
    have hconj : ∀ z, chartAd 𝓘(ℝ, E) (c * d * c⁻¹) z = z →
        chartAd 𝓘(ℝ, E) d (chartAd 𝓘(ℝ, E) c⁻¹ z) = chartAd 𝓘(ℝ, E) c⁻¹ z := fun z hz => by
      conv_rhs => rw [← hz]
      rw [← ContinuousLinearMap.comp_apply, ← chartAd_mul, ← ContinuousLinearMap.comp_apply,
        ← chartAd_mul]
      group
    have h := hd' _ _ (hconj x hx) (hconj y hy)
    rw [← chartAd_structureForm] at h
    rw [← chartAd_apply_inv 𝓘(ℝ, E) c (structureForm 𝓘(ℝ, E) G x y), h, map_zero]
  · rw [← ContinuousLinearMap.comp_apply, ← chartAd_mul,
      show c * a * γ s * c = c * (a * γ s * c) by group, chartAd_mul,
      ContinuousLinearMap.comp_apply, hμ]

end Moved

end Goldman.CompactErgodicity
