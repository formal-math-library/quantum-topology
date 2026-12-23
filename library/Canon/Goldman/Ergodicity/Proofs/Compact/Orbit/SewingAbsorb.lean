/-
The sewing curve is regular somewhere over almost all values.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.SingularSmall
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.HandleDifferential
import Canon.Goldman.Ergodicity.Proofs.Compact.SewingSpan

/-!
# Absorbing the singular sewing values

Let `u = a b a⁻¹`, `v = c d c⁻¹` be read on two neighbouring handles.  Where the vectors fixed by
both are central, the value of the curve `u v` moves in all directions on representations: a
covector killing its velocities is killed by a Lagrange vector that both fix.  So in a family over
a product `U × K` the parameters with singular value are small, and as small sets do not disconnect,
over a connected dense set of values of the second coordinate each such curve is regular somewhere.

## Main results

* `Goldman.CompactErgodicity.Orbit.surjective_rightLogDeriv_sewingValue`: the submersion.
* `Goldman.CompactErgodicity.Orbit.exists_regular_sewingValues`: the absorption.
-/

open Filter Function Module Set LieGroup LieGroup.ChartCalculus
open scoped Manifold ContDiff Topology commutatorElement

noncomputable section

namespace Goldman.CompactErgodicity.Orbit

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {π : Type*} [Group π] {g : ℕ} (e : π ≃* SurfaceGroup g)

omit [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] [ConnectedSpace G] in
/-- Velocities of two neighbouring handles whose linearised commutators cancel are the values of
a cocycle vanishing on the others. -/
theorem exists_cocycle_of_pair (ψ : π →* G) {i j : Fin g} (hij : (j : ℕ) = i + 1) (p q : E × E)
    (h : handleMap (chartAdRep 𝓘(ℝ, E)) (ψ (e.symm (surfaceA g i))) (ψ (e.symm (surfaceB g i))) p +
      chartAd 𝓘(ℝ, E) ⁅ψ (e.symm (surfaceA g i)), ψ (e.symm (surfaceB g i))⁆
        (handleMap (chartAdRep 𝓘(ℝ, E)) (ψ (e.symm (surfaceA g j))) (ψ (e.symm (surfaceB g j)))
          q) = 0) :
    ∃ u : π → E, (∀ x y, u (x * y) = u x + chartAd 𝓘(ℝ, E) (ψ x) (u y)) ∧
      u (e.symm (surfaceA g i)) = p.1 ∧ u (e.symm (surfaceB g i)) = p.2 ∧
      u (e.symm (surfaceA g j)) = q.1 ∧ u (e.symm (surfaceB g j)) = q.2 := by
  classical
  have hne : i ≠ j := fun h => by rw [h] at hij; omega
  set ρ := adjointSurfaceRep ψ e (E := E) with hρ
  set A := surfaceA g
  set B := surfaceB g
  let r : Fin g → E × E := Pi.single i p + Pi.single j q
  let F : Fin g → E := fun l => chartAd 𝓘(ℝ, E) (ψ (e.symm (commutatorPrefix A B l)))
    (handleMap (chartAdRep 𝓘(ℝ, E)) (ψ (e.symm (A l))) (ψ (e.symm (B l))) (r l))
  have hsum : relatorDifferential ρ A B (fun l => (r l).1, fun l => (r l).2) = ∑ l, F l := by
    simp only [relatorDifferential, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [F, handleMap, hρ, adjointSurfaceRep, chartAd_mul, map_commutatorElement]
  have hzero : ∑ l, F l = 0 := by
    rw [Fintype.sum_eq_add i j hne fun l hl => by simp [F, r, hl.1, hl.2]]
    have hp : commutatorPrefix A B j = commutatorPrefix A B i * ⁅A i, B i⁆ := by
      rw [hij, commutatorPrefix_succ]
    simp [F, r, hne, hne.symm, hp, chartAd_mul, map_commutatorElement, ← map_add, h]
  obtain ⟨u, hu, huv⟩ := exists_surfaceCocycle (ρ := ρ) _ (hsum.trans hzero)
  refine ⟨fun γ => u (e γ), fun x y => by simp [hu, hρ, adjointSurfaceRep], ?_⟩
  have hi := huv i
  have hj := huv j
  simp [r, hne, hne.symm] at hi hj
  simp [A, B, hi, hj]

variable (Bc : E →L[ℝ] E →L[ℝ] ℝ)
  (hB : ∀ (k : G) (x y : E), Bc (chartAd 𝓘(ℝ, E) k x) (chartAd 𝓘(ℝ, E) k y) = Bc x y)
  (hsym : ∀ x y : E, Bc x y = Bc y x) (hpos : ∀ x : E, x ≠ 0 → 0 < Bc x x)

omit [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] [ConnectedSpace G] in
include hB hsym hpos in
/-- The Lagrange relations of one handle: a covector `η` that a vector `z` matches on the velocities
of `a b a⁻¹` differs from it by a vector `f` that `a b a⁻¹` fixes, and `z = Ad (⁅a, b⁆ a⁻¹) f`. -/
theorem fixed_of_lagrange {a b : G} {η z : E}
    (h : ∀ α ε : E,
      Bc η (α - chartAd 𝓘(ℝ, E) (a * b * a⁻¹) α + chartAd 𝓘(ℝ, E) a ε) =
        Bc z (handleMap (chartAdRep 𝓘(ℝ, E)) a b (α, ε))) :
    chartAd 𝓘(ℝ, E) (a * b * a⁻¹) (z - η) = z - η ∧
      z = chartAd 𝓘(ℝ, E) (⁅a, b⁆ * a⁻¹) (z - η) := by
  have hAd : ∀ (k l : G) x, chartAd 𝓘(ℝ, E) (k * l) x =
      chartAd 𝓘(ℝ, E) k (chartAd 𝓘(ℝ, E) l x) := fun k l x => by rw [chartAd_mul]; rfl
  set u := a * b * a⁻¹
  set f := z - η with hf
  have hp : ∀ α, handleMap (chartAdRep 𝓘(ℝ, E)) a b (α, 0) = α - chartAd 𝓘(ℝ, E) u α :=
    fun α => by simp [handleMap, u, chartAd_mul, chartAdRep_apply]
  have hq : ∀ ε, handleMap (chartAdRep 𝓘(ℝ, E)) a b (0, ε) =
      chartAd 𝓘(ℝ, E) a ε - chartAd 𝓘(ℝ, E) ⁅a, b⁆ ε :=
    fun ε => by simp [handleMap, chartAdRep_apply]
  refine ⟨?_, ?_⟩
  · refine (sub_eq_zero.1 (by_contra fun hne => (hpos _ hne).ne' ?_)).symm
    have h1 := h f 0
    rw [hp, map_zero, add_zero] at h1
    have h2 : Bc f (f - chartAd 𝓘(ℝ, E) u f) = 0 := by
      rw [hf, map_sub (Bc) z η, sub_apply, ← hf, h1, sub_self]
    simp only [map_sub, sub_apply] at h2 ⊢
    linarith [hB u f f, hsym f (chartAd 𝓘(ℝ, E) u f)]
  · set w := chartAd 𝓘(ℝ, E) ⁅a, b⁆⁻¹ z - chartAd 𝓘(ℝ, E) a⁻¹ f with hw
    have h1 : ∀ ε, Bc w ε = 0 := fun ε => by
      have h2 := h 0 ε
      rw [hq, map_zero, sub_self, zero_add, map_sub] at h2
      rw [hw, map_sub, sub_apply, ← hB ⁅a, b⁆, chartAd_apply_inv, ← hB a _ ε, chartAd_apply_inv, hf,
        map_sub, sub_apply]
      linarith
    have hw0 : w = 0 := by_contra fun hne => (hpos _ hne).ne' (h1 w)
    rw [hw, sub_eq_zero] at hw0
    rw [hAd, ← hw0, chartAd_apply_inv]

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {ρ : P → (π →* G)}

omit [T2Space G] [CompactSpace G] in
include hB hsym hpos in
/-- **The submersion.**  Where all cocycles are velocities and the conjugates `a b a⁻¹`, `c d c⁻¹`
of two neighbouring handles fix only central vectors in common, their product moves in all
directions. -/
theorem surjective_rightLogDeriv_sewingValue {x : P}
    (hρ : ∀ γ, ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ (fun q => ρ q γ) x)
    (hvel : ∀ u : π → E, (∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (ρ x a) (u b)) →
      ∃ v, ∀ γ, rightLogDeriv 𝓘(ℝ, E) (fun q => ρ q γ) x v = u γ)
    {i j : Fin g} (hij : (j : ℕ) = i + 1)
    (hfix : ∀ η, chartAd 𝓘(ℝ, E) (genValues e (ρ x) (.inl i) * genValues e (ρ x) (.inr i) *
        (genValues e (ρ x) (.inl i))⁻¹) η = η →
      chartAd 𝓘(ℝ, E) (genValues e (ρ x) (.inl j) * genValues e (ρ x) (.inr j) *
        (genValues e (ρ x) (.inl j))⁻¹) η = η → η ∈ centerSubmodule 𝓘(ℝ, E) G) :
    Surjective (rightLogDeriv 𝓘(ℝ, E) (fun q =>
      genValues e (ρ q) (.inl i) * genValues e (ρ q) (.inr i) * (genValues e (ρ q) (.inl i))⁻¹ *
        (genValues e (ρ q) (.inl j) * genValues e (ρ q) (.inr j) *
          (genValues e (ρ q) (.inl j))⁻¹)) x) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have hAd : ∀ (k l : G) y, chartAd 𝓘(ℝ, E) (k * l) y =
      chartAd 𝓘(ℝ, E) k (chartAd 𝓘(ℝ, E) l y) := fun k l y => by rw [chartAd_mul]; rfl
  set a := genValues e (ρ x) (.inl i)
  set b := genValues e (ρ x) (.inr i)
  set c := genValues e (ρ x) (.inl j)
  set d := genValues e (ρ x) (.inr j)
  set V := rightLogDeriv 𝓘(ℝ, E) (fun q =>
    genValues e (ρ q) (.inl i) * genValues e (ρ q) (.inr i) * (genValues e (ρ q) (.inl i))⁻¹ *
      (genValues e (ρ q) (.inl j) * genValues e (ρ q) (.inr j) *
        (genValues e (ρ q) (.inl j))⁻¹)) x
  -- the constraint and the velocity of the product, as linear maps of the four velocities
  let H : (E × E) × (E × E) →ₗ[ℝ] E :=
    (handleMap (chartAdRep 𝓘(ℝ, E)) a b).coprod
      ((chartAd 𝓘(ℝ, E) ⁅a, b⁆).toLinearMap ∘ₗ handleMap (chartAdRep 𝓘(ℝ, E)) c d)
  let S : G → G → (E × E →ₗ[ℝ] E) := fun k l =>
    (LinearMap.id - (chartAd 𝓘(ℝ, E) (k * l * k⁻¹)).toLinearMap).coprod
      (chartAd 𝓘(ℝ, E) k).toLinearMap
  let W : (E × E) × (E × E) →ₗ[ℝ] E :=
    (S a b).coprod ((chartAd 𝓘(ℝ, E) (a * b * a⁻¹)).toLinearMap ∘ₗ S c d)
  have hW : ∀ r, H r = 0 → ∃ v, V v = W r := fun r hr => by
    obtain ⟨u, hu, h1, h2, h3, h4⟩ := exists_cocycle_of_pair e (ρ x) hij r.1 r.2
      (by simpa [H, a, b, c, d, genValues, surfaceA, surfaceB] using hr)
    obtain ⟨v, hv⟩ := hvel u hu
    refine ⟨v, ?_⟩
    simp only [V]
    rw [rightLogDeriv_mul 𝓘(ℝ, E)
        (x := fun q => genValues e (ρ q) (.inl i) * genValues e (ρ q) (.inr i) *
          (genValues e (ρ q) (.inl i))⁻¹)
        (y := fun q => genValues e (ρ q) (.inl j) * genValues e (ρ q) (.inr j) *
          (genValues e (ρ q) (.inl j))⁻¹)
        (((hρ _).mul (hρ _)).mul (hρ _).inv) (((hρ _).mul (hρ _)).mul (hρ _).inv),
      add_apply, ContinuousLinearMap.comp_apply,
      rightLogDeriv_conj (c := fun q => genValues e (ρ q) (.inl i))
        (e := fun q => genValues e (ρ q) (.inr i)) (hρ _) (hρ _),
      rightLogDeriv_conj (c := fun q => genValues e (ρ q) (.inl j))
        (e := fun q => genValues e (ρ q) (.inr j)) (hρ _) (hρ _)]
    simp only [surfaceA, surfaceB] at h1 h2 h3 h4
    simp [W, S, genValues, hv, h1, h2, h3, h4, a, b, c, d]
  -- vectors as covectors
  let Ψ₀ : E →ₗ[ℝ] Dual ℝ E := Bc.toLinearMap₁₂
  have hΨ : Surjective Ψ₀ := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).1 ((injective_iff_map_eq_zero _).2 fun y hy => ?_)
    exact by_contra fun hne => (hpos y hne).ne' (LinearMap.congr_fun hy y)
  refine LinearMap.range_eq_top.1 (by_contra fun hne => ?_)
  obtain ⟨F, hF, hle⟩ := Submodule.exists_le_ker_of_lt_top (LinearMap.range V.toLinearMap)
    (lt_top_iff_ne_top.2 hne)
  obtain ⟨η, rfl⟩ := hΨ F
  have hηV : ∀ v, Bc η (V v) = 0 := fun v => hle ⟨v, rfl⟩
  have hmem : (Ψ₀ η) ∘ₗ W ∈ LinearMap.range H.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro r hr
    obtain ⟨v, hv⟩ := hW r hr
    show Bc η (W r) = 0
    rw [← hv, hηV]
  obtain ⟨ψ, hψ⟩ := hmem
  obtain ⟨z, rfl⟩ := hΨ ψ
  have hL : ∀ r, Bc z (H r) = Bc η (W r) := fun r => LinearMap.congr_fun hψ r
  obtain ⟨hfu, hzu⟩ := fixed_of_lagrange Bc hB hsym hpos (a := a) (b := b) (η := η) (z := z)
    fun α ε => by simpa [H, W, S] using (hL ((α, ε), 0)).symm
  set u := a * b * a⁻¹
  set m := ⁅a, b⁆
  set f := z - η with hf
  obtain ⟨hfv, -⟩ := fixed_of_lagrange Bc hB hsym hpos (a := c) (b := d)
    (η := chartAd 𝓘(ℝ, E) u⁻¹ η) (z := chartAd 𝓘(ℝ, E) m⁻¹ z) fun α ε => by
    have h := hL (0, (α, ε))
    rw [← hB u, chartAd_apply_inv, ← hB m (chartAd 𝓘(ℝ, E) m⁻¹ z), chartAd_apply_inv]
    simpa [H, W, S, u, m] using h.symm
  -- the difference is the same for both handles
  have hf' : chartAd 𝓘(ℝ, E) m⁻¹ z - chartAd 𝓘(ℝ, E) u⁻¹ η = f := by
    have hu' : chartAd 𝓘(ℝ, E) u⁻¹ f = f := by
      conv_lhs => rw [← hfu, ← hAd, inv_mul_cancel, chartAd_one]
      rfl
    have h1 : chartAd 𝓘(ℝ, E) m⁻¹ z = chartAd 𝓘(ℝ, E) u⁻¹ z := by
      conv_lhs => rw [hzu, ← hAd, inv_mul_cancel_left]
      conv_rhs => rw [hzu, ← hAd, show u⁻¹ * (m * a⁻¹) = a⁻¹ * u⁻¹ by
        simp only [u, m, commutatorElement_def]; group, hAd, hu']
    rw [h1, ← map_sub, ← hf, hu']
  rw [hf'] at hfv
  have hfc := hfix f hfu hfv
  have hz : z = f := by
    rw [hzu]
    exact chartAd_apply_of_mem_centerSubmodule _ hfc _
  have hη : η = 0 := sub_eq_self.1 (hz.trans hf).symm
  exact hF (by rw [hη, map_zero])

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]

include hB hsym hpos in
/-- **Absorption.**  In a family over an open set of `U × K` let, at `(w₁, μ₀)`, all cocycles be
velocities and every two neighbouring conjugates `a b a⁻¹` fix only central vectors in common.
Near it, off a set `S` that leaves a convex neighbourhood of `μ₀` preconnected and dense, every
value of the second coordinate has, for each pair of neighbours, a parameter near `w₁` at which
the product of the two is regular. -/
theorem exists_regular_sewingValues {V : Set (U × K)} (hV : IsOpen V) {τ : U × K → (π →* G)}
    (hτ : ∀ y ∈ V, ∀ γ, ContMDiffAt 𝓘(ℝ, U × K) 𝓘(ℝ, E) ∞ (fun q => τ q γ) y) {w₁ : U} {μ₀ : K}
    (hmem : (w₁, μ₀) ∈ V)
    (hvel : ∀ u : π → E, (∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (τ (w₁, μ₀) a) (u b)) →
      ∃ v, ∀ γ, rightLogDeriv 𝓘(ℝ, E) (fun q => τ q γ) (w₁, μ₀) v = u γ)
    (hfix : ∀ i j : Fin g, (j : ℕ) = i + 1 → ∀ η,
      chartAd 𝓘(ℝ, E) (genValues e (τ (w₁, μ₀)) (.inl i) * genValues e (τ (w₁, μ₀)) (.inr i) *
        (genValues e (τ (w₁, μ₀)) (.inl i))⁻¹) η = η →
      chartAd 𝓘(ℝ, E) (genValues e (τ (w₁, μ₀)) (.inl j) * genValues e (τ (w₁, μ₀)) (.inr j) *
        (genValues e (τ (w₁, μ₀)) (.inl j))⁻¹) η = η → η ∈ centerSubmodule 𝓘(ℝ, E) G)
    {N₀ : Set U} (hN₀ : N₀ ∈ 𝓝 w₁) :
    ∃ N ∈ 𝓝 w₁, ∃ B S : Set K, N ⊆ N₀ ∧ IsOpen B ∧ Convex ℝ B ∧ μ₀ ∈ B ∧ N ×ˢ B ⊆ V ∧
      IsPreconnected (B \ S) ∧ B ⊆ closure (B \ S) ∧
      ∀ μ ∈ B \ S, ∀ i j : Fin g, (j : ℕ) = i + 1 → ∃ w ∈ N, ∀ x y,
        chartAd 𝓘(ℝ, E) (genValues e (τ (w, μ)) (.inl i) * genValues e (τ (w, μ)) (.inr i) *
          (genValues e (τ (w, μ)) (.inl i))⁻¹ * (genValues e (τ (w, μ)) (.inl j) *
            genValues e (τ (w, μ)) (.inr j) * (genValues e (τ (w, μ)) (.inl j))⁻¹)) x = x →
        chartAd 𝓘(ℝ, E) (genValues e (τ (w, μ)) (.inl i) * genValues e (τ (w, μ)) (.inr i) *
          (genValues e (τ (w, μ)) (.inl i))⁻¹ * (genValues e (τ (w, μ)) (.inl j) *
            genValues e (τ (w, μ)) (.inr j) * (genValues e (τ (w, μ)) (.inl j))⁻¹)) y = y →
        structureForm 𝓘(ℝ, E) G x y = 0 := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let Pair := {p : Fin g × Fin g // (p.2 : ℕ) = p.1 + 1}
  let y : Pair → U × K → G := fun p q =>
    genValues e (τ q) (.inl p.1.1) * genValues e (τ q) (.inr p.1.1) *
      (genValues e (τ q) (.inl p.1.1))⁻¹ * (genValues e (τ q) (.inl p.1.2) *
        genValues e (τ q) (.inr p.1.2) * (genValues e (τ q) (.inl p.1.2))⁻¹)
  have hy : ∀ p, ∀ q ∈ V, ContMDiffAt 𝓘(ℝ, U × K) 𝓘(ℝ, E) ∞ (y p) q := fun p q hq =>
    (((hτ q hq _).mul (hτ q hq _)).mul (hτ q hq _).inv).mul
      (((hτ q hq _).mul (hτ q hq _)).mul (hτ q hq _).inv)
  have hsurj : ∀ p : Pair, ∀ᶠ q in 𝓝 (w₁, μ₀), Surjective (rightLogDeriv 𝓘(ℝ, E) (y p) q) :=
    fun p => eventually_surjective_rightLogDeriv
      ((hV.eventually_mem hmem).mono fun q hq => hy p q hq)
      (surjective_rightLogDeriv_sewingValue e Bc hB hsym hpos (hτ _ hmem) hvel p.2
        (hfix _ _ p.2))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hV.eventually_mem hmem).and ((eventually_all.2 hsurj).and
      ((continuous_fst.tendsto (w₁, μ₀)).eventually hN₀)))
  rw [← ball_prod_same] at hball
  set N := Metric.ball w₁ r
  set B := Metric.ball μ₀ r
  let Sg := {k : G | ∃ x y, chartAd 𝓘(ℝ, E) k x = x ∧ chartAd 𝓘(ℝ, E) k y = y ∧
    structureForm 𝓘(ℝ, E) G x y ≠ 0}
  let S := {μ : K | ∃ p : Pair, ∀ w ∈ N, y p (w, μ) ∈ Sg}
  have hw₁ : w₁ ∈ N := Metric.mem_ball_self hr
  refine ⟨N, Metric.ball_mem_nhds _ hr, B, S,
    fun w hw => (hball (w, μ₀) ⟨hw, Metric.mem_ball_self hr⟩).2.2, Metric.isOpen_ball,
    convex_ball _ _, Metric.mem_ball_self hr, fun q hq => (hball q hq).1, ?_⟩
  refine and_assoc.1 ⟨?_, fun μ hμ i j hij => ?_⟩
  swap
  · have h : ¬ ∀ w ∈ N, y ⟨(i, j), hij⟩ (w, μ) ∈ Sg := fun h => hμ.2 ⟨⟨(i, j), hij⟩, h⟩
    push Not at h
    obtain ⟨w, hw, hws⟩ := h
    refine ⟨w, hw, fun x z hx hz => by_contra fun hne => hws ⟨x, z, hx, hz, hne⟩⟩
  rcases (B ∩ S).eq_empty_or_nonempty with h | ⟨μ, hμB, p, hp⟩
  · rw [show B \ S = B from sdiff_eq_left.2 (disjoint_iff_inter_eq_empty.2 h)]
    exact ⟨(convex_ball _ _).isPreconnected, subset_closure⟩
  obtain ⟨a, b, -, -, hab⟩ := hp w₁ hw₁
  have h3 : 3 ≤ finrank ℝ E := by
    simpa [finrank_top] using finrank_center_add_three_le Bc hB hpos (z := ⊤) (c := ⊥)
      (fun _ _ _ _ => trivial) bot_le (fun e he a _ => by rw [(Submodule.mem_bot ℝ).1 he, map_zero])
      (x := a) trivial (y := b) trivial hab
  have hX : finrank ℝ E ≤ finrank ℝ (U × K) :=
    LinearMap.finrank_le_finrank_of_surjective 
      (f := (rightLogDeriv 𝓘(ℝ, E) (y p) (w₁, μ₀)).toLinearMap)
      ((hball _ ⟨hw₁, Metric.mem_ball_self hr⟩).2.1 p)
  choose f D hfD hcov using fun p : Pair => exists_cover_singular_values Bc hB hpos
    (Metric.isOpen_ball.prod Metric.isOpen_ball : IsOpen (N ×ˢ B)) (φ := y p)
    (fun q hq => ((hy p q (hball q hq).1).of_le
      (WithTop.coe_le_coe.2 le_top)).contMDiffWithinAt)
    fun q hq => (hball q hq).2.1 p
  set T : Set (U × K) := univ ×ˢ S
  have hT : T ∩ N ×ˢ B ⊆ ⋃ k : Pair × ℕ, f k.1 k.2 '' D k.1 k.2 := by
    rintro ⟨w, μ⟩ ⟨⟨-, q, hq⟩, hw, hμ⟩
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hcov q ⟨⟨hw, hμ⟩, hq w hw⟩)
    exact mem_iUnion.2 ⟨(q, n), hn⟩
  have hconv : Convex ℝ (N ×ˢ B) := (convex_ball _ _).prod (convex_ball _ _)
  have hopen : IsOpen (N ×ˢ B) := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hproj : Prod.snd '' (N ×ˢ B \ T) = B \ S := by
    ext μ
    refine ⟨?_, fun hμ => ⟨(w₁, μ), ⟨⟨hw₁, hμ.1⟩, fun h => hμ.2 h.2⟩, rfl⟩⟩
    rintro ⟨q, ⟨hq, hqT⟩, rfl⟩
    exact ⟨hq.2, fun h => hqT ⟨trivial, h⟩⟩
  refine ⟨hproj ▸ (isPreconnected_convex_sdiff_of_subset_iUnion_image hconv hopen
    (P := EuclideanSpace ℝ (Fin (finrank ℝ (U × K) - 3)))
    (by rw [finrank_euclideanSpace_fin]; omega)
    (f := fun k : Pair × ℕ => f k.1 k.2) (D := fun k : Pair × ℕ => D k.1 k.2)
    (fun k => (hfD k.1 k.2).1) (fun k => (hfD k.1 k.2).2) hT).image _ continuous_snd.continuousOn,
    fun μ hμ => mem_closure_iff.2 fun O hO hμO => ?_⟩
  obtain ⟨q, hq, hqn⟩ := (Skein.dense_compl_iUnion_image_of_contDiffOn
    (fun k : Pair × ℕ => (hfD k.1 k.2).1)
    (fun k => (hfD k.1 k.2).2) (by rw [finrank_euclideanSpace_fin]; omega)).inter_open_nonempty
      (N ×ˢ (O ∩ B)) (Metric.isOpen_ball.prod (hO.inter Metric.isOpen_ball))
      ⟨(w₁, μ), hw₁, hμO, hμ⟩
  exact ⟨q.2, hq.2.1, hq.2.2, fun h => hqn (hT ⟨⟨trivial, h⟩, hq.1, hq.2.2⟩)⟩

end Goldman.CompactErgodicity.Orbit
