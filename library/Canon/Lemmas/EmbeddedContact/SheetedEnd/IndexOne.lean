/-
Holomorphic curves of index one near their ends.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.Equality
import Canon.Lemmas.EmbeddedContact.Ends.LargestWrithe
import Canon.Lemmas.EmbeddedContact.Flat.TubeCriterion
import Canon.Lemmas.EmbeddedContact.Index.ReparametrisedEnds
import Canon.Lemmas.EmbeddedContact.Local.Image
import Canon.Lemmas.EmbeddedContact.SheetedEnd.EndStrands
import Canon.Lemmas.EmbeddedContact.SheetedEnd.PairWinding
import Canon.Lemmas.EmbeddedContact.SheetedEnd.TurnedChart

/-!
# Curves of index one near their ends

The component of a current of index one that is no cylinder reaches the bounds for the winding
numbers of its ends. So the values near a closed orbit turn round each other as often as any ends
can. If the current contains the cylinder over the orbit, too, then the indices of the covers of the
orbit determine how often the values turn round it.

## Main results

* `EmbeddedContact.HasECHIndex.exists_hasWinding_pairProduct`
* `EmbeddedContact.HasECHIndex.floor_add_ceil_sub_eq`
-/

open Filter Function Manifold3 Set Topology FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {X : M → ℝ × Space →L[ℝ] ℝ × Space}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {C : Set M} {σ : ℤˣ} {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {Φ : ℝ × ℝ × ℂ → ℝ × M}
  {s₀ s₀' θ : ℝ} {n n' : ℕ} {y : ℝ × ℝ → Fin n → ℂ} {y' : ℝ × ℝ → Fin n → ℝ × ℝ →L[ℝ] ℂ}
  {w : ℝ × ℝ → Fin n' → ℂ} {w' : ℝ × ℝ → Fin n' → ℝ × ℝ →L[ℝ] ℂ} {u : Parametrisation M}

omit [T2Space M] [CompactSpace M] in
/-- If a curve does not meet its small translates at large heights, then its values do not meet
those at heights a little below. -/
theorem Ends.IsFibredChart.eventually_ne_shift (hΦ : Ends.IsFibredChart α X σ C K Φ) {s₀ : ℝ}
    {y : ℝ × ℝ → Fin n → ℂ}
    (hyu : ∀ x : ℝ × ℝ, s₀ < x.1 → {z | ‖z‖ < 1 ∧ Φ (x.1, x.2, z) ∈ u.image} = range (y x)) {S : ℝ}
    (h : ∀ᶠ c in 𝓝[≠] (0 : ℝ), ∀ z ∈ u.interior, ∀ z' ∈ u.interior, S < |(u.map z).1| →
      u.map z ≠ (u.shift c).map z') :
    ∃ S', ∀ᶠ c in 𝓝[≠] (0 : ℝ), ∀ x : ℝ × ℝ, S' < x.1 → ∀ i j, y x i ≠ y (x.1 - c, x.2) j := by
  obtain ⟨γ, T, hγ, -, -, hr⟩ := hΦ.exists_isReebOrbit
  obtain ⟨T', hT', B, hB⟩ := hΦ.exists_abs_sub_le
  have hc0 : ((σ : ℤ) : ℝ) * T ≠ 0 := mul_ne_zero (by exact_mod_cast σ.ne_zero) hγ.1.ne'
  have h1 : Tendsto (fun c : ℝ => (σ : ℤ) * T * c) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨(Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun c hc => mul_ne_zero hc0 hc⟩
  refine ⟨max (s₀ + 1) ((S + B) / T'), ?_⟩
  filter_upwards [h1.eventually h, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 one_pos)]
    with c hc hc1 x hx i j hij
  have hc2 := (abs_lt.1 (by simpa using hc1 : |c| < 1)).2
  have h2 := max_lt_iff.1 hx
  obtain ⟨h3, z, hz, hzx⟩ := (hyu x (by linarith)).ge (mem_range_self i)
  obtain ⟨-, z', hz', hzx'⟩ := (hyu (x.1 - c, x.2) (by simp only; linarith)).ge (mem_range_self j)
  refine hc z hz z' hz' ?_ ?_
  · rw [hzx]
    have h4 := (abs_le.1 (hB x.1 x.2 _ h3)).1
    have h5 := (div_lt_iff₀ hT').1 h2.2
    have h6 : |((σ : ℤ) : ℝ)| = 1 := by exact_mod_cast Int.isUnit_iff_abs_eq.1 σ.isUnit
    have h7 := le_abs_self ((σ : ℤ) * (Φ (x.1, x.2, y x i)).1)
    rw [abs_mul, h6, one_mul] at h7
    linarith
  · have h4 := hr c (x.1 - c, x.2, y (x.1 - c, x.2) j)
    rw [← hzx', ← hij] at h4
    rw [hzx]
    refine Eq.trans (congrArg Φ ?_) h4
    simp

section IndexOne

variable (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (hreg : ∀ u : Parametrisation M, u.IsCurve α J → ¬ IsOrbitCylinder α u → ∀ n,
    HasCurveIndex α J u n → 1 ≤ n)
  {p m : Set M →₀ ℕ} {𝒞 : Set (ℝ × M) →₀ ℕ} (h𝒞 : HasECHIndex α J p m 𝒞 1)
  (hu : u.IsCurve α J) (hc : ¬ IsOrbitCylinder α u)
  (hu𝒞 : 𝒞 u.image ≠ 0)
include hα hn he hreg h𝒞 hu hc hu𝒞

/-- **The component of a current of index one** that is no cylinder is embedded. -/
theorem HasECHIndex.injOn : InjOn u.map u.interior := by
  obtain ⟨v, hv, -, -, -, hvi, -, h1⟩ := (h𝒞.nonneg_and_eq_one hα hn he hreg).2.2 rfl
  obtain h2 | ⟨C, hC, h2, -⟩ := h1 _ (Finsupp.mem_support_iff.2 hu𝒞)
  swap
  · exact (hc ⟨C, hC, h2⟩).elim
  obtain ⟨φ, hφ⟩ := exists_isReparametrisation hα h𝒞.1 hv hu h2.symm
  intro z hz z' hz' h3
  refine φ.symm.injective (hvi ((hφ.mem_interior_iff z).2 hz) ((hφ.mem_interior_iff z').2 hz') ?_)
  rw [← hφ.map_eq_symm hz, ← hφ.map_eq_symm hz', h3]

variable (hθ : Ends.HasRotation K θ)
include hθ

/-- **The values of a curve of index one** turn round each other as often as possible. -/
theorem HasECHIndex.exists_hasWinding_pairProduct
    (hΦ : Ends.IsFibredChart α (complexStructure α J) σ C K Φ)
    (hK : ∀ N, Ends.IsNondegenerateTube N K) (hy : Ends.IsSheeted K s₀ y y')
    (hyu : ∀ x : ℝ × ℝ, s₀ < x.1 → {z | ‖z‖ < 1 ∧ Φ (x.1, x.2, z) ∈ u.image} = range (y x)) :
    ∃ W : ℤ, (∀ᶠ s in atTop, Ends.HasWinding (fun t => Ends.pairProduct (y (s, t))) 1 W) ∧
      ∀ (l : ℕ) (b : Fin l → ℕ), (∀ i, 0 < b i) → ∑ i, b i = n → Ends.writheBound θ b ≤ W := by
  classical
  obtain ⟨γ, T, hγ, hC, -⟩ := hΦ.exists_isReebOrbit
  obtain ⟨ψ, hψ, hψα, hΨψ⟩ := hΦ.exists_contactField hα h𝒞.1
    (isCompact_of_mem_reebOrbits hα ⟨γ, T, hγ, hC⟩).isClosed
  let P : Finset u.Domain := {z ∈ u.punctures | ∃ a, u.IsEnd α z σ C a}
  have hP (z : u.Domain) : z ∈ P ↔ z ∈ u.punctures ∧ ∃ a, u.IsEnd α z σ C a := Finset.mem_filter
  choose! a ha using fun z hz => ((hP z).1 hz).2
  obtain ⟨g, s₁, w, S, hw, hS⟩ := hΦ.exists_strands hα hn h𝒞.1 hψ hψα hΨψ hu
    (h𝒞.injOn hα hn he hreg hu hc hu𝒞) hy hyu hP ha
  obtain ⟨S₀, hS₀⟩ := h𝒞.exists_forall_ne_shift hα hn he hreg hc hu𝒞
  obtain ⟨S₁, hS₁⟩ := hΦ.eventually_ne_shift hyu hS₀
  have hp (s t : ℝ) := (hy.map_add_one s t).1
  obtain ⟨k, hk, hW⟩ := Ends.exists_hasWinding_eq_sum_max (ι := P) (S := max S S₁)
    hΦ.toIsFibredTube.toIsTubeStructure hK hθ (fun z => (ha z z.2).1) (fun z => (hw z z.2).1)
    (fun z => (hw z z.2).2.1) hp (fun x hx => hS x ((le_max_left _ _).trans_lt hx))
    (hS₁.mono fun c h x hx => h x ((le_max_right _ _).trans_lt hx))
  refine ⟨_, hW, fun l b hb hbn => ?_⟩
  have hne (p q : (z : P) × Fin (a z)) (hpq : p ≠ q) : ¬ Ends.strand (g p.1) (a p.1) p.2
      =ᶠ[comap Prod.fst atTop] Ends.strand (g q.1) (a q.1) q.2 := fun h => by
    obtain ⟨s₂, hs₂⟩ := Ends.eventually_comap_fst.1 h
    obtain ⟨s, h1, h2⟩ := ((eventually_gt_atTop s₂).and (eventually_gt_atTop S)).exists
    obtain ⟨h3, τ, hτ⟩ := hS (s, 0) h2
    exact hpq (τ.injective (h3 ((hτ p).trans ((hs₂ (s, 0) h1).trans (hτ q).symm))))
  obtain ⟨W, hW', hWa⟩ := Ends.exists_hasWinding_pairProduct_le (ι := P)
    hΦ.toIsFibredTube.toIsTubeStructure hK hθ (fun z => (ha z z.2).1) (fun z => (hw z z.2).1)
    (fun z => (hw z z.2).2.1) hne hp ((eventually_gt_atTop S).mono fun s hs t => (hS (s, t) hs).2)
  obtain ⟨s, hs, hs'⟩ := (hW.and hW').exists
  rw [← hs.unique hs'] at hWa
  let k' (z : u.Domain) : ℤ := if h : z ∈ P then k ⟨z, h⟩ else 0
  have hk' (z : P) : k' z = k z := by simp [k']
  have h1 := h𝒞.sum_max_sub_eq hα hn he hreg hu hc hu𝒞 hψ hψα hP (w := k')
    (fun z hz => ⟨ha z hz, (hw z hz).2.2 _ (by simpa [k', hz] using hk ⟨z, hz⟩)⟩)
    fun j hj => hΦ.hasOrbitIndex hα hn h𝒞.1 hψ hψα hΨψ hθ hj
  have hσ (x : ℤ) : (σ : ℤ) * (σ * x) = x := by
    rw [← mul_assoc, Int.units_coe_mul_self, one_mul]
  simp only [← Finset.sum_coe_sort P, hk', ← Finset.mul_sum, mul_sub, hσ] at h1
  have h2 : ∑ z : P, a z = n := by
    obtain ⟨-, τ, -⟩ := hS (S + 1, 0) (lt_add_one S)
    simpa using Fintype.card_congr τ
  rw [h1] at hWa ⊢
  refine Int.le_trans
    (Ends.writheBound_le (fun z : P => (ha z z.2).1) hb (hbn.trans h2.symm) hWa) ?_
  rw [Ends.writheBound]
  convert Ends.sum_max_floor_le (fun z : P => a z) (fun z => (ha z z.2).1) θ

/-- **The values of a curve of index one** near a cylinder of its current. -/
theorem HasECHIndex.floor_add_ceil_sub_eq
    (hΦ : Ends.IsFibredChart α (complexStructure α J) 1 C K Φ) {k : ℕ} (hk : 0 < k)
    (hkC : k ≤ 𝒞 (univ ×ˢ C)) (hy : Ends.IsSheeted K s₀ y y')
    (hyu : ∀ x : ℝ × ℝ, s₀ < x.1 → {z | ‖z‖ < 1 ∧ Φ (x.1, x.2, z) ∈ u.image} = range (y x))
    (hw : Ends.IsSheeted (Ends.pulledBack (-1) K) s₀' w w')
    (hwu : ∀ x : ℝ × ℝ, s₀' < x.1 → {z | ‖z‖ < 1 ∧ Φ (-x.1, -x.2, z) ∈ u.image} = range (w x))
    {W W' : ℤ} (hW : ∀ᶠ s in atTop, Ends.HasWinding (fun t => ∏ i, y (s, t) i) 1 W)
    (hW' : ∀ᶠ s in atTop, Ends.HasWinding (fun t => ∏ i, w (s, t) i) 1 W') :
    ⌊(n + k : ℕ) * θ⌋ + ⌈(n + k : ℕ) * θ⌉ - 2 * W =
      ⌊(n' + k : ℕ) * θ⌋ + ⌈(n' + k : ℕ) * θ⌉ + 2 * W' := by
  classical
  obtain ⟨γ, T, hγ, hC, -⟩ := hΦ.exists_isReebOrbit
  obtain ⟨ψ, hψ, hψα, hΨψ⟩ := hΦ.exists_contactField hα h𝒞.1
    (isCompact_of_mem_reebOrbits hα ⟨γ, T, hγ, hC⟩).isClosed
  have hi := h𝒞.injOn hα hn he hreg hu hc hu𝒞
  let P (σ : ℤˣ) : Finset u.Domain := {z ∈ u.punctures | ∃ a, u.IsEnd α z σ C a}
  have hP (σ : ℤˣ) (z : u.Domain) : z ∈ P σ ↔ z ∈ u.punctures ∧ ∃ a, u.IsEnd α z σ C a :=
    Finset.mem_filter
  choose! a ha using fun (z : u.Domain) (h : ∃ a σ, u.IsEnd α z σ C a) => h
  replace ha (σ : ℤˣ) (z : u.Domain) (hz : z ∈ P σ) : u.IsEnd α z σ C (a z) := by
    obtain ⟨a', h1⟩ := ((hP σ z).1 hz).2
    obtain ⟨σ', h2⟩ := ha z ⟨a', σ, h1⟩
    exact (h2.unique h1).1 ▸ h2
  obtain ⟨k₁, h1, rfl, h2⟩ := hΦ.exists_sum_winding hα hn h𝒞.1 hψ hψα hΨψ hu hi hy hyu (hP 1) (ha 1)
    hθ hW
  have hΨψ' (b : ℝ) (hb : b = 0) (τ : ℝ) : ∃ a : ℝ,
      Ends.modelDeriv (fun q : ℝ × ℂ => (Φ (b, -q.1, q.2)).2) (τ, 0) (0, 1) =
        (show EuclideanSpace ℝ (Fin 3) from ψ (Φ (b, -τ, 0)).2) +
          a • reebVector α (Φ (b, -τ, 0)).2 := by
    subst hb
    have h3 : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ fun q : ℝ × ℂ => (Φ (0, q)).2 :=
      contMDiff_snd.comp (hΦ.contMDiff.comp (contDiff_prodMk_right (0 : ℝ)).contMDiff)
    have h4 := Flat.modelDeriv_comp (p := (τ, (0 : ℂ))) (h := fun q : ℝ × ℂ => (-q.1, q.2))
      (h3.mdifferentiableAt (by simp)) (hasFDerivAt_fst.neg.prodMk hasFDerivAt_snd) (0, 1)
    simpa [h4] using hΨψ (-τ)
  obtain ⟨k₂, h3, rfl, h4⟩ := hΦ.turn.1.exists_sum_winding hα hn h𝒞.1 hψ hψα (hΨψ' _ neg_zero) hu
    hi hw hwu (hP (-1)) (ha (-1)) (hΦ.turn.2.1 θ hθ) hW'
  let j (z : u.Domain) : ℤ := if z ∈ P 1 then k₁ z else k₂ z
  have hj1 (z : u.Domain) (hz : z ∈ P 1) : j z = k₁ z := if_pos hz
  have hj2 (z : u.Domain) (hz : z ∈ P (-1)) : j z = k₂ z := if_neg fun h =>
    absurd ((ha 1 z h).unique (ha (-1) z hz)).1 (by decide)
  have hj (σ : ℤˣ) (z : u.Domain) (hz : z ∈ P σ) : HasEndWinding α J ψ u z (j z) := by
    obtain rfl | rfl := Int.units_eq_one_or σ
    · exact (hj1 z hz).symm ▸ h1 z hz
    · exact (hj2 z hz).symm ▸ h3 z hz
  have h5 := h𝒞.sub_eq_add hα hn he hreg hu hc hu𝒞 hψ hψα hk hkC hP
    (fun σ z hz => ⟨ha σ z hz, hj σ z hz⟩) fun σ => hΦ.hasOrbitIndex hα hn h𝒞.1 hψ hψα hΨψ hθ
      (Nat.add_pos_right _ hk)
  rw [Finset.sum_congr rfl hj1, Finset.sum_congr rfl hj2, h2, h4] at h5
  simpa using h5

end IndexOne

end EmbeddedContact
