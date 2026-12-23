/-
Half-cylinders, moved down, tend to the cylinder over their orbit.
-/
import Canon.Lemmas.EmbeddedContact.SheetedEnd.HalfCylinderEnd
import Canon.Lemmas.EmbeddedContact.SheetedEnd.SimpleEnd

/-!
# Ends that are moved down

The simple end of a curve at a nondegenerate closed orbit consists of holomorphic discs. If it is
moved down further and further, then these tend to discs of the cylinder over the orbit.

## Main result

* `EmbeddedContact.Ends.IsFibredChart.exists_tendsto_discs`
-/

open Complex Filter Topology Function Metric Set FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact.Ends.IsFibredChart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {C : Set M} {σ : ℤˣ}
  {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {Φ : ℝ × ℝ × ℂ → ℝ × M} {u : ℝ × ℝ → ℝ × ℝ × ℂ} {S : ℝ}

/-- Discs of a half-cylinder in the coordinates of the chart, moved by a constant height. -/
theorem isHolomorphicMap_halfCylinder_add (hΦ : IsFibredChart α X σ C K Φ)
    (hu : IsHalfCylinder K S u) {a : ℝ × ℝ}
    (ha : ∀ ζ ∈ ball (0 : ℂ) 1, S < a.1 + ζ.re ∧ ‖(u (a.1 + ζ.re, a.2 + ζ.im)).2.2‖ < 1) (c : ℝ) :
    IsHolomorphicMap X (ball 0 1) fun ζ => Φ (u (a.1 + ζ.re, a.2 + ζ.im) + (c, 0, 0)) := by
  obtain ⟨h1, h2⟩ := IsHalfCylinder.comp_holomorphic (d := 1) hΦ.toIsTubeStructure one_pos
    (by simpa only [Nat.cast_one, pulledBack_one] using hu) isOpen_ball
    (w := fun ζ => a.1 + a.2 * I + ζ) (differentiable_id.const_add _).differentiableOn
    (fun ζ hζ => by simpa using (ha ζ hζ).1) (f := fun ζ => u (a.1 + ζ.re, a.2 + ζ.im))
    fun ζ => by simp [stretch_apply]
  have h3 (r : ℝ × ℝ × ℂ) : (r + (c, 0, 0) : ℝ × ℝ × ℂ).2 = r.2 :=
    Prod.ext (add_zero r.2.1) (add_zero r.2.2)
  refine hΦ.isHolomorphicMap isOpen_ball (h1.add contDiffOn_const)
    (fun ζ hζ => by simpa using (ha ζ hζ).2) fun ζ hζ => ?_
  simp only [h3]
  simpa [fderiv_add_const] using h2 ζ hζ

/-- Discs of a half-cylinder in the coordinates of the chart. -/
theorem isHolomorphicMap_halfCylinder (hΦ : IsFibredChart α X σ C K Φ) (hu : IsHalfCylinder K S u)
    {a : ℝ × ℝ}
    (ha : ∀ ζ ∈ ball (0 : ℂ) 1, S < a.1 + ζ.re ∧ ‖(u (a.1 + ζ.re, a.2 + ζ.im)).2.2‖ < 1) :
    IsHolomorphicMap X (ball 0 1) fun ζ => Φ (u (a.1 + ζ.re, a.2 + ζ.im)) := by
  have h (r : ℝ × ℝ × ℂ) : r + (0, 0, 0) = r := add_zero r
  simpa only [h] using hΦ.isHolomorphicMap_halfCylinder_add hu ha 0

/-- **Half-cylinders**, moved down, tend to the cylinder over the orbit. -/
theorem exists_tendsto_discs (hΦ : IsFibredChart α X σ C K Φ) (hn : IsNondegenerateTube 1 K)
    (hu : IsHalfCylinder K S u) {Z : Set (ℝ × M)}
    (h1 : ∀ᶠ z in comap Prod.fst atTop, ‖(u z).2.2‖ < 1 ∧ Φ (u z) ∈ Z)
    (h2 : ∀ s, ∀ᶠ x : ℝ × ℝ in comap Prod.fst atTop, ∀ v : ℂ, ‖v‖ < 1 → Φ (x.1, x.2, v) ∈ Z →
      ∃ z : ℝ × ℝ, s < z.1 ∧ u z = (x.1, x.2, v))
    {t : ℕ → ℝ} (ht : Tendsto (fun n => ((σ : ℤ) : ℝ) * t n) atTop atTop) {p : ℝ × M}
    (hp : p.2 ∈ C) : ∃ (φ : ℕ → ℂ → ℝ × M) (φ' : ℂ → ℝ × M), φ' 0 = p ∧
      (∀ᶠ n in atTop, IsHolomorphicMap X (ball 0 1) (φ n)) ∧ IsHolomorphicMap X (ball 0 1) φ' ∧
      curveDeriv (planeMap ∅ φ') (0 : ℂ) 1 ≠ 0 ∧
      (∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun q : ℕ × ℂ => φ q.1 q.2) (atTop ×ˢ 𝓝 z) (𝓝 (φ' z))) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, ∀ᶠ q : ℕ × (ℝ × M) in atTop ×ˢ 𝓝 p,
        raise (t q.1) q.2 ∈ Z ↔ ∃ z ∈ ball (0 : ℂ) s, φ q.1 z = q.2) ∧
      ∀ s ∈ Ioo (0 : ℝ) 1, ∀ᶠ q in 𝓝 p, q ∈ univ ×ˢ C ↔ ∃ z ∈ ball (0 : ℂ) s, φ' z = q := by
  obtain ⟨γ, T, hγ, rfl, h3, h4⟩ := hΦ.exists_isReebOrbit
  obtain ⟨τ, hτ⟩ := hp
  have hσ : ((σ : ℤ) : ℝ) * (σ : ℤ) = 1 := by exact_mod_cast Int.units_coe_mul_self σ
  obtain ⟨b, hb⟩ : ∃ b, b = ((σ : ℤ) : ℝ) * T := ⟨_, rfl⟩
  have hb0 : b ≠ 0 := hb ▸ mul_ne_zero (left_ne_zero_of_mul_eq_one hσ) hγ.1.ne'
  simp only [← hb] at h3 h4
  have hraise (c : ℝ) (r : ℝ × ℝ × ℂ) : raise c (Φ r) = Φ (r + (c / b, 0, 0)) := by
    have h5 := h4 (c / b) r
    rw [mul_div_cancel₀ _ hb0] at h5
    exact h5.symm
  have hcancel {c d : ℝ} (h : d + c = 0) (r : ℝ × ℝ × ℂ) : raise c (raise d (Φ r)) = Φ r := by
    rw [hraise, hraise, add_assoc]
    exact congrArg Φ (by ext <;> simp [← add_div, h])
  have ht' : Tendsto (fun n => t n / b) atTop atTop := by
    refine (ht.atTop_div_const hγ.1).congr fun n => ?_
    rw [div_eq_div_iff hγ.1.ne' hb0, hb]
    linear_combination (t n * T) * hσ
  -- the half-cylinder tends to the cylinder
  have hK := hΦ.toIsTubeStructure
  have hn' : Injective (loopOperator hK.isSymmetricLoop) := by
    have h5 := hn 1 one_pos le_rfl
    simp only [Nat.cast_one, pulledBack_one] at h5
    exact h5 hK.isSymmetricLoop
  obtain ⟨δ, hδ, a₀, hD⟩ := hu.exists_hasDecay hK hn'
  have hD := hD.tendsto hδ
  set D : ℝ × ℝ → ℝ × ℝ × ℂ := fun z => u z - (z.1 + a₀, z.2, 0)
  let f (ζ : ℂ) : ℝ × ℝ × ℂ := (p.1 / b + ζ.re, τ / b + ζ.im, 0)
  let a (n : ℕ) (ζ : ℂ) : ℝ × ℝ := (t n / b + p.1 / b - a₀ + ζ.re, τ / b + ζ.im)
  have hf0 : Φ (f 0) = p := by
    refine (h3 _ _).trans (Prod.ext ?_ ?_)
    · simp [mul_div_cancel₀ _ hb0]
    · simp [mul_div_cancel₀ _ hb0, hτ]
  have ha (n : ℕ) (ζ : ℂ) : raise (-(t n)) (Φ (u (a n ζ))) = Φ (f ζ + D (a n ζ)) := by
    have h5 : b * (-(t n) / b) = -(t n) := mul_div_cancel₀ _ hb0
    rw [← h5, ← h4]
    refine congrArg Φ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · simp [D, f, a]
      ring
    · simp [D, f, a]
    · simp [D, f, a]
  have hau {P : ℝ × ℝ → Prop} (h : ∀ᶠ z in comap Prod.fst atTop, P z) :
      ∀ᶠ n in atTop, ∀ ζ ∈ ball (0 : ℂ) 1, P (a n ζ) := by
    obtain ⟨s, hs⟩ := eventually_atTop.1 (eventually_comap.1 h)
    filter_upwards [ht'.eventually_ge_atTop (s + 1 + a₀ - p.1 / b)] with n hn ζ hζ
    refine hs _ ?_ _ rfl
    have h5 := (abs_le.1 ((abs_re_le_norm ζ).trans (mem_ball_zero_iff.1 hζ).le)).1
    simp only [a]
    linarith
  have hA (z : ℂ) : Tendsto (fun q : ℕ × ℂ => a q.1 q.2) (atTop ×ˢ 𝓝 z) (comap Prod.fst atTop) := by
    refine tendsto_comap_iff.2 (((tendsto_atTop_add_const_right _ (p.1 / b - a₀) ht').comp
      tendsto_fst).atTop_add ((continuous_re.tendsto z).comp tendsto_snd) |>.congr fun q => ?_)
    simp only [Function.comp_apply, a]
    ring
  have hf (ζ : ℂ) : HasFDerivAt f (reCLM.prod (imCLM.prod (0 : ℂ →L[ℝ] ℂ))) ζ :=
    (reCLM.hasFDerivAt.const_add _).prodMk ((imCLM.hasFDerivAt.const_add _).prodMk
      (hasFDerivAt_const _ _))
  have hp0 : 𝓝 p = map Φ (𝓝 (f 0)) := by rw [hΦ.map_nhds_eq (by simp [f]), hf0]
  have hr {ε : ℝ} {r : ℝ × ℝ × ℂ} (h : r ∈ ball (f 0) ε) :
      |r.1 - p.1 / b| < ε ∧ |r.2.1 - τ / b| < ε ∧ ‖r.2.2‖ < ε := by
    simpa [f, Prod.dist_eq, Real.dist_eq] using h
  have hζ {s x y : ℝ} (hx : |x| < s / 2) (hy : |y| < s / 2) : (⟨x, y⟩ : ℂ) ∈ ball (0 : ℂ) s := by
    rw [mem_ball_zero_iff]
    exact (norm_le_abs_re_add_abs_im _).trans_lt (by simpa using add_lt_add hx hy)
  refine ⟨fun n ζ => raise (-(t n)) (Φ (u (a n ζ))), fun ζ => Φ (f ζ), hf0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hau ((eventually_lt_fst S).and h1)] with n h5
    simp only [hraise]
    exact hΦ.isHolomorphicMap_halfCylinder_add hu (a := (t n / b + p.1 / b - a₀, τ / b))
      (fun ζ hζ => ⟨(h5 ζ hζ).1, (h5 ζ hζ).2.1⟩) _
  · refine hΦ.isHolomorphicMap isOpen_ball ?_ (fun _ _ => by simp [f]) fun ζ _ => ?_
    · exact ((contDiff_const.add reCLM.contDiff).prodMk ((contDiff_const.add imCLM.contDiff).prodMk
        contDiff_const)).contDiffOn
    · rw [(hf ζ).fderiv]
      simpa [f] using (hK.apply_height _).symm
  · have h5 := hΦ.pairDeriv_comp (hf 0).differentiableAt 1
    rw [(hf 0).fderiv] at h5
    refine (congrArg (· ≠ 0) h5).mpr ((map_ne_zero_iff _ (hΦ.injective_chartDeriv _ ?_)).2 ?_)
    · simp [f]
    · simp
  · intro z _
    simp only [ha]
    refine (hΦ.contMDiff.continuous.tendsto _).comp ?_
    have h5 := (((hf z).continuousAt.tendsto).comp (tendsto_snd (f := atTop (α := ℕ)))).add
      (hD.comp (hA z))
    rwa [add_zero] at h5
  · intro s hs
    have h5 : ∀ᶠ z in comap Prod.fst atTop, ‖D z‖ < s / 4 := by
      simpa using hD.norm.eventually_lt_const (by simpa using hs.1 : ‖(0 : ℝ × ℝ × ℂ)‖ < s / 4)
    obtain ⟨S₁, hS₁⟩ := eventually_atTop.1 (eventually_comap.1 h5)
    have h6 : Tendsto (fun x : ℕ × (ℝ × ℝ × ℂ) => (x.2.1 + t x.1 / b, x.2.2.1))
        (atTop ×ˢ 𝓝 (f 0)) (comap Prod.fst atTop) :=
      tendsto_comap_iff.2 (((continuous_fst.tendsto (f 0)).comp tendsto_snd).add_atTop
        (ht'.comp tendsto_fst))
    rw [hp0, ← map_id (f := atTop (α := ℕ)), prod_map_map_eq, eventually_map]
    filter_upwards [h6.eventually (h2 S₁), tendsto_fst.eventually (hau h1),
      tendsto_snd.eventually (ball_mem_nhds (f 0) (by linarith [hs.1] : 0 < s / 4))] with x h6 h7 h8
    obtain ⟨n, r⟩ := x
    simp only [id_eq] at h6 h7 h8 ⊢
    have h9 : raise (t n) (Φ r) = Φ (r.1 + t n / b, r.2.1, r.2.2) := by
      have h9 := h4 (t n / b) r
      rw [mul_div_cancel₀ _ hb0] at h9
      exact h9.symm.trans (congrArg Φ (by ext <;> simp))
    refine ⟨fun h => ?_, ?_⟩
    · rw [h9] at h
      obtain ⟨h10, h11, h12⟩ := hr h8
      obtain ⟨z, hz, hz'⟩ := h6 r.2.2 (by linarith [hs.2]) h
      have h13 := norm_prod_le_iff.1 (hS₁ z.1 hz.le z rfl).le
      have h14 := norm_prod_le_iff.1 h13.2
      simp only [D, hz', Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs] at h13 h14
      refine ⟨⟨z.1 - (t n / b + p.1 / b - a₀), z.2 - τ / b⟩, hζ ?_ ?_, ?_⟩
      · rw [abs_lt] at h10 ⊢
        have h15 := abs_le.1 h13.1
        constructor <;> linarith
      · rw [abs_lt] at h11 ⊢
        have h15 := abs_le.1 h14.1
        constructor <;> linarith
      · have h15 : a n ⟨z.1 - (t n / b + p.1 / b - a₀), z.2 - τ / b⟩ = z := by
          ext <;> simp [a]
        rw [h15, hz', ← h9, hcancel (add_neg_cancel (t n))]
    · rintro ⟨ζ, hζ, h⟩
      rw [← h, hcancel (neg_add_cancel (t n))]
      exact (h7 ζ (ball_subset_ball hs.2.le hζ)).2
  · intro s hs
    rw [hp0, eventually_map]
    filter_upwards [ball_mem_nhds (f 0) (half_pos hs.1)] with r h5
    obtain ⟨h6, h7, h8⟩ := hr h5
    refine ⟨fun ⟨_, θ, hθ⟩ => ?_, ?_⟩
    · have h9 : r.2.2 = 0 := hΦ.eq_of_snd_eq (p' := (0, θ / b, 0)) (by linarith [hs.2]) (by simp)
        (by rw [h3, mul_div_cancel₀ _ hb0, hθ])
      exact ⟨⟨r.1 - p.1 / b, r.2.1 - τ / b⟩, hζ h6 h7, congrArg Φ (by ext <;> simp [f, h9])⟩
    · rintro ⟨ζ, -, h⟩
      rw [← h, h3]
      exact ⟨mem_univ _, mem_range_self _⟩

end EmbeddedContact.Ends.IsFibredChart
