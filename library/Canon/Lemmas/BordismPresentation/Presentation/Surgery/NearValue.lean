/-
The value of a Morse function with any critical values.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.BumpMoves
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.Chambers
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.CrossingValue

/-!
# The value near a Morse function

All small perturbations of a Morse function by bumps at its critical points which separate the
critical values have one value, whatever the bumps: changing the order of two values exchanges
two handles which do not meet.  This value is the value of the function when its critical values
are distinct, and it is constant in families.

## Main results

* `BordismPresentation.Surgery.Rules.exists_nearValue`: every Morse function has a near value.
* `BordismPresentation.Surgery.Rules.NearValue.unique`: only one.
* `BordismPresentation.Surgery.Rules.nearValue_iff_hasValue`: with distinct values, the value.
* `BordismPresentation.Surgery.Rules.eventually_nearValue_iff`: constancy in families.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter CategoryTheory BordismB

noncomputable section

namespace BordismPresentation.Surgery

universe v u

variable {L M : ClosedOrientedManifold 2} {W : BordismB L M} {f : W.carrier → ℝ} {a b : ℝ}
  {n : ℕ} {c : Fin n → W.carrier} {φ : Fin n → W.carrier → ℝ}

/-- Small perturbations separating given values exist. -/
theorem frequently_injective_add (v : Fin n → ℝ) :
    ∃ᶠ lam in 𝓝 (0 : Fin n → ℝ), Injective fun i => v i + lam i := by
  have ht : Tendsto (fun (e : ℝ) (i : Fin n) => e * ((i : ℕ) : ℝ)) (𝓝[>] 0) (𝓝 0) :=
    ((continuous_pi fun i => continuous_id.mul continuous_const).tendsto' 0 0
      (by ext i; simp)).mono_left nhdsWithin_le_nhds
  refine ht.frequently (Eventually.frequently ?_)
  have hall : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ i j : Fin n, i ≠ j →
      v i + e * ((i : ℕ) : ℝ) ≠ v j + e * ((j : ℕ) : ℝ) := by
    refine eventually_all.2 fun i => eventually_all.2 fun j =>
      eventually_imp_distrib_left.2 fun hij => ?_
    by_cases hv : v i = v j
    · filter_upwards [self_mem_nhdsWithin] with e (he : 0 < e) h
      rw [hv] at h
      exact hij (Fin.val_injective
        (Nat.cast_injective (mul_left_cancel₀ he.ne' (add_left_cancel h))))
    · refine ((?_ : ∀ᶠ e : ℝ in 𝓝 0, _)).filter_mono nhdsWithin_le_nhds
      exact (ContinuousAt.eventually_ne (by fun_prop) (g := fun e : ℝ =>
        v i + e * ((i : ℕ) : ℝ) - (v j + e * ((j : ℕ) : ℝ))) (y := (0 : ℝ))
        (by simpa [sub_eq_zero] using hv)).mono fun e he h => he (sub_eq_zero.2 h)
  exact hall.mono fun e he i j h => by_contra fun hij => he i j hij h

/-- Raising one of two equal values by a small amount separates them when all others are
distinct. -/
theorem eventually_injective_add_single {v : Fin n → ℝ} {i j : Fin n} (hij : i ≠ j)
    (h : ∀ k l, v k = v l → k = l ∨ k = i ∧ l = j ∨ k = j ∧ l = i) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), Injective fun k => v k + Pi.single i e k := by
  have hall : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ k, k ≠ i → v k ≠ v i + e :=
    eventually_all.2 fun k => eventually_imp_distrib_left.2 fun _ => by
      by_cases hk : v k = v i
      · filter_upwards [self_mem_nhdsWithin] with e (he : 0 < e) h
        linarith
      · exact ((ContinuousAt.eventually_ne (by fun_prop) (g := fun e : ℝ => v i + e)
          (y := v k) (by simpa using Ne.symm hk)).mono fun e he => he.symm).filter_mono
            nhdsWithin_le_nhds
  filter_upwards [hall] with e he k l hkl
  rcases eq_or_ne k i with rfl | hk <;> rcases eq_or_ne l k with rfl | hl
  all_goals first | rfl | skip
  · simp only [Pi.single_eq_same, Pi.single_eq_of_ne hl, add_zero] at hkl
    exact absurd hkl.symm (he l hl)
  rcases eq_or_ne l i with rfl | hl'
  · simp only [Pi.single_eq_same, Pi.single_eq_of_ne hk, add_zero] at hkl
    exact absurd hkl (he k hk)
  simp only [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hl', add_zero] at hkl
  exact (h k l hkl).elim id fun h' => h'.elim (fun h'' => absurd h''.1 hk) fun h'' =>
    absurd h''.2 hl'

namespace IsBumpSystem

/-- Small perturbations by a bump system have the same critical points, with shifted values. -/
theorem eventually_add (hB : IsBumpSystem W f c φ) (h : IsMorseFunctionOn W f a b) :
    ∀ᶠ lam in 𝓝 (0 : Fin n → ℝ), IsMorseFunctionOn W (fun x => f x + ∑ i, lam i * φ i x) a b ∧
      IsBumpSystem W (fun x => f x + ∑ i, lam i * φ i x) c φ ∧
      ∀ i, f (c i) + ∑ j, lam j * φ j (c i) = f (c i) + lam i := by
  have ht : Tendsto (fun lam : Fin n → ℝ => ((0 : Fin n → ℝ), lam)) (𝓝 0) (𝓝 0) :=
    (continuous_const.prodMk continuous_id).tendsto' 0 _ rfl
  filter_upwards [ht.eventually (hB.eventually_add_add hB h)] with lam hlam
  simpa using hlam

end IsBumpSystem

namespace Rules

variable {D : Type u} [Category.{v} D] {R : Rules D}

/-- Perturbations by a bump system have locally constant values where the critical values are
distinct. -/
theorem eventually_hasValue_iff_add (hB : IsBumpSystem W f c φ) (h : IsMorseFunctionOn W f a b)
    {lam : Fin n → ℝ} {w : R.obj L ⟶ R.obj M}
    (hw : R.HasValue W (fun x => f x + ∑ i, lam i * φ i x) a b w) :
    ∀ᶠ μ in 𝓝 lam, R.HasValue W (fun x => f x + ∑ i, μ i * φ i x) a b w := by
  obtain ⟨ε, hε, hcol⟩ := hB.exists_collar h
  exact HasValue.eventually (K := fun (μ : Fin n → ℝ) x => f x + ∑ i, μ i * φ i x) hw
    ((h.contMDiff.comp contMDiff_snd).add hB.contMDiff_sum)
    ⟨ε, hε, Eventually.of_forall hcol⟩

variable (R) in
/-- **One value near a Morse function.**  For one bump system all small perturbations with
distinct critical values have one value. -/
theorem exists_eventually_hasValue (h : IsMorseFunctionOn W f a b)
    (hB : IsBumpSystem W f c φ) :
    ∃ v, ∀ᶠ lam in 𝓝 (0 : Fin n → ℝ), Injective (fun i => f (c i) + lam i) →
      R.HasValue W (fun x => f x + ∑ i, lam i * φ i x) a b v := by
  classical
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hB.eventually_add h)
  set v : Fin n → ℝ := fun i => f (c i)
  let F : (Fin n → ℝ) → Set (R.obj L ⟶ R.obj M) :=
    fun lam => {w | R.HasValue W (fun x => f x + ∑ i, lam i * φ i x) a b w}
  have hex : ∀ lam ∈ Metric.ball (0 : Fin n → ℝ) r, Injective (v + lam) → ∃ w, w ∈ F lam := by
    intro lam hlam hinj
    obtain ⟨hm, hBl, hval⟩ := hball lam hlam
    refine R.exists_hasValue hm ?_
    rw [← hBl.range_eq]
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ e
    exact congrArg c (hinj (((hval i).symm.trans e).trans (hval j)))
  have hloc : ∀ lam ∈ Metric.ball (0 : Fin n → ℝ) r, Injective (v + lam) →
      ∀ᶠ μ in 𝓝 lam, F μ = F lam := by
    intro lam hlam hinj
    obtain ⟨w, hw⟩ := hex lam hlam hinj
    filter_upwards [eventually_hasValue_iff_add hB h hw] with μ hμ
    ext z
    exact ⟨fun hz => hz.unique hμ ▸ hw, fun hz => hz.unique hw ▸ hμ⟩
  have hswap : ∀ lam ∈ Metric.ball (0 : Fin n → ℝ) r, ∀ i j, i ≠ j →
      v i + lam i = v j + lam j →
      (∀ k l, v k + lam k = v l + lam l → k = l ∨ k = i ∧ l = j ∨ k = j ∧ l = i) →
      ∀ᶠ e in 𝓝[>] (0 : ℝ), F (lam + Pi.single i e) = F (lam + Pi.single j e) := by
    intro lam hlam i j hij heq hoth
    obtain ⟨h₀, hB₀, hval⟩ := hball lam hlam
    set g : W.carrier → ℝ := fun x => f x + ∑ k, lam k * φ k x
    have hg : ∀ k, g (c k) = v k + lam k := hval
    have hoth' : ∀ k l, g (c k) = g (c l) → k = l ∨ k = i ∧ l = j ∨ k = j ∧ l = i := fun k l e =>
      hoth k l ((hg k).symm.trans (e.trans (hg l)))
    have heq' : g (c i) = g (c j) := (hg i).trans (heq.trans (hg j).symm)
    obtain ⟨hai, hib⟩ :=
      h₀.apply_mem_Ioo_of_isCriticalPoint (hB₀.range_eq.le (mem_range_self i))
    obtain ⟨δ, ⟨hδk, hδa, hδb⟩, hδ⟩ : ∃ δ, ((∀ k, g (c k) ≠ g (c i) → δ < |g (c k) - g (c i)|) ∧
        δ < g (c i) - a ∧ δ < b - g (c i)) ∧ 0 < δ := by
      have h1 : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ k, g (c k) ≠ g (c i) → δ < |g (c k) - g (c i)| :=
        eventually_all.2 fun k => eventually_imp_distrib_left.2 fun hk =>
          Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds (abs_pos.2 (sub_ne_zero.2 hk)))
      exact ((h1.and ((Eventually.filter_mono nhdsWithin_le_nhds
        (Iio_mem_nhds (sub_pos.2 hai))).and (Eventually.filter_mono nhdsWithin_le_nhds
          (Iio_mem_nhds (sub_pos.2 hib))))).and self_mem_nhdsWithin).exists
    set α := g (c i) - δ
    set β := g (c i) + δ
    -- bumps inside the band
    obtain ⟨n', c', ψ', hψ', hV, -, hdis⟩ := h₀.exists_isBumpSystem
      (V := fun x => if g x = g (c i) then g ⁻¹' Ioo α β else univ) (fun x _ => by
        split_ifs with hx
        · exact (isOpen_Ioo.preimage h₀.contMDiff.continuous).mem_nhds
            ⟨by rw [hx]; exact sub_lt_self _ hδ, by rw [hx]; exact lt_add_of_pos_right _ hδ⟩
        · exact univ_mem)
    obtain ⟨π, hπ, hψ⟩ := hB₀.exists_equiv hψ'
    set ψ : Fin n → W.carrier → ℝ := fun k => ψ' (π k)
    have hsupp : ∀ k, g (c k) = g (c i) → tsupport (ψ k) ⊆ g ⁻¹' Ioo α β := fun k hk => by
      have := hV (π k)
      rw [hπ k, if_pos hk] at this
      exact this
    have hband : ∀ k, g (c k) ∈ Icc α β → k = i ∨ k = j := fun k hk => by
      by_cases hki : g (c k) = g (c i)
      · rcases hoth' k i hki with rfl | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
      · have h1 := hδk k hki
        exact absurd (abs_le.2 ⟨by linarith [hk.1], by linarith [hk.2]⟩) h1.not_ge
    have hsw : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ w, R.HasValue W (fun x => g x + e * ψ i x) a b w ↔
        R.HasValue W (fun x => g x + e * ψ j x) a b w := by
      have hs : ∀ {p q : Fin n}, p ≠ q → g (c p) = g (c i) → g (c q) = g (c i) →
          (∀ k l, g (c k) = g (c l) → k = l ∨ k = p ∧ l = q ∨ k = q ∧ l = p) →
          (∀ k, g (c k) ∈ Icc α β → k = p ∨ k = q) →
          ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ w, R.HasValue W (fun x => g x + e * ψ p x) a b w →
            R.HasValue W (fun x => g x + e * ψ q x) a b w := fun {p q} hpq hp hq hpat hb =>
        R.hasValue_swap h₀ hψ hpq (hp.trans hq.symm) (α := α) (β := β) (by linarith)
          (by linarith) (by linarith) (by linarith)
          (fun l hlp hlq hl => (hb l hl).elim hlp hlq) hpat (hdis (π.injective.ne hpq))
          (union_subset (hsupp p hp) (hsupp q hq))
      filter_upwards [hs hij rfl heq'.symm hoth' hband,
        hs hij.symm heq'.symm rfl (fun k l e => (hoth' k l e).imp_right Or.symm)
          fun k hk => (hband k hk).symm] with e h1 h2 w using ⟨h1 w, h2 w⟩
    -- back to the given bumps
    have hchange := R.eventually_hasValue_iff_bumps h₀ hB₀ hψ
    have hsingle : ∀ k, Tendsto (fun e : ℝ => Pi.single k e) (𝓝[>] 0) (𝓝 (0 : Fin n → ℝ)) :=
      fun k => ((continuous_pi fun l => by
          rcases eq_or_ne l k with rfl | hl
          · simp only [Pi.single_eq_same]; exact continuous_id
          · simp only [Pi.single_eq_of_ne hl]; exact continuous_const).tendsto' 0 0
        (Pi.single_zero k)).mono_left nhdsWithin_le_nhds
    have hoth'' : ∀ k l, g (c k) = g (c l) → k = l ∨ k = j ∧ l = i ∨ k = i ∧ l = j :=
      fun k l e => (hoth' k l e).imp_right Or.symm
    filter_upwards [hsw, (hsingle i).eventually hchange, (hsingle j).eventually hchange,
      eventually_injective_add_single hij hoth',
      eventually_injective_add_single hij.symm hoth''] with e hs hci hcj hii hjj
    have hfun : ∀ (k : Fin n) (χ : Fin n → W.carrier → ℝ),
        (fun x => g x + ∑ l, (Pi.single k e : Fin n → ℝ) l * χ l x) = fun x => g x + e * χ k x :=
        fun k χ =>
      funext fun x => by simp [Pi.single_apply, ite_mul]
    have hfun' : ∀ k : Fin n, (fun x => f x + ∑ l, (lam + Pi.single k e : Fin n → ℝ) l * φ l x) =
        fun x => g x + ∑ l, (Pi.single k e : Fin n → ℝ) l * φ l x := fun k => funext fun x => by
      simp only [g, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      ring
    ext w
    show R.HasValue W (fun x => f x + ∑ l, (lam + Pi.single i e : Fin n → ℝ) l * φ l x) a b w ↔
      R.HasValue W (fun x => f x + ∑ l, (lam + Pi.single j e : Fin n → ℝ) l * φ l x) a b w
    rw [hfun' i, hfun' j, hci hii w, hcj hjj w, hfun i ψ, hfun j ψ]
    exact hs w
  obtain ⟨lam₀, hlam₀, hinj₀⟩ :=
    ((frequently_injective_add v).and_eventually (Metric.ball_mem_nhds 0 hr)).exists.imp
      fun lam h => And.intro h.2 h.1
  obtain ⟨w, hw⟩ := hex lam₀ hlam₀ hinj₀
  refine ⟨w, ?_⟩
  filter_upwards [Metric.ball_mem_nhds 0 hr] with lam hlam hinj
  exact (apply_eq_of_swap hr hloc hswap hlam₀ hinj₀ hlam hinj).le hw

/-- The values near a function for one bump system are those for every one. -/
theorem nearValue_of_isBumpSystem (h : IsMorseFunctionOn W f a b) (hB : IsBumpSystem W f c φ)
    {v : R.obj L ⟶ R.obj M}
    (H : ∀ᶠ lam in 𝓝 (0 : Fin n → ℝ), Injective (fun i => f (c i) + lam i) →
      R.HasValue W (fun x => f x + ∑ i, lam i * φ i x) a b v) :
    R.NearValue W f a b v := by
  intro n' c' ψ' hψ'
  obtain ⟨π, hπ, hψ⟩ := hB.exists_equiv hψ'
  have ht : Tendsto (fun μ : Fin n' → ℝ => μ ∘ π) (𝓝 0) (𝓝 (0 : Fin n → ℝ)) :=
    (continuous_pi fun i => continuous_apply (π i)).tendsto' 0 0 rfl
  filter_upwards [ht.eventually H, ht.eventually (R.eventually_hasValue_iff_bumps h hB hψ)]
    with μ hμ hch hinj
  have hinj' : Injective fun i => f (c i) + (μ ∘ π) i := by
    intro i k e
    refine π.injective (hinj ?_)
    simp only [Function.comp_apply] at e
    show f (c' (π i)) + μ (π i) = f (c' (π k)) + μ (π k)
    rw [hπ, hπ]
    exact e
  have hsum : (fun x => f x + ∑ i, (μ ∘ π) i * ψ' (π i) x) =
      fun x => f x + ∑ i, μ i * ψ' i x :=
    funext fun x => congrArg (f x + ·) (π.sum_comp fun i => μ i * ψ' i x)
  have h1 := (hch hinj' v).1 (hμ hinj')
  rwa [hsum] at h1

variable (R) in
/-- **Every Morse function has a near value.** -/
theorem exists_nearValue (h : IsMorseFunctionOn W f a b) : ∃ v, R.NearValue W f a b v := by
  obtain ⟨n, c, φ, hB, -⟩ := h.exists_isBumpSystem (V := fun _ => univ) fun _ _ => univ_mem
  obtain ⟨v, hv⟩ := R.exists_eventually_hasValue h hB
  exact ⟨v, nearValue_of_isBumpSystem h hB hv⟩

/-- **A Morse function has one near value.** -/
theorem NearValue.unique (h : IsMorseFunctionOn W f a b) {v v' : R.obj L ⟶ R.obj M}
    (hv : R.NearValue W f a b v) (hv' : R.NearValue W f a b v') : v = v' := by
  obtain ⟨n, c, φ, hB, -⟩ := h.exists_isBumpSystem (V := fun _ => univ) fun _ _ => univ_mem
  obtain ⟨lam, hinj, h1, h2⟩ :=
    ((frequently_injective_add fun i => f (c i)).and_eventually ((hv hB).and (hv' hB))).exists
  exact (h1 hinj).unique (h2 hinj)

/-- With distinct critical values the near value is the value. -/
theorem nearValue_iff_hasValue (h : IsMorseFunctionOn W f a b)
    (hinj : InjOn f {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f x}) {v : R.obj L ⟶ R.obj M} :
    R.NearValue W f a b v ↔ R.HasValue W f a b v := by
  have key : ∀ {v}, R.NearValue W f a b v → R.HasValue W f a b v := fun hv => by
    obtain ⟨n, c, φ, hB, -⟩ := h.exists_isBumpSystem (V := fun _ => univ) fun _ _ => univ_mem
    have h0 := (hv hB).self_of_nhds fun i j e => hB.injective
      (hinj (hB.range_eq.le (mem_range_self i)) (hB.range_eq.le (mem_range_self j))
        (by simpa using e))
    simpa using h0
  refine ⟨key, fun hv => ?_⟩
  obtain ⟨w, hw⟩ := R.exists_nearValue h
  exact (key hw).unique hv ▸ hw

variable (R) in
/-- **Constancy in families.**  Nearby members of a smooth family adapted to common collars have
the same near value. -/
theorem eventually_nearValue_iff {K : ℝ → W.carrier → ℝ} {t : ℝ}
    (hK : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ (2 + 1))) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × W.carrier => K q.1 q.2)
    {ε : ℝ} (hε : 0 < ε)
    (hcol : ∀ e, (∀ p : EuclideanHalfSpace 1 × L.carrier, p.1.1 0 < ε →
        K e (W.inCollar p) = a + p.1.1 0) ∧
      ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
        K e (W.outCollar p) = b - p.1.1 0)
    (h : IsMorseFunctionOn W (K t) a b) :
    ∀ᶠ s in 𝓝 t, IsMorseFunctionOn W (K s) a b ∧
      ∀ v, R.NearValue W (K s) a b v ↔ R.NearValue W (K t) a b v := by
  obtain ⟨n, c₀, φ, hB, -⟩ := h.exists_isBumpSystem (V := fun _ => univ) fun _ _ => univ_mem
  obtain ⟨w, hw⟩ := R.exists_nearValue h
  obtain ⟨c, hc0, hcc, hev⟩ := hB.exists_family hK
    ⟨ε, hε, Eventually.of_forall hcol⟩ h
  obtain ⟨ε', hε', hφ⟩ := hB.collar
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hev.and
    ((continuous_snd.tendsto' (t, (0 : Fin n → ℝ)) 0 rfl).eventually (hw hB)))
  -- the moving values are close to those at `t`
  have hv : ∀ i, ∀ᶠ s in 𝓝 t, |K s (c s i) - K t (c t i)| < ρ / 3 ∧
      ContinuousAt (fun s => K s (c s i)) s := fun i => by
    have hci : ∀ᶠ s in 𝓝 t, ContinuousAt (fun s => K s (c s i)) s := by
      filter_upwards [hcc] with s hs
      exact ContinuousAt.comp (g := fun q : ℝ × W.carrier => K q.1 q.2)
        (f := fun s => (s, c s i)) hK.continuous.continuousAt
        (continuousAt_id.prodMk ((continuousAt_apply i _).comp hs))
    refine Eventually.and ?_ hci
    exact (Metric.tendsto_nhds.1 hci.self_of_nhds.tendsto (ρ / 3) (by positivity)).mono
      fun s hs => hs
  obtain ⟨τ, hτ, hτball⟩ := Metric.eventually_nhds_iff_ball.1
    ((eventually_all.2 hv).and (Metric.ball_mem_nhds t hρ))
  filter_upwards [Metric.ball_mem_nhds t hτ] with s hs
  have hsb : ∀ r ∈ uIcc t s, r ∈ Metric.ball t τ := fun r hr =>
    (convex_ball t τ).segment_subset (Metric.mem_ball_self hτ) hs (segment_eq_uIcc t s ▸ hr)
  have hmem : ∀ r ∈ uIcc t s, ∀ lam : Fin n → ℝ, ‖lam‖ < ρ →
      (r, lam) ∈ Metric.ball ((t, 0) : ℝ × (Fin n → ℝ)) ρ := fun r hr lam hl => by
    rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right]
    exact max_lt (hτball r (hsb r hr)).2 hl
  obtain ⟨⟨hms, hBs, -⟩, -⟩ := hball _ (hmem s right_mem_uIcc 0 (by rwa [norm_zero]))
  refine ⟨hms, ?_⟩
  suffices hsw : R.NearValue W (K s) a b w from
    fun v => ⟨fun hv' => hsw.unique hms hv' ▸ hw, fun hv' => hw.unique h hv' ▸ hsw⟩
  refine nearValue_of_isBumpSystem hms hBs ?_
  filter_upwards [Metric.ball_mem_nhds (0 : Fin n → ℝ) (show (0 : ℝ) < ρ / 3 by positivity)]
    with lam hlam hinj
  -- the curve with constant values
  let K' : ℝ × (Fin n → ℝ) → W.carrier → ℝ := fun q x => K q.1 x + ∑ i, q.2 i * φ i x
  let γ : ℝ → ℝ × (Fin n → ℝ) := fun u =>
    (t + u * (s - t), fun i => lam i + K s (c s i) - K (t + u * (s - t)) (c (t + u * (s - t)) i))
  have hr : ∀ u ∈ Icc (0 : ℝ) 1, t + u * (s - t) ∈ uIcc t s := fun u hu => by
    rw [← segment_eq_uIcc]
    exact ⟨1 - u, u, by linarith [hu.2], hu.1, by ring, by simp only [smul_eq_mul]; ring⟩
  have hγn : ∀ u ∈ Icc (0 : ℝ) 1, ‖(γ u).2‖ < ρ := fun u hu => by
    rw [pi_norm_lt_iff hρ]
    intro i
    have h1 := abs_lt.1 (((hτball _ hs).1 i).1)
    have h2 := abs_lt.1 (((hτball _ (hsb _ (hr u hu))).1 i).1)
    have h3 := abs_lt.1 ((Real.norm_eq_abs _).symm.trans_lt
      ((norm_le_pi_norm lam i).trans_lt (mem_ball_zero_iff.1 hlam)))
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  have hgood : ∀ u ∈ Icc (0 : ℝ) 1, γ u ∈ Metric.ball ((t, 0) : ℝ × (Fin n → ℝ)) ρ :=
    fun u hu => hmem _ (hr u hu) _ (hγn u hu)
  have hcurve := R.hasValue_iff_of_curve (K := K') (a := a) (b := b) (W := W)
    ((hK.comp ((contDiff_fst.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)).add
      (hB.contMDiff_sum.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)))
    (lt_min hε hε') (fun q => ⟨fun p hp => ?_, fun p hp => ?_⟩) (γ := γ) ?_
    (fun u hu => (hball _ (hgood u hu)).1.2.2.1) (fun u hu => ?_) w
  · have e0 : γ 0 = (t, fun i => lam i + K s (c s i) - K t (c t i)) := by simp [γ]
    have e1 : γ 1 = (s, lam) := by
      simp only [γ, one_mul, add_sub_cancel]
      exact Prod.ext rfl (funext fun i => by ring)
    have hwt := (hball _ (hgood 0 (left_mem_Icc.2 zero_le_one))).2
    rw [e0] at hwt
    have h0 : R.HasValue W (K' (γ 0)) a b w := by
      rw [e0]
      refine hwt ?_
      convert hinj using 1
      ext i
      simp only [hc0]
      ring
    have h1 := hcurve.1 h0
    rw [e1] at h1
    exact h1
  · simp only [K', fun i => (hφ i).1 p (hp.trans_le (min_le_right _ _)), mul_zero,
      Finset.sum_const_zero, add_zero]
    exact (hcol q.1).1 p (hp.trans_le (min_le_left _ _))
  · simp only [K', fun i => (hφ i).2 p (hp.trans_le (min_le_right _ _)), mul_zero,
      Finset.sum_const_zero, add_zero]
    exact (hcol q.1).2 p (hp.trans_le (min_le_left _ _))
  · intro u hu
    refine (ContinuousAt.prodMk (by fun_prop) (continuousAt_pi.2 fun i => ?_)).continuousWithinAt
    refine continuousAt_const.sub (ContinuousAt.comp (g := fun r => K r (c r i))
      (f := fun u : ℝ => t + u * (s - t)) ?_ (by fun_prop))
    exact ((hτball _ (hsb _ (hr u hu))).1 i).2
  · obtain ⟨-, -, -, hBu, hval⟩ := (hball _ (hgood u hu)).1
    rw [← hBu.range_eq]
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ e
    refine congrArg _ (hinj ?_)
    have e' := ((hval i).symm.trans e).trans (hval j)
    simp only [γ] at e'
    linarith

/-- Functions joined by a path of Morse functions have the same near values. -/
theorem nearValue_iff_of_path (R : Rules D) {K : ℝ → W.carrier → ℝ}
    (hK : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ (2 + 1))) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × W.carrier => K q.1 q.2)
    {ε : ℝ} (hε : 0 < ε)
    (hcol : ∀ e, (∀ p : EuclideanHalfSpace 1 × L.carrier, p.1.1 0 < ε →
        K e (W.inCollar p) = a + p.1.1 0) ∧
      ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
        K e (W.outCollar p) = b - p.1.1 0)
    (hm : ∀ t ∈ Icc (0 : ℝ) 1, IsMorseFunctionOn W (K t) a b) (v : R.obj L ⟶ R.obj M) :
    R.NearValue W (K 0) a b v ↔ R.NearValue W (K 1) a b v := by
  have hlc : IsLocallyConstant fun t : Icc (0 : ℝ) 1 => {w | R.NearValue W (K t) a b w} :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun t =>
      ((continuous_subtype_val.tendsto t).eventually
        (R.eventually_nearValue_iff hK hε hcol (hm t t.2))).mono fun s hs => Set.ext hs.2
  exact Set.ext_iff.1 (hlc.apply_eq_of_preconnectedSpace ⟨0, left_mem_Icc.2 zero_le_one⟩
    ⟨1, right_mem_Icc.2 zero_le_one⟩) v

end Rules

end BordismPresentation.Surgery
