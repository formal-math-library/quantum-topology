import Canon.Lemmas.Bordism.Higher.EmbeddingImage
import Canon.Lemmas.Bordism.Higher.PBordSimplex
import Canon.Lemmas.Bordism.Higher.SimplexTangent
import Canon.Lemmas.Bordism.Higher.StrBox
import Canon.Lemmas.Bordism.Higher.Tangent
import Canon.Lemmas.Bordism.Higher.TangentSpace
import Canon.Bordism.Higher.Stable

/-!
# Sums of families of bordisms over one simplex

Let a family of bordisms with `d` times and a family with `n = k + d` times be given over the same
extended simplex, the second at the time `1/2` of the first `k` directions and invariant under
translations in the others.  In disjoint coordinates the sums of their points over each parameter,
with the times of the first family after `k` times `1/2`, form a family: the fibre product over
the simplex of the first family with the slices of the second.

## Main results

* `CobordismSingularities.exists_placement`: the linear embedding in disjoint coordinates.
* `CobordismSingularities.exists_pBordSimplex_fibreSum`: the family of the sums, with its
  vertical tangent spaces.
* `CobordismSingularities.extendZero_update_neg_sum`: the sums under a change of sign in a
  coordinate, with which symmetries of either family pass to the sums.
-/

open Function Set Filter Topology HigherBord
open scoped ContDiff

namespace CobordismSingularities

/-- Two vectors and a number are placed linearly and injectively in `ℝ^(N+1)`: the vectors in
disjoint coordinates below `N`, the number in the last one. -/
theorem exists_placement {r₁ r₂ N : ℕ} {ι L : ℕ → ℕ} (hι : Injective ι) (hL : Injective L)
    (hd : Disjoint (range ι) (range L)) (hN : ∀ q < r₁, ι q < N) (hN' : ∀ q < r₂, L q < N) :
    ∃ A : (Fin r₁ → ℝ) × (Fin r₂ → ℝ) × ℝ →L[ℝ] (Fin (N + 1) → ℝ), Injective A ∧
      ∀ u v, extendZero (N + 1) (A (u, v, 0)) =
        extend ι (extendZero r₁ u) 0 + extend L (extendZero r₂ v) 0 := by
  classical
  have hadd : ∀ {r : ℕ} (u v : Fin r → ℝ) (q : ℕ),
      extendZero r (u + v) q = extendZero r u q + extendZero r v q := fun u v q ↦ by
    simp only [extendZero]; split <;> simp
  have hsmul : ∀ {r : ℕ} (c : ℝ) (u : Fin r → ℝ) (q : ℕ),
      extendZero r (c • u) q = c * extendZero r u q := fun c u q ↦ by
    simp only [extendZero]; split <;> simp
  have eadd : ∀ {g : ℕ → ℕ} (_ : Injective g) {r : ℕ} (u v : Fin r → ℝ) (i : ℕ),
      extend g (extendZero r (u + v)) 0 i =
        extend g (extendZero r u) 0 i + extend g (extendZero r v) 0 i := fun {g} hg r u v i ↦ by
    by_cases h : ∃ q, g q = i
    · obtain ⟨q, rfl⟩ := h
      simp only [hg.extend_apply, hadd]
    · simp [extend_apply' _ _ _ h]
  have esmul : ∀ {g : ℕ → ℕ} (_ : Injective g) {r : ℕ} (c : ℝ) (u : Fin r → ℝ) (i : ℕ),
      extend g (extendZero r (c • u)) 0 i = c * extend g (extendZero r u) 0 i :=
    fun {g} hg r c u i ↦ by
    by_cases h : ∃ q, g q = i
    · obtain ⟨q, rfl⟩ := h
      simp only [hg.extend_apply, hsmul]
    · simp [extend_apply' _ _ _ h]
  have ebd : ∀ {g : ℕ → ℕ} (_ : Injective g) {r : ℕ} (_ : ∀ q < r, g q < N) (u : Fin r → ℝ)
      (i : ℕ), N ≤ i → extend g (extendZero r u) 0 i = 0 := fun {g} hg r hr u i hi ↦ by
    by_cases h : ∃ q, g q = i
    · obtain ⟨q, rfl⟩ := h
      rw [hg.extend_apply, extendZero, dif_neg fun hq ↦ absurd (hr q hq) (by omega)]
    · simp [extend_apply' _ _ _ h]
  let Al : (Fin r₁ → ℝ) × (Fin r₂ → ℝ) × ℝ →ₗ[ℝ] (Fin (N + 1) → ℝ) :=
    { toFun := fun p i ↦ extend ι (extendZero r₁ p.1) 0 (i : ℕ) +
        extend L (extendZero r₂ p.2.1) 0 (i : ℕ) + if i = Fin.last N then p.2.2 else 0
      map_add' := fun p p' ↦ funext fun i ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, eadd hι, eadd hL]
        split <;> ring
      map_smul' := fun c p ↦ funext fun i ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          esmul hι, esmul hL]
        split <;> ring }
  refine ⟨Al.toContinuousLinearMap, ?_, fun u v ↦ funext fun i ↦ ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro p hp
    have hp' : ∀ i : Fin (N + 1), extend ι (extendZero r₁ p.1) 0 (i : ℕ) +
        extend L (extendZero r₂ p.2.1) 0 (i : ℕ) + (if i = Fin.last N then p.2.2 else 0) = 0 :=
      fun i ↦ congrFun hp i
    have hlast : p.2.2 = 0 := by
      simpa [ebd hι hN, ebd hL hN'] using hp' (Fin.last N)
    refine Prod.ext (funext fun q ↦ ?_) (Prod.ext (funext fun q ↦ ?_) hlast)
    · have h := hp' ⟨ι q, Nat.lt_succ_of_lt (hN q q.2)⟩
      simpa [hι.extend_apply, extendZero, hlast,
        extend_apply' _ _ _ (fun ⟨q', h'⟩ ↦ Set.disjoint_left.1 hd ⟨q, rfl⟩ ⟨q', h'⟩)] using h
    · have h := hp' ⟨L q, Nat.lt_succ_of_lt (hN' q q.2)⟩
      simpa [hL.extend_apply, extendZero, hlast,
        extend_apply' _ _ _ (fun ⟨q', h'⟩ ↦ Set.disjoint_left.1 hd ⟨q', h'⟩ ⟨q, rfl⟩)] using h
  · by_cases hi : i < N + 1
    · show extendZero (N + 1) (Al (u, v, 0)) i = _
      simp [extendZero, hi, Al]
    · simp [extendZero, hi, ebd hι hN _ i (by omega), ebd hL hN' _ i (by omega)]

/-- Changing the sign of a selected coordinate of a sum changes it in that summand; with the
summands exchanged, the same holds for the other one. -/
theorem extendZero_update_neg_sum {r r' N : ℕ} {ι L : ℕ → ℕ} (hι : Injective ι)
    (hd : Disjoint (range ι) (range L)) {u : Fin r → ℝ} {v : Fin r' → ℝ} {x : Fin N → ℝ}
    (hx : extendZero N x = extend ι (extendZero r u) 0 + extend L (extendZero r' v) 0)
    (q : Fin r) (p : Fin N) (hp : ι q = p) :
    extendZero N (update x p (-(x p))) =
      extend ι (extendZero r (update u q (-(u q)))) 0 + extend L (extendZero r' v) 0 := by
  funext i
  by_cases hi : i = (p : ℕ)
  · subst hi
    have h := congrFun hx (p : ℕ)
    simp only [extendZero, Fin.is_lt, dif_pos, Pi.add_apply, ← hp, hι.extend_apply,
      extend_apply' _ _ _ (fun ⟨q', h'⟩ ↦ Set.disjoint_left.1 hd ⟨q, rfl⟩ ⟨q', h'⟩),
      Pi.zero_apply, add_zero] at h ⊢
    rw [dif_pos (by rw [hp]; exact p.2)] at h
    simpa [hp] using h
  · have h := congrFun hx i
    have h1 : extendZero N (update x p (-(x p))) i = extendZero N x i := by
      simp only [extendZero]
      split
      · rw [update_of_ne]
        exact fun h' ↦ hi (congrArg Fin.val h')
      · rfl
    rw [h1, h, Pi.add_apply, Pi.add_apply]
    congr 1
    by_cases hs : ∃ q', ι q' = i
    · obtain ⟨q', rfl⟩ := hs
      simp only [hι.extend_apply, extendZero]
      split
      · rw [update_of_ne]
        exact fun h' ↦ hi ((congrArg ι (congrArg Fin.val h')).trans hp)
      · rfl
    · simp [extend_apply' _ _ _ hs]

section

variable {r₁ r₂ N d n e f m l k : ℕ} {K₁ : Fin d → ℕ} {K₂ K : Fin n → ℕ}

/-- **The sum of two families over one simplex.**  Let `σ` be a family of dimension `e` with `d`
times and `τ` one of dimension `f` with `n = k + d` times, over the same extended simplex, with
`τ` at the time `1/2` of the first `k` directions and invariant under translations in the others.
Over intervals `I` that leave `1/2` free in the first `k` directions and lie in those of `σ` in
the others, the sums of their points over each parameter in the coordinates `ι` and `L`, at the
times `1/2` and those of `σ`, form a family of dimension `e + f - d`; its vertical vectors are the
sums of those of `σ` and the vertical vectors of `τ` with no times. -/
theorem exists_pBordSimplex_fibreSum (hn : k + d = n) (hm : m + d = e + f)
    (σ : PBordSimplex r₁ e d K₁ l) (τ : PBordSimplex r₂ f n K₂ l)
    (I : ∀ i, IntSimplex (K i) l) {ι L : ℕ → ℕ} (hι : Injective ι) (hL : Injective L)
    (hd : Disjoint (range ι) (range L)) (hN : ∀ q < r₁, ι q < N) (hN' : ∀ q < r₂, L q < N)
    (hhalf : ∀ b ∈ τ.M, ∀ i : Fin n, (i : ℕ) < k → b.2.1 i = 1 / 2)
    (hin : ∀ i : Fin n, (i : ℕ) < k → ∀ s, (τ.I i).a 0 s < 1 / 2 ∧
      1 / 2 < (τ.I i).b (Fin.last (K₂ i)) s)
    (htr : ∀ b ∈ τ.M, ∀ t : Fin n → ℝ, (∀ i : Fin n, (i : ℕ) < k → t i = b.2.1 i) →
      ((t, b.2.2) : (Fin n → ℝ) × ExtSimplex l) ∈ boxFamily τ.I →
        ((b.1, t, b.2.2) : Total r₂ n l) ∈ τ.M)
    (hbox : ∀ q ∈ boxFamily I,
      ((fun i : Fin d => q.1 ⟨k + i, by omega⟩, q.2) : (Fin d → ℝ) × ExtSimplex l) ∈
        boxFamily σ.I)
    (hcut : ∀ (i : Fin d) (j : Fin (K ⟨k + i, by omega⟩ + 1)) (s : ExtSimplex l) (t : ℝ),
      (I ⟨k + i, by omega⟩).a j s ≤ t → t ≤ (I ⟨k + i, by omega⟩).b j s →
        ∃ j', (σ.I i).a j' s ≤ t ∧ t ≤ (σ.I i).b j' s)
    (hfree : ∀ i : Fin n, (i : ℕ) < k → ∀ j s, 1 / 2 < (I i).a j s ∨ (I i).b j s < 1 / 2) :
    ∃ ρ : PBordSimplex (N + 1) m n K l, ρ.I = I ∧
      ρ.M = {x | x.2 ∈ boxFamily I ∧ (∀ i : Fin n, (i : ℕ) < k → x.2.1 i = 1 / 2) ∧
        ∃ a ∈ σ.M, a.2 = (fun i : Fin d => x.2.1 ⟨k + i, by omega⟩, x.2.2) ∧
          ∃ b ∈ τ.M, b.2.2 = x.2.2 ∧ extendZero (N + 1) x.1 =
            extend ι (extendZero r₁ a.1) 0 + extend L (extendZero r₂ b.1) 0} ∧
      ∀ x ∈ ρ.M, ∀ a ∈ σ.M, a.2 = (fun i : Fin d => x.2.1 ⟨k + i, by omega⟩, x.2.2) →
        ∀ b ∈ τ.M, b.2.2 = x.2.2 → extendZero (N + 1) x.1 =
          extend ι (extendZero r₁ a.1) 0 + extend L (extendZero r₂ b.1) 0 →
        ∀ v, v ∈ verticalSpace ρ.M x ↔ ∃ w ∈ verticalSpace σ.M a, ∃ u,
          ((u, 0) : (Fin r₂ → ℝ) × (Fin n → ℝ)) ∈ verticalSpace τ.M b ∧
          extendZero (N + 1) v.1 =
            extend ι (extendZero r₁ w.1) 0 + extend L (extendZero r₂ u) 0 ∧
          (∀ i : Fin n, (i : ℕ) < k → v.2 i = 0) ∧
          ∀ i : Fin d, v.2 ⟨k + i, by omega⟩ = w.2 i := by
  classical
  obtain ⟨A, hAinj, hAz⟩ := exists_placement hι hL hd hN hN'
  have hzinj : Injective (extendZero (N + 1)) := fun p q h ↦ funext fun i ↦ by
    have := congrFun h (i : ℕ)
    simpa [extendZero, i.2] using this
  have hAiff : ∀ x : Fin (N + 1) → ℝ, ∀ u v, extendZero (N + 1) x =
      extend ι (extendZero r₁ u) 0 + extend L (extendZero r₂ v) 0 ↔ x = A (u, v, 0) :=
    fun x u v ↦ ⟨fun h ↦ hzinj (h.trans (hAz u v).symm), fun h ↦ h ▸ hAz u v⟩
  simp only [hAiff]
  -- the times
  let pad : (Fin d → ℝ) → Fin n → ℝ := fun t i ↦
    if h : (i : ℕ) < k then 0 else t ⟨(i : ℕ) - k, by omega⟩
  have hpad : ∀ t (i : Fin d), pad t ⟨k + i, by omega⟩ = t i := fun t i ↦ by
    simp [pad]
  let fr : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := ContinuousLinearMap.pi fun i ↦
    (if (i : ℕ) < k then (1 : ℝ) else 0) • ContinuousLinearMap.proj i
  have hfr : ∀ t i, fr t i = if (i : ℕ) < k then t i else 0 := fun t i ↦ by
    simp [fr]
    split_ifs <;> simp
  have hlate : ∀ i : Fin n, ¬ (i : ℕ) < k → ∃ i' : Fin d, i = ⟨k + i', by omega⟩ := fun i hi ↦
    ⟨⟨(i : ℕ) - k, by omega⟩, Fin.ext (by simp; omega)⟩
  -- the maps of the parameter space of the sums
  let e₀ : Fin (l + 1) → ℝ := Pi.single 0 1
  let Φ₁ : ((Fin r₁ → ℝ) × (Fin r₂ → ℝ) × ℝ) × (Fin n → ℝ) × (Fin (l + 1) → ℝ) →L[ℝ]
      Ambient r₁ d l :=
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)).prod
      (((ContinuousLinearMap.pi fun i : Fin d ↦ ContinuousLinearMap.proj
          (⟨k + i, by omega⟩ : Fin n)).comp
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))).prod
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
  let Φ₂ : ((Fin r₁ → ℝ) × (Fin r₂ → ℝ) × ℝ) × (Fin n → ℝ) × (Fin (l + 1) → ℝ) →L[ℝ]
      Ambient r₂ n l :=
    ((ContinuousLinearMap.fst ℝ _ _).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))).prod
      ((fr.comp ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))).prod
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _) +
          ((ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp
            (ContinuousLinearMap.fst ℝ _ _))).smulRight e₀))
  have hΦ₁ : ∀ y, Φ₁ y = (y.1.1, fun i : Fin d ↦ y.2.1 ⟨k + i, by omega⟩, y.2.2) :=
    fun _ ↦ rfl
  have hΦ₂ : ∀ y, Φ₂ y = (y.1.2.1, fr y.2.1, y.2.2 + y.1.2.2 • e₀) := fun _ ↦ rfl
  let Φ : ((Fin r₁ → ℝ) × (Fin r₂ → ℝ) × ℝ) × (Fin n → ℝ) × (Fin (l + 1) → ℝ) →L[ℝ]
      Ambient (N + 1) n l :=
    A.prodMap (ContinuousLinearMap.id ℝ ((Fin n → ℝ) × (Fin (l + 1) → ℝ)))
  have hΦinj : Injective Φ := fun p q h ↦
    Prod.ext (hAinj (congrArg Prod.fst h :)) (congrArg Prod.snd h :)
  have hΦemb : IsClosedEmbedding Φ :=
    Φ.toLinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 hΦinj)
  have hdΦ : ∀ p, fderiv ℝ Φ p = Φ := fun p ↦ Φ.fderiv
  -- the set
  set M : Set (Total (N + 1) n l) :=
    {x | x.2 ∈ boxFamily I ∧ (∀ i : Fin n, (i : ℕ) < k → x.2.1 i = 1 / 2) ∧
      ∃ a ∈ σ.M, a.2 = (fun i : Fin d ↦ x.2.1 ⟨k + i, by omega⟩, x.2.2) ∧
        ∃ b ∈ τ.M, b.2.2 = x.2.2 ∧ x.1 = A (a.1, b.1, 0)} with hMdef
  obtain ⟨WI, hWIo, hWI⟩ := exists_isOpen_ambient_box (N + 1) I
  obtain ⟨Wτ, hWτo, hWτ⟩ := exists_isOpen_ambient_box r₂ τ.I
  have hsum : ∀ {r n' : ℕ} (b : Total r n' l), ∑ i, b.toAmbient.2.2 i = 1 := fun b ↦ b.2.2.2
  -- local equations
  have hloc : ∀ x ∈ M, ∀ a ∈ σ.M, a.2 = (fun i : Fin d ↦ x.2.1 ⟨k + i, by omega⟩, x.2.2) →
      ∀ b ∈ τ.M, b.2.2 = x.2.2 → x.1 = A (a.1, b.1, 0) →
      ∀ (c₁ : ℕ) (F₁ : Ambient r₁ d l → Fin c₁ → ℝ),
        c₁ + (e + l) = Module.finrank ℝ (Ambient r₁ d l) →
        IsLocalEquation (Total.toAmbient '' σ.M) a.toAmbient F₁ →
      ∀ (c₂ : ℕ) (F₂ : Ambient r₂ n l → Fin c₂ → ℝ),
        c₂ + (f + l) = Module.finrank ℝ (Ambient r₂ n l) →
        IsLocalEquation (Total.toAmbient '' τ.M) b.toAmbient F₂ →
      (∀ y₁ : Ambient r₁ d l, fderiv ℝ F₁ a.toAmbient y₁ = 0 →
        ∃ u, fderiv ℝ F₂ b.toAmbient (u, 0, y₁.2.2) = 0) ∧
      ∃ (c : ℕ) (F : Ambient (N + 1) n l → Fin c → ℝ),
        c + (m + l) = Module.finrank ℝ (Ambient (N + 1) n l) ∧
        IsLocalEquation (Total.toAmbient '' M) x.toAmbient F ∧
        ∀ p, fderiv ℝ F x.toAmbient p = 0 ↔ ∃ y, fderiv ℝ F₁ a.toAmbient (Φ₁ y) = 0 ∧
          fderiv ℝ F₂ b.toAmbient (Φ₂ y) = 0 ∧ Φ y = p := by
    intro x hx a ha hax b hb hbx hxA c₁ F₁ hc₁ hF₁ c₂ F₂ hc₂ hF₂
    have hb' : b.toAmbient ∈ Total.toAmbient '' τ.M := mem_image_of_mem _ hb
    -- translations are tangent
    have htt : ∀ t : Fin n → ℝ, (∀ i : Fin n, (i : ℕ) < k → t i = 0) →
        fderiv ℝ F₂ b.toAmbient (0, t, 0) = 0 := by
      intro t ht
      let γ : ℝ → Ambient r₂ n l := fun h ↦ b.toAmbient + h • ((0, t, 0) : Ambient r₂ n l)
      have hγ : HasDerivAt γ ((0, t, 0) : Ambient r₂ n l) 0 := by
        simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const
          ((0, t, 0) : Ambient r₂ n l)).const_add b.toAmbient
      have hγ₀ : γ 0 = b.toAmbient :=
        (congrArg (b.toAmbient + ·) (zero_smul ℝ _)).trans (add_zero _)
      refine hF₂.fderiv_velocity_eq_zero hγ hγ₀ ?_
      have hγc : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
      filter_upwards [(hWτo.preimage hγc).mem_nhds
        (show (0 : ℝ) ∈ γ ⁻¹' Wτ from
          show γ 0 ∈ Wτ from hγ₀.symm ▸ (hWτ b).2 (τ.subset_box b hb))] with h hh
      have hbe : Total.toAmbient ((b.1, b.2.1 + h • t, b.2.2) : Total r₂ n l) = γ h := by
        simp [γ, Total.toAmbient]
      exact ⟨_, htr b hb _ (fun i hi ↦ by simp [ht i hi])
        ((hWτ (b.1, b.2.1 + h • t, b.2.2)).1 (hbe ▸ hh)), hbe⟩
    have hk2 : ∀ y₁ : Ambient r₁ d l, fderiv ℝ F₁ a.toAmbient y₁ = 0 →
        ∃ u, fderiv ℝ F₂ b.toAmbient (u, 0, y₁.2.2) = 0 := by
      intro y₁ hy₁
      have hs : y₁.2.2 ∈ simplexDirection l := hF₁.simplexProj_mem ha hy₁
      obtain ⟨-, c, F, -, hF, -, hT⟩ := τ.submersion b hb
      obtain ⟨v, hv, hvs⟩ := hT _ hs
      have hv' : fderiv ℝ F₂ b.toAmbient v = 0 :=
        LinearMap.mem_ker.1 ((hF.ker_fderiv_eq hF₂ hb') ▸ LinearMap.mem_ker.2 hv)
      have hfront : ∀ i : Fin n, (i : ℕ) < k → v.2.1 i = 0 := fun i hi ↦ by
        refine hF₂.clm_apply_eq_zero_of_subset_level hb'
          ((ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.fst ℝ _ _).comp
            (ContinuousLinearMap.snd ℝ _ _))) (1 / 2) ?_ hv'
        rintro _ ⟨z, hz, rfl⟩
        exact hhalf z hz i hi
      refine ⟨v.1, ?_⟩
      have he : ((v.1, 0, y₁.2.2) : Ambient r₂ n l) = v - (0, v.2.1, 0) := by
        have : v.2.2 = y₁.2.2 := hvs
        simp [Prod.ext_iff, this]
      rw [he, map_sub, hv', htt _ hfront, sub_zero]
    refine ⟨hk2, ?_⟩
    -- the equation before the embedding
    let cb : Ambient r₂ n l := (0, b.2.1 - fr b.2.1, 0)
    let e : ((Fin c₁ → ℝ) × (Fin c₂ → ℝ)) ≃L[ℝ] (Fin (c₁ + c₂) → ℝ) :=
      ContinuousLinearEquiv.ofFinrankEq
        (by simp)
    let y₀ : ((Fin r₁ → ℝ) × (Fin r₂ → ℝ) × ℝ) × (Fin n → ℝ) × (Fin (l + 1) → ℝ) :=
      ((a.1, b.1, 0), x.2.1, x.2.2.1)
    let F := fun y ↦ e (F₁ (Φ₁ y), F₂ (Φ₂ y + cb))
    have h₁ : Φ₁ y₀ = a.toAmbient := by
      rw [hΦ₁]
      simp only [Total.toAmbient, hax, y₀]
    have hxf : fr x.2.1 = fr b.2.1 := funext fun i ↦ by
      rw [hfr, hfr]
      split_ifs with hi
      · rw [hx.2.1 i hi, hhalf b hb i hi]
      · rfl
    have h₂ : Φ₂ y₀ + cb = b.toAmbient := by
      rw [hΦ₂]
      simp [Total.toAmbient, y₀, cb, hxf, hbx]
    have hΦ₀ : Φ y₀ = x.toAmbient := Prod.ext hxA.symm rfl
    have hFd : HasFDerivAt F ((e : _ →L[ℝ] _).comp (((fderiv ℝ F₁ a.toAmbient).comp Φ₁).prod
        ((fderiv ℝ F₂ b.toAmbient).comp Φ₂))) y₀ := by
      have d1 := ((hF₁.1.differentiable (by simp) (Φ₁ y₀)).hasFDerivAt.comp y₀ Φ₁.hasFDerivAt)
      have d2 := ((hF₂.1.differentiable (by simp) (Φ₂ y₀ + cb)).hasFDerivAt.comp y₀
        (Φ₂.hasFDerivAt.add_const cb))
      rw [h₁] at d1
      rw [h₂] at d2
      exact e.hasFDerivAt.comp y₀ (d1.prodMk d2)
    obtain ⟨-, hsur₁, U₁, hU₁, haU₁, hM₁⟩ := id hF₁
    obtain ⟨-, hsur₂, U₂, hU₂, hbU₂, hM₂⟩ := id hF₂
    let tst := fun y : ((Fin r₁ → ℝ) × (Fin r₂ → ℝ) × ℝ) × (Fin n → ℝ) × (Fin (l + 1) → ℝ) ↦
      ((0, b.2.1, y.2.2) : Ambient r₂ n l)
    have hFeq : IsLocalEquation (Φ ⁻¹' (Total.toAmbient '' M)) y₀ F := by
      refine ⟨e.contDiff.comp ((hF₁.1.comp Φ₁.contDiff).prodMk
          (hF₂.1.comp (Φ₂.contDiff.add contDiff_const))), ?_,
        ((Φ₁ ⁻¹' U₁ ∩ (fun y ↦ Φ₂ y + cb) ⁻¹' U₂) ∩ Φ ⁻¹' WI) ∩ tst ⁻¹' Wτ,
        (((hU₁.preimage Φ₁.continuous).inter
          (hU₂.preimage (Φ₂.continuous.add continuous_const))).inter
          (hWIo.preimage Φ.continuous)).inter (hWτo.preimage (by fun_prop)),
        ⟨⟨⟨show Φ₁ y₀ ∈ U₁ from h₁ ▸ haU₁, show Φ₂ y₀ + cb ∈ U₂ from h₂ ▸ hbU₂⟩,
          show Φ y₀ ∈ WI from hΦ₀ ▸ (hWI x).2 hx.1⟩, ?_⟩, ?_⟩
      · rw [hFd.fderiv]
        intro z
        obtain ⟨v₁, hv₁⟩ := hsur₁ (e.symm z).1
        obtain ⟨v₂, hv₂⟩ := hsur₂ (e.symm z).2
        let δ : Fin (l + 1) → ℝ := v₂.2.2 - v₁.2.2
        have hδ : δ - (∑ i, δ i) • e₀ ∈ simplexDirection l := by
          rw [mem_simplexDirection]
          simp [Finset.sum_sub_distrib, ← Finset.mul_sum, e₀]
        obtain ⟨-, c, G, -, hG, -, hT⟩ := σ.submersion a ha
        obtain ⟨w, hw, hws⟩ := hT _ hδ
        have hw' : fderiv ℝ F₁ a.toAmbient w = 0 :=
          LinearMap.mem_ker.1 ((hG.ker_fderiv_eq hF₁ (mem_image_of_mem _ ha)) ▸
            LinearMap.mem_ker.2 hw)
        obtain ⟨u, hu⟩ := hk2 w hw'
        rw [show w.2.2 = δ - (∑ i, δ i) • e₀ from hws] at hu
        let back : Fin n → ℝ := v₂.2.1 - fr v₂.2.1
        have hback : fderiv ℝ F₂ b.toAmbient (0, back, 0) = 0 :=
          htt back fun i hi ↦ by simp [back, hfr, hi]
        let y : ((Fin r₁ → ℝ) × (Fin r₂ → ℝ) × ℝ) × (Fin n → ℝ) × (Fin (l + 1) → ℝ) :=
          ((v₁.1, v₂.1 - u, ∑ i, δ i), fr v₂.2.1 + pad v₁.2.1, v₁.2.2)
        have hy₁ : Φ₁ y = v₁ := by
          rw [hΦ₁]
          refine Prod.ext rfl (Prod.ext (funext fun i ↦ ?_) rfl)
          show fr v₂.2.1 ⟨k + i, _⟩ + pad v₁.2.1 ⟨k + i, _⟩ = v₁.2.1 i
          rw [hfr, if_neg (by simp), zero_add, hpad]
        have hy₂ : Φ₂ y = v₂ - (0, back, 0) - (u, 0, δ - (∑ i, δ i) • e₀) := by
          rw [hΦ₂]
          refine Prod.ext (by simp [y]) (Prod.ext (funext fun i ↦ ?_) ?_)
          · simp only [y, back, Prod.snd_sub, Prod.fst_sub, Pi.sub_apply, Pi.zero_apply,
              Pi.add_apply, hfr, pad]
            split_ifs <;> simp
          · simp only [y, δ, Prod.snd_sub, sub_zero]
            abel
        refine ⟨y, ?_⟩
        show e (fderiv ℝ F₁ a.toAmbient (Φ₁ y), fderiv ℝ F₂ b.toAmbient (Φ₂ y)) = z
        rw [hy₁, hy₂, map_sub, map_sub, hu, hback, sub_zero, sub_zero, hv₁, hv₂]
        exact e.apply_symm_apply z
      · show tst y₀ ∈ Wτ
        have : tst y₀ = Total.toAmbient ((0, b.2.1, b.2.2) : Total r₂ n l) := by
          simp [tst, y₀, Total.toAmbient, hbx]
        rw [this]
        exact (hWτ _).2 (τ.subset_box b hb)
      · ext y
        simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
        constructor
        · rintro ⟨⟨x', ⟨-, hf', a', ha', hax', b', hb'', hbx', hxA'⟩, hxy⟩, hU⟩
          obtain ⟨⟨⟨hy1, hy2⟩, -⟩, hy4⟩ := id hU
          have e1 : y.1 = (a'.1, b'.1, 0) :=
            hAinj ((congrArg Prod.fst hxy).symm.trans hxA')
          have e2 : y.2 = (x'.2.1, x'.2.2.1) := (congrArg Prod.snd hxy).symm
          have hy1' : Φ₁ y = a'.toAmbient := by
            rw [hΦ₁]
            simp only [Total.toAmbient, e1, e2, hax']
          have hb4 : ((b.2.1, b'.2.2) : (Fin n → ℝ) × ExtSimplex l) ∈ boxFamily τ.I := by
            refine (hWτ ((0, b.2.1, b'.2.2) : Total r₂ n l)).1 ?_
            have : tst y = Total.toAmbient ((0, b.2.1, b'.2.2) : Total r₂ n l) := by
              simp [tst, e2, Total.toAmbient, hbx']
            exact this ▸ hy4
          have hb5 := htr b' hb'' b.2.1
            (fun i hi ↦ (hhalf b hb i hi).trans (hhalf b' hb'' i hi).symm) hb4
          have hy2' : Φ₂ y + cb = Total.toAmbient ((b'.1, b.2.1, b'.2.2) : Total r₂ n l) := by
            have hf : fr x'.2.1 = fr b.2.1 := funext fun i ↦ by
              rw [hfr, hfr]
              split_ifs with hi
              · rw [hf' i hi, hhalf b hb i hi]
              · rfl
            rw [hΦ₂]
            simp [Total.toAmbient, cb, e1, e2, hf, hbx']
          refine ⟨?_, hU⟩
          have f1 : F₁ (Φ₁ y) = 0 :=
            ((Set.ext_iff.1 hM₁ _).1 ⟨⟨a', ha', hy1'.symm⟩, hy1⟩).1
          have f2 : F₂ (Φ₂ y + cb) = 0 :=
            ((Set.ext_iff.1 hM₂ _).1 ⟨⟨_, hb5, hy2'.symm⟩, hy2⟩).1
          show e (F₁ (Φ₁ y), F₂ (Φ₂ y + cb)) = 0
          rw [f1, f2]
          exact map_zero e
        · rintro ⟨hy0, hU⟩
          obtain ⟨⟨⟨hy1, hy2⟩, hy3⟩, -⟩ := id hU
          refine ⟨?_, hU⟩
          have h0 : F₁ (Φ₁ y) = 0 ∧ F₂ (Φ₂ y + cb) = 0 :=
            Prod.mk_eq_zero.1 (e.map_eq_zero_iff.1 hy0)
          obtain ⟨a', ha', hay⟩ := ((Set.ext_iff.1 hM₁ _).2 ⟨h0.1, hy1⟩).1
          obtain ⟨b', hb'', hby⟩ := ((Set.ext_iff.1 hM₂ _).2 ⟨h0.2, hy2⟩).1
          rw [hΦ₁] at hay
          rw [hΦ₂] at hby
          simp only [Total.toAmbient, cb, Prod.mk_add_mk, add_zero, Prod.mk.injEq] at hay hby
          obtain ⟨ha1, ha2, ha3⟩ := hay
          obtain ⟨hb1, hb2, hb3⟩ := hby
          have hw : y.1.2.2 = 0 := by
            have := hsum b'
            simp only [Total.toAmbient, hb3, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              Finset.sum_add_distrib, ← Finset.mul_sum] at this
            rw [← ha3, a'.2.2.2] at this
            simpa [e₀] using this
          have hfront : ∀ i : Fin n, (i : ℕ) < k → y.2.1 i = 1 / 2 := fun i hi ↦ by
            rw [← hhalf b' hb'' i hi, hb2]
            simp [hfr, hi]
          let s : ExtSimplex l := ⟨y.2.2, by rw [← ha3]; exact a'.2.2.2⟩
          have hy : Total.toAmbient ((A (a'.1, b'.1, 0), y.2.1, s) : Total (N + 1) n l) = Φ y :=
            Prod.ext (congrArg A (Prod.ext ha1 (Prod.ext hb1 hw.symm))) rfl
          refine ⟨_, ⟨(hWI _).1 (hy ▸ hy3), hfront, a', ha', Prod.ext ha2 (Subtype.ext ha3),
            b', hb'', Subtype.ext ?_, rfl⟩, hy⟩
          rw [hb3, hw, zero_smul, add_zero]
    obtain ⟨c, F', hc, hF', hker⟩ := hFeq.exists_image (M' := Total.toAmbient '' M) Φ.contDiff
      (by rw [hdΦ]; exact hΦinj) (Eventually.of_forall fun z hz ↦ hz) fun W hW ↦ by
        rw [hΦemb.isInducing.nhds_eq_comap, mem_comap] at hW
        obtain ⟨V, hV, hVW⟩ := hW
        filter_upwards [hV] with z hz hzM
        obtain ⟨x', hx', rfl⟩ := hzM
        obtain ⟨-, -, a', -, -, b', -, -, hxA'⟩ := id hx'
        have hz' : Φ ((a'.1, b'.1, 0), x'.2.1, x'.2.2.1) = x'.toAmbient := Prod.ext hxA'.symm rfl
        exact ⟨_, ⟨⟨x', hx', hz'.symm⟩, hVW (show _ ∈ V from hz'.symm ▸ hz)⟩, hz'⟩
    rw [hΦ₀] at hF' hker
    refine ⟨c, F', ?_, hF', fun p ↦ (hker p).trans (exists_congr fun y ↦ ?_)⟩
    · simp only [finrank_ambient] at hc₁ hc₂ hc ⊢
      simp only [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self] at hc
      omega
    · rw [hFd.fderiv, hdΦ]
      show e (fderiv ℝ F₁ a.toAmbient (Φ₁ y), fderiv ℝ F₂ b.toAmbient (Φ₂ y)) = 0 ∧ Φ y = p ↔ _
      rw [e.map_eq_zero_iff, Prod.mk_eq_zero, and_assoc]
  -- submersivity from that of the first family
  have hsub : ∀ x ∈ M, ∀ a ∈ σ.M, a.2 = (fun i : Fin d ↦ x.2.1 ⟨k + i, by omega⟩, x.2.2) →
      ∀ b ∈ τ.M, b.2.2 = x.2.2 → x.1 = A (a.1, b.1, 0) →
      ∀ {G G' : Type} [AddCommGroup G] [Module ℝ G] [AddCommGroup G'] [Module ℝ G']
        {p : Ambient r₁ d l →ₗ[ℝ] G} {T : Submodule ℝ G}
        {p' : Ambient (N + 1) n l →ₗ[ℝ] G'} {T' : Submodule ℝ G'},
        IsSubmersiveOnAt (e + l) (Total.toAmbient '' σ.M) p T a.toAmbient →
        (∀ v, v.2.2 ∈ simplexDirection l → p' v ∈ T') →
        (∀ w ∈ T', ∃ w₁ ∈ T, ∀ (v : Ambient r₁ d l) u, p v = w₁ →
          p' (u, pad v.2.1, v.2.2) = w) →
        IsSubmersiveOnAt (m + l) (Total.toAmbient '' M) p' T' x.toAmbient := by
    intro x hx a ha hax b hb hbx hxA G G' _ _ _ _ p T p' T' hσ hmaps hT'
    obtain ⟨-, c₁, F₁, hc₁, hF₁, -, hT⟩ := hσ
    obtain ⟨-, c₂, F₂, hc₂, hF₂, -⟩ := τ.submersion b hb
    obtain ⟨hk2, c, F, hc, hF, hker⟩ :=
      hloc x hx a ha hax b hb hbx hxA c₁ F₁ hc₁ hF₁ c₂ F₂ hc₂ hF₂
    refine ⟨mem_image_of_mem _ hx, c, F, hc, hF, fun v hv ↦ ?_, fun w hw ↦ ?_⟩
    · obtain ⟨y, hy₁, -, rfl⟩ := (hker v).1 hv
      exact hmaps _ (hF₁.simplexProj_mem ha hy₁ :)
    · obtain ⟨w₁, hw₁, hlift⟩ := hT' w hw
      obtain ⟨v, hv, hvw⟩ := hT w₁ hw₁
      obtain ⟨u, hu⟩ := hk2 v hv
      refine ⟨_, (hker _).2 ⟨((v.1, u, 0), pad v.2.1, v.2.2), ?_, ?_, rfl⟩, hlift v _ hvw⟩
      · rw [hΦ₁]
        simp only [hpad]
        exact hv
      · rw [hΦ₂]
        have hfp : fr (pad v.2.1) = 0 := funext fun i ↦ by
          rw [hfr]
          split_ifs with h <;> simp [pad, h]
        simpa [hfp] using hu
  -- a continuous choice of times in the box of `τ`
  let mid : ExtSimplex l → Fin n → ℝ := fun s i ↦
    if (i : ℕ) < k then 1 / 2 else ((τ.I i).a 0 s + (τ.I i).b (Fin.last (K₂ i)) s) / 2
  have hmid : Continuous mid := continuous_pi fun i ↦ by
    obtain ⟨Ga, hGa, hGa'⟩ := (τ.I i).smooth_a 0
    obtain ⟨Gb, hGb, hGb'⟩ := (τ.I i).smooth_b (Fin.last (K₂ i))
    have ha : Continuous fun s : ExtSimplex l ↦ (τ.I i).a 0 s := by
      simpa only [← hGa'] using hGa.continuous.comp' continuous_subtype_val
    have hb : Continuous fun s : ExtSimplex l ↦ (τ.I i).b (Fin.last (K₂ i)) s := by
      simpa only [← hGb'] using hGb.continuous.comp' continuous_subtype_val
    by_cases h : (i : ℕ) < k
    · simpa [mid, h] using continuous_const
    · simpa [mid, h] using (ha.add hb).div_const 2
  have hmidbox : ∀ s, ((mid s, s) : (Fin n → ℝ) × ExtSimplex l) ∈ boxFamily τ.I := fun s i ↦ by
    by_cases h : (i : ℕ) < k
    · simpa [mid, h] using hin i h s
    · have h' : (τ.I i).a 0 s < (τ.I i).b (Fin.last (K₂ i)) s :=
        ((τ.I i).lt 0 s).trans_le ((τ.I i).b_mono 0 _ (Fin.zero_le _) s)
      simp only [mid, h, if_false]
      constructor <;> linarith
  have hτmid : ∀ b ∈ τ.M, ((b.1, mid b.2.2, b.2.2) : Total r₂ n l) ∈ τ.M := fun b hb ↦
    htr b hb _ (fun i hi ↦ by simp [mid, hi, hhalf b hb i hi]) (hmidbox _)
  obtain ⟨P, hP⟩ : ∃ P : (Fin (N + 1) → ℝ) →L[ℝ] (Fin r₁ → ℝ) × (Fin r₂ → ℝ) × ℝ,
      ∀ z, P (A z) = z := by
    obtain ⟨P, hP⟩ := A.toLinearMap.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 hAinj)
    exact ⟨LinearMap.toContinuousLinearMap P, fun x ↦ LinearMap.congr_fun hP x⟩
  have hclosed : ∀ x ∈ closure M, x.2 ∈ boxFamily I → x ∈ M := by
    intro x hx hxI
    have hPc : Continuous fun z : Total (N + 1) n l ↦ P z.1 := P.continuous.comp continuous_fst
    have hA : Continuous fun z : Total (N + 1) n l ↦
        ((P z.1).1, (P z.1).2.1, (0 : ℝ)) :=
      hPc.fst.prodMk (hPc.snd.fst.prodMk continuous_const)
    have hx1 : x.1 = A ((P x.1).1, (P x.1).2.1, 0) :=
      closure_minimal (t := {z : Total (N + 1) n l | z.1 = A ((P z.1).1, (P z.1).2.1, 0)})
        (by rintro z ⟨-, -, a, -, -, b, -, -, hz⟩; simp [hz, hP])
        (isClosed_eq continuous_fst (A.continuous.comp hA)) hx
    have hfront : ∀ i : Fin n, (i : ℕ) < k → x.2.1 i = 1 / 2 := fun i hi ↦
      closure_minimal (t := {z : Total (N + 1) n l | z.2.1 i = 1 / 2}) (fun z hz ↦ hz.2.1 i hi)
        (isClosed_eq ((continuous_apply i).comp continuous_snd.fst) continuous_const) hx
    have ha : (((P x.1).1, (fun i : Fin d ↦ x.2.1 ⟨k + i, by omega⟩), x.2.2) : Total r₁ d l) ∈
        σ.M := σ.isClosed _ (map_mem_closure (f := fun z : Total (N + 1) n l ↦
          (((P z.1).1, (fun i : Fin d ↦ z.2.1 ⟨k + i, by omega⟩), z.2.2) : Total r₁ d l))
        (hPc.fst.prodMk ((continuous_pi fun i ↦
          (continuous_apply _).comp continuous_snd.fst).prodMk continuous_snd.snd)) hx
        (by
          rintro z ⟨-, -, a, ha, haz, b, -, -, hz⟩
          dsimp only
          rw [hz, hP, ← haz]
          exact ha)) (hbox _ hxI)
    have hb : (((P x.1).2.1, mid x.2.2, x.2.2) : Total r₂ n l) ∈ τ.M :=
      τ.isClosed _ (map_mem_closure (f := fun z : Total (N + 1) n l ↦
          (((P z.1).2.1, mid z.2.2, z.2.2) : Total r₂ n l))
        (hPc.snd.fst.prodMk ((hmid.comp continuous_snd.snd).prodMk continuous_snd.snd)) hx
        (by
          rintro z ⟨-, -, a, -, -, b, hb, hbz, hz⟩
          dsimp only
          rw [hz, hP, ← hbz]
          exact hτmid b hb)) (hmidbox _)
    exact ⟨hxI, hfront, _, ha, rfl, _, hb, rfl, hx1⟩
  have hbdd : ∃ S : Set (Fin (N + 1) → ℝ), IsCompact S ∧ Prod.fst '' M ⊆ S := by
    refine ⟨A '' (closure (Prod.fst '' σ.M) ×ˢ (closure (Prod.fst '' τ.M) ×ˢ {0})),
      (σ.isBounded.isCompact_closure.prod
        (τ.isBounded.isCompact_closure.prod isCompact_singleton)).image A.continuous, ?_⟩
    rintro _ ⟨x, ⟨-, -, a, ha, -, b, hb, -, hxA⟩, rfl⟩
    exact ⟨(a.1, b.1, 0), ⟨subset_closure ⟨a, ha, rfl⟩, subset_closure ⟨b, hb, rfl⟩, rfl⟩,
      hxA.symm⟩
  refine ⟨
    { I := I
      M := M
      subset_box := fun x hx ↦ hx.1
      isBounded := by
        obtain ⟨S, hS, hMS⟩ := hbdd
        exact hS.isBounded.subset hMS
      isClosed := hclosed
      proper := fun Q hQ hQc ↦ by
        obtain ⟨S, hS, hMS⟩ := hbdd
        refine (hS.prod hQc).of_isClosed_subset (isClosed_of_closure_subset fun x hx ↦ ?_)
          fun x hx ↦ ⟨hMS ⟨x, hx.1, rfl⟩, hx.2⟩
        have hxQ : x.2 ∈ Q :=
          closure_minimal inter_subset_right (hQc.isClosed.preimage continuous_snd) hx
        exact ⟨hclosed x (closure_mono inter_subset_left hx) (hQ hxQ), hxQ⟩
      submersion := fun x hx ↦ by
        obtain ⟨-, -, a, ha, hax, b, hb, hbx, hxA⟩ := id hx
        exact hsub x hx a ha hax b hb hbx hxA (σ.submersion a ha) (fun v hv ↦ hv)
          fun w hw ↦ ⟨w, hw, fun v u h ↦ h⟩
      cut_submersive := fun i j x hx h1 h2 ↦ by
        obtain ⟨-, hf, a, ha, hax, b, hb, hbx, hxA⟩ := id hx
        by_cases hi : (i : ℕ) < k
        · exfalso
          rcases hfree i hi j x.2.2 with hh | hh <;> linarith [hf i hi]
        obtain ⟨i', rfl⟩ := hlate i hi
        obtain ⟨j', h1', h2'⟩ := hcut i' j x.2.2 _ h1 h2
        have hσ := σ.cut_submersive i' j' a ha (by rw [hax]; exact h1') (by rw [hax]; exact h2')
        refine hsub x hx a ha hax b hb hbx hxA hσ (fun v hv ↦ ⟨trivial, hv⟩) fun w hw ↦
          ⟨((fun q ↦ w.1 ⟨⟨k + q.1, by omega⟩, by simpa using q.2⟩), w.2), ⟨trivial, hw.2⟩,
            fun v u h ↦ ?_⟩
        have hv : (cutProj r₁ d l i' v).1 = _ := congrArg Prod.fst h
        refine Prod.ext (funext fun q ↦ ?_) (congrArg Prod.snd h :)
        have hq : k + (i' : ℕ) ≤ (q.1 : ℕ) := q.2
        show pad v.2.1 q.1 = w.1 q
        simp only [pad, dif_neg (show ¬ (q.1 : ℕ) < k by omega)]
        refine (congrFun hv ⟨⟨(q.1 : ℕ) - k, by omega⟩, show i' ≤ _ by
          rw [Fin.le_def]; simp; omega⟩).trans (congrArg w.1 (Subtype.ext (Fin.ext ?_)))
        simp
        omega }, rfl, rfl, ?_⟩
  -- the vertical vectors
  intro x hx a ha hax b hb hbx hxA v
  obtain ⟨-, c₁, F₁, hc₁, hF₁, -⟩ := σ.submersion a ha
  obtain ⟨-, c₂, F₂, hc₂, hF₂, -⟩ := τ.submersion b hb
  obtain ⟨-, c, F, -, hF, hker⟩ := hloc x hx a ha hax b hb hbx hxA c₁ F₁ hc₁ hF₁ c₂ F₂ hc₂ hF₂
  simp only [verticalSpace, Submodule.mem_comap, tangentSpace_eq_ker hF (mem_image_of_mem _ hx),
    tangentSpace_eq_ker hF₁ (mem_image_of_mem _ ha),
    tangentSpace_eq_ker hF₂ (mem_image_of_mem _ hb),
    LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  show fderiv ℝ F x.toAmbient (v.1, v.2, 0) = 0 ↔ ∃ w : (Fin r₁ → ℝ) × (Fin d → ℝ),
    fderiv ℝ F₁ a.toAmbient (w.1, w.2, 0) = 0 ∧
    ∃ u, fderiv ℝ F₂ b.toAmbient (u, 0, 0) = 0 ∧ v.1 = A (w.1, u, 0) ∧ _
  rw [hker]
  constructor
  · rintro ⟨⟨⟨u₁, u₂, w₀⟩, t, s⟩, hy₁, hy₂, hy⟩
    have hyA : A (u₁, u₂, w₀) = v.1 := congrArg Prod.fst hy
    have ht : t = v.2 := congrArg (fun z : Ambient (N + 1) n l ↦ z.2.1) hy
    have hs : s = 0 := congrArg (fun z : Ambient (N + 1) n l ↦ z.2.2) hy
    subst ht hs
    rw [hΦ₂] at hy₂
    have hw₀ : w₀ = 0 := by
      have := (mem_simplexDirection _).1 (hF₂.simplexProj_mem hb hy₂ :)
      simpa [simplexProj, e₀, ← Finset.mul_sum] using this
    subst hw₀
    have hfront : ∀ i : Fin n, (i : ℕ) < k → v.2 i = 0 := fun i hi ↦ by
      have := hF₂.clm_apply_eq_zero_of_subset_level (mem_image_of_mem _ hb)
        ((ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.fst ℝ _ _).comp
          (ContinuousLinearMap.snd ℝ _ _))) (1 / 2)
        (by rintro _ ⟨z, hz, rfl⟩; exact hhalf z hz i hi) hy₂
      simpa [hfr, hi] using this
    have hfr0 : fr v.2 = 0 := funext fun i ↦ by
      rw [hfr]
      split_ifs with hi
      · exact hfront i hi
      · rfl
    refine ⟨(u₁, fun i : Fin d ↦ v.2 ⟨k + i, by omega⟩), hy₁, u₂, ?_, hyA.symm, hfront,
      fun i ↦ rfl⟩
    simpa [hfr0] using hy₂
  · rintro ⟨w, hw, u, hu, hvA, hfront, hlat⟩
    have hfr0 : fr v.2 = 0 := funext fun i ↦ by
      rw [hfr]
      split_ifs with hi
      · exact hfront i hi
      · rfl
    refine ⟨((w.1, u, 0), v.2, 0), ?_, ?_, Prod.ext hvA.symm rfl⟩
    · rw [hΦ₁]
      simp only [hlat]
      exact hw
    · rw [hΦ₂]
      simpa [hfr0] using hu

end

end CobordismSingularities
