/-
Operators on the normal fields of a curve with a node are joined with one that depends on the time.
-/
import Canon.Lemmas.BareCurves.Freezing.OperatorPath

/-!
# Paths of operators for a curve with a node

A curve with a node moves with the time.  The fields along it that do not take the node apart are
the zeros of a functional, and the linearised equation for such a field and a change of the time is
injective, with a term of finite rank.  It is joined with an equation in which this term depends on
the time only.

## Main definition

* `BareCurves.timedTerm`: terms of finite rank that depend on the time.

## Main result

* `BareCurves.exists_nodeOperatorPath`: the path.
-/

open FloerAnalysis.Orientation Function Manifold Set SkeinCount Submodule
open ContinuousLinearMap (IsFredholm smulRight)
open scoped ContDiff Topology

noncomputable section

namespace BareCurves

section Banach

variable {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- A functional of finitely many functionals is a combination of them. -/
private theorem comp_prod_pi_mem {Q : Submodule ℝ (W →L[ℝ] ℝ)} {ℓ₀ : W →L[ℝ] ℝ} (h0 : ℓ₀ ∈ Q)
    {k : ℕ} {ℓ : Fin k → W →L[ℝ] ℝ} (h : ∀ j, ℓ j ∈ Q) (φ : ℝ × (Fin k → ℝ) →L[ℝ] ℝ) :
    φ.comp (ℓ₀.prod (.pi ℓ)) ∈ Q := by
  have h1 : φ.comp (ℓ₀.prod (.pi ℓ)) = φ (1, 0) • ℓ₀ + ∑ j, φ (0, Pi.single j 1) • ℓ j := by
    ext w
    have h2 : ((ℓ₀ w, fun j => ℓ j w) : ℝ × (Fin k → ℝ)) =
        ℓ₀ w • (1, 0) + ∑ j, ℓ j w • ((0, Pi.single j 1) : ℝ × (Fin k → ℝ)) := by
      refine Prod.ext ?_ (funext fun j => ?_)
      · simp [Prod.fst_sum]
      · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    have h3 := congrArg φ h2
    simp only [map_add, map_smul, map_sum, smul_eq_mul] at h3
    refine h3.trans ?_
    simp [mul_comm]
  rw [h1]
  exact add_mem (Q.smul_mem _ h0) (sum_mem fun j _ => Q.smul_mem _ (h j))

/-- Coefficients that depend on a time and on given values. -/
private theorem exists_coefficients {n : ℕ} {c : ℝ → ℝ} (hc : Continuous c) {C : ℝ → Fin n → ℝ}
    (hC : Continuous C) (r : Fin n → ℝ) : ∃ B : ℝ → ℝ × (Fin n → ℝ) →L[ℝ] Fin (n + 1) → ℝ,
      Continuous B ∧ ∀ x τ y, B x (τ, y) =
        Fin.cons (c x * τ) fun j => C x j * (y j + r j * τ) := by
  refine ⟨fun x => c x • smulRight (.fst ℝ ℝ (Fin n → ℝ)) (Pi.single 0 1) +
    ∑ j, C x j • smulRight ((ContinuousLinearMap.proj j).comp (.snd ℝ ℝ (Fin n → ℝ)) +
      r j • .fst ℝ ℝ (Fin n → ℝ)) (Pi.single j.succ 1), by fun_prop, fun x τ y => ?_⟩
  refine funext (Fin.cases ?_ fun j => ?_)
  · simp [Finset.sum_apply]
  · simp [Finset.sum_apply, Pi.single_apply]

variable [CompleteSpace W] [CompleteSpace V]

/-- A path of injective operators to a bijective one, where the terms of finite rank depend in the
end on the value of one functional `q₀` only. -/
private theorem exists_timedPath {A B : W →L[ℝ] V} {G : Set (W →L[ℝ] ℝ)} {H : Submodule ℝ V}
    (hF : ∀ x : ℝ, IsFredholm (A + x • B) ∧ (A + x • B).toLinearMap.index = 0)
    (hQ : ∀ (x : ℝ) (w), (A + x • B) w = 0 → (∀ q ∈ span ℝ G, q w = 0) → w = 0)
    (hV : ∀ (x : ℝ) (l : V →L[ℝ] ℝ), (∀ v ∈ H, l v = 0) → l.comp (A + x • B) ∈ span ℝ G → l = 0)
    {K₀ : W →L[ℝ] V} (hK₀ : K₀ ∈ finiteRank (span ℝ G) H) (h0 : Injective (A + K₀))
    (h1 : Bijective (A + B)) {q₀ : W →L[ℝ] ℝ} (hq₀ : q₀ ∈ G) (hq0 : q₀ ≠ 0) {v₁ v₂ : V}
    (hv₁ : v₁ ∈ H) (hv₂ : v₂ ∈ H) :
    ∃ v₀ ∈ H, ∃ (n : ℕ) (q : Fin n → W →L[ℝ] ℝ) (v : Fin n → V), (∀ j, q j ∈ G) ∧ (∀ j, v j ∈ H) ∧
      ∃ (c : ℝ → ℝ) (C : ℝ → Fin n → ℝ), Continuous c ∧ Continuous C ∧ c 0 = 0 ∧ c 1 = 1 ∧
        (∀ x, c x ∈ Icc (0 : ℝ) 1) ∧ C 1 = 0 ∧
        (∀ w, ∑ j, (C 0 j * q j w) • v j = K₀ w - q₀ w • v₂) ∧
        ∀ x w, A w + c x • B w + ∑ j, (C x j * q j w) • v j +
          q₀ w • (c x • (v₀ - v₁) + v₂) = 0 → w = 0 := by
  have hqG : q₀ ∈ span ℝ G := subset_span hq₀
  obtain ⟨e, -, he, s, -, 𝒦, h𝒦, _, γ, hγ⟩ :=
    exists_joinedIn_one hF hQ hV hK₀ h0 h1 hqG hq0
  obtain ⟨x, hxc, hx0, hx1, hx⟩ : ∃ x : ℝ → ℝ × (W →L[ℝ] V), Continuous x ∧ x 0 = (0, K₀) ∧
      x 1 = (1, -(s • smulRight q₀ ((A + B) e))) ∧ ∀ t, (x t).1 ∈ Icc (0 : ℝ) 1 ∧ (x t).2 ∈ 𝒦 ∧
        Injective (A + (x t).1 • B + (x t).2) :=
    ⟨γ.extend, γ.continuous_extend, γ.extend_zero, γ.extend_one,
      fun t => hγ (projIcc 0 1 zero_le_one t)⟩
  let φ₁ : W →L[ℝ] V := smulRight q₀ v₁
  let φ₂ : W →L[ℝ] V := smulRight q₀ v₂
  let M (t : ℝ) : W →L[ℝ] V := (x t).2 + (x t).1 • φ₁ - φ₂
  let 𝒦' := 𝒦 ⊔ span ℝ {φ₁, φ₂}
  have h𝒦' : 𝒦' ≤ finiteRank (span ℝ G) (span ℝ H) := by
    rw [span_eq]
    exact sup_le h𝒦 (span_le.2 (by
      rintro _ (rfl | rfl)
      exacts [smulRight_mem_finiteRank hqG hv₁, smulRight_mem_finiteRank hqG hv₂]))
  have hM (t) : M t ∈ 𝒦' := sub_mem (add_mem (mem_sup_left (hx t).2.1)
    (smul_mem _ _ (mem_sup_right (subset_span (by simp))))) (mem_sup_right (subset_span (by simp)))
  have hM' (t) : M t - (x t).1 • M 1 ∈ 𝒦' := sub_mem (hM t) (smul_mem _ _ (hM 1))
  have hfin : FiniteDimensional ℝ 𝒦' := by
    have := FiniteDimensional.span_of_finite ℝ (A := {φ₁, φ₂}) (by simp)
    infer_instance
  obtain ⟨n, q, v, c, hq, hv, hc⟩ := exists_forall_apply_eq_sum h𝒦'
  have hM1 (w) : M 1 w = q₀ w • (v₁ - v₂ - s • (A + B) e) := by
    simp only [M, hx1, φ₁, φ₂]
    simp
    module
  refine ⟨v₁ - v₂ - s • (A + B) e, sub_mem (sub_mem hv₁ hv₂) (smul_mem _ _ he), n, q, v, hq, hv,
    fun t => (x t).1, fun t => c ⟨_, hM' t⟩, hxc.fst, c.continuous.comp (Continuous.subtype_mk
      (by fun_prop) _), by simp [hx0], by simp [hx1], fun t => (hx t).1, ?_, fun w => ?_,
    fun t w hw => (hx t).2.2 ?_⟩
  · rw [← map_zero c]
    refine congrArg c (Subtype.ext ?_)
    simp [hx1]
  · rw [← hc ⟨_, hM' 0⟩]
    simp [M, hx0, φ₂]
  · rw [← hc ⟨_, hM' t⟩, sub_apply, smul_apply, hM1] at hw
    rw [map_zero, ← hw]
    simp [M, φ₁, φ₂]
    module

/-- The path for realised operators `N + x A`, on the zeros `w` of the functional `q₀` and with a
time `τ` that moves the unknown along `ξ`. -/
private theorem exists_realisedPath {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T]
    [Module ℝ T] {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q : Set (U → ℝ)}
    (R : Realisation U0 T0 Q W V) {D : ℝ → W →L[ℝ] V} {N A : U0 →ₗ[ℝ] T0}
    (hDx : ∀ x, D 0 + x • (D 1 - D 0) = D x)
    (hD : ∀ x w, D x (R.emb w) = R.tgt (N w + x • A w))
    (hF : ∀ x, IsFredholm (D x) ∧ (D x).toLinearMap.index = 0)
    (hreg : ∀ x w f, D x w = R.tgt f → ∃ w', R.emb w' = w) {G : Set (W →L[ℝ] ℝ)}
    (hG : ∀ w, (∀ ℓ ∈ G, ℓ (R.emb w) = 0) → w = 0) {T1 : Submodule ℝ T0} {q₀ : W →L[ℝ] ℝ}
    (hq₀ : q₀ ∈ G) (hV : ∀ (x : ℝ) (l : V →L[ℝ] ℝ), (∀ f ∈ T1, l (R.tgt f) = 0) →
      l.comp (D x) ∈ span ℝ G → l = 0)
    (hA : ∀ w, N w + A w = 0 → w = 0) {ξ : U0} (hξ : q₀ (R.emb ξ) = 1) (hξA : A ξ ∈ T1) {g : T0}
    (hg : g ∈ T1) {K : W →L[ℝ] V} (hK : K ∈ finiteRank (span ℝ G) (T1.map R.tgt))
    (hKR : ∀ w, K w ∈ LinearMap.range R.tgt) {P : ℝ → U0 → T0}
    (hP : ∀ τ w, q₀ (R.emb w) = 0 → K (R.emb (w + τ • ξ)) = R.tgt (P τ w + τ • g))
    (h0 : ∀ τ w, q₀ (R.emb w) = 0 → N w + τ • (N ξ + g) + P τ w = 0 → τ = 0 ∧ w = 0) :
    ∃ m ∈ T1, ∃ (n : ℕ) (q : Fin n → W →L[ℝ] ℝ) (f : Fin n → T0), (∀ j, q j ∈ G) ∧
      (∀ j, f j ∈ T1) ∧ ∃ (c : ℝ → ℝ) (C : ℝ → Fin n → ℝ), Continuous c ∧ Continuous C ∧ c 0 = 0 ∧
        c 1 = 1 ∧ (∀ x, c x ∈ Icc (0 : ℝ) 1) ∧ C 1 = 0 ∧
        (∀ τ w, q₀ (R.emb w) = 0 → ∑ j, (C 0 j * q j (R.emb (w + τ • ξ))) • f j = P τ w) ∧
        ∀ x τ w, q₀ (R.emb w) = 0 → N w + c x • A w + τ • (N ξ + g) + ((c x * τ) • m +
          ∑ j, (C x j * q j (R.emb (w + τ • ξ))) • f j) = 0 → τ = 0 ∧ w = 0 := by
  have hτ (τ : ℝ) (w : U0) (hw : q₀ (R.emb w) = 0) : q₀ (R.emb (w + τ • ξ)) = τ := by simp [hw, hξ]
  have hw0 (τ : ℝ) (w : U0) (hw : q₀ (R.emb w) = 0) (h : R.emb (w + τ • ξ) = 0) :
      τ = 0 ∧ w = 0 := by
    obtain rfl : τ = 0 := by rw [← hτ τ w hw, h, map_zero]
    rw [zero_smul, add_zero] at h
    exact ⟨rfl, R.emb_injective (h.trans (map_zero _).symm)⟩
  have hξ0 : q₀ ≠ 0 := fun h => by simp [h] at hξ
  have hinj : Injective (D 0 + K) := (injective_iff_map_eq_zero _).2 fun w hw => by
    obtain ⟨v, hv⟩ := hKR w
    rw [add_apply, ← hv] at hw
    obtain ⟨w, rfl⟩ := hreg 0 w _ ((eq_neg_of_add_eq_zero_left hw).trans (map_neg _ _).symm)
    obtain ⟨w, τ, hw', rfl⟩ : ∃ (w' : U0) (τ : ℝ), q₀ (R.emb w') = 0 ∧ w' + τ • ξ = w :=
      ⟨w - q₀ (R.emb w) • ξ, q₀ (R.emb w), by simp [hξ], by simp⟩
    rw [hv, hP τ w hw', hD, ← map_add, map_eq_zero_iff _ R.tgt_injective] at hw
    obtain ⟨rfl, rfl⟩ := h0 τ w hw' (by
      rw [← hw, map_add, map_smul]
      module)
    simp
  have hbij : Bijective (D 1) := by
    have h1 : Injective (D 1) := (injective_iff_map_eq_zero _).2 fun w hw => by
      obtain ⟨w, rfl⟩ := hreg 1 w 0 (by rw [hw, map_zero])
      rw [hD, map_eq_zero_iff _ R.tgt_injective, one_smul] at hw
      rw [hA w hw, map_zero]
    have := (hF 1).1.finite_coker
    have h2 := (hF 1).2
    rw [LinearMap.index_of_injective h1, neg_eq_zero, Nat.cast_eq_zero, Module.finrank_zero_iff,
      Submodule.Quotient.subsingleton_iff] at h2
    exact ⟨h1, LinearMap.range_eq_top.1 h2⟩
  obtain ⟨_, ⟨m, hm, rfl⟩, n, q, v, hq, hv, c, C, hc, hC, hc0, hc1, hcI, hC1, hC0, h1⟩ :=
    exists_timedPath (A := D 0) (B := D 1 - D 0) (fun x => by rw [hDx]; exact hF x)
      (fun x w hw h => by
        rw [hDx] at hw
        obtain ⟨w, rfl⟩ := hreg x w 0 (by rw [hw, map_zero])
        rw [hG w fun ℓ hℓ => h ℓ (subset_span hℓ), map_zero])
      (fun x l hl h => hV x l (fun f hf => hl _ (mem_map_of_mem hf)) (by rwa [hDx] at h)) hK hinj
      (by rwa [add_sub_cancel]) hq₀ hξ0 (mem_map_of_mem hξA) (mem_map_of_mem hg)
  choose f hf hfv using hv
  obtain rfl : (fun j => R.tgt (f j)) = v := funext hfv
  refine ⟨m, hm, n, q, f, hq, hf, c, C, hc, hC, hc0, hc1, hcI, hC1, fun τ w hw => ?_,
    fun x τ w hw h => hw0 τ w hw (h1 x _ ?_)⟩
  · have h2 : K (R.emb (w + τ • ξ)) - q₀ (R.emb (w + τ • ξ)) • R.tgt g = R.tgt (P τ w) := by
      rw [hP τ w hw, hτ τ w hw, map_add R.tgt, map_smul R.tgt, add_sub_cancel_right]
    refine R.tgt_injective (Eq.trans ?_ ((hC0 _).trans h2))
    simp only [map_sum, map_smul]
  · have h2 := DFunLike.congr_fun (hDx (c x)) (R.emb (w + τ • ξ))
    rw [add_apply, smul_apply, hD (c x)] at h2
    rw [h2, hτ τ w hw, ← map_zero R.tgt, ← h]
    simp only [map_sum, map_smul, map_add]
    module

end Banach

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Type}

/-- The forms `h`, with coefficients that depend on the time `τ` and on the values of `w` at the
points `q`. -/
def timedTerm {k n : ℕ} (q : Fin k → S) (a : Fin k → E →L[ℝ] ℝ)
    (h : Fin n → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E) (B : ℝ × (Fin k → ℝ) →L[ℝ] Fin n → ℝ)
    (τ : ℝ) (w : S → E) (p : S) : EuclideanSpace ℝ (Fin 2) →L[ℝ] E :=
  ∑ l, B (τ, fun j => a j (w (q j))) l • h l p

variable [FiniteDimensional ℝ E] {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ, E) ∞ X] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X} {u : S → X}
  {I : S → E →L[ℝ] E} {Ω : S → E [⋀^Fin 3]→L[ℝ] ℂ}

/-- **Paths of operators for a curve with a node.**  Let `b₁ (w p₁) + b₂ (w p₂) = 0` for the normal
fields `w` that keep the node, let `F` be the change of the equation with the time, and let the
equation become injective without further terms when `A` is added.  Then the given equation for the
time and such fields is joined with one where `A` is added and the other terms depend on the time
only; it stays injective. -/
theorem exists_nodeOperatorPath [CompactSpace S] [Nonempty S] (hu : IsBorderedCurve J i u)
    (hI : IsNormalRotation J u I) (hΩ : IsRealVolume J i u Ω) {O : Set S} (hO : IsOpen O)
    (hne : ∀ p, (connectedComponent p ∩ O).Nonempty) {p₁ p₂ : S} {b₁ b₂ : E →L[ℝ] ℝ}
    (hb : ∃ w ∈ normalSections u i I, b₁ (w p₁) + b₂ (w p₂) ≠ 0)
    {A : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E}
    (hA : A ∈ bundlePotentials J u (fun p => -(I p).comp (I p)) ∧ tsupport A ⊆ O)
    (hA1 : ∀ w ∈ normalSections u i I,
      (∀ p, bundleOperator J u (fun p => -(I p).comp (I p)) A w p = 0) → w = 0)
    {F : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E}
    (hF : F ∈ bundleForms J u (fun p => -(I p).comp (I p)))
    {k₀ n₀ : ℕ} {q₀ : Fin k₀ → S} {a₀ : Fin k₀ → E →L[ℝ] ℝ}
    {h₀ : Fin n₀ → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E}
    (hq₀ : ∀ j, q₀ j ∈ (𝓡∂ 2).interior S ∧ ∀ b, a₀ j (curveDeriv u (q₀ j) b) = 0)
    (hh₀ : ∀ l, h₀ l ∈ bundleForms J u (fun p => -(I p).comp (I p)) ∧ tsupport (h₀ l) ⊆ O)
    {B₀ : ℝ × (Fin k₀ → ℝ) →L[ℝ] Fin n₀ → ℝ} (hB₀ : ∀ τ : ℝ, ∀ w ∈ normalSections u i I,
      b₁ (w p₁) + b₂ (w p₂) = 0 → (∀ p, bundleOperator J u (fun p => -(I p).comp (I p)) 0 w p +
        τ • F p + timedTerm q₀ a₀ h₀ B₀ τ w p = 0) → τ = 0 ∧ w = 0) :
    ∃ (k n : ℕ) (q : Fin k → S) (a : Fin k → E →L[ℝ] ℝ)
      (h : Fin n → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E),
      (∀ j, q j ∈ (𝓡∂ 2).interior S ∧ ∀ b, a j (curveDeriv u (q j) b) = 0) ∧
      (∀ l, h l ∈ bundleForms J u (fun p => -(I p).comp (I p)) ∧ tsupport (h l) ⊆ O) ∧
      ∃ (c : ℝ → ℝ) (B : ℝ → ℝ × (Fin k → ℝ) →L[ℝ] Fin n → ℝ), Continuous c ∧ Continuous B ∧
        c 0 = 0 ∧ c 1 = 1 ∧ (∀ x, c x ∈ Icc (0 : ℝ) 1) ∧ (∀ τ y, B 1 (τ, y) = B 1 (τ, 0)) ∧
        (∀ τ : ℝ, ∀ w ∈ normalSections u i I, b₁ (w p₁) + b₂ (w p₂) = 0 →
          timedTerm q a h (B 0) τ w = timedTerm q₀ a₀ h₀ B₀ τ w) ∧
        ∀ x, ∀ τ : ℝ, ∀ w ∈ normalSections u i I, b₁ (w p₁) + b₂ (w p₂) = 0 →
          (∀ p, bundleOperator J u (fun p => -(I p).comp (I p)) (fun p => c x • A p) w p +
            τ • F p + timedTerm q a h (B x) τ w p = 0) → τ = 0 ∧ w = 0 := by
  obtain ⟨hπ, hs, -⟩ := isSubbundle_normal hu hI
  rw [hs] at hb hA1 hB₀ ⊢
  have hker := neg_comp_apply_eq_zero_iff hI
  have hindex {A} := index_eq_zero (A := A) hu hI hΩ
  set π : S → E →L[ℝ] E := fun p => -(I p).comp (I p)
  obtain ⟨U0, T0, W, V, _, _, _, _, _, _, R, L, hU, hT, hL, -⟩ := exists_bundleRealisation hu hπ
  obtain rfl : U0 = sectionSpace hu π := SetLike.coe_injective hU
  obtain rfl : T0 = formSpace hu π := SetLike.coe_injective hT
  -- the operators with the term of order zero
  have hP (x : ℝ) : (fun p => x • A p) ∈ bundlePotentials J u π :=
    fun w hw => (formSpace hu π).smul_mem x (hA.1 w hw)
  have h0 : 0 ∈ bundlePotentials J u π := fun _ _ => (formSpace hu π).zero_mem
  let N := operatorMap hu hπ h0
  let T : sectionSpace hu π →ₗ[ℝ] formSpace hu π :=
    { toFun := fun w => ⟨fun p => A p (w.1 p), hA.1 w.1 w.2.1⟩
      map_add' := fun w w' => Subtype.ext (funext fun p => map_add (A p) _ _)
      map_smul' := fun c w => Subtype.ext (funext fun p => map_smul (A p) c _) }
  let D (x : ℝ) : W →L[ℝ] V := L ⟨_, hP x⟩
  have hN (x w) : operatorMap hu hπ (hP x) w = N w + x • T w := by
    refine Subtype.ext (funext fun p => ?_)
    change _ + (x • A p) (w.1 p) = _ + (0 : _ →L[ℝ] _) (w.1 p) + _
    simp [T]
  have hD (x w) : D x (R.emb w) = R.tgt (N w + x • T w) :=
    ((hL ⟨_, hP x⟩).1.comm w).trans (congrArg R.tgt (hN x w))
  have hDx (x : ℝ) : D 0 + x • (D 1 - D 0) = D x := by
    refine DFunLike.coe_injective ((denseRange_emb R (hL ⟨_, hP 0⟩).1 (hL ⟨_, hP 0⟩).2).equalizer
      (by fun_prop) (by fun_prop) (funext fun w => ?_))
    simp [hD]
  let T1 : Submodule ℝ (formSpace hu π) :=
    { carrier := {f | tsupport f.1 ⊆ O}
      add_mem' := fun {f g} hf hg => (tsupport_add f.1 g.1).trans (union_subset hf hg)
      zero_mem' := by simp
      smul_mem' := fun r f hf => (closure_mono (support_const_smul_subset r f.1)).trans hf }
  have hTO (w) : T w ∈ T1 := (closure_mono (support_subset_iff'.2 fun p hp => by
    simp [T, notMem_support.1 hp])).trans hA.2
  -- the functional of the node, and the motion with the time
  obtain ⟨lam, hlam⟩ : ∃ lam : W →L[ℝ] ℝ, ∀ w : sectionSpace hu π,
      lam (R.emb w) = b₁ (w.1 p₁) + b₂ (w.1 p₂) := by
    obtain ⟨ℓ₁, hℓ₁⟩ := R.exists_form (fun w => b₁ (w p₁)) ⟨_, _, rfl⟩
    obtain ⟨ℓ₂, hℓ₂⟩ := R.exists_form (fun w => b₂ (w p₂)) ⟨_, _, rfl⟩
    exact ⟨ℓ₁ + ℓ₂, fun w => by simp [← hℓ₁, ← hℓ₂]⟩
  have hlam0 {w : S → E} (hw : w ∈ bundleSections i u π) (h : ∀ p ∈ ({p₁, p₂} : Set S), w p = 0) :
      lam (R.emb ⟨w, hw⟩) = 0 := (hlam ⟨w, hw⟩).trans (by
    change b₁ (w p₁) + b₂ (w p₂) = 0
    rw [h p₁ (by simp), h p₂ (by simp), map_zero, map_zero, add_zero])
  obtain ⟨ξ, g₀, hξ, hg₀, hξF⟩ : ∃ (ξ : sectionSpace hu π) (g₀ : formSpace hu π),
      lam (R.emb ξ) = 1 ∧ g₀ ∈ T1 ∧ N ξ + g₀ = ⟨F, hF⟩ := by
    obtain ⟨w, hw, hw0⟩ := hb
    let w₁ : sectionSpace hu π := (b₁ (w p₁) + b₂ (w p₂))⁻¹ • ⟨w, hw⟩
    obtain ⟨w', hw', hwP, g, hg, hgO, hwg⟩ := exists_bundleOperator_add_eq_of_finite hu hπ h0 hO hne
      (P := {p₁, p₂}) (by simp) (⟨F, hF⟩ - N w₁ : formSpace hu π).2
    refine ⟨w₁ + ⟨w', hw'⟩, ⟨g, hg⟩, ?_, hgO, ?_⟩
    · rw [map_add, map_add, hlam0 hw' hwP, map_smul, map_smul, hlam, add_zero]
      exact inv_mul_cancel₀ hw0
    · rw [map_add, add_assoc, ← eq_sub_iff_add_eq']
      exact Subtype.ext (funext hwg)
  -- the given term of finite rank
  have hterm {k n : ℕ} (q : Fin k → S) (a) (h : Fin n → formSpace hu π) (B) (τ) (w : S → E) :
      timedTerm q a (fun l => (h l).1) B τ w = (∑ l, B (τ, fun j => a j (w (q j))) l • h l).1 :=
    funext fun p => by simp [timedTerm]
  choose ℓ hℓ using fun j => R.exists_form (fun w => a₀ j (w (q₀ j))) ⟨_, _, rfl⟩
  let f₀ (l) : formSpace hu π := ⟨h₀ l, (hh₀ l).1⟩
  let Y : W →L[ℝ] ℝ × (Fin k₀ → ℝ) := lam.prod (.pi fun j => ℓ j - a₀ j (ξ.1 (q₀ j)) • lam)
  let K₀ : W →L[ℝ] V := smulRight lam (R.tgt g₀) +
    ∑ l, smulRight (((ContinuousLinearMap.proj l).comp B₀).comp Y) (R.tgt (f₀ l))
  have hK₀ (w) : K₀ w = lam w • R.tgt g₀ + ∑ l, B₀ (Y w) l • R.tgt (f₀ l) := by
    simp only [K₀, add_apply, sum_apply, ContinuousLinearMap.smulRight_apply]
    rfl
  have hlG : lam ∈ span ℝ (insert lam (pointFunctionals R)) := subset_span (.inl rfl)
  obtain ⟨m, hm, n, q, f, hq, hf, c, C, hc, hC, hc0, hc1, hcI, hC1, hC0, hinj⟩ :=
    exists_realisedPath R hDx hD (G := insert lam (pointFunctionals R)) (T1 := T1) (q₀ := lam)
      (K := K₀) (P := fun τ w => ∑ l, B₀ (τ, fun j => a₀ j (w.1 (q₀ j))) l • f₀ l)
      (fun x => ⟨(hL ⟨_, hP x⟩).2, hindex (hP x) hs.symm rfl R (hL ⟨_, hP x⟩).1 (hL ⟨_, hP x⟩).2⟩)
      (fun x => (hL ⟨_, hP x⟩).1.regular)
      (fun w h => eq_zero_of_forall_mem_pointFunctionals hker fun ℓ hℓ => h ℓ (.inr hℓ)) (.inl rfl)
      (fun x l hl h => by
        obtain ⟨r, ℓ, hℓ, hr⟩ := mem_span_insert.1 h
        obtain ⟨P, hP', hPl⟩ :=
          exists_finite_of_mem_span (fun ℓ => exists_finite_of_mem_pointFunctionals) hℓ
        refine DFunLike.coe_injective (R.denseRange_tgt.equalizer l.continuous continuous_const
          (funext fun f => ?_))
        obtain ⟨w, hw, hwP, g, hg, hgO, hwg⟩ := exists_bundleOperator_add_eq_of_finite hu hπ (hP x)
          hO hne (P := {p₁, p₂} ∪ P) (.union (by simp) hP') f.2
        have h1 : R.tgt f = D x (R.emb ⟨w, hw⟩) + R.tgt ⟨g, hg⟩ := by
          rw [hD, ← hN, ← map_add]
          exact congrArg R.tgt (Subtype.ext (funext fun p => (hwg p).symm))
        have h2 := DFunLike.congr_fun hr (R.emb ⟨w, hw⟩)
        rw [add_apply, smul_apply, hlam0 hw fun p hp => hwP p (.inl hp),
          hPl _ fun p hp => hwP p (.inr hp)] at h2
        rw [comp_apply, h1, map_add, hl _ hgO]
        simpa using h2)
      (fun w hw => Subtype.ext (hA1 w w.2 fun p => by
        refine Eq.trans ?_ (congrFun (congrArg Subtype.val hw) p)
        simp [N, T, operatorMap, bundleOperator])) hξ (hTO ξ) hg₀
      (add_mem (smulRight_mem_finiteRank hlG (mem_map_of_mem hg₀)) (sum_mem fun l _ =>
        smulRight_mem_finiteRank (comp_prod_pi_mem hlG (fun j => sub_mem (subset_span (.inr
          ⟨_, (hq₀ j).1, _, (hq₀ j).2, fun w => (hℓ j w).symm⟩)) (smul_mem _ _ hlG)) _)
            (mem_map_of_mem (hh₀ l).2)))
      (fun w => ⟨lam w • g₀ + ∑ l, B₀ (Y w) l • f₀ l, by simp [hK₀]⟩)
      (fun τ w hw => by
        have h1 : lam (R.emb (w + τ • ξ)) = τ := by simp [hw, hξ]
        have h2 : Y (R.emb (w + τ • ξ)) = (τ, fun j => a₀ j (w.1 (q₀ j))) :=
          Prod.ext h1 (funext fun j => by
            simp [Y, hw, hξ, ← hℓ]
            ring)
        rw [hK₀, h1, h2, map_add, map_sum, add_comm]
        simp only [map_smul])
      (fun τ w hw h => by
        refine (hB₀ τ w w.2 (by rw [← hlam, hw]) fun p => ?_).imp_right fun h => Subtype.ext h
        rw [hξF] at h
        refine Eq.trans ?_ (congrFun (congrArg Subtype.val h) p)
        rw [hterm q₀ a₀ f₀]
        rfl)
  have hG (j) : ∃ p ∈ (𝓡∂ 2).interior S, ∃ a : E →L[ℝ] ℝ, (∀ b, a (curveDeriv u p b) = 0) ∧
      ∃ r : ℝ, ∀ (w : sectionSpace hu π) (τ : ℝ), lam (R.emb w) = 0 →
        q j (R.emb (w + τ • ξ)) = a (w.1 p) + r * τ := by
    rcases hq j with h | ⟨p, hp, a, ha, h⟩
    · obtain ⟨p, hp⟩ := ((𝓡∂ 2).dense_interior (M := S)).nonempty
      exact ⟨p, hp, 0, by simp, 1, fun w τ hw => by simp [h, hw, hξ]⟩
    · exact ⟨p, hp, a, ha, a (ξ.1 p), fun w τ hw => (h _).trans (by simp [mul_comm])⟩
  choose p hp a ha r hr using hG
  obtain ⟨B, hB, hB'⟩ := exists_coefficients hc hC r
  have key (x τ : ℝ) (w : sectionSpace hu π) (hw : lam (R.emb w) = 0) :
      ∑ l, B x (τ, fun j => a j (w.1 (p j))) l • (Fin.cons m f : Fin (n + 1) → _) l =
        (c x * τ) • m + ∑ j, (C x j * q j (R.emb (w + τ • ξ))) • f j := by
    rw [hB', Fin.sum_univ_succ]
    simp only [hr _ w τ hw]
    rfl
  refine ⟨n, n + 1, p, a, fun l => ((Fin.cons m f : Fin (n + 1) → formSpace hu π) l).1,
    fun j => ⟨hp j, ha j⟩, Fin.cases ⟨m.2, hm⟩ fun j => ⟨(f j).2, hf j⟩, c, B, hc, hB, hc0, hc1,
    hcI, fun τ y => by simp [hB', hC1], fun τ w hw hw' => ?_, fun x τ w hw hw' h => ?_⟩
  · have h1 := (hlam ⟨w, hw⟩).trans hw'
    rw [hterm, hterm q₀ a₀ f₀, ← hC0 τ ⟨w, hw⟩ h1, key 0 τ ⟨w, hw⟩ h1, hc0, zero_mul, zero_smul,
      zero_add]
  · have h1 := (hlam ⟨w, hw⟩).trans hw'
    refine (hinj x τ ⟨w, hw⟩ h1 (Subtype.ext (funext fun p => ?_))).imp_right (congrArg Subtype.val)
    rw [← key x τ ⟨w, hw⟩ h1, hξF, ← hN]
    refine Eq.trans ?_ (h p)
    rw [hterm]
    rfl

end BareCurves
