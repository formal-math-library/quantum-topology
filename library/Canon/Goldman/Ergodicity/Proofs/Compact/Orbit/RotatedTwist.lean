/-
The twist along the curve through two handles, read in a rotated marking, as a motion in a box.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.HandleDifferential
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.MotionsKeep

/-!
# The twist of a rotated handle in a box

Read a handle `(a, b)` in the marking with the letters `a' = (a b a⁻¹) a⁻¹ (a b a⁻¹)⁻¹`,
`b' = a b⁻¹ a⁻¹`, which has the same commutator.  With a neighbouring handle `(c, d)` the sewing
curve of the new marking is `y = b'⁻¹ c d c⁻¹ = (a b a⁻¹) (c d c⁻¹)`.  Its twist flows, pulled
back to a box of parameters, are motions that keep an invariant set of classes up to null sets;
along a vector `ζ` fixed by `y` they move the commutator of `(a, b)` at the rate
`Ad ⁅a, b⁆ (ζ - Ad b' ζ)`, that of `(c, d)` at the opposite of `ζ - Ad b' ζ`, and no other.

## Main results

* `Goldman.CompactErgodicity.Orbit.rightLogDeriv_commutator_sewingTwist`: the rates.
* `Goldman.CompactErgodicity.Orbit.exists_rotatedTwist_curve`: the motion and its rates.
* `Goldman.CompactErgodicity.Orbit.exists_rotatedTwist`: it keeps invariant sets up to null sets.
* `Goldman.CompactErgodicity.Orbit.exists_chartAd_field_eq`: at a regular `y` the vectors `ζ` of the
  motions are all that it fixes.
-/

open Filter Function MeasureTheory Set LieGroup LieGroup.ChartCalculus
open CharacterVariety (HomConj)
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator commutatorElement

noncomputable section

universe u

namespace Goldman.CompactErgodicity.Orbit

section Rates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]

/-- **The rates of the sewing twist.**  Along the twist `(a k, k⁻¹ b k, k⁻¹ c, d)` by a
one-parameter group `k` with velocity `ζ` fixed by `b⁻¹ c d c⁻¹` the two commutators move at the
rates `Ad ⁅a, b⁆ (ζ - Ad b ζ)` and `-(ζ - Ad b ζ)`. -/
theorem rightLogDeriv_commutator_sewingTwist {a b c d : G} {ζ : E} {k : ℝ → G}
    (hk : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ k 0) (hk0 : k 0 = 1)
    (hkd : rightLogDeriv 𝓘(ℝ, E) k 0 1 = ζ)
    (hy : chartAd 𝓘(ℝ, E) (b⁻¹ * c * d * c⁻¹) ζ = ζ) :
    rightLogDeriv 𝓘(ℝ, E) (fun t => ⁅a * k t, (k t)⁻¹ * b * k t⁆) 0 1 =
        chartAd 𝓘(ℝ, E) ⁅a, b⁆ (ζ - chartAd 𝓘(ℝ, E) b ζ) ∧
      rightLogDeriv 𝓘(ℝ, E) (fun t => ⁅(k t)⁻¹ * c, d⁆) 0 1 =
        -(ζ - chartAd 𝓘(ℝ, E) b ζ) := by
  have hAd : ∀ (x y : G) v, chartAd 𝓘(ℝ, E) (x * y) v =
      chartAd 𝓘(ℝ, E) x (chartAd 𝓘(ℝ, E) y v) := fun x y v => by rw [chartAd_mul]; rfl
  have hinv : rightLogDeriv 𝓘(ℝ, E) (fun t => (k t)⁻¹) 0 1 = -ζ := by
    have h := DFunLike.congr_fun (rightLogDeriv_mul 𝓘(ℝ, E) hk.inv hk) (1 : ℝ)
    simp only [inv_mul_cancel, rightLogDeriv_const, zero_apply, add_apply,
      ContinuousLinearMap.comp_apply, hk0, inv_one, chartAd_one, ContinuousLinearMap.id_apply,
      hkd] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  have hka : rightLogDeriv 𝓘(ℝ, E) (fun t => a * k t) 0 1 = chartAd 𝓘(ℝ, E) a ζ := by
    simp [rightLogDeriv_mul 𝓘(ℝ, E) contMDiffAt_const hk, hkd]
  have hkb : rightLogDeriv 𝓘(ℝ, E) (fun t => (k t)⁻¹ * b * k t) 0 1 =
      -ζ + chartAd 𝓘(ℝ, E) b ζ := by
    rw [rightLogDeriv_mul 𝓘(ℝ, E) (x := fun t => (k t)⁻¹ * b) (y := k)
      (hk.inv.mul contMDiffAt_const) hk]
    simp [rightLogDeriv_mul_const 𝓘(ℝ, E) hk.inv, hinv, hk0, hkd]
  have hcd : chartAd 𝓘(ℝ, E) (c * d * c⁻¹) ζ = chartAd 𝓘(ℝ, E) b ζ := by
    conv_rhs => rw [← hy, ← hAd]
    congr 2
    group
  constructor
  · rw [rightLogDeriv_commutator (a := fun t => a * k t) (b := fun t => (k t)⁻¹ * b * k t)
      (contMDiffAt_const.mul hk) ((hk.inv.mul contMDiffAt_const).mul hk), hka, hkb]
    simp only [hk0, mul_one, inv_one, one_mul, handleMap, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.id_apply,
      chartAdRep_apply, map_add, map_sub, map_neg]
    simp only [← hAd, commutatorElement_def, inv_mul_cancel_right]
    abel
  · rw [rightLogDeriv_commutator (a := fun t => (k t)⁻¹ * c) (b := fun _ => d)
      (hk.inv.mul contMDiffAt_const) contMDiffAt_const,
      rightLogDeriv_mul_const 𝓘(ℝ, E) hk.inv, hinv, rightLogDeriv_const]
    simp only [hk0, inv_one, one_mul, handleMap, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.id_apply,
      chartAdRep_apply, zero_apply, map_zero, map_neg, add_zero, hcd]

/-- At a regular value of `y = (a b a⁻¹) (c d c⁻¹)` every vector fixed by `y` is the conjugate by
`c` of a value of a field that fills the vectors fixed by regular elements. -/
theorem exists_chartAd_field_eq {F : G → E → E}
    (hF : ∀ k : G, (∀ x y, chartAd 𝓘(ℝ, E) k x = x → chartAd 𝓘(ℝ, E) k y = y →
      structureForm 𝓘(ℝ, E) G x y = 0) → ∀ x, chartAd 𝓘(ℝ, E) k x = x → ∃ w, F k w = x)
    {a b c d : G} (hy : ∀ x y, chartAd 𝓘(ℝ, E) (a * b * a⁻¹ * (c * d * c⁻¹)) x = x →
      chartAd 𝓘(ℝ, E) (a * b * a⁻¹ * (c * d * c⁻¹)) y = y → structureForm 𝓘(ℝ, E) G x y = 0)
    {ζ : E} (hζ : chartAd 𝓘(ℝ, E) (a * b * a⁻¹ * (c * d * c⁻¹)) ζ = ζ) :
    ∃ v, chartAd 𝓘(ℝ, E) c (F (c⁻¹ * (a * b * a⁻¹) * c * d) v) = ζ := by
  set κ := c⁻¹ * (a * b * a⁻¹) * c * d
  set y := a * b * a⁻¹ * (c * d * c⁻¹)
  have hy' : y = c * κ * c⁻¹ := by simp only [y, κ]; group
  have hAd : ∀ (k k' : G) X, chartAd 𝓘(ℝ, E) k (chartAd 𝓘(ℝ, E) k' X) =
      chartAd 𝓘(ℝ, E) (k * k') X := fun k k' X => by rw [chartAd_mul]; rfl
  have hto : ∀ {x}, chartAd 𝓘(ℝ, E) κ x = x →
      chartAd 𝓘(ℝ, E) y (chartAd 𝓘(ℝ, E) c x) = chartAd 𝓘(ℝ, E) c x := fun {x} hx => by
    rw [hAd, hy', inv_mul_cancel_right, ← hAd, hx]
  have hκ : chartAd 𝓘(ℝ, E) κ (chartAd 𝓘(ℝ, E) c⁻¹ ζ) = chartAd 𝓘(ℝ, E) c⁻¹ ζ := by
    conv_rhs => rw [← hζ, hAd]
    rw [hAd, hy', mul_assoc c, inv_mul_cancel_left]
  obtain ⟨v, hv⟩ := hF κ (fun x z hx hz => by
    have h := hy _ _ (hto hx) (hto hz)
    rw [← chartAd_structureForm] at h
    simpa [hAd] using congrArg (chartAd 𝓘(ℝ, E) c⁻¹) h) _ hκ
  exact ⟨v, by rw [hv, chartAd_apply_inv]⟩

end Rates

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type u} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] {π : Type} [Group π] {g : ℕ}
  (e : π ≃* SurfaceGroup g) (B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
  {Bc : E →L[ℝ] E →L[ℝ] ℝ} (hBc : ∀ X Y, Bc X Y = B X Y) {c : π × π →₀ ℤ}
  (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
  (hsym : ∀ a b : E, Bc a b = Bc b a) (hpos : ∀ a : E, a ≠ 0 → 0 < Bc a a) (hg : 2 ≤ g)
  (hcyc : ∀ h : π → ℝ, ∑ ab ∈ c.support, (c ab : ℝ) * (h ab.1 + h ab.2 - h (ab.1 * ab.2)) = 0)
  {ν : letI : TopologicalSpace (HomConj π G) := homConjTopology π G
    @Measure (HomConj π G) (borel (HomConj π G))}
  (hν : IsLiouvilleMeasure 𝓘(ℝ, E) B c (centralLocus π G) ν)
  (hval : ∀ e : π ≃* SurfaceGroup g, ∃ r : ℝ, r ≠ 0 ∧
    ∀ f : π → π → ℝ, (∀ a b d, f b d + f a (b * d) = f (a * b) d + f a b) → f 1 1 = 0 →
      ∑ ab ∈ c.support, (c ab : ℝ) * f ab.1 ab.2 =
        r * handleSum (surfaceA g) (surfaceB g) fun a b => f (e.symm a) (e.symm b))
  (hfin : ν univ < ⊤)
  (hsq : letI := homConjTopology π G
    letI : MeasurableSpace (HomConj π G) := borel _
    ∀ β : MulAut π, ν.map (HomConj.comap (β * β)) = ν)
  {N : ℕ} {ι : G →* Matrix (Fin N) (Fin N) ℂ} (hι : Continuous ι) (hinj : Injective ι)
  (hu : ∀ a, ι a ∈ Matrix.unitaryGroup (Fin N) ℂ) (A : Set (HomConj π G))
  {Λ : Matrix (Fin N) (Fin N) ℂ → E →L[ℝ] E}
  (hΛ : ∀ k w, chartAd 𝓘(ℝ, E) k (Λ (ι k) w) = Λ (ι k) w) (hΛa : AnalyticOnNhd ℝ Λ univ)

variable {U K : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [MeasurableSpace U] [BorelSpace U] [NormedAddCommGroup K] [NormedSpace ℝ K]
  [FiniteDimensional ℝ K] [MeasurableSpace K] [BorelSpace K]
  (μ : Measure (U × K)) [μ.IsAddHaarMeasure] {O : Set (U × K)} (hO : IsOpen O)
  {τ : U × K → (π →* G)}
  (hτ : ∀ z ∈ O, ∀ γ, ContMDiffAt 𝓘(ℝ, U × K) 𝓘(ℝ, E) ∞ (fun q => τ q γ) z)
  (hfull : ∀ z ∈ O, ∀ u : π → E, (∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (τ z a) (u b)) →
    ∃ v, ∀ γ, u γ = rightLogDeriv 𝓘(ℝ, E) (fun q => τ q γ) z v)
  {M : Fin g → K → G}
  (hM : ∀ z ∈ O, ∀ i, ⁅genValues e (τ z) (.inl i), genValues e (τ z) (.inr i)⁆ = M i z.2)
  {W : Set (Fin g ⊕ Fin g → Matrix (Fin N) (Fin N) ℂ)} (hW : IsOpen W)
  {χ : (Fin g ⊕ Fin g → Matrix (Fin N) (Fin N) ℂ) → U × K} (hχ : AnalyticOnNhd ℝ χ W)
  (hτW : ∀ z ∈ O, (fun s => ι (genValues e (τ z) s)) ∈ W ∧
    χ (fun s => ι (genValues e (τ z) s)) = z)
  (hWτ : ∀ ψ : π →* G, (fun s => ι (genValues e ψ s)) ∈ W →
    τ (χ fun s => ι (genValues e ψ s)) = ψ)

include hι hinj hu hΛ hΛa hO hτ hM hW hχ hτW hWτ in
omit [ConnectedSpace G] [MeasurableSpace U] [BorelSpace U] [MeasurableSpace K]
  [BorelSpace K] in
/-- **The twist of a rotated handle and its rates.**  For neighbouring handles `i, j` and `v : E`
there are a marking `e'` with the same commutators and a motion `s` of the parameters that reads
the twist flow along the curve through the handles in `e'`; with `(a, b)`, `(c, d)` the values in
`e` its rates in the commutators are those of the vector `ζ = Ad c (Λ (c⁻¹ (a b a⁻¹) c d) v)`. -/
theorem exists_rotatedTwist_curve (p : {p : Fin g × Fin g // (p.2 : ℕ) = p.1 + 1}) (v : E) :
    ∃ (e' : π ≃* SurfaceGroup g) (s : ℝ × (U × K) → U × K) (ψ : ℝ → U × K → (π →* G)),
      (∀ (φ : π →* G) l, ⁅genValues e' φ (.inl l), genValues e' φ (.inr l)⁆ =
        ⁅genValues e φ (.inl l), genValues e φ (.inr l)⁆) ∧
      (∀ (φ : π →* G) l, let a := genValues e φ (.inl l); let b := genValues e φ (.inr l)
        (genValues e' φ (.inl l), genValues e' φ (.inr l)) = if l = p.1.1 then
          (a * b * a⁻¹ * a⁻¹ * (a * b * a⁻¹)⁻¹, a * b⁻¹ * a⁻¹) else (a, b)) ∧
      (∀ t z, ι ∘ genValues e' (ψ t z) = pairFlow (repDeriv ι) (fun w M => Λ M w) (p, 4, v) t
        (ι ∘ genValues e' (τ z))) ∧
      (∀ z, ψ 0 z = τ z) ∧
      (∀ t z, s (t, z) = χ fun k => ι (genValues e (ψ t z) k)) ∧
      ∀ x ∈ O, ContDiffAt ℝ 1 s (0, x) ∧ (∀ᶠ z in 𝓝 x, s (0, z) = z) ∧
        DifferentiableAt ℝ (fun t => fun k => ι (genValues e (ψ t x) k)) 0 ∧
        (∀ᶠ q in 𝓝 ((0 : ℝ), x), τ (s q) = ψ q.1 q.2 ∧ q.2 ∈ O) ∧
        let a := genValues e (τ x) (.inl p.1.1)
        let b := genValues e (τ x) (.inr p.1.1)
        let c := genValues e (τ x) (.inl p.1.2)
        let d := genValues e (τ x) (.inr p.1.2)
        let ζ := chartAd 𝓘(ℝ, E) c (Λ (ι (c⁻¹ * (a * b * a⁻¹) * c * d)) v)
        let ξ := (fderiv ℝ s (0, x) (1, 0)).2
        rightLogDeriv 𝓘(ℝ, E) (M p.1.1) x.2 ξ =
            chartAd 𝓘(ℝ, E) ⁅a, b⁆ (ζ - chartAd 𝓘(ℝ, E) (a * b⁻¹ * a⁻¹) ζ) ∧
          rightLogDeriv 𝓘(ℝ, E) (M p.1.2) x.2 ξ =
            -(ζ - chartAd 𝓘(ℝ, E) (a * b⁻¹ * a⁻¹) ζ) ∧
          ∀ l, l ≠ p.1.1 → l ≠ p.1.2 → rightLogDeriv 𝓘(ℝ, E) (M l) x.2 ξ = 0 := by
  have hne : p.1.2 ≠ p.1.1 := (fst_ne_snd p).symm
  -- the rotated marking
  obtain ⟨e₁, hA₁, hB₁, ho₁⟩ := exists_secondCurve_equiv e p.1.1
  obtain ⟨e', hA₂, hB₂, ho₂⟩ := exists_secondCurve_equiv e₁ p.1.1
  have hgl : ∀ (ψ : π →* G) l, genValues e ψ (.inl l) = ψ (e.symm (surfaceA g l)) ∧
      genValues e ψ (.inr l) = ψ (e.symm (surfaceB g l)) := fun ψ l => ⟨rfl, rfl⟩
  have hgl' : ∀ (ψ : π →* G) l, genValues e' ψ (.inl l) = ψ (e'.symm (surfaceA g l)) ∧
      genValues e' ψ (.inr l) = ψ (e'.symm (surfaceB g l)) := fun ψ l => ⟨rfl, rfl⟩
  have hrot : ∀ ψ : π →* G, genValues e' ψ (.inr p.1.1) =
      genValues e ψ (.inl p.1.1) * (genValues e ψ (.inr p.1.1))⁻¹ *
        (genValues e ψ (.inl p.1.1))⁻¹ := fun ψ => by
    simp only [hgl, hgl', hB₂, hA₁, map_mul, map_inv]
    group
  have hsame : ∀ (ψ : π →* G) l, l ≠ p.1.1 →
      genValues e' ψ (.inl l) = genValues e ψ (.inl l) ∧
        genValues e' ψ (.inr l) = genValues e ψ (.inr l) := fun ψ l hl => by
    simp [hgl, hgl', ho₂ l hl, ho₁ l hl]
  have hcom : ∀ (ψ : π →* G) l, ⁅genValues e' ψ (.inl l), genValues e' ψ (.inr l)⁆ =
      ⁅genValues e ψ (.inl l), genValues e ψ (.inr l)⁆ := fun ψ l => by
    rcases eq_or_ne l p.1.1 with rfl | hl
    · simp only [hgl, hgl', hA₂, hB₂, hA₁, hB₁, map_mul, map_inv, commutatorElement_def]
      group
    · rw [(hsame ψ l hl).1, (hsame ψ l hl).2]
  obtain ⟨Φ, hΦ, hΦ0, -, -, hΦs⟩ := exists_pairMotion hι hinj hu e' hΛ hΛa
  -- the motion
  let w : ℝ → List (({p : Fin g × Fin g // (p.2 : ℕ) = p.1 + 1} × (Fin 5 × E)) × ℝ) :=
    fun t => [((p, 4, v), t)]
  let F : ℝ × (U × K) → Fin g ⊕ Fin g → Matrix (Fin N) (Fin N) ℂ :=
    fun q s => ι (genValues e (Φ (w q.1) (τ q.2)) s)
  have hw0 : ∀ ψ, Φ (w 0) ψ = ψ := fun ψ => genValues_injective e' (hinj.comp_left (by
    simp [hΦ, w, pairFlow_zero]))
  have hval' : ∀ (φ : π →* G) l, let a := genValues e φ (.inl l); let b := genValues e φ (.inr l)
      (genValues e' φ (.inl l), genValues e' φ (.inr l)) = if l = p.1.1 then
        (a * b * a⁻¹ * a⁻¹ * (a * b * a⁻¹)⁻¹, a * b⁻¹ * a⁻¹) else (a, b) := fun φ l => by
    rcases eq_or_ne l p.1.1 with rfl | hl
    · simp only [↓reduceIte, hrot]
      simp only [hgl, hgl', hA₂, hA₁, hB₁, map_mul, map_inv]
    · simp [hl, hsame φ l hl]
  refine ⟨e', fun q => χ (F q), fun t z => Φ (w t) (τ z), hcom, hval',
    fun t z => by simp [hΦ, w], fun z => hw0 _, fun t z => rfl, fun x hx => ?_⟩
  have hsm : ∀ γ, ContMDiffAt 𝓘(ℝ, ℝ × (U × K)) 𝓘(ℝ, E) ∞
      (fun q => Φ (w q.1) (τ q.2) γ) (0, x) := fun γ => by
    simpa [w] using hΦs 1 (fun _ => (p, 4, v)) (fun q _ => q.1) (fun q : ℝ × (U × K) => τ q.2)
      (0, x) (contDiffAt_pi.2 fun _ => contDiffAt_fst)
      (fun γ => (hτ x hx γ).comp ((0 : ℝ), x) (f := Prod.snd)
        contDiffAt_snd.contMDiffAt) γ
  have hF : ContDiffAt ℝ ∞ F (0, x) :=
    contDiffAt_pi.2 fun s => ((contMDiff_rep hι _).comp ((0 : ℝ), x) (hsm _)).contDiffAt
  have hF0 : ∀ z, F (0, z) = fun s => ι (genValues e (τ z) s) := fun z => by simp [F, hw0]
  have hFW : ∀ᶠ q in 𝓝 ((0 : ℝ), x), F q ∈ W ∧ q.2 ∈ O :=
    (hF.continuousAt.eventually (hW.mem_nhds (hF0 x ▸ (hτW x hx).1))).and
      (continuousAt_snd.eventually (hO.mem_nhds hx))
  have hs : ContDiffAt ℝ ∞ (fun q => χ (F q)) (0, x) :=
    ContDiffAt.comp ((0 : ℝ), x) (g := χ)
      (hχ _ (hF0 x ▸ (hτW x hx).1)).contDiffAt hF
  refine ⟨hs.of_le (by simp), ?_, ?_, ?_, ?_⟩
  · filter_upwards [hO.mem_nhds hx] with z hz
    rw [hF0, (hτW z hz).2]
  · exact (hF.differentiableAt (by simp)).comp (0 : ℝ) (f := fun t : ℝ => (t, x))
      (differentiableAt_id.prodMk (differentiableAt_const x))
  · exact hFW.mono fun q hq => ⟨hWτ _ hq.1, hq.2⟩
  intro a b c d ζ ξ
  -- the values along the motion through `x`
  obtain ⟨ex, hex, hexs, hex0, -, -, -, hexd⟩ := exists_smooth_exponential (E := E) hι hinj
  set y := genValues e' (τ x) with hy
  have hya : y (.inr p.1.1) = a * b⁻¹ * a⁻¹ := hrot _
  have hyc : y (.inl p.1.2) = c := (hsame _ _ hne).1
  have hyd : y (.inr p.1.2) = d := (hsame _ _ hne).2
  have hκ : c⁻¹ * (a * b * a⁻¹) * c * d =
      (y (.inl p.1.2))⁻¹ * (y (.inr p.1.1))⁻¹ * y (.inl p.1.2) * y (.inr p.1.2) := by
    rw [hya, hyc, hyd]
    group
  have hζfix : chartAd 𝓘(ℝ, E) ((y (.inr p.1.1))⁻¹ * c * d * c⁻¹) ζ = ζ := by
    have h1 : ∀ (k k' : G) X, chartAd 𝓘(ℝ, E) k (chartAd 𝓘(ℝ, E) k' X) =
        chartAd 𝓘(ℝ, E) (k * k') X := fun k k' X => by rw [chartAd_mul]; rfl
    have h2 : (y (.inr p.1.1))⁻¹ * c * d * c⁻¹ * c = c * (c⁻¹ * (a * b * a⁻¹) * c * d) := by
      rw [hya]
      group
    simp only [ζ, h1, h2]
    rw [← h1, hΛ]
  have hk : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t : ℝ => ex (t • ζ)) 0 :=
    (hexs _).comp (0 : ℝ) (contDiff_id.smul contDiff_const).contDiffAt.contMDiffAt
  have hvals : ∀ t, genValues e' (Φ (w t) (τ x)) = update (update (update y (.inl p.1.1)
      (y (.inl p.1.1) * ex (t • ζ))) (.inr p.1.1) ((ex (t • ζ))⁻¹ * y (.inr p.1.1) * ex (t • ζ)))
      (.inl p.1.2) ((ex (t • ζ))⁻¹ * y (.inl p.1.2)) := fun t => by
    refine hinj.comp_left (Eq.trans ?_
      (withPair_twistBy_comp ι (fun k => star_rep hu k) (fst_ne_snd p) y (ex (t • ζ)) 4))
    show ι ∘ _ = _
    rw [hΦ, hex, map_smul, repDeriv_chartAd hι, show ι c⁻¹ = star (ι c) from (star_rep hu c).symm]
    simp only [w, List.foldr_cons, List.foldr_nil, pairFlow, twistFlow]
    have hcurve : curve 4 (pairValues p.1 (ι ∘ y)) = ι (c⁻¹ * (a * b * a⁻¹) * c * d) := by
      rw [hκ]
      simp [curve, pairValues, star_rep hu]
    have hframe : frame 4 (pairValues p.1 (ι ∘ y)) = ι c := by
      simp [frame, pairValues, hyc]
    rw [← hy, hcurve, hframe]
  -- the commutators move as the values do
  have hline : HasDerivAt (fun t : ℝ => χ (F (t, x))) (fderiv ℝ (fun q => χ (F q)) (0, x) (1, 0))
      0 := (hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    (f := fun t : ℝ => (t, x)) 0 ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) x))
  have hx0 : χ (F (0, x)) = x := by rw [hF0, (hτW x hx).2]
  have hrate : ∀ l, rightLogDeriv 𝓘(ℝ, E) (M l) x.2 ξ = rightLogDeriv 𝓘(ℝ, E) (fun t =>
      ⁅genValues e' (Φ (w t) (τ x)) (.inl l), genValues e' (Φ (w t) (τ x)) (.inr l)⁆) 0 1 := by
    intro l
    have hnhds : ∀ᶠ m in 𝓝 x.2, (x.1, m) ∈ O :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually (hO.mem_nhds hx)
    have hg1 : ∀ γ, ContMDiffAt 𝓘(ℝ, K) 𝓘(ℝ, E) ∞ (fun m => τ (x.1, m) γ) x.2 := fun γ =>
      (hτ x hx γ).comp x.2 (f := fun m => (x.1, m))
        (contDiffAt_const.prodMk contDiffAt_id).contMDiffAt
    have hMs : ContMDiffAt 𝓘(ℝ, K) 𝓘(ℝ, E) ∞ (M l) x.2 := by
      refine ContMDiffAt.congr_of_eventuallyEq ?_ (hnhds.mono fun m hm => (hM _ hm l).symm)
      simp only [commutatorElement_def]
      exact (((hg1 _).mul (hg1 _)).mul (hg1 _).inv).mul (hg1 _).inv
    have hcurve : (fun t : ℝ => M l (χ (F (t, x))).2) =ᶠ[𝓝 0] fun t =>
        ⁅genValues e' (Φ (w t) (τ x)) (.inl l), genValues e' (Φ (w t) (τ x)) (.inr l)⁆ := by
      have h1 : Tendsto (fun t : ℝ => (t, x)) (𝓝 0) (𝓝 ((0 : ℝ), x)) :=
        (continuous_id.prodMk continuous_const).tendsto' _ _ rfl
      have h2 : ∀ᶠ t : ℝ in 𝓝 0, χ (F (t, x)) ∈ O := by
        have := hline.continuousAt.eventually (hx0.symm ▸ hO.mem_nhds hx)
        exact this
      filter_upwards [h1.eventually hFW, h2] with t htW htO
      rw [← hM _ htO l, hWτ _ htW.1, hcom]
    have hd := hline.hasFDerivAt.snd
    rw [← rightLogDeriv_congr 𝓘(ℝ, E) hcurve,
      rightLogDeriv_comp 𝓘(ℝ, E) (f := fun t : ℝ => (χ (F (t, x))).2) (by rw [hx0]; exact hMs)
        hd.differentiableAt, ContinuousLinearMap.comp_apply, hd.fderiv, hx0]
    simp [ξ]
  have hab : ⁅a, b⁆ = ⁅y (.inl p.1.1), y (.inr p.1.1)⁆ := (hcom _ _).symm
  have hrates := rightLogDeriv_commutator_sewingTwist (a := y (.inl p.1.1))
    (b := y (.inr p.1.1)) (c := c) (d := d) hk (by simp [hex0]) (hexd ζ) hζfix
  refine ⟨?_, ?_, fun l h₁ h₂ => ?_⟩
  · rw [hrate, hab, ← hya]
    simpa [hvals, update, hne, hne.symm] using hrates.1
  · rw [hrate, ← hya]
    simpa [hvals, update, hne, hne.symm, hyc, hyd] using hrates.2
  · rw [hrate]
    simp [hvals, update, h₁, h₂]

include hBc hB hsym hpos hg hcyc hν hval hfin hsq hι hinj hu hΛ hΛa hO hτ hfull hM hW hχ hτW hWτ in
/-- **The twist of a rotated handle in a box.**  For neighbouring handles `i, j` with values
`(a, b)`, `(c, d)` and `v : E` there is a motion of the parameters, starting at the identity and
keeping the classes of an invariant set up to null sets, whose rates in the commutators are those
of the vector `ζ = Ad c (Λ (c⁻¹ (a b a⁻¹) c d) v)` fixed by `(a b a⁻¹) (c d c⁻¹)`. -/
theorem exists_rotatedTwist
    (hA : letI := homConjTopology π G; MeasurableSet[borel (HomConj π G)] A)
    (hAinv : letI := homConjTopology π G; letI : MeasurableSpace (HomConj π G) := borel _
      ∀ β : MulAut π, HomConj.comap (β * β) ⁻¹' A =ᵐ[ν] A)
    (p : {p : Fin g × Fin g // (p.2 : ℕ) = p.1 + 1}) (v : E) :
    ∃ s : ℝ × (U × K) → U × K, ∀ x ∈ O,
      ContDiffAt ℝ 1 s (0, x) ∧ (∀ᶠ z in 𝓝 x, s (0, z) = z) ∧
      (∃ N ∈ 𝓝 x, ∀ᶠ t in 𝓝 (0 : ℝ),
        μ {z ∈ N | ¬(HomConj.mk (τ (s (t, z))) ∈ A ↔ HomConj.mk (τ z) ∈ A)} = 0) ∧
      let a := genValues e (τ x) (.inl p.1.1)
      let b := genValues e (τ x) (.inr p.1.1)
      let c := genValues e (τ x) (.inl p.1.2)
      let d := genValues e (τ x) (.inr p.1.2)
      let ζ := chartAd 𝓘(ℝ, E) c (Λ (ι (c⁻¹ * (a * b * a⁻¹) * c * d)) v)
      let ξ := (fderiv ℝ s (0, x) (1, 0)).2
      rightLogDeriv 𝓘(ℝ, E) (M p.1.1) x.2 ξ =
          chartAd 𝓘(ℝ, E) ⁅a, b⁆ (ζ - chartAd 𝓘(ℝ, E) (a * b⁻¹ * a⁻¹) ζ) ∧
        rightLogDeriv 𝓘(ℝ, E) (M p.1.2) x.2 ξ =
          -(ζ - chartAd 𝓘(ℝ, E) (a * b⁻¹ * a⁻¹) ζ) ∧
        ∀ l, l ≠ p.1.1 → l ≠ p.1.2 → rightLogDeriv 𝓘(ℝ, E) (M l) x.2 ξ = 0 := by
  obtain ⟨e', s, ψ, -, -, hψ, -, -, hs⟩ :=
    exists_rotatedTwist_curve e hι hinj hu hΛ hΛa hO hτ hM hW hχ hτW hWτ p v
  obtain ⟨Φ, hΦ, -, -, -, -⟩ := exists_pairMotion hι hinj hu e' hΛ hΛa
  refine ⟨s, fun x hx => ?_⟩
  obtain ⟨hsm, hs0, -, hev, hrates⟩ := hs x hx
  refine ⟨hsm, hs0, ?_, hrates⟩
  obtain ⟨pt, ht, px, hpx, hall⟩ :=
    eventually_prod_iff.1 (nhds_prod_eq (X := ℝ) (Y := U × K) ▸ hev)
  refine ⟨{z | px z}, hpx, ht.mono fun t htt => ?_⟩
  have hbad := (forall_pairMotion_mem_iff_ae e' B hBc hB hsym hpos hg hcyc hν hval hfin hsq hι
    hinj hu A hΛ hΛa hΦ μ hO hτ hfull hA hAinv [((p, 4, v), t)]).2
  refine measure_mono_null (fun z hz => ?_) hbad
  obtain ⟨heq, hzO⟩ := hall htt hz.1
  have hne' := hz.2
  rw [heq, show ψ t z = Φ [((p, 4, v), t)] (τ z) from
    genValues_injective e' (hinj.comp_left (by simp [hψ, hΦ]))] at hne'
  exact ⟨hzO, hne'⟩

end Goldman.CompactErgodicity.Orbit
