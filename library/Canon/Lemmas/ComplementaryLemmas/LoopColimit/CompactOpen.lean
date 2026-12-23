import Canon.AlgebraicTopology.Spectrum.Symmetric.Module
import Canon.AlgebraicTopology.Spectrum.Symmetric.SuspensionSpectrum
import Canon.Lemmas.ComplementaryLemmas.LoopColimit.Compact
import Canon.Lemmas.ComplementaryLemmas.LoopColimit.LoopEquiv

/-!
# The sphere spectrum and the compact-open topology

The structure maps of the sphere spectrum are inclusions, so the k-spaces `Eₙ = colimₘ ΩᵐSⁿ⁺ᵐ`
form a spectrum.  The bijection `E₀ → ΩE₁` is a homeomorphism for the k-topology of the loop space
only: for the compact-open topology its inverse is not continuous.

The counterexample is given by the based maps `(s, v) ↦ (m + j|s| + g(v) / j, v)` of `Sᵐ⁺¹`, where
`g` depends on the last coordinate of `v`.  They form a closed set of `E₀`: a stage contains those
of finitely many `m` only, and these have no accumulation point, as they get steeper and steeper.
But the loops `s ↦ (m + j|s| + g / j, –)` in `E₁` come close to the constant loop.
-/

universe u

open Topology OnePoint Set KTop Filter

noncomputable section

namespace ComplementaryLemmas.LoopColimit

/-- The sphere spectrum as a symmetric spectrum. -/
abbrev sphereSpectrum : SymmetricSpectrum.{0} :=
  SymmetricRingSpectrum.sphereSpectrum.toRightModule.toSymmetricSpectrum

/-- Juxtaposition with a finite point on the right is injective. -/
theorem sphereSmash_left_injective {n k : ℕ} (t : Fin k → ℝ) :
    Function.Injective fun x : sphere n => sphereSmash n k (x, (t : sphere k)) := fun x y h => by
  induction x using OnePoint.rec with
  | infty =>
    induction y using OnePoint.rec with
    | infty => rfl
    | coe y => exact absurd h.symm (coe_ne_infty _)
  | coe x =>
    induction y using OnePoint.rec with
    | infty => exact absurd h (coe_ne_infty _)
    | coe y =>
      have h' : Fin.append x t = Fin.append y t := coe_injective h
      refine congrArg _ (funext fun i => ?_)
      rw [← Fin.append_left x t i, h', Fin.append_left]

/-- The structure maps `Sᵏ → ΩSᵏ⁺¹` of the sphere spectrum are inclusions. -/
theorem isInclusion_sphereSpectrum : IsInclusion sphereSpectrum :=
  isInclusion_of_compactSpace (fun k => inferInstanceAs (CompactSpace (sphere k)))
    (fun k => inferInstanceAs (T2Space (sphere k))) fun _ _ _ h =>
      sphereSmash_left_injective 0 (congrFun h ((0 : Fin 1 → ℝ) : sphere 1))

/-- The translation `(t, r) ↦ t + r` of the circle `ℝ ∪ {∞}`. -/
def translate : C(sphere 1 × ℝ, sphere 1) where
  toFun p := p.1.elim ∞ fun t => ((fun i => t i + p.2 : Fin 1 → ℝ) : sphere 1)
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    rintro ⟨t, r⟩
    induction t using OnePoint.rec with
    | infty =>
      refine hasBasis_nhds_infty.tendsto_right_iff.2 fun s hs => ?_
      have hB := (hs.2.prod (isCompact_closedBall r 1)).image
        (f := fun q : (Fin 1 → ℝ) × ℝ => (fun i => q.1 i - q.2 : Fin 1 → ℝ)) (by fun_prop)
      filter_upwards [prod_mem_nhds (hasBasis_nhds_infty.mem_of_mem ⟨hB.isClosed, hB⟩)
        (Metric.closedBall_mem_nhds r one_pos)]
      rintro ⟨t', r'⟩ ⟨ht, hr⟩
      induction t' using OnePoint.rec with
      | infty => exact Or.inr rfl
      | coe t' =>
        refine Or.inl ⟨_, fun hs' => ?_, rfl⟩
        obtain ⟨b, hb, h⟩ | h := ht
        · exact hb ⟨(_, r'), ⟨hs', hr⟩, by rw [coe_injective h]; ext i; simp⟩
        · exact coe_ne_infty t' h
    | coe t =>
      exact ((isOpenEmbedding_coe.prodMap .id).continuousAt_iff (x := (t, r))).1
        (continuous_coe.comp (by fun_prop)).continuousAt

/-- The map `s ↦ a + (j + 1)|s|` of the circle `ℝ ∪ {∞}`. -/
def stretch (a j : ℕ) : C(sphere 1, sphere 1) where
  toFun := OnePoint.map fun s _ => a + (j + 1) * ‖s‖
  continuous_toFun := by
    refine OnePoint.continuous_map (by fun_prop) ?_
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
      ← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_atTop_mono (f := fun s => ‖s‖) (fun s => ?_) tendsto_norm_cobounded_atTop
    rw [pi_norm_const, Real.norm_eq_abs]
    refine le_trans ?_ (le_abs_self _)
    nlinarith [norm_nonneg s, (Nat.cast_nonneg a : (0 : ℝ) ≤ a), (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

variable {m : ℕ}

/-- The based map `v ↦ (t + g(v), v)` from `Sᵐ` to `Sᵐ⁺¹`. -/
def bend (g : C(sphere m, ℝ)) (t : sphere 1) : Loops sphereSpectrum m (m + 1) :=
  ⟨⟨fun v => consPt m (translate (t, g v), v), (consPt m).continuous.comp
    ((translate.continuous.comp (continuous_const.prodMk g.continuous)).prodMk continuous_id)⟩,
    consPt_infty_right m _⟩

/-- A family of based maps `Sᵐ → Tₖ` over the circle that is constant at `∞` is the family of the
slices of one based map `Sᵐ⁺¹ → Tₖ`. -/
theorem exists_slice_eq {T : SymmetricSpectrum.{u}} {k : ℕ} {G : sphere 1 → Loops T m k}
    (hG : Continuous G) (h : ∀ v, (G ∞).1 v = T.base k) :
    ∃ γ : Loops T (m + 1) k, ∀ s, slice γ s = G s := by
  let f : sphere (m + 1) → T.X k := fun x => x.elim (T.base k) fun x =>
    (G ((fun _ => x 0 : Fin 1 → ℝ) : sphere 1)).1 ((Fin.tail x : Fin m → ℝ) : sphere m)
  have hf : ∀ s v, f (consPt m (s, v)) = (G s).1 v := fun s v => by
    induction s using OnePoint.rec with
    | infty => exact (h v).symm
    | coe s =>
      induction v using OnePoint.rec with
      | infty => rw [consPt_infty_right]; exact (G s).2.symm
      | coe v =>
        rw [consPt_coe]
        change (G ((fun _ => s 0 : Fin 1 → ℝ) : sphere 1)).1 v = _
        rw [show (fun _ => s 0 : Fin 1 → ℝ) = s from
          funext fun i => congrArg s (Subsingleton.elim 0 i)]
  have hq : IsQuotientMap (consPt m) := (consPt m).continuous.isClosedMap.isQuotientMap
    (consPt m).continuous (surjective_consPt m)
  have hfc : Continuous f := hq.continuous_iff.2
    ((continuous_loops_iff.1 hG).congr fun q => (hf q.1 q.2).symm)
  exact ⟨⟨⟨f, hfc⟩, rfl⟩, fun s => Subtype.ext (ContinuousMap.ext fun v => hf s v)⟩

/-- The based maps `(s, v) ↦ (m + (j + 1)|s| + g(v) / (j + 1), v)` from `Sᵐ⁺¹` to itself. -/
theorem exists_wave (g : C(sphere m, ℝ)) (j : ℕ) : ∃ γ : Loops sphereSpectrum (m + 1) (m + 1),
    ∀ s, slice γ s = bend ((j + 1 : ℝ)⁻¹ • g) (stretch m j s) :=
  exists_slice_eq (continuous_loops_iff.2 ((consPt m).continuous.comp
    ((translate.continuous.comp (((stretch m j).continuous.comp continuous_fst).prodMk
      ((((j + 1 : ℝ)⁻¹ • g).continuous.comp continuous_snd)))).prodMk continuous_snd)))
    fun _ => rfl

/-- Juxtaposition with a finite point behind a first coordinate is injective. -/
theorem consPt_left_injective (v : Fin m → ℝ) :
    Function.Injective fun s : sphere 1 => consPt m (s, (v : sphere m)) := fun s t h => by
  induction s using OnePoint.rec with
  | infty =>
    induction t using OnePoint.rec with
    | infty => rfl
    | coe t => exact absurd h.symm (by simp only [consPt_coe]; exact coe_ne_infty _)
  | coe s =>
    induction t using OnePoint.rec with
    | infty => exact absurd h (by simp only [consPt_coe]; exact coe_ne_infty _)
    | coe t =>
      simp only [consPt_coe] at h
      have h0 := congrFun (coe_injective h) 0
      exact congrArg _ (funext fun i => by rw [Subsingleton.elim i 0]; exact h0)

/-- The values of the waves. -/
theorem wave_apply {g : C(sphere m, ℝ)} {j : ℕ} {γ : Loops sphereSpectrum (m + 1) (m + 1)}
    (hγ : ∀ s, slice γ s = bend ((j + 1 : ℝ)⁻¹ • g) (stretch m j s)) (s : sphere 1)
    (v : sphere m) :
    γ.1 (consPt m (s, v)) = consPt m (translate (stretch m j s, (j + 1 : ℝ)⁻¹ * g v), v) :=
  congrArg (fun δ : Loops sphereSpectrum m (m + 1) => δ.1 v) (hγ s)

/-- A wave is not a suspension when `g` depends on the last coordinate. -/
theorem wave_ne_suspend {g : C(sphere (m + 1), ℝ)}
    (h0 : g (sphereSmash m 1 ((0 : Fin m → ℝ), (0 : Fin 1 → ℝ))) = 0)
    (h1 : g (sphereSmash m 1 ((0 : Fin m → ℝ), (1 : Fin 1 → ℝ))) = 1) {j : ℕ}
    {γ : Loops sphereSpectrum (m + 2) (m + 2)}
    (hγ : ∀ s, slice γ s = bend ((j + 1 : ℝ)⁻¹ • g) (stretch (m + 1) j s))
    (δ : Loops sphereSpectrum (m + 1) (m + 1)) : suspend δ ≠ γ := fun h => by
  have key : ∀ t : Fin 1 → ℝ, δ.1 (consPt m ((0 : Fin 1 → ℝ), (0 : Fin m → ℝ))) =
      consPt m (translate (stretch (m + 1) j (0 : Fin 1 → ℝ),
        (j + 1 : ℝ)⁻¹ * g (sphereSmash m 1 ((0 : Fin m → ℝ), t))), (0 : Fin m → ℝ)) := fun t => by
    have e := wave_apply hγ (0 : Fin 1 → ℝ) (sphereSmash m 1 ((0 : Fin m → ℝ), t))
    rw [← h, consPt_sphereSmash, suspend_sphereSmash, consPt_sphereSmash] at e
    exact sphereSmash_left_injective t e
  have e := consPt_left_injective 0 ((key 0).symm.trans (key 1))
  rw [h0, h1] at e
  have e' := add_left_cancel (congrFun (coe_injective e) 0)
  rw [mul_zero, mul_one] at e'
  exact inv_ne_zero (Nat.cast_add_one_ne_zero j) e'.symm

/-- The levels of the union are closed. -/
theorem isClosed_image_incl {T : SymmetricSpectrum.{u}} (hT : IsInclusion T) {n k : ℕ}
    (h : n + m = k) {C : Set (Loops T m k)} (hC : IsClosed C) : IsClosed (incl n m k h '' C) := by
  subst h
  have e : incl n m (n + m) rfl '' C = (fun γ : KLoops T m (n + m) => incl n m (n + m) rfl
      (fromK γ)) '' (fromK ⁻¹' C) :=
    ext fun _ => ⟨fun ⟨γ, hγ, hx⟩ => ⟨toK γ, hγ, hx⟩, fun ⟨γ, hγ, hx⟩ => ⟨fromK γ, hγ, hx⟩⟩
  exact e ▸ (isClosedEmbedding_incl hT n m).isClosedMap _
    (hC.preimage (WithGeneratedByTopology.continuous_equiv (X := KTest.{u})))

/-- Loops of a stage are loops of every later stage. -/
theorem range_incl_mono {T : SymmetricSpectrum.{u}} (hT : IsInclusion T) {n k m' k' : ℕ}
    (h : n + m = k) (h' : n + m' = k') (hm : m ≤ m') :
    range (incl (T := T) n m k h) ⊆ range (incl n m' k' h') := by
  subst h
  subst h'
  rintro _ ⟨γ, rfl⟩
  obtain ⟨δ, hδ⟩ := (isSeqUnion_level hT n).range_mono hm ⟨toK γ, rfl⟩
  exact ⟨fromK δ, hδ⟩

/-- The waves form a closed set of based maps. -/
theorem isClosed_range_wave {g : C(sphere m, ℝ)} {p : Fin m → ℝ} (hp : g p = 0)
    {γ : ℕ → Loops sphereSpectrum (m + 1) (m + 1)}
    (hγ : ∀ j s, slice (γ j) s = bend ((j + 1 : ℝ)⁻¹ • g) (stretch m j s)) :
    IsClosed (range γ) := by
  have : T2Space (sphereSpectrum.X (m + 1)) := inferInstanceAs (T2Space (sphere (m + 1)))
  have hv : ∀ j (s : Fin 1 → ℝ), (γ j).1 (consPt m (s, p)) =
      ((Fin.cons (m + (j + 1) * ‖s‖) p : Fin (m + 1) → ℝ) : sphere (m + 1)) := fun j s => by
    rw [wave_apply (hγ j), hp, mul_zero]
    exact (consPt_coe m _ p).trans (congrArg (fun r => ((Fin.cons r p : Fin (m + 1) → ℝ) :
      sphere (m + 1))) (add_zero _))
  have hc : ∀ q : sphere (m + 1), Continuous fun δ : Loops sphereSpectrum (m + 1) (m + 1) =>
      δ.1 q := fun q => (continuous_eval_const q).comp continuous_subtype_val
  rw [← iUnion_singleton_eq_range]
  refine LocallyFinite.isClosed_iUnion (fun δ => ?_) fun j => isClosed_singleton
  by_cases h : δ.1 (consPt m ((0 : Fin 1 → ℝ), p)) =
    ((Fin.cons (m : ℝ) p : Fin (m + 1) → ℝ) : sphere (m + 1))
  · let V : Set (sphere (m + 1)) := OnePoint.some '' {x : Fin (m + 1) → ℝ | x 0 < m + 1}
    have hV : IsOpen V := isOpenEmbedding_coe.isOpenMap _
      (isOpen_lt (continuous_apply 0) continuous_const)
    have h0 : ∀ᶠ s : Fin 1 → ℝ in 𝓝 0, δ.1 (consPt m (s, p)) ∈ V :=
      ((δ.1.continuous.comp ((consPt m).continuous.comp (continuous_coe.prodMk
        continuous_const))).continuousAt (x := (0 : Fin 1 → ℝ))).eventually_mem (hV.mem_nhds
          ⟨_, by simp, h.symm⟩)
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 h0
    obtain ⟨s, hs, hs0⟩ : ∃ s ∈ Metric.ball (0 : Fin 1 → ℝ) ε, 0 < ‖s‖ :=
      ⟨fun _ => ε / 2, by simp [abs_of_pos hε, pi_norm_const, hε], by simp [pi_norm_const, hε.ne']⟩
    refine ⟨_, (hV.preimage (hc (consPt m (s, p)))).mem_nhds (hb s hs),
      (finite_Iio ⌈‖s‖⁻¹⌉₊).subset ?_⟩
    rintro j ⟨_, rfl, x, hx, hj⟩
    have hx' : x 0 = m + (j + 1) * ‖s‖ := congrFun (coe_injective (hj.trans (hv j s))) 0
    have h1 : (j + 1) * ‖s‖ < 1 := by
      rw [mem_ofPred_eq, hx'] at hx
      exact lt_of_add_lt_add_left hx
    rw [mem_Iio, Nat.lt_ceil, ← one_div, lt_div_iff₀ hs0]
    linarith [add_mul (j : ℝ) 1 ‖s‖]
  · refine ⟨_, (isOpen_ne.preimage (hc (consPt m ((0 : Fin 1 → ℝ), p)))).mem_nhds h, ?_⟩
    convert finite_empty
    refine eq_empty_of_forall_notMem ?_
    rintro j ⟨_, rfl, hj⟩
    exact hj ((hv j 0).trans (by rw [norm_zero, mul_zero, add_zero]))

/-- A continuous function on `Sᵐ⁺¹` that depends on the last coordinate. -/
theorem exists_gauge (m : ℕ) : ∃ g : C(sphere (m + 1), ℝ),
    g (sphereSmash m 1 ((0 : Fin m → ℝ), (0 : Fin 1 → ℝ))) = 0 ∧
      g (sphereSmash m 1 ((0 : Fin m → ℝ), (1 : Fin 1 → ℝ))) = 1 := by
  obtain ⟨g, h0, h1, -⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := sphereSmash m 1 ((0 : Fin m → ℝ), (0 : Fin 1 → ℝ))))
    (isClosed_singleton (x := sphereSmash m 1 ((0 : Fin m → ℝ), (1 : Fin 1 → ℝ))))
    (disjoint_singleton.2 fun h => by
      have h' : Fin.append (0 : Fin m → ℝ) 0 = Fin.append (0 : Fin m → ℝ) 1 := coe_injective h
      simpa using congrFun h' (Fin.natAdd m 0))
  exact ⟨g, h0 rfl, h1 rfl⟩

/-- The map `Eₙ → ΩEₙ₊₁` preserves base points. -/
theorem loopMap_levelBase (T : SymmetricSpectrum.{u}) (n : ℕ) :
    loopMap T n (levelBase T n) = ⟨ContinuousMap.const _ (levelBase T (n + 1)), rfl⟩ := by
  rw [← incl_const (T := T) (n := n) (m := 1) rfl, loopMap_incl]
  refine Subtype.ext (ContinuousMap.ext fun s => ?_)
  exact incl_const (T := T) (n := n + 1) (m := 0) rfl

/-- A neighbourhood of the constant loop contains all loops in a neighbourhood of the base
point. -/
theorem exists_nhds_base {X : Type*} [TopologicalSpace X] {x : X}
    {W : Set (ContinuousMap.BasedMap (∞ : sphere 1) x)} (hW : IsOpen W)
    (h : ⟨ContinuousMap.const _ x, rfl⟩ ∈ W) :
    ∃ U ∈ 𝓝 x, ∀ l : ContinuousMap.BasedMap (∞ : sphere 1) x, (∀ s, l.1 s ∈ U) → l ∈ W := by
  let F : Set X → Set C(sphere 1, X) := fun U => {l | ∀ s, l s ∈ U}
  have hF : Monotone F := fun _ _ h _ hl s => h (hl s)
  have hl : (𝓝 x).lift' F ≤ 𝓝 (ContinuousMap.const _ x) := by
    refine tendsto_id'.1 (ContinuousMap.tendsto_nhds_compactOpen.2 fun K _ U hU hK => ?_)
    obtain rfl | ⟨s, hs⟩ := K.eq_empty_or_nonempty
    · exact .of_forall fun _ => mapsTo_empty _ _
    · exact mem_of_superset (mem_lift' (hU.mem_nhds (hK hs))) fun l hl s _ => hl s
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hW
  obtain ⟨U, hU, hUV⟩ := (mem_lift'_sets hF).1 (hl (hV.mem_nhds h))
  exact ⟨U, hU, fun l hl => hUV hl⟩

/-- The points of the circle `S¹` in the first level `E₁`, seen in the stage `m`. -/
theorem incl_bend_zero (m : ℕ) (t : sphere 1) :
    incl (T := sphereSpectrum) 1 m (m + 1) (Nat.add_comm 1 m) (bend 0 t) =
      incl 1 0 1 rfl (bend 0 t) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← ih, ← incl_suspend (Nat.add_comm 1 m)]
    refine congrArg _ (Subtype.ext (ContinuousMap.ext fun q => ?_))
    obtain ⟨⟨p, u⟩, rfl⟩ := surjective_sphereSmash m 1 q
    exact (consPt_sphereSmash m _ u p).trans
      (suspend_sphereSmash (T := sphereSpectrum) (bend 0 t) p u).symm

/-- The based maps `v ↦ (t + r g(v), v)` depend continuously on `r` and `t`. -/
theorem continuous_incl_bend (g : C(sphere m, ℝ)) :
    Continuous fun q : unitInterval × sphere 1 =>
      incl (T := sphereSpectrum) 1 m (m + 1) (Nat.add_comm 1 m) (bend ((q.1 : ℝ) • g) q.2) := by
  refine kContinuous_incl _ (i := CompHaus.of (unitInterval × sphere 1))
    ⟨fun q => bend ((q.1 : ℝ) • g) q.2, continuous_loops_iff.2 ((consPt m).continuous.comp
      ((translate.continuous.comp ?_).prodMk continuous_snd))⟩
  exact (continuous_snd.comp continuous_fst).prodMk ((continuous_subtype_val.comp
    (continuous_fst.comp continuous_fst)).smul (g.continuous.comp continuous_snd))

/-- **Loops do not commute with the union for the compact-open topology.**  For the sphere spectrum
the inverse `ΩE₁ → E₀` is not continuous for the compact-open topology of `ΩE₁`. -/
theorem not_continuous_loopEquiv_symm :
    ¬ Continuous (loopEquiv isInclusion_sphereSpectrum 0).symm := fun hL => by
  have hS := isInclusion_sphereSpectrum
  choose g hg0 hg1 using exists_gauge
  choose γ hγ using fun m => exists_wave (g m)
  -- the waves in the level `E₀`
  let A : ℕ → Set (Level sphereSpectrum 0) := fun m =>
    incl 0 (m + 2) (m + 2) (Nat.zero_add _) '' range (γ m)
  have hA : ∀ m, IsClosed (A m) := fun m => by
    refine isClosed_image_incl hS _ (isClosed_range_wave
      (p := Fin.append (0 : Fin m → ℝ) (0 : Fin 1 → ℝ)) (hg0 m) (hγ m))
  have hAi : ∀ m i k (h : 0 + i = k) (δ : Loops sphereSpectrum i k), i ≤ m + 1 →
      incl 0 i k h δ ∉ A m := by
    rintro m i k h δ hi ⟨_, ⟨j, rfl⟩, e⟩
    obtain ⟨δ', hδ'⟩ := range_incl_mono hS h (Nat.zero_add (m + 1)) hi ⟨δ, rfl⟩
    refine wave_ne_suspend (hg0 m) (hg1 m) (hγ m j) δ' (incl_injective hS (Nat.zero_add (m + 2)) ?_)
    rw [incl_suspend (Nat.zero_add (m + 1)), hδ', e]
  have hAU : IsClosed (⋃ m, A m) := by
    refine (isClosed_iff_of_isSeqUnion (isSeqUnion_level hS 0)).2 fun i => ?_
    rw [preimage_iUnion, show (⋃ m, (fun δ => incl 0 i (0 + i) rfl (fromK δ)) ⁻¹' A m) =
        ⋃ m ∈ Iio i, (fun δ => incl 0 i (0 + i) rfl (fromK δ)) ⁻¹' A m from ?_]
    · exact (finite_Iio i).isClosed_biUnion fun m _ =>
        (hA m).preimage (isClosedEmbedding_incl hS 0 i).continuous
    · refine subset_antisymm (iUnion_subset fun m δ hδ => mem_biUnion (x := m) ?_ hδ)
        (iUnion₂_subset fun m _ _ hδ => mem_iUnion.2 ⟨m, hδ⟩)
      exact not_le.1 fun h => hAi m i _ rfl _ (h.trans (Nat.le_succ m)) hδ
  -- a neighbourhood of the base point of `E₁` whose loops are in no `A m`
  have hb : levelBase sphereSpectrum 0 ∈ (⋃ m, A m)ᶜ := fun h => by
    obtain ⟨m, hm⟩ := mem_iUnion.1 h
    exact hAi m 0 0 rfl _ (Nat.zero_le _) hm
  obtain ⟨U, hU, hUA⟩ := exists_nhds_base (hAU.isOpen_compl.preimage hL) (by
    rw [mem_preimage, ← loopMap_levelBase]
    exact ((loopEquiv hS 0).symm_apply_apply _).symm ▸ hb)
  -- the points `t ≥ N` of the circle lie in that neighbourhood
  have hc : Continuous fun t : sphere 1 => incl (T := sphereSpectrum) 1 0 1 rfl (bend 0 t) := by
    refine ((continuous_incl_bend (m := 0) 0).comp (continuous_const.prodMk continuous_id :
      Continuous fun t => ((0 : unitInterval), t))).congr fun t => ?_
    rw [Function.comp_apply, smul_zero]
  have hinf : incl (T := sphereSpectrum) 1 0 1 rfl (bend 0 ∞) ∈ interior U :=
    (incl_const (T := sphereSpectrum) (n := 1) (m := 0) rfl).symm ▸
      mem_interior_iff_mem_nhds.2 hU
  obtain ⟨m, hm⟩ : ∃ N : ℕ, ∀ x : Fin 1 → ℝ, N ≤ x 0 →
      incl (T := sphereSpectrum) 1 0 1 rfl (bend 0 (x : sphere 1)) ∈ interior U := by
    have h := (hc.continuousAt (x := ∞)).eventually_mem (isOpen_interior.mem_nhds hinf)
    obtain ⟨K, ⟨-, hK⟩, hKU⟩ := hasBasis_nhds_infty.eventually_iff.1 h
    obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    obtain ⟨N, hN⟩ := exists_nat_gt R
    refine ⟨N, fun x hx => hKU (Or.inl ⟨x, fun hxK => ?_, rfl⟩)⟩
    exact absurd (((le_abs_self _).trans (norm_le_pi_norm x 0)).trans (hR x hxK))
      (not_le.2 (hN.trans_le hx))
  -- so do the slices of the waves of a late stage
  let K : Set (sphere 1) := (OnePoint.some '' {x : Fin 1 → ℝ | x 0 < m})ᶜ
  have hK : IsCompact K := (isOpenEmbedding_coe.isOpenMap _
    (isOpen_lt (continuous_apply 0) continuous_const)).isClosed_compl.isCompact
  have hr : ∀ᶠ r : unitInterval in 𝓝 0, ∀ t ∈ K, incl (T := sphereSpectrum) 1 (m + 1) (m + 2)
      (Nat.add_comm 1 (m + 1)) (bend ((r : ℝ) • g m) t) ∈ interior U := by
    refine hK.eventually_forall_of_forall_eventually fun t ht => ?_
    refine (continuous_incl_bend (g m)).continuousAt.eventually_mem (isOpen_interior.mem_nhds ?_)
    change incl 1 (m + 1) (m + 2) _ (bend ((0 : ℝ) • g m) t) ∈ interior U
    rw [zero_smul, incl_bend_zero]
    induction t using OnePoint.rec with
    | infty => exact hinf
    | coe t => exact hm t (not_lt.1 fun h => ht ⟨t, h, rfl⟩)
  have hj : Tendsto (fun j : ℕ => (⟨(j + 1 : ℝ)⁻¹, by positivity,
      inv_le_one_of_one_le₀ (le_add_of_nonneg_left j.cast_nonneg)⟩ : unitInterval)) atTop (𝓝 0) :=
    tendsto_subtype_rng.2 (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  obtain ⟨j, hj⟩ := (hj.eventually hr).exists
  refine (hUA (loopMap _ 0 (incl 0 (m + 2) (m + 2) (Nat.zero_add _) (γ m j))) fun s => ?_) ?_
  · rw [loopMap_incl, loopOf_apply, hγ]
    refine interior_subset (hj _ ?_)
    rintro ⟨x, hx, h⟩
    induction s using OnePoint.rec with
    | infty => exact coe_ne_infty _ h
    | coe s =>
      have h' : x 0 = (m + 1 : ℕ) + (j + 1) * ‖s‖ := congrFun (coe_injective h) 0
      rw [mem_ofPred_eq, h', Nat.cast_add_one, add_assoc] at hx
      exact absurd (lt_of_add_lt_of_nonneg_left hx (by positivity)) (lt_irrefl _)
  · exact mem_iUnion.2 ⟨m, _, ⟨j, rfl⟩, ((loopEquiv hS 0).symm_apply_apply _).symm⟩

end ComplementaryLemmas.LoopColimit
