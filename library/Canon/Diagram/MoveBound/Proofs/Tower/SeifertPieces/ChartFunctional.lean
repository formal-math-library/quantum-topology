/-
The functional of the fibre in flat coordinates of a torus of a level.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.BandFibre
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.Level
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusLift
import Canon.Lemmas.Jordan.SimpleLoopPeriod
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# The functional of the fibre on a torus

In flat coordinates of a torus of the frontier the fibre is a straight loop of a primitive vector,
because it is the class of a simple loop and has infinite order.  So one primitive pair kills it:
every period pair of a map to the circle that kills the fibre is a multiple of that pair, and each
value of the linear function of the pair, mod `1`, is taken on one straight circle, in the class
of the fibre.

## Main definitions and results

* `LowDimensionalTopology.Tower.periodFunctional`.
* `LowDimensionalTopology.Tower.IsFibreClass.exists_chartPeriod`: the vector of the fibre.
* `LowDimensionalTopology.Tower.IsFibreClass.exists_chartFunctional`: the functional and its circles.
-/

open Set Complex Topology
open Path.Homotopic.Quotient renaming mk → qmk
open FundamentalGroup (fromPath)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The linear function of a pair of periods. -/
def periodFunctional (p : ℤ × ℤ) : ℂ →L[ℝ] ℝ :=
  (p.1 : ℝ) • reCLM + (p.2 : ℝ) • imCLM

/-- The formula. -/
theorem periodFunctional_apply (p : ℤ × ℤ) (z : ℂ) :
    periodFunctional p z = p.1 * z.re + p.2 * z.im := by
  simp [periodFunctional]

/-- A translation by the lattice changes the functional by an integer. -/
theorem periodFunctional_add (p : ℤ × ℤ) (z : ℂ) (a b : ℤ) :
    periodFunctional p (z + (a + b * I)) = periodFunctional p z + (p.1 * a + p.2 * b : ℤ) := by
  simp [periodFunctional_apply]
  ring

namespace IsTorusChart

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {N : ℕ} {T : Set W} {c : ℂ → W}
  {d : W → ℂ} (hc : IsTorusChart N T c d)
include hc

/-- The straight circles of a vector of the lattice. -/
theorem exists_straightCircles (a b : ℤ) : ∃ F : C(Circle × ℂ, W),
    ∀ (s : ℝ) (z : ℂ), F (Circle.exp (2 * Real.pi * s), z) = c (z + s • ((a : ℂ) + b * I)) := by
  set v : ℂ := (a : ℂ) + b * I with hv
  have hper : ∀ (m : ℤ) (s : ℝ) (z : ℂ), c (z + (s + m : ℝ) • v) = c (z + s • v) :=
    fun m s z => (hc.eq_iff _ _).2 ⟨m * a, m * b, by simp [hv, Complex.real_smul]; ring⟩
  let f : Circle × ℂ → W := fun w =>
    c (w.2 + ((w.1 : ℂ).arg / (2 * Real.pi)) • v)
  have hf : ∀ (r : ℝ) (z : ℂ), f (Circle.exp r, z) = c (z + (r / (2 * Real.pi)) • v) :=
    fun r z => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp r))
    show c _ = _
    rw [hm, add_div, mul_div_assoc, div_self (by positivity : 2 * Real.pi ≠ 0), mul_one, hper]
  have hq : IsOpenQuotientMap (Prod.map (fun r => Circle.exp r) (id : ℂ → ℂ)) :=
    (IsOpenQuotientMap.mk Circle.exp_surjective Circle.exp.continuous
      Circle.isCoveringMap_exp.isOpenMap).prodMap IsOpenQuotientMap.id
  refine ⟨⟨f, hq.isQuotientMap.continuous_iff.2 ?_⟩, fun s z => ?_⟩
  · rw [show f ∘ Prod.map (fun r => Circle.exp r) id =
      fun w : ℝ × ℂ => c (w.2 + (w.1 / (2 * Real.pi)) • v) from funext fun w => hf w.1 w.2]
    exact hc.continuous.comp (by fun_prop)
  · show f _ = _
    rw [hf, mul_div_cancel_left₀ _ (by positivity : 2 * Real.pi ≠ 0)]

/-- The circle valued function of a pair is continuous on the torus. -/
theorem continuousOn_exp_periodFunctional (p : ℤ × ℤ) :
    ContinuousOn (fun x => Circle.exp (2 * Real.pi * periodFunctional p (d x))) T := by
  refine hc.continuousOn_of_comp ?_
  rw [show (fun x => Circle.exp (2 * Real.pi * periodFunctional p (d x))) ∘ c =
    fun z => Circle.exp (2 * Real.pi * periodFunctional p z) from funext fun z => ?_]
  · fun_prop
  · obtain ⟨m, n, hmn⟩ := (hc.eq_iff (d (c z)) z).1 (hc.section_spec _ (hc.apply_mem z)).1
    refine exp_turn_eq.2 ⟨p.1 * m + p.2 * n, ?_⟩
    rw [← periodFunctional_add, ← hmn]
    simp

end IsTorusChart

namespace IsFibreClass

variable {X : Set (EuclideanSpace ℝ (Fin 3))} {h : ∀ x : X, FundamentalGroup X x} {N : ℕ}
  {T : Set (EuclideanSpace ℝ (Fin 3))} {c : ℂ → EuclideanSpace ℝ (Fin 3)}
  {d : EuclideanSpace ℝ (Fin 3) → ℂ}

/-- **The vector of the fibre.**  On a torus of the frontier the fibre is the straight loop of a
primitive vector, from every point. -/
theorem exists_chartPeriod (hh : IsFibreClass X h) (hc : IsTorusChart N T c d) (hTX : T ⊆ X)
    (hT : connectedComponentIn (frontier X) (c 0) = T) :
    ∃ a b : ℤ, IsCoprime a b ∧ ∀ (z : ℂ) (x : X), (x : EuclideanSpace ℝ (Fin 3)) = c z →
      ∃ l : Path x x,
        (∀ s : unitInterval, (l s : EuclideanSpace ℝ (Fin 3)) =
          c (z + (s : ℝ) • ((a : ℂ) + b * I))) ∧ fromPath (qmk l) = h x := by
  set x₀ : X := ⟨c 0, hTX (hc.apply_mem 0)⟩ with hx₀
  have hx₀fr : (x₀ : EuclideanSpace ℝ (Fin 3)) ∈ frontier X :=
    connectedComponentIn_subset _ _ (hT.symm.subset (hc.apply_mem 0))
  obtain ⟨l, hl, hsimple, hlh⟩ := hh.exists_loop x₀ hx₀fr
  have hlT : ∀ s, (l s : EuclideanSpace ℝ (Fin 3)) ∈ T := fun s => hT.subset
    ((isPreconnected_range (continuous_subtype_val.comp l.continuous)).subset_connectedComponentIn
      ⟨0, congrArg Subtype.val l.source⟩ (range_subset_iff.2 hl) ⟨s, rfl⟩)
  obtain ⟨f, hf, -⟩ := hc.exists_lift
    (γ := fun w : ℂ => (l (projIcc 0 1 zero_le_one w.re) : EuclideanSpace ℝ (Fin 3)))
    (continuous_subtype_val.comp
      (l.continuous.comp (continuous_projIcc.comp continuous_re))) fun w => hlT _
  obtain ⟨m₀, n₀, h₀⟩ := (hc.eq_iff (f 0) 0).1 (by rw [hf]; simp [hx₀])
  let φ : ℝ → ℂ := fun s => f s - f 0
  have hφc : Continuous φ := by fun_prop
  have hcφ : ∀ s : unitInterval, c (φ s) = l s := fun s => by
    have hp : (l (projIcc 0 1 zero_le_one ((s : ℝ) : ℂ).re) : EuclideanSpace ℝ (Fin 3)) = l s := by
      simp
    rw [← hp, ← hf]
    exact (hc.eq_iff _ _).2 ⟨-m₀, -n₀, by
      simp only [φ]; rw [sub_zero] at h₀; rw [h₀]; push_cast; ring⟩
  have hφ0 : φ 0 = 0 := by simp [φ]
  obtain ⟨a, b, hab⟩ : ∃ a b : ℤ, φ 1 = a + b * I := by
    obtain ⟨a, b, hab⟩ := (hc.eq_iff (φ 1) 0).1 (by
      have := hcφ 1
      simpa [hx₀] using this)
    exact ⟨a, b, by simpa using hab⟩
  set v : ℂ := (a : ℂ) + b * I with hv
  obtain ⟨F, hF⟩ := hc.exists_straightCircles a b
  have hFX : ∀ w, F w ∈ X := fun ⟨w, z⟩ => by
    obtain ⟨r, rfl⟩ := Circle.exp_surjective w
    have := hF (r / (2 * Real.pi)) z
    rw [mul_div_cancel₀ _ (by positivity : 2 * Real.pi ≠ 0)] at this
    exact this ▸ hTX (hc.apply_mem _)
  let G : C(Circle × ℂ, X) := ⟨fun w => ⟨F w, hFX w⟩, F.continuous.subtype_mk _⟩
  have hG1 : ∀ z (x : X), (x : EuclideanSpace ℝ (Fin 3)) = c z → x = G (1, z) := fun z x hx =>
    Subtype.ext (by
      show _ = F (1, z)
      have := hF 0 z
      rw [mul_zero, Circle.exp_zero] at this
      simp [this, hx])
  let l₁ : Path x₀ x₀ :=
    { toFun := fun s => ⟨c ((s : ℝ) • v), hTX (hc.apply_mem _)⟩
      continuous_toFun := (hc.continuous.comp (by fun_prop)).subtype_mk _
      source' := Subtype.ext (by simp [hx₀])
      target' := Subtype.ext (by
        simp only [hx₀, Set.Icc.coe_one, one_smul]
        exact (hc.eq_iff _ _).2 ⟨a, b, sub_zero v⟩) }
  let H : Path.Homotopy l l₁ :=
    { toFun := fun q => ⟨c ((1 - (q.1 : ℝ)) • φ q.2 + (q.1 : ℝ) • ((q.2 : ℝ) • v)),
        hTX (hc.apply_mem _)⟩
      continuous_toFun := (hc.continuous.comp (by fun_prop)).subtype_mk _
      map_zero_left := fun s => Subtype.ext (by simpa using hcφ s)
      map_one_left := fun s => Subtype.ext (by simp [l₁])
      prop' := fun t s hs => by
        rcases hs with rfl | hs
        · exact Subtype.ext (by simp [hφ0, hx₀])
        · rw [mem_singleton_iff] at hs
          subst hs
          refine Subtype.ext ?_
          simp only [ContinuousMap.coe_mk, Set.Icc.coe_one, hab, one_smul, Path.coe_toContinuousMap,
            l.target, hx₀]
          rw [← add_smul, sub_add_cancel, one_smul]
          exact (hc.eq_iff _ _).2 ⟨a, b, sub_zero v⟩ }
  have hl₁ : fromPath (qmk l₁) = h x₀ := by
    rw [← hlh]
    exact congrArg fromPath (Path.Homotopic.Quotient.eq.2 ⟨H⟩).symm
  have hv0 : v ≠ 0 := fun e => hh.infinite x₀ (by
    have : l₁ = Path.refl x₀ := Path.ext (funext fun s => Subtype.ext (by simp [l₁, e, hx₀]))
    rw [← hl₁, this]
    exact IsOfFinOrder.one)
  have hgcd : 0 < Int.gcd a b := Int.gcd_pos_iff.2 (by
    by_contra hno
    push Not at hno
    exact hv0 (by simp [hv, hno.1, hno.2]))
  obtain ⟨a', b', hco, ha, hb⟩ := Int.exists_gcd_one hgcd
  obtain ⟨g, hg⟩ : ∃ g, Int.gcd a b = g := ⟨_, rfl⟩
  rw [hg] at ha hb hgcd
  have hone := Jordan.eq_one_or_neg_one_of_simple_loop (c := φ) (p := a') (q := b')
    (j := (g : ℤ)) (μ := (a' : ℂ) + b' * I) hφc.continuousOn rfl
    (fun e => hv0 (by
      rw [hv, ha, hb]
      push_cast
      linear_combination (g : ℂ) * e))
    (by exact_mod_cast hgcd.ne')
    (by rw [hab, hφ0, hv, ha, hb]; push_cast; ring) fun s hs t ht m n e => by
      have h1 : (⟨s, hs.1, hs.2.le⟩ : unitInterval) = ⟨t, ht.1, ht.2.le⟩ :=
        hsimple hs.2 ht.2 (Subtype.ext (by
          rw [← hcφ, ← hcφ]
          exact (hc.eq_iff _ _).2 ⟨m, n, by simp only; rw [e]; ring⟩))
      exact congrArg Subtype.val h1
  have hcop : IsCoprime a b := by
    have : Int.gcd a b = 1 := by rcases hone with h | h <;> omega
    exact Int.isCoprime_iff_gcd_eq_one.2 this
  refine ⟨a, b, hcop, fun z x hx => ?_⟩
  obtain rfl := hG1 z x hx
  have hbase : x₀ = G (1, 0) := hG1 0 x₀ rfl
  obtain ⟨l₀, hl₀, hl₀h⟩ : ∃ l₀ : Path (G (1, 0)) (G (1, 0)),
      (∀ s : unitInterval, l₀ s = G (Circle.exp (2 * Real.pi * s), 0)) ∧
        fromPath (qmk l₀) = h _ := by
    rw [← hbase]
    exact ⟨l₁, fun s => Subtype.ext (by
      show c _ = F (_, 0)
      rw [hF, zero_add]), hl₁⟩
  obtain ⟨l', hl', hl'h⟩ := exists_turn hh.natural G l₀ hl₀ hl₀h 1 z
  refine ⟨l', fun s => ?_, hl'h⟩
  rw [hl', one_mul]
  exact hF s z

/-- **The functional of the fibre.**  A primitive pair whose functional has one straight circle
over each value, in the class of the fibre; the periods of a map to the circle that kills the
fibre are a multiple of it. -/
theorem exists_chartFunctional (hh : IsFibreClass X h) (hc : IsTorusChart N T c d) (hTX : T ⊆ X)
    (hT : connectedComponentIn (frontier X) (c 0) = T) :
    ∃ p : ℤ × ℤ, IsCoprime p.1 p.2 ∧
      (∀ (c' : C(ℂ, X)) (F : C(X, Circle)) (G : C(ℂ, ℝ)) (q : ℤ × ℤ),
        (∀ z, (c' z : EuclideanSpace ℝ (Fin 3)) = c z) → IsPeriodicLift c' F G q →
        Circle.fundamentalGroupEquiv (F (c' 0)) (FundamentalGroup.map F (c' 0) (h (c' 0))) = 1 →
          ∃ k : ℤ, q = k • p) ∧
      ∀ r : ℝ, ∃ ρ : Circle → EuclideanSpace ℝ (Fin 3), Continuous ρ ∧ Function.Injective ρ ∧
        range ρ = {x ∈ T | Circle.exp (2 * Real.pi * periodFunctional p (d x)) =
          Circle.exp (2 * Real.pi * r)} ∧
        ∀ x : X, (x : EuclideanSpace ℝ (Fin 3)) = ρ 1 → ∃ l : Path x x,
          (∀ s : unitInterval,
            (l s : EuclideanSpace ℝ (Fin 3)) = ρ (Circle.exp (2 * Real.pi * (s : ℝ)))) ∧
          fromPath (qmk l) = h x := by
  obtain ⟨a, b, hab, hloop⟩ := hh.exists_chartPeriod hc hTX hT
  obtain ⟨m, n, hmn⟩ := id hab
  refine ⟨(-b, a), hab.symm.neg_left, fun c' F G q hc' hG hkill => ?_, fun r => ?_⟩
  · obtain ⟨l, hl, hlh⟩ := hloop 0 (c' 0) (hc' 0)
    have hΓ : ∀ s : unitInterval, Circle.exp (2 * Real.pi * G ((s : ℝ) • ((a : ℂ) + b * I))) =
        l.map F.continuous s := fun s => by
      rw [hG.1]
      exact congrArg F (Subtype.ext (by rw [hc', hl, zero_add]))
    have hw := (Circle.fundamentalGroupEquiv_apply_eq_iff (l.map F.continuous)
      ⟨fun s => 2 * Real.pi * G ((s : ℝ) • ((a : ℂ) + b * I)), by fun_prop⟩ hΓ 0).1 (by
        rw [ofAdd_zero]
        rw [← hlh] at hkill
        exact hkill)
    have h0 : q.1 * a + q.2 * b = 0 := by
      have hs := hG.2 0 a b
      simp only [ContinuousMap.coe_mk, Set.Icc.coe_one, Set.Icc.coe_zero, one_smul, zero_smul,
        Int.cast_zero, zero_mul, add_zero] at hw
      rw [zero_add] at hs
      rw [hs] at hw
      have : (a : ℝ) * q.1 + b * q.2 = 0 := by
        refine mul_left_cancel₀ Real.two_pi_pos.ne' ?_
        linear_combination hw
      exact_mod_cast (show (q.1 : ℝ) * a + q.2 * b = 0 by linarith)
    refine ⟨m * q.2 - n * q.1, Prod.ext ?_ ?_⟩
    · show q.1 = _
      simp only [Prod.smul_fst, smul_eq_mul]
      linear_combination m * h0 - q.1 * hmn
    · show q.2 = _
      simp only [Prod.smul_snd, smul_eq_mul]
      linear_combination n * h0 - q.2 * hmn
  · obtain ⟨F, hF⟩ := hc.exists_straightCircles a b
    set z₀ : ℂ := r • ((-n : ℂ) + m * I) with hz₀
    set v : ℂ := (a : ℂ) + b * I with hv
    have hmnR : (m : ℝ) * a + n * b = 1 := by exact_mod_cast hmn
    have hL : ∀ s : ℝ, periodFunctional (-b, a) (z₀ + s • v) = r := fun s => by
      simp [periodFunctional_apply, hz₀, hv]
      linear_combination r * hmnR
    have hLd : ∀ z, ∃ k : ℤ, periodFunctional (-b, a) (d (c z)) =
        periodFunctional (-b, a) z + k := fun z => by
      obtain ⟨m', n', e⟩ := (hc.eq_iff (d (c z)) z).1 (hc.section_spec _ (hc.apply_mem z)).1
      exact ⟨_, by rw [← periodFunctional_add, ← e, add_sub_cancel]⟩
    have hsurj : ∀ w : Circle, ∃ s : ℝ, Circle.exp (2 * Real.pi * s) = w := fun w => by
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
      exact ⟨θ / (2 * Real.pi), by rw [mul_div_cancel₀ _ (by positivity : 2 * Real.pi ≠ 0)]⟩
    refine ⟨fun w => F (w, z₀), by fun_prop, fun w w' e => ?_, ?_, fun x hx => ?_⟩
    · obtain ⟨s, rfl⟩ := hsurj w
      obtain ⟨s', rfl⟩ := hsurj w'
      simp only [hF] at e
      obtain ⟨i, j, hij⟩ := (hc.eq_iff _ _).1 e
      refine exp_turn_eq.2 ⟨m * i + n * j, ?_⟩
      have e₁ := congrArg Complex.re hij
      have e₂ := congrArg Complex.im hij
      simp [hv] at e₁ e₂
      push_cast
      linear_combination (m : ℝ) * e₁ + (n : ℝ) * e₂ - (s - s') * hmnR
    · ext x
      constructor
      · rintro ⟨w, rfl⟩
        obtain ⟨s, rfl⟩ := hsurj w
        simp only [hF]
        refine ⟨hc.apply_mem _, exp_turn_eq.2 ?_⟩
        obtain ⟨k, hk⟩ := hLd (z₀ + s • v)
        exact ⟨k, by rw [hk, hL]⟩
      · rintro ⟨hx, he⟩
        obtain ⟨k, hk⟩ := exp_turn_eq.1 he
        set z := d x
        refine ⟨Circle.exp (2 * Real.pi * ((m : ℝ) * z.re + n * z.im)), ?_⟩
        show F (_, z₀) = x
        rw [hF, ← (hc.section_spec x hx).1]
        refine (hc.eq_iff _ _).2 ⟨k * n, -(k * m), ?_⟩
        simp only [periodFunctional_apply] at hk
        push_cast at hk
        refine Complex.ext ?_ ?_
        · simp [hv, hz₀]
          linear_combination z.re * hmnR + (n : ℝ) * hk
        · simp [hv, hz₀]
          linear_combination z.im * hmnR - (m : ℝ) * hk
    · obtain ⟨l, hl, hlh⟩ := hloop z₀ x (by
        rw [hx]
        have := hF 0 z₀
        simpa using this)
      exact ⟨l, fun s => by rw [hl]; exact (hF s z₀).symm, hlh⟩

end IsFibreClass

end LowDimensionalTopology.Tower
