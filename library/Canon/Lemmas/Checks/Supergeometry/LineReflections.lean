/-
The pairing and the reflections of the super Euclidean line.
-/
import Canon.Lemmas.Supergeometry.LinePointPath

/-!
# The pairing and the reflections of the super Euclidean line

The super Euclidean group of the line `ℝ^{1|1}` depends on a pairing of odd elements.  Another
nondegenerate pairing, a multiple of the first one by a number `r ≠ 0`, gives the same group and the
same action after the times are multiplied by `r`; for `r = -1` time is reversed.  The group
`{±1}` enters through its points over a base: these are the even square roots of one, which are
locally `1` or `-1`.

## Main results

* `Checks.SuperLine.exists_rescaled_pairing`: the group and its action for a multiple of the
  pairing.
* `Checks.SuperLine.exists_mulEquiv_reflections`: the continuous maps from the reduced space to
  `{±1}` are the even square roots of one.
* `Checks.SuperLine.exists_equiv_reflections`: so are the smooth maps from the supermanifold to the
  manifold `{±1}`.
-/

open TopologicalSpace Set Filter SuperCommAlgebra Supermanifold
open scoped Manifold ContDiff Topology

namespace Checks.SuperLine

universe u

/-- The pairing `r η θ`, for a number `r` other than zero, gives the group of isometries and its
action for the pairing `η θ`, after all times are multiplied by `r`.  For `r = -1` this is the
reversal of time. -/
theorem exists_rescaled_pairing {A : SuperCommAlgebra.{u}} {r : ℝ} (hr : r ≠ 0) :
    ∃ (e : LineIsometry A ≃ LineIsometry A) (d : LinePoint A ≃ LinePoint A),
      (∀ g, (e g).shift = r • g.shift ∧ (e g).oddIsometry = g.oddIsometry) ∧
      (∀ p, (d p).time = r • p.time ∧ (d p).odd = p.odd) ∧
      (∀ g h, (e (g * h)).shift =
        (e g).shift + (e h).shift + r • ((e g).translation * ((e g).sign * (e h).translation))) ∧
      ∀ g p, (d (g.apply p)).time =
        (e g).shift + (d p).time + r • ((e g).translation * ((e g).sign * (d p).odd)) := by
  have hp : ∀ (c : ℝ) {a : A}, A.parity a = a → A.parity (c • a) = c • a := fun c a h => by
    rw [map_smul, h]
  refine ⟨⟨fun g => ⟨r • g.shift, g.oddIsometry, hp r g.parity_shift⟩,
    fun g => ⟨r⁻¹ • g.shift, g.oddIsometry, hp r⁻¹ g.parity_shift⟩,
    fun g => LineIsometry.ext (inv_smul_smul₀ hr _) rfl,
    fun g => LineIsometry.ext (smul_inv_smul₀ hr _) rfl⟩,
    ⟨fun p => ⟨r • p.time, p.odd, hp r p.parity_time, p.parity_odd⟩,
    fun p => ⟨r⁻¹ • p.time, p.odd, hp r⁻¹ p.parity_time, p.parity_odd⟩,
    fun p => LinePoint.ext (inv_smul_smul₀ hr _) rfl,
    fun p => LinePoint.ext (smul_inv_smul₀ hr _) rfl⟩,
    fun g => ⟨rfl, rfl⟩, fun p => ⟨rfl, rfl⟩, fun g h => ?_, fun g p => ?_⟩
  · exact (smul_add _ _ _).trans (congrArg (· + _) (smul_add _ _ _))
  · exact (smul_add _ _ _).trans (congrArg (· + _) (smul_add _ _ _))

section Reflections

variable {S : Supermanifold.{u}}

/-- The value of a square root of one is a number. -/
theorem chartEval_eq_algebraMap {s : S.functions ⊤} (hs : s * s = 1) (x₀ : S.space) {q : S.space}
    (hq : q ∈ S.chartDomain x₀) :
    S.chartEval x₀ hq (Opens.mem_top q) s = algebraMap ℝ _ (body s q) := by
  have hb : body s q = ExteriorAlgebra.algebraMapInv (S.chartEval x₀ hq (Opens.mem_top q) s) :=
    (S.algebraMapInv_chartEval s x₀ hq (Opens.mem_top q)).symm
  rw [hb]
  have hw : S.chartEval x₀ hq (Opens.mem_top q) s * S.chartEval x₀ hq (Opens.mem_top q) s = 1 := by
    rw [← map_mul, hs, map_one]
  generalize S.chartEval x₀ hq (Opens.mem_top q) s = w at hw ⊢
  set r := ExteriorAlgebra.algebraMapInv w with hr
  have hrr : r * r = 1 := by rw [hr, ← map_mul, hw, map_one]
  have hr0 : r ≠ 0 := fun h => by rw [h, zero_mul] at hrr; exact zero_ne_one hrr
  have hn : IsNilpotent (nilPart w) := ⟨_, nilPart_pow w⟩
  have hu : IsUnit (algebraMap ℝ (ExteriorAlgebra ℝ (Fin S.oddDim → ℝ)) (2 * r) + nilPart w) :=
    hn.isUnit_add_left_of_commute ((mul_ne_zero two_ne_zero hr0).isUnit.map _)
      (Algebra.commutes _ _).symm
  have hz : (algebraMap ℝ (ExteriorAlgebra ℝ (Fin S.oddDim → ℝ)) (2 * r) + nilPart w) *
      nilPart w = 0 := by
    have hc := Algebra.commutes r w
    have h1 : algebraMap ℝ (ExteriorAlgebra ℝ (Fin S.oddDim → ℝ)) r * algebraMap ℝ _ r = 1 := by
      rw [← map_mul, hrr, map_one]
    rw [nilPart, ← hr, map_mul, map_ofNat, two_mul]
    calc _ = w * w - algebraMap ℝ _ r * algebraMap ℝ _ r +
        (algebraMap ℝ _ r * w - w * algebraMap ℝ _ r) := by noncomm_ring
      _ = 0 := by rw [hw, h1, hc, sub_self, sub_self, add_zero]
  exact sub_eq_zero.mp (hu.mul_right_eq_zero.mp hz)

/-- A square root of one is `1` or `-1` at every point. -/
theorem body_eq {s : S.functions ⊤} (hs : s * s = 1) (x : S.space) :
    body s x = 1 ∨ body s x = -1 := by
  refine mul_self_eq_one_iff.mp ?_
  rw [← body_mul, hs, ← map_one (algebraMap ℝ (S.functions ⊤)), body_algebraMap]

/-- **The points of `{±1}` over a supermanifold are its even square roots of one**: the continuous
maps from the reduced space to `{±1}`, with the product of their values, are the even functions with
square one, each having the values of its map. -/
theorem exists_mulEquiv_reflections (S : Supermanifold.{u}) :
    ∃ e : C(S.space, ℤˣ) ≃* (S.functions ⊤).reflections,
      ∀ (ε : C(S.space, ℤˣ)) (x : S.space), ∃ U : Opens S.space, x ∈ U ∧
        S.restrict (le_top : U ≤ ⊤) (((e ε : (S.functions ⊤)ˣ) : S.functions ⊤)) =
          algebraMap ℝ _ ((ε x : ℤ) : ℝ) := by
  have key : ∀ ε : C(S.space, ℤˣ), ∃! a : S.functions ⊤, ∀ x₀ q (hq : q ∈ S.chartDomain x₀)
      (hqV : q ∈ (⊤ : Opens S.space)),
      S.chartEval x₀ hq hqV a = algebraMap ℝ _ ((ε q : ℤ) : ℝ) := fun ε =>
    S.existsUnique_chartEval ⊤ (fun _ q _ _ => algebraMap ℝ _ ((ε q : ℤ) : ℝ)) fun p _ =>
      ⟨⟨ε ⁻¹' {ε p}, (isOpen_discrete _).preimage ε.continuous⟩, le_top,
        algebraMap ℝ _ ((ε p : ℤ) : ℝ), rfl, fun x₀ q hq hqW => by
          rw [AlgHom.commutes, show ε q = ε p from hqW]⟩
  choose a ha _ using key
  have hm : ∀ ε ε', a (ε * ε') = a ε * a ε' := fun ε ε' => S.ext_chartEval fun x₀ q hq hqV => by
    rw [map_mul, ha, ha, ha, ← map_mul, ContinuousMap.mul_apply, Units.val_mul, Int.cast_mul]
  have hs : ∀ ε, a ε * a ε = 1 := fun ε => S.ext_chartEval fun x₀ q hq hqV => by
    rw [map_mul, ha, ← map_mul, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
      Int.cast_one, map_one, map_one]
  have hp : ∀ ε, (S.functions ⊤).parity (a ε) = a ε := fun ε =>
    S.ext_chartEval fun x₀ q hq hqV => by rw [S.chartEval_parity, ha, AlgHom.commutes]
  have hb : ∀ ε x, body (a ε) x = ((ε x : ℤ) : ℝ) := fun ε x =>
    (congrArg ExteriorAlgebra.algebraMapInv (ha ε x x (S.mem_chartDomain x) trivial)).trans
      (ExteriorAlgebra.algebraMap_leftInverse _ _)
  let f : C(S.space, ℤˣ) →* (S.functions ⊤).reflections := MonoidHom.mk'
    (fun ε => ⟨⟨a ε, a ε, hs ε, hs ε⟩, hp ε, hs ε⟩) fun ε ε' => Subtype.ext (Units.ext (hm ε ε'))
  have hf : Function.Bijective f := by
    refine ⟨fun ε ε' h => ContinuousMap.ext fun x => Units.ext (Int.cast_injective (α := ℝ) ?_),
      fun u => ?_⟩
    · rw [← hb, ← hb, show a ε = a ε' from congrArg Units.val (congrArg Subtype.val h)]
    · let s : S.functions ⊤ := (u : (S.functions ⊤)ˣ)
      have hss : s * s = 1 := u.2.2
      let σ : S.space → ℤˣ := fun x => if 0 < body s x then 1 else -1
      have hσ : IsLocallyConstant σ := (IsLocallyConstant.iff_eventually_eq σ).mpr fun x => by
        have ho : IsOpen {y | 0 < body s y * body s x} :=
          isOpen_lt continuous_const ((continuous_body s).mul continuous_const)
        have hx : x ∈ {y | 0 < body s y * body s x} := by
          show 0 < body s x * body s x
          rw [← body_mul, hss, ← map_one (algebraMap ℝ (S.functions ⊤)), body_algebraMap]
          exact one_pos
        filter_upwards [ho.mem_nhds hx] with y hy
        have hy' : 0 < body s y * body s x := hy
        rcases body_eq hss x with h | h <;> rcases body_eq hss y with h' | h' <;>
          simp only [σ, h, h'] at hy' ⊢ <;> norm_num at hy'
      refine ⟨⟨σ, hσ.continuous⟩, Subtype.ext (Units.ext (S.ext_chartEval fun x₀ q hq hqV => ?_))⟩
      refine (ha _ x₀ q hq hqV).trans (Eq.trans ?_ (chartEval_eq_algebraMap hss x₀ hq).symm)
      refine congrArg _ ?_
      show (((if 0 < body s q then 1 else -1 : ℤˣ) : ℤ) : ℝ) = body s q
      rcases body_eq hss q with h | h <;> rw [h] <;> norm_num
  refine ⟨MulEquiv.ofBijective f hf, fun ε x => ⟨⟨ε ⁻¹' {ε x}, (isOpen_discrete _).preimage
    ε.continuous⟩, rfl, S.ext_chartEval fun x₀ q hq hqV => ?_⟩⟩
  rw [AlgHom.commutes, S.chartEval_restrict]
  exact (ha ε x₀ q hq trivial).trans (by rw [show ε q = ε x from hqV])

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  [ChartedSpace H ℤˣ] [IsManifold I ∞ ℤˣ]

/-- The smooth maps from a supermanifold to the manifold `{±1}` are its even square roots of one, by
the pullback of the coordinate. -/
theorem exists_equiv_reflections (S : Supermanifold.{0}) :
    ∃ e : MapToManifold I ℤˣ S ≃ (S.functions ⊤).reflections,
      ∀ (φ : MapToManifold I ℤˣ S) (f : C^∞⟮I, ℤˣ; 𝓘(ℝ), ℝ⟯), (∀ ε, f ε = ((ε : ℤ) : ℝ)) →
        φ.pullback f = ((e φ : (S.functions ⊤)ˣ) : S.functions ⊤) := by
  let c : C^∞⟮I, ℤˣ; 𝓘(ℝ), ℝ⟯ := ⟨fun ε => ((ε : ℤ) : ℝ), contMDiff_of_discreteTopology⟩
  have hc : c * c = 1 := ContMDiffMap.ext fun ε => by
    show ((ε : ℤ) : ℝ) * ((ε : ℤ) : ℝ) = 1
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  have hf : ∀ f : C^∞⟮I, ℤˣ; 𝓘(ℝ), ℝ⟯, f = algebraMap ℝ _ ((f 1 + f (-1)) / 2) +
      ((f 1 - f (-1)) / 2) • c := fun f => ContMDiffMap.ext fun ε => by
    show f ε = (f 1 + f (-1)) / 2 + (f 1 - f (-1)) / 2 * ((ε : ℤ) : ℝ)
    rcases Int.units_eq_one_or ε with rfl | rfl <;> push_cast <;> ring
  have hφ : ∀ φ : MapToManifold I ℤˣ S, φ.pullback c * φ.pullback c = 1 := fun φ => by
    rw [← map_mul, hc, map_one]
  let e : MapToManifold I ℤˣ S → (S.functions ⊤).reflections := fun φ =>
    ⟨⟨φ.pullback c, φ.pullback c, hφ φ, hφ φ⟩, φ.parity_pullback c, hφ φ⟩
  have he : Function.Bijective e := by
    refine ⟨fun φ ψ h => MapToManifold.ext (AlgHom.ext fun f => ?_), fun u => ?_⟩
    · have h' : φ.pullback c = ψ.pullback c := congrArg Units.val (congrArg Subtype.val h)
      rw [hf f, map_add, map_add, map_smul, map_smul, AlgHom.commutes, AlgHom.commutes, h']
    · let s : S.functions ⊤ := (u : (S.functions ⊤)ˣ)
      have hss : s * s = 1 := u.2.2
      have hs : (S.functions ⊤).parity s = s := u.2.1
      let p : C^∞⟮I, ℤˣ; 𝓘(ℝ), ℝ⟯ →ₗ[ℝ] S.functions ⊤ :=
        { toFun := fun f => ((f 1 + f (-1)) / 2) • (1 : S.functions ⊤) + ((f 1 - f (-1)) / 2) • s
          map_add' := fun f g => by
            simp only [ContMDiffMap.coe_add, Pi.add_apply]
            module
          map_smul' := fun r f => by
            simp only [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            module }
      have hp : ∀ f, p f = ((f 1 + f (-1)) / 2) • (1 : S.functions ⊤) + ((f 1 - f (-1)) / 2) • s :=
        fun _ => rfl
      refine ⟨⟨AlgHom.ofLinearMap p ?_ fun f g => ?_, fun f => ?_⟩, Subtype.ext (Units.ext ?_)⟩
      · rw [hp]
        simp
      · simp only [hp, ContMDiffMap.coe_mul, Pi.mul_apply, add_mul, mul_add, smul_mul_smul_comm,
          hss, one_mul, mul_one]
        module
      · show (S.functions ⊤).parity (p f) = p f
        rw [hp, map_add, map_smul, map_smul, map_one (S.functions ⊤).parity, hs]
      · show p c = s
        rw [hp, show c 1 = 1 from by simp [c], show c (-1) = -1 from by simp [c]]
        norm_num
  exact ⟨Equiv.ofBijective e he, fun φ f h => congrArg φ.pullback (ContMDiffMap.ext h)⟩

end Reflections

end Checks.SuperLine
