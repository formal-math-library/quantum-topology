/-
A cylinder with its ends glued by a rotation is a fibred solid torus.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.Basic
import Canon.Manifold3.Models.SeifertSolidTorus

/-!
# Rotated cylinders

The quotient of `D² × ℝ` by `(z, t + 1) ∼ (ω z, t)`, with `ω` a root of unity `exp (2 π i r / k)`,
is the solid torus, and the images of the lines are the fibres of the fibred solid torus of type
`(p, q)`, with `p / q = r / k` reduced.

## Main results

* `Manifold3.exists_seifertFibration_of_rotation`
-/

open Set Metric Topology
open scoped Real

noncomputable section

namespace Manifold3

/-- A point of the disc rotated. -/
private def rot (θ : Circle) (z : closedBall (0 : ℂ) 1) : closedBall (0 : ℂ) 1 :=
  ⟨(θ : ℂ) * z, by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, one_mul]
    exact mem_closedBall_zero_iff.1 z.2⟩

private theorem rot_rot (θ η : Circle) (z : closedBall (0 : ℂ) 1) :
    rot θ (rot η z) = rot (θ * η) z :=
  Subtype.ext (by simp [rot, mul_assoc])

private theorem rot_one (z : closedBall (0 : ℂ) 1) : rot 1 z = z :=
  Subtype.ext (by simp [rot])

/-- **A rotated cylinder is Seifert fibred**: the fibres are the images of the lines. -/
theorem exists_seifertFibration_of_rotation {W : Type*} [TopologicalSpace W] [T2Space W]
    {k : ℕ} (r : ℕ) (h : closedBall (0 : ℂ) 1 × ℝ → W) (hc : Continuous h)
    (hs : Function.Surjective h)
    (hper : ∀ (z z' : closedBall (0 : ℂ) 1) t,
      (z' : ℂ) = Complex.exp (2 * π * r / k * Complex.I) * z → h (z, t + 1) = h (z', t))
    (hinj : InjOn h {p | p.2 ∈ Ico (0 : ℝ) 1}) :
    ∃ S : SeifertFibration W,
      ∀ x y, S.fibres.r x y ↔ ∃ z t s, h (z, t) = x ∧ h (z, s) = y := by
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  let x : ℚ := r / k
  let p : ℤ := x.num
  let q : ℤ := (x.den : ℤ)
  have hq : q ≠ 0 := Int.natCast_ne_zero.2 x.den_nz
  have hq' : (q : ℝ) ≠ 0 := Int.cast_ne_zero.2 hq
  have hpq : IsCoprime p q := Int.isCoprime_iff_nat_coprime.2 (by simpa [q] using x.reduced)
  set c : ℝ := 2 * π * p / q with hcdef
  have hω : ((Circle.exp c : Circle) : ℂ) = Complex.exp (2 * π * r / k * Complex.I) := by
    have hpr : (p : ℝ) / q = (r : ℝ) / k := by
      simp only [p, q, Int.cast_natCast, ← Rat.cast_def, x]
      push_cast
      ring
    rw [Circle.coe_exp, show c = 2 * π * r / k by rw [hcdef, mul_div_assoc, hpr]; ring]
    push_cast
    rfl
  -- whole turns
  have hint : ∀ (n : ℤ) z t, h (z, t + n) = h (rot (Circle.exp (c * n)) z, t) := by
    have hone : ∀ z t, h (z, t + 1) = h (rot (Circle.exp c) z, t) := fun z t =>
      hper z _ t (by rw [← hω]; rfl)
    intro n
    induction n using Int.induction_on with
    | zero => simp [rot_one]
    | succ n ih =>
      intro z t
      push_cast
      rw [← add_assoc, hone, ← Int.cast_natCast, ih, rot_rot, ← Circle.exp_add]
      congr
      ring
    | pred n ih =>
      intro z t
      have h1 := hone (rot (Circle.exp (-c)) z) (t + ((-n - 1 : ℤ) : ℝ))
      rw [rot_rot, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero, rot_one] at h1
      rw [← h1, show t + ((-n - 1 : ℤ) : ℝ) + 1 = t + ((-n : ℤ) : ℝ) by push_cast; ring, ih,
        rot_rot, ← Circle.exp_add]
      congr
      push_cast
      ring
  let Φ : closedBall (0 : ℂ) 1 × ℝ → closedBall (0 : ℂ) 1 × Circle := fun a =>
    (rot (Circle.exp (c * a.2)) a.1, Circle.exp (2 * π * a.2))
  let norm : closedBall (0 : ℂ) 1 × ℝ → closedBall (0 : ℂ) 1 × ℝ := fun a =>
    (rot (Circle.exp (c * ⌊a.2⌋)) a.1, Int.fract a.2)
  have hh : ∀ a, h (norm a) = h a := fun a => by
    rw [← hint, Int.fract_add_floor]
  have hΦn : ∀ a, Φ (norm a) = Φ a := fun a => by
    refine Prod.ext ?_ ?_
    · show rot _ (rot _ _) = _
      rw [rot_rot, ← Circle.exp_add, ← mul_add, Int.fract_add_floor]
    · show Circle.exp _ = _
      rw [Circle.exp_eq_exp]
      refine ⟨-⌊a.2⌋, ?_⟩
      simp only [norm, Int.fract]
      push_cast
      ring
  have hΦi : InjOn Φ {a | a.2 ∈ Ico (0 : ℝ) 1} := by
    rintro ⟨z, t⟩ (ht : t ∈ Ico _ _) ⟨z', t'⟩ (ht' : t' ∈ Ico _ _) he
    obtain ⟨he1, he2⟩ := Prod.mk.inj he
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he2
    have hm' : t - t' = m := by nlinarith [Real.pi_pos]
    obtain rfl : m = 0 := by
      refine Int.abs_lt_one_iff.1 ?_
      have : |(m : ℝ)| < 1 := hm' ▸ abs_lt.2
        ⟨by linarith [ht.1, ht'.2], by linarith [ht.2, ht'.1]⟩
      exact_mod_cast this
    obtain rfl : t = t' := by simpa [sub_eq_zero] using hm'
    refine Prod.ext ?_ rfl
    exact Subtype.ext (mul_left_cancel₀ (Circle.coe_ne_zero _) (congrArg Subtype.val he1))
  have hnorm : ∀ a, norm a ∈ {a | a.2 ∈ Ico (0 : ℝ) 1} := fun a =>
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hker : ∀ a b, h a = h b ↔ Φ a = Φ b := fun a b => by
    rw [← hh a, ← hh b, hinj.eq_iff (hnorm a) (hnorm b), ← hΦn a, ← hΦn b,
      hΦi.eq_iff (hnorm a) (hnorm b)]
  have hΦs : Function.Surjective Φ := fun ⟨v, w⟩ => by
    let t := Complex.arg w / (2 * π)
    refine ⟨(rot (Circle.exp (-(c * t))) v, t), Prod.ext ?_ ?_⟩
    · show rot _ (rot _ _) = v
      rw [rot_rot, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero, rot_one]
    · show Circle.exp _ = w
      rw [show 2 * π * t = Complex.arg w by simp only [t]; field_simp, Circle.exp_arg]
  have hΦc : Continuous Φ := by
    refine (Continuous.subtype_mk ?_ _).prodMk (by fun_prop)
    fun_prop
  let g : closedBall (0 : ℂ) 1 × Circle → W := h ∘ Function.surjInv hΦs
  have hg : ∀ a, g (Φ a) = h a := fun a => (hker _ _).2 (Function.surjInv_eq hΦs _)
  have hgc : Continuous g := by
    let K : closedBall (0 : ℂ) 1 × Icc (0 : ℝ) 1 → closedBall (0 : ℂ) 1 × Circle := fun a =>
      Φ (a.1, a.2)
    have hK : Continuous K := hΦc.comp (by fun_prop)
    have hKs : Function.Surjective K := fun b => by
      obtain ⟨a, rfl⟩ := hΦs b
      exact ⟨((norm a).1, ⟨(norm a).2, Ico_subset_Icc_self (hnorm a)⟩), hΦn a⟩
    refine (hK.isClosedMap.isQuotientMap hK hKs).continuous_iff.2 ?_
    exact (hc.comp (by fun_prop : Continuous fun a : closedBall (0 : ℂ) 1 × Icc (0 : ℝ) 1 =>
      (a.1, (a.2 : ℝ)))).congr fun a => (hg _).symm
  have hgb : Function.Bijective g := by
    refine ⟨fun a b hab => ?_, fun w => ?_⟩
    · obtain ⟨a, rfl⟩ := hΦs a
      obtain ⟨b, rfl⟩ := hΦs b
      rw [hg, hg] at hab
      exact (hker a b).1 hab
    · obtain ⟨a, rfl⟩ := hs w
      exact ⟨Φ a, hg a⟩
  let e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hgb) hgc
  have he : ∀ a, e.symm (h a) = Φ a := fun a => by
    rw [Homeomorph.symm_apply_eq]
    exact (hg a).symm
  -- turning is moving along the lines
  have hact : ∀ z t u, solidTorusAct p q (Circle.exp (2 * π * u / q)) (Φ (z, t)) =
      Φ (z, t + u) := fun z t u => by
    have hz : ∀ m : ℤ, Circle.exp (2 * π * u / q) ^ m = Circle.exp (m * (2 * π * u / q)) :=
      fun m => by rw [← zsmul_eq_mul, Circle.exp_zsmul]
    refine Prod.ext (Subtype.ext ?_) ?_
    · show ((Circle.exp (2 * π * u / q) ^ p : Circle) : ℂ) * (_ * (z : ℂ)) = _ * (z : ℂ)
      rw [hz, ← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add]
      congr 3
      rw [hcdef]
      field_simp
      ring
    · show Circle.exp _ ^ q * Circle.exp _ = Circle.exp _
      rw [hz, ← Circle.exp_add]
      congr 1
      field_simp
      ring
  refine ⟨(SeifertFibration.ofLocalModels isOrientableManifold_solidTorus
    (fibredSolidTorus p q) fun _ => ⟨univ, p, q, Homeomorph.Set.univ _, Filter.univ_mem,
      fun _ _ _ _ => mem_univ _, hpq, hq, fun _ _ => Iff.rfl⟩).map e, fun a b => ?_⟩
  show (fibredSolidTorus p q).r (e.symm a) (e.symm b) ↔ _
  rw [fibredSolidTorus_rel_iff]
  obtain ⟨⟨z, t⟩, rfl⟩ := hs a
  constructor
  · rintro ⟨θ, hθ⟩
    obtain ⟨τ, rfl⟩ := Circle.exp_surjective θ
    refine ⟨z, t, t + q * τ / (2 * π), rfl, ?_⟩
    rw [← e.apply_symm_apply b, hθ, he,
      show τ = 2 * π * (q * τ / (2 * π)) / q by field_simp, hact, ← he, e.apply_symm_apply]
    congr
    field_simp
  · rintro ⟨z', t', s, hz', rfl⟩
    refine ⟨Circle.exp (2 * π * (s - t') / q), ?_⟩
    rw [← hz', he, he, hact, add_sub_cancel]

end Manifold3

end
