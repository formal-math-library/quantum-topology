/-
Fibred solid tori of Seifert fibred spaces in the form of the source.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.Model
import Canon.Manifold3.FibredTube

/-!
# Fibred solid tori as glued cylinders

In Purcell's *Hyperbolic knot theory*, Definition 8.18, the Seifert fibred solid torus of type
`(p, q)` is the solid cylinder `D² × [0, 1]`, fibred by intervals, with its bottom glued to its top
by the rotation through `2πp/q`.  The library has `Manifold3.fibredSolidTorus p q`, a partition of
`D² × S¹`, and in a Seifert fibred space the structure `Manifold3.SeifertFibration.FibredTube`.
Both agree with the glued cylinder.

## Main results

* `Checks.FibredTube.homeomorph`: the glued cylinder is `D² × S¹`.
* `Checks.FibredTube.fibration_eq_comap`: its fibres are those of `fibredSolidTorus p q`.
* `Checks.FibredTube.exists_fibredTube_iff`: the images of the tubes of type `(p, q)` are the
  neighbourhoods of fibres that are homeomorphic to the glued cylinder, fibres going to fibres.
-/

open Set Metric Real Manifold3
open scoped Topology ComplexConjugate

noncomputable section

namespace Checks.FibredTube

/-- The solid cylinder `D² × [0, 1]`. -/
abbrev Cylinder : Type := closedBall (0 : ℂ) 1 × Icc (0 : ℝ) 1

/-- The point `(x, 0)` of the bottom is glued to the point `(exp (2πi p/q) x, 1)` of the top. -/
def IsGlued (p q : ℤ) (a b : Cylinder) : Prop :=
  (a.2 : ℝ) = 0 ∧ (b.2 : ℝ) = 1 ∧ (b.1 : ℂ) = Circle.exp (2 * π * p / q) * (a.1 : ℂ)

/-- The solid torus of type `(p, q)`: the cylinder with its ends glued. -/
abbrev SolidTorus (p q : ℤ) : Type := Quot (IsGlued p q)

/-- The fibres of the solid torus of type `(p, q)`: the circles into which the intervals
`{x} × [0, 1]` are glued. -/
def fibration (p q : ℤ) : Setoid (SolidTorus p q) :=
  Relation.EqvGen.setoid fun u v => ∃ a b : Cylinder, a.1 = b.1 ∧ Quot.mk _ a = u ∧ Quot.mk _ b = v

/-- The fibre `{0} × [0, 1]`. -/
def core (p q : ℤ) : Set (SolidTorus p q) := Quot.mk _ '' {a | (a.1 : ℂ) = 0}

/-- The mirror image of a point of the disc. -/
def mirror (z : closedBall (0 : ℂ) 1) : closedBall (0 : ℂ) 1 :=
  ⟨conj (z : ℂ), by rw [mem_closedBall_zero_iff, RCLike.norm_conj]
                    exact mem_closedBall_zero_iff.1 z.2⟩

/-- The mirror image of a point of the disc depends continuously on the point. -/
theorem continuous_mirror : Continuous mirror :=
  (Complex.continuous_conj.comp continuous_subtype_val).subtype_mk _

/-- The mirror image of the mirror image of a point is the point. -/
theorem mirror_mirror (z : closedBall (0 : ℂ) 1) : mirror (mirror z) = z :=
  Subtype.ext (Complex.conj_conj _)

/-- The map from the cylinder to `D² × S¹` that winds the intervals around the fibres. -/
def wind (p q : ℤ) (a : Cylinder) : closedBall (0 : ℂ) 1 × Circle :=
  solidTorusAct p q (Circle.exp (2 * π * a.2 / q)) (mirror a.1, 1)

variable {p q : ℤ}

/-- The map that winds the intervals around the fibres is continuous. -/
theorem continuous_wind : Continuous (wind p q) := by
  refine (continuous_solidTorusAct p q).comp (Continuous.prodMk
    (Circle.exp.continuous.comp (by fun_prop)) ?_)
  exact (continuous_mirror.comp continuous_fst).prodMk continuous_const

/-- At the height `t` the point `x` of the disc goes to its mirror image, turned through the angle
`2πpt/q`. -/
theorem wind_fst (a : Cylinder) :
    ((wind p q a).1 : ℂ) = Circle.exp (2 * π * p / q * a.2) * conj (a.1 : ℂ) := by
  change ((Circle.exp (2 * π * a.2 / q) ^ p : Circle) : ℂ) * conj (a.1 : ℂ) = _
  rw [← Circle.exp_zsmul, zsmul_eq_mul]
  congr 3
  ring

/-- The height is sent to the circle by `t ↦ exp (2πit)`. -/
theorem wind_snd (hq : q ≠ 0) (a : Cylinder) : (wind p q a).2 = Circle.exp (2 * π * a.2) := by
  change Circle.exp (2 * π * a.2 / q) ^ q * 1 = _
  have hq' : (q : ℝ) ≠ 0 := Int.cast_ne_zero.2 hq
  rw [mul_one, ← Circle.exp_zsmul, zsmul_eq_mul]
  congr 1
  field_simp

/-- The conjugate of the point of the unit circle with the angle `t` has the angle `-t`. -/
theorem conj_exp (t : ℝ) : conj (Circle.exp t : ℂ) = (Circle.exp (-t) : ℂ) := by
  rw [Circle.exp_neg, Circle.coe_inv_eq_conj]

/-- Glued points have the same image. -/
theorem wind_eq_of_isGlued (hq : q ≠ 0) {a b : Cylinder} (h : IsGlued p q a b) :
    wind p q a = wind p q b := by
  obtain ⟨ha, hb, h⟩ := h
  refine Prod.ext (Subtype.ext ?_) ?_
  · rw [wind_fst, wind_fst, ha, hb, h, (starRingEnd ℂ).map_mul, conj_exp, ← mul_assoc,
      ← Circle.coe_mul, ← Circle.exp_add]
    simp
  · rw [wind_snd hq, wind_snd hq, ha, hb]
    simp

/-- Points with the same image are equal or glued. -/
theorem eq_or_isGlued_of_wind_eq (hq : q ≠ 0) {a b : Cylinder} (h : wind p q a = wind p q b) :
    a = b ∨ IsGlued p q a b ∨ IsGlued p q b a := by
  have h₁ : (Circle.exp (2 * π * p / q * a.2) : ℂ) * conj (a.1 : ℂ) =
      Circle.exp (2 * π * p / q * b.2) * conj (b.1 : ℂ) := by
    rw [← wind_fst, ← wind_fst, h]
  have h₂ : Circle.exp (2 * π * a.2) = Circle.exp (2 * π * b.2) := by
    rw [← wind_snd (p := p) hq, ← wind_snd (p := p) hq, h]
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h₂
  have hm' : (a.2 : ℝ) = b.2 + m := by
    have : 2 * π * ((a.2 : ℝ) - b.2 - m) = 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_left (by positivity)
    linarith
  have key : ∀ {a b : Cylinder}, (Circle.exp (2 * π * p / q * a.2) : ℂ) * conj (a.1 : ℂ) =
      Circle.exp (2 * π * p / q * b.2) * conj (b.1 : ℂ) → (a.2 : ℝ) = b.2 + 1 →
      IsGlued p q b a := fun {a b} h₁ h => by
    have ha := a.2.2.2
    have hb := b.2.2.1
    have hb0 : (b.2 : ℝ) = 0 := by linarith
    have ha1 : (a.2 : ℝ) = 1 := by linarith
    refine ⟨hb0, ha1, ?_⟩
    rw [ha1, hb0] at h₁
    have := congrArg conj h₁
    simp only [(starRingEnd ℂ).map_mul, Complex.conj_conj, conj_exp, mul_one, mul_zero,
      Circle.exp_zero, Circle.coe_one, one_mul] at this
    rw [← this, ← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add]
    simp
  have hle : (m : ℝ) ≤ 1 := by linarith [a.2.2.2, b.2.2.1]
  have hge : (-1 : ℝ) ≤ m := by linarith [a.2.2.1, b.2.2.2]
  have : m = 0 ∨ m = 1 ∨ m = -1 := by
    have : m ≤ 1 := by exact_mod_cast hle
    have : -1 ≤ m := by exact_mod_cast hge
    omega
  rcases this with rfl | rfl | rfl
  · have h2 : a.2 = b.2 := Subtype.ext (by simpa using hm')
    rw [h2] at h₁
    refine Or.inl (Prod.ext (Subtype.ext ?_) h2)
    exact (starRingEnd ℂ).injective (mul_left_cancel₀ (Circle.coe_ne_zero _) h₁)
  · exact Or.inr (Or.inr (key h₁ (by simpa using hm')))
  · exact Or.inr (Or.inl (key h₁.symm (by push_cast at hm'; linarith)))

/-- Every point of `D² × S¹` is an image. -/
theorem surjective_wind (hq : q ≠ 0) : Function.Surjective (wind p q) := by
  rintro ⟨z, w⟩
  obtain ⟨s, rfl⟩ := Circle.exp_surjective w
  let t : Icc (0 : ℝ) 1 := ⟨Int.fract (s / (2 * π)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  let x := (solidTorusAct p q (Circle.exp (2 * π * t / q))⁻¹ (z, Circle.exp s)).1
  refine ⟨(mirror x, t), Prod.ext (Subtype.ext ?_) ?_⟩
  · change (((Circle.exp (2 * π * t / q)) ^ p : Circle) : ℂ) * (mirror (mirror x) : ℂ) = z
    rw [mirror_mirror]
    change (((Circle.exp (2 * π * t / q)) ^ p : Circle) : ℂ) *
      ((((Circle.exp (2 * π * t / q))⁻¹ ^ p : Circle) : ℂ) * z) = z
    rw [← mul_assoc, ← Circle.coe_mul, inv_zpow, mul_inv_cancel, Circle.coe_one, one_mul]
  · rw [wind_snd hq]
    change Circle.exp (2 * π * Int.fract (s / (2 * π))) = Circle.exp s
    have : 2 * π * Int.fract (s / (2 * π)) = s - ⌊s / (2 * π)⌋ * (2 * π) := by
      rw [Int.fract]
      field_simp
    rw [this, Circle.exp_sub, Circle.exp_int_mul_two_pi, div_one]

/-- **The glued cylinder** of type `(p, q)` is the solid torus `D² × S¹`. -/
def homeomorph (p : ℤ) {q : ℤ} (hq : q ≠ 0) : SolidTorus p q ≃ₜ closedBall (0 : ℂ) 1 × Circle :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
    (Quot.lift (wind p q) fun _ _ => wind_eq_of_isGlued hq) ⟨by
      rintro ⟨a⟩ ⟨b⟩ h
      rcases eq_or_isGlued_of_wind_eq hq h with rfl | h | h
      exacts [rfl, Quot.sound h, (Quot.sound h).symm], fun y =>
      (surjective_wind hq y).imp' (Quot.mk _) fun _ h => h⟩)
      (continuous_quot_lift _ continuous_wind)

/-- The homeomorphism takes the class of a point of the cylinder to the image of the point under the
winding map. -/
theorem homeomorph_mk (hq : q ≠ 0) (a : Cylinder) :
    homeomorph p hq (Quot.mk _ a) = wind p q a := rfl

/-- The rotation of the disc through the angle `t`. -/
def turn (t : ℝ) (z : closedBall (0 : ℂ) 1) : closedBall (0 : ℂ) 1 :=
  ⟨Circle.exp t * (z : ℂ), by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, one_mul]
    exact mem_closedBall_zero_iff.1 z.2⟩

/-- Two points of the cylinder whose intervals differ by a power of the rotation lie on one
fibre. -/
theorem fibration_of_eq_turn (k : ℤ) {a b : Cylinder} (h : b.1 = turn (2 * π * p / q * k) a.1) :
    fibration p q (Quot.mk _ a) (Quot.mk _ b) := by
  have same : ∀ {a b : Cylinder}, a.1 = b.1 → fibration p q (Quot.mk _ a) (Quot.mk _ b) :=
    fun {a b} h => Relation.EqvGen.rel _ _ ⟨a, b, h, rfl, rfl⟩
  have step : ∀ z : closedBall (0 : ℂ) 1, fibration p q (Quot.mk _ (z, 0))
      (Quot.mk _ (turn (2 * π * p / q) z, 0)) := fun z => by
    rw [Quot.sound (r := IsGlued p q) (a := (z, 0)) (b := (turn (2 * π * p / q) z, 1))
      ⟨rfl, rfl, rfl⟩]
    exact same rfl
  have add : ∀ (s t : ℝ) (z : closedBall (0 : ℂ) 1), turn s (turn t z) = turn (s + t) z :=
    fun s t z => Subtype.ext (by simp [turn, Circle.exp_add, mul_assoc])
  have pow : ∀ (n : ℕ) (z : closedBall (0 : ℂ) 1), fibration p q (Quot.mk _ (z, 0))
      (Quot.mk _ (turn (2 * π * p / q * n) z, 0)) := fun n z => by
    induction n with
    | zero => exact same (Subtype.ext (by simp [turn]))
    | succ n ih =>
      refine (fibration p q).trans' ih ?_
      convert step (turn (2 * π * p / q * n) z) using 3
      rw [add]
      congr 1
      push_cast
      ring
  have start : fibration p q (Quot.mk _ (a.1, 0)) (Quot.mk _ (b.1, 0)) := by
    obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
    · rw [h]
      exact pow n a.1
    · convert (fibration p q).symm' (pow n b.1) using 3
      rw [h, add]
      exact Subtype.ext (by simp [turn])
  exact (fibration p q).trans' (same (b := (a.1, 0)) rfl)
    ((fibration p q).trans' start (same (a := (b.1, 0)) rfl))

/-- **The fibres of the glued cylinder** are those of `Manifold3.fibredSolidTorus p q`. -/
theorem fibration_eq_comap (hq : q ≠ 0) :
    fibration p q = (fibredSolidTorus p q).comap (homeomorph p hq) := by
  have hwind : ∀ a : Cylinder, (fibredSolidTorus p q) (mirror a.1, 1) (wind p q a) := fun a =>
    fibredSolidTorus_rel_iff.2 ⟨_, rfl⟩
  refine le_antisymm (Setoid.eqvGen_le ?_) ?_
  · rintro _ _ ⟨a, b, h, rfl, rfl⟩
    exact (fibredSolidTorus p q).trans' ((fibredSolidTorus p q).symm' (hwind a)) (h ▸ hwind b)
  · rintro ⟨a⟩ ⟨b⟩ h
    have := (fibredSolidTorus p q).trans' ((fibredSolidTorus p q).trans' (hwind a) h)
      ((fibredSolidTorus p q).symm' (hwind b))
    obtain ⟨k, hk⟩ := (fibredSolidTorus_rel_iff_of_snd_eq hq (x := (mirror a.1, 1))
      (y := (mirror b.1, 1)) rfl).1 this
    refine fibration_of_eq_turn (-k) (Subtype.ext ?_)
    have := congrArg conj hk
    rw [(starRingEnd ℂ).map_mul, conj_exp] at this
    simpa [mirror, turn] using this

/-- The middle fibre of the glued cylinder is the core of `D² × S¹`. -/
theorem mem_core_iff (hq : q ≠ 0) {u : SolidTorus p q} :
    u ∈ core p q ↔ ((homeomorph p hq u).1 : ℂ) = 0 := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [homeomorph_mk, wind_fst, show (a.1 : ℂ) = 0 from ha, map_zero, mul_zero]
  · obtain ⟨a⟩ := u
    intro h
    rw [homeomorph_mk, wind_fst, mul_eq_zero, or_iff_right (Circle.coe_ne_zero _), map_eq_zero] at h
    exact ⟨a, h, rfl⟩

variable {M : Type*} [TopologicalSpace M] {S : SeifertFibration M} {N c : Set M}

/-- **Fibred solid tori of the source.**  A set `N` is the image of a tube of type `(p, q)` with
core `c` exactly when it is a neighbourhood of `c` with a homeomorphism to the glued cylinder of
type `(p, q)` under which the circles of the cylinder are fibres of `M`, the middle one being
`c`. -/
theorem exists_fibredTube_iff {q : ℕ} (hq : 0 < q) (hpq : IsCoprime p q) :
    (∃ V : S.FibredTube, V.p = p ∧ V.α = q ∧ range V.toFun = N ∧ V.core = c) ↔
      N ∈ 𝓝ˢ c ∧ ∃ e : SolidTorus p q ≃ₜ N,
        (∀ F ∈ (fibration p q).classes, (fun u => (e u : M)) '' F ∈ S.fibres.classes) ∧
          (fun u => (e u : M)) '' core p q = c := by
  have hq' : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  have hfib : ∀ u v : SolidTorus p q, fibration p q u v ↔
      fibredSolidTorus p q (homeomorph p hq' u) (homeomorph p hq' v) := fun u v => by
    rw [fibration_eq_comap hq', Setoid.comap_rel]
  constructor
  · rintro ⟨V, rfl, rfl, rfl, rfl⟩
    have hrel : ∀ u v : SolidTorus V.p V.α, fibration V.p V.α u v ↔ S.fibres
        (V.toFun (homeomorph V.p hq' u)) (V.toFun (homeomorph V.p hq' v)) := fun u v => by
      rw [hfib, ← V.comap_fibres, Setoid.comap_rel]
    refine ⟨V.range_mem_nhdsSet, (homeomorph V.p hq').trans
      V.isClosedEmbedding.isEmbedding.toHomeomorph, ?_, ?_⟩
    · rintro _ ⟨v, rfl⟩
      refine ⟨V.toFun (homeomorph V.p hq' v), Set.ext fun m => ⟨?_, fun h => ?_⟩⟩
      · rintro ⟨u, hu, rfl⟩
        exact (hrel u v).1 hu
      · obtain ⟨y, rfl⟩ := V.mem_range_of_rel _ _ (S.fibres.symm' h) ⟨_, rfl⟩
        obtain ⟨u, rfl⟩ := (homeomorph V.p hq').surjective y
        exact ⟨u, (hrel u v).2 h, rfl⟩
    · refine Set.ext fun m => ⟨?_, ?_⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨_, (mem_core_iff hq').1 hu, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨u, rfl⟩ := (homeomorph V.p hq').surjective y
        exact ⟨u, (mem_core_iff hq').2 hy, rfl⟩
  · rintro ⟨hN, e, hF, rfl⟩
    have := S.isOrientableManifold.1
    let φ : closedBall (0 : ℂ) 1 × Circle → M := fun y => e ((homeomorph p hq').symm y)
    have hinj : Function.Injective φ := Subtype.val_injective.comp
      (e.injective.comp (homeomorph p hq').symm.injective)
    have hrange : range φ = N := by
      refine Set.ext fun m => ⟨?_, fun hm => ?_⟩
      · rintro ⟨y, rfl⟩
        exact (e _).2
      · obtain ⟨u, hu⟩ := e.surjective ⟨m, hm⟩
        exact ⟨homeomorph p hq' u, by simp [φ, hu]⟩
    have hclass : ∀ y, φ '' {x | fibredSolidTorus p q x y} = {m | S.fibres m (φ y)} := fun y => by
      have himage : φ '' {x | fibredSolidTorus p q x y} = (fun u => (e u : M)) ''
          {u | fibration p q u ((homeomorph p hq').symm y)} := by
        refine Set.ext fun m => ⟨?_, ?_⟩
        · rintro ⟨x, hx, rfl⟩
          exact ⟨_, (hfib _ _).2 (by simpa using hx), rfl⟩
        · rintro ⟨u, hu, rfl⟩
          exact ⟨homeomorph p hq' u, by simpa using (hfib _ _).1 hu, by simp [φ]⟩
      obtain ⟨z, hz⟩ := hF _ ⟨(homeomorph p hq').symm y, rfl⟩
      have hy : φ y ∈ {m | S.fibres m z} := by
        rw [← hz, ← himage]
        exact ⟨y, (fibredSolidTorus p q).refl' y, rfl⟩
      rw [himage, hz]
      exact Set.ext fun m => ⟨fun h => S.fibres.trans' h (S.fibres.symm' hy),
        fun h => S.fibres.trans' h hy⟩
    have hcore : φ '' {x | (x.1 : ℂ) = 0} = (fun u => (e u : M)) '' core p q := by
      refine Set.ext fun m => ⟨?_, ?_⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨_, (mem_core_iff hq').2 (by simpa using hx), rfl⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨homeomorph p hq' u, (mem_core_iff hq').1 hu, by simp [φ]⟩
    refine ⟨{ toFun := φ
              p := p
              α := q
              isClosedEmbedding := Continuous.isClosedEmbedding (by fun_prop) hinj
              isCoprime := hpq
              α_pos := hq
              comap_fibres := Setoid.ext fun x y => ?_
              mem_range_of_rel := ?_
              range_mem_nhdsSet := by rwa [hrange, hcore] }, rfl, rfl, hrange, hcore⟩
    · change φ x ∈ {m | S.fibres m (φ y)} ↔ _
      rw [← hclass, hinj.mem_set_image]
      rfl
    · rintro _ m h ⟨y, rfl⟩
      have : m ∈ {m | S.fibres m (φ y)} := S.fibres.symm' h
      rw [← hclass] at this
      exact image_subset_range _ _ this

end Checks.FibredTube
