import Canon.AlgebraicTopology.Spectrum.Symmetric.HomotopyGroups
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Canon.Models.SymmetricTwoStage

open CategoryTheory Limits OnePoint SymmetricSpectrum MonoidalCategory

universe u

namespace SymmetricSpectrum.HomotopyGroups.Sanity

/-- Convention: the circle coordinate `I/∂I ≅ S¹` is increasing: `c(1/4) = 1/3 - 3 = -8/3`. -/
theorem circleCoord_quarter : circleCoord.1 ⟨1 / 4, by norm_num, by norm_num⟩ =
    ((Homeomorph.funUnique (Fin 1) ℝ).symm (-8 / 3) : sphere 1) := by
  have h : (0 : ℝ) < 1 - (1 - 1 / 4) ∧ (0 : ℝ) < 1 - 1 / 4 := by norm_num
  refine (dif_pos h).trans
    (congrArg (fun r => ((Homeomorph.funUnique (Fin 1) ℝ).symm r : sphere 1)) ?_)
  show (1 - (1 - 1 / 4) : ℝ) / (1 - 1 / 4) - (1 - 1 / 4) / (1 - (1 - 1 / 4)) = -8 / 3
  norm_num

/-- Characterisation: `ι` smashes with the circle in the LAST coordinate,
`ι(p)(v, t) = σₑ(p(v), c(t))`. -/
theorem stabilizationLoop_snoc (X : SymmetricSpectrum.{u}) {d e : ℕ}
    (p : GenLoop (Fin d) (X.X e) (X.base e)) (v : Fin d → unitInterval) (t : unitInterval) :
    stabilizationLoop X.base X.σ X.kcont_σ X.σ_base X.σ_infty p
        (Fin.snoc (α := fun _ => unitInterval) v t) = X.σ e (p v) (circleCoord.1 t) := by
  show X.σ e (p (Fin.init (Fin.snoc (α := fun _ => unitInterval) v t)))
    (circleCoord.1 (Fin.snoc (α := fun _ => unitInterval) v t (Fin.last d))) = _
  rw [Fin.init_snoc, Fin.snoc_last]

/-- Characterisation inside the printed domain: on the open interval, `c(t) = t/(1-t) - (1-t)/t`
in `ℝ ≅ (Fin 1 → ℝ) ⊂ S¹` (the preferred homeomorphism (0.1) at `(t, 1 - t)`). -/
theorem circleCoord_eq_of_mem_interior (t : unitInterval) (h0 : 0 < (t : ℝ)) (h1 : (t : ℝ) < 1) :
    circleCoord.1 t =
      ((Homeomorph.funUnique (Fin 1) ℝ).symm ((t : ℝ) / (1 - t) - (1 - t) / t) : sphere 1) := by
  have h : (0 : ℝ) < 1 - (1 - (t : ℝ)) ∧ (0 : ℝ) < 1 - (t : ℝ) := ⟨by linarith, by linarith⟩
  refine (dif_pos h).trans
    (congrArg (fun r => ((Homeomorph.funUnique (Fin 1) ℝ).symm r : sphere 1)) ?_)
  show (1 - (1 - (t : ℝ))) / (1 - t) - (1 - t) / (1 - (1 - (t : ℝ))) = _
  rw [sub_sub_cancel]

/-- Orientation: the circle coordinate is strictly increasing on `(0, 1)` for the order of
`ℝ ≅ (Fin 1 → ℝ)` inside `S¹`: for `0 < s < t < 1` the values are `a < b`. -/
theorem circleCoord_increasing (s t : unitInterval) (hs : 0 < (s : ℝ)) (hst : (s : ℝ) < t)
    (ht : (t : ℝ) < 1) : ∃ a b : ℝ, a < b ∧
      circleCoord.1 s = ((Homeomorph.funUnique (Fin 1) ℝ).symm a : sphere 1) ∧
      circleCoord.1 t = ((Homeomorph.funUnique (Fin 1) ℝ).symm b : sphere 1) := by
  refine ⟨_, _, ?_, circleCoord_eq_of_mem_interior s hs (hst.trans ht),
    circleCoord_eq_of_mem_interior t (hs.trans hst) ht⟩
  have h1s : (0 : ℝ) < 1 - s := by linarith
  have h1t : (0 : ℝ) < 1 - t := by linarith
  have ht0 : (0 : ℝ) < t := hs.trans hst
  have ha : (s : ℝ) / (1 - s) < t / (1 - t) := by
    rw [div_lt_div_iff₀ h1s h1t]; nlinarith
  have hb : (1 - (t : ℝ)) / t < (1 - s) / s := by
    rw [div_lt_div_iff₀ ht0 hs]; nlinarith
  linarith

/-- At the edge: `c(t) = ∞` exactly at the two endpoints `t = 0, 1` of `I`. -/
theorem circleCoord_eq_infty_iff (t : unitInterval) :
    circleCoord.1 t = ∞ ↔ (t : ℝ) = 0 ∨ (t : ℝ) = 1 := by
  constructor
  · intro h
    by_contra hne
    have h0 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 fun e => hne (Or.inl e.symm)
    have h1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun e => hne (Or.inr e)
    rw [circleCoord_eq_of_mem_interior t h0 h1] at h
    exact OnePoint.coe_ne_infty _ h
  · rintro (h | h)
    · rw [show t = 0 from Subtype.ext h]; exact circleCoord.2.1
    · rw [show t = 1 from Subtype.ext h]; exact circleCoord.2.2

/-- `c` descends to a homeomorphism `I/∂I ≅ S¹`, `∂I = {0, 1}` collapsed to the basepoint `∞`. -/
theorem circleCoord_homeomorph : ∃ h : Quotient (Setoid.collapse
    {t : unitInterval | (t : ℝ) = 0 ∨ (t : ℝ) = 1}) ≃ₜ sphere 1,
      ∀ t, h (Quotient.mk _ t) = circleCoord.1 t := by
  have hc : ∀ p q : unitInterval, Setoid.collapse {t : unitInterval | (t : ℝ) = 0 ∨ (t : ℝ) = 1}
      p q → circleCoord.1 p = circleCoord.1 q := by
    rintro p q (rfl | ⟨hp, hq⟩)
    · rfl
    · exact ((circleCoord_eq_infty_iff p).2 hp).trans ((circleCoord_eq_infty_iff q).2 hq).symm
  have int : ∀ r : unitInterval, ¬((r : ℝ) = 0 ∨ (r : ℝ) = 1) → 0 < (r : ℝ) ∧ (r : ℝ) < 1 :=
    fun r hr => ⟨lt_of_le_of_ne r.2.1 fun e => hr (Or.inl e.symm),
      lt_of_le_of_ne r.2.2 fun e => hr (Or.inr e)⟩
  have hne : ∀ a b : unitInterval, ¬((a : ℝ) = 0 ∨ (a : ℝ) = 1) →
      ¬((b : ℝ) = 0 ∨ (b : ℝ) = 1) → (a : ℝ) < b → circleCoord.1 a ≠ circleCoord.1 b := by
    intro a b ha hb hab e
    obtain ⟨x, y, hxy, hx, hy⟩ := circleCoord_increasing a b (int a ha).1 hab (int b hb).2
    rw [hx, hy] at e
    exact hxy.ne ((Homeomorph.funUnique (Fin 1) ℝ).symm.injective (OnePoint.coe_injective e))
  have hinj : Function.Injective (Quotient.lift circleCoord.1 hc) := by
    intro a b
    induction a using Quotient.inductionOn with
    | h p =>
    induction b using Quotient.inductionOn with
    | h q =>
    intro (h : circleCoord.1 p = circleCoord.1 q)
    by_cases hp : (p : ℝ) = 0 ∨ (p : ℝ) = 1
    · exact Quotient.sound (Or.inr ⟨hp, (circleCoord_eq_infty_iff q).1
        (h.symm.trans ((circleCoord_eq_infty_iff p).2 hp))⟩)
    · have hq : ¬((q : ℝ) = 0 ∨ (q : ℝ) = 1) := fun hq => hp ((circleCoord_eq_infty_iff p).1
        (h.trans ((circleCoord_eq_infty_iff q).2 hq)))
      refine Quotient.sound (Or.inl ?_)
      rcases lt_trichotomy (p : ℝ) q with hlt | heq | hgt
      · exact absurd h (hne p q hp hq hlt)
      · exact Subtype.ext heq
      · exact absurd h.symm (hne q p hq hp hgt)
  have hsurj : Function.Surjective (Quotient.lift circleCoord.1 hc) := by
    intro w
    obtain ⟨z, rfl⟩ := circleHomeomorph.surjective w
    induction z using Quotient.inductionOn with
    | h x =>
      refine ⟨Quotient.mk _ (unitInterval.symm (stdSimplexHomeomorphUnitInterval x)), ?_⟩
      show circleToSphere _ = _
      rw [unitInterval.symm_symm, Homeomorph.symm_apply_apply]
      rfl
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ ⟨hinj, hsurj⟩)
    (circleCoord.1.continuous.quotient_lift hc), fun _ => rfl⟩

/-- The dictionary `φ_d = c ∧ ⋯ ∧ c : Iᵈ → Sᵈ`, built through `sphereSmash` with the new
coordinate last (`φ_0` the non-base point of `S⁰`), sends `∂Iᵈ` to `∞`. -/
theorem cubeToSphere_exists : ∃ φ : ∀ d, (Fin d → unitInterval) → sphere d,
    (∀ t, φ 0 t = ((0 : Fin 0 → ℝ) : sphere 0)) ∧
    (∀ d t, φ (d + 1) t = sphereSmash d 1 (φ d (Fin.init t), circleCoord.1 (t (Fin.last d)))) ∧
    ∀ d t, t ∈ Cube.boundary (Fin d) → φ d t = ∞ := by
  refine ⟨fun d => Nat.rec (motive := fun d => (Fin d → unitInterval) → sphere d)
    (fun _ => ((0 : Fin 0 → ℝ) : sphere 0))
    (fun d ψ t => sphereSmash d 1 (ψ (Fin.init t), circleCoord.1 (t (Fin.last d)))) d,
    fun _ => rfl, fun _ _ => rfl, fun d => ?_⟩
  induction d with
  | zero => exact fun t ⟨i, _⟩ => i.elim0
  | succ d ih =>
    rintro t ⟨i, hi⟩
    cases i using Fin.lastCases with
    | last =>
      show sphereSmash d 1 (_, circleCoord.1 (t (Fin.last d))) = ∞
      rcases hi with h | h
      · rw [h, circleCoord.2.1]
        induction (Nat.rec (motive := fun d => (Fin d → unitInterval) → sphere d)
          (fun _ => ((0 : Fin 0 → ℝ) : sphere 0))
          (fun d ψ t => sphereSmash d 1 (ψ (Fin.init t), circleCoord.1 (t (Fin.last d)))) d
          (Fin.init t)) using OnePoint.rec <;> rfl
      · rw [h, circleCoord.2.2]
        induction (Nat.rec (motive := fun d => (Fin d → unitInterval) → sphere d)
          (fun _ => ((0 : Fin 0 → ℝ) : sphere 0))
          (fun d ψ t => sphereSmash d 1 (ψ (Fin.init t), circleCoord.1 (t (Fin.last d)))) d
          (Fin.init t)) using OnePoint.rec <;> rfl
    | cast j =>
      show sphereSmash d 1 (_, _) = ∞
      have h := ih (Fin.init t) ⟨j, hi⟩
      dsimp only at h
      rw [h]
      rfl

/-- Dictionary for `ι`: along any `φ` built as in `cubeToSphere_exists` (new coordinate last),
if `p = f ∘ φ_d` for a map `f : Sᵈ → Yₑ` and `g : Sᵈ⁺¹ → Yₑ₊₁` is `σₑ ∘ (f ∧ S¹)` through
`sphereSmash`, then `ι[p]` is the class of `g ∘ φ_{d+1}`. -/
theorem stabilization_sphere_dictionary {Y : ℕ → Type u} [∀ n, TopologicalSpace (Y n)]
    (y : ∀ n, Y n) (s : ∀ n, Y n → sphere 1 → Y (n + 1))
    (hs : ∀ n, Topology.KContinuous.{u} fun q : Y n × sphere 1 => s n q.1 q.2)
    (hy : ∀ n t, s n (y n) t = y (n + 1)) (hi : ∀ n x, s n x ∞ = y (n + 1))
    (φ : ∀ d, (Fin d → unitInterval) → sphere d)
    (hφ : ∀ d t, φ (d + 1) t = sphereSmash d 1 (φ d (Fin.init t), circleCoord.1 (t (Fin.last d))))
    {d e : ℕ} (f : sphere d → Y e) (g : sphere (d + 1) → Y (e + 1))
    (hg : ∀ x t, g (sphereSmash d 1 (x, t)) = s e (f x) t)
    (p : GenLoop (Fin d) (Y e) (y e)) (q : GenLoop (Fin (d + 1)) (Y (e + 1)) (y (e + 1)))
    (hp : ∀ v, p v = f (φ d v)) (hq : ∀ w, q w = g (φ (d + 1) w)) :
    stabilization y s hs hy hi d e ⟦p⟧ = ⟦q⟧ :=
  congrArg (fun l => (⟦l⟧ : HomotopyGroup (Fin (d + 1)) (Y (e + 1)) (y (e + 1))))
    (GenLoop.ext _ _ fun w => by
      rw [hq, hφ, hg, ← hp]
      rfl)

/-- `x ∧ y = ∞` in `Sᵈ⁺¹` exactly when `x = ∞` or `y = ∞`. -/
theorem sphereSmash_eq_infty_iff (d : ℕ) (x : sphere d) (y : sphere 1) :
    sphereSmash d 1 (x, y) = ∞ ↔ x = ∞ ∨ y = ∞ := by
  induction x using OnePoint.rec with
  | infty => exact iff_of_true rfl (Or.inl rfl)
  | coe a =>
    induction y using OnePoint.rec with
    | infty => exact iff_of_true rfl (Or.inr rfl)
    | coe b =>
      refine iff_of_false (OnePoint.coe_ne_infty
        ((Fin.appendHomeomorph (X := ℝ) d 1 (a, b) : Fin (d + 1) → ℝ))) ?_
      rintro (h | h) <;> exact OnePoint.coe_ne_infty _ h

/-- `c` is injective off the basepoint: `c a = c b ≠ ∞` forces `a = b`. -/
theorem circleCoord_injective_of_ne_infty (a b : unitInterval)
    (h : circleCoord.1 a = circleCoord.1 b)
    (ha : circleCoord.1 a ≠ ∞) : a = b := by
  obtain ⟨e, he⟩ := circleCoord_homeomorph
  have := Quotient.exact (e.injective ((he a).trans (h.trans (he b).symm)))
  rcases this with hab | ⟨ha', -⟩
  · exact hab
  · exact absurd ((circleCoord_eq_infty_iff a).2 ha') ha

/-- `c` is onto `S¹`. -/
theorem circleCoord_surjective (w : sphere 1) : ∃ s, circleCoord.1 s = w := by
  obtain ⟨e, he⟩ := circleCoord_homeomorph
  obtain ⟨q, rfl⟩ := e.surjective w
  induction q using Quotient.inductionOn with
  | h s => exact ⟨s, (he s).symm⟩

/-- The dictionary `φ_d` (built as in `cubeToSphere_exists`) is continuous, sends exactly
`∂Iᵈ` to `∞`, hits every point of `ℝᵈ ⊂ Sᵈ`, and identifies two points only when they are equal
or both lie on `∂Iᵈ`. -/
theorem cubeToSphere_facts (φ : ∀ d, (Fin d → unitInterval) → sphere d)
    (hφ0 : ∀ t, φ 0 t = ((0 : Fin 0 → ℝ) : sphere 0))
    (hφ : ∀ d t, φ (d + 1) t = sphereSmash d 1 (φ d (Fin.init t), circleCoord.1 (t (Fin.last d))))
    (d : ℕ) : Continuous (φ d) ∧ (∀ t, φ d t = ∞ ↔ t ∈ Cube.boundary (Fin d)) ∧
      (∀ a : Fin d → ℝ, ∃ t, φ d t = a) ∧
      ∀ s t, φ d s = φ d t → s = t ∨ s ∈ Cube.boundary (Fin d) ∧ t ∈ Cube.boundary (Fin d) := by
  have e01 : ∀ r : unitInterval, ((r : ℝ) = 0 ∨ (r : ℝ) = 1) ↔ (r = 0 ∨ r = 1) :=
    fun _ => or_congr Set.Icc.coe_eq_zero Set.Icc.coe_eq_one
  induction d with
  | zero =>
    have h0 : φ 0 = fun _ => ((0 : Fin 0 → ℝ) : sphere 0) := funext hφ0
    refine ⟨h0 ▸ continuous_const, fun t => ?_, fun a => ⟨fun i => i.elim0, ?_⟩,
      fun s t _ => Or.inl (Subsingleton.elim s t)⟩
    · rw [hφ0]
      exact iff_of_false (OnePoint.coe_ne_infty _) fun ⟨i, _⟩ => i.elim0
    · rw [hφ0, Subsingleton.elim a 0]
  | succ d ih =>
    obtain ⟨hc, hinf, hsurj, hfib⟩ := ih
    have hb : ∀ t : Fin (d + 1) → unitInterval, t ∈ Cube.boundary (Fin (d + 1)) ↔
        Fin.init t ∈ Cube.boundary (Fin d) ∨ (t (Fin.last d) = 0 ∨ t (Fin.last d) = 1) := by
      intro t
      constructor
      · rintro ⟨i, hi⟩
        cases i using Fin.lastCases with
        | last => exact Or.inr hi
        | cast j => exact Or.inl ⟨j, hi⟩
      · rintro (⟨j, hj⟩ | h)
        exacts [⟨Fin.castSucc j, hj⟩, ⟨Fin.last d, h⟩]
    have hinf' : ∀ t, φ (d + 1) t = ∞ ↔ t ∈ Cube.boundary (Fin (d + 1)) := fun t => by
      rw [hφ, sphereSmash_eq_infty_iff, hinf, circleCoord_eq_infty_iff, e01, hb]
    refine ⟨?_, hinf', fun a => ?_, fun s t h => ?_⟩
    · rw [show φ (d + 1) = fun t => sphereSmash d 1 (φ d (Fin.init t),
        circleCoord.1 (t (Fin.last d))) from funext (hφ d)]
      exact (sphereSmash d 1).continuous.comp ((hc.comp (continuous_pi fun i =>
        continuous_apply (Fin.castSucc i))).prodMk
          (circleCoord.1.continuous.comp (continuous_apply (Fin.last d))))
    · obtain ⟨t1, ht1⟩ := hsurj ((Fin.appendHomeomorph (X := ℝ) d 1).symm a).1
      obtain ⟨s1, hs1⟩ := circleCoord_surjective
        (((Fin.appendHomeomorph (X := ℝ) d 1).symm a).2 : sphere 1)
      refine ⟨Fin.snoc (α := fun _ => unitInterval) t1 s1, ?_⟩
      rw [hφ, Fin.init_snoc, Fin.snoc_last, ht1, hs1]
      exact congrArg (fun v : Fin (d + 1) → ℝ => (v : sphere (d + 1)))
        ((Fin.appendHomeomorph (X := ℝ) d 1).apply_symm_apply a)
    · by_cases hs : φ (d + 1) s = ∞
      · exact Or.inr ⟨(hinf' s).1 hs, (hinf' t).1 (h ▸ hs)⟩
      · refine Or.inl ?_
        have ht : φ (d + 1) t ≠ ∞ := h ▸ hs
        rw [hφ, sphereSmash_eq_infty_iff, not_or] at hs
        rw [hφ, Ne, sphereSmash_eq_infty_iff, not_or] at ht
        rw [hφ, hφ] at h
        obtain ⟨x1, hx1⟩ := OnePoint.ne_infty_iff_exists.1 hs.1
        obtain ⟨y1, hy1⟩ := OnePoint.ne_infty_iff_exists.1 hs.2
        obtain ⟨x2, hx2⟩ := OnePoint.ne_infty_iff_exists.1 ht.1
        obtain ⟨y2, hy2⟩ := OnePoint.ne_infty_iff_exists.1 ht.2
        rw [← hx1, ← hy1, ← hx2, ← hy2] at h
        have hxy := (Fin.appendHomeomorph (X := ℝ) d 1).injective (OnePoint.coe_injective h)
        obtain ⟨hx, hy⟩ := Prod.mk.inj hxy
        have hinit : Fin.init s = Fin.init t := by
          rcases hfib _ _ (hx1.symm.trans
              ((congrArg (fun v : Fin d → ℝ => (v : sphere d)) hx).trans hx2))
            with e | ⟨e, -⟩
          · exact e
          · exact absurd ((hinf _).2 e) hs.1
        have hlast : s (Fin.last d) = t (Fin.last d) :=
          circleCoord_injective_of_ne_infty _ _
            (hy1.symm.trans ((congrArg (fun v : Fin 1 → ℝ => (v : sphere 1)) hy).trans hy2)) hs.2
        funext i
        cases i using Fin.lastCases with
        | last => exact hlast
        | cast j => exact congrFun hinit j

theorem cubeToSphere_homotopy_bijection {Z : Type u} [TopologicalSpace Z] (z : Z)
    (φ : ∀ d, (Fin d → unitInterval) → sphere d)
    (hφ0 : ∀ t, φ 0 t = ((0 : Fin 0 → ℝ) : sphere 0))
    (hφ : ∀ d t, φ (d + 1) t = sphereSmash d 1 (φ d (Fin.init t), circleCoord.1 (t (Fin.last d))))
    (d : ℕ) :
    (∀ f : C(sphere (d + 1), Z), f ∞ = z →
      ∃ q : GenLoop (Fin (d + 1)) Z z, ∀ v, q v = f (φ (d + 1) v)) ∧
    (∀ p : HomotopyGroup (Fin (d + 1)) Z z, ∃ (f : C(sphere (d + 1), Z))
      (q : GenLoop (Fin (d + 1)) Z z), f ∞ = z ∧ (∀ v, q v = f (φ (d + 1) v)) ∧ p = ⟦q⟧) ∧
    ∀ (f g : C(sphere (d + 1), Z)) (p q : GenLoop (Fin (d + 1)) Z z),
      (∀ v, p v = f (φ (d + 1) v)) → (∀ v, q v = g (φ (d + 1) v)) →
      ((⟦p⟧ : HomotopyGroup (Fin (d + 1)) Z z) = ⟦q⟧ ↔ f.HomotopicRel g {∞}) := by
  obtain ⟨hc, hinf, hsurj, hfib⟩ := cubeToSphere_facts φ hφ0 hφ (d + 1)
  have hsurj' : Function.Surjective (φ (d + 1)) := by
    intro w
    induction w using OnePoint.rec with
    | infty => exact ⟨fun _ => 0, (hinf _).2 ⟨0, Or.inl rfl⟩⟩
    | coe a => exact hsurj a
  have hQ : Topology.IsQuotientMap
      (⟨φ (d + 1), hc⟩ : C(Fin (d + 1) → unitInterval, sphere (d + 1))) :=
    (hc.isClosedMap).isQuotientMap hc hsurj'
  have hc2 : Continuous (Prod.map (id : unitInterval → unitInterval) (φ (d + 1))) :=
    continuous_id.prodMap hc
  have hQ2 : Topology.IsQuotientMap
      (⟨Prod.map (id : unitInterval → unitInterval) (φ (d + 1)), hc2⟩ :
      C(unitInterval × (Fin (d + 1) → unitInterval), unitInterval × sphere (d + 1))) :=
    hc2.isClosedMap.isQuotientMap hc2 (Function.surjective_id.prodMap hsurj')
  have a0 : (fun _ => 0 : Fin (d + 1) → unitInterval) ∈ Cube.boundary (Fin (d + 1)) :=
    ⟨0, Or.inl rfl⟩
  have ha0 : φ (d + 1) (fun _ => 0) = ∞ := (hinf _).2 a0
  refine ⟨fun f hf => ⟨⟨f.comp ⟨φ (d + 1), hc⟩, fun v hv => ?_⟩, fun _ => rfl⟩,
    fun p => ?_, fun f g p q hp hq => ⟨fun h => ?_, fun ⟨F⟩ => ?_⟩⟩
  · show f (φ (d + 1) v) = z
    rw [(hinf v).2 hv, hf]
  · induction p using Quotient.inductionOn with
    | h q0 =>
    have hfac : Function.FactorsThrough (q0 : C(Fin (d + 1) → unitInterval, Z))
        (⟨φ (d + 1), hc⟩ : C(Fin (d + 1) → unitInterval, sphere (d + 1))) :=
      fun a b hab => by
        rcases hfib a b hab with rfl | ⟨ha, hb⟩
        · rfl
        · exact (q0.2 a ha).trans (q0.2 b hb).symm
    have hl : ∀ v, hQ.lift q0.1 hfac (φ (d + 1) v) = q0 v :=
      fun v => DFunLike.congr_fun (hQ.lift_comp q0.1 hfac) v
    refine ⟨hQ.lift q0.1 hfac, q0, ?_, fun v => (hl v).symm, rfl⟩
    rw [← ha0, hl]
    exact q0.2 _ a0
  · obtain ⟨H⟩ := Quotient.exact h
    have hfac : Function.FactorsThrough (H.toContinuousMap)
        (⟨Prod.map (id : unitInterval → unitInterval) (φ (d + 1)), hc2⟩ :
          C(unitInterval × (Fin (d + 1) → unitInterval), unitInterval × sphere (d + 1))) := by
      rintro ⟨r, a⟩ ⟨r', b⟩ hab
      obtain ⟨rfl, hab⟩ := Prod.ext_iff.1 hab
      rcases hfib a b hab with rfl | ⟨ha, hb⟩
      · rfl
      · exact (H.eq_fst r ha).trans ((p.2 a ha).trans ((H.eq_fst r hb).trans (p.2 b hb)).symm)
    have hl : ∀ r v, hQ2.lift H.toContinuousMap hfac (r, φ (d + 1) v) = H (r, v) :=
      fun r v => DFunLike.congr_fun (hQ2.lift_comp H.toContinuousMap hfac) (r, v)
    refine ⟨{ toFun := hQ2.lift H.toContinuousMap hfac
              continuous_toFun := (hQ2.lift H.toContinuousMap hfac).continuous
              map_zero_left := fun x => ?_
              map_one_left := fun x => ?_
              prop' := fun r x hx => ?_ }⟩
    · obtain ⟨v, rfl⟩ := hsurj' x
      exact (hl 0 v).trans ((H.apply_zero v).trans (hp v))
    · obtain ⟨v, rfl⟩ := hsurj' x
      exact (hl 1 v).trans ((H.apply_one v).trans (hq v))
    · rw [Set.mem_singleton_iff.1 hx, ← ha0]
      exact (hl r _).trans ((H.eq_fst r a0).trans (hp _))
  · refine Quotient.sound ⟨{
      toFun := fun r => F (r.1, φ (d + 1) r.2)
      continuous_toFun := F.continuous.comp (continuous_fst.prodMk (hc.comp continuous_snd))
      map_zero_left := fun v => (F.apply_zero _).trans (hp v).symm
      map_one_left := fun v => (F.apply_one _).trans (hq v).symm
      prop' := fun r v hv => ?_ }⟩
    show F (r, φ (d + 1) v) = p v
    rw [hp, (hinf v).2 hv]
    exact F.eq_fst r (Set.mem_singleton _)

/-- Degenerate case: a spectrum all of whose levels are points has `π̂_k = 0` for every `k`. -/
theorem naiveHomotopyGroup_subsingleton (X : SymmetricSpectrum.{0})
    (hX : ∀ n, Subsingleton (X.X n)) (k : ℤ) : Subsingleton (X.naiveHomotopyGroup k) := by
  have key : ∀ (d e : ℕ) (a b : HomotopyGroup (Fin d) (X.X e) (X.base e)), a = b := by
    rintro d e ⟨a⟩ ⟨b⟩
    exact congrArg (Quot.mk _) (GenLoop.ext a b fun t => @Subsingleton.elim _ (hX e) _ _)
  refine ⟨fun a b => ?_⟩
  obtain ⟨j, x, rfl⟩ := Concrete.colimit_exists_rep (X.naiveLevels k) a
  obtain ⟨j', x', rfl⟩ := Concrete.colimit_exists_rep (X.naiveLevels k) b
  rw [show x = 0 from key (k.toNat + j + 2) ((-k).toNat + j + 2) x _,
    show x' = 0 from key (k.toNat + j' + 2) ((-k).toNat + j' + 2) x' _, map_zero, map_zero]

/-- Characterisation: the basepoint of `|Y|ₙ` is the realized base vertex of `Yₙ`: `levelHomeo`
sends `|*| → |Yₙ|` to `*`, because the adjoint `Y → S(|Y|)` (`unit`, with levels `unit_app`)
preserves basepoints. -/
theorem realization_levelHomeo_base {Y : SSet.SymmetricSpectrum.{u}} (R : Y.Realization) (n : ℕ)
    (p : SSet.toTop.obj (𝟙_ SSet.{u})) :
    R.levelHomeo n (SSet.toTop.map (Y.base n) p) = R.spectrum.base n := by
  let c : SSet.toTop.obj (𝟙_ SSet.{u}) ⟶ TopCat.of (R.spectrum.X n) :=
    TopCat.ofHom (ContinuousMap.const _ (R.spectrum.base n))
  have hc : sSetTopAdj.homEquiv _ _ c = (_root_.SymmetricSpectrum.sing R.spectrum).base n := by
    ext k u
    apply (TopCat.toSSetObjEquiv _ k).injective
    ext q
    rfl
  have h : sSetTopAdj.homEquiv _ _
      (SSet.toTop.map (Y.base n) ≫ TopCat.ofHom (R.levelHomeo n : C(_, R.spectrum.X n))) =
      sSetTopAdj.homEquiv _ _ c := by
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_unit, ← R.unit_app]
    exact (R.unit.base n).trans hc.symm
  exact ConcreteCategory.congr_hom ((sSetTopAdj.homEquiv _ _).injective h) p

/-- Degenerate case: if every `|Yₙ|` is a point, then `π_k Y = 0` for every `k`. -/
theorem realization_homotopyGroup_subsingleton {Y : SSet.SymmetricSpectrum.{0}}
    (R : Y.Realization) (hY : ∀ n, Subsingleton (SSet.toTop.obj (Y.X n))) (k : ℤ) :
    Subsingleton (R.homotopyGroup k) :=
  naiveHomotopyGroup_subsingleton R.spectrum
    (fun n => haveI := hY n; (R.levelHomeo n).symm.injective.subsingleton) k

end SymmetricSpectrum.HomotopyGroups.Sanity

namespace SymmetricSpectrum.HomotopyGroups.Sanity

open SymmetricSpectrum.TwoStage

/-- The degenerate realization: the point symmetric spectrum of simplicial sets (every level
`Δ[0]`) realized as the point symmetric spectrum of spaces, with `|Δ[0]| ≃ₜ ∗` on every level.
This instantiates the definition of geometric realization in Schwede, Symmetric spectra, §3.1,
prose, p. 35.
Catalogue: ht-def-homotopy-groups-of-a-symmetric-spectrum. -/
noncomputable def pointRealization : pointSpectrum.Realization where
  spectrum := pointTop
  levelHomeo := pointLevelHomeo
  unit := pointUnitHom
  unit_app _ := rfl

/-- The degenerate case on record, at the point realization: every `π_k` is `0`. -/
theorem pointRealization_homotopyGroup_subsingleton (k : ℤ) :
    Subsingleton (pointRealization.homotopyGroup k) :=
  realization_homotopyGroup_subsingleton pointRealization
    (fun _ => ⟨fun _ _ => (pointLevelHomeo _).injective rfl⟩) k

/-- The geometric realization of the two-stage symmetric spectrum of simplicial sets `twoStage`
(`Y₀ = ∂Δ[1] = S⁰`, `Y₁ = Δ[1]/∂Δ[1] = S¹` with `σ₀ : S⁰ ∧ S¹ ≅ S¹` the identification
`[b, s] ↦ [min (b, s)]`, then points): the symmetric spectrum of spaces `S⁰, S¹, ∗, …` with
`σ₀(x, t) = x ∧ t`, the level homeomorphisms `|∂Δ[1]| ≅ S⁰` (vertex `0` to `∞`, vertex `1` to the
other point) and `|Δ[1]/∂Δ[1]| ≅ S¹` (the preferred map `h` of the source on the open simplex),
and the adjoint morphism `Y → S|Y|` made of the unit followed by `S` of these homeomorphisms.
The source gives no example at this definition. Collapsed here: every `Σₙ`-action is trivial,
every level `n ≥ 2` is a point, and `π_k` reads only levels `n ≥ 2`, so `π_k = 0` for all `k`
(`twoStageRealization_homotopyGroup_subsingleton`): only the basepoint- and `σ₀`-compatibility
of `unit` are in earnest.
This instantiates the definition of geometric realization in Schwede, Symmetric spectra, §3.1,
prose, p. 35, which serves the definition of the homotopy groups of a symmetric spectrum.
Catalogue: ht-def-homotopy-groups-of-a-symmetric-spectrum. -/
noncomputable def twoStageRealization : twoStage.Realization where
  spectrum := twoStageTop
  levelHomeo := twoStageLevelHomeo
  unit := unitHom
  unit_app _ := rfl

/-- Identification on points (the constructor's fields unfolded; it records which maps were
chosen): at level `0` the realization sends the vertex `0` of `|∂Δ[1]|` to the basepoint `∞` of
`S⁰` and the vertex `1` to the other point; at level `1` it sends a point of the realized
`1`-simplex to its image under the preferred map `Δ¹ → S¹`. -/
theorem twoStageRealization_levelHomeo_apply :
    twoStageRealization.levelHomeo 0 (vertPt 0) = (∞ : sphere 0) ∧
    twoStageRealization.levelHomeo 0 (vertPt 1) = ((0 : Fin 0 → ℝ) : sphere 0) ∧
    ∀ a : SSet.toTop.obj (SSet.stdSimplex.obj (SimplexCategory.mk 1)),
      twoStageRealization.levelHomeo 1 ((SSet.toTop.map (pushout.inl _ _)).hom a) =
        circleToSphere (SimplexCategory.toTopHomeo (SimplexCategory.mk 1) a) :=
  ⟨h0Fun_vertPt_zero, h0Fun_vertPt_one, h1Hom_inl⟩

/-- The source's defining formula for the structure map of `|Y|` (part of its definition, not an
assertion), for every realization in universe 0 and every level, on points of `|Yₙ × Δ[1]|` (the
homeomorphism (3.2) and surjectivity onto `|Yₙ| × |Δ[1]|` are not proved here): transported along the
level homeomorphisms, `|σₙ|` is `σₙ` of the realization with the circle coordinate `h`. It follows
from the compatibility of `unit` with the structure maps. -/
theorem realization_sigma {Y : SSet.SymmetricSpectrum.{0}} (R : Y.Realization) (n : ℕ)
    (p : SSet.toTop.obj (Y.X n ⊗ SSet.stdSimplex.obj (SimplexCategory.mk 1))) :
    R.levelHomeo (n + 1) ((SSet.toTop.map (Y.σ n)).hom p) =
      R.spectrum.σ n
        (R.levelHomeo n ((SSet.toTop.map (CartesianMonoidalCategory.fst _ _)).hom p))
        (circleToSphere (SimplexCategory.toTopHomeo (SimplexCategory.mk 1)
          ((SSet.toTop.map (CartesianMonoidalCategory.snd _ _)).hom p))) := by
  obtain ⟨k, x, q, rfl⟩ := exists_simplex _ p
  obtain ⟨q, rfl⟩ := (SimplexCategory.toTopHomeo k).symm.surjective q
  have h := congrArg (fun f => TopCat.toSSetObjEquiv _ (Opposite.op k) (f.app (Opposite.op k) x)
    q) (R.unit.σ n)
  simp only [R.unit_app] at h
  have e1 : (SSet.toTop.map (Y.σ n)).hom ((SSet.toTop.map (SSet.yonedaEquiv.symm x)).hom
      ((SimplexCategory.toTopHomeo k).symm q)) = (SSet.toTop.map (SSet.yonedaEquiv.symm
        ((Y.σ n).app _ x))).hom ((SimplexCategory.toTopHomeo k).symm q) := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, SSet.yonedaEquiv_symm_comp]
  have e2 : (SSet.toTop.map (CartesianMonoidalCategory.fst _ _)).hom
      ((SSet.toTop.map (SSet.yonedaEquiv.symm x)).hom ((SimplexCategory.toTopHomeo k).symm q)) =
      (SSet.toTop.map (SSet.yonedaEquiv.symm x.1)).hom ((SimplexCategory.toTopHomeo k).symm q) := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, SSet.yonedaEquiv_symm_comp]
    rfl
  have e3 : (SSet.toTop.map (CartesianMonoidalCategory.snd _ _)).hom
      ((SSet.toTop.map (SSet.yonedaEquiv.symm x)).hom ((SimplexCategory.toTopHomeo k).symm q)) =
      (SSet.toTop.map (SSet.yonedaEquiv.symm x.2)).hom ((SimplexCategory.toTopHomeo k).symm q) := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, SSet.yonedaEquiv_symm_comp]
    rfl
  rw [e1, e2, e3, toTopHomeo_yonedaEquiv_symm, Homeomorph.apply_symm_apply]
  exact h

/-- The source's defining formula for the structure map of `|Y|` (part of its definition, not an
assertion), at the term, level `0` only, on points of `|Y₀ × Δ[1]|` (the homeomorphism (3.2) and
surjectivity onto `|Y₀| × |Δ[1]|` are not proved here): transported along the level homeomorphisms,
`|σ₀|` is `σ₀` of the realization with the circle coordinate `h`. -/
theorem twoStageRealization_sigma
    (p : SSet.toTop.obj ((SSet.boundary.{0} 1).toSSet ⊗
      SSet.stdSimplex.obj (SimplexCategory.mk 1))) :
    twoStageRealization.levelHomeo 1 ((SSet.toTop.map (twoStage.σ 0)).hom p) =
      twoStageRealization.spectrum.σ 0
        (twoStageRealization.levelHomeo 0
          ((SSet.toTop.map (CartesianMonoidalCategory.fst _ _)).hom p))
        (circleToSphere (SimplexCategory.toTopHomeo (SimplexCategory.mk 1)
          ((SSet.toTop.map (CartesianMonoidalCategory.snd _ _)).hom p))) :=
  realization_sigma twoStageRealization 0 p

/-- Instance of `realization_levelHomeo_base`, which holds of every realization (not evidence for
this term): the realized base vertex of every level goes to the basepoint of `|Y|ₙ`. -/
theorem twoStageRealization_levelHomeo_base (n : ℕ) (p : SSet.toTop.obj (𝟙_ SSet.{0})) :
    twoStageRealization.levelHomeo n (SSet.toTop.map (twoStage.base n) p) =
      twoStageRealization.spectrum.base n :=
  realization_levelHomeo_base twoStageRealization n p

/-- Separation from the point model (`pointRealization`) only, at levels `0` and `1`: the
hypothesis of `realization_homotopyGroup_subsingleton` fails here, though its conclusion
`π_k = 0` still holds at this term (`twoStageRealization_homotopyGroup_subsingleton`): the level
`|Y₀| = |∂Δ[1]|` has two distinct points, and `σ₀` of the realization is not constant (it is the
identity of `S¹` on the non-base point of `S⁰`). The characteristic clause itself is separated
by `twoStage_realization_sigma_not_const`. -/
theorem twoStageRealization_nondegenerate :
    ¬ (∀ n, Subsingleton (SSet.toTop.obj (twoStage.X n))) ∧
    ∀ t : sphere 1, twoStageRealization.spectrum.σ 0 ((0 : Fin 0 → ℝ) : sphere 0) t = t := by
  refine ⟨fun h => ?_, fun _ => rfl⟩
  have h01 := congrArg h0Fun (@Subsingleton.elim _ (h 0) (vertPt 0) (vertPt 1))
  rw [h0Fun_vertPt_zero, h0Fun_vertPt_one] at h01
  exact OnePoint.infty_ne_coe _ h01

/-- At the characteristic clause: no realization of `twoStage` has a constant
structure map `σ₀ : |Y|₀ ∧ S¹ → |Y|₁`. The compatibility of `unit` with `σ₀` forces `σ₀` to
realize the quotient map `Δ[1] → S¹` on the non-base point of `S⁰`, which takes two values. -/
theorem twoStage_realization_sigma_not_const (R : twoStage.Realization) :
    ¬ ∃ c : R.spectrum.X 1, ∀ x t, R.spectrum.σ 0 x t = c := by
  rintro ⟨c, hc⟩
  have hK : ∀ a, (SSet.toTop.map (pushout.inl _ _ :
      SSet.stdSimplex.obj (SimplexCategory.mk 1) ⟶ circle)).hom a = (R.levelHomeo 1).symm c := by
    intro a
    rw [← vertOneIncl_sigmaZero, Functor.map_comp, ConcreteCategory.comp_apply]
    apply (R.levelHomeo 1).injective
    refine Eq.trans ?_ ((R.levelHomeo 1).apply_symm_apply c).symm
    exact (realization_sigma R 0 _).trans (hc _ _)
  obtain ⟨z, hz⟩ := circleHomeomorph.surjective ((0 : Fin 1 → ℝ) : sphere 1)
  induction z using Quotient.inductionOn with
  | h x =>
    have e := congrArg h1Hom
      ((hK ((SimplexCategory.toTopHomeo (SimplexCategory.mk 1)).symm x)).trans
        (hK ((SimplexCategory.toTopHomeo (SimplexCategory.mk 1)).symm
          (_root_.stdSimplex.vertex 0))).symm)
    rw [h1Hom_inl, h1Hom_inl, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply,
      circleToSphere_of_mem_bdry _ (vertex_mem_bdry 0)] at e
    exact OnePoint.coe_ne_infty _ (hz.symm.trans e)

/-- Degenerate case from level `2` on: a spectrum whose levels `n ≥ 2` are points has `π̂_k = 0`
for every `k`, because the colimit defining `π̂_k` reads only the levels `n ≥ 2`. -/
theorem naiveHomotopyGroup_subsingleton_of_two_le (X : SymmetricSpectrum.{0})
    (hX : ∀ n, 2 ≤ n → Subsingleton (X.X n)) (k : ℤ) :
    Subsingleton (X.naiveHomotopyGroup k) := by
  have key : ∀ (d e : ℕ) (a b : HomotopyGroup (Fin d) (X.X (e + 2)) (X.base (e + 2))), a = b := by
    rintro d e ⟨a⟩ ⟨b⟩
    exact congrArg (Quot.mk _) (GenLoop.ext a b fun t => @Subsingleton.elim _ (hX (e + 2)
      (Nat.le_add_left 2 e)) _ _)
  refine ⟨fun a b => ?_⟩
  obtain ⟨j, x, rfl⟩ := Concrete.colimit_exists_rep (X.naiveLevels k) a
  obtain ⟨j', x', rfl⟩ := Concrete.colimit_exists_rep (X.naiveLevels k) b
  rw [show x = 0 from key (k.toNat + j + 2) ((-k).toNat + j) x _,
    show x' = 0 from key (k.toNat + j' + 2) ((-k).toNat + j') x' _, map_zero, map_zero]

/-- At the two-stage realization every homotopy group vanishes: `π_k = 0` for every `k`, since the
levels `n ≥ 2` of `|Y|` are points. -/
theorem twoStageRealization_homotopyGroup_subsingleton (k : ℤ) :
    Subsingleton (twoStageRealization.homotopyGroup k) :=
  naiveHomotopyGroup_subsingleton_of_two_le twoStageTop
    (fun n hn => by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      exact inferInstanceAs (Subsingleton PUnit)) k

end SymmetricSpectrum.HomotopyGroups.Sanity

