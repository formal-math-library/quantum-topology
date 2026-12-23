/-
The Frobenius algebra of the unknot in a lasagna algebra with Khovanov homology.
-/
import Canon.Lasagna.KhovanovTheory.Proofs.Clause.DotPair
import Canon.Lemmas.Lasagna.EmptyLink
import Canon.Lemmas.Lasagna.TwoHandle.KhR.Two
import Canon.Models.StatementNotions.DotSlide.UnknotClasses

/-!
# The Frobenius algebra of the unknot

Over a field of characteristic zero, let a lasagna algebra have the Khovanov homology of diagrams,
with its law for shells.  Then the homology of the unknot is the Frobenius algebra of dual numbers,
in which `1` is the value of the flat disc and `ε` is the dot.  For a flat disc with two dots gives
the label of one of them if the other is filled with a disc, and two dots give a class of bidegree
`(0, 3)`, which is zero; a sphere with a dot is the empty diagram by the choice of `ε`, and without
one it has bidegree `(0, -2)`, so it is zero.

## Main results

* `FurtherNotions.FrobeniusReading.exists_isFrobeniusReading`.
-/

open scoped Manifold ContDiff DirectSum
open Set Function Metric

noncomputable section

namespace FurtherNotions.FrobeniusReading

open Lasagna Lasagna.DotSlide Lasagna.DeathMovie Lasagna.Theory

variable {k : Type} [Field k] {A : Theory.{0} k 2} {so : StateOrders}

/-- Classes of the unknot that are not zero, of the bidegrees `(0, -1)` and `(0, 1)`, are the values
of `1` and `ε` under an isomorphism with the dual numbers. -/
theorem exists_equiv_dualNumber (e : A.IntegralReading so) {x₀ : A.space roundUnknot (0, -1)}
    {x₁ : A.space roundUnknot (0, 1)} (hx₀ : x₀ ≠ 0) (hx₁ : x₁ ≠ 0) :
    ∃ v : DualNumber k ≃ₗ[k] ⨁ p : ℤ × ℤ, A.space roundUnknot p,
      v 1 = DirectSum.of (fun q => A.space roundUnknot q) (0, -1) x₀ ∧
      v DualNumber.eps = DirectSum.of (fun q => A.space roundUnknot q) (0, 1) x₁ := by
  classical
  let f : DualNumber k →ₗ[k] ⨁ p : ℤ × ℤ, A.space roundUnknot p :=
    DirectSum.lof k _ (fun q => A.space roundUnknot q) (0, -1) ∘ₗ
        (LinearMap.toSpanSingleton k _ x₀).comp (TrivSqZeroExt.fstHom k k k).toLinearMap +
      DirectSum.lof k _ (fun q => A.space roundUnknot q) (0, 1) ∘ₗ
        (LinearMap.toSpanSingleton k _ x₁).comp (TrivSqZeroExt.sndHom k k)
  have hf : ∀ z, f z = DirectSum.lof k _ (fun q => A.space roundUnknot q) (0, -1) (z.fst • x₀) +
      DirectSum.lof k _ (fun q => A.space roundUnknot q) (0, 1) (z.snd • x₁) := fun z => rfl
  have hinj : Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun z h => ?_
    rw [hf] at h
    have e0 := congrArg (fun w => w (0, -1)) h
    have e1 := congrArg (fun w => w (0, 1)) h
    simp only [DirectSum.lof_eq_of, DirectSum.add_apply, DirectSum.of_eq_same,
      DirectSum.zero_apply] at e0 e1
    rw [DirectSum.of_eq_of_ne _ _ _ (by decide), add_zero] at e0
    rw [DirectSum.of_eq_of_ne _ _ _ (by decide), zero_add] at e1
    exact TrivSqZeroExt.ext ((smul_eq_zero.1 e0).resolve_right hx₀)
      ((smul_eq_zero.1 e1).resolve_right hx₁)
  have hsurj : Surjective f := by
    intro y
    induction y using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero f⟩
    | add y z hy hz =>
      obtain ⟨a, rfl⟩ := hy
      obtain ⟨b, rfl⟩ := hz
      exact ⟨a + b, map_add f a b⟩
    | of p y =>
      by_cases hp : p = (0, -1)
      · subst hp
        obtain ⟨c, rfl⟩ := e.exists_smul_eq_of_unknot _ _ y hx₀
        exact ⟨TrivSqZeroExt.inl c, by simp [hf, ← DirectSum.lof_eq_of k]⟩
      by_cases hp' : p = (0, 1)
      · subst hp'
        obtain ⟨c, rfl⟩ := e.exists_smul_eq_of_unknot _ _ y hx₁
        exact ⟨TrivSqZeroExt.inr c, by simp [hf, ← DirectSum.lof_eq_of k]⟩
      exact ⟨0, by rw [e.eq_zero_of_unknot p y hp' hp, map_zero, map_zero]⟩
  exact ⟨LinearEquiv.ofBijective f ⟨hinj, hsurj⟩, (hf 1).trans (by simp [← DirectSum.lof_eq_of k]),
    (hf DualNumber.eps).trans (by simp [← DirectSum.lof_eq_of k])⟩

/-- **The value of a disc is not zero**, if the unknot has any class: at a dot on the cylinder of
the unknot it is the unit. -/
theorem evaluate_disc_ne_zero {p : ℤ × ℤ} {x : A.space roundUnknot p} (hx : x ≠ 0)
    {V : Diagram (fun e : Empty => (e.elim : SphereLink)) roundUnknot}
    (hV : V.surface.carrier = flatDisc) (hVf : V.surface.frames = FlatDisc.discFrames)
    (hVn : V.surface.normal = range FlatDisc.discField) :
    A.evaluate V (fun e : Empty => e.elim) (fun e => e.elim) ≠ 0 := by
  intro h0
  obtain ⟨R, hR, -⟩ := Diagram.exists_isRadial roundUnknot (r := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨r, hr, hr1, hb, hc, -⟩ := id hR
  let q : sphere (0 : Space) 1 := Knot.SphereTube.greatCircle 0 0
  have hq : q ∈ roundUnknot.carrier := ⟨_, ⟨0, 1, one_pos, rfl⟩, rfl⟩
  have hn : ∀ z : sphere (0 : Space) 1, ‖(z : Space)‖ = 1 := fun z =>
    mem_sphere_zero_iff_norm.1 z.2
  have hy : ‖((1 + r) / 2) • (q : Space)‖ = (1 + r) / 2 := by
    rw [norm_smul, hn, mul_one, Real.norm_of_nonneg (by positivity)]
  obtain ⟨D, hD, -, -, hDn⟩ := R.exists_isDottedOn (p := ((1 + r) / 2) • (q : Space))
    (hc ▸ ⟨q, hq, _, ⟨by linarith, by linarith⟩, rfl⟩) (fun h => by
      rw [R.boundary_eq'] at h
      rcases h with ⟨z, -, e⟩ | h
      · have h1 := hn z
        rw [show (z : Space) = _ from e, hy] at h1
        linarith
      · obtain ⟨i, z, -, e⟩ := mem_iUnion.1 h
        have h2 := congrArg norm ((hb z (sphere_subset_closedBall z.2)).symm.trans e)
        rw [hy, norm_smul, hn, mul_one, Real.norm_of_nonneg hr.le] at h2
        linarith) isOpen_univ (mem_univ _)
  have h := A.of_evaluate_eq_of_disc hD hDn hV hVf hVn (fun _ => p) fun _ => x
  rw [MultilinearMap.map_coord_zero (i := none) (h := h0), map_zero, A.evaluate_radial' R hR] at h
  exact hx ((map_eq_zero_iff _ (DirectSum.of_injective (β := fun q => A.space roundUnknot q) _)).1
    h.symm)

section Laws

variable (e : A.IntegralReading so) {x₀ : A.space roundUnknot (0, -1)}
  {x₁ : A.space roundUnknot (0, 1)} (hx₀ : x₀ ≠ 0) (hx₁ : x₁ ≠ 0)
  {w : DualNumber k ≃ₗ[k] ⨁ p : ℤ × ℤ, A.space roundUnknot p}
  (hw₀ : w.symm (DirectSum.of (fun q => A.space roundUnknot q) (0, -1) x₀) = 1)
  (hw₁ : w.symm (DirectSum.of (fun q => A.space roundUnknot q) (0, 1) x₁) = DualNumber.eps)

include e hx₀ hx₁ hw₀ hw₁

/-- **The product.**  If the class `x₀` for `1` is the value of a disc, a flat disc with two dots
multiplies their labels. -/
theorem symm_evaluate_dots {V : Diagram (fun e : Empty => (e.elim : SphereLink)) roundUnknot}
    (hV : V.surface.carrier = flatDisc)
    (h₀ : DirectSum.of (fun q => A.space roundUnknot q) (0, -1) x₀ =
      DirectSum.of (fun q => A.space roundUnknot q) (V.surface.degree 2 fun e : Empty => e.elim)
        (A.evaluate V (fun e : Empty => e.elim) fun e => e.elim))
    {E : Diagram (fun _ : Bool => roundUnknot) roundUnknot} (hE : E.HasDots dotDisc)
    (hn : ∀ n ∈ E.surface.normal, ∃ a : ℝ, 0 < a ∧ n.snd = EuclideanSpace.single 2 a)
    (d : Bool → ℤ × ℤ) (x : ∀ b, A.space roundUnknot (d b)) :
    w.symm (DirectSum.of (fun q => A.space roundUnknot q) _ (A.evaluate E d x)) =
      w.symm (DirectSum.of (fun q => A.space roundUnknot q) _ (x false)) *
        w.symm (DirectSum.of (fun q => A.space roundUnknot q) _ (x true)) := by
  -- one label is a multiple of the unit
  have key : ∀ b, d (!b) = (0, -1) → (d b).1 = 0 →
      w.symm (DirectSum.of (fun q => A.space roundUnknot q) _ (A.evaluate E d x)) =
        w.symm (DirectSum.of (fun q => A.space roundUnknot q) _ (x b)) *
          w.symm (DirectSum.of (fun q => A.space roundUnknot q) _ (x !b)) := by
    intro b hb hd
    have hy : ∀ q, q = (0, -1) → ∀ z : A.space roundUnknot q, ∃ y : A.space roundUnknot q,
        DirectSum.of (fun q => A.space roundUnknot q) q y =
          DirectSum.of (fun q => A.space roundUnknot q) (0, -1) x₀ ∧ ∃ c : k, c • y = z := by
      rintro _ rfl z
      exact ⟨x₀, rfl, e.exists_smul_eq_of_unknot _ _ z hx₀⟩
    obtain ⟨y, hy, c, hc⟩ := hy _ hb (x !b)
    have e1 : A.evaluate E d x = c • A.evaluate E d (update x (!b) y) := by
      rw [← (A.evaluate E d).map_update_smul, hc, update_eq_self]
    have e2 := of_evaluate_eq_of_filled hE.1 hE.2 hn A hV b (by rw [hd]; exact Even.zero)
      (update x (!b) y) (by rw [update_self]; exact hy.trans h₀)
    rw [update_of_ne (by simp)] at e2
    rw [e1, ← hc]
    simp only [← DirectSum.lof_eq_of k, map_smul] at e2 hy hw₀ ⊢
    rw [e2, hy, hw₀, mul_smul_comm, mul_one]
  by_cases h0 : ∃ b, d b ≠ (0, 1) ∧ d b ≠ (0, -1)
  · obtain ⟨b, hb, hb'⟩ := h0
    have hxb : x b = 0 := e.eq_zero_of_unknot _ _ hb hb'
    rw [(A.evaluate E d).map_coord_zero b hxb, map_zero, map_zero]
    cases b
    · rw [hxb, map_zero, map_zero, zero_mul]
    · rw [hxb, map_zero, map_zero, mul_zero]
  have hd : ∀ b, d b = (0, 1) ∨ d b = (0, -1) := fun b => by
    by_contra h
    exact h0 ⟨b, not_or.1 h⟩
  have hd1 : ∀ b, (d b).1 = 0 := fun b => by rcases hd b with h | h <;> rw [h]
  by_cases hf : d false = (0, -1)
  · exact (key true hf (hd1 true)).trans (mul_comm _ _)
  by_cases ht : d true = (0, -1)
  · exact key false ht (hd1 false)
  -- two dots are zero
  obtain rfl : d = fun _ => (0, 1) := funext fun b => by
    cases b
    exacts [(hd _).resolve_right hf, (hd _).resolve_right ht]
  let d' : Bool → ℤ × ℤ := fun b => bif b then (0, 1) else (0, -1)
  let x' : ∀ b, A.space roundUnknot (d' b) := fun b => match b with
    | true => x₁
    | false => x₀
  have e' := of_evaluate_eq_of_filled hE.1 hE.2 hn A hV true (d := d') Even.zero x' h₀
  have hdeg : E.surface.degree 2 d' = (0, 1) := by
    by_contra h
    have h' := congrArg (fun w => w (0, 1)) e'
    rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)] at h'
    exact hx₁ (h'.trans (DirectSum.of_eq_same _ _)).symm
  have hχ : E.surface.degree 2 (fun _ : Bool => (0, 1)) = (0, 3) := by
    simp [Surface.degree, d'] at hdeg ⊢
    omega
  obtain ⟨c, hc⟩ := e.exists_smul_eq_of_unknot _ x₁ (x false) hx₁
  obtain ⟨c', hc'⟩ := e.exists_smul_eq_of_unknot _ x₁ (x true) hx₁
  rw [e.eq_zero_of_unknot _ (A.evaluate E _ x) (by rw [hχ]; decide) (by rw [hχ]; decide), ← hc,
    ← hc']
  simp only [← DirectSum.lof_eq_of k, map_smul] at hw₁ ⊢
  rw [hw₁, map_zero, map_zero, smul_mul_smul_comm, DualNumber.eps_mul_eps, smul_zero]

/-- **The counit.**  If the class `x₁` for `ε` is a dot, a sphere with one dot is the counit of its
label times the empty surface. -/
theorem of_evaluate_cap (hdot : A.IsDot (N := 2) x₁) (hunit : A.unitClass ≠ 0)
    {E : Diagram (fun _ : Unit => roundUnknot) emptySphereLink} (hE : E.IsCap) (p : ℤ × ℤ)
    (x : A.space roundUnknot p) :
    DirectSum.of (fun q => A.space emptySphereLink q) _ (A.evaluate E (fun _ => p) fun _ => x) =
      (w.symm (DirectSum.of (fun q => A.space roundUnknot q) p x)).snd • A.unitClass := by
  have h₁ : DirectSum.of (fun q => A.space emptySphereLink q) (E.surface.degree 2 fun _ => (0, 1))
      (A.evaluate E (fun _ => (0, 1)) fun _ => x₁) = A.unitClass := evaluate_cap_of_isDot hdot hE
  have hdeg : E.surface.degree 2 (fun _ : Unit => (0, 1)) = (0, 0) := by
    by_contra h
    exact hunit (h₁.symm.trans ((congrArg _ (e.eq_zero_of_empty _ _ h)).trans (map_zero _)))
  have hlin : ∀ (q : ℤ × ℤ) (c : k) (y : A.space roundUnknot q),
      A.evaluate E (fun _ => q) (fun _ => c • y) = c • A.evaluate E (fun _ => q) fun _ => y :=
    fun q c y => by
      have h := (A.evaluate E fun _ => q).map_smul_univ (fun _ => c) fun _ => y
      rwa [Fintype.prod_unique] at h
  by_cases hp : p = (0, -1)
  · subst hp
    obtain ⟨c, rfl⟩ := e.exists_smul_eq_of_unknot _ x₀ x hx₀
    have h2 : E.surface.degree 2 (fun _ : Unit => (0, -1)) ≠ (0, 0) := by
      simp [Surface.degree] at hdeg ⊢
      omega
    refine ((congrArg _ (e.eq_zero_of_empty _ _ h2)).trans (map_zero _)).trans ?_
    rw [← DirectSum.lof_eq_of k, map_smul, map_smul, DirectSum.lof_eq_of, hw₀]
    simp
  by_cases hp' : p = (0, 1)
  · subst hp'
    obtain ⟨c, rfl⟩ := e.exists_smul_eq_of_unknot _ x₁ x hx₁
    rw [hlin]
    simp only [← DirectSum.lof_eq_of k, map_smul] at h₁ hw₁ ⊢
    rw [h₁, hw₁]
    simp
  obtain rfl := e.eq_zero_of_unknot p x hp' hp
  rw [(A.evaluate E _).map_coord_zero () rfl, map_zero, map_zero, map_zero]
  simp

end Laws

/-- **The Frobenius algebra of the unknot.**  In a lasagna algebra that has the integral Khovanov
homology of diagrams, coefficients extended, with its law for shells, the homology of the unknot is
the Frobenius algebra of dual numbers. -/
theorem exists_isFrobeniusReading [CharZero k] {e : A.IntegralReading so} (he : e.IsFunctorial)
    {U : SphereLink} (hU : IsVerticalMirror U Knot.unknot) :
    ∃ v : KhovanovB.frobeniusAlgebra k ≃ₗ[k] ⨁ p : ℤ × ℤ, A.space U p, IsFrobeniusReading v := by
  obtain rfl : U = roundUnknot :=
    OrientedFramedLink.ext (hU.1.trans isVerticalMirror_roundUnknot.1.symm)
      (hU.2.trans isVerticalMirror_roundUnknot.2.symm)
  obtain ⟨x₁, hdot⟩ := he.exists_isDot
  have hx₁ := hdot.ne_zero e.unitClass_ne_zero
  obtain ⟨V, hV, hVf, hVn⟩ := exists_flatDiscDiagram
  obtain ⟨x₀, hx₀, h₀⟩ : ∃ y : A.space roundUnknot (0, -1), y ≠ 0 ∧
      DirectSum.of (fun q => A.space roundUnknot q) (0, -1) y =
        DirectSum.of (fun q => A.space roundUnknot q) (V.surface.degree 2 fun e : Empty => e.elim)
          (A.evaluate V (fun e : Empty => e.elim) fun e => e.elim) := by
    rw [← degree_disc hV]
    exact ⟨_, evaluate_disc_ne_zero hx₁ hV hVf hVn, rfl⟩
  obtain ⟨w, hw₀, hw₁⟩ := exists_equiv_dualNumber e hx₀ (x₁ := x₁) hx₁
  replace hw₀ := w.symm_apply_eq.2 hw₀.symm
  replace hw₁ := w.symm_apply_eq.2 hw₁.symm
  refine ⟨w, ⟨x₀, hw₀⟩, ⟨x₁, hw₁⟩, fun E hE hn d x =>
    symm_evaluate_dots e hx₀ hx₁ hw₀ hw₁ hV h₀ hE hn d x, fun O E Z hE hZ p x => ?_⟩
  obtain rfl : O = emptySphereLink := (OrientedFramedLink.eq_empty_iff_carrier_eq_empty O).2 <| by
    have h := Z.crosses_standard'.1
    rw [hZ, empty_inter] at h
    exact image_eq_empty.1 h.symm
  rw [A.of_evaluate_noBalls Z hZ]
  exact of_evaluate_cap e hx₀ hx₁ hw₀ hw₁ hdot e.unitClass_ne_zero
    ⟨hE.1 (), hE.2.trans (congrArg _ (iSup_unique _))⟩ p x

end FurtherNotions.FrobeniusReading

end
