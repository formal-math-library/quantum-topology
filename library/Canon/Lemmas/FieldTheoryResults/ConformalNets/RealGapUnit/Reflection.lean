/-
Antiunitary reflections of vacuum circles and standard forms.
-/
import Canon.Lemmas.ConformalNet.Dual.CircleReflection
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.NaturalGapUnit
import Canon.FieldTheoryResults.ConformalNets.Basic

/-!
# Reflections

Antiunitaries that reflect all arcs of a vacuum circle about the same point differ by an operator
that commutes with every arc, and such an operator is a combination of the projections of the
irreducible summands, which the reflections fix. A standard form of a symmetric interval has
exactly one antiunitary over the reflection that keeps the cone.

## Main definitions

* `FieldTheoryResults.ConformalNets.ReflectsArcs`: antiunitaries reflecting every arc.
* `FieldTheoryResults.ConformalNets.IsReflectionConjugation`: the reflection of a standard form.

## Main results

* `FieldTheoryResults.ConformalNets.ReflectsArcs.map_commutant`: how they act on what commutes with arcs.
* `FieldTheoryResults.ConformalNets.exists_summands`: what commutes with arcs, on a finite net.
* `FieldTheoryResults.ConformalNets.exists_reflectionConjugation`: existence of the reflection.
-/

open Set VonNeumannAlgebra ConformalNet TomitaTakesaki
open scoped InnerProductSpace ComplexOrder

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

variable {A B : Net} {C : Net.CircleRep A}

/-- `K` carries every arc onto its mirror image about `m / 2`. -/
def ReflectsArcs (C : Net.CircleRep A) (m : ℝ) (K : C.space ≃ₗᵢ⋆[ℂ] C.space) : Prop :=
  ∀ ⦃J J' : Interval⦄ (hJ : J.hi - J.lo < 4) (hJ' : J'.hi - J'.lo < 4) (f : Interval.Emb J J')
    (k : ℤ), (∀ t, (f t : ℝ) = m - t + 4 * (k : ℝ)) → ∀ x v,
      K (C.act J hJ x v) = C.act J' hJ' (A.map f (star x)) (K v)

/-- A reflection about a point moved by a full turn is one about the point. -/
theorem ReflectsArcs.sub_four {m : ℝ} {K : C.space ≃ₗᵢ⋆[ℂ] C.space}
    (h : ReflectsArcs C (m + 4) K) : ReflectsArcs C m K := fun J J' hJ hJ' f k hf x v =>
  h hJ hJ' f (k - 1) (fun t => by rw [hf]; push_cast; ring) x v

/-- **The vacuum circle has a reflection about every point.** -/
theorem exists_reflectsArcs (hC : C.IsVacuum) (hA : A.IsConformal) (m : ℝ) :
    ∃ K : C.space ≃ₗᵢ⋆[ℂ] C.space, ReflectsArcs C m K := by
  obtain ⟨Θ, hΘ, hΘa⟩ := hC.exists_reflection hA
  have hΦ : IsCircleDiffeo fun t : ℝ => t + m / 2 :=
    ⟨contDiff_id.add contDiff_const, fun t => by simp, fun t => by ring⟩
  obtain ⟨V, hV⟩ := C.exists_implements hA hΦ
  let R := Unitary.linearIsometryEquiv V
  have hR : ∀ v, R v = (V : C.space →L[ℂ] C.space) v := fun _ => rfl
  refine ⟨R.symm.trans (Θ.trans R), fun J J' hJ hJ' f k hf x v => ?_⟩
  obtain ⟨u, rfl⟩ := R.surjective v
  let J₀ : Interval := ⟨J.lo - m / 2, J.hi - m / 2, by linarith [J.lt]⟩
  let J₁ : Interval := ⟨m / 2 - J.hi, m / 2 - J.lo, by linarith [J.lt]⟩
  have h₀ : J₀.hi - J₀.lo < 4 := by show J.hi - m / 2 - (J.lo - m / 2) < 4; linarith
  have h₁ : J₁.hi - J₁.lo < 4 := by show m / 2 - J.lo - (m / 2 - J.hi) < 4; linarith
  let s : Interval.Emb J J₀ := Interval.Emb.shift (-(m / 2))
    (show J.lo - m / 2 ≤ J.lo + -(m / 2) by linarith)
    (show J.hi + -(m / 2) ≤ J.hi - m / 2 by linarith)
  let s' : Interval.Emb J₀ J := Interval.Emb.shift (m / 2)
    (show J.lo ≤ J.lo - m / 2 + m / 2 by linarith) (show J.hi - m / 2 + m / 2 ≤ J.hi by linarith)
  let r : Interval.Emb J₀ J₁ := Interval.Emb.reflect 0
    (show m / 2 - J.hi ≤ 0 - (J.hi - m / 2) by linarith)
    (show 0 - (J.lo - m / 2) ≤ m / 2 - J.lo by linarith)
  let t' : Interval.Emb J₁ J' := Interval.Emb.shift (m / 2 + 4 * (k : ℝ))
    (by
      show J'.lo ≤ m / 2 - J.hi + _
      have h := (f ⟨J.hi, J.hi_mem⟩).2.1
      rw [hf] at h
      linarith)
    (by
      show m / 2 - J.lo + _ ≤ J'.hi
      have h := (f ⟨J.lo, J.lo_mem⟩).2.2
      rw [hf] at h
      linarith)
  have e : C.act J hJ x = C.act J hJ (A.map s' (A.map s x)) := by
    rw [← A.map_comp, A.map_congr (g := Interval.Emb.id J) (fun t => by
      show (t : ℝ) + -(m / 2) + m / 2 = t
      ring), A.map_id]
  rw [e]
  show R (Θ (R.symm (C.act J hJ (A.map s' (A.map s x)) (R u)))) = _
  rw [hR u, ← mul_apply_eq_comp, ← implements_mul (Φ := fun t => t + m / 2) hV h₀ hJ s'
      (fun _ => rfl), mul_apply_eq_comp,
    ← hR, R.symm_apply_apply]
  have hΘx : Θ (C.act J₀ h₀ (A.map s x) u) =
      C.act J₁ h₁ (A.map r (star (A.map s x))) (Θ u) := by
    rw [← hΘa h₀ h₁ r (fun t => zero_sub (t : ℝ)), transpose_apply, ← StarHomClass.map_star,
      star_star, hΘ]
  rw [hΘx, hR, ← mul_apply_eq_comp,
    implements_mul (Φ := fun t => t + m / 2) hV h₁ (show (J'.shifted (-(4 * (k : ℝ)))).hi -
        (J'.shifted (-(4 * (k : ℝ)))).lo < 4 by
      show J'.hi + _ - (J'.lo + _) < 4
      linarith) ((J'.toShifted (-(4 * (k : ℝ)))).comp t') (fun t => by
      show (t : ℝ) + (m / 2 + 4 * (k : ℝ)) + -(4 * (k : ℝ)) = _
      ring),
    mul_apply_eq_comp]
  refine congrArg₂ (fun (T : C.space →L[ℂ] C.space) w => T w) ?_ ?_
  · rw [A.map_comp, C.act_translate_int hJ' _ (-k) _ (fun t => by
      show (t : ℝ) + -(4 * (k : ℝ)) = _
      push_cast; ring), A.map_congr (f := f) (g := t'.comp (r.comp s)) (fun t => by
      show (f t : ℝ) = 0 - ((t : ℝ) + -(m / 2)) + (m / 2 + 4 * (k : ℝ))
      rw [hf]; ring), A.map_comp, A.map_comp, A.map_star s x]
  · show (V : C.space →L[ℂ] C.space) (Θ u) = R (Θ (R.symm (R u)))
    rw [R.symm_apply_apply, hR]

/-- Two reflections about the same point differ by what commutes with every arc. -/
theorem ReflectsArcs.commutesWithArcs {m : ℝ} {K K' : C.space ≃ₗᵢ⋆[ℂ] C.space}
    (h : ReflectsArcs C m K) (h' : ReflectsArcs C m K') :
    CommutesWithArcs C (K'.symm.trans K).toContinuousLinearEquiv := by
  intro J hJ y
  let J₀ : Interval := ⟨m - J.hi, m - J.lo, by linarith [J.lt]⟩
  have h₀ : J₀.hi - J₀.lo < 4 := by show m - J.lo - (m - J.hi) < 4; linarith
  let f : Interval.Emb J₀ J := Interval.Emb.reflect m
    (show J.lo ≤ m - (m - J.lo) by linarith) (show m - (m - J.hi) ≤ J.hi by linarith)
  let f' : Interval.Emb J J₀ := Interval.Emb.reflect m le_rfl le_rfl
  have hy : A.map f (star (star (A.map f' y))) = y := by
    rw [star_star, ← A.map_comp, A.map_congr (g := Interval.Emb.id J)
      (fun t => sub_sub_cancel m (t : ℝ)), A.map_id]
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨u, rfl⟩ := K'.surjective v
  show K (K'.symm (C.act J hJ y (K' u))) = C.act J hJ y (K (K'.symm (K' u)))
  have e := h h₀ hJ f 0 (fun t => by show m - (t : ℝ) = _; simp) (star (A.map f' y)) u
  have e' := h' h₀ hJ f 0 (fun t => by show m - (t : ℝ) = _; simp) (star (A.map f' y)) u
  rw [hy] at e e'
  rw [← e', K'.symm_apply_apply, K'.symm_apply_apply, e]

/-- A reflection followed by what commutes with every arc is a reflection. -/
theorem ReflectsArcs.trans {m : ℝ} {K : C.space ≃ₗᵢ⋆[ℂ] C.space} (h : ReflectsArcs C m K)
    {T : C.space ≃ₗᵢ[ℂ] C.space} (hT : CommutesWithArcs C T.toContinuousLinearEquiv) :
    ReflectsArcs C m (K.trans T) := fun J J' hJ hJ' f k hf x v => by
  show T (K (C.act J hJ x v)) = _
  rw [h hJ hJ' f k hf x v]
  exact DFunLike.congr_fun (hT J' hJ' _).eq (K v)

/-- Reflecting the two halves as some reflection of all arcs does is enough. -/
theorem reflectsArcs_of_halves (hA : A.IsConformal) (hC : C.IsVacuum) {m : ℝ}
    {K : C.space ≃ₗᵢ⋆[ℂ] C.space} {I₁ I₂ : Interval} (h₁ : I₁.hi - I₁.lo < 4)
    (h₂ : I₂.hi - I₂.lo < 4) (f₁ : Interval.Emb I₁ upperHalf) (f₁' : Interval.Emb upperHalf I₁)
    (f₂ : Interval.Emb I₂ Net.lowerHalf) (f₂' : Interval.Emb Net.lowerHalf I₂)
    (e₁ : ∀ t, (f₁ (f₁' t) : ℝ) = t) (e₂ : ∀ t, (f₂ (f₂' t) : ℝ) = t) {k₁ k₂ : ℤ}
    (hf₁ : ∀ t, (f₁ t : ℝ) = m - t + 4 * (k₁ : ℝ)) (hf₂ : ∀ t, (f₂ t : ℝ) = m - t + 4 * (k₂ : ℝ))
    (hK₁ : ∀ x v, K (C.act I₁ h₁ x v) =
      C.act upperHalf Net.upperHalf_length (A.map f₁ (star x)) (K v))
    (hK₂ : ∀ x v, K (C.act I₂ h₂ x v) =
      C.act Net.lowerHalf Net.lowerHalf_length (A.map f₂ (star x)) (K v)) :
    ReflectsArcs C m K := by
  obtain ⟨Θ, hΘ⟩ := exists_reflectsArcs hC hA m
  let T : C.space ≃ₗᵢ[ℂ] C.space := Θ.symm.trans K
  have key : ∀ {I H : Interval} (hI : I.hi - I.lo < 4) (hH : H.hi - H.lo < 4)
      (f : Interval.Emb I H) (f' : Interval.Emb H I), (∀ t, (f (f' t) : ℝ) = t) →
      ∀ {k : ℤ}, (∀ t, (f t : ℝ) = m - t + 4 * (k : ℝ)) →
      (∀ x v, K (C.act I hI x v) = C.act H hH (A.map f (star x)) (K v)) →
      ∀ y, Commute (T.toContinuousLinearEquiv : C.space →L[ℂ] C.space) (C.act H hH y) := by
    intro I H hI hH f f' e k hf hK y
    have hy : A.map f (star (star (A.map f' y))) = y := by
      rw [star_star, ← A.map_comp, A.map_congr (g := Interval.Emb.id H) e, A.map_id]
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨u, rfl⟩ := Θ.surjective v
    show K (Θ.symm (C.act H hH y (Θ u))) = C.act H hH y (K (Θ.symm (Θ u)))
    have a := hΘ hI hH f k hf (star (A.map f' y)) u
    have b := hK (star (A.map f' y)) u
    rw [hy] at a b
    rw [← a, Θ.symm_apply_apply, Θ.symm_apply_apply, b]
  have hT : CommutesWithArcs C T.toContinuousLinearEquiv := fun J hJ x =>
    Net.CircleRep.commute_act_of_upper_lower hA (key h₁ _ f₁ f₁' e₁ hf₁ hK₁)
      (key h₂ _ f₂ f₂' e₂ hf₂ hK₂) J hJ x
  have e : K = Θ.trans T := LinearIsometryEquiv.ext fun v => by
    show K v = K (Θ.symm (Θ v))
    rw [Θ.symm_apply_apply]
  rw [e]
  exact hΘ.trans hT

/-- Conjugated by the implementer of a translation, a reflection reflects about the moved
point. -/
theorem ReflectsArcs.conj {m a : ℝ} {K : C.space ≃ₗᵢ⋆[ℂ] C.space} (h : ReflectsArcs C m K)
    {V : unitary (C.space →L[ℂ] C.space)} (hV : C.Implements V fun t => t + a) :
    ReflectsArcs C (m + 2 * a) ((Unitary.linearIsometryEquiv V).symm.trans
      (K.trans (Unitary.linearIsometryEquiv V))) := by
  intro J J' hJ hJ' f k hf x v
  let R := Unitary.linearIsometryEquiv V
  have hR : ∀ v, R v = (V : C.space →L[ℂ] C.space) v := fun _ => rfl
  obtain ⟨u, rfl⟩ := R.surjective v
  let J₀ : Interval := ⟨J.lo - a, J.hi - a, by linarith [J.lt]⟩
  let J₁ : Interval := ⟨J'.lo - a, J'.hi - a, by linarith [J'.lt]⟩
  have h₀ : J₀.hi - J₀.lo < 4 := by show J.hi - a - (J.lo - a) < 4; linarith
  have h₁ : J₁.hi - J₁.lo < 4 := by show J'.hi - a - (J'.lo - a) < 4; linarith
  let s : Interval.Emb J J₀ := Interval.Emb.shift (-a)
    (show J.lo - a ≤ J.lo + -a by linarith) (show J.hi + -a ≤ J.hi - a by linarith)
  let s' : Interval.Emb J₀ J := Interval.Emb.shift a
    (show J.lo ≤ J.lo - a + a by linarith) (show J.hi - a + a ≤ J.hi by linarith)
  let u' : Interval.Emb J₁ J' := Interval.Emb.shift a
    (show J'.lo ≤ J'.lo - a + a by linarith) (show J'.hi - a + a ≤ J'.hi by linarith)
  let w : Interval.Emb J' J₁ := Interval.Emb.shift (-a)
    (show J'.lo - a ≤ J'.lo + -a by linarith) (show J'.hi + -a ≤ J'.hi - a by linarith)
  have e : x = A.map s' (A.map s x) := by
    rw [← A.map_comp, A.map_congr (g := Interval.Emb.id J)
      (fun t => neg_add_cancel_right (t : ℝ) a), A.map_id]
  have e' : A.map f (star x) = A.map u' (A.map ((w.comp f).comp s') (star (A.map s x))) := by
    conv_lhs => rw [e]
    rw [← A.map_star, ← A.map_comp, ← A.map_comp]
    exact A.map_congr (fun t => (neg_add_cancel_right _ a).symm) _
  show R (K (R.symm (C.act J hJ x (R u)))) =
    C.act J' hJ' (A.map f (star x)) (R (K (R.symm (R u))))
  rw [e', R.symm_apply_apply]
  conv_lhs => rw [e, hR u, ← mul_apply_eq_comp,
    ← implements_mul (Φ := fun t => t + a) hV h₀ hJ s' (fun _ => rfl),
    mul_apply_eq_comp, ← hR, R.symm_apply_apply,
    h h₀ h₁ ((w.comp f).comp s') k (fun t => by
      show (f (s' t) : ℝ) + -a = _
      rw [hf]
      show m + 2 * a - ((t : ℝ) + a) + 4 * (k : ℝ) + -a = _
      ring), hR, ← mul_apply_eq_comp, implements_mul (Φ := fun t => t + a) hV h₁ hJ' u'
      (fun _ => rfl),
    mul_apply_eq_comp, ← hR]

/-- Orthogonal projections of sum one. -/
def IsPartition {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {n : ℕ} (P : Fin n → E →L[ℂ] E) : Prop :=
  (∀ i, IsStarProjection (P i)) ∧ (∀ i j, i ≠ j → P i * P j = 0) ∧ ∑ i, P i = 1

/-- **On a finite net what commutes with every arc is a combination of projections that every
reflection fixes.** -/
theorem exists_summands (hfin : A.IsFinite) (hC : C.IsVacuum) {T : C.space →L[ℂ] C.space}
    (hT : CommutesWithArcs C T) :
    ∃ (n : ℕ) (c : Fin n → ℂ) (P : Fin n → C.space →L[ℂ] C.space), IsPartition P ∧
      T = ∑ i, c i • P i ∧ (∀ i, CommutesWithArcs C (P i)) ∧
        ∀ i {m} (K : C.space ≃ₗᵢ⋆[ℂ] C.space), ReflectsArcs C m K →
          ∀ v, K (P i v) = P i (K v) := by
  obtain ⟨n, Q, hQ, hortho, hone⟩ := Net.IsFinite.exists_centralFamily hfin
  have hsum : ∑ i, C.projAct (Q i) = 1 := by
    rw [← map_one (C.act upperHalf Net.upperHalf_length), ← hone upperHalf, map_sum]
    rfl
  choose c hc using fun i => hC.exists_mul_projAct_eq (Q i) (hQ i).2
    (fun x => hT _ Net.upperHalf_length x) fun x => hT _ Net.lowerHalf_length x
  refine ⟨n, c, fun i => C.projAct (Q i), ⟨fun i => C.isStarProjection_projAct (Q i),
    fun i j hij => ?_, hsum⟩, ?_, fun i J hJ x => C.commute_projAct (Q i) hJ x,
    fun i m K hK v => ?_⟩
  · show C.act _ _ _ * C.act _ _ _ = 0
    rw [← map_mul, hortho i j hij, map_zero]
  · rw [← Finset.sum_congr rfl fun i _ => hc i, ← Finset.mul_sum, hsum, mul_one]
  · let J' : Interval := ⟨m - 1, m + 1, by linarith⟩
    have h' : J'.hi - J'.lo < 4 := by show m + 1 - (m - 1) < 4; linarith
    let f : Interval.Emb upperHalf J' := Interval.Emb.reflect m
      (show m - 1 ≤ m - 1 from le_rfl) (show m - -1 ≤ m + 1 by linarith)
    show K (C.act upperHalf Net.upperHalf_length ((Q i).proj upperHalf) v) = C.projAct (Q i) (K v)
    rw [hK Net.upperHalf_length h' f 0 (fun t => by show m - (t : ℝ) = _; simp),
      ((Q i).isStarProjection upperHalf).isSelfAdjoint.star_eq, (Q i).map_proj, C.act_proj]

/-- **A reflection turns what commutes with every arc into its adjoint.** -/
theorem ReflectsArcs.map_commutant {m : ℝ} {K : C.space ≃ₗᵢ⋆[ℂ] C.space}
    (hK : ReflectsArcs C m K) (hfin : A.IsFinite) (hC : C.IsVacuum) {T : C.space →L[ℂ] C.space}
    (hT : CommutesWithArcs C T) (v : C.space) : K (T v) = star T (K v) := by
  obtain ⟨n, c, P, hP, rfl, -, hPK⟩ := exists_summands hfin hC hT
  have hs : ∀ i, star (P i) = P i := fun i => (hP.1 i).isSelfAdjoint.star_eq
  simp only [star_sum, star_smul, hs, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smulₛₗ, hPK i K hK]
  rfl

section StandardForm

variable {I : Interval} {S : StandardForm (A.alg I).alg} {S' : StandardForm (B.alg I).alg}
  {r : Interval.Emb I I} {Θ Θ' : S.space ≃ₗᵢ⋆[ℂ] S.space}

/-- The reflection of a standard form of a symmetric interval: it keeps the cone and turns the
action of an element into that of its adjoint carried by `r`. -/
def IsReflectionConjugation (r : Interval.Emb I I) (S : StandardForm (A.alg I).alg)
    (Θ : S.space ≃ₗᵢ⋆[ℂ] S.space) : Prop :=
  (∀ v, v ∈ S.cone ↔ Θ v ∈ S.cone) ∧ ∀ x v, Θ (S.rep x v) = S.rep (A.map r (star x)) (Θ v)

/-- The reflection of a reflected adjoint. -/
theorem map_reflect_reflect (hr : ∀ t, (r t : ℝ) = -(t : ℝ)) (x : (A.alg I).Elements) :
    A.map r (star (A.map r (star x))) = x := by
  rw [← A.map_star, star_star, ← A.map_comp, A.map_congr (g := Interval.Emb.id I) (fun t => by
    show (r (r t) : ℝ) = t
    rw [hr, hr, neg_neg]), A.map_id]

/-- The reflection commutes with the modular conjugation. -/
theorem IsReflectionConjugation.map_J (h : IsReflectionConjugation r S Θ) (v : S.space) :
    Θ (S.J v) = S.J (Θ v) :=
  S.cone_induction (P := fun v => Θ (S.J v) = S.J (Θ v))
    (isClosed_eq (Θ.continuous.comp S.J.continuous) (S.J.continuous.comp Θ.continuous))
    (fun a b ha hb => by simp only [map_add, ha, hb])
    (fun c a ha => by simp only [map_smulₛₗ, ha])
    (fun ξ hξ => by rw [S.J_of_mem_cone ξ hξ, S.J_of_mem_cone _ ((h.1 ξ).1 hξ)]) v

/-- The reflection on the right action. -/
theorem IsReflectionConjugation.right (h : IsReflectionConjugation r S Θ)
    (y : (A.alg I).Elements) (v : S.space) :
    Θ ((S.right y).unop v) = (S.right (A.map r (star y))).unop (Θ v) := by
  rw [S.right_apply, h.map_J, h.2, h.map_J, S.right_apply, A.map_star]

/-- **The reflection is unique.** -/
theorem IsReflectionConjugation.unique (hr : ∀ t, (r t : ℝ) = -(t : ℝ))
    (h : IsReflectionConjugation r S Θ) (h' : IsReflectionConjugation r S Θ') : Θ = Θ' := by
  have hc : ∀ v, v ∈ S.cone ↔ Θ'.symm.trans Θ v ∈ S.cone := fun v => by
    conv_lhs => rw [← Θ'.apply_symm_apply v, ← h'.1]
    exact h.1 _
  have e : Θ'.symm.trans Θ = LinearIsometryEquiv.refl ℂ S.space :=
    S.unitary_unique (S' := S) (fun x v => by
      obtain ⟨u, rfl⟩ := Θ'.surjective v
      show Θ (Θ'.symm (S.rep x (Θ' u))) = S.rep x (Θ (Θ'.symm (Θ' u)))
      conv_lhs => rw [← map_reflect_reflect hr x, ← h'.2, Θ'.symm_apply_apply, h.2,
        map_reflect_reflect hr]
      rw [Θ'.symm_apply_apply]) (fun ξ => (hc ξ).1) (fun _ _ => rfl) fun _ => Iff.rfl
  refine LinearIsometryEquiv.ext fun v => ?_
  have h₁ := DFunLike.congr_fun e (Θ' v)
  rw [LinearIsometryEquiv.trans_apply, Θ'.symm_apply_apply] at h₁
  exact h₁

/-- The reflection is an involution. -/
theorem IsReflectionConjugation.apply_apply (hr : ∀ t, (r t : ℝ) = -(t : ℝ))
    (h : IsReflectionConjugation r S Θ) (v : S.space) : Θ (Θ v) = v := by
  have h' : IsReflectionConjugation r S Θ.symm := by
    refine ⟨fun v => by rw [h.1 (Θ.symm v), Θ.apply_symm_apply], fun x v => Θ.injective ?_⟩
    rw [Θ.apply_symm_apply, h.2, map_reflect_reflect hr, Θ.apply_symm_apply]
  conv_lhs => rw [h.unique hr h']
  rw [← h.unique hr h']
  exact DFunLike.congr_fun (h.unique hr h') (Θ v) |>.trans (Θ.symm_apply_apply v)

/-- **Canonical unitaries carry reflections to reflections.** -/
theorem IsReflectionConjugation.natural (hr : ∀ t, (r t : ℝ) = -(t : ℝ))
    (h : IsReflectionConjugation r S Θ) {Ξ : S'.space ≃ₗᵢ⋆[ℂ] S'.space}
    (h' : IsReflectionConjugation r S' Ξ) {σ : NetIso A B} {W : S.space ≃ₗᵢ[ℂ] S'.space}
    (hW : IsCanonicalUnitary S S' (σ.hom I) W) (v : S.space) : W (Θ v) = Ξ (W v) := by
  have h'' : IsReflectionConjugation r S' (W.symm.trans (Θ.trans W)) := by
    refine ⟨fun v => ?_, fun y v => ?_⟩
    · show v ∈ S'.cone ↔ W (Θ (W.symm v)) ∈ S'.cone
      rw [← hW.2, ← h.1, hW.2, W.apply_symm_apply]
    · obtain ⟨x, rfl⟩ := (σ.bijective I).2 y
      obtain ⟨u, rfl⟩ := W.surjective v
      show W (Θ (W.symm (S'.rep (σ.hom I x) (W u)))) =
        S'.rep (B.map r (star (σ.hom I x))) (W (Θ (W.symm (W u))))
      rw [← hW.1, W.symm_apply_apply, W.symm_apply_apply, h.2, hW.1, σ.natural]
      exact congrArg (fun z => S'.rep (B.map r z) (W (Θ u)))
        (StarHomClass.map_star (σ.hom I).toStarAlgHom x)
  have e := DFunLike.congr_fun (h''.unique hr h') (W v)
  rw [← e]
  show W (Θ v) = W (Θ (W.symm (W v)))
  rw [W.symm_apply_apply]

end StandardForm

/-- **The upper half has a reflection on every standard form.** -/
theorem exists_reflectionConjugation (hA : A.IsConformal) (S : StandardForm (A.alg upperHalf).alg)
    {r : Interval.Emb upperHalf upperHalf} (hr : ∀ t, (r t : ℝ) = -(t : ℝ)) :
    ∃ Θ, IsReflectionConjugation r S Θ := by
  obtain ⟨C, R, hR⟩ := exists_isVacuumCircle hA S
  obtain ⟨K, hK⟩ := exists_reflectsArcs (C := C) ⟨S, R, hR.1, hR.2⟩ hA 0
  let Θ₀ : S.space ≃ₗᵢ⋆[ℂ] S.space := R.trans (K.trans R.symm)
  have hl : ∀ x v, Θ₀ (S.rep x v) = S.rep (A.map r (star x)) (Θ₀ v) := fun x v => R.injective (by
    show R (R.symm (K (R (S.rep x v)))) = R (S.rep _ (R.symm (K (R v))))
    rw [R.apply_symm_apply, hR.1, hR.1, R.apply_symm_apply,
      hK Net.upperHalf_length Net.upperHalf_length r 0 (fun t => by rw [hr]; simp)])
  have hright : ∀ y v, Θ₀ ((S.right y).unop v) = (S.right (A.map r (star y))).unop (Θ₀ v) :=
    fun y v => R.injective (by
    show R (R.symm (K (R ((S.right y).unop v)))) = R ((S.right _).unop (R.symm (K (R v))))
    let r' : Interval.Emb Net.lowerHalf Net.lowerHalf := Interval.Emb.reflect 4
      (show (1 : ℝ) ≤ 4 - 3 by norm_num) (show (4 : ℝ) - 1 ≤ 3 by norm_num)
    rw [R.apply_symm_apply, hR.2, hR.2, R.apply_symm_apply,
      hK Net.lowerHalf_length Net.lowerHalf_length r' 1 (fun t => by
        show (4 : ℝ) - t = _
        simp; ring), ← A.map_star, ← A.map_comp, ← A.map_comp, A.map_congr (fun t => ?_)]
    show 4 - (2 - (t : ℝ)) = 2 - (r t : ℝ)
    rw [hr]
    ring)
  have hl' : ∀ x v, Θ₀.symm (S.rep x v) = S.rep (A.map r (star x)) (Θ₀.symm v) := fun x v =>
    Θ₀.injective (by rw [Θ₀.apply_symm_apply, hl, map_reflect_reflect hr, Θ₀.apply_symm_apply])
  have hright' : ∀ y v, Θ₀.symm ((S.right y).unop v) =
      (S.right (A.map r (star y))).unop (Θ₀.symm v) := fun y v =>
    Θ₀.injective (by rw [Θ₀.apply_symm_apply, hright, map_reflect_reflect hr, Θ₀.apply_symm_apply])
  -- the standard form moved by the reflection has the same two actions
  let S₁ : StandardForm (A.alg upperHalf).alg :=
    { S with
      J := Θ₀.symm.trans (S.J.trans Θ₀)
      J_J := fun ξ => by
        show Θ₀ (S.J (Θ₀.symm (Θ₀ (S.J (Θ₀.symm ξ))))) = ξ
        rw [Θ₀.symm_apply_apply, S.J_J, Θ₀.apply_symm_apply]
      cone := {v | Θ₀.symm v ∈ S.cone}
      cone_eq := by
        have e : ∀ u η, ⟪u, Θ₀ η⟫_ℂ = ⟪η, Θ₀.symm u⟫_ℂ := fun u η => by
          conv_lhs => rw [← Θ₀.apply_symm_apply u, inner_map_map_antiunitary]
        have flip : ∀ a b : S.space, 0 ≤ ⟪a, b⟫_ℂ → 0 ≤ ⟪b, a⟫_ℂ := fun a b h => by
          obtain ⟨h₁, h₂⟩ := Complex.nonneg_iff.1 h
          rw [← inner_conj_symm]
          exact Complex.nonneg_iff.2 ⟨h₁, by rw [Complex.conj_im, ← h₂, neg_zero]⟩
        ext v
        refine ⟨fun hv η hη => ?_, fun h => ?_⟩
        · have hp : Θ₀.symm v ∈ {ξ | ∀ η ∈ S.cone, 0 ≤ ⟪ξ, η⟫_ℂ} := S.cone_eq ▸ hv
          have e' := e v (Θ₀.symm η)
          rw [Θ₀.apply_symm_apply] at e'
          rw [e']
          exact flip _ _ (hp _ hη)
        · show Θ₀.symm v ∈ S.cone
          rw [S.cone_eq]
          intro η hη
          have h' := h (Θ₀ η) (show Θ₀.symm (Θ₀ η) ∈ S.cone by rwa [Θ₀.symm_apply_apply])
          rw [e] at h'
          exact flip _ _ h'
      right_apply := fun y ξ => by
        show (S.right y).unop ξ = Θ₀ (S.J (Θ₀.symm (S.rep (star y) (Θ₀ (S.J (Θ₀.symm ξ))))))
        rw [hl', Θ₀.symm_apply_apply, star_star, ← star_star (A.map r y), ← S.right_apply,
          hright, star_star, ← A.map_comp, A.map_congr (g := Interval.Emb.id _) (fun t => by
            show (r (r t) : ℝ) = t
            rw [hr, hr, neg_neg]), A.map_id, Θ₀.apply_symm_apply]
      J_of_mem_cone := fun ξ hξ => by
        show Θ₀ (S.J (Θ₀.symm ξ)) = ξ
        rw [S.J_of_mem_cone _ hξ, Θ₀.apply_symm_apply]
      mul_right_mem_cone := fun a ξ hξ => by
        show Θ₀.symm (S.rep a ((S.right (star a)).unop ξ)) ∈ S.cone
        rw [hl', hright', star_star]
        convert S.mul_right_mem_cone (A.map r (star a)) _ hξ using 4
        rw [← A.map_star, star_star] }
  obtain ⟨W, hW, -, -, hWc⟩ := S.exists_unitary S₁
  exact ⟨W.trans Θ₀.symm, fun v => hWc v, fun x v =>
    (congrArg Θ₀.symm (hW x v)).trans (hl' x (W v))⟩

end FieldTheoryResults.ConformalNets
