/-
Covariance of circle representations.
-/
import Canon.Lemmas.ConformalNet.Dual.CircleDiffeo
import Canon.Lemmas.ConformalNet.Dual.CircleStandard

/-!
# Diffeomorphisms are implemented on the circle

By inner covariance a diffeomorphism of the circle that fixes an arc is implemented by a unitary
of the complementary arc. Every diffeomorphism is a composite of such ones, so each is implemented
by a unitary on every representation of the circle. On a vacuum representation this makes every
arc standard with the reflection of any diffeomorphism that carries the upper half onto it.

## Main definitions

* `ConformalNet.Net.CircleRep.Implements`: a unitary implements a diffeomorphism.

## Main results

* `ConformalNet.Net.CircleRep.exists_implements`: every diffeomorphism is implemented.
* `ConformalNet.Net.CircleRep.IsVacuum.exists_unitary_reflected`: the standard arcs.
-/

open Set VonNeumannAlgebra
open scoped ContDiff

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

namespace Net

variable {A : Net}

namespace CircleRep

variable (C : CircleRep A)

/-- `V` implements the diffeomorphism `Φ` on every arc. -/
def Implements (V : unitary (C.space →L[ℂ] C.space)) (Φ : ℝ → ℝ) : Prop :=
  ∀ {J J' : Interval} (hJ : J.hi - J.lo < 4) (hJ' : J'.hi - J'.lo < 4) (f : Interval.Emb J J'),
    (∀ t, (f t : ℝ) = Φ t) → ∀ x,
      (V : C.space →L[ℂ] C.space) * C.act J hJ x * star (V : C.space →L[ℂ] C.space) =
        C.act J' hJ' (A.map f x)

/-- The identity is implemented by the identity. -/
theorem implements_one : C.Implements 1 fun t => t := by
  intro J J' hJ hJ' f hf x
  rw [OneMemClass.coe_one, one_mul, star_one, mul_one, C.act_incl hJ hJ' f hf x]

variable {C}

/-- Implementers compose. -/
theorem Implements.comp {V W : unitary (C.space →L[ℂ] C.space)} {Φ Ψ : ℝ → ℝ}
    (hΦ : IsCircleDiffeo Φ) (hΨ : IsCircleDiffeo Ψ) (h : C.Implements V Φ)
    (h' : C.Implements W Ψ) : C.Implements (W * V) (Ψ ∘ Φ) := by
  intro J J' hJ hJ' f hf x
  let L : Interval := ⟨Φ J.lo, Φ J.hi, hΦ.strictMono J.lt⟩
  have hL : L.hi - L.lo < 4 := by
    show Φ J.hi - Φ J.lo < 4
    linarith [hΦ.strictMono (show J.hi < J.lo + 4 by linarith), hΦ.map_add_four J.lo]
  let g : Interval.Emb J L := Interval.Emb.ofFun Φ hΦ.contDiff (fun t _ => (hΦ.deriv_pos t).ne')
    fun t ht => ⟨hΦ.strictMono.monotone ht.1, hΦ.strictMono.monotone ht.2⟩
  let k : Interval.Emb L J' := Interval.Emb.ofFun Ψ hΨ.contDiff (fun t _ => (hΨ.deriv_pos t).ne')
    fun t ht => ⟨by
        refine le_trans ?_ (hΨ.strictMono.monotone ht.1)
        exact (f ⟨J.lo, J.lo_mem⟩).2.1.trans (le_of_eq (hf _)), by
        refine (hΨ.strictMono.monotone ht.2).trans ?_
        exact (le_of_eq (hf ⟨J.hi, J.hi_mem⟩).symm).trans (f ⟨J.hi, J.hi_mem⟩).2.2⟩
  have hg := h hJ hL g (fun _ => rfl) x
  have hk := h' hL hJ' k (fun _ => rfl) (A.map g x)
  rw [A.map_congr (g := k.comp g) (fun t => hf t) x, A.map_comp, ← hk, ← hg,
    Submonoid.coe_mul, star_mul]
  simp only [mul_assoc]

variable (C)

/-- A diffeomorphism that fixes a neighbourhood of the complement of an arc is implemented by a
unitary of the arc. -/
theorem exists_implements_supported (hA : A.IsConformal) {Φ : ℝ → ℝ} (hΦ : IsCircleDiffeo Φ)
    {K : Interval} (hK : K.hi - K.lo < 4) {ε : ℝ} (hε : 0 < ε) (hεK : ε < K.hi - K.lo)
    (hfix : ∀ t, K.hi - ε ≤ t → t ≤ K.lo + 4 + ε → Φ t = t) :
    ∃ V : unitary (C.space →L[ℂ] C.space), C.Implements V Φ := by
  have hfix' : ∀ (k : ℤ) t, K.hi + 4 * (k : ℝ) - ε ≤ t → t ≤ K.lo + 4 * (k : ℝ) + 4 + ε →
      Φ t = t := fun k t h₁ h₂ => by
    have h := hfix (t - 4 * (k : ℝ)) (by linarith) (by linarith)
    rw [show t = t - 4 * (k : ℝ) + 4 * (k : ℝ) by ring, hΦ.map_add_int, h]
  have hnear : ∀ x, K.lo ≤ x → x < K.lo + ε ∨ K.hi - ε < x → x ≤ K.hi → Φ x = x := by
    intro x hx h hx'
    rcases h with h | h
    · exact hfix' (-1) x (by push_cast; linarith) (by push_cast; linarith)
    · exact hfix x h.le (by linarith)
  have hlo : Φ K.lo = K.lo := hnear _ le_rfl (.inl (by linarith)) K.lt.le
  have hhi : Φ K.hi = K.hi := hnear _ K.lt.le (.inr (by linarith)) le_rfl
  have hmem : ∀ t ∈ K.carrier, Φ t ∈ K.carrier := fun t ht =>
    ⟨hlo ▸ hΦ.strictMono.monotone ht.1, hhi ▸ hΦ.strictMono.monotone ht.2⟩
  let φ : Interval.Emb K K :=
    Interval.Emb.ofFun Φ hΦ.contDiff (fun t _ => (hΦ.deriv_pos t).ne') hmem
  obtain ⟨u, hu, huA⟩ := hA.innerCovariance φ (by
      refine Subset.antisymm (by rintro _ ⟨t, rfl⟩; exact (φ t).2) fun y hy => ?_
      obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc K.lt.le hΦ.contDiff.continuous.continuousOn
        (show y ∈ Icc (Φ K.lo) (Φ K.hi) by rw [hlo, hhi]; exact hy)
      exact ⟨⟨t, ht⟩, rfl⟩)
    ⟨ε, hε, fun x hx => Subtype.ext (hnear x x.2.1 hx x.2.2)⟩
  let V : unitary (C.space →L[ℂ] C.space) := ⟨C.act K hK u, by
    constructor
    · rw [← StarHomClass.map_star, ← _root_.map_mul, hu.1, _root_.map_one]
    · rw [← StarHomClass.map_star, ← _root_.map_mul, hu.2, _root_.map_one]⟩
  refine ⟨V, ?_⟩
  let P : Interval → Prop := fun J => ∀ (hJ : J.hi - J.lo < 4) {J' : Interval}
    (hJ' : J'.hi - J'.lo < 4) (f : Interval.Emb J J'), (∀ t, (f t : ℝ) = Φ t) → ∀ x,
      (V : C.space →L[ℂ] C.space) * C.act J hJ x * star (V : C.space →L[ℂ] C.space) =
        C.act J' hJ' (A.map f x)
  have out : ∀ (k : ℤ) (J : Interval), K.hi + 4 * (k : ℝ) ≤ J.lo →
      J.hi ≤ K.lo + 4 * (k : ℝ) + 4 → P J := by
    intro k J h₁ h₂ hJ J' hJ' f hf x
    let L : Interval := ⟨J.lo - 4 * (k : ℝ), J.hi - 4 * (k : ℝ), by linarith [J.lt]⟩
    have hL : L.hi - L.lo < 4 := by
      show J.hi - 4 * (k : ℝ) - (J.lo - 4 * (k : ℝ)) < 4
      linarith
    let s : Interval.Emb J L := Interval.Emb.shift (-(4 * (k : ℝ)))
      (by show J.lo - 4 * (k : ℝ) ≤ _; linarith) (by show _ ≤ J.hi - 4 * (k : ℝ); linarith)
    have hc : Commute (V : C.space →L[ℂ] C.space) (C.act J hJ x) := by
      rw [← C.act_translate_int hJ hL (-k) s (fun t => by
        show (t : ℝ) + -(4 * (k : ℝ)) = (t : ℝ) + 4 * ((-k : ℤ) : ℝ)
        push_cast; ring) x]
      exact C.act_comm hK hL (show K.hi ≤ J.lo - 4 * (k : ℝ) by linarith)
        (show J.hi - 4 * (k : ℝ) ≤ K.lo + 4 by linarith) u _
    rw [hc.eq, mul_assoc, Unitary.mul_star_self_of_mem V.2, mul_one]
    exact (C.act_incl hJ hJ' f (fun t =>
      (hf t).trans (hfix' k t (by linarith [t.2.1]) (by linarith [t.2.2]))) x).symm
  have ins : ∀ (k : ℤ) (J : Interval), K.lo + 4 * (k : ℝ) ≤ J.lo →
      J.hi ≤ K.hi + 4 * (k : ℝ) → P J := by
    intro k J h₁ h₂ hJ J' hJ' f hf x
    let a : Interval.Emb J K := Interval.Emb.shift (-(4 * (k : ℝ))) (by linarith) (by linarith)
    let L : Interval := ⟨Φ J.lo, Φ J.hi, hΦ.strictMono J.lt⟩
    have hL : L.hi - L.lo < 4 := by
      show Φ J.hi - Φ J.lo < 4
      linarith [hΦ.strictMono (show J.hi < J.lo + 4 by linarith), hΦ.map_add_four J.lo]
    let g : Interval.Emb J L := Interval.Emb.ofFun Φ hΦ.contDiff (fun t _ => (hΦ.deriv_pos t).ne')
      fun t ht => ⟨hΦ.strictMono.monotone ht.1, hΦ.strictMono.monotone ht.2⟩
    let i : Interval.Emb L J' := Interval.Emb.incl
      (show J'.lo ≤ Φ J.lo from hf ⟨J.lo, J.lo_mem⟩ ▸ (f ⟨J.lo, J.lo_mem⟩).2.1)
      (show Φ J.hi ≤ J'.hi from hf ⟨J.hi, J.hi_mem⟩ ▸ (f ⟨J.hi, J.hi_mem⟩).2.2)
    have hb₁ := hΦ.strictMono.monotone h₁
    have hb₂ := hΦ.strictMono.monotone h₂
    rw [hΦ.map_add_int, hlo] at hb₁
    rw [hΦ.map_add_int, hhi] at hb₂
    let b : Interval.Emb L K := Interval.Emb.shift (-(4 * (k : ℝ)))
      (show K.lo ≤ Φ J.lo + -(4 * (k : ℝ)) by linarith)
      (show Φ J.hi + -(4 * (k : ℝ)) ≤ K.hi by linarith)
    have eA : ∀ y, C.act K hK (A.map a y) = C.act J hJ y := C.act_translate_int hJ hK (-k) a
      fun t => by
        show (t : ℝ) + -(4 * (k : ℝ)) = (t : ℝ) + 4 * ((-k : ℤ) : ℝ)
        push_cast; ring
    have eB : ∀ y, C.act K hK (A.map b y) = C.act L hL y := C.act_translate_int hL hK (-k) b
      fun t => by
        show (t : ℝ) + -(4 * (k : ℝ)) = (t : ℝ) + 4 * ((-k : ℤ) : ℝ)
        push_cast; ring
    have e : ∀ t, ((φ.comp a) t : ℝ) = (b.comp g) t := fun t => by
      show Φ ((t : ℝ) + -(4 * (k : ℝ))) = Φ t + -(4 * (k : ℝ))
      rw [show (t : ℝ) + -(4 * (k : ℝ)) = t + 4 * ((-k : ℤ) : ℝ) by push_cast; ring, hΦ.map_add_int]
      push_cast; ring
    rw [A.map_congr (g := i.comp g) (fun t => hf t) x, A.map_comp i g,
      C.act_incl hL hJ' i (fun _ => rfl), ← eB, ← eA x]
    show C.act K hK u * C.act K hK (A.map a x) * star (C.act K hK u) = _
    rw [← StarHomClass.map_star, ← _root_.map_mul, ← _root_.map_mul, ← huA, ← A.map_comp,
      ← A.map_comp, A.map_congr e x]
  have cut : ∀ (J : Interval) (m : ℝ) (h₁ : J.lo < m) (h₂ : m < J.hi),
      P (J.initial h₁) → P (J.final h₂) → P J := by
    intro J m h₁ h₂ hP₁ hP₂ hJ J' hJ' f hf x
    have hfp : f.IsPreserving := fun s t h => by
      show (f s : ℝ) < f t
      rw [hf, hf]
      exact hΦ.strictMono h
    obtain ⟨π, hn, hπ⟩ := A.exists_conjugated_rep (Interval.Emb.id J)
      Interval.Emb.isPreserving_id (C.act J hJ) (C.act_normal J hJ) (star V)
    have hπ' : ∀ y, π y = (V : C.space →L[ℂ] C.space) * C.act J hJ y *
        star (V : C.space →L[ℂ] C.space) := fun y => by rw [hπ, A.map_id, Unitary.coe_star, star_star]
    rw [← hπ']
    let i₁ : Interval.Emb (J.initial h₁) J := Interval.Emb.incl (le_refl J.lo) h₂.le
    let i₂ : Interval.Emb (J.final h₂) J := Interval.Emb.incl h₁.le (le_refl J.hi)
    have hJ₁ : (J.initial h₁).hi - (J.initial h₁).lo < 4 := by show m - J.lo < 4; linarith
    have hJ₂ : (J.final h₂).hi - (J.final h₂).lo < 4 := by show J.hi - m < 4; linarith
    refine congrFun (congrArg DFunLike.coe (hA.rep_ext i₁ i₂ ?_ π
      ((C.act J' hJ').comp (A.mapHom f hfp)) hn ((C.act_normal J' hJ').comp (A.normalMapHom f hfp))
      (fun y => ?_) fun y => ?_)) x
    · rw [range_eq_Icc_of_forall_eq _ (fun _ => rfl), range_eq_Icc_of_forall_eq _ (fun _ => rfl)]
      exact Icc_union_Icc_eq_Icc h₁.le h₂.le
    · show π (A.map i₁ y) = C.act J' hJ' (A.map f (A.map i₁ y))
      rw [hπ', C.act_incl hJ₁ hJ i₁ (fun _ => rfl), ← A.map_comp]
      exact hP₁ hJ₁ hJ' (f.comp i₁) (fun t => hf (i₁ t)) y
    · show π (A.map i₂ y) = C.act J' hJ' (A.map f (A.map i₂ y))
      rw [hπ', C.act_incl hJ₂ hJ i₂ (fun _ => rfl), ← A.map_comp]
      exact hP₂ hJ₂ hJ' (f.comp i₂) (fun t => hf (i₂ t)) y
  have window : ∀ (k : ℤ) (J : Interval), K.lo + 4 * (k : ℝ) ≤ J.lo →
      J.hi ≤ K.lo + 4 * (k : ℝ) + 4 → P J := by
    intro k J h₁ h₂
    rcases le_or_gt J.hi (K.hi + 4 * (k : ℝ)) with h | h
    · exact ins k J h₁ h
    rcases le_or_gt (K.hi + 4 * (k : ℝ)) J.lo with h' | h'
    · exact out k J h' h₂
    · exact cut J _ h' h (ins k _ h₁ le_rfl) (out k _ le_rfl h₂)
  intro J J' hJ hJ' f hf x
  refine (show P J from ?_) hJ hJ' f hf x
  set k : ℤ := ⌊(J.lo - K.lo) / 4⌋ with hk
  have hk₁ := Int.floor_le ((J.lo - K.lo) / 4)
  have hk₂ := Int.lt_floor_add_one ((J.lo - K.lo) / 4)
  rw [← hk] at hk₁ hk₂
  rcases le_or_gt J.hi (K.lo + 4 * (k : ℝ) + 4) with h | h
  · exact window k J (by linarith) h
  · refine cut J (K.lo + 4 * (k : ℝ) + 4) (by linarith) h (window k _ ?_ le_rfl)
      (window (k + 1) _ ?_ ?_)
    · show K.lo + 4 * (k : ℝ) ≤ J.lo
      linarith
    · show K.lo + 4 * ((k + 1 : ℤ) : ℝ) ≤ K.lo + 4 * (k : ℝ) + 4
      push_cast; linarith
    · show J.hi ≤ K.lo + 4 * ((k + 1 : ℤ) : ℝ) + 4
      push_cast; linarith

/-- **Every diffeomorphism of the circle is implemented.** -/
theorem exists_implements (hA : A.IsConformal) {Φ : ℝ → ℝ} (hΦ : IsCircleDiffeo Φ) :
    ∃ V : unitary (C.space →L[ℂ] C.space), C.Implements V Φ := by
  obtain ⟨η, hη, hfrag⟩ := IsCircleDiffeo.exists_fragments
  refine (hΦ.induction_small (P := fun F => IsCircleDiffeo F ∧
    ∃ V : unitary (C.space →L[ℂ] C.space), C.Implements V F) hη
    ⟨IsCircleDiffeo.refl, 1, C.implements_one⟩ fun F G hF hG h₁ h₂ hV => ⟨hG.comp hF, ?_⟩).2
  obtain ⟨-, V, hV⟩ := hV
  obtain ⟨G₁, G₂, hG₁, hG₂, rfl, hfix₁, hfix₂⟩ := hfrag G hG h₁ h₂
  obtain ⟨W₁, hW₁⟩ := C.exists_implements_supported hA hG₁
    (K := ⟨-(5 / 3), 5 / 3, by norm_num⟩) (by norm_num) (ε := 1 / 3) (by norm_num) (by norm_num)
    fun t a b => hfix₁ t (abs_le.2 (by constructor <;> norm_num at a b ⊢ <;> linarith))
  obtain ⟨W₂, hW₂⟩ := C.exists_implements_supported hA hG₂
    (K := ⟨1 / 6, 23 / 6, by norm_num⟩) (by norm_num) (ε := 1 / 6) (by norm_num) (by norm_num)
    fun t a b => by
      have h := hfix₂ (t - 4) (abs_le.2 (by constructor <;> norm_num at a b ⊢ <;> linarith))
      have h' := hG₂.map_add_four (t - 4)
      rw [sub_add_cancel, h] at h'
      linarith
  exact ⟨W₂ * (W₁ * V), Implements.comp (hG₁.comp hF) hG₂ (Implements.comp hF hG₁ hV hW₁) hW₂⟩

variable {C}

/-- **Standard arcs with their reflection.** On a vacuum representation a diffeomorphism `Φ` of
the circle carries the standard form of the upper half to the arc `Φ [-1, 1]`, which then acts from
the left, and to `Φ [1, 3]`, which acts from the right through the reflected map. -/
theorem IsVacuum.exists_unitary_reflected (hC : C.IsVacuum) (hA : A.IsConformal) {Φ : ℝ → ℝ}
    (hΦ : IsCircleDiffeo Φ) :
    ∃ (S : StandardForm (A.alg upperHalf).alg) (U : S.space ≃ₗᵢ[ℂ] C.space),
      (∀ {J : Interval} (hJ : J.hi - J.lo < 4) (f : Interval.Emb upperHalf J),
        (∀ t, (f t : ℝ) = Φ t) → ∀ x v, U (S.rep x v) = C.act J hJ (A.map f x) (U v)) ∧
      ∀ {J : Interval} (hJ : J.hi - J.lo < 4) (f : Interval.Emb upperHalf J),
        (∀ t, (f t : ℝ) = Φ (2 - t)) → ∀ x v,
          U ((S.right x).unop v) = C.act J hJ (A.map f x) (U v) := by
  obtain ⟨S, U, hU, hR⟩ := hC
  obtain ⟨V, hV⟩ := C.exists_implements hA hΦ
  have hVV := Unitary.star_mul_self_of_mem V.2
  refine ⟨S, U.trans (Unitary.linearIsometryEquiv V), fun {J} hJ f hf x v => ?_,
    fun {J} hJ f hf x v => ?_⟩
  · have h := congrArg (fun T : C.space →L[ℂ] C.space =>
      T ((V : C.space →L[ℂ] C.space) (U v))) (hV upperHalf_length hJ f hf x)
    show (V : C.space →L[ℂ] C.space) (U (S.rep x v)) = _
    rw [hU]
    refine Eq.trans ?_ h
    show _ = (V : C.space →L[ℂ] C.space) (C.act upperHalf _ x
      ((star (V : C.space →L[ℂ] C.space) * (V : C.space →L[ℂ] C.space)) (U v)))
    rw [hVV]
    rfl
  · let r : Interval.Emb lowerHalf upperHalf := Interval.Emb.reflect 2
      (by norm_num [upperHalf, lowerHalf]) (by norm_num [upperHalf, lowerHalf])
    have e : ∀ t, (((f.comp r).comp toLowerHalf) t : ℝ) = f t := fun t =>
      congrArg (fun s => (f s : ℝ)) (Subtype.ext (sub_sub_cancel (2 : ℝ) (t : ℝ)))
    have h := congrArg (fun T : C.space →L[ℂ] C.space =>
      T ((V : C.space →L[ℂ] C.space) (U v))) (hV lowerHalf_length hJ (f.comp r)
        (fun t => (hf (r t)).trans (congrArg Φ (sub_sub_cancel (2 : ℝ) (t : ℝ))))
        (A.map toLowerHalf x))
    rw [← A.map_comp, A.map_congr e] at h
    show (V : C.space →L[ℂ] C.space) (U ((S.right x).unop v)) = _
    rw [hR]
    refine Eq.trans ?_ h
    show _ = (V : C.space →L[ℂ] C.space) (C.act lowerHalf _ (A.map toLowerHalf x)
      ((star (V : C.space →L[ℂ] C.space) * (V : C.space →L[ℂ] C.space)) (U v)))
    rw [hVV]
    rfl

end CircleRep

end Net

end ConformalNet
