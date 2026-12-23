/-
Canonical implementers of products of commutators on the circle.
-/
import Canon.Lemmas.ConformalNet.Dual.CircleCentre
import Canon.Lemmas.ConformalNet.Dual.CircleCovariance
import Canon.Lemmas.FieldTheoryResults.ConformalNets.CircleCommutators
import Canon.FieldTheoryResults.ConformalNets.Basic

/-!
# The implementer of a product of commutators

A diffeomorphism of the circle is implemented by a unitary that commutes with the commutant of
the representation. Two such differ by a unitary of the centre, which cancels in a commutator, so
a product of commutators has exactly one implementer, and unitaries over isomorphisms of nets carry
it to that of the other representation.

## Main definitions

* `FieldTheoryResults.ConformalNets.IsInnerImplementer`: implementers commuting with the commutant.
* `FieldTheoryResults.ConformalNets.IsWordImplementer`: the products of their commutators.
* `FieldTheoryResults.ConformalNets.IsCircleIntertwiner`: unitaries over isomorphisms of nets.

## Main results

* `FieldTheoryResults.ConformalNets.exists_isWordImplementer`: existence.
* `FieldTheoryResults.ConformalNets.IsWordImplementer.unique`: uniqueness.
* `FieldTheoryResults.ConformalNets.IsWordImplementer.natural`: naturality.
* `FieldTheoryResults.ConformalNets.isCircleIntertwiner_of_halves`: intertwining the halves is enough.
-/

open Set ConformalNet VonNeumannAlgebra
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

variable {A B : Net} {C : Net.CircleRep A} {C' : Net.CircleRep B}

/-- An operator commutes with every arc. -/
def CommutesWithArcs (C : Net.CircleRep A) (T : C.space →L[ℂ] C.space) : Prop :=
  ∀ J hJ x, Commute T (C.act J hJ x)

/-- An implementer that commutes with what commutes with every arc. -/
def IsInnerImplementer (C : Net.CircleRep A) (V : unitary (C.space →L[ℂ] C.space)) (Φ : ℝ → ℝ) :
    Prop :=
  C.Implements V Φ ∧ ∀ T, CommutesWithArcs C T → Commute T (V : C.space →L[ℂ] C.space)

/-- The products of commutators of inner implementers along a list of pairs. -/
def IsWordImplementer (C : Net.CircleRep A) :
    List ((ℝ → ℝ) × (ℝ → ℝ)) → unitary (C.space →L[ℂ] C.space) → Prop
  | [], U => U = 1
  | p :: l, U => ∃ V W U', IsInnerImplementer C V p.1 ∧ IsInnerImplementer C W p.2 ∧
      IsWordImplementer C l U' ∧ U = V * W * star V * star W * U'

/-- The image of an arc under a diffeomorphism of the circle. -/
theorem exists_imageEmb {Φ : ℝ → ℝ} (hΦ : IsCircleDiffeo Φ) (J : Interval)
    (hJ : J.hi - J.lo < 4) : ∃ (J' : Interval) (_ : J'.hi - J'.lo < 4) (f : Interval.Emb J J'),
      ∀ t, (f t : ℝ) = Φ t :=
  ⟨⟨Φ J.lo, Φ J.hi, hΦ.strictMono J.lt⟩, by
      show Φ J.hi - Φ J.lo < 4
      linarith [hΦ.strictMono (show J.hi < J.lo + 4 by linarith), hΦ.map_add_four J.lo],
    Interval.Emb.ofFun Φ hΦ.contDiff (fun t _ => (hΦ.deriv_pos t).ne')
      fun t ht => ⟨hΦ.strictMono.monotone ht.1, hΦ.strictMono.monotone ht.2⟩, fun _ => rfl⟩

/-- An implementer moves the actions of the arcs. -/
theorem implements_mul {V : unitary (C.space →L[ℂ] C.space)} {Φ : ℝ → ℝ} (h : C.Implements V Φ)
    {J J' : Interval} (hJ : J.hi - J.lo < 4) (hJ' : J'.hi - J'.lo < 4) (f : Interval.Emb J J')
    (hf : ∀ t, (f t : ℝ) = Φ t) (x : (A.alg J).Elements) :
    (V : C.space →L[ℂ] C.space) * C.act J hJ x =
      C.act J' hJ' (A.map f x) * (V : C.space →L[ℂ] C.space) := by
  rw [← h hJ hJ' f hf x, mul_assoc _ (star (V : C.space →L[ℂ] C.space)),
    Unitary.star_mul_self_of_mem V.2, mul_one]

/-- Implementers of the same diffeomorphism differ by a unitary that commutes with every arc. -/
theorem commutesWithArcs_of_implements {V V' : unitary (C.space →L[ℂ] C.space)} {Φ : ℝ → ℝ}
    (hΦ : IsCircleDiffeo Φ) (h : C.Implements V Φ) (h' : C.Implements V' Φ) :
    CommutesWithArcs C ((star V * V' : unitary (C.space →L[ℂ] C.space)) :
      C.space →L[ℂ] C.space) := by
  intro J hJ x
  obtain ⟨J', hJ', f, hf⟩ := exists_imageEmb hΦ J hJ
  have e' := implements_mul h' hJ hJ' f hf x
  have e : star (V : C.space →L[ℂ] C.space) * C.act J' hJ' (A.map f x) =
      C.act J hJ x * star (V : C.space →L[ℂ] C.space) := by
    rw [← h hJ hJ' f hf x, ← mul_assoc, ← mul_assoc, Unitary.star_mul_self_of_mem V.2, one_mul]
  show _ = _
  rw [Submonoid.coe_mul, Unitary.coe_star, mul_assoc, e', ← mul_assoc, e, mul_assoc]

/-- An implementer times a unitary that commutes with every arc implements. -/
theorem implements_mul_commutant {V T : unitary (C.space →L[ℂ] C.space)} {Φ : ℝ → ℝ}
    (h : C.Implements V Φ) (hT : CommutesWithArcs C (T : C.space →L[ℂ] C.space)) :
    C.Implements (V * T) Φ := by
  intro J J' hJ hJ' f hf x
  rw [← h hJ hJ' f hf x, Submonoid.coe_mul, star_mul,
    mul_assoc (V : C.space →L[ℂ] C.space) (T : C.space →L[ℂ] C.space), (hT J hJ x).eq]
  simp only [mul_assoc]
  rw [← mul_assoc (T : C.space →L[ℂ] C.space), Unitary.mul_star_self_of_mem T.2, one_mul]

/-- The inverse is implemented by the adjoint. -/
theorem implements_star {V : unitary (C.space →L[ℂ] C.space)} {Φ Ψ : ℝ → ℝ}
    (hΦ : IsCircleDiffeo Φ) (hinv : ∀ t, Φ (Ψ t) = t) (h : C.Implements V Φ) :
    C.Implements (star V) Ψ := by
  intro J J' hJ hJ' f hf x
  obtain ⟨L, hL, g, hg⟩ := exists_imageEmb hΦ J' hJ'
  have e : C.act L hL (A.map g (A.map f x)) = C.act J hJ x := by
    rw [← A.map_comp]
    exact C.act_incl hJ hL (g.comp f) (fun t => (hg _).trans
      ((congrArg Φ (hf t)).trans (hinv _))) x
  rw [← e, ← h hJ' hL g hg (A.map f x), Unitary.coe_star, star_star]
  simp only [← mul_assoc, Unitary.star_mul_self_of_mem V.2, one_mul]
  simp only [mul_assoc, Unitary.star_mul_self_of_mem V.2, mul_one]

/-- A diffeomorphism fixing a neighbourhood of the complement of an arc is implemented by a
unitary of the arc, as soon as the arc and its complement generate both halves. -/
theorem exists_isInnerImplementer_supported (C : Net.CircleRep A) (hA : A.IsConformal)
    {Φ : ℝ → ℝ} (hΦ : IsCircleDiffeo Φ) {K : Interval} (hK : K.hi - K.lo < 4) {ε : ℝ}
    (hε : 0 < ε) (hεK : ε < K.hi - K.lo)
    (hfix : ∀ t, K.hi - ε ≤ t → t ≤ K.lo + 4 + ε → Φ t = t)
    (hsplit : ∀ T : C.space →L[ℂ] C.space, (∀ x, Commute T (C.act K hK x)) →
      (∀ (L : Interval) (hL : L.hi - L.lo < 4), K.hi ≤ L.lo → L.hi ≤ K.lo + 4 →
        ∀ x, Commute T (C.act L hL x)) → CommutesWithArcs C T) :
    ∃ W, IsInnerImplementer C W Φ := by
  obtain ⟨V, hV⟩ := C.exists_implements_supported hA hΦ hK hε hεK hfix
  have hnear : ∀ x, K.lo ≤ x → x < K.lo + ε ∨ K.hi - ε < x → x ≤ K.hi → Φ x = x := by
    intro x hx h hx'
    rcases h with h | h
    · linarith [hfix (x + 4) (by linarith) (by linarith), hΦ.map_add_four x]
    · exact hfix x h.le (by linarith)
  have hlo : Φ K.lo = K.lo := hnear _ le_rfl (.inl (by linarith)) K.lt.le
  have hhi : Φ K.hi = K.hi := hnear _ K.lt.le (.inr (by linarith)) le_rfl
  let φ : Interval.Emb K K := Interval.Emb.ofFun Φ hΦ.contDiff
    (fun t _ => (hΦ.deriv_pos t).ne')
    fun t ht => ⟨hlo ▸ hΦ.strictMono.monotone ht.1, hhi ▸ hΦ.strictMono.monotone ht.2⟩
  obtain ⟨u, hu, huA⟩ := hA.innerCovariance φ (by
      refine Subset.antisymm (by rintro _ ⟨t, rfl⟩; exact (φ t).2) fun y hy => ?_
      obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc K.lt.le hΦ.contDiff.continuous.continuousOn
        (show y ∈ Icc (Φ K.lo) (Φ K.hi) by rw [hlo, hhi]; exact hy)
      exact ⟨⟨t, ht⟩, rfl⟩)
    ⟨ε, hε, fun x hx => Subtype.ext (hnear x x.2.1 hx x.2.2)⟩
  let W : unitary (C.space →L[ℂ] C.space) := ⟨C.act K hK u, by
    constructor
    · rw [← StarHomClass.map_star, ← _root_.map_mul, hu.1, _root_.map_one]
    · rw [← StarHomClass.map_star, ← _root_.map_mul, hu.2, _root_.map_one]⟩
  have hT : CommutesWithArcs C ((star V * W : unitary (C.space →L[ℂ] C.space)) :
      C.space →L[ℂ] C.space) := by
    refine hsplit _ (fun x => ?_) fun L hL h₁ h₂ x => ?_
    · have e : star (V : C.space →L[ℂ] C.space) * C.act K hK (A.map φ x) =
          C.act K hK x * star (V : C.space →L[ℂ] C.space) := by
        rw [← hV hK hK φ (fun _ => rfl) x, ← mul_assoc, ← mul_assoc,
          Unitary.star_mul_self_of_mem V.2, one_mul]
      have e' : (W : C.space →L[ℂ] C.space) * C.act K hK x =
          C.act K hK (A.map φ x) * (W : C.space →L[ℂ] C.space) := by
        show C.act K hK u * _ = _ * C.act K hK u
        rw [← _root_.map_mul, ← _root_.map_mul, huA, mul_assoc, mul_assoc, hu.1, mul_one]
      show _ = _
      rw [Submonoid.coe_mul, Unitary.coe_star, mul_assoc, e', ← mul_assoc, e, mul_assoc]
    · have hc : Commute (W : C.space →L[ℂ] C.space) (C.act L hL x) :=
        C.act_comm hK hL h₁ h₂ u x
      have e := hV hL hL (Interval.Emb.id L) (fun t => (hfix t (by linarith [t.2.1])
        (by linarith [t.2.2])).symm) x
      rw [A.map_id] at e
      have e' : star (V : C.space →L[ℂ] C.space) * C.act L hL x =
          C.act L hL x * star (V : C.space →L[ℂ] C.space) := by
        conv_lhs => rw [← e, ← mul_assoc, ← mul_assoc, Unitary.star_mul_self_of_mem V.2, one_mul]
      show _ = _
      rw [Submonoid.coe_mul, Unitary.coe_star, mul_assoc, hc.eq, ← mul_assoc, e', mul_assoc]
  refine ⟨W, ?_, fun T hT => hT K hK u⟩
  have h : C.Implements (V * (star V * W)) Φ := implements_mul_commutant hV hT
  rwa [← mul_assoc, Unitary.mul_star_self, one_mul] at h

/-- **Every diffeomorphism has an inner implementer.** -/
theorem exists_isInnerImplementer (C : Net.CircleRep A) (hA : A.IsConformal) {Φ : ℝ → ℝ}
    (hΦ : IsCircleDiffeo Φ) : ∃ V, IsInnerImplementer C V Φ := by
  obtain ⟨η, hη, hfrag⟩ := IsCircleDiffeo.exists_fragments
  refine (hΦ.induction_small (P := fun F => IsCircleDiffeo F ∧ ∃ V, IsInnerImplementer C V F) hη
    ⟨IsCircleDiffeo.refl, 1, C.implements_one, fun T _ => Commute.one_right T⟩
    fun F G hF hG h₁ h₂ hV => ⟨hG.comp hF, ?_⟩).2
  obtain ⟨-, V, hV⟩ := hV
  obtain ⟨G₁, G₂, hG₁, hG₂, rfl, hfix₁, hfix₂⟩ := hfrag G hG h₁ h₂
  obtain ⟨W₁, hW₁⟩ := exists_isInnerImplementer_supported C hA hG₁
    (K := ⟨-(5 / 3), 5 / 3, by norm_num⟩) (by norm_num) (ε := 1 / 3) (by norm_num) (by norm_num)
    (fun t a b => hfix₁ t (abs_le.2 (by constructor <;> norm_num at a b ⊢ <;> linarith)))
    fun T hK hL => by
      refine Net.CircleRep.commute_act_of_upper_lower hA (fun x => ?_) ?_
      · let i : Interval.Emb upperHalf ⟨-(5 / 3), 5 / 3, by norm_num⟩ :=
          Interval.Emb.incl (show -(5 / 3 : ℝ) ≤ -1 by norm_num) (show (1 : ℝ) ≤ 5 / 3 by norm_num)
        rw [← C.act_incl Net.upperHalf_length _ i (fun _ => rfl) x]
        exact hK _
      · refine Net.CircleRep.commute_act_of_halves hA _ _ (m := 5 / 3)
          (show (1 : ℝ) < 5 / 3 by norm_num) (show (5 / 3 : ℝ) < 3 by norm_num)
          (by norm_num [Interval.initial, Net.lowerHalf])
          (by norm_num [Interval.final, Net.lowerHalf])
          (fun x => ?_) fun x => ?_
        · let i : Interval.Emb (Net.lowerHalf.initial (show (1 : ℝ) < 5 / 3 by norm_num))
              ⟨-(5 / 3), 5 / 3, by norm_num⟩ :=
            Interval.Emb.incl (show -(5 / 3 : ℝ) ≤ 1 by norm_num) (le_refl (5 / 3 : ℝ))
          rw [← C.act_incl _ _ i (fun _ => rfl) x]
          exact hK _
        · refine Net.CircleRep.commute_act_of_halves hA _ _ (m := 7 / 3)
            (show (5 / 3 : ℝ) < 7 / 3 by norm_num) (show (7 / 3 : ℝ) < 3 by norm_num)
            (by norm_num [Interval.initial, Interval.final, Net.lowerHalf])
            (by norm_num [Interval.final, Net.lowerHalf]) (hL _ _ le_rfl (by
              show (7 / 3 : ℝ) ≤ -(5 / 3) + 4
              norm_num)) (fun x => ?_) x
          let i : Interval.Emb ((Net.lowerHalf.final (show (5 / 3 : ℝ) < 3 by norm_num)).final
              (show (7 / 3 : ℝ) < 3 by norm_num)) ⟨-(5 / 3), 5 / 3, by norm_num⟩ :=
            Interval.Emb.shift (-4) (show -(5 / 3 : ℝ) ≤ 7 / 3 + -4 by norm_num)
              (show (3 : ℝ) + -4 ≤ 5 / 3 by norm_num)
          rw [← C.act_translate_int _ _ (-1) i
            (fun t => by show (t : ℝ) + -4 = _; push_cast; ring) x]
          exact hK _
  obtain ⟨W₂, hW₂⟩ := exists_isInnerImplementer_supported C hA hG₂
    (K := ⟨1 / 6, 23 / 6, by norm_num⟩) (by norm_num) (ε := 1 / 6) (by norm_num) (by norm_num)
    (fun t a b => by
      have h := hfix₂ (t - 4) (abs_le.2 (by constructor <;> norm_num at a b ⊢ <;> linarith))
      have h' := hG₂.map_add_four (t - 4)
      rw [sub_add_cancel, h] at h'
      linarith)
    fun T hK hL => by
      suffices h : _ ∧ _ from Net.CircleRep.commute_act_of_upper_lower hA h.1 h.2
      refine Net.CircleRep.commute_of_commute_split (C := C) hA (a := 1 / 6) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (T := T) (fun x => ?_) (fun x => ?_)
      · let f : Interval.Emb (⟨-(1 / 6), 1 / 6, by norm_num⟩ : Interval)
            ⟨23 / 6, 25 / 6, by norm_num⟩ := Interval.Emb.shift 4
          (show (23 / 6 : ℝ) ≤ -(1 / 6) + 4 by norm_num) (show (1 / 6 : ℝ) + 4 ≤ 25 / 6 by norm_num)
        rw [← C.act_translate _ (by norm_num) f (fun _ => rfl) x]
        exact hL _ _ le_rfl (show (25 / 6 : ℝ) ≤ 1 / 6 + 4 by norm_num) _
      · let i : Interval.Emb (⟨1 / 6, 4 - 1 / 6, by norm_num⟩ : Interval)
            ⟨1 / 6, 23 / 6, by norm_num⟩ :=
          Interval.Emb.incl (le_refl (1 / 6 : ℝ)) (show (4 - 1 / 6 : ℝ) ≤ 23 / 6 by norm_num)
        rw [← C.act_incl _ _ i (fun _ => rfl) x]
        exact hK _
  exact ⟨W₂ * (W₁ * V), Net.CircleRep.Implements.comp (hG₁.comp hF) hG₂
    (Net.CircleRep.Implements.comp hF hG₁ hV.1 hW₁.1) hW₂.1,
    fun T hT => ((hW₂.2 T hT).mul_right ((hW₁.2 T hT).mul_right (hV.2 T hT)))⟩

/-- An inner implementer times a central unitary is the same in a commutator. -/
theorem IsInnerImplementer.commutator_eq {V V' W W' : unitary (C.space →L[ℂ] C.space)}
    {Φ Ψ : ℝ → ℝ} (hΦ : IsCircleDiffeo Φ) (hΨ : IsCircleDiffeo Ψ)
    (hV : IsInnerImplementer C V Φ) (hV' : IsInnerImplementer C V' Φ)
    (hW : IsInnerImplementer C W Ψ) (hW' : IsInnerImplementer C W' Ψ) :
    V * W * star V * star W = V' * W' * star V' * star W' := by
  set z := star V * V' with hz
  set w := star W * W' with hw
  have zC := commutesWithArcs_of_implements hΦ hV.1 hV'.1
  have wC := commutesWithArcs_of_implements hΨ hW.1 hW'.1
  have hVz : V' = V * z := by rw [hz, ← mul_assoc, Unitary.mul_star_self, one_mul]
  have hWw : W' = W * w := by rw [hw, ← mul_assoc, Unitary.mul_star_self, one_mul]
  have cc : ∀ {a b : unitary (C.space →L[ℂ] C.space)},
      Commute (a : C.space →L[ℂ] C.space) (b : C.space →L[ℂ] C.space) → Commute a b :=
    fun h => Subtype.ext h.eq
  have zV : Commute z V := cc (hV.2 _ zC)
  have zW : Commute z W := cc (hW.2 _ zC)
  have zW' : Commute z W' := cc (hW'.2 _ zC)
  have wV : Commute w V := cc (hV.2 _ wC)
  have wW : Commute w W := cc (hW.2 _ wC)
  have zw : Commute z w := by
    rw [hw]
    refine Commute.mul_right ?_ zW'
    show z * W⁻¹ = W⁻¹ * z
    exact zW.inv_right.eq
  rw [hVz, hWw]
  simp only [star_mul]
  have a : z * (W * w) * star z = W * w := by
    rw [(zW.mul_right zw).eq, mul_assoc, Unitary.mul_star_self, mul_one]
  have b : w * star V = star V * w := wV.inv_right.eq
  symm
  calc V * z * (W * w) * (star z * star V) * (star w * star W)
      = V * (z * (W * w) * star z) * star V * (star w * star W) := by simp only [mul_assoc]
    _ = V * W * (w * star V) * (star w * star W) := by rw [a]; simp only [mul_assoc]
    _ = V * W * star V * (w * star w) * star W := by rw [b]; simp only [mul_assoc]
    _ = V * W * star V * star W := by rw [Unitary.mul_star_self, mul_one]

/-- **A product of commutators has an implementer.** -/
theorem exists_isWordImplementer (C : Net.CircleRep A) (hA : A.IsConformal)
    {l : List ((ℝ → ℝ) × (ℝ → ℝ))} (h : IsCircleWord l) : ∃ U, IsWordImplementer C l U := by
  induction l with
  | nil => exact ⟨1, rfl⟩
  | cons p l ih =>
    obtain ⟨h₁, h₂⟩ := h p List.mem_cons_self
    obtain ⟨V, hV⟩ := exists_isInnerImplementer C hA h₁
    obtain ⟨W, hW⟩ := exists_isInnerImplementer C hA h₂
    obtain ⟨U, hU⟩ := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    exact ⟨_, V, W, U, hV, hW, hU, rfl⟩

/-- The implementer of a product of commutators implements it. -/
theorem IsWordImplementer.implements {l : List ((ℝ → ℝ) × (ℝ → ℝ))} (h : IsCircleWord l)
    {U : unitary (C.space →L[ℂ] C.space)} (hU : IsWordImplementer C l U) :
    C.Implements U (wordFun l) := by
  induction l generalizing U with
  | nil => exact (show U = 1 from hU) ▸ C.implements_one
  | cons p l ih =>
    obtain ⟨V, W, U', hV, hW, hU', rfl⟩ := hU
    obtain ⟨h₁, h₂⟩ := h p List.mem_cons_self
    have hl : IsCircleWord l := fun q hq => h q (List.mem_cons_of_mem _ hq)
    obtain ⟨i₁, -, e₁⟩ := isCircleDiffeo_invFun h₁
    obtain ⟨i₂, -, e₂⟩ := isCircleDiffeo_invFun h₂
    have d₀ := isCircleDiffeo_wordFun hl
    have d₂ := i₂.comp d₀
    have d₁ := i₁.comp d₂
    rw [show V * W * star V * star W * U' = V * (W * (star V * (star W * U'))) by
      simp only [mul_assoc]]
    intro J J' hJ hJ' f hf x
    exact Net.CircleRep.Implements.comp (h₂.comp d₁) h₁
      (Net.CircleRep.Implements.comp d₁ h₂
        (Net.CircleRep.Implements.comp d₂ i₁
          (Net.CircleRep.Implements.comp d₀ i₂ (ih hl hU') (implements_star h₂ e₂ hW.1))
          (implements_star h₁ e₁ hV.1)) hW.1) hV.1 hJ hJ' f hf x

/-- **The implementer of a product of commutators is unique.** -/
theorem IsWordImplementer.unique {l : List ((ℝ → ℝ) × (ℝ → ℝ))} (h : IsCircleWord l)
    {U U₁ : unitary (C.space →L[ℂ] C.space)} (hU : IsWordImplementer C l U)
    (hU₁ : IsWordImplementer C l U₁) : U = U₁ := by
  induction l generalizing U U₁ with
  | nil => exact (show U = 1 from hU).trans (show U₁ = 1 from hU₁).symm
  | cons p l ih =>
    obtain ⟨V, W, U', hV, hW, hU', rfl⟩ := hU
    obtain ⟨V₁, W₁, U₁', hV₁, hW₁, hU₁', rfl⟩ := hU₁
    obtain ⟨h₁, h₂⟩ := h p List.mem_cons_self
    rw [ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) hU' hU₁',
      hV.commutator_eq h₁ h₂ hV₁ hW hW₁]

/-- A unitary over an isomorphism of nets that intertwines the actions of every arc. -/
def IsCircleIntertwiner (σ : NetIso A B) (C : Net.CircleRep A) (C' : Net.CircleRep B)
    (R : C.space ≃ₗᵢ[ℂ] C'.space) : Prop :=
  ∀ J hJ x v, R (C.act J hJ x v) = C'.act J hJ (σ.hom J x) (R v)

/-- Intertwining the two halves is enough. -/
theorem isCircleIntertwiner_of_halves (hA : A.IsConformal) (σ : NetIso A B)
    {R : C.space ≃ₗᵢ[ℂ] C'.space}
    (hu : ∀ x v, R (C.act upperHalf Net.upperHalf_length x v) =
      C'.act upperHalf Net.upperHalf_length (σ.hom _ x) (R v))
    (hl : ∀ x v, R (C.act Net.lowerHalf Net.lowerHalf_length x v) =
      C'.act Net.lowerHalf Net.lowerHalf_length (σ.hom _ x) (R v)) :
    IsCircleIntertwiner σ C C' R := by
  intro J hJ
  refine Net.induction_halves J (P := fun K => ∀ (hK : K.hi - K.lo < 4) x v,
    R (C.act K hK x v) = C'.act K hK (σ.hom K x) (R v)) (fun K j _ _ h₁ h₂ hK x v => ?_)
    (fun K m h₁ h₂ _ _ ih₁ ih₂ hK x v => ?_) hJ
  · rcases Int.even_or_odd j with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · let f : Interval.Emb K upperHalf := Interval.Emb.shift (-(4 * (i : ℝ)))
        (show (-1 : ℝ) ≤ _ by push_cast at h₁; linarith)
        (show _ ≤ (1 : ℝ) by push_cast at h₂; linarith)
      have hf : ∀ t, (f t : ℝ) = (t : ℝ) + 4 * ((-i : ℤ) : ℝ) := fun t => by
        show (t : ℝ) + -(4 * (i : ℝ)) = _
        push_cast; ring
      rw [← C.act_translate_int hK Net.upperHalf_length (-i) f hf x,
        ← C'.act_translate_int hK Net.upperHalf_length (-i) f hf (σ.hom K x), ← σ.natural]
      exact hu _ v
    · let f : Interval.Emb K Net.lowerHalf := Interval.Emb.shift (-(4 * (i : ℝ)))
        (show (1 : ℝ) ≤ _ by push_cast at h₁; linarith)
        (show _ ≤ (3 : ℝ) by push_cast at h₂; linarith)
      have hf : ∀ t, (f t : ℝ) = (t : ℝ) + 4 * ((-i : ℤ) : ℝ) := fun t => by
        show (t : ℝ) + -(4 * (i : ℝ)) = _
        push_cast; ring
      rw [← C.act_translate_int hK Net.lowerHalf_length (-i) f hf x,
        ← C'.act_translate_int hK Net.lowerHalf_length (-i) f hf (σ.hom K x), ← σ.natural]
      exact hl _ v
  · let i₁ : Interval.Emb (K.initial h₁) K := Interval.Emb.incl (le_refl K.lo) h₂.le
    let i₂ : Interval.Emb (K.final h₂) K := Interval.Emb.incl h₁.le (le_refl K.hi)
    have hK₁ : (K.initial h₁).hi - (K.initial h₁).lo < 4 := by show m - K.lo < 4; linarith
    have hK₂ : (K.final h₂).hi - (K.final h₂).lo < 4 := by show K.hi - m < 4; linarith
    let T : C.space →L[ℂ] C'.space := R.toContinuousLinearEquiv.toContinuousLinearMap
    have p₁ : ∀ y, T ∘L C.act K hK (A.map i₁ y) =
        C'.act K hK (σ.hom K (A.map i₁ y)) ∘L T := fun y => by
      rw [C.act_incl hK₁ hK i₁ (fun _ => rfl), σ.natural,
        C'.act_incl hK₁ hK i₁ (fun _ => rfl)]
      exact ContinuousLinearMap.ext (ih₁ hK₁ y)
    have p₂ : ∀ y, T ∘L C.act K hK (A.map i₂ y) =
        C'.act K hK (σ.hom K (A.map i₂ y)) ∘L T := fun y => by
      rw [C.act_incl hK₂ hK i₂ (fun _ => rfl), σ.natural,
        C'.act_incl hK₂ hK i₂ (fun _ => rfl)]
      exact ContinuousLinearMap.ext (ih₂ hK₂ y)
    refine DFunLike.congr_fun (IsNormalMap.comp_eq_comp_of_generators (hA.le_generated i₁ i₂ ?_)
      (C.act K hK) ((C'.act K hK).comp (σ.hom K).toStarAlgHom) (C.act_normal K hK)
      ((C'.act_normal K hK).comp (σ.hom K)) T ?_ x) v
    · rw [Net.range_eq_Icc_of_forall_eq _ (fun _ => rfl),
        Net.range_eq_Icc_of_forall_eq _ (fun _ => rfl)]
      exact Icc_union_Icc_eq_Icc h₁.le h₂.le
    · rintro _ (⟨y, rfl⟩ | ⟨y, rfl⟩)
      · exact ⟨A.map i₁ y, rfl, p₁ y, A.map_star i₁ y ▸ p₁ (star y)⟩
      · exact ⟨A.map i₂ y, rfl, p₂ y, A.map_star i₂ y ▸ p₂ (star y)⟩

/-- A unitary of the operators carried along a unitary of the spaces. -/
def transportUnitary (R : C.space ≃ₗᵢ[ℂ] C'.space) (V : unitary (C.space →L[ℂ] C.space)) :
    unitary (C'.space →L[ℂ] C'.space) :=
  ⟨R.conjStarAlgEquiv (V : C.space →L[ℂ] C.space),
    by rw [← map_star, ← map_mul, Unitary.star_mul_self_of_mem V.2, map_one],
    by rw [← map_star, ← map_mul, Unitary.mul_star_self_of_mem V.2, map_one]⟩

/-- An intertwiner carries inner implementers to inner implementers. -/
theorem IsInnerImplementer.transport {σ : NetIso A B} {R : C.space ≃ₗᵢ[ℂ] C'.space}
    (hR : IsCircleIntertwiner σ C C' R) {V : unitary (C.space →L[ℂ] C.space)} {Φ : ℝ → ℝ}
    (hV : IsInnerImplementer C V Φ) :
    IsInnerImplementer C' (transportUnitary R V) Φ := by
  let e := R.conjStarAlgEquiv
  have hact : ∀ J hJ x, e (C.act J hJ x) = C'.act J hJ (σ.hom J x) := fun J hJ x => by
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨w, rfl⟩ := R.surjective v
    show R (C.act J hJ x (R.symm (R w))) = _
    rw [R.symm_apply_apply]
    exact hR J hJ x w
  refine ⟨fun {J J'} hJ hJ' f hf y => ?_, fun T hT => ?_⟩
  · obtain ⟨x, rfl⟩ := (σ.bijective J).2 y
    show e V * C'.act J hJ (σ.hom J x) * star (e V) = C'.act J' hJ' (B.map f (σ.hom J x))
    rw [← σ.natural f x, ← hact, ← hact, ← map_star, ← map_mul, ← map_mul, hV.1 hJ hJ' f hf x]
  · have h := hV.2 (e.symm T) fun J hJ x => e.injective (by
      have h := (hT J hJ (σ.hom J x)).eq
      rw [map_mul, map_mul]
      show e (e.symm T) * e _ = e _ * e (e.symm T)
      rw [e.apply_symm_apply, hact]
      exact h)
    have h' := h.map e
    rwa [e.apply_symm_apply] at h'

/-- **The implementer of a product of commutators is natural.** -/
theorem IsWordImplementer.natural {σ : NetIso A B} {R : C.space ≃ₗᵢ[ℂ] C'.space}
    (hR : IsCircleIntertwiner σ C C' R) {l : List ((ℝ → ℝ) × (ℝ → ℝ))} (h : IsCircleWord l)
    {U : unitary (C.space →L[ℂ] C.space)} {U' : unitary (C'.space →L[ℂ] C'.space)}
    (hU : IsWordImplementer C l U) (hU' : IsWordImplementer C' l U') (v : C.space) :
    R ((U : C.space →L[ℂ] C.space) v) = (U' : C'.space →L[ℂ] C'.space) (R v) := by
  let m := transportUnitary R
  have hm : ∀ {l} {U}, IsWordImplementer C l U → IsWordImplementer C' l (m U) := by
    intro l
    induction l with
    | nil =>
      exact fun {U} hU => (congrArg m (show U = 1 from hU)).trans
        (Subtype.ext (map_one R.conjStarAlgEquiv))
    | cons p l ih =>
      rintro U ⟨V, W, U', hV, hW, hU', rfl⟩
      exact ⟨_, _, _, hV.transport hR, hW.transport hR, ih hU', Subtype.ext (by
        simp only [m, transportUnitary, Submonoid.coe_mul, Unitary.coe_star, map_mul, map_star])⟩
  rw [← (hm hU).unique h hU']
  show _ = R ((U : C.space →L[ℂ] C.space) (R.symm (R v)))
  rw [R.symm_apply_apply]

end FieldTheoryResults.ConformalNets
