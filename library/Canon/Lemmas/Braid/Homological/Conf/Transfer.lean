import Canon.Lemmas.Braid.Homological.Conf.Branch
import Canon.Lemmas.Braid.Homological.Conf.SlotRelations
import Canon.Lemmas.Braid.Homological.Config.TwistLogs
import Canon.Lemmas.Topology.ChordRescaling

/-!
# Changing the marked points of configurations

A homeomorphism `φ` of the disc that carries the marked points `P` onto `Q` acts on the
configurations.  A family of injective maps into the plane from the inclusion to `φ` lifts this
action to the covers by logarithms: the lift adds to each logarithm its change along the family.
It commutes with the covering transformations, exchanges the lifts of a homeomorphism and of its
conjugate.

When `φ` keeps the horizontal order and the vertical order on vertical lines, as the rescaling of
chords does, the straight family serves, and the branch `lowerLog` of the logarithm of every
difference is carried to itself.

## Main definitions and results

* `Braid.Config.spaceHomeo`: the action on configurations.
* `Braid.Config.exists_transfer`: the lift to the covers.
* `Braid.Config.exists_transfer_eq`, `Braid.Config.transfer_eq_deck`: the lift with a given value
  at one point; any other lift is a translate.
* `Braid.Config.transfer_lift`: it exchanges a lift and the lift of the conjugate.
* `Braid.Config.KeepsVerticalOrder`, `Braid.Config.keepsVerticalOrder_chordHomeomorph`,
  `Braid.Config.lowerLog_add_logChange_lineFamily`: the straight family.
-/

open CategoryTheory Set Metric Function AlgebraicTopology UnorderedConfigurationSpace

open scoped Real

namespace LogCover

variable {C C' : Type*} [TopologicalSpace C] [TopologicalSpace C'] {ι : Type*} [Finite ι]
  {g : ι → C → ℂ} {g' : ι → C' → ℂ}

/-- A function on the base is continuous when its pull back to the cover is. -/
theorem continuous_of_comp_proj {Y : Type*} [TopologicalSpace Y] (hg : ∀ i, Continuous (g i))
    (hg0 : ∀ i c, g i c ≠ 0) {f : C → Y} (hf : Continuous fun x : Total g => f (proj x)) :
    Continuous f :=
  (((isCoveringMap_proj hg hg0).isQuotientMap fun c =>
    ⟨⟨(c, fun i => Complex.log (g i c)), fun i => Complex.exp_log (hg0 i c)⟩,
        rfl⟩).continuous_iff).2
      hf

/-- **Homeomorphisms lift between two covers.**  If each `g i` is homotopic to `g' i ∘ φ` through
functions without zeros, `φ` lifts to a homeomorphism of the covers that commutes with the
translations and adds to each logarithm its change along the homotopy. -/
theorem exists_homeomorph_of_homotopy (hg : ∀ i, Continuous (g i)) (φ : C ≃ₜ C')
    {G : ι → unitInterval × C → ℂ} (hG : ∀ i, Continuous (G i)) (hG0 : ∀ i q, G i q ≠ 0)
    (hzero : ∀ i c, G i (0, c) = g i c) (hone : ∀ i c, G i (1, c) = g' i (φ c)) :
    ∃ E : Total g ≃ₜ Total g', (∀ x, proj (E x) = φ (proj x)) ∧
      (∀ a x, E (deck a x) = deck a (E x)) ∧
      ∀ x i, log (E x) i = log x i + Complex.logChange (fun s => G i (s, proj x)) := by
  obtain ⟨U, hU, hUexp, hU0, -⟩ := exists_log_continuation hG hG0 hzero
  let d : ι → C → ℂ := fun i c => Complex.logChange fun s => G i (s, c)
  have hd : ∀ i, Continuous (d i) := fun i => by
    refine continuous_of_comp_proj hg (fun i c => hzero i c ▸ hG0 i (0, c)) ?_
    have e : (fun x : Total g => d i (proj x)) = fun x => U i (1, x) - log x i := by
      funext x
      show Complex.logChange _ = _
      rw [Complex.logChange_eq (ℓ := fun s => U i (s, x))
        ((hU i).comp (continuous_id.prodMk continuous_const)) fun s => hUexp i s x, hU0]
    rw [e]
    exact ((hU i).comp (continuous_const.prodMk continuous_id)).sub (continuous_log i)
  have hexp : ∀ i c, Complex.exp (d i c) = g' i (φ c) / g i c := fun i c => by
    show Complex.exp (Complex.logChange _) = _
    rw [Complex.exp_logChange (γ := fun s => G i (s, c))
      ((hG i).comp (continuous_id.prodMk continuous_const)) fun s => hG0 i _, hone, hzero]
  have hg0 : ∀ i c, g i c ≠ 0 := fun i c => hzero i c ▸ hG0 i (0, c)
  refine ⟨{ toFun := fun x => ⟨(φ (proj x), fun i => log x i + d i (proj x)), fun i => by
              show Complex.exp (log x i + d i (proj x)) = g' i (φ (proj x))
              rw [Complex.exp_add, exp_log, hexp, mul_div_cancel₀ _ (hg0 i _)]⟩
            invFun := fun y => ⟨(φ.symm (proj y), fun i => log y i - d i (φ.symm (proj y))),
              fun i => by
              show Complex.exp (log y i - d i (φ.symm (proj y))) = g i (φ.symm (proj y))
              have h := hexp i (φ.symm (proj y))
              rw [φ.apply_symm_apply] at h
              have h' : g' i (proj y) ≠ 0 := fun e => by
                rw [e, zero_div] at h
                exact Complex.exp_ne_zero _ h
              rw [Complex.exp_sub, exp_log, h, div_div_cancel₀ h']⟩
            left_inv := fun x => ext (φ.symm_apply_apply _) fun i => ?_
            right_inv := fun y => ext (φ.apply_symm_apply _) fun i => ?_
            continuous_toFun := continuous_of_components (φ.continuous.comp continuous_proj)
              fun i => (continuous_log i).add ((hd i).comp continuous_proj)
            continuous_invFun := continuous_of_components (φ.symm.continuous.comp continuous_proj)
              fun i => (continuous_log i).sub
                ((hd i).comp (φ.symm.continuous.comp continuous_proj)) },
    fun x => rfl, fun a x => ext rfl fun i => ?_, fun x i => rfl⟩
  · show log x i + d i (proj x) - d i (φ.symm (φ (proj x))) = log x i
    rw [φ.symm_apply_apply]
    ring
  · show log y i - d i (φ.symm (proj y)) + d i (φ.symm (proj y)) = log y i
    ring
  · show log (deck a x) i + d i (proj x) = log x i + d i (proj x) + _
    rw [log_deck]
    ring

end LogCover

namespace Braid

open LKCover

/-- On a segment that does not cross the vertical axis, or lies on it on one side of the origin,
the change of the logarithm is that of `lowerLog`. -/
theorem logChange_segment {d d' : ℂ}
    (h : 0 < d.re * d'.re ∨ (d.re = 0 ∧ d'.re = 0 ∧ 0 < d.im * d'.im)) :
    Complex.logChange (fun s : unitInterval =>
        ((1 - (s : ℝ) : ℝ) : ℂ) * d + ((s : ℝ) : ℂ) * d') = lowerLog d' - lowerLog d := by
  rcases h with h | ⟨h1, h2, h⟩
  · have hre : ∀ s : unitInterval,
        (((1 - (s : ℝ) : ℝ) : ℂ) * d + ((s : ℝ) : ℂ) * d').re ≠ 0 := fun s e => by
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero] at e
      have e2 := congrArg (· * d.re) e
      simp only [add_mul, zero_mul] at e2
      rcases eq_or_lt_of_le s.2.2 with h' | h'
      · rw [h'] at e2
        linarith
      · nlinarith [mul_pos (sub_pos.2 h') (mul_self_pos.2 (left_ne_zero_of_mul h.ne')),
          mul_nonneg s.2.1 h.le]
    rw [Complex.logChange_eq (ℓ := fun s : unitInterval =>
        lowerLog (((1 - (s : ℝ) : ℝ) : ℂ) * d + ((s : ℝ) : ℂ) * d'))
      (continuous_lowerLog_comp (by fun_prop) fun s hh => hre s hh.1)
      fun s => exp_lowerLog fun e => hre s (by rw [e]; rfl)]
    simp
  · have hd : d ≠ 0 := fun e => by simp [e] at h
    obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 < r ∧ d' = d * r := by
      refine ⟨d'.im / d.im, ?_, Complex.ext (by simp [h1, h2]) ?_⟩
      · rw [show d'.im / d.im = d.im * d'.im / (d.im * d.im) by
          field_simp [left_ne_zero_of_mul h.ne']]
        exact div_pos h (mul_self_pos.2 (left_ne_zero_of_mul h.ne'))
      · simp [mul_div_cancel₀ _ (left_ne_zero_of_mul h.ne')]
    have hc : ∀ s : unitInterval, 0 < 1 - (s : ℝ) + (s : ℝ) * r := fun s => by
      rcases eq_or_lt_of_le s.2.2 with h' | h'
      · rw [h']; linarith
      · nlinarith [s.2.1, mul_nonneg s.2.1 hr.le]
    rw [Complex.logChange_eq (ℓ := fun s : unitInterval =>
        lowerLog d + ((Real.log (1 - (s : ℝ) + (s : ℝ) * r) : ℝ) : ℂ))
      (continuous_const.add (Complex.continuous_ofReal.comp
        ((by fun_prop : Continuous fun s : unitInterval => 1 - (s : ℝ) + (s : ℝ) * r).log
          fun s => (hc s).ne')))
      fun s => ?_]
    · have e : lowerLog (d * r) = lowerLog d + Real.log r := by
        rw [lowerLog, lowerLog, ← mul_assoc, mul_comm (Complex.I * d), Complex.log_ofReal_mul hr
          (mul_ne_zero Complex.I_ne_zero hd)]
        ring
      rw [e]
      simp
    · rw [Complex.exp_add, exp_lowerLog hd, ← Complex.ofReal_exp, Real.exp_log (hc s)]
      push_cast
      ring

namespace Config

variable {P Q : Finset (ball (0 : ℂ) 1)} {n : ℕ}
  {φ : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1}
  {hφ : ∀ z : closedBall (0 : ℂ) 1, (φ z : ℂ) ∈ punctures Q ↔ (z : ℂ) ∈ punctures P}
  {J : unitInterval → closedBall (0 : ℂ) 1 → ℂ}

/-! ### The action on configurations -/

/-- A homeomorphism of the disc that carries `P` onto `Q`, on the unmarked points. -/
noncomputable def pointHomeo
    (hφ : ∀ z : closedBall (0 : ℂ) 1, (φ z : ℂ) ∈ punctures Q ↔ (z : ℂ) ∈ punctures P) :
    UnmarkedPoint P ≃ₜ UnmarkedPoint Q :=
  φ.subtype fun z => (hφ z).not.symm

/-- Its action on configurations. -/
noncomputable def spaceHomeo
    (hφ : ∀ z : closedBall (0 : ℂ) 1, (φ z : ℂ) ∈ punctures Q ↔ (z : ℂ) ∈ punctures P) (n : ℕ) :
    Space P n ≃ₜ Space Q n where
  toFun := map (pointHomeo hφ) (pointHomeo hφ).injective
  invFun := map (pointHomeo hφ).symm (pointHomeo hφ).symm.injective
  left_inv c := by
    obtain ⟨w, rfl⟩ := mk_surjective c
    exact congrArg mk (Subtype.ext (funext fun i => (pointHomeo hφ).symm_apply_apply (w.1 i)))
  right_inv c := by
    obtain ⟨w, rfl⟩ := mk_surjective c
    exact congrArg mk (Subtype.ext (funext fun i => (pointHomeo hφ).apply_symm_apply (w.1 i)))
  continuous_toFun := continuous_map (pointHomeo hφ).continuous _
  continuous_invFun := continuous_map (pointHomeo hφ).symm.continuous _

/-- The image of the configuration of a tuple. -/
theorem spaceHomeo_mk (w : Tuples P n) :
    spaceHomeo hφ n (mk w) =
      mk ⟨pointHomeo hφ ∘ w.1, (pointHomeo hφ).injective.comp w.2⟩ :=
  rfl

include hφ in
/-- A sum over the images of the marked points is a sum over their targets. -/
theorem sum_marked (f : closedBall (0 : ℂ) 1 → ℂ) :
    ∑ p ∈ P, f (φ ⟨p, ball_subset_closedBall p.2⟩) =
      ∑ q ∈ Q, f ⟨q, ball_subset_closedBall q.2⟩ := by
  have hm : ∀ p ∈ P, ∃ q ∈ Q, (φ ⟨(p : ℂ), ball_subset_closedBall p.2⟩ : ℂ) = (q : ℂ) :=
    fun p hp => by
      obtain ⟨q, hq, e⟩ := (hφ ⟨(p : ℂ), ball_subset_closedBall p.2⟩).2 ⟨p, hp, rfl⟩
      exact ⟨q, hq, e.symm⟩
  choose k hk hke using hm
  refine Finset.sum_bij k hk (fun p hp p' hp' e => ?_) (fun q hq => ?_) fun p hp =>
    congrArg f (Subtype.ext (hke p hp))
  · have e' := (hke p hp).trans ((congrArg Subtype.val e).trans (hke p' hp').symm)
    have h2 := congrArg (fun z : closedBall (0 : ℂ) 1 => (z : ℂ))
      (φ.injective (Subtype.ext e'))
    exact Subtype.ext h2
  · obtain ⟨p, hp, e⟩ := (hφ (φ.symm ⟨(q : ℂ), ball_subset_closedBall q.2⟩)).1
      (by rw [Homeomorph.apply_symm_apply]; exact ⟨q, hq, rfl⟩)
    refine ⟨p, hp, Subtype.ext ?_⟩
    rw [← hke p hp, show (⟨(p : ℂ), ball_subset_closedBall p.2⟩ : closedBall (0 : ℂ) 1) =
      φ.symm ⟨(q : ℂ), ball_subset_closedBall q.2⟩ from Subtype.ext e,
      Homeomorph.apply_symm_apply]

/-- The functions moved by `φ` are the functions at the image configuration. -/
theorem moved_eq_spaceHomeo {I : closedBall (0 : ℂ) 1 → ℂ} (hI : ∀ z, I z = φ z)
    (c : Space P n) :
    movedProd I c = punctureProd (spaceHomeo hφ n c) ∧
      movedSep I c = sepSq (spaceHomeo hφ n c) := by
  obtain ⟨w, rfl⟩ := mk_surjective c
  obtain rfl : I = fun z => (φ z : ℂ) := funext hI
  refine ⟨?_, rfl⟩
  show (∏ i, ∏ p ∈ P, ((φ (w.1 i).1 : ℂ) - (φ ⟨(p : ℂ), ball_subset_closedBall p.2⟩ : ℂ))) =
    ∏ i, ∏ p ∈ Q, ((φ (w.1 i).1 : ℂ) - (p : ℂ))
  refine Finset.prod_congr rfl fun i _ => ?_
  have hne : ∀ q ∈ Q, (φ (w.1 i).1 : ℂ) - (q : ℂ) ≠ 0 := fun q hq => sub_ne_zero.2 fun e =>
    (w.1 i).2 ((hφ _).1 ⟨q, hq, e.symm⟩)
  have hne' : ∀ p ∈ P,
      (φ (w.1 i).1 : ℂ) - (φ ⟨(p : ℂ), ball_subset_closedBall p.2⟩ : ℂ) ≠ 0 := fun p hp =>
    sub_ne_zero.2 fun e => (w.1 i).2
      ⟨p, hp, (congrArg Subtype.val (φ.injective (Subtype.ext e))).symm⟩
  rw [← Finset.prod_congr rfl fun p hp => Complex.exp_log (hne' p hp), ← Complex.exp_sum,
    sum_marked (hφ := hφ) fun z => Complex.log ((φ (w.1 i).1 : ℂ) - (z : ℂ)), Complex.exp_sum]
  exact Finset.prod_congr rfl fun q hq => Complex.exp_log (hne q hq)

/-! ### The lift to the covers -/

/-- **The lift of a change of marked points.**  A family of injective maps of the disc from the
inclusion to `φ` gives a homeomorphism of the covers above the action of `φ` that commutes with
the covering transformations and adds to each logarithm its change along the family. -/
theorem exists_transfer
    (hφ : ∀ z : closedBall (0 : ℂ) 1, (φ z : ℂ) ∈ punctures Q ↔ (z : ℂ) ∈ punctures P) (n : ℕ)
    (hJc : Continuous fun q : unitInterval × closedBall (0 : ℂ) 1 => J q.1 q.2)
    (hinj : ∀ s, Injective (J s)) (h0 : ∀ z, J 0 z = z) (h1 : ∀ z, J 1 z = φ z) :
    ∃ E : LogCover.Total (funs (P := P) (n := n)) ≃ₜ LogCover.Total (funs (P := Q) (n := n)),
      (∀ x, LogCover.proj (E x) = spaceHomeo hφ n (LogCover.proj x)) ∧
        (∀ a x, E (LogCover.deck a x) = LogCover.deck a (E x)) ∧
        ∀ x, LogCover.log (E x) 0 = LogCover.log x 0 +
            Complex.logChange (fun s => movedProd (J s) (LogCover.proj x)) ∧
          LogCover.log (E x) 1 = LogCover.log x 1 +
            Complex.logChange (fun s => movedSep (J s) (LogCover.proj x)) := by
  let G : Fin 2 → unitInterval × Space P n → ℂ :=
    ![fun q => movedProd (J q.1) q.2, fun q => movedSep (J q.1) q.2]
  have hc := continuous_moved (P := P) (n := n) (J := J) hJc
  have hJ0 : J 0 = Subtype.val := funext h0
  obtain ⟨E, hp, hd, hl⟩ := LogCover.exists_homeomorph_of_homotopy (g' := funs (P := Q) (n := n))
    continuous_funs (spaceHomeo hφ n) (G := G)
    (fun i => by fin_cases i; exacts [hc.1, hc.2])
    (fun i q => by
      fin_cases i
      exacts [movedProd_ne_zero (hinj q.1) q.2, movedSep_ne_zero (hinj q.1) q.2])
    (fun i c => by
      fin_cases i
      exacts [congrArg (fun j => movedProd j c) hJ0, congrArg (fun j => movedSep j c) hJ0])
    (fun i c => by
      fin_cases i
      exacts [(moved_eq_spaceHomeo h1 c).1, (moved_eq_spaceHomeo h1 c).2])
  exact ⟨E, hp, hd, fun x => ⟨hl x 0, hl x 1⟩⟩

/-- **Two lifts differ by a translation.**  A continuous map of the covers above the action of `φ`
that commutes with the covering transformations is the lift `E` followed by a translation. -/
theorem transfer_eq_deck
    (E : LogCover.Total (funs (P := P) (n := n)) ≃ₜ LogCover.Total (funs (P := Q) (n := n)))
    (hp : ∀ x, LogCover.proj (E x) = spaceHomeo hφ n (LogCover.proj x))
    (hd : ∀ a x, E (LogCover.deck a x) = LogCover.deck a (E x))
    {Φ : LogCover.Total (funs (P := P) (n := n)) → LogCover.Total (funs (P := Q) (n := n))}
    (hΦ : Continuous Φ) (hΦp : ∀ x, LogCover.proj (Φ x) = spaceHomeo hφ n (LogCover.proj x))
    (hΦd : ∀ a x, Φ (LogCover.deck a x) = LogCover.deck a (Φ x))
    (x₀ : LogCover.Total (funs (P := P) (n := n))) :
    ∃ k : Fin 2 → ℤ, ∀ x, Φ x = LogCover.deck k (E x) := by
  obtain ⟨k, hk⟩ := LogCover.exists_deck_eq (x := E x₀) (y := Φ x₀) (by rw [hp, hΦp])
  refine ⟨k, fun x => ?_⟩
  have h := congrFun (lift_unique (hΦ.comp E.symm.continuous) (LogCover.continuous_deck k)
    (x₀ := E x₀) (fun y => ?_) (fun a y => ?_) (fun a y => ?_) ?_) (E x)
  · rw [← h]
    exact congrArg Φ (E.symm_apply_apply x).symm
  · show LogCover.proj (Φ (E.symm y)) = LogCover.proj (LogCover.deck k y)
    rw [hΦp, LogCover.proj_deck, ← hp, E.apply_symm_apply]
  · show Φ (E.symm (LogCover.deck a y)) = LogCover.deck a (Φ (E.symm y))
    rw [← hΦd]
    exact congrArg Φ (E.injective (by rw [E.apply_symm_apply, hd, E.apply_symm_apply]))
  · rw [← LogCover.deck_add, ← LogCover.deck_add, add_comm]
  · show Φ (E.symm (E x₀)) = LogCover.deck k (E x₀)
    rw [E.symm_apply_apply, hk]

/-- **The lift with a given value at one point.**  For `y₀` above the image of the projection of
`x₀`, a homeomorphism of the covers above the action of `φ` commutes with the covering
transformations and carries `x₀` to `y₀`; up to a translation it adds the changes of the
logarithms along the family. -/
theorem exists_transfer_eq
    (hφ : ∀ z : closedBall (0 : ℂ) 1, (φ z : ℂ) ∈ punctures Q ↔ (z : ℂ) ∈ punctures P)
    (hJc : Continuous fun q : unitInterval × closedBall (0 : ℂ) 1 => J q.1 q.2)
    (hinj : ∀ s, Injective (J s)) (h0 : ∀ z, J 0 z = z) (h1 : ∀ z, J 1 z = φ z)
    {x₀ : LogCover.Total (funs (P := P) (n := n))} {y₀ : LogCover.Total (funs (P := Q) (n := n))}
    (hy : LogCover.proj y₀ = spaceHomeo hφ n (LogCover.proj x₀)) :
    ∃ Φ : LogCover.Total (funs (P := P) (n := n)) ≃ₜ LogCover.Total (funs (P := Q) (n := n)),
      (∀ x, LogCover.proj (Φ x) = spaceHomeo hφ n (LogCover.proj x)) ∧
        (∀ a x, Φ (LogCover.deck a x) = LogCover.deck a (Φ x)) ∧ Φ x₀ = y₀ ∧
        ∃ k : Fin 2 → ℤ, ∀ x, LogCover.log (Φ x) 0 = LogCover.log x 0 +
              Complex.logChange (fun s => movedProd (J s) (LogCover.proj x)) +
              k 0 * (2 * π * Complex.I) ∧
            LogCover.log (Φ x) 1 = LogCover.log x 1 +
              Complex.logChange (fun s => movedSep (J s) (LogCover.proj x)) +
              k 1 * (2 * π * Complex.I) := by
  obtain ⟨E, hp, hd, hl⟩ := exists_transfer hφ n hJc hinj h0 h1
  obtain ⟨k, hk⟩ := LogCover.exists_deck_eq (x := E x₀) (y := y₀) (by rw [hp, hy])
  let T : LogCover.Total (funs (P := Q) (n := n)) ≃ₜ LogCover.Total (funs (P := Q) (n := n)) :=
    { toFun := LogCover.deck k
      invFun := LogCover.deck (-k)
      left_inv := fun y => by rw [← LogCover.deck_add, neg_add_cancel, LogCover.deck_zero]
      right_inv := fun y => by rw [← LogCover.deck_add, add_neg_cancel, LogCover.deck_zero]
      continuous_toFun := LogCover.continuous_deck k
      continuous_invFun := LogCover.continuous_deck (-k) }
  refine ⟨E.trans T, fun x => hp x, fun a x => ?_, hk, k, fun x => ?_⟩
  · show LogCover.deck k (E _) = LogCover.deck a (LogCover.deck k (E x))
    rw [hd, ← LogCover.deck_add, ← LogCover.deck_add, add_comm]
  · obtain ⟨e0, e1⟩ := hl x
    exact ⟨congrArg (· + _) e0, congrArg (· + _) e1⟩

/-- **Lifts and conjugates.**  The change of marked points exchanges the lift of `h` that fixes
`x₀` and the lift of the conjugate `h'` that fixes the image of `x₀`. -/
theorem transfer_lift
    (E : LogCover.Total (funs (P := P) (n := n)) ≃ₜ LogCover.Total (funs (P := Q) (n := n)))
    (hp : ∀ x, LogCover.proj (E x) = spaceHomeo hφ n (LogCover.proj x))
    (hd : ∀ a x, E (LogCover.deck a x) = LogCover.deck a (E x))
    {h : discHomeoGroup P} {h' : discHomeoGroup Q} (hh' : ∀ z, h'.1 (φ z) = φ (h.1 z))
    {F : LogCover.Total (funs (P := P) (n := n)) → LogCover.Total (funs (P := P) (n := n))}
    (hF : Continuous F) (hFp : ∀ x, LogCover.proj (F x) = mapFun h (LogCover.proj x))
    (hFd : ∀ a x, F (LogCover.deck a x) = LogCover.deck a (F x))
    {F' : LogCover.Total (funs (P := Q) (n := n)) → LogCover.Total (funs (P := Q) (n := n))}
    (hF' : Continuous F') (hFp' : ∀ x, LogCover.proj (F' x) = mapFun h' (LogCover.proj x))
    (hFd' : ∀ a x, F' (LogCover.deck a x) = LogCover.deck a (F' x))
    {x₀ : LogCover.Total (funs (P := P) (n := n))} (hx : F x₀ = x₀) (hx' : F' (E x₀) = E x₀)
    (x : LogCover.Total (funs (P := P) (n := n))) : E (F x) = F' (E x) := by
  have hd' : ∀ a y, E.symm (LogCover.deck a y) = LogCover.deck a (E.symm y) := fun a y =>
    E.injective (by rw [E.apply_symm_apply, hd, E.apply_symm_apply])
  have heq : (fun y => E (F (E.symm y))) = F' := by
    refine lift_unique (E.continuous.comp (hF.comp E.symm.continuous)) hF' (fun y => ?_)
      (fun a y => ?_) hFd' (x₀ := E x₀) ?_
    · show LogCover.proj (E (F (E.symm y))) = _
      obtain ⟨z, rfl⟩ := E.surjective y
      rw [hp, hFp, hFp', hp, E.symm_apply_apply]
      obtain ⟨w, hw⟩ := mk_surjective (LogCover.proj z)
      rw [← hw]
      exact congrArg mk (Subtype.ext (funext fun i => Subtype.ext (hh' (w.1 i).1).symm))
    · show E (F (E.symm (LogCover.deck a y))) = _
      rw [hd', hFd, hd]
    · show E (F (E.symm (E x₀))) = F' (E x₀)
      rw [E.symm_apply_apply, hx, hx']
  rw [← congrFun heq (E x), E.symm_apply_apply]

/-! ### The straight family -/

/-- `φ` keeps the horizontal order of two points and their order on a vertical line. -/
def KeepsVerticalOrder (φ : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1) : Prop :=
  ∀ z w : closedBall (0 : ℂ) 1, z ≠ w →
    0 < ((z : ℂ) - w).re * ((φ z : ℂ) - φ w).re ∨
      (((z : ℂ) - w).re = 0 ∧ ((φ z : ℂ) - φ w).re = 0 ∧
        0 < ((z : ℂ) - w).im * ((φ z : ℂ) - φ w).im)

/-- The straight family from the inclusion to `φ`. -/
noncomputable def lineFamily (φ : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1)
    (s : unitInterval) (z : closedBall (0 : ℂ) 1) : ℂ :=
  ((1 - (s : ℝ) : ℝ) : ℂ) * z + ((s : ℝ) : ℂ) * φ z

/-- It is continuous. -/
theorem continuous_lineFamily :
    Continuous fun q : unitInterval × closedBall (0 : ℂ) 1 => lineFamily φ q.1 q.2 := by
  unfold lineFamily
  fun_prop

/-- It starts at the inclusion. -/
theorem lineFamily_zero (z : closedBall (0 : ℂ) 1) : lineFamily φ 0 z = z := by
  simp [lineFamily]

/-- It ends at `φ`. -/
theorem lineFamily_one (z : closedBall (0 : ℂ) 1) : lineFamily φ 1 z = φ z := by
  simp [lineFamily]

/-- The differences move along segments. -/
theorem lineFamily_sub (s : unitInterval) (z w : closedBall (0 : ℂ) 1) :
    lineFamily φ s z - lineFamily φ s w =
      ((1 - (s : ℝ) : ℝ) : ℂ) * ((z : ℂ) - w) + ((s : ℝ) : ℂ) * ((φ z : ℂ) - φ w) := by
  rw [lineFamily, lineFamily]
  ring

/-- The family is one of injective maps. -/
theorem injective_lineFamily (hord : KeepsVerticalOrder φ) (s : unitInterval) :
    Injective (lineFamily φ s) := by
  intro z w e
  by_contra hne
  have e' := lineFamily_sub (φ := φ) s z w
  rw [e, sub_self] at e'
  have hr := congrArg Complex.re e'
  have hi := congrArg Complex.im e'
  simp only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at hr hi
  rcases hord z w hne with h | ⟨-, -, h⟩
  · generalize ((z : ℂ) - w).re = a, ((φ z : ℂ) - φ w).re = b at hr h
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      rcases eq_or_lt_of_le s.2.1 with h' | h' <;>
      first
      | (rw [← h'] at hr; linarith)
      | nlinarith [s.2.2]
  · generalize ((z : ℂ) - w).im = a, ((φ z : ℂ) - φ w).im = b at hi h
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      rcases eq_or_lt_of_le s.2.1 with h' | h' <;>
      first
      | (rw [← h'] at hi; linarith)
      | nlinarith [s.2.2]

/-- **The lower branch is carried to itself** at the difference of two points. -/
theorem lowerLog_add_logChange_lineFamily (hord : KeepsVerticalOrder φ)
    {z w : closedBall (0 : ℂ) 1} (h : z ≠ w) :
    lowerLog ((z : ℂ) - w) + Complex.logChange (fun s => lineFamily φ s z - lineFamily φ s w) =
      lowerLog ((φ z : ℂ) - φ w) := by
  simp only [lineFamily_sub]
  rw [logChange_segment (hord z w h)]
  ring

/-- The change of the logarithm does not depend on the order of two points. -/
theorem logChange_lineFamily_comm (hord : KeepsVerticalOrder φ)
    {z w : closedBall (0 : ℂ) 1} (h : z ≠ w) :
    Complex.logChange (fun s => lineFamily φ s w - lineFamily φ s z) =
      Complex.logChange (fun s => lineFamily φ s z - lineFamily φ s w) := by
  have hc : ∀ z, Continuous fun s => lineFamily φ s z := fun z =>
    continuous_lineFamily.comp (continuous_id.prodMk continuous_const)
  simpa using Complex.logChange_neg (γ := fun s => lineFamily φ s z - lineFamily φ s w)
    ((hc z).sub (hc w)) fun s => sub_ne_zero.2 fun e => h (injective_lineFamily hord s e)

include hφ in
/-- At an unmarked point the sum of `lowerLog` over the marked points is carried to that sum. -/
theorem sum_lowerLog_add_logChange_lineFamily (hord : KeepsVerticalOrder φ)
    (z : UnmarkedPoint P) :
    (∑ p ∈ P, lowerLog ((z.1 : ℂ) - p)) +
        ∑ p ∈ P, Complex.logChange
          (fun s => lineFamily φ s z.1 - markedImage (lineFamily φ s) p) =
      ∑ q ∈ Q, lowerLog ((φ z.1 : ℂ) - q) := by
  rw [← Finset.sum_add_distrib]
  refine Eq.trans ?_ (sum_marked (hφ := hφ) fun u => lowerLog ((φ z.1 : ℂ) - u))
  exact Finset.sum_congr rfl fun p hp => lowerLog_add_logChange_lineFamily hord
    (w := ⟨(p : ℂ), ball_subset_closedBall p.2⟩)
    fun e => z.2 ⟨p, hp, (congrArg Subtype.val e).symm⟩

/-- The rescaling of chords keeps the vertical order. -/
theorem keepsVerticalOrder_chordHomeomorph {f : ℝ → ℝ} (hf : Continuous f) (h0 : f (-1) = -1)
    (h1 : f 1 = 1) (hmono : StrictMonoOn f (Icc (-1) 1)) :
    KeepsVerticalOrder (Complex.chordHomeomorph hf h0 h1 hmono) := by
  intro z w hne
  simp only [Complex.coe_chordHomeomorph, Complex.sub_re, Complex.sub_im]
  have hz := mem_closedBall_zero_iff.1 z.2
  have hw := mem_closedBall_zero_iff.1 w.2
  show 0 < ((z : ℂ).re - (w : ℂ).re) * (f (z : ℂ).re - f (w : ℂ).re) ∨ _
  rcases lt_trichotomy (z : ℂ).re (w : ℂ).re with h | h | h
  · exact Or.inl (mul_pos_of_neg_of_neg (sub_neg.2 h) (sub_neg.2
      (hmono (Complex.re_mem_Icc hz) (Complex.re_mem_Icc hw) h)))
  · refine Or.inr ⟨sub_eq_zero.2 h, sub_eq_zero.2 (congrArg f h), ?_⟩
    have hi : (z : ℂ).im ≠ (w : ℂ).im := fun e => hne (Subtype.ext (Complex.ext h e))
    have hx : (z : ℂ).re ∈ Ioo (-1 : ℝ) 1 := by
      refine abs_lt.1 (lt_of_not_ge fun hge => hi ?_)
      have hsq : 1 ≤ (z : ℂ).re ^ 2 := by
        rw [← sq_abs]
        nlinarith
      have hz' := Complex.im_sq_le hz
      have hw' := Complex.im_sq_le hw
      rw [← h] at hw'
      rw [sq_eq_zero_iff.1 (le_antisymm (by linarith) (sq_nonneg (z : ℂ).im)),
        sq_eq_zero_iff.1 (le_antisymm (by linarith) (sq_nonneg (w : ℂ).im))]
    have hl := hmono (left_mem_Icc.2 (by norm_num)) ⟨hx.1.le, hx.2.le⟩ hx.1
    have hr := hmono ⟨hx.1.le, hx.2.le⟩ (right_mem_Icc.2 (by norm_num)) hx.2
    rw [h0] at hl
    rw [h1] at hr
    have hk : 0 < √(1 - f (z : ℂ).re ^ 2) / √(1 - (z : ℂ).re ^ 2) :=
      div_pos (Real.sqrt_pos.2 (by nlinarith))
        (Real.sqrt_pos.2 (by nlinarith [hx.1, hx.2]))
    simp only [Complex.chordMap, ← h]
    rw [← sub_mul, ← mul_assoc]
    exact mul_pos (mul_self_pos.2 (sub_ne_zero.2 hi)) hk
  · exact Or.inl (mul_pos (sub_pos.2 h) (sub_pos.2
      (hmono (Complex.re_mem_Icc hw) (Complex.re_mem_Icc hz) h)))

end Config

end Braid
