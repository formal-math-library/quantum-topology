/-
The curves of twisted type D structures.
-/
import Canon.Lemmas.BorderedFloer.CurveTwist.Duality
import Canon.Lemmas.BorderedFloer.CurveTwist.TwistWordArcs
import Canon.Lemmas.BorderedFloer.PuncturedTorus.TorusChange

/-!
# The twists act on curves by the twists of the torus

The box product with the twist bimodule changes the parametrisation in which a type D structure is
that of a given collection of curves by the linear Dehn twist along `β`; the dual construction does
the same for the other one.  The two twists of the torus generate all changes of parametrisation.

## Main definitions

* `BorderedFloer.CurveTwist.twistDual`: the twist conjugated by duality.

## Main results

* `BorderedFloer.CurveTwist.isTypeDOfCurves_twist`
* `BorderedFloer.CurveTwist.isTypeDOfCurves_twistDual`
-/

noncomputable section

namespace BorderedFloer.CurveTwist

open CurveExistence CurveUniqueness CurvePairing PuncturedTorus Knot.GenusOneFibred

variable {G : Type*} [Fintype G] [DecidableEq G] {r : ℕ} {k rk : Fin r → ℕ}

/-- The twist conjugated by duality. -/
abbrev twistDual (N : TypeD G) : TypeD (TwistGen (dual N).idem) :=
  dual (twist (dual N))

/-- The sum of the arcs of a family of words. -/
abbrev wordSum (w : ∀ c, Fin (k c + 1) → ZMod 4) (hw : ∀ c, IsReducedWord (w c))
    (Φ : ∀ c, GL (Fin (rk c)) (ZMod 2)) :
    TypeD ((c : Fin r) × (Fin (k c + 1) × Fin (rk c))) :=
  sumTypeD fun c => (wordArcs (w c) (hw c) (Φ c)).typeD

variable {w : ∀ c, Fin (k c + 1) → ZMod 4} (hw : ∀ c, IsReducedWord (w c))
  (Φ : ∀ c, GL (Fin (rk c)) (ZMod 2))

/-- The sum of the arcs has the matrix of the words. -/
theorem wordSum_δ :
    (wordSum w hw Φ).δ = Matrix.blockDiagonal' fun c => wordArrows (w c) (Φ c) :=
  congrArg Matrix.blockDiagonal' (funext fun c => typeD_wordArcs_δ (hw c) (Φ c))

/-- The twist of a family of words is the family of the twisted words. -/
theorem isHomotopyEquivalent_twist_wordSum :
    (twist (wordSum w hw Φ)).IsHomotopyEquivalent
      (wordSum (fun c => twistedWord (w c) (hw c))
        (fun c => isReducedWord_twistedWord (hw c)) Φ) :=
  isHomotopyEquivalent_trans (isHomotopyEquivalent_twist_sumTypeD _)
    (isHomotopyEquivalent_sumTypeD fun c => isHomotopyEquivalent_twist_wordArcs (hw c) (Φ c))

/-- The dual of a family of words is the family of exchanged words. -/
theorem isHomotopyEquivalent_dual_wordSum :
    (dual (wordSum w hw Φ)).IsHomotopyEquivalent
      (wordSum (fun c i => 1 - w c i) (fun c => isReducedWord_exchange (hw c))
        fun c => transposeUnit (Φ c)⁻¹) := by
  refine isHomotopyEquivalent_trans (isHomotopyEquivalent_dual_sumTypeD _)
    (isHomotopyEquivalent_sumTypeD fun c => isHomotopyEquivalent_of_renaming (Equiv.refl _)
      (fun x => ?_) fun x y => ?_)
  · show stepIdem (1 - w c x.1) = stepIdem (w c x.1) + 1
    generalize w c x.1 = d
    revert d
    decide
  · show ((wordArcs _ _ _).typeD.δ) x y = dualMatrix (wordArcs (w c) (hw c) (Φ c)).typeD.δ x y
    rw [typeD_wordArcs_δ, typeD_wordArcs_δ, dualMatrix_wordArrows (hw c)]

/-- Exchanging the directions exchanges the generators. -/
theorem mk_wordLetters_exchange {m : ℕ} (v : Fin (m + 1) → ZMod 4) :
    FreeGroup.mk (wordLetters fun i => 1 - v i) = exchange (FreeGroup.mk (wordLetters v)) := by
  have key : ∀ d : ZMod 4,
      FreeGroup.mk [dirLetter (1 - d)] = exchange (FreeGroup.mk [dirLetter d]) := by decide
  have h : ∀ L : List (ZMod 4), FreeGroup.mk ((L.map fun d => 1 - d).map dirLetter) =
      exchange (FreeGroup.mk (L.map dirLetter)) := fun L => by
    induction L with
    | nil => simp [← FreeGroup.one_eq_mk]
    | cons d L ih =>
      rw [List.map_cons, List.map_cons, List.map_cons, ← List.singleton_append,
        ← FreeGroup.mul_mk, key, ih, ← _root_.map_mul, FreeGroup.mul_mk, List.singleton_append]
  have := h (List.ofFn v)
  simpa only [List.map_ofFn, wordLetters, Function.comp_def] using this

/-- A change of parametrisation moves the curve of a word to that of its image under the products
of twists with the same matrix. -/
theorem isFreelyHomotopic_torusChange_wordCurve {T : ℝ × ℝ ≃ₜ ℝ × ℝ} (hT : IsTorusChange T)
    (v : FreeGroup (Fin 2)) (hv : ∀ p : ℤ × ℤ, ∃ q, T (latticePoint p) = latticePoint q ∧
      (twistMatrix v : Matrix (Fin 2) (Fin 2) ℤ).mulVec ![p.1, p.2] = ![q.1, q.2])
    {γ : ℝ → ℝ × ℝ} (hγ : IsClosedCurve γ) {m m' : ℕ} {w : Fin (m + 1) → ZMod 4}
    {w' : Fin (m' + 1) → ZMod 4} (h : IsFreelyHomotopic γ (wordCurve w))
    (hw' : IsConj (twistAction v (FreeGroup.mk (wordLetters w)))
      (FreeGroup.mk (wordLetters w'))) :
    IsFreelyHomotopic (fun t => T (γ t)) (wordCurve w') := by
  obtain ⟨u, hu, hhol⟩ := exists_twistAction_holonomy_torusChange hT
  have huv : twistMatrix (u⁻¹ * v) = 1 := by
    have : twistMatrix u = twistMatrix v := Subtype.ext (Matrix.ext fun i j => by
      obtain ⟨q, hq, hq'⟩ := hv (if j = 0 then (1, 0) else (0, 1))
      have := congrFun ((hu _ _ hq).trans hq'.symm) i
      fin_cases j <;> simpa [Matrix.mulVec, dotProduct] using this)
    rw [_root_.map_mul, _root_.map_inv, this, inv_mul_cancel]
  obtain ⟨l, hl⟩ := Subgroup.mem_zpowers_iff.1 (twistAction_mem_zpowers_of_ker huv)
  set g := FreeGroup.mk (wordLetters w)
  refine (isFreelyHomotopic_iff_holonomy_eq (isClosedCurve_torusChange hT hγ)
    (isClosedCurve_wordCurve w')).2 ?_
  rw [hhol γ g hγ ((holonomy_eq_of_isFreelyHomotopic h).trans (holonomy_wordCurve w)),
    holonomy_wordCurve, ConjClasses.mk_eq_mk_iff_isConj]
  have e : twistAction v g = twistAction u (twistAction (u⁻¹ * v) g) := by
    rw [← MulAut.mul_apply, ← _root_.map_mul, mul_inv_cancel_left]
  refine IsConj.trans ?_ hw'
  rw [e]
  refine (twistAction u).toMonoidHom.map_isConj ?_
  rw [← hl, ← _root_.map_zpow]
  exact isConj_iff.2 ⟨boundaryWord ^ l, rfl⟩

/-- A type D structure of curves is equivalent to the arcs of their words. -/
theorem exists_wordSum {N : TypeD G} {C : Fin r → DecoratedCurve} {H : ℝ × ℝ ≃ₜ ℝ × ℝ}
    (h : IsTypeDOfCurves N C H) :
    ∃ (k : Fin r → ℕ) (w : ∀ c, Fin (k c + 1) → ZMod 4) (hw : ∀ c, IsReducedWord (w c)),
      (∀ c, IsFreelyHomotopic (fun t => H.symm ((C c).curve t)) (wordCurve (w c))) ∧
      N.IsHomotopyEquivalent (wordSum w hw fun c => (C c).monodromy) := by
  obtain ⟨-, k, w, N', hw, hidem, hδ, heq⟩ := h
  refine ⟨k, w, fun c => (hw c).1, fun c => (hw c).2, isHomotopyEquivalent_trans heq
    (isHomotopyEquivalent_of_renaming (Equiv.refl _) (fun x => (hidem x).symm) fun x y => ?_)⟩
  rw [hδ, wordSum_δ]
  rfl

/-- Equivalence with the arcs of words gives a type D structure of curves. -/
theorem isTypeDOfCurves_of_wordSum {N : TypeD G} {C : Fin r → DecoratedCurve}
    {H : ℝ × ℝ ≃ₜ ℝ × ℝ} (hH : IsTorusChange H) {k : Fin r → ℕ}
    {w : ∀ c, Fin (k c + 1) → ZMod 4} {hw : ∀ c, IsReducedWord (w c)}
    (hhom : ∀ c, IsFreelyHomotopic (fun t => H.symm ((C c).curve t)) (wordCurve (w c)))
    (h : N.IsHomotopyEquivalent (wordSum w hw fun c => (C c).monodromy)) :
    IsTypeDOfCurves N C H :=
  ⟨hH, k, w, _, fun c => ⟨hw c, hhom c⟩, fun _ => rfl, wordSum_δ hw _, h⟩

/-- **The twist acts on curves by the twist of the torus that sends `(p, q)` to `(p, q - p)`.** -/
theorem isTypeDOfCurves_twist {N : TypeD G} {C : Fin r → DecoratedCurve}
    {H T : ℝ × ℝ ≃ₜ ℝ × ℝ} (h : IsTypeDOfCurves N C H) (hT : IsTorusChange T)
    (hTlat : ∀ p, T (latticePoint p) = latticePoint (p.1, p.2 - p.1)) :
    IsTypeDOfCurves (twist N) C (T.symm.trans H) := by
  obtain ⟨k, w, hw, hhom, heq⟩ := exists_wordSum h
  refine isTypeDOfCurves_of_wordSum (isTorusChange_comp (isTorusChange_symm hT) h.1) (fun c => ?_)
    (isHomotopyEquivalent_trans (isHomotopyEquivalent_twist heq)
      (isHomotopyEquivalent_twist_wordSum hw _))
  refine isFreelyHomotopic_torusChange_wordCurve hT (FreeGroup.of 1) (fun p => ?_)
    (isClosedCurve_torusChange (isTorusChange_symm h.1) (C c).isImmersed.1) (hhom c) ?_
  · refine ⟨_, hTlat p, ?_⟩
    funext i
    fin_cases i <;> simp [twistMatrix, Matrix.mulVec, dotProduct]
    ring
  · rw [twistAction_one]
    exact mk_wordLetters_twistedWord (w c) (hw c)

/-- **The dual twist acts on curves by the twist of the torus that sends `(p, q)` to
`(p - q, q)`.** -/
theorem isTypeDOfCurves_twistDual {N : TypeD G} {C : Fin r → DecoratedCurve}
    {H T : ℝ × ℝ ≃ₜ ℝ × ℝ} (h : IsTypeDOfCurves N C H) (hT : IsTorusChange T)
    (hTlat : ∀ p, T (latticePoint p) = latticePoint (p.1 - p.2, p.2)) :
    IsTypeDOfCurves (twistDual N) C (T.symm.trans H) := by
  obtain ⟨k, w, hw, hhom, heq⟩ := exists_wordSum h
  have e := isHomotopyEquivalent_trans (isHomotopyEquivalent_dual heq)
    (isHomotopyEquivalent_dual_wordSum hw _)
  have e' := isHomotopyEquivalent_trans (isHomotopyEquivalent_twist e)
    (isHomotopyEquivalent_twist_wordSum (fun c => isReducedWord_exchange (hw c)) _)
  have e'' := isHomotopyEquivalent_trans (isHomotopyEquivalent_dual e')
    (isHomotopyEquivalent_dual_wordSum (fun c => isReducedWord_twistedWord _) _)
  have hΦ : ∀ {n : ℕ} (A : GL (Fin n) (ZMod 2)), transposeUnit (transposeUnit A⁻¹)⁻¹ = A :=
    fun A => Units.ext (by simp [transposeUnit])
  simp only [hΦ] at e''
  refine isTypeDOfCurves_of_wordSum (isTorusChange_comp (isTorusChange_symm hT) h.1) (fun c => ?_)
    e''
  refine isFreelyHomotopic_torusChange_wordCurve hT (FreeGroup.of 0)⁻¹ (fun p => ?_)
    (isClosedCurve_torusChange (isTorusChange_symm h.1) (C c).isImmersed.1) (hhom c) ?_
  · refine ⟨_, hTlat p, ?_⟩
    funext i
    rw [_root_.map_inv, Matrix.SpecialLinearGroup.coe_inv]
    fin_cases i <;> simp [twistMatrix, Matrix.adjugate_fin_two, Matrix.mulVec, dotProduct]
    ring
  · have hauto : twistAction (FreeGroup.of 0)⁻¹ = exchange * twistB * exchange := by
      rw [_root_.map_inv, twistAction_zero, inv_eq_iff_mul_eq_one]
      exact aut_ext (by decide)
    rw [mk_wordLetters_exchange, hauto, MulAut.mul_apply, MulAut.mul_apply,
      ← mk_wordLetters_exchange]
    exact exchange.toMonoidHom.map_isConj (mk_wordLetters_twistedWord _ _)

end BorderedFloer.CurveTwist
