import Canon.AlgebraicGeometry.Group.Reductive.TitsLift
import Canon.Lemmas.AlgebraicGroup.GL2RealPoints
import Canon.Lemmas.AlgebraicGroup.GLThree.Points
import Canon.Lemmas.AlgebraicGroup.GLThree.Opposite
import Canon.Lemmas.AlgebraicGroup.GLThree.Split
import Canon.Lemmas.RootSystem.GL3ReducedWords
import Canon.Skein.Teichmuller.FockGoncharov.TotalPositivity
import Mathlib.Tactic

/-!
# Tests for the element `s_G`

The tests are run on `GL₂` over `ℝ` with its standard pinning (`gl2Split`, `gl2Pinning`): a real
point `g` is the matrix of its values `g(x i j)` on the coordinate functions, `x_α(t)` is the upper
and `x_{-α}(t)` the lower unitriangular matrix with off-diagonal entry `t`. There the lift of the
simple reflection is `s̄ = (0 1; -1 0)`, of order four, and `s_G = s̄² = -1`, whatever the
opposite one-parameter subgroup of the pinning is.

The last part runs the tests in rank two, on `GL₃` over `ℝ` with its standard pinning
(`gl3Split`, `gl3Pinning`) and the lower unitriangular opposite subgroups: the longest element
of the Weyl group has the two reduced words `s_α s_β s_α` and `s_β s_α s_β`, the lifts along
them are the same matrix `(0 0 1; 0 -1 0; 1 0 0)`, and `s_G = 1`.  The opposite subgroups are
determined by the pinning there (`eq_lower_of_isOpposite`), so that the relation leaves no
choice: `IsSG y g` holds exactly when `y` is opposite to the pinning and `g = 1` (`isSG_iff`).
-/

namespace HopfAlgebra.SplitReductiveGroup.TitsLiftTests

/-- For every split reductive group with a pinning and opposite subgroups there is at most one
`s_G`: the reduced word is no choice. -/
theorem eq_of_isSG {k : Type*} [CommRing k] {H : Type} [CommRing H] [HopfAlgebra k H]
    {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X]
    [Module.Finite ℤ Y] {G : SplitReductiveGroup k H ι X Y} [G.rootDatum.IsReduced]
    {p : G.Pinning} {y : p.base.support → (H →ₐ[k] Polynomial k)} {g g' : Points k H k}
    (hg : p.IsSG y g) (hg' : p.IsSG y g') : g = g' := by
  obtain ⟨w, hw⟩ := hg.2.1
  exact (hg.2.2 w hw).trans (hg'.2.2 w hw).symm

open ReductivePinningSanity.GL2 RootPairing HopfAlgebra.GL2RealPoints

/-- Example: the lower unitriangular one-parameter subgroup `x_{-α}(t) = (1 0; t 1)` of `GL₂` is
opposite to the standard pinning. -/
theorem isOpposite_lower : (gl2Pinning (k := ℝ)).IsOpposite fun _ => rootHomGL2 ℝ false := by
  rintro ⟨i, hi⟩
  obtain rfl : i = true := Finset.mem_singleton.mp hi
  exact ⟨isRootHom_lower, matched_lower⟩

/-- The opposite one-parameter subgroup of the standard pinning of `GL₂` is determined at the
parameter `-1`, the only value that enters the lift `s̄`: it is `(1 0; -1 1)`. -/
theorem rootPoint_neg_one_of_isOpposite
    {y : (gl2Pinning (k := ℝ)).base.support → (GL2 ℝ →ₐ[ℝ] Polynomial ℝ)}
    (hy : (gl2Pinning (k := ℝ)).IsOpposite y)
    (i : (gl2Pinning (k := ℝ)).base.support) :
    rootPoint (y i) (-1 : ℝ) = rootPoint (rootHomGL2 ℝ false) (-1 : ℝ) := by
  obtain ⟨i, hi⟩ := i
  obtain rfl : i = true := Finset.mem_singleton.mp hi
  have h := (hy ⟨true, hi⟩).2
  change rootPoint (rootHomGL2 ℝ true) _ * _ * rootPoint (rootHomGL2 ℝ true) _ =
    torusPoint (torusGL2 ℝ : GL2 ℝ →ₐ[ℝ] _) (cocharacterPoint (gl2Datum.coroot' true) _) *
      (rootPoint (rootHomGL2 ℝ true) _ * _ * rootPoint (rootHomGL2 ℝ true) _) at h
  exact rootPoint_neg_one_eq_of_matched _ (hy ⟨true, hi⟩).1.2.1 h

/-- Value: in `GL₂` the lift of the simple reflection is the matrix `(0 1; -1 0)`. -/
theorem entry_simpleReflectionLift
    {y : (gl2Pinning (k := ℝ)).base.support → (GL2 ℝ →ₐ[ℝ] Polynomial ℝ)}
    (hy : (gl2Pinning (k := ℝ)).IsOpposite y)
    (i : (gl2Pinning (k := ℝ)).base.support) (a b : Fin 2) :
    entry ((gl2Pinning (k := ℝ)).simpleReflectionLift y i) a b = !![0, 1; -1, 0] a b := by
  rw [Pinning.simpleReflectionLift, rootPoint_neg_one_of_isOpposite hy]
  obtain ⟨i, hi⟩ := i
  obtain rfl : i = true := Finset.mem_singleton.mp hi
  change entry (rootPoint (rootHomGL2 ℝ true) 1 * rootPoint (rootHomGL2 ℝ false) (-1) *
    rootPoint (rootHomGL2 ℝ true) 1) a b = _
  simp only [entry_mul, entry_rootPoint_true, entry_rootPoint_false]
  fin_cases a <;> fin_cases b <;> norm_num

/-- Value: in `GL₂(ℝ)` the element `s_G` is the matrix `-1`, for every family of opposite
one-parameter subgroups; for other families there is no `s_G`. -/
theorem isSG_gl2_iff (y : (gl2Pinning (k := ℝ)).base.support → (GL2 ℝ →ₐ[ℝ] Polynomial ℝ))
    (g : Points ℝ (GL2 ℝ) ℝ) :
    (gl2Pinning (k := ℝ)).IsSG y g ↔
      (gl2Pinning (k := ℝ)).IsOpposite y ∧ ∀ a b, entry g a b = !![-1, 0; 0, -1] a b := by
  constructor
  · rintro ⟨hy, ⟨w, hw⟩, hg⟩
    refine ⟨hy, fun a b => ?_⟩
    obtain rfl := eq_singleton_of_isReducedWordOfLongest hw
    rw [hg _ hw]
    rw [List.map_singleton, List.prod_singleton, pow_two]
    simp only [entry_mul, entry_simpleReflectionLift hy]
    fin_cases a <;> fin_cases b <;> norm_num
  · rintro ⟨hy, h⟩
    refine ⟨hy, ⟨[⟨true, Finset.mem_singleton_self true⟩],
      (isReducedWordOfLongest_gl2_iff _).2 rfl⟩, fun w hw => point_ext fun a b => ?_⟩
    obtain rfl := eq_singleton_of_isReducedWordOfLongest hw
    rw [List.map_singleton, List.prod_singleton, pow_two]
    have h1 := h a b
    simp only [entry] at h1
    rw [h1]
    change _ = entry ((gl2Pinning (k := ℝ)).simpleReflectionLift y _ *
      (gl2Pinning (k := ℝ)).simpleReflectionLift y _) a b
    simp only [entry_mul, entry_simpleReflectionLift hy]
    fin_cases a <;> fin_cases b <;> norm_num

/-- Value, for the standard opposite subgroup `x_{-α}(t) = (1 0; t 1)`: `s_G = -1`. -/
theorem isSG_lower_iff (g : Points ℝ (GL2 ℝ) ℝ) :
    (gl2Pinning (k := ℝ)).IsSG (fun _ => rootHomGL2 ℝ false) g ↔
      ∀ a b, entry g a b = !![-1, 0; 0, -1] a b := by
  rw [isSG_gl2_iff]
  exact and_iff_right isOpposite_lower

/-- The element `s_G` of `GL₂(ℝ)` exists. -/
theorem exists_isSG :
    ∃ (y : (gl2Pinning (k := ℝ)).base.support → (GL2 ℝ →ₐ[ℝ] Polynomial ℝ))
      (g : Points ℝ (GL2 ℝ) ℝ), (gl2Pinning (k := ℝ)).IsSG y g :=
  ⟨_, _, isOpposite_lower, ⟨[⟨true, Finset.mem_singleton_self true⟩],
    (isReducedWordOfLongest_gl2_iff _).2 rfl⟩, fun w hw => by
      obtain rfl := eq_singleton_of_isReducedWordOfLongest hw
      rfl⟩

/-- The identity of `GL₂(ℝ)` is not `s_G`: here `s_G = -1 ≠ e`. -/
theorem not_isSG_one (y : (gl2Pinning (k := ℝ)).base.support → (GL2 ℝ →ₐ[ℝ] Polynomial ℝ)) :
    ¬ (gl2Pinning (k := ℝ)).IsSG y (1 : Points ℝ (GL2 ℝ) ℝ) := by
  rw [isSG_gl2_iff]
  rintro ⟨-, h⟩
  have := h 0 0
  rw [entry_one] at this
  norm_num at this

/-- The lift `w̄_0` itself, not squared, is not `s_G`. -/
theorem not_isSG_simpleReflectionLift
    (y : (gl2Pinning (k := ℝ)).base.support → (GL2 ℝ →ₐ[ℝ] Polynomial ℝ))
    (i : (gl2Pinning (k := ℝ)).base.support) :
    ¬ (gl2Pinning (k := ℝ)).IsSG y ((gl2Pinning (k := ℝ)).simpleReflectionLift y i) := by
  rw [isSG_gl2_iff]
  rintro ⟨hy, h⟩
  have := h 0 0
  rw [entry_simpleReflectionLift hy] at this
  norm_num at this

/-- In `GL₂(ℝ)` the relation `IsSG` singles out one element, the same for all opposite
one-parameter subgroups of the pinning: the square of the lift does not depend on the reduced
word, nor on the choice of `x_{-α}`. -/
theorem isSG_unique {y y' : (gl2Pinning (k := ℝ)).base.support → (GL2 ℝ →ₐ[ℝ] Polynomial ℝ)}
    {g g' : Points ℝ (GL2 ℝ) ℝ} (hg : (gl2Pinning (k := ℝ)).IsSG y g)
    (hg' : (gl2Pinning (k := ℝ)).IsSG y' g') : g = g' := by
  rw [isSG_gl2_iff] at hg hg'
  refine point_ext fun a b => ?_
  have h1 := hg.2 a b
  have h2 := hg'.2 a b
  simp only [entry] at h1 h2
  rw [h1, h2]

/-- `s_G` is central in `GL₂(ℝ)`. -/
theorem isSG_central {y : (gl2Pinning (k := ℝ)).base.support → (GL2 ℝ →ₐ[ℝ] Polynomial ℝ)}
    {g : Points ℝ (GL2 ℝ) ℝ}
    (hg : (gl2Pinning (k := ℝ)).IsSG y g) (h : Points ℝ (GL2 ℝ) ℝ) : g * h = h * g := by
  rw [isSG_gl2_iff] at hg
  refine point_ext fun a b => ?_
  change entry (g * h) a b = entry (h * g) a b
  simp only [entry_mul, hg.2]
  fin_cases a <;> fin_cases b <;> simp

/-- `s_G² = e` in `GL₂(ℝ)`. -/
theorem isSG_mul_self {y : (gl2Pinning (k := ℝ)).base.support → (GL2 ℝ →ₐ[ℝ] Polynomial ℝ)}
    {g : Points ℝ (GL2 ℝ) ℝ}
    (hg : (gl2Pinning (k := ℝ)).IsSG y g) : g * g = 1 := by
  rw [isSG_gl2_iff] at hg
  refine point_ext fun a b => ?_
  change entry (g * g) a b = entry 1 a b
  simp only [entry_mul, hg.2, entry_one]
  fin_cases a <;> fin_cases b <;> simp

/-- The simple reflection of `GL₂` exchanges the characters `e₁` and `e₂`. -/
theorem reflection_e₁ : gl2Datum.reflection true e₁ = e₂ := by
  rw [RootPairing.reflection_apply, gl2Datum_coroot', gl2Datum_root]
  ext <;> simp

theorem reflection_e₂ : gl2Datum.reflection true e₂ = e₁ := by
  rw [RootPairing.reflection_apply, gl2Datum_coroot', gl2Datum_root]
  ext <;> simp

/-- `s̄` normalises the torus and acts on it as the simple reflection `s_α`:
`s̄ · h = s_α(h) · s̄`, where `χ(s_α(h)) = (s_α χ)(h)`. So `s̄` is a lift of `s_α` to `N_G(T)`. -/
theorem simpleReflectionLift_mul_torusPoint
    {y : (gl2Pinning (k := ℝ)).base.support → (GL2 ℝ →ₐ[ℝ] Polynomial ℝ)}
    (hy : (gl2Pinning (k := ℝ)).IsOpposite y) (i : (gl2Pinning (k := ℝ)).base.support)
    (t : Multiplicative XG →* ℝ) :
    (gl2Pinning (k := ℝ)).simpleReflectionLift y i *
        torusPoint (torusGL2 ℝ : GL2 ℝ →ₐ[ℝ] AddMonoidAlgebra ℝ XG) t =
      torusPoint (torusGL2 ℝ : GL2 ℝ →ₐ[ℝ] AddMonoidAlgebra ℝ XG)
          (t.comp (AddMonoidHom.toMultiplicative
            (gl2Datum.reflection true).toLinearMap.toAddMonoidHom)) *
        (gl2Pinning (k := ℝ)).simpleReflectionLift y i := by
  refine point_ext fun a b => ?_
  change entry (_ * _) a b = entry (_ * _) a b
  simp only [entry_mul, entry_simpleReflectionLift hy, entry_torusPoint]
  have h1 : (t.comp (AddMonoidHom.toMultiplicative
      (gl2Datum.reflection true).toLinearMap.toAddMonoidHom)) (Multiplicative.ofAdd e₁) =
      t (Multiplicative.ofAdd e₂) := by
    simp [reflection_e₁]
  have h2 : (t.comp (AddMonoidHom.toMultiplicative
      (gl2Datum.reflection true).toLinearMap.toAddMonoidHom)) (Multiplicative.ofAdd e₂) =
      t (Multiplicative.ofAdd e₁) := by
    simp [reflection_e₂]
  rw [h1, h2]
  fin_cases a <;> fin_cases b <;> simp

/-- `s̄² = α^∨(-1)`: the square of the lift is the value at `-1` of the simple coroot. -/
theorem simpleReflectionLift_sq
    {y : (gl2Pinning (k := ℝ)).base.support → (GL2 ℝ →ₐ[ℝ] Polynomial ℝ)}
    (hy : (gl2Pinning (k := ℝ)).IsOpposite y)
    (i : (gl2Pinning (k := ℝ)).base.support) :
    (gl2Pinning (k := ℝ)).simpleReflectionLift y i ^ 2 =
      torusPoint (torusGL2 ℝ : GL2 ℝ →ₐ[ℝ] AddMonoidAlgebra ℝ XG)
        (cocharacterPoint (gl2Datum.coroot' true) (-1 : ℝˣ)) := by
  refine point_ext fun a b => ?_
  rw [pow_two]
  change entry (_ * _) a b = entry _ a b
  simp only [entry_mul, entry_simpleReflectionLift hy, entry_torusPoint]
  fin_cases a <;> fin_cases b <;> simp [cocharacterPoint]

/-- `s̄` has order four: `s̄⁴ = e` and `s̄² ≠ e`. -/
theorem simpleReflectionLift_pow_four
    {y : (gl2Pinning (k := ℝ)).base.support → (GL2 ℝ →ₐ[ℝ] Polynomial ℝ)}
    (hy : (gl2Pinning (k := ℝ)).IsOpposite y)
    (i : (gl2Pinning (k := ℝ)).base.support) :
    (gl2Pinning (k := ℝ)).simpleReflectionLift y i ^ 4 = 1 ∧
      (gl2Pinning (k := ℝ)).simpleReflectionLift y i ^ 2 ≠ 1 := by
  constructor
  · refine point_ext fun a b => ?_
    rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, pow_two]
    change entry (_ * _ * (_ * _)) a b = entry 1 a b
    simp only [entry_mul, entry_simpleReflectionLift hy, entry_one]
    fin_cases a <;> fin_cases b <;> norm_num
  · intro h
    have := congrArg (fun g => entry g 0 0) h
    simp only [pow_two, entry_mul, entry_simpleReflectionLift hy, entry_one] at this
    norm_num at this

/-- The matching law is needed: the root homomorphism `t ↦ (1 0; 2t 1)` for `-α` is not opposite
to the standard pinning of `GL₂`. -/
theorem not_isOpposite_scaledLower : ¬ (gl2Pinning (k := ℝ)).IsOpposite fun _ => scaledLower :=
  fun h => not_matched_scaledLower (h ⟨true, Finset.mem_singleton_self true⟩).2

/-- With the rescaled family `t ↦ (1 0; 2t 1)` in the place of `x_{-α}` nothing is `s_G`. -/
theorem not_isSG_scaledLower (g : Points ℝ (GL2 ℝ) ℝ) :
    ¬ (gl2Pinning (k := ℝ)).IsSG (fun _ => scaledLower) g :=
  fun h => not_isOpposite_scaledLower h.1

/-- The root homomorphism law is needed: the family `t ↦ (1 1; t 1 + t)`, matched with `x_α` but
not a one-parameter subgroup, is not opposite to the standard pinning of `GL₂`. -/
theorem not_isOpposite_shiftedLower : ¬ (gl2Pinning (k := ℝ)).IsOpposite fun _ => shiftedLower :=
  fun h => not_add_shiftedLower (h ⟨true, Finset.mem_singleton_self true⟩).1.2.1

/-- With the family `t ↦ (1 1; t 1 + t)`, which is matched with `x_α` but is not a one-parameter
subgroup, in the place of `x_{-α}` nothing is `s_G`. -/
theorem not_isSG_shiftedLower (g : Points ℝ (GL2 ℝ) ℝ) :
    ¬ (gl2Pinning (k := ℝ)).IsSG (fun _ => shiftedLower) g :=
  fun h => not_isOpposite_shiftedLower h.1

/-- The matrix lift of the simple reflection of `SL₂(ℝ)` is `(0 -1; 1 0)`. -/
theorem simpleReflectionLift_sl2_real :
    ((Matrix.SpecialLinearGroup.simpleReflectionLift (0 : Fin 1) :
      Matrix.SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1; 1, 0] := by
  show Matrix.transvection (1 : Fin 2) 0 (1 : ℝ) * Matrix.transvection 0 1 (-1) *
    Matrix.transvection 1 0 1 = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transvection, Matrix.single_apply,
      Matrix.one_apply]

/-- The matrix `s_G` of `SL₂(ℝ)` is `-1`. -/
theorem sG_sl2_real :
    ((Matrix.SpecialLinearGroup.sG : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) = !![-1, 0; 0, -1] := by
  have hw : Matrix.SpecialLinearGroup.longestWord 1 = [0] := by decide
  rw [Matrix.SpecialLinearGroup.sG, hw, List.map_singleton, List.prod_singleton, pow_two,
    Matrix.SpecialLinearGroup.coe_mul, simpleReflectionLift_sl2_real, Matrix.mul_fin_two]
  norm_num

/-- Link with the matrix form for `SL₂`: the lift `s̄` of `GL₂` for the upper triangular pinning
is the transpose of `Matrix.SpecialLinearGroup.simpleReflectionLift`, which is the lift for the
lower triangular pinning. -/
theorem entry_simpleReflectionLift_eq_transpose
    {y : (gl2Pinning (k := ℝ)).base.support → (GL2 ℝ →ₐ[ℝ] Polynomial ℝ)}
    (hy : (gl2Pinning (k := ℝ)).IsOpposite y) (i : (gl2Pinning (k := ℝ)).base.support)
    (a b : Fin 2) :
    entry ((gl2Pinning (k := ℝ)).simpleReflectionLift y i) a b =
      ((Matrix.SpecialLinearGroup.simpleReflectionLift (0 : Fin 1) :
        Matrix.SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) b a := by
  rw [entry_simpleReflectionLift hy, simpleReflectionLift_sl2_real]
  fin_cases a <;> fin_cases b <;> simp

/-- Link with the matrix form for `SL₂`: the element `s_G` of `GL₂(ℝ)` has the matrix of
`Matrix.SpecialLinearGroup.sG`. -/
theorem isSG_lower_iff_sG (g : Points ℝ (GL2 ℝ) ℝ) :
    (gl2Pinning (k := ℝ)).IsSG (fun _ => rootHomGL2 ℝ false) g ↔ ∀ a b, entry g a b =
      ((Matrix.SpecialLinearGroup.sG : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) a b := by
  rw [isSG_lower_iff, sG_sl2_real]

end HopfAlgebra.SplitReductiveGroup.TitsLiftTests

namespace HopfAlgebra.SplitReductiveGroup.TitsLiftTestsGLThree

open HopfAlgebra.GLThree RootPairingExamples RootPairing Matrix

/-- The simple root `α = e₁ - e₂` of the base of the standard pinning of `GL₃`. -/
abbrev α : (gl3Pinning (k := ℝ)).base.support := ⟨0, by decide⟩

/-- The simple root `β = e₂ - e₃` of the base of the standard pinning of `GL₃`. -/
abbrev β : (gl3Pinning (k := ℝ)).base.support := ⟨1, by decide⟩

/-- The lower unitriangular one-parameter subgroups `x_{-α}(t) = 1 + t E₂₁` and
`x_{-β}(t) = 1 + t E₃₂` of `GL₃`. -/
noncomputable abbrev lower :
    (gl3Pinning (k := ℝ)).base.support → (GL3 ℝ →ₐ[ℝ] Polynomial ℝ) :=
  fun i => rootHomGL3 ℝ (gl3.reflectionPerm i i)

/-- Example in rank two: the lower unitriangular one-parameter subgroups `x_{-α}`, `x_{-β}` of
`GL₃` are opposite to the standard pinning. -/
theorem isOpposite_lower : (gl3Pinning (k := ℝ)).IsOpposite lower := fun i =>
  ⟨isRootHom_neg_gl3 i, matched_gl3 i⟩

/-- Value: in `GL₃` the lift of the simple reflection `s_α` is `(0 1 0; -1 0 0; 0 0 1)`. -/
theorem toMatrix_simpleReflectionLift_α :
    toMatrix ((gl3Pinning (k := ℝ)).simpleReflectionLift lower α) =
      !![0, 1, 0; -1, 0, 0; 0, 0, 1] :=
  toMatrix_lift_alpha

/-- Value: in `GL₃` the lift of the simple reflection `s_β` is `(1 0 0; 0 0 1; 0 -1 0)`. -/
theorem toMatrix_simpleReflectionLift_β :
    toMatrix ((gl3Pinning (k := ℝ)).simpleReflectionLift lower β) =
      !![1, 0, 0; 0, 0, 1; 0, -1, 0] :=
  toMatrix_lift_beta

/-- Value: the lift of the longest element of the Weyl group of `GL₃` along the reduced word
`s_α s_β s_α` is `(0 0 1; 0 -1 0; 1 0 0)`. -/
theorem toMatrix_prod_simpleReflectionLift_αβα :
    toMatrix (([α, β, α].map ((gl3Pinning (k := ℝ)).simpleReflectionLift lower)).prod) =
      !![0, 0, 1; 0, -1, 0; 1, 0, 0] := by
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_mul,
    toMatrix_simpleReflectionLift_α, toMatrix_simpleReflectionLift_β, ← mul_assoc]
  exact lift_aba_eq_lift_bab.1

/-- Value: the lift along the other reduced word `s_β s_α s_β` is the same matrix. -/
theorem toMatrix_prod_simpleReflectionLift_βαβ :
    toMatrix (([β, α, β].map ((gl3Pinning (k := ℝ)).simpleReflectionLift lower)).prod) =
      !![0, 0, 1; 0, -1, 0; 1, 0, 0] := by
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_mul,
    toMatrix_simpleReflectionLift_α, toMatrix_simpleReflectionLift_β, ← mul_assoc]
  exact lift_aba_eq_lift_bab.2

/-- The lift of the longest element does not depend on the reduced word: in `GL₃` the lifts of
the simple reflections satisfy the braid relation `s̄_α s̄_β s̄_α = s̄_β s̄_α s̄_β`. -/
theorem prod_simpleReflectionLift_αβα_eq_βαβ :
    ([α, β, α].map ((gl3Pinning (k := ℝ)).simpleReflectionLift lower)).prod =
      ([β, α, β].map ((gl3Pinning (k := ℝ)).simpleReflectionLift lower)).prod :=
  toMatrix_injective (toMatrix_prod_simpleReflectionLift_αβα.trans
    toMatrix_prod_simpleReflectionLift_βαβ.symm)

/-- The lifts of the two simple reflections of `GL₃` do not commute. -/
theorem simpleReflectionLift_α_mul_β_ne :
    (gl3Pinning (k := ℝ)).simpleReflectionLift lower α *
        (gl3Pinning (k := ℝ)).simpleReflectionLift lower β ≠
      (gl3Pinning (k := ℝ)).simpleReflectionLift lower β *
        (gl3Pinning (k := ℝ)).simpleReflectionLift lower α := by
  intro h
  have h' := congrArg (fun g => toMatrix g 0 1) h
  simp [toMatrix_simpleReflectionLift_α, toMatrix_simpleReflectionLift_β, Matrix.mul_apply,
    Fin.sum_univ_three] at h'

/-- The reduced words of the longest element in the simple roots of the standard pinning of
`GL₃` are `s_α s_β s_α` and `s_β s_α s_β`. -/
theorem isReducedWordOfLongest_iff (w : List (gl3Pinning (k := ℝ)).base.support) :
    (gl3Pinning (k := ℝ)).base.IsReducedWordOfLongest (w.map fun i => i.1) ↔
      w = [α, β, α] ∨ w = [β, α, β] := by
  have h := gl3_isReducedWordOfLongest_iff (w.map fun i => i.1)
  refine Iff.trans h ?_
  have inj : Function.Injective fun i : (gl3Pinning (k := ℝ)).base.support => (i.1 : Fin 6) :=
    Subtype.val_injective
  constructor
  · rintro (h | h)
    · exact Or.inl (List.map_injective_iff.mpr inj (h.trans rfl))
    · exact Or.inr (List.map_injective_iff.mpr inj (h.trans rfl))
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- Value in rank two: in `GL₃(ℝ)` the element `s_G` is `1`, the square of the lift of the
longest element along either of its two reduced words. -/
theorem isSG_lower_iff (g : Points ℝ (GL3 ℝ) ℝ) :
    (gl3Pinning (k := ℝ)).IsSG lower g ↔ g = 1 := by
  constructor
  · rintro ⟨-, ⟨w, hw⟩, hg⟩
    rw [hg w hw]
    refine toMatrix_injective ?_
    rw [map_pow, map_one]
    rcases (isReducedWordOfLongest_iff w).1 hw with rfl | rfl
    · rw [toMatrix_prod_simpleReflectionLift_αβα, lift_longest_sq]
    · rw [toMatrix_prod_simpleReflectionLift_βαβ, lift_longest_sq]
  · rintro rfl
    refine ⟨isOpposite_lower, ⟨[α, β, α], (isReducedWordOfLongest_iff _).2 (Or.inl rfl)⟩,
      fun w hw => toMatrix_injective ?_⟩
    rw [map_pow, map_one]
    rcases (isReducedWordOfLongest_iff w).1 hw with rfl | rfl
    · rw [toMatrix_prod_simpleReflectionLift_αβα, lift_longest_sq]
    · rw [toMatrix_prod_simpleReflectionLift_βαβ, lift_longest_sq]

/-- Independence of the reduced expression in rank two: the squares of the lifts of the longest
element of `GL₃` along both of its reduced words, `s_α s_β s_α` and `s_β s_α s_β`, are `s_G`,
and the two lifts are the same element. -/
theorem isSG_prod_simpleReflectionLift_sq :
    (gl3Pinning (k := ℝ)).IsSG lower
        (([α, β, α].map ((gl3Pinning (k := ℝ)).simpleReflectionLift lower)).prod ^ 2) ∧
      (gl3Pinning (k := ℝ)).IsSG lower
        (([β, α, β].map ((gl3Pinning (k := ℝ)).simpleReflectionLift lower)).prod ^ 2) ∧
      ([α, β, α].map ((gl3Pinning (k := ℝ)).simpleReflectionLift lower)).prod =
        ([β, α, β].map ((gl3Pinning (k := ℝ)).simpleReflectionLift lower)).prod :=
  ⟨(isSG_lower_iff _).2 (toMatrix_injective (by
      rw [map_pow, map_one, toMatrix_prod_simpleReflectionLift_αβα, lift_longest_sq])),
    (isSG_lower_iff _).2 (toMatrix_injective (by
      rw [map_pow, map_one, toMatrix_prod_simpleReflectionLift_βαβ, lift_longest_sq])),
    prod_simpleReflectionLift_αβα_eq_βαβ⟩

/-- In `GL₃(ℝ)` the relation `IsSG` singles out one element, whichever reduced word of the
longest element is used. -/
theorem isSG_unique {g g' : Points ℝ (GL3 ℝ) ℝ} (hg : (gl3Pinning (k := ℝ)).IsSG lower g)
    (hg' : (gl3Pinning (k := ℝ)).IsSG lower g') : g = g' :=
  ((isSG_lower_iff g).1 hg).trans ((isSG_lower_iff g').1 hg').symm

/-- No choice of the opposite subgroups in rank two: a family of one-parameter subgroups that is
opposite to the standard pinning of `GL₃` is the family `x_{-α}`, `x_{-β}` of the lower
unitriangular subgroups. -/
theorem eq_lower_of_isOpposite
    {y : (gl3Pinning (k := ℝ)).base.support → (GL3 ℝ →ₐ[ℝ] Polynomial ℝ)}
    (hy : (gl3Pinning (k := ℝ)).IsOpposite y) : y = lower :=
  funext fun i => rootHom_eq_of_matched i (y i) (hy i).1.2.1 (hy i).2

/-- The relation `IsSG` of `GL₃(ℝ)` with its standard pinning, for every family `y` of
one-parameter subgroups: it holds exactly when `y` is opposite to the pinning and `g = 1`. -/
theorem isSG_iff (y : (gl3Pinning (k := ℝ)).base.support → (GL3 ℝ →ₐ[ℝ] Polynomial ℝ))
    (g : Points ℝ (GL3 ℝ) ℝ) :
    (gl3Pinning (k := ℝ)).IsSG y g ↔ (gl3Pinning (k := ℝ)).IsOpposite y ∧ g = 1 := by
  constructor
  · intro h
    obtain rfl := eq_lower_of_isOpposite h.1
    exact ⟨h.1, (isSG_lower_iff g).1 h⟩
  · rintro ⟨hy, rfl⟩
    obtain rfl := eq_lower_of_isOpposite hy
    exact (isSG_lower_iff 1).2 rfl

/-- In `GL₃(ℝ)` the relation `IsSG` leaves no choice at all: the opposite subgroups and the
element `s_G` are both determined by the pinning. -/
theorem isSG_unique_of_isSG
    {y y' : (gl3Pinning (k := ℝ)).base.support → (GL3 ℝ →ₐ[ℝ] Polynomial ℝ)}
    {g g' : Points ℝ (GL3 ℝ) ℝ} (hg : (gl3Pinning (k := ℝ)).IsSG y g)
    (hg' : (gl3Pinning (k := ℝ)).IsSG y' g') : y = y' ∧ g = g' :=
  ⟨(eq_lower_of_isOpposite hg.1).trans (eq_lower_of_isOpposite hg'.1).symm,
    ((isSG_iff y g).1 hg).2.trans ((isSG_iff y' g').1 hg').2.symm⟩

/-- Non-example in rank two: the lower unitriangular subgroups in the wrong order, `x_{-β}` for
the simple root `α` and `x_{-α}` for `β`, are not opposite to the standard pinning of `GL₃`, and
there is no `s_G` for them. -/
theorem not_isSG_swapped (g : Points ℝ (GL3 ℝ) ℝ) :
    ¬ (gl3Pinning (k := ℝ)).IsSG (fun i => rootHomGL3 ℝ (4 - (i : Fin 6))) g := by
  rintro ⟨hy, -⟩
  have h := congrArg (fun p => toMatrix p 0 0) (hy α).2
  change toMatrix (rootPoint (rootHomGL3 ℝ 0) _ * rootPoint (rootHomGL3 ℝ 4) _ *
      rootPoint (rootHomGL3 ℝ 0) _) 0 0 =
    toMatrix (torusPoint (torusGL3 ℝ : GL3 ℝ →ₐ[ℝ] AddMonoidAlgebra ℝ XG)
        (cocharacterPoint (gl3.coroot' 0) (universalUnit ℝ)) *
      (rootPoint (rootHomGL3 ℝ 0) _ * rootPoint (rootHomGL3 ℝ 4) _ *
        rootPoint (rootHomGL3 ℝ 0) _)) 0 0 at h
  simp only [map_mul, toMatrix_rootPoint, toMatrix_torusPoint, cocharacterPoint_coroot'_e] at h
  simp [pos, Matrix.transvection, Matrix.mul_apply, Fin.sum_univ_three, gl3Root] at h
  exact HopfAlgebra.GL2RealPoints.universalUnit_ne_one h.symm

/-- The lift `w̄_0` of the longest element of `GL₃` itself, not squared, is not `s_G`: it is
not `1`. -/
theorem not_isSG_prod_simpleReflectionLift :
    ¬ (gl3Pinning (k := ℝ)).IsSG lower
      (([α, β, α].map ((gl3Pinning (k := ℝ)).simpleReflectionLift lower)).prod) := by
  rw [isSG_lower_iff]
  intro h
  have h' := congrArg (fun g => toMatrix g 0 0) h
  simp only [toMatrix_prod_simpleReflectionLift_αβα, map_one] at h'
  norm_num at h'

/-- The square of the lift of one simple reflection of `GL₃` is `diag(-1, -1, 1)`, not `s_G`:
the whole reduced word of the longest element is needed. -/
theorem not_isSG_simpleReflectionLift_sq :
    toMatrix ((gl3Pinning (k := ℝ)).simpleReflectionLift lower α ^ 2) =
        Matrix.diagonal ![-1, -1, 1] ∧
      ¬ (gl3Pinning (k := ℝ)).IsSG lower
        ((gl3Pinning (k := ℝ)).simpleReflectionLift lower α ^ 2) := by
  have h : toMatrix ((gl3Pinning (k := ℝ)).simpleReflectionLift lower α ^ 2) =
      Matrix.diagonal ![-1, -1, 1] := by
    rw [map_pow, toMatrix_simpleReflectionLift_α, pow_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨h, ?_⟩
  rw [isSG_lower_iff]
  intro h1
  have h' := congrArg (fun g => toMatrix g 0 0) h1
  simp only [h, map_one] at h'
  norm_num at h'

/-- The matrix lifts of the two simple reflections of `SL₃(ℝ)` are `(0 -1 0; 1 0 0; 0 0 1)` and
`(1 0 0; 0 0 -1; 0 1 0)`. -/
theorem simpleReflectionLift_sl3_real :
    ((Matrix.SpecialLinearGroup.simpleReflectionLift (0 : Fin 2) :
        Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
        !![0, -1, 0; 1, 0, 0; 0, 0, 1] ∧
      ((Matrix.SpecialLinearGroup.simpleReflectionLift (1 : Fin 2) :
        Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
        !![1, 0, 0; 0, 0, -1; 0, 1, 0] := by
  constructor
  · show Matrix.transvection (1 : Fin 3) 0 (1 : ℝ) * Matrix.transvection 0 1 (-1) *
      Matrix.transvection 1 0 1 = _
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transvection, Matrix.single_apply,
        Matrix.one_apply]
  · show Matrix.transvection (2 : Fin 3) 1 (1 : ℝ) * Matrix.transvection 1 2 (-1) *
      Matrix.transvection 2 1 1 = _
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transvection, Matrix.single_apply,
        Matrix.one_apply]

/-- The matrix `s_G` of `SL₃(ℝ)` is `1`. -/
theorem sG_sl3_real :
    ((Matrix.SpecialLinearGroup.sG : Matrix.SpecialLinearGroup (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
  have hw : Matrix.SpecialLinearGroup.longestWord 2 = [0, 1, 0] := by decide
  rw [Matrix.SpecialLinearGroup.sG, hw]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, pow_two,
    Matrix.SpecialLinearGroup.coe_mul, simpleReflectionLift_sl3_real.1,
    simpleReflectionLift_sl3_real.2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- Link with the matrix form for `SL₃`: the lifts of the simple reflections of `GL₃` for the
upper triangular pinning are the transposes of `Matrix.SpecialLinearGroup.simpleReflectionLift`,
the lifts for the lower triangular pinning. -/
theorem toMatrix_simpleReflectionLift_eq_transpose :
    toMatrix ((gl3Pinning (k := ℝ)).simpleReflectionLift lower α) =
        ((Matrix.SpecialLinearGroup.simpleReflectionLift (0 : Fin 2) :
          Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)ᵀ ∧
      toMatrix ((gl3Pinning (k := ℝ)).simpleReflectionLift lower β) =
        ((Matrix.SpecialLinearGroup.simpleReflectionLift (1 : Fin 2) :
          Matrix.SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := by
  rw [toMatrix_simpleReflectionLift_α, toMatrix_simpleReflectionLift_β,
    simpleReflectionLift_sl3_real.1, simpleReflectionLift_sl3_real.2]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp

/-- Link with the matrix form for `SL₃`: the element `s_G` of `GL₃(ℝ)` has the matrix of
`Matrix.SpecialLinearGroup.sG`. -/
theorem isSG_lower_iff_sG (g : Points ℝ (GL3 ℝ) ℝ) :
    (gl3Pinning (k := ℝ)).IsSG lower g ↔ toMatrix g =
      ((Matrix.SpecialLinearGroup.sG : Matrix.SpecialLinearGroup (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [isSG_lower_iff, sG_sl3_real, ← map_one (toMatrix (k := ℝ) (R := ℝ))]
  exact ⟨fun h => congrArg _ h, fun h => toMatrix_injective h⟩

end HopfAlgebra.SplitReductiveGroup.TitsLiftTestsGLThree
