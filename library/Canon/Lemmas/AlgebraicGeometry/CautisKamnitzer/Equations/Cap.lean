/-
The equation of the cap correspondence on a stack chart.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Equations.StepCoord

/-!
# The equation of a cap

In the chart of a word `w` let `M` frame `L j` and let `t` be the coordinate of the step `j + 1`.
Then `z` maps `L (j+2)` into `L j` exactly when one element vanishes: `t - s` if the letters `j` and
`j + 1` differ, `1 - t s` if they agree, where the entry `s` of `M` involves no coordinate of index
`j` or more.

## Main results

* `CautisKamnitzer.Chain.smul_shift_stepVector_mem_iff`
* `CautisKamnitzer.Chain.map_shift_member_le_iff_capEquation`
* `CautisKamnitzer.capEquation_of_ne`, `CautisKamnitzer.capEquation_of_eq`
-/

noncomputable section

namespace CautisKamnitzer

open Submodule Matrix

variable {A B : Type} [CommRing A] [CommRing B] {N n j : ℕ}

/-- The entry `s` of a frame matrix of `L j` which enters the equation of a cap at `j`. -/
def capEntry (w : ℕ → Fin 2) (hj : j < N) (M : Matrix (Fin 2 × Fin N) (Fin j) A) : A :=
  (M *ᵥ liftCoeff (stack w hj.le) (height w (j + 1)) (Pi.single (1 - w j) 1))
    (top (isStack_stack w hj) (w j))

/-- The equation of the cap at `j`, in the coordinate `t` of the step `j + 1`. -/
def capEquation (w : ℕ → Fin 2) (hj : j < N) (M : Matrix (Fin 2 × Fin N) (Fin j) A) (t : A) : A :=
  Chain.stepValues (w (j + 1)) t (w j) -
    Chain.stepValues (w (j + 1)) t (1 - w j) * capEntry w hj M

/-- For different letters the equation is `t - s`. -/
theorem capEquation_of_ne {w : ℕ → Fin 2} {hj : j < N} (h : w (j + 1) ≠ w j)
    (M : Matrix (Fin 2 × Fin N) (Fin j) A) (t : A) :
    capEquation w hj M t = t - capEntry w hj M := by
  rw [capEquation, Chain.stepValues, if_neg (Ne.symm h), Chain.stepValues,
    if_pos (show 1 - w j = w (j + 1) by omega), one_mul]

/-- For equal letters the equation is `1 - t s`. -/
theorem capEquation_of_eq {w : ℕ → Fin 2} {hj : j < N} (h : w (j + 1) = w j)
    (M : Matrix (Fin 2 × Fin N) (Fin j) A) (t : A) :
    capEquation w hj M t = 1 - t * capEntry w hj M := by
  rw [capEquation, Chain.stepValues, if_pos h.symm, Chain.stepValues,
    if_neg (show ¬ 1 - w j = w (j + 1) by omega)]

/-- The entry commutes with base change. -/
theorem capEntry_map (f : A →+* B) (w : ℕ → Fin 2) (hj : j < N)
    (M : Matrix (Fin 2 × Fin N) (Fin j) A) : capEntry w hj (M.map f) = f (capEntry w hj M) := by
  rw [capEntry, capEntry, RingHom.map_mulVec]
  congr 2
  funext l
  have hsingle (c : Fin 2) : f ((Pi.single (1 - w j) 1 : Fin 2 → A) c) = (Pi.single (1 - w j) 1 : Fin 2 → B) c := by
    by_cases h : c = 1 - w j
    · subst h
      simp
    · simp [h]
  simp only [Function.comp_apply, liftCoeff, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with h
  · exact (hsingle _).symm
  · exact (map_zero f).symm

/-- The equation commutes with base change. -/
theorem capEquation_map (f : A →+* B) (w : ℕ → Fin 2) (hj : j < N)
    (M : Matrix (Fin 2 × Fin N) (Fin j) A) (t : A) :
    capEquation w hj (M.map f) (f t) = f (capEquation w hj M t) := by
  simp only [capEquation, map_sub, map_mul, capEntry_map]
  have hs (c : Fin 2) : f (Chain.stepValues (w (j + 1)) t c) =
      Chain.stepValues (w (j + 1)) (f t) c := by
    simp only [Chain.stepValues]
    split_ifs <;> simp
  rw [hs, hs]

namespace Chain

/-- An element of the next member lies in the member when its value off the frame vanishes. -/
theorem mem_iff_residual_eq_zero {k : ℕ} {S : Submodule A (Fin 2 × Fin N → A)}
    {f : Fin k → Fin 2 × Fin N} {M : Matrix (Fin 2 × Fin N) (Fin k) A} (hM : S.IsFrameMatrix f M)
    {v : Fin 2 × Fin N → A} (hv : v ∘ f = 0) {p : Fin 2 × Fin N} (hp : v p = 1)
    {x : Fin 2 × Fin N → A} (hx : x ∈ S ⊔ span A {v}) :
    x ∈ S ↔ residual M f x p = 0 := by
  obtain ⟨l, hl, y, hy, rfl⟩ := mem_sup.1 hx
  obtain ⟨c, rfl⟩ := mem_span_singleton.1 hy
  have hres : residual M f (l + c • v) = c • v := by
    have h1 : (l + c • v) ∘ f = l ∘ f := funext fun i => by
      have := congrFun hv i
      simp only [Function.comp_apply, Pi.zero_apply] at this
      simp [this]
    rw [residual, h1, hM.mem_iff.1 hl, add_sub_cancel_left]
  rw [hres, Pi.smul_apply, hp, smul_eq_mul, mul_one]
  refine ⟨fun h => ?_, fun h => by rw [h, zero_smul, add_zero]; exact hl⟩
  have hc : c • v ∈ S := (S.add_mem_iff_right hl).1 h
  have h0 := hM.eq_zero_of_comp hc (funext fun i => by
    have := congrFun hv i
    simp only [Function.comp_apply, Pi.zero_apply] at this
    simp [this])
  simpa [hp] using congrFun h0 p

/-- A multiple of the image under `z` of the second new vector lies in `L j` when that multiple of
the equation of the cap vanishes. -/
theorem smul_shift_stepVector_mem_iff {w : ℕ → Fin 2} {hn : n ≤ N} {L : Chain A N n}
    (hL : L.IsFramedBy (stackFrame w hn)) (hj : j + 2 ≤ n)
    {M : Matrix (Fin 2 × Fin N) (Fin j) A}
    (hM : (L.member j).IsFrameMatrix (stack w (show j ≤ N by omega)) M)
    {M₁ : Matrix (Fin 2 × Fin N) (Fin (j + 1)) A}
    (hM₁ : (L.member (j + 1)).IsFrameMatrix (stack w (show j + 1 ≤ N by omega)) M₁) (c t : A) :
    c • shift A N (stepVector w (show j + 1 < N by omega) M₁ t) ∈ L.member j ↔
      c * capEquation w (show j < N by omega) M t = 0 := by
  have hjN : j < N := by omega
  have hj1 : j + 1 < N := by omega
  obtain ⟨t₀, M₀, hM₀, e₀⟩ := exists_isStepCoord hL (k := j) (by omega)
  obtain rfl := hM₀.unique hM
  let v := stepVector w hjN M₀ t₀
  have hv0 : v ∘ stack w hjN.le = 0 := lift_comp (isStack_stack w hjN) hM₀ _
  have hvp : v (top (isStack_stack w hjN) (w j)) = 1 := by
    show lift _ _ _ _ _ = 1
    rw [lift_top (isStack_stack w hjN) hM₀, stepValues, if_pos rfl]
  let a := liftCoeff (stack w hj1.le) (height w (j + 1)) (stepValues (w (j + 1)) t)
  have hker : L.member (j + 1) ≤ LinearMap.ker (shift A N ^ (j + 1)) := fun u hu => by
    simpa using L.space_le_ker_shift_pow ⟨j + 1, by omega⟩
      (L.member_eq_space (k := j + 1) (by omega) ▸ hu)
  have hz : shift A N (stepVector w hj1 M₁ t) = M₁ *ᵥ a := shift_lift hM₁ hker hj1 _
  have hzmem : M₁ *ᵥ a ∈ L.member j ⊔ span A {v} := e₀ ▸ hM₁.mulVec_mem a
  rw [mem_iff_residual_eq_zero hM₀ hv0 hvp (smul_mem _ c (hz ▸ hzmem)), hz,
    show residual M₀ (stack w hjN.le) (c • (M₁ *ᵥ a)) =
      c • residual M₀ (stack w hjN.le) (M₁ *ᵥ a) by
        rw [residual, residual, show (c • (M₁ *ᵥ a)) ∘ stack w hjN.le =
          c • ((M₁ *ᵥ a) ∘ stack w hjN.le) from rfl, mulVec_smul, smul_sub],
    Pi.smul_apply, smul_eq_mul]
  suffices h : residual M₀ (stack w hjN.le) (M₁ *ᵥ a) (top (isStack_stack w hjN) (w j)) =
      capEquation w hjN M₀ t by rw [h]
  have hstack := stack_succ w hjN
  have hcomp : (M₁ *ᵥ a) ∘ stack w hj1.le = a := hM₁.mulVec_comp a
  have hp : (M₁ *ᵥ a) (top (isStack_stack w hjN) (w j)) = stepValues (w (j + 1)) t (w j) := by
    have h := congrFun hcomp (Fin.last j)
    simp only [Function.comp_apply] at h
    rw [show stack w hj1.le (Fin.last j) = top (isStack_stack w hjN) (w j) by
      rw [hstack, Fin.snoc_last]] at h
    rw [h]
    show (if _ then _ else _) = _
    rw [if_pos ?_]
    · rfl
    · show height w j (w j) + 1 = height w (j + 1) (w j)
      rw [height_succ, if_pos rfl]
  have hlow : (M₁ *ᵥ a) ∘ stack w hjN.le = stepValues (w (j + 1)) t (1 - w j) •
      liftCoeff (stack w hjN.le) (height w (j + 1)) (Pi.single (1 - w j) 1) := by
    funext l
    have h := congrFun hcomp l.castSucc
    simp only [Function.comp_apply] at h
    rw [show stack w hj1.le l.castSucc = stack w hjN.le l by rw [hstack, Fin.snoc_castSucc]] at h
    rw [Function.comp_apply, h, Pi.smul_apply, smul_eq_mul]
    simp only [a, liftCoeff, LinearMap.coe_mk, AddHom.coe_mk,
      show stack w hj1.le l.castSucc = stack w hjN.le l by rw [hstack, Fin.snoc_castSucc]]
    split_ifs with hl
    · rcases eq_or_ne (stack w hjN.le l).1 (1 - w j) with hc | hc
      · rw [hc, Pi.single_eq_same, mul_one]
      · exfalso
        have hwj : (stack w hjN.le l).1 = w j := by omega
        have h1 := (isStack_stack w hjN).2.1 l
        rw [hwj] at h1 hl
        rw [height_succ, if_pos rfl] at hl
        omega
    · rw [mul_zero]
  rw [residual, Pi.sub_apply, hp, hlow, mulVec_smul, Pi.smul_apply, smul_eq_mul]
  rfl

/-- **The equation of a cap on a stack chart.** -/
theorem map_shift_member_le_iff_capEquation {w : ℕ → Fin 2} {hn : n ≤ N} {L : Chain A N n}
    (hL : L.IsFramedBy (stackFrame w hn)) (hj : j + 2 ≤ n)
    {M : Matrix (Fin 2 × Fin N) (Fin j) A}
    (hM : (L.member j).IsFrameMatrix (stack w (show j ≤ N by omega)) M) {t : A}
    (ht : IsStepCoord w (show j + 1 < N by omega) L t) :
    (L.member (j + 2)).map (shift A N) ≤ L.member j ↔
      capEquation w (show j < N by omega) M t = 0 := by
  obtain ⟨M₁, hM₁, e₁⟩ := ht
  have h := smul_shift_stepVector_mem_iff hL hj hM hM₁ 1 t
  rw [one_smul, one_mul] at h
  rw [show L.member (j + 2) = _ from e₁, Submodule.map_sup, sup_le_iff, map_span,
    Set.image_singleton, span_singleton_le_iff_mem, ← h]
  exact and_iff_right (L.map_shift_member (by omega))

end Chain

end CautisKamnitzer
