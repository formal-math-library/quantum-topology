/-
Every strong Kirby colour gives an invariant of closed oriented 3-manifolds.
-/
import Canon.Bridge.Proofs.Export.FiniteType.BlowUpClosure
import Canon.Kirby.Proofs.Kirby
import Canon.Lemmas.Braid.ClosureFraming
import Canon.Lemmas.Braid.ClosureInertia
import Canon.Lemmas.Manifold.Orientation.HomeomorphInterior
import Canon.Lemmas.QuantumInvariant.FirstKirbyMove

/-!
# The invariant of a strong Kirby colour

Let `Ω` be a strong Kirby colour of a simple Lie algebra at the level `ζ`
(`WRT.Lie.IsStrongKirbyColor`).  Habiro and Lê divide the value at `ζ` of the link invariant with
`Ω` on every component by the values of the unknots with framing `1` and `-1`, to the numbers of
positive and of negative eigenvalues of the linking matrix.  The quotient does not change under
Kirby moves, so it depends on the surgery manifold alone.

## Main results

* `Checks.StrongKirby.kirbyQuotient_eq_of_equivalent`: framed links related by Kirby moves have
  the same quotient.
* `Checks.StrongKirby.kirbyQuotient_eq_of_isSurgery`: the quotient is an invariant of the
  3-manifold.
-/

noncomputable section

open scoped Manifold ContDiff Kronecker
open QuantumGroup QuantumInvariant QuantumInvariant.IsLinkValue ReshetikhinTuraev WRT.Lie

namespace Checks.StrongKirby

/-- A word followed by a crossing on two new strands. -/
abbrev appendKink {n : ℕ} (w : List (Fin (n - 1) × Bool)) (b : Bool) :
    List (Fin (n + 2 - 1) × Bool) :=
  w.map liftLetter ++ [(⟨n, by omega⟩, b)]

section Operator

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K]

/-- The operator of a word with one more letter at its end. -/
theorem wordOp_append_singleton (c : Matrix (ι × ι) (ι × ι) K) (w : List (Fin (n - 1) × Bool))
    (l : Fin (n - 1) × Bool) :
    (wordOp c (w ++ [l]) : Matrix (Fin n → ι) (Fin n → ι) K) =
      siteOp l.1 (if l.2 then c else c⁻¹) * wordOp c w := by
  induction w with
  | nil => simp [wordOp]
  | cons a w ih => rw [List.cons_append, wordOp, ih, wordOp, Matrix.mul_assoc]

/-- A crossing on two new strands may come first or last. -/
theorem wordOp_appendKink (c : Matrix (ι × ι) (ι × ι) K) (w : List (Fin (n - 1) × Bool))
    (b : Bool) :
    (wordOp c (appendKink w b) : Matrix (Fin (n + 2) → ι) (Fin (n + 2) → ι) K) =
      wordOp c (addKink w b) := by
  rw [wordOp_append_singleton, wordOp_addKink, wordOp_map_liftLetter, siteOp_new,
    Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

end Operator

/-- A crossing on two new strands may come first or last. -/
theorem strandPerm_appendKink {n : ℕ} (w : List (Fin (n - 1) × Bool)) (b : Bool) :
    Braid.strandPerm (appendKink w b) = Braid.strandPerm (addKink w b) := by
  rw [Braid.strandPerm_append, addKink, Braid.strandPerm_cons, Braid.strandPerm_cons,
    Braid.strandPerm_nil, one_mul]
  refine Equiv.ext fun y => ?_
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, adjSwap_new]
  have hnew : ∀ z : Fin (n + 2), n ≤ z.val →
      Braid.strandPerm (w.map liftLetter) z = z := fun z => strandPerm_map_liftLetter_of_le w
  rcases eq_liftPos_or y with ⟨x, rfl⟩ | rfl | rfl
  · rw [Equiv.swap_apply_of_ne_of_ne (liftPos_ne_newPos₀ x) (liftPos_ne_newPos₁ x),
      strandPerm_map_liftLetter_liftPos,
      Equiv.swap_apply_of_ne_of_ne (liftPos_ne_newPos₀ _) (liftPos_ne_newPos₁ _)]
  · rw [hnew _ (by simp [newPos₀]), Equiv.swap_apply_left, hnew _ (by simp [newPos₁])]
  · rw [hnew _ (by simp [newPos₁]), Equiv.swap_apply_right, hnew _ (by simp [newPos₀])]

section Value

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {N n : ℕ}

/-- With one colour on all components the state sum depends on the permutation and on the operator
of the word alone. -/
theorem braidValue_const_eq {K : Type*} [Field K] (s : Kˣ)
    (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix (Fin N) (Fin N) K)
    (col : Fin N → I → ℤ) (c : Matrix (Fin N × Fin N) (Fin N × Fin N) K)
    {w w' : List (Fin (n - 1) × Bool)} (hp : Braid.strandPerm w = Braid.strandPerm w')
    (ho : (wordOp c w : Matrix (Fin n → Fin N) (Fin n → Fin N) K) = wordOp c w')
    (Ω : (I → ℤ) → K) :
    braidValue C s ρ col c w (fun _ => Ω) = braidValue C s ρ col c w' fun _ => Ω := by
  have h : ∀ (v : List (Fin (n - 1) × Bool)) (a b : Fin n),
      Component.mk v a = Component.mk v b ↔ (Braid.strandPerm v).SameCycle a b :=
    fun v a b => Quotient.eq''
  unfold braidValue
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [ho]
  exact congrArg (· * _) (Finset.prod_congr rfl fun j _ =>
    if_congr (forall_congr' fun i => not_congr (by rw [h, h, hp])) rfl rfl)

variable (ζ : ℂ)
  (ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ))
  (col : Fin N → I → ℤ) (c : Matrix (Fin N × Fin N) (Fin N × Fin N) (RatFunc ℂ))
  (Ω : (I → ℤ) → RatFunc ℂ)

/-- The value of a link with an unlinked unknot of framing `±1`. -/
theorem value_appendKink (w : List (Fin (n - 1) × Bool)) (b : Bool)
    (hb : IsStrongKirbyColor.value C ζ ρ col c Ω ([(0, b)] : List (Fin (2 - 1) × Bool)) ≠ 0) :
    IsStrongKirbyColor.value C ζ ρ col c Ω (appendKink w b) =
      IsStrongKirbyColor.value C ζ ρ col c Ω w *
        IsStrongKirbyColor.value C ζ ρ col c Ω ([(0, b)] : List (Fin (2 - 1) × Bool)) := by
  unfold IsStrongKirbyColor.value at hb ⊢
  rw [braidValue_const_eq C ratParam ρ col c (strandPerm_appendKink w b) (wordOp_appendKink c w b),
    braidValue_addKink]
  exact RatFunc.eval_mul_of_eval_ne_zero _ hb

/-- The quotient of Habiro and Lê: the value of the closure of a word with `Ω` on every component,
divided by the values of the unknots with framing `1` and `-1`, to the numbers of positive and of
negative eigenvalues of the linking matrix. -/
def kirbyQuotient (w : List (Fin (n - 1) × Bool)) : ℂ :=
  IsStrongKirbyColor.value C ζ ρ col c Ω w /
    (IsStrongKirbyColor.value C ζ ρ col c Ω ([(0, true)] : List (Fin (2 - 1) × Bool)) ^
        ((linkingMatrix w).map (Int.cast : ℤ → ℝ)).posInertia *
      IsStrongKirbyColor.value C ζ ρ col c Ω ([(0, false)] : List (Fin (2 - 1) × Bool)) ^
        ((linkingMatrix w).map (Int.cast : ℤ → ℝ)).negInertia)

end Value

section Invariance

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {ζ : ℂ}
  {Ω : (I → ℤ) → RatFunc ℂ} {N : ℕ}
  {ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ)}
  {col : Fin N → I → ℤ} {w₀ : List I} {m m' n n' : ℕ}
  {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m'}
  {w : List (Fin (n - 1) × Bool)} {w' : List (Fin (n' - 1) × Bool)}
  {e : Fin m → Component w} {e' : Fin m' → Component w'}

/-- Two words with equal values and equal numbers of positive and negative eigenvalues have the
same quotient. -/
theorem kirbyQuotient_congr {c : Matrix (Fin N × Fin N) (Fin N × Fin N) (RatFunc ℂ)}
    (hv : IsStrongKirbyColor.value C ζ ρ col c Ω w = IsStrongKirbyColor.value C ζ ρ col c Ω w')
    (hp : ((linkingMatrix w).map (Int.cast : ℤ → ℝ)).posInertia =
      ((linkingMatrix w').map (Int.cast : ℤ → ℝ)).posInertia)
    (hn : ((linkingMatrix w).map (Int.cast : ℤ → ℝ)).negInertia =
      ((linkingMatrix w').map (Int.cast : ℤ → ℝ)).negInertia) :
    kirbyQuotient C ζ ρ col c Ω w = kirbyQuotient C ζ ρ col c Ω w' := by
  rw [kirbyQuotient, kirbyQuotient, hv, hp, hn]

/-- Isotopic framed links have the same quotient. -/
theorem kirbyQuotient_eq_of_isotopic (hΩ : IsStrongKirbyColor C ζ Ω)
    (hρ : IsHighestWeightSum C ratParam ρ col) (hw₀ : C.IsLongestWord w₀)
    (hs : Function.support Ω ⊆ Set.range col) (h : Braid.IsFramedClosure w L e)
    (h' : Braid.IsFramedClosure w' L' e') (hL : L.IsotopicB L') :
    kirbyQuotient C ζ ρ col (braiding C ratParam ρ ρ w₀) Ω w =
      kirbyQuotient C ζ ρ col (braiding C ratParam ρ ρ w₀) Ω w' :=
  kirbyQuotient_congr
    (((hΩ.2.2.2 N ρ col w₀ hρ hw₀ hs).2.2 n n' m m' w w' L L' e e' h h').1 hL)
    (h.posInertia_eq_of_isotopic h' hL) (h.negInertia_eq_of_isotopic h' hL)

/-- **The first Kirby move.** An unlinked unknot of framing `±1` does not change the quotient. -/
theorem kirbyQuotient_eq_of_isBlowUp (hΩ : IsStrongKirbyColor C ζ Ω)
    (hρ : IsHighestWeightSum C ratParam ρ col) (hw₀ : C.IsLongestWord w₀)
    (hs : Function.support Ω ⊆ Set.range col) (h : Braid.IsFramedClosure w L e)
    (h' : Braid.IsFramedClosure w' L' e') (hL : Kirby.IsBlowUp L L') :
    kirbyQuotient C ζ ρ col (braiding C ratParam ρ ρ w₀) Ω w =
      kirbyQuotient C ζ ρ col (braiding C ratParam ρ ρ w₀) Ω w' := by
  obtain ⟨b, B, e₁, hB, hcl, -, hp, hn⟩ := Export.exists_isFramedClosure_of_isBlowUp h hL
  rw [kirbyQuotient_eq_of_isotopic hΩ hρ hw₀ hs h' hcl hB]
  change _ = kirbyQuotient C ζ ρ col (braiding C ratParam ρ ρ w₀) Ω (appendKink w b)
  obtain ⟨hpos, hneg, -⟩ := hΩ.2.2.2 N ρ col w₀ hρ hw₀ hs
  have hp' := hcl.posInertia_linkingMatrix.trans hB.posInertia_linkingMatrix_eq
  have hn' := hcl.negInertia_linkingMatrix.trans hB.negInertia_linkingMatrix_eq
  rw [hp, ← h.posInertia_linkingMatrix] at hp'
  rw [hn, ← h.negInertia_linkingMatrix] at hn'
  change ((linkingMatrix (appendKink w b)).map _).posInertia = _ at hp'
  change ((linkingMatrix (appendKink w b)).map _).negInertia = _ at hn'
  rw [kirbyQuotient, kirbyQuotient, hp', hn']
  cases b
  · rw [value_appendKink C ζ ρ col _ Ω w false hneg, cond_false, cond_false, add_zero, pow_succ]
    field_simp
  · rw [value_appendKink C ζ ρ col _ Ω w true hpos, cond_true, cond_true, add_zero, pow_succ]
    field_simp

/-- **The quotient of a strong Kirby colour is unchanged by Kirby moves.** -/
theorem kirbyQuotient_eq_of_equivalent (hΩ : IsStrongKirbyColor C ζ Ω)
    (hρ : IsHighestWeightSum C ratParam ρ col) (hw₀ : C.IsLongestWord w₀)
    (hs : Function.support Ω ⊆ Set.range col) (h : Braid.IsFramedClosure w L e)
    (h' : Braid.IsFramedClosure w' L' e') (hL : Kirby.Equivalent L L') :
    kirbyQuotient C ζ ρ col (braiding C ratParam ρ ρ w₀) Ω w =
      kirbyQuotient C ζ ρ col (braiding C ratParam ρ ρ w₀) Ω w' := by
  suffices key : ∀ a b : Σ k, Knot.IntFramedLink (𝓡 3)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k,
      Relation.EqvGen (fun a b => a.2.IsotopicB b.2 ∨ Kirby.IsMove a.2 b.2) a b →
      ∀ (n n' : ℕ) (w : List (Fin (n - 1) × Bool)) (w' : List (Fin (n' - 1) × Bool))
        (e : Fin a.1 → Component w) (e' : Fin b.1 → Component w'),
        Braid.IsFramedClosure w a.2 e → Braid.IsFramedClosure w' b.2 e' →
          kirbyQuotient C ζ ρ col (braiding C ratParam ρ ρ w₀) Ω w =
            kirbyQuotient C ζ ρ col (braiding C ratParam ρ ρ w₀) Ω w' from
    key _ _ hL n n' w w' e e' h h'
  intro a b hab
  induction hab with
  | rel a b hab =>
    intro n n' w w' e e' h h'
    rcases hab with hi | (hb | hb) | hh
    · exact kirbyQuotient_eq_of_isotopic hΩ hρ hw₀ hs h h' hi
    · exact kirbyQuotient_eq_of_isBlowUp hΩ hρ hw₀ hs h h' hb
    · exact (kirbyQuotient_eq_of_isBlowUp hΩ hρ hw₀ hs h' h hb).symm
    · exact kirbyQuotient_congr
        (((hΩ.2.2.2 N ρ col w₀ hρ hw₀ hs).2.2 n n' _ _ w w' _ _ e e' h h').2.1 hh)
        (h.posInertia_eq_of_isHandleSlide h' hh) (h.negInertia_eq_of_isHandleSlide h' hh)
  | refl a =>
    exact fun n n' w w' e e' h h' =>
      kirbyQuotient_eq_of_isotopic hΩ hρ hw₀ hs h h' (Knot.IntFramedLink.IsotopicB.refl _)
  | symm a b _ ih => exact fun n n' w w' e e' h h' => (ih _ _ _ _ _ _ h' h).symm
  | trans a b c _ _ ih ih' =>
    intro n n' w w' e e' h h'
    obtain ⟨k, v, f, hv⟩ := b.2.exists_isFramedClosure
    exact (ih _ _ _ _ _ _ h hv).trans (ih' _ _ _ _ _ _ hv h')

/-- **A strong Kirby colour gives an invariant of closed connected oriented 3-manifolds.** Two
framed links with the same surgery manifold have the same quotient. -/
theorem kirbyQuotient_eq_of_isSurgery (hΩ : IsStrongKirbyColor C ζ Ω)
    (hρ : IsHighestWeightSum C ratParam ρ col) (hw₀ : C.IsLongestWord w₀)
    (hs : Function.support Ω ⊆ Set.range col) (h : Braid.IsFramedClosure w L e)
    (h' : Braid.IsFramedClosure w' L' e') {M : Type} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M]
    [ConnectedSpace M] {o : Manifold.Orientation (𝓡∂ 3) M} (hM : Kirby.IsSurgery L M o)
    (hM' : Kirby.IsSurgery L' M o) :
    kirbyQuotient C ζ ρ col (braiding C ratParam ρ ρ w₀) Ω w =
      kirbyQuotient C ζ ρ col (braiding C ratParam ρ ρ w₀) Ω w' :=
  kirbyQuotient_eq_of_equivalent hΩ hρ hw₀ hs h h'
    ((Kirby.exists_homeomorphPreserves_iff_equivalent_proved.2 m m' L L' M o M o hM hM').1
      ⟨Homeomorph.refl M, o.homeomorphPreserves_id⟩)

end Invariance

end Checks.StrongKirby

end
