/-
Tests for the graded state spaces of open-closed topological field theories.
-/
import Canon.AlgebraicTopology.TQFT.OpenClosed.StateSpace
import Canon.AlgebraicTopology.TQFT.OpenClosed.FieldTheory.Sanity
import Canon.Lemmas.ComplementaryLemmas.OpenClosed.Clifford.Theory
import Canon.Lemmas.OpenClosedTFT.ScalarTheory

/-!
Tests for the graded state spaces: the scalar theory has one bosonic state in every sector and
no fermionic one; the open strings of the Clifford theory have bosonic and fermionic states; every
state is in one way a bosonic plus a fermionic state; the degrees are those which the products keep,
which decide the sign of exchanging two closed strings, and which the half-strip of the string from
`a` to `b` leaves alone in that sector.
-/

noncomputable section

namespace OpenClosedTopologicalFieldTheory.StateSpaceSanity

open TensorProduct OpenClosedTopologicalFieldTheory ComplementaryLemmas.OpenClosedTFT
open scoped Manifold ContDiff

variable {L : Type}

/-- **The scalar theory.**  Every state of every sector is bosonic, only zero is fermionic, and
every sector has a nonzero state. -/
theorem gradedStateSpace_scalarTheory (L : Type) (k : Option (L × L)) :
    ((scalarTheory L).gradedStateSpace k).part 0 = ⊤ ∧
      ((scalarTheory L).gradedStateSpace k).part 1 = ⊥ ∧
      ∃ x : (scalarTheory L).H k, x ≠ 0 :=
  ⟨rfl, rfl, ⟨(1 : ℂ), one_ne_zero (α := ℂ)⟩⟩

/-- A string which has basis states of the degree `e` in the Clifford theory has, up to a factor,
one state of this degree. -/
theorem finrank_part_stateGrading (s : Option (L × L)) {e : ZMod 2} (he : e = 0 ∨ s.isSome) :
    Module.finrank ℂ ((ComplementaryLemmas.Clifford.stateGrading s).part e) = 1 := by
  let d : ComplementaryLemmas.Clifford.Parity s := ⟨e, he⟩
  refine finrank_eq_one ⟨Pi.single d 1, ComplementaryLemmas.Clifford.single_mem s d⟩ (fun h => ?_)
    fun w => ⟨w.1 d, Subtype.ext (funext fun d' => ?_)⟩
  · have h1 : (Pi.single d 1 : ComplementaryLemmas.Clifford.States s) d = 0 :=
      congrFun (congrArg Subtype.val h) d
    rw [Pi.single_eq_same] at h1
    exact one_ne_zero h1
  · by_cases h : d' = d
    · subst h
      simp
    · have h1 := w.2 d' fun h2 => h (Subtype.ext h2)
      simp [h, h1]

/-- **The Clifford theory.**  There is a theory in which every open string has, up to a factor, one
bosonic and one fermionic state, and the closed string has one bosonic and no fermionic state. -/
theorem exists_fermionic_states (L : Type) [Nonempty L] :
    ∃ T : OpenClosedTopologicalFieldTheory.{0} L,
      (∀ a b, Module.finrank ℂ ((T.gradedStateSpace (some (a, b))).part 0) = 1 ∧
        Module.finrank ℂ ((T.gradedStateSpace (some (a, b))).part 1) = 1) ∧
      Module.finrank ℂ ((T.gradedStateSpace none).part 0) = 1 ∧
      (T.gradedStateSpace none).part 1 = ⊥ := by
  refine ⟨ComplementaryLemmas.Clifford.cliffordTheory L, fun a b =>
    ⟨finrank_part_stateGrading _ (.inl rfl), finrank_part_stateGrading _ (.inr rfl)⟩,
    finrank_part_stateGrading _ (.inl rfl),
    (Submodule.eq_bot_iff _).2 fun x hx => funext fun d => ?_⟩
  rcases d.2 with h | h
  · exact hx d (by rw [h]; exact zero_ne_one)
  · exact absurd h Bool.false_ne_true

/-- **Bosons and fermions.**  Every state is in one way the sum of a bosonic and a fermionic
state. -/
theorem existsUnique_bosonic_add_fermionic (T : OpenClosedTopologicalFieldTheory.{0} L)
    (k : Option (L × L)) (x : T.H k) :
    ∃! y : (T.gradedStateSpace k).part 0 × (T.gradedStateSpace k).part 1,
      (y.1 : T.H k) + (y.2 : T.H k) = x := by
  refine ⟨(Submodule.prodEquivOfIsCompl _ _ (T.gradedStateSpace k).isCompl).symm x, ?_,
    fun y hy => ?_⟩
  · exact (Submodule.prodEquivOfIsCompl _ _ (T.gradedStateSpace k).isCompl).apply_symm_apply x
  · exact (LinearEquiv.eq_symm_apply _).2 hy

/-- **The products keep the degree.**  A product with one output carries states of the degrees
`d i` to a state of degree `∑ d i`. -/
theorem gradedStateSpace_Φ_mem_part (T : OpenClosedTopologicalFieldTheory.{0} L) {m : ℕ}
    {a : Fin m → Option (L × L)} {s : Option (L × L)}
    {S : OpenClosedBorderedSurface.{0} L} {inc : Fin m → Fin S.n} {out : Fin 1 → Fin S.n}
    [ConnectedSpace S.W] (hT : HasOddMetric T.grading T.Φ → IsTreeLevel S (out 0))
    (h : IsEnumeration S a (fun _ => s) inc out) {d : Fin m → ZMod 2} {x : ∀ i, T.H (a i)}
    (hx : ∀ i, x i ∈ (T.gradedStateSpace (a i)).part (d i)) :
    PiTensorProduct.subsingletonEquiv (0 : Fin 1) (T.Φ S h (⨂ₜ[ℂ] i, x i)) ∈
      (T.gradedStateSpace s).part (∑ i, d i) :=
  Sanity.Φ_mem_part T hT h hx

/-- **Exchanging two states.**  Listing two incoming closed strings in the other order gives the
sign `-1` exactly when both states are fermionic. -/
theorem gradedStateSpace_swap_sign (T : OpenClosedTopologicalFieldTheory.{0} L)
    (hT : ¬ HasOddMetric T.grading T.Φ)
    {S : OpenClosedBorderedSurface.{0} L} {n : ℕ} {b : Fin n → Option (L × L)}
    {inc : Fin 2 → Fin S.n} {out : Fin n → Fin S.n}
    (h : IsEnumeration S (fun _ => none) b inc out) {d : Fin 2 → ZMod 2}
    {x : Fin 2 → T.H none} (hx : ∀ i, x i ∈ (T.gradedStateSpace none).part (d i)) :
    T.Φ S h (⨂ₜ[ℂ] i, x i) = (-1 : ℂ) ^ (d 0 * d 1).val •
      T.Φ S (Sanity.isEnumeration_comp_inc S h (Equiv.swap 0 1))
        (⨂ₜ[ℂ] i, x (Equiv.swap 0 1 i)) :=
  Sanity.Φ_swap_inc T hT h hx

/-- **The string from `a` to `b`.**  There is a half-strip whose strings run from `a` to `b`, and
it carries each state of `T.H (some (a, b))` of degree `e` to the same state. -/
theorem exists_halfStrip_fixing_states (a b : L) :
    ∃ (S : OpenClosedBorderedSurface.{0} L) (inc out : Fin 1 → Fin S.n)
      (h : IsEnumeration S (fun _ => some (a, b)) (fun _ => some (a, b)) inc out),
      S.IsOpenStringBoundary (inc 0) a b ∧
      ∀ (T : OpenClosedTopologicalFieldTheory.{0} L) (e : ZMod 2) (x : T.H (some (a, b))),
        x ∈ (T.gradedStateSpace (some (a, b))).part e →
          PiTensorProduct.subsingletonEquiv (0 : Fin 1) (T.Φ S h (⨂ₜ[ℂ] _, x)) = x := by
  obtain ⟨S, inc, out, h, hS, -, hΦ⟩ := Sanity.exists_isEnumeration_halfStrip b a
  refine ⟨S, inc, out, h, (h.2.2.1 0).2.2, fun T e x _ => ?_⟩
  rw [hΦ T]
  exact PiTensorProduct.subsingletonEquiv_apply_tprod _ _

end OpenClosedTopologicalFieldTheory.StateSpaceSanity

end
