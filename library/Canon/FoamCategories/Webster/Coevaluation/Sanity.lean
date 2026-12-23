import Canon.FoamCategories.Webster.Coevaluation
import Canon.Lemmas.FoamCategories.Webster.MiddleRep
import Canon.KLR.CupCap.Sanity
import Canon.Lemmas.KLR.CupCapExamples
import Canon.Lemmas.KLR.OneBlackStrand
import Canon.Lemmas.KLR.TensorProductModuleExamples
import Canon.Lemmas.KLR.StendhalDividedIdempotent
import Canon.Lemmas.KLR.TensorProductAlgebra
import Canon.Lemmas.QuantumGroup.CartanExamples
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.Tactic.FinCases
import Canon.Lemmas.FoamCategories.Webster.LongestWords
import Canon.Lemmas.FurtherTheory.Webster.CapFree
import Canon.Lemmas.FloerLinks.Webster.BoxShiftDual
import Canon.Lemmas.KhovanovStudies.Webster.InsertDescent
import Canon.Lemmas.KhovanovStudies.WebsterCapScalar.AsymmetricParameters
import Canon.Lemmas.KhovanovStudies.WebsterCapBeside.Block
import Canon.Lemmas.KhovanovStudies.WebsterCapDegree.Homogeneous
import Canon.Lemmas.KhovanovStudies.WebsterCapPassing.Nonvanishing
import Canon.Lemmas.KhovanovStudies.WebsterCapPassing.RedCrossing
import Canon.Lemmas.KhovanovStudies.WebsterCupWord.Bimodule
import Canon.Lemmas.FurtherTheory.Webster.EmptyRow
import Canon.Lemmas.FurtherTheory.Webster.StendhalInsert
import Canon.Lemmas.FurtherTheory.Webster.TrivialCapBasis
import Canon.Lemmas.FurtherTheory.Webster.CapGeneration
import Canon.Lemmas.FurtherTheory.Webster.PolynomialCapForm
import Canon.Lemmas.FurtherTheory.Webster.BoxWord
import Canon.Lemmas.FurtherNotions.WebsterBox.Faithful

/-!
# Tests for the bimodule of a coevaluation

With no strand besides those of the cap the diagrams are placed below the maximum as they are,
and for one letter of weight `1` the bimodule is `L_μ` again: the same elements are zero, the
generator is not zero and has degree `0`. With one strand besides the cap the arrangements below
the maximum are computed on both sides of a red strand. The scalar of a strand that passes under
the cap is `(-1) ^ n` for `𝔰𝔩₂` and weight `n`, and for `𝔰𝔩₃` and `ω₁` it is minus the
coefficient of the variable of that strand. For `𝔰𝔩₂` and weight `2` the cap acts on a plane, so it
is not zero, and its degree is `-D`. For weight `1` the local relations turn a strand that passes
under the cap and back into minus itself, up to a diagram with the strand of the cap outside it,
which confirms the scalar. With a red strand on the left of the cap its right end is the last red
strand below it, and with a black strand on the left of the maximum as well a dot on the strand of
the cap is on the second black strand. For `𝔰𝔩₃` the braid relation past the cap of `ω₁` gives
the scalar, and with asymmetric parameters, as we formalise it, it fails in Lean with the printed one in its place; the two
agree for symmetric coefficients. The diagrams of the cap, placed below any maximum and cut to the
arrangements outside straight, satisfy the local relations, so the relations of the box only
depend on classes of diagrams, and violated arrangements vanish below and above a cap. In general
all reduced words of the longest element give isomorphic bimodules; for a fundamental colour of
`𝔰𝔩₃` both words give the same one.

With no strand besides those of the cap Webster's `K̃` is `L_μ`, for all labels of its ends. The
bimodule `K` is the quotient of `K̃` by the violated diagrams, so in the examples in which a
diagram does not kill the generator of `K` it does not kill that of `K̃`. With labels `0` at both
ends of the cap and one black strand besides it, which is violated, `K̃` is free of rank three
over the algebra at the top and `K` is zero. With red strands of weight `1` on either side of the
cap and no such strand `K` is a line. For `𝔰𝔩₂`, the labels `2`, `1`, `1` and one strand besides
the cap it is free of rank four over `T^λ`.

In general every diagram above a cap can be moved below it, and in every finite type the strands
that leave a maximum give `L_μ` in `K̃`, whatever stands beside them. For `𝔰𝔩₂`, any label of the
cap and any strands besides it the cap is not zero in `K̃`.
-/

namespace FoamCat.WebsterCoevaluationSanity

universe u v

open KLR KLR.CupCap QuantumGroup Webster
open KLR.StendhalTriple (onePos)
open scoped TensorProduct

section Values

variable {k : Type} [Field k] (Q : Fin 2 → Fin 2 → MvPolynomial (Fin 2) k)

/-- Example. A cap on the left of a red strand: the label of the cap goes to the left or to the
right of the outer black strand, and the outer red strand moves to the right of it. -/
theorem insertTriple_left (a b c : Fin 2 → ℕ) (p : Fin 2) :
    let X : StendhalTriple (![a, b, c] ∘ gapSkip (0 : Fin 2)) ({0} : Multiset (Fin 2)) :=
      ⟨⟨fun _ => 0, rfl⟩, ⟨fun _ => 1, fun _ _ _ => le_rfl⟩⟩
    let x : CapPlace ![a, b, c] (0 : Fin 2) ({0} : Multiset (Fin 2)) :=
      ⟨(X, p.cast rfl), fun m => ⟨fun h => absurd h (Nat.not_lt_zero _), fun _ => Fin.le_last _⟩⟩
    let s : StendhalTriple (capPair ![a, b, c] (0 : Fin 2)) ({1} : Multiset (Fin 2)) :=
      ⟨⟨fun _ => 1, rfl⟩, ⟨![0, 1], by decide⟩⟩
    List.ofFn (insertTriple x s).seq.1 = ![[1, 0], [0, 1]] p ∧
      (fun r => ((insertTriple x s).kappa r : ℕ)) = ![![0, 1, 2], ![1, 2, 2]] p := by
  intro X x s
  refine ⟨?_, funext fun r => ?_⟩
  · fin_cases p <;> rfl
  · fin_cases p <;> fin_cases r <;> rfl

/-- Example. A cap on the right of a red strand. -/
theorem insertTriple_right (a b c : Fin 2 → ℕ) (p : Fin 2) :
    let X : StendhalTriple (![c, a, b] ∘ gapSkip (1 : Fin 2)) ({0} : Multiset (Fin 2)) :=
      ⟨⟨fun _ => 0, rfl⟩, ⟨fun _ => 0, fun _ _ _ => le_rfl⟩⟩
    let x : CapPlace ![c, a, b] (1 : Fin 2) ({0} : Multiset (Fin 2)) :=
      ⟨(X, p.cast rfl), fun m => ⟨fun _ => Fin.zero_le _, fun h => absurd h (by simp)⟩⟩
    let s : StendhalTriple (capPair ![c, a, b] (1 : Fin 2)) ({1} : Multiset (Fin 2)) :=
      ⟨⟨fun _ => 1, rfl⟩, ⟨![0, 1], by decide⟩⟩
    List.ofFn (insertTriple x s).seq.1 = ![[1, 0], [0, 1]] p ∧
      (fun r => ((insertTriple x s).kappa r : ℕ)) = ![![0, 0, 1], ![0, 1, 2]] p := by
  intro X x s
  refine ⟨?_, funext fun r => ?_⟩
  · fin_cases p <;> rfl
  · fin_cases p <;> fin_cases r <;> rfl

/-- Example. Two labels between the red ends of the cap keep their order, and the ends stay around
them. -/
theorem insertTriple_two_labels (a b c : Fin 3 → ℕ) (p : Fin 2) :
    let X : StendhalTriple (![a, b, c] ∘ gapSkip (0 : Fin 2)) ({0} : Multiset (Fin 3)) :=
      ⟨⟨fun _ => 0, rfl⟩, ⟨fun _ => 1, fun _ _ _ => le_rfl⟩⟩
    let x : CapPlace ![a, b, c] (0 : Fin 2) ({0} : Multiset (Fin 3)) :=
      ⟨(X, p.cast rfl), fun m => ⟨fun h => absurd h (Nat.not_lt_zero _), fun _ => Fin.le_last _⟩⟩
    let s : StendhalTriple (capPair ![a, b, c] (0 : Fin 2)) ({1, 2} : Multiset (Fin 3)) :=
      ⟨⟨![1, 2], by decide⟩, ⟨![0, 2], by decide⟩⟩
    List.ofFn (insertTriple x s).seq.1 = ![[1, 2, 0], [0, 1, 2]] p ∧
      (fun r => ((insertTriple x s).kappa r : ℕ)) = ![![0, 2, 3], ![1, 3, 3]] p := by
  intro X x s
  refine ⟨?_, funext fun r => ?_⟩
  · fin_cases p <;> rfl
  · fin_cases p <;> fin_cases r <;> rfl

/-- A place of the maximum among the black strands `0` and `1`, no red strand besides those of the
cap. -/
abbrev middle (p : Fin 3) : CapPlace (l := 0) (![0, 0] : Fin (0 + 2) → Fin 3 → ℕ) (0 : Fin 1)
    ({0, 1} : Multiset (Fin 3)) :=
  ⟨(⟨⟨![0, 1], by decide⟩, ⟨fun m => m.elim0, fun m => m.elim0⟩⟩, p.cast rfl), fun m => m.elim0⟩

/-- The strand `2` between the two red ends of the cap. -/
abbrev between : StendhalTriple (capPair (l := 0) (![0, 0] : Fin (0 + 2) → Fin 3 → ℕ) (0 : Fin 1))
    ({2} : Multiset (Fin 3)) :=
  ⟨⟨fun _ => 2, rfl⟩, ⟨![0, 1], by decide⟩⟩

/-- Example. Below the cap its strand `2` stands where the maximum is. The strands `0` and `1` are
on the same side of the maximum when they are still neighbours there, and each is in its outer
place. -/
theorem middle_places (p : Fin 3) :
    List.ofFn (insertTriple (middle p) between).seq.1 = ![[2, 0, 1], [0, 2, 1], [0, 1, 2]] p ∧
      ((middle p).SameSide 0 ↔ [0, 1] <:+: List.ofFn (insertTriple (middle p) between).seq.1) ∧
        outerPlace (middle p) {2} 0 = ![1, 0, 0] p ∧
          outerPlace (middle p) {2} 1 = ![2, 2, 1] p := by
  revert p
  decide

/-- Property. Two strands on the same side of the maximum are those that are still neighbours
below the cap. -/
theorem sameSide_iff_neighbours {l : ℕ} {lamPlus : Fin (l + 2) → Fin 2 → ℕ} {j : Fin (l + 1)}
    {ν g : Multiset (Fin 2)} (x : CapPlace lamPlus j ν) (b : ℕ) (hg : g ≠ 0) :
    x.SameSide b ↔ outerPlace x g (b + 1) = outerPlace x g b + 1 := by
  have := Multiset.card_pos.2 hg
  unfold CapPlace.SameSide outerPlace
  split_ifs <;> omega

/-- Example. The maximum passes a strand when it moves to the right and below the cap its own strand
changes places with that one. -/
theorem middle_passes (p q : Fin 3)
    (b : Fin (Multiset.card (({0, 1} : Multiset (Fin 3)) + {2}) - 1)) :
    (middle p).Passes (middle q) b ↔ p < q ∧
      (insertTriple (middle q) between).seq.1 =
        ((insertTriple (middle p) between).seq.swap b).1 := by
  revert p q b
  decide

/-- Property. A strand that the maximum passes is below the cap on the right of its strands
before and on the left of them after. -/
theorem outerPlace_of_passes {l : ℕ} {lamPlus : Fin (l + 2) → Fin 2 → ℕ} {j : Fin (l + 1)}
    {ν : Multiset (Fin 2)} (x y : CapPlace lamPlus j ν) (g : Multiset (Fin 2)) (b : ℕ)
    (h : x.Passes y b) :
    outerPlace x g b = x.pos + Multiset.card g ∧ outerPlace y g b = x.pos := by
  obtain ⟨h1, h2⟩ := h
  unfold outerPlace
  split_ifs <;> omega

/-- Example. For `𝔰𝔩₂` and weight `n` the scalar is `(-1) ^ n`. -/
theorem capScalar_sl2 (P : Fin 1 → Fin 1 → MvPolynomial (Fin 2) k) :
    capScalar (CartanDatum.typeA 1) P [0] (l := 0) ![fun _ => 1, fun _ => 1] 0 0 = -1 ∧
      capScalar (CartanDatum.typeA 1) P [0] (l := 0) ![fun _ => 2, fun _ => 2] 0 0 = 1 ∧
        capScalar (CartanDatum.typeA 1) P [0] (l := 0) ![fun _ => 3, fun _ => 3] 0 0 = -1 := by
  have e : ∀ n : ℕ, n ≤ 3 → capContent (CartanDatum.typeA 1) [0] (l := 0)
      ![fun _ => n, fun _ => n] 0 = Multiset.replicate n 0 := by decide
  refine ⟨?_, ?_, ?_⟩ <;> rw [capScalar, e _ (by decide)] <;> simp

/-- Example. For `𝔰𝔩₃` and `ω₁` the cap has one strand of each label: the scalar has the sign
of the one with the label of the moving strand and the coefficient of that strand's variable in
`Q` for the other. -/
theorem capScalar_sl3 :
    capScalar (CartanDatum.typeA 2) Q [0, 1, 0] (l := 0) ![![1, 0], ![0, 1]] 0 0 =
        -(Q 0 1).coeff (Finsupp.single 0 1) ∧
      capScalar (CartanDatum.typeA 2) Q [0, 1, 0] (l := 0) ![![1, 0], ![0, 1]] 0 1 =
        -(Q 1 0).coeff (Finsupp.single 0 1) := by
  have e : capContent (CartanDatum.typeA 2) [0, 1, 0] (l := 0) ![![1, 0], ![0, 1]] 0 =
      ({0, 1} : Multiset (Fin 2)) := by decide
  refine ⟨?_, ?_⟩ <;> rw [capScalar, e] <;>
    simp [CartanDatum.typeA, CartanDatum.ofSymm, CartanMatrix.A]

end Values

section Inserting

variable {I : Type u} {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
  {lamPlus : Fin 2 → I → ℕ} {j : Fin 1} (i : I)

/-- With no strand above the cap the arrangement below it is that of the cap. -/
theorem insertTriple_nil (a b : I → ℕ) (x : CapPlace (l := 0) ![a, b] 0 (0 : Multiset I))
    (s : StendhalTriple ![a, b] ({i} : Multiset I)) :
    (insertTriple x s : StendhalTriple ![a, b] ({i} : Multiset I)) = s := by
  have := KLRAlgebra.Seq.subsingleton_of_forall_eq (KLRAlgebra.forall_eq_singleton i)
  have hx : x.pos = 0 := by
    have := x.1.2.isLt
    show (x.1.2 : ℕ) = 0
    simp only [Multiset.card_zero] at this
    omega
  refine StendhalTriple.ext (Subsingleton.elim (α := KLRAlgebra.Seq ({i} : Multiset I)) _ _)
    (OrderHom.ext _ _ (funext fun r => Fin.ext ?_))
  show insertKappa x s r = (s.kappa r : ℕ)
  unfold insertKappa
  rw [dif_neg (by simp), dif_pos (by have := r.isLt; simp; omega), hx, zero_add]
  rfl

/-- With no strand above the cap the diagrams of the cap are placed as they are. -/
theorem insertDiagram_nil (a b : I → ℕ) (x : CapPlace (l := 0) ![a, b] 0 (0 : Multiset I))
    (v : FreeAlgebra k (StendhalAlgebra.Gen (capPair (l := 0) ![a, b] 0) ({i} : Multiset I))) :
    (insertDiagram (Q := Q) x v : TensorProductAlgebra Q ![a, b] ({i} : Multiset I)) =
      TensorProductAlgebra.mk Q ![a, b] (StendhalAlgebra.mk Q ![a, b] v) := by
  classical
  have hins := insertTriple_nil i a b x
  have hx : x.pos = 0 := by
    have := x.1.2.isLt
    show (x.1.2 : ℕ) = 0
    simp only [Multiset.card_zero] at this
    omega
  have e : ∀ g : StendhalAlgebra.Gen ![a, b] ({i} : Multiset I),
      (insertGen (Q := Q) x g : TensorProductAlgebra Q ![a, b] ({i} : Multiset I)) =
      TensorProductAlgebra.mk Q ![a, b]
        (StendhalAlgebra.mk Q ![a, b] (FreeAlgebra.ι k g)) := by
    intro g
    have orth : ∀ {s t : StendhalTriple ![a, b] ({i} : Multiset I)}, s ≠ t →
        TensorProductAlgebra.idem Q ![a, b] s * TensorProductAlgebra.idem Q ![a, b] t = 0 :=
      fun h => by
        simp only [TensorProductAlgebra.idem, ← map_mul,
          StendhalAlgebra.idem_mul_idem_of_ne Q _ h, map_zero]
    have hzero : ∀ {p q p' q' : StendhalTriple ![a, b] ({i} : Multiset I)}
        {X : StendhalAlgebra Q ![a, b] ({i} : Multiset I)}, (p ≠ p' ∨ q' ≠ q) →
        StendhalAlgebra.idem Q ![a, b] p *
          (StendhalAlgebra.idem Q ![a, b] p' * X * StendhalAlgebra.idem Q ![a, b] q') *
            StendhalAlgebra.idem Q ![a, b] q = 0 := by
      rintro p q p' q' X (z | z)
      · rw [← mul_assoc, ← mul_assoc, StendhalAlgebra.idem_mul_idem_of_ne Q _ z, zero_mul,
          zero_mul, zero_mul]
      · rw [mul_assoc, mul_assoc (_ * X), StendhalAlgebra.idem_mul_idem_of_ne Q _ z, mul_zero,
          mul_zero]
    rcases g with s | ⟨y, s⟩ | ⟨⟨y, s⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩
    · show TensorProductAlgebra.idem (ν := ({i} : Multiset I)) Q ![a, b] (insertTriple x s) = _
      rw [hins]
      rfl
    · show dotAt (ν := ({i} : Multiset I)) Q ![a, b] (x.pos + y) *
        TensorProductAlgebra.idem (ν := ({i} : Multiset I)) Q ![a, b] (insertTriple x s) =
          TensorProductAlgebra.mk Q ![a, b] (StendhalAlgebra.dot Q ![a, b] y s)
      rw [hins, hx, zero_add, dotAt, dif_pos y.isLt, finsum_eq_sum_of_fintype]
      refine (Finset.sum_mul _ _ _).trans ((Finset.sum_eq_single s (fun t _ ht => ?_)
        (fun h => absurd (Finset.mem_univ s) h)).trans ?_)
      rotate_left
      · rw [TensorProductAlgebra.idem, ← map_mul]
        exact congrArg _ (StendhalAlgebra.dot_mul_idem Q _ y s)
      · rw [← StendhalAlgebra.dot_mul_idem Q _ _ t, map_mul, mul_assoc]
        exact (congrArg _ (orth ht)).trans (mul_zero _)
    · exact absurd y.isLt (by simp)
    all_goals
      have hm : (⟨((0 : Fin 1) : ℕ) + (m : ℕ), by omega⟩ : Fin 2) = m := Fin.ext (Nat.zero_add _)
      replace h : s.Step m t := h
      have hne : ∀ {m' : Fin 2}, ¬ t.Step m' s := fun {m'} h' => by
        have h1 : (t.kappa m : ℕ) = Nat.succ (s.kappa m) := h.2.1
        by_cases hh : m' = m
        · rw [hh] at h'
          have := h'.2.1
          omega
        · have := congrArg Fin.val (h'.2.2 m (Ne.symm hh))
          omega
    · show TensorProductAlgebra.idem (ν := ({i} : Multiset I)) Q ![a, b] (insertTriple x t) *
        redAt (ν := ({i} : Multiset I)) Q ![a, b] ⟨((0 : Fin 1) : ℕ) + m, by omega⟩ *
          TensorProductAlgebra.idem (ν := ({i} : Multiset I)) Q ![a, b] (insertTriple x s) =
        TensorProductAlgebra.mk Q ![a, b] (StendhalAlgebra.up Q ![a, b] h)
      rw [hins, hins, hm, redAt, finsum_eq_sum_of_fintype]
      refine ((congrArg (· * _) (Finset.mul_sum _ _ _)).trans (Finset.sum_mul _ _ _)).trans
        ((Finset.sum_eq_single ⟨(s, t), h⟩ (fun y _ hy => ?_)
          (fun h => absurd (Finset.mem_univ _) h)).trans ?_)
      rotate_left
      · rw [mul_add, add_mul]
        simp only [TensorProductAlgebra.idem, ← map_mul]
        rw [StendhalAlgebra.idem_mul_up, StendhalAlgebra.up_mul_idem,
          ← StendhalAlgebra.idem_mul_down Q _ h, ← mul_assoc,
          StendhalAlgebra.idem_mul_idem_of_ne Q _ (fun e => by subst e; exact hne h),
          zero_mul, zero_mul, map_zero, add_zero]
      · obtain ⟨⟨s', t'⟩, h'⟩ := y
        simp only [TensorProductAlgebra.idem, mul_add, add_mul, ← map_mul]
        rw [← StendhalAlgebra.idem_mul_up_mul_idem Q _ h',
          ← StendhalAlgebra.idem_mul_down_mul_idem Q _ h']
        have z1 : t ≠ t' ∨ s' ≠ s := by
          by_contra hc
          push Not at hc
          exact hy (Subtype.ext (Prod.ext hc.2 hc.1.symm))
        have z2 : t ≠ s' ∨ t' ≠ s := by
          by_contra hc
          push Not at hc
          exact hne (hc.1 ▸ hc.2 ▸ h')
        rw [hzero z1, hzero z2, map_zero, add_zero]
    · show TensorProductAlgebra.idem (ν := ({i} : Multiset I)) Q ![a, b] (insertTriple x s) *
        redAt (ν := ({i} : Multiset I)) Q ![a, b] ⟨((0 : Fin 1) : ℕ) + m, by omega⟩ *
          TensorProductAlgebra.idem (ν := ({i} : Multiset I)) Q ![a, b] (insertTriple x t) =
        TensorProductAlgebra.mk Q ![a, b] (StendhalAlgebra.down Q ![a, b] h)
      rw [hins, hins, hm, redAt, finsum_eq_sum_of_fintype]
      refine ((congrArg (· * _) (Finset.mul_sum _ _ _)).trans (Finset.sum_mul _ _ _)).trans
        ((Finset.sum_eq_single ⟨(s, t), h⟩ (fun y _ hy => ?_)
          (fun h => absurd (Finset.mem_univ _) h)).trans ?_)
      rotate_left
      · rw [mul_add, add_mul]
        simp only [TensorProductAlgebra.idem, ← map_mul]
        rw [StendhalAlgebra.idem_mul_down, StendhalAlgebra.down_mul_idem,
          ← StendhalAlgebra.idem_mul_up Q _ h, ← mul_assoc,
          StendhalAlgebra.idem_mul_idem_of_ne Q _ (fun e => by subst e; exact hne h),
          zero_mul, zero_mul, map_zero, zero_add]
      · obtain ⟨⟨s', t'⟩, h'⟩ := y
        simp only [TensorProductAlgebra.idem, mul_add, add_mul, ← map_mul]
        rw [← StendhalAlgebra.idem_mul_up_mul_idem Q _ h',
          ← StendhalAlgebra.idem_mul_down_mul_idem Q _ h']
        have z1 : s ≠ t' ∨ s' ≠ t := by
          by_contra hc
          push Not at hc
          exact hne (hc.2 ▸ hc.1 ▸ h')
        have z2 : s ≠ s' ∨ t' ≠ t := by
          by_contra hc
          push Not at hc
          exact hy (Subtype.ext (Prod.ext hc.1.symm hc.2))
        rw [hzero z1, hzero z2, map_zero, add_zero]
  exact DFunLike.congr_fun (FreeAlgebra.hom_ext (f := (insertDiagram (Q := Q) x :
      FreeAlgebra k (StendhalAlgebra.Gen (capPair (l := 0) ![a, b] 0) ({i} : Multiset I)) →ₐ[k]
        TensorProductAlgebra Q ![a, b] ({i} : Multiset I)))
    (g := (TensorProductAlgebra.mk Q ![a, b]).comp (StendhalAlgebra.mk Q ![a, b]))
    (funext fun g => (FreeAlgebra.lift_ι_apply _ _).trans (e g))) v

end Inserting

section OneLetter

variable {I : Type u} [DecidableEq I] (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) [Fact (IsParameterPolynomials C Q)]
  (i : I) (mu : I → ℕ)

/-- The two red ends `1` and `μ` of a cap. -/
abbrev ends : Fin (0 + 2) → I → ℕ := ![fun _ => 1, mu]

omit [DecidableEq I] in
/-- The scalars of the empty row. -/
noncomputable def topScalar :
    TensorProductAlgebra Q (ends mu ∘ gapSkip 0) (0 : Multiset I) ≃ₐ[k] k :=
  (AlgEquiv.ofBijective (Algebra.ofId k _)
    (TensorProductAlgebra.algebraMap_zero_bijective Q (ends mu ∘ gapSkip 0))).symm

omit [Fact (IsParameterPolynomials C Q)] in
/-- The algebra below the cap is that of the cap. -/
noncomputable def belowHom :
    TensorProductAlgebra Q (ends mu) (0 + capContent C [i] (ends mu) 0) →ₐ[k]
      Block C Q [i] (fun _ => 1) mu :=
  AlgHom.id k _

omit [Fact (IsParameterPolynomials C Q)] in
/-- An element of the two algebras as a diagram below the cap, the top one being a scalar. -/
noncomputable def evalTop :
    TensorProductAlgebra Q (ends mu ∘ gapSkip 0) (0 : Multiset I) ⊗[k]
        TensorProductAlgebra Q (ends mu) (0 + capContent C [i] (ends mu) 0) →ₐ[k]
      Block C Q [i] (fun _ => 1) mu :=
  Algebra.TensorProduct.lift ((Algebra.ofId k _).comp (topScalar Q mu).toAlgHom)
    (belowHom C Q i mu) fun x y =>
      Algebra.commute_algebraMap_left (topScalar Q mu x) (belowHom C Q i mu y)

omit [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- The value on `1 ⊗ y`. -/
theorem evalTop_one_tmul (y : TensorProductAlgebra Q (ends mu) (0 + capContent C [i] (ends mu) 0)) :
    evalTop C Q i mu ((1 : TensorProductAlgebra Q (ends mu ∘ gapSkip 0) (0 : Multiset I)) ⊗ₜ[k] y) =
      belowHom C Q i mu y := by
  refine (Algebra.TensorProduct.lift_tmul (S := k)
    ((Algebra.ofId k (Block C Q [i] (fun _ => 1) mu)).comp (topScalar Q mu).toAlgHom)
    (belowHom C Q i mu) (fun x y => Algebra.commute_algebraMap_left (topScalar Q mu x) _) 1 y).trans
      ?_
  exact (congrArg (· * _) (map_one _)).trans (one_mul _)

omit [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- The value of a cap at its only place. -/
theorem evalTop_capTensor (x : CapPlace (ends mu) (0 : Fin 1) (0 : Multiset I))
    (z : TensorProductAlgebra Q (ends mu) (0 + capContent C [i] (ends mu) 0)) :
    evalTop C Q i mu (capTensor C Q [i] 1 x z) =
      (belowHom C Q i mu (TensorProductAlgebra.flip Q (ends mu) z) : Block C Q [i]
        (fun _ => 1) mu) * boxIdem C Q [i] (fun _ => 1) mu := by
  classical
  have : Subsingleton (StendhalTriple (ends mu ∘ gapSkip 0) (0 : Multiset I)) :=
    StendhalTriple.subsingleton_zero
  have h1 : TensorProductAlgebra.idem Q (ends mu ∘ gapSkip 0) x.triple = 1 := by
    rw [← TensorProductAlgebra.sum_idem Q, Fintype.sum_subsingleton _ x.triple]
  unfold capTensor
  rw [h1, one_mul]
  refine (evalTop_one_tmul C Q i mu _).trans ((congrArg (belowHom C Q i mu)
    (TensorProductAlgebra.flip_mul Q _ _ _)).trans ((map_mul _ _ _).trans
      (congrArg (belowHom C Q i mu (TensorProductAlgebra.flip Q (ends mu) z) * ·) ?_)))
  have h2 : capIdem C Q [i] x =
      TensorProductAlgebra.idem (ν := ({i} : Multiset I)) Q (ends mu) (onePos (ends mu) i 1) := by
    let s₀ : StendhalTriple (capPair (ends mu) 0) (capContent C [i] (ends mu) 0) :=
      onePos ![fun _ => 1, mu] i 1
    rw [capIdem]
    have k0 : (s₀.kappa 0 : ℕ) = 0 :=
      StendhalTriple.onePos_kappa (lam := ![fun _ => 1, mu]) (i := i) 1 0
    have k1 : (s₀.kappa 1 : ℕ) = Multiset.card (capContent C [i] (ends mu) 0) :=
      StendhalTriple.onePos_kappa (lam := ![fun _ => 1, mu]) (i := i) 1 1
    refine (finsum_eq_single _ ⟨s₀, k0, k1⟩ fun s hs => absurd (Subtype.ext ?_) hs).trans ?_
    · have := KLRAlgebra.Seq.subsingleton_of_forall_eq (KLRAlgebra.forall_eq_singleton i)
      refine StendhalTriple.ext (Subsingleton.elim (α := KLRAlgebra.Seq ({i} : Multiset I)) _ _)
        (OrderHom.ext _ _ (funext fun r => Fin.ext ?_))
      fin_cases r
      · exact s.2.1.trans (StendhalTriple.onePos_kappa (lam := ![fun _ => 1, mu]) (i := i) 1 0).symm
      · exact s.2.2.trans (StendhalTriple.onePos_kappa (lam := ![fun _ => 1, mu]) (i := i) 1 1).symm
    · exact congrArg (TensorProductAlgebra.idem (ν := ({i} : Multiset I)) Q (ends mu))
        (insertTriple_nil i (fun _ => 1) mu x (onePos ![fun _ => 1, mu] i 1))
  rw [CupCapSanity.boxIdem_one, h2]
  exact TensorProductAlgebra.flip_idem Q _ _

/-- The left ideal killed in `L_μ`. -/
noncomputable abbrev killedSpan : Submodule (Block C Q [i] (fun _ => 1) mu)
    (GradedModuleCatB.regular (TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q
      ![fun _ => 1, mu] (content C [i] fun _ => 1))) :=
  Submodule.span _ (killed C Q D [i] (fun _ => 1) mu)

omit [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- A map of algebras out of a graded tensor product is bounded by its values on pure tensors. -/
theorem algHom_mem_of_mem_tensorGrading {A B E : Type*} [Ring A] [Ring B] [Ring E] [Algebra k A]
    [Algebra k B] [Algebra k E] (P : ℤ → Submodule k A) (R : ℤ → Submodule k B)
    (f : A ⊗[k] B →ₐ[k] E) (T : Submodule k E) {n : ℤ}
    (h : ∀ a b, a + b = n → ∀ v ∈ P a, ∀ w ∈ R b, f (v ⊗ₜ[k] w) ∈ T) {z : A ⊗[k] B}
    (hz : z ∈ Submodule.tensorGrading P R n) : f z ∈ T := by
  have : Submodule.tensorGrading P R n ≤ T.comap f.toLinearMap := Submodule.span_le.2 (by
    rintro _ ⟨a, b, hab, v, hv, w, hw, rfl⟩
    exact h a b hab v hv w hw)
  exact this hz

/-- Every relation is killed in `L_μ`. -/
theorem evalTop_mem_of_isCapRelation {z}
    (hz : IsCapRelation C Q D [i] (lamPlus := ends mu) (j := (0 : Fin 1)) (ν := 0) z) :
    (evalTop C Q i mu z : GradedModuleCatB.regular (TensorProductAlgebra.grading (form C D)
      (symmetrizer C D) Q ![fun _ => 1, mu] (content C [i] fun _ => 1))) ∈
        killedSpan C Q D i mu := by
  classical
  have hbox : ∀ y : Block C Q [i] (fun _ => 1) mu,
      y * (1 - boxIdem C Q [i] (fun _ => 1) mu) ∈ killedSpan C Q D i mu := fun y =>
    (killedSpan C Q D i mu).smul_mem y (Submodule.subset_span (Or.inl rfl))
  cases hz with
  | unit =>
    have : Subsingleton (CapPlace (ends mu) (0 : Fin 1) (0 : Multiset I)) :=
      ⟨fun x y => Subtype.ext (Prod.ext (StendhalTriple.subsingleton_zero.elim _ _)
        (Fin.ext (by have := x.1.2.isLt; have := y.1.2.isLt; simp at *)))⟩
    let x₀ : CapPlace (ends mu) (0 : Fin 1) (0 : Multiset I) :=
      ⟨(⟨⟨fun a => absurd a.isLt (by simp), rfl⟩, ⟨fun m => m.elim0, fun m => m.elim0⟩⟩, 0),
        fun m => m.elim0⟩
    rw [finsum_eq_single _ x₀ fun y hy => absurd (Subsingleton.elim y x₀) hy, map_sub, map_one,
      evalTop_capTensor]
    have e :
        (belowHom C Q i mu (TensorProductAlgebra.flip Q (ends mu) 1) : Block C Q [i] (fun _ => 1)
          mu) = 1 := by
      rw [TensorProductAlgebra.flip_apply, map_one, MulOpposite.unop_one]
      rfl
    rw [e, one_mul]
    exact one_mul (1 - boxIdem C Q [i] (fun _ => 1) mu) ▸ hbox 1
  | box x v hv =>
    rw [evalTop_capTensor]
    have e : (belowHom C Q i mu (TensorProductAlgebra.flip Q (ends mu) (insertDiagram x v)) :
        Block C Q [i] (fun _ => 1) mu) =
        TensorProductAlgebra.flip Q (capPair (ends mu) (0 : Fin 1))
          (TensorProductAlgebra.mk Q _ (StendhalAlgebra.mk Q _ v)) :=
      congrArg (TensorProductAlgebra.flip (ν := ({i} : Multiset I)) Q ![fun _ => 1, mu])
        (insertDiagram_nil Q i (fun _ => 1) mu x v)
    rw [e]
    have h := sub_mem hv (hbox (TensorProductAlgebra.flip Q (capPair (ends mu) (0 : Fin 1))
      (TensorProductAlgebra.mk Q _ (StendhalAlgebra.mk Q _ v))))
    have hr : ∀ a : Block C Q [i] (fun _ => 1) mu, a - a * (1 - boxIdem C Q [i] (fun _ => 1) mu) =
        a * boxIdem C Q [i] (fun _ => 1) mu := fun a => by rw [mul_sub, mul_one, sub_sub_cancel]
    exact hr _ ▸ h
  | dot x b => exact absurd b.isLt (by simp)
  | cross x y b => exact absurd b.isLt (by simp)
  | up x y m => exact m.elim0
  | down x y m => exact m.elim0
  | fromLeft x y b => exact absurd b.isLt (by simp)
  | fromRight x y b => exact absurd b.isLt (by simp)

omit [DecidableEq I] in
/-- The evaluation keeps degrees. -/
theorem evalTop_mem_deg {n : ℤ}
    {z : TensorProductAlgebra Q (ends mu ∘ gapSkip 0) (0 : Multiset I) ⊗[k]
      TensorProductAlgebra Q (ends mu) (0 + capContent C [i] (ends mu) 0)}
        (hz : z ∈ capGrading C Q D [i] (ends mu) 0 0 n) :
    evalTop C Q i mu z ∈ TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q
      ![fun _ => 1, mu] (content C [i] fun _ => 1) n := by
  refine algHom_mem_of_mem_tensorGrading _ _ (evalTop C Q i mu) _ (fun a b hab v hv y hy => ?_) hz
  by_cases ha : a = 0
  · subst ha
    rw [show n = b by omega]
    obtain ⟨c, rfl⟩ := (TensorProductAlgebra.algebraMap_zero_bijective Q _).2 v
    rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul', map_smul, evalTop_one_tmul]
    exact Submodule.smul_mem _ c hy
  · rw [TensorProductAlgebra.eq_zero_of_mem_grading_zero _ _ Q _ ha hv,
      TensorProduct.zero_tmul, map_zero]
    exact zero_mem _

/-- The class of an element in the bimodule of the coevaluation. -/
noncomputable def toCoev (z : TensorProductAlgebra Q (ends mu ∘ gapSkip 0) (0 : Multiset I) ⊗[k]
      TensorProductAlgebra Q (ends mu) (0 + capContent C [i] (ends mu) 0)) :
    coevaluationBimodule C Q D [i] (ends mu) (0 : Fin 1) 0 :=
  Submodule.mkQ _ (show GradedModuleCatB.regular (capGrading C Q D [i] (ends mu) (0 : Fin 1) 0)
    from z)

/-- What is zero in the bimodule is zero in `L_μ`. -/
theorem evalTop_mem_of_toCoev {z : TensorProductAlgebra Q (ends mu ∘ gapSkip 0)
    (0 : Multiset I) ⊗[k]
      TensorProductAlgebra Q (ends mu) (0 + capContent C [i] (ends mu) 0)}
    (h0 : toCoev C Q D i mu z = 0) :
    evalTop C Q i mu z ∈ killedSpan C Q D i mu := by
  have h1 := (Submodule.Quotient.mk_eq_zero _).1 h0
  refine Submodule.span_induction (p := fun z _ => evalTop C Q i mu z ∈ killedSpan C Q D i mu)
    ?_ (by rw [map_zero]; exact zero_mem _) (fun a b _ _ ha hb => by
      rw [map_add]; exact add_mem ha hb) (fun r z _ hz => ?_) h1
  · rintro y ⟨z, hz, n, rfl⟩
    have hH := (GradedModuleCatB.isHomogeneous_iff_component_mem _).1
      (GradedModuleCatB.isHomogeneous_span (exists_deg_of_mem_killed C Q D [i] (fun _ => 1) mu))
    have key : ∀ w, evalTop C Q i mu (GradedModule.component
        (GradedModuleCatB.regular (capGrading C Q D [i] (ends mu) (0 : Fin 1) 0)).isInternal n w) =
      GradedModule.component (GradedModuleCatB.regular (TensorProductAlgebra.grading (form C D)
        (symmetrizer C D) Q ![fun _ => 1, mu] (content C [i] fun _ => 1))).isInternal n
          (evalTop C Q i mu w) := by
      intro w
      induction w using GradedModule.induction_of_isInternal
        (GradedModuleCatB.regular (capGrading C Q D [i] (ends mu) (0 : Fin 1) 0)).isInternal with
      | zero =>
        refine (congrArg (evalTop C Q i mu) (map_zero _)).trans ?_
        exact (map_zero (evalTop C Q i mu)).trans
          ((congrArg _ (map_zero (evalTop C Q i mu))).trans (map_zero _)).symm
      | homogeneous d x hx =>
        have hx' := GradedModuleCatB.mem_regular_deg.2 (evalTop_mem_deg C Q D i mu
          (GradedModuleCatB.mem_regular_deg.1 hx))
        by_cases hd : d = n
        · subst hd
          rw [GradedModule.component_of_mem _ hx]
          exact (GradedModule.component_of_mem _ hx').symm
        · rw [GradedModule.component_of_mem_ne _ hx hd]
          exact (map_zero (evalTop C Q i mu)).trans (GradedModule.component_of_mem_ne _ hx' hd).symm
      | add x y hx hy =>
        exact (congrArg (evalTop C Q i mu) (map_add _ x y)).trans
          ((map_add (evalTop C Q i mu) _ _).trans ((congrArg₂ (· + ·) hx hy).trans
            ((congrArg _ (map_add (evalTop C Q i mu) x y)).trans (map_add _ _ _)).symm))
    exact (congrArg (· ∈ killedSpan C Q D i mu) (key z)).mpr
      (hH n _ (evalTop_mem_of_isCapRelation C Q D i mu hz))
  · show evalTop C Q i mu (r * z) ∈ _
    rw [map_mul]
    exact (killedSpan C Q D i mu).smul_mem _ hz

/-- Example. For one letter, weight `1` and no strand besides the cap the generator is not
zero, as the generator of `L_μ` is not. -/
theorem toCoev_one_ne_zero (h : 1 ≤ mu i) : toCoev C Q D i mu 1 ≠ 0 := by
  intro h0
  refine CupCapSanity.toPair_one_ne_zero C Q D mu i h ?_
  rw [CupCapSanity.toPair_eq_zero_iff]
  exact (map_one (evalTop C Q i mu)) ▸ evalTop_mem_of_toCoev C Q D i mu h0

omit [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- If the scalars fill the first factor, every tensor has `1` in that factor. -/
theorem exists_one_tmul_eq {A B : Type*} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
    (hA : Function.Surjective (algebraMap k A)) (z : A ⊗[k] B) :
    ∃ y : B, (1 : A) ⊗ₜ[k] y = z := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, TensorProduct.tmul_zero _ _⟩
  | tmul a y =>
    obtain ⟨c, rfl⟩ := hA a
    exact ⟨c • y, by rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]⟩
  | add a b ha hb =>
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨y, rfl⟩ := hb
    exact ⟨x + y, TensorProduct.tmul_add _ _ _⟩

/-- A relation is zero in the bimodule. -/
theorem toCoev_eq_zero_of_isCapRelation {z}
    (hz : IsCapRelation C Q D [i] (lamPlus := ends mu) (j := (0 : Fin 1)) (ν := 0) z) :
    toCoev C Q D i mu z = 0 := by
  refine (Submodule.Quotient.mk_eq_zero _).2 ?_
  obtain ⟨s, hs⟩ := GradedModule.exists_sum_component
    (GradedModuleCatB.regular (capGrading C Q D [i] (ends mu) (0 : Fin 1) 0)).isInternal z
  rw [← hs]
  exact Submodule.sum_mem _ fun n _ => Submodule.subset_span ⟨z, hz, n, rfl⟩

omit [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- The evaluation is surjective. -/
theorem evalTop_surjective : Function.Surjective (evalTop C Q i mu) := fun y =>
  ⟨_, evalTop_one_tmul C Q i mu y⟩

omit [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- The box is an idempotent. -/
theorem boxIdem_mul_self : boxIdem C Q [i] (fun _ => 1) mu * boxIdem C Q [i] (fun _ => 1) mu =
    boxIdem C Q [i] (fun _ => 1) mu := by
  classical
  rw [CupCapSanity.boxIdem_one]
  exact TensorProductAlgebra.idem_mul_idem Q _ _

/-- Property. For one letter, weight `1` and no strand besides the cap the bimodule is `L_μ`: the
same elements are zero in both. -/
theorem toCoev_eq_zero_iff (z : TensorProductAlgebra Q (ends mu ∘ gapSkip 0) (0 : Multiset I) ⊗[k]
      TensorProductAlgebra Q (ends mu) (0 + capContent C [i] (ends mu) 0)) :
    toCoev C Q D i mu z = 0 ↔
      CupCapSanity.toPair C Q D [i] (fun _ => 1) mu (evalTop C Q i mu z) = 0 := by
  rw [CupCapSanity.toPair_eq_zero_iff]
  refine ⟨fun h => evalTop_mem_of_toCoev C Q D i mu h, fun h => ?_⟩
  classical
  refine (Submodule.Quotient.mk_eq_zero _).2 ?_
  let N := Submodule.span (TensorProductAlgebra Q (ends mu ∘ gapSkip 0) (0 : Multiset I) ⊗[k]
      TensorProductAlgebra Q (ends mu) (0 + capContent C [i] (ends mu) 0))
    (capKilled C Q D [i] (ends mu) (0 : Fin 1) 0 :
      Set (TensorProductAlgebra Q (ends mu ∘ gapSkip 0) (0 : Multiset I) ⊗[k]
        TensorProductAlgebra Q (ends mu) (0 + capContent C [i] (ends mu) 0)))
  have inj : ∀ a b, evalTop C Q i mu a = evalTop C Q i mu b → a = b := fun a b hab => by
    obtain ⟨a', rfl⟩ := exists_one_tmul_eq (TensorProductAlgebra.algebraMap_zero_bijective Q _).2 a
    obtain ⟨b', rfl⟩ := exists_one_tmul_eq (TensorProductAlgebra.algebraMap_zero_bijective Q _).2 b
    rw [evalTop_one_tmul, evalTop_one_tmul] at hab
    exact congrArg _ hab
  suffices key : ∀ y ∈ killedSpan C Q D i mu, ∀ z, evalTop C Q i mu z = y → z ∈ N from
    key _ h z rfl
  intro y hy
  have x₀ : CapPlace (ends mu) (0 : Fin 1) (0 : Multiset I) :=
    ⟨(⟨⟨fun a => absurd a.isLt (by simp), rfl⟩, ⟨fun m => m.elim0, fun m => m.elim0⟩⟩, 0),
      fun m => m.elim0⟩
  have rel : ∀ r, IsCapRelation C Q D [i] r → r ∈ N := fun r hr =>
    (Submodule.Quotient.mk_eq_zero _).1 (toCoev_eq_zero_of_isCapRelation C Q D i mu hr)
  induction hy using Submodule.span_induction with
  | mem y hy =>
    intro z hz
    have : Subsingleton (CapPlace (ends mu) (0 : Fin 1) (0 : Multiset I)) :=
      ⟨fun x y => Subtype.ext (Prod.ext (StendhalTriple.subsingleton_zero.elim _ _)
        (Fin.ext (by have := x.1.2.isLt; have := y.1.2.isLt; simp at *)))⟩
    rcases hy with hy | ⟨s, hs, n, w, hw, rfl⟩
    · refine (inj z _ (hz.trans ?_)).symm ▸ rel _ IsCapRelation.unit
      rw [finsum_eq_single _ x₀ fun y hy => absurd (Subsingleton.elim y x₀) hy]
      refine hy.trans ?_
      refine Eq.symm ((map_sub (evalTop C Q i mu) _ _).trans ?_)
      refine congrArg₂ (· - ·) (map_one (evalTop C Q i mu))
        ((evalTop_capTensor C Q i mu x₀ 1).trans ?_)
      have e1 : TensorProductAlgebra.flip (ν := (0 : Multiset I) + capContent C [i] (ends mu) 0) Q
          (ends mu) 1 = 1 := by
        rw [TensorProductAlgebra.flip_apply, map_one, MulOpposite.unop_one]
      exact (congrArg (fun t => belowHom C Q i mu t * boxIdem C Q [i] (fun _ => 1) mu) e1).trans
        ((congrArg (· * _) (map_one _)).trans (one_mul _))
    · let X : Block C Q [i] (fun _ => 1) mu :=
        TensorProductAlgebra.idem Q ![fun _ => 1, mu] s * w * boxIdem C Q [i] (fun _ => 1) mu
      obtain ⟨v', hv'⟩ := TensorProductAlgebra.mk_surjective Q ![fun _ => 1, mu]
        (TensorProductAlgebra.flip Q ![fun _ => 1, mu] X)
      obtain ⟨v, rfl⟩ := StendhalAlgebra.mk_surjective Q ![fun _ => 1, mu] v'
      have hX : TensorProductAlgebra.flip Q ![fun _ => 1, mu]
          (TensorProductAlgebra.mk Q ![fun _ => 1, mu] (StendhalAlgebra.mk Q ![fun _ => 1, mu] v)) =
            X := by
        rw [hv']
        exact TensorProductAlgebra.flip_flip Q _ X
      refine (inj z _ (hz.trans ?_)).symm ▸ rel _ (IsCapRelation.box x₀ v ?_)
      · refine Eq.symm ((evalTop_capTensor C Q i mu x₀ _).trans ?_)
        refine (congrArg (· * boxIdem C Q [i] (fun _ => 1) mu)
          ((congrArg (TensorProductAlgebra.flip (ν := ({i} : Multiset I)) Q ![fun _ => 1, mu])
            (insertDiagram_nil Q i (fun _ => 1) mu x₀ v)).trans hX)).trans ?_
        show TensorProductAlgebra.idem Q ![fun _ => 1, mu] s * w * boxIdem C Q [i] (fun _ => 1) mu *
          boxIdem C Q [i] (fun _ => 1) mu = _
        rw [mul_assoc]
        exact congrArg _ (boxIdem_mul_self C Q i mu)
      · exact Set.mem_of_eq_of_mem hX (Submodule.subset_span (Or.inr ⟨s, hs, n, w, hw, rfl⟩))
  | zero =>
    intro z hz
    exact (inj z 0 (hz.trans (map_zero _).symm)).symm ▸ N.zero_mem
  | add y y' _ _ ha hb =>
    intro z hz
    obtain ⟨a, rfl⟩ := evalTop_surjective C Q i mu y
    obtain ⟨b, rfl⟩ := evalTop_surjective C Q i mu y'
    exact (inj z (a + b) (hz.trans (map_add _ a b).symm)).symm ▸ N.add_mem (ha a rfl) (hb b rfl)
  | smul r y _ hy =>
    intro z hz
    obtain ⟨a, rfl⟩ := evalTop_surjective C Q i mu r
    obtain ⟨b, rfl⟩ := evalTop_surjective C Q i mu y
    exact (inj z (a * b) (hz.trans (map_mul _ a b).symm)).symm ▸ N.smul_mem a (hy b rfl)

/-- Example. For one letter and weight `1` the generator has degree `0`. -/
theorem toCoev_one_mem_deg :
    toCoev C Q D i mu 1 ∈
      (coevaluationBimodule C Q D [i] (ends mu) (0 : Fin 1) 0).deg 0 := by
  have hb : boxShift C [i] ((ends mu) (Fin.castSucc (0 : Fin 1))) = 0 := Nat.mul_zero (C.d i)
  refine ⟨(1 : TensorProductAlgebra Q (ends mu ∘ gapSkip 0) (0 : Multiset I) ⊗[k]
      TensorProductAlgebra Q (ends mu) (0 + capContent C [i] (ends mu) 0)), ?_, rfl⟩
  rw [hb, Nat.cast_zero, mul_zero, neg_zero, sub_zero]
  exact (instGradedAlgebraCapGrading (C := C) (Q := Q) (D := D) (w := [i])
    (lamPlus := ends mu) (j := (0 : Fin 1)) (ν := 0)).toGradedMonoid.one_mem

end OneLetter

section General

variable {I : Type u} [DecidableEq I] (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) [Fact (IsParameterPolynomials C Q)] (w : List I)
  {l : ℕ} {lamPlus : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)} {ν : Multiset I}

omit [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- A factor added in the second place. -/
theorem one_tmul_mul_tmul {A B : Type*} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
    (a : A) (u v : B) : ((1 : A) ⊗ₜ[k] u) * (a ⊗ₜ[k] v) = a ⊗ₜ[k] (u * v) := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]

omit [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- A diagram added at the bottom of a cap. -/
theorem one_tmul_flip_mul_capTensor (x : CapPlace lamPlus j ν)
    (z u : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)) :
    ((1 : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν) ⊗ₜ[k]
        TensorProductAlgebra.flip Q lamPlus u) * capTensor C Q w 1 x z =
      capTensor C Q w 1 x (z * u) := by
  refine (one_tmul_mul_tmul _ _ _).trans (congrArg (_ ⊗ₜ[k] ·) ?_)
  exact (TensorProductAlgebra.flip_mul Q _ _ _).symm.trans
    (congrArg (TensorProductAlgebra.flip Q lamPlus) (mul_assoc _ _ _))

/-- What the bimodule divides by. -/
noncomputable abbrev capSpan (lamPlus : Fin (l + 2) → I → ℕ) (j : Fin (l + 1)) (ν : Multiset I) :
    Submodule (TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
        TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j))
      (GradedModuleCatB.regular (capGrading C Q D w lamPlus j ν)) :=
  Submodule.span _ (capKilled C Q D w lamPlus j ν)

/-- A relation lies in what the bimodule divides by. -/
theorem mem_capSpan {z}
    (hz : IsCapRelation C Q D w (lamPlus := lamPlus) (j := j) (ν := ν) z) :
    (z : GradedModuleCatB.regular (capGrading C Q D w lamPlus j ν)) ∈
      capSpan C Q D w lamPlus j ν := by
  obtain ⟨s, hs⟩ := GradedModule.exists_sum_component
    (GradedModuleCatB.regular (capGrading C Q D w lamPlus j ν)).isInternal z
  rw [← hs]
  exact Submodule.sum_mem _ fun n _ =>
    Submodule.subset_span (s := capKilled C Q D w lamPlus j ν) ⟨z, hz, n, rfl⟩

/-- Property. A strand on the left of the maximum that passes under the cap to the right and back
is the scalar times the straight one. -/
theorem loop_mem_capSpan (x y : CapPlace lamPlus j ν) (b : Fin (Multiset.card ν))
    (hy : y.triple = x.triple) (hp : y.Passes x b) :
    let n := Multiset.card (capContent C w lamPlus j)
    let toRight := redAt Q lamPlus j.castSucc *
      ((List.range n).map fun i => crossAt Q lamPlus (y.pos + i)).prod *
        redAt Q lamPlus j.succ * capIdem C Q w y
    let toLeft := redAt Q lamPlus j.succ *
      ((List.range n).reverse.map fun i => crossAt Q lamPlus (y.pos + i)).prod *
        redAt Q lamPlus j.castSucc * capIdem C Q w x
    (capTensor C Q w 1 x (toRight * toLeft) -
        capScalar C Q w lamPlus j (x.triple.seq b) • capTensor C Q w 1 x 1 :
      TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
        TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)) ∈
      capSpan C Q D w lamPlus j ν := by
  intro n toRight toLeft
  have h1 := mem_capSpan C Q D w (IsCapRelation.fromLeft x y b hy hp 1)
  have h2 := mem_capSpan C Q D w (IsCapRelation.fromRight y x b hy.symm hp 1)
  have h3 := Submodule.add_mem _
    (Submodule.smul_mem _ ((1 : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν) ⊗ₜ[k]
      TensorProductAlgebra.flip Q lamPlus toLeft) h1)
    (Submodule.smul_mem _ (algebraMap k _ (capScalar C Q w lamPlus j (x.triple.seq b))) h2)
  refine (congrArg (fun t => (t : GradedModuleCatB.regular (capGrading C Q D w lamPlus j ν)) ∈
    capSpan C Q D w lamPlus j ν) ?_).mpr h3
  show _ = _ * _ + _ * _
  simp only [map_one, one_mul, mul_sub, mul_smul_comm, ← Algebra.smul_def,
    one_tmul_flip_mul_capTensor, toRight, toLeft, n]
  abel

/-- Property. On the bimodule a diagram on top multiplies the first factor and a diagram at the
bottom the second one through its reflection. -/
theorem cupBimodule_smul (a : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν)
    (b : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j))
    (p : coevaluationBimodule C Q D w lamPlus j ν) :
    (a • (show (cupBimodule C Q D w lamPlus j ν).carrier from p) :
        coevaluationBimodule C Q D w lamPlus j ν) = (a ⊗ₜ[k]
          (1 : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j))) • p ∧
      (MulOpposite.op b • (show (cupBimodule C Q D w lamPlus j ν).carrier from p) :
          coevaluationBimodule C Q D w lamPlus j ν) =
        ((1 : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν) ⊗ₜ[k]
          TensorProductAlgebra.flip Q lamPlus b) • p :=
  ⟨rfl, rfl⟩

/-- Property. In the reflected bimodule a diagram on top is one of `T^{λ⁺}`, and it multiplies
the second factor as it is. -/
theorem capBimodule_smul (a : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν)
    (b : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j))
    (p : (capBimodule C Q D w lamPlus j ν).carrier) :
    (b • p).1 = ((1 : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν) ⊗ₜ[k] b) • p.1 ∧
      (MulOpposite.op a • p).1 =
        (TensorProductAlgebra.flip Q (lamPlus ∘ gapSkip j) a ⊗ₜ[k]
          (1 : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j))) • p.1 :=
  ⟨rfl, rfl⟩

omit [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- Factors in the two places commute. -/
theorem tmul_one_mul_one_tmul {A B : Type*} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
    (a : A) (v : B) :
    (a ⊗ₜ[k] (1 : B)) * ((1 : A) ⊗ₜ[k] v) = ((1 : A) ⊗ₜ[k] v) * (a ⊗ₜ[k] (1 : B)) := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
    one_mul, mul_one]

/-- Property. The bimodule in the usual sense is given back: the reflection reverses products and
is an involution, so the diagrams at the bottom act on the right, and this action commutes with
the left one of the diagrams on top. -/
theorem bimodule_right_action (a : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν)
    (b b' : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j))
    (p : coevaluationBimodule C Q D w lamPlus j ν) :
    TensorProductAlgebra.flip Q lamPlus (TensorProductAlgebra.flip Q lamPlus b) = b ∧
      ((1 : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν) ⊗ₜ[k]
          TensorProductAlgebra.flip Q lamPlus (b * b')) • p =
        ((1 : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν) ⊗ₜ[k]
            TensorProductAlgebra.flip Q lamPlus b') •
          (((1 : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν) ⊗ₜ[k]
            TensorProductAlgebra.flip Q lamPlus b) • p) ∧
      (a ⊗ₜ[k] (1 : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j))) •
          (((1 : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν) ⊗ₜ[k]
            TensorProductAlgebra.flip Q lamPlus b) • p) =
        ((1 : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν) ⊗ₜ[k]
            TensorProductAlgebra.flip Q lamPlus b) •
          ((a ⊗ₜ[k] (1 : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j))) • p) := by
  refine ⟨TensorProductAlgebra.flip_flip Q lamPlus b, ?_, ?_⟩
  · rw [smul_smul, TensorProductAlgebra.flip_mul]
    exact congrArg (· • p) (one_tmul_mul_tmul _ _ _).symm
  · rw [smul_smul, smul_smul]
    exact congrArg (· • p) (tmul_one_mul_one_tmul _ _)

omit [Fact (IsParameterPolynomials C Q)] in
/-- Property. For a reduced word of the longest element and dual labels at the ends of the cap the
homogeneous parts that are killed span the left ideal of the relations: nothing more is killed. -/
theorem capSpan_eq_span_relations [Fintype I] [Fact (IsParameterPolynomials C Q)]
    (hw : C.IsLongestWord w) (hdual : lamPlus j.succ = dualWeight C w (lamPlus j.castSucc)) :
    capSpan C Q D w lamPlus j ν = Submodule.span
      (TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
        TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j))
      {z | IsCapRelation C Q D w (lamPlus := lamPlus) (j := j) (ν := ν) z} :=
  KhovanovStudies.WebsterCapDegree.span_capKilled_eq hw hdual

/-- Property. The generator has degree `-D ∑ d_i m (m - 1) / 2`, for any cap. -/
theorem mkQ_one_mem_deg :
    (Submodule.mkQ (capSpan C Q D w lamPlus j ν)
        (1 : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
          TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)) :
      coevaluationBimodule C Q D w lamPlus j ν) ∈
      (coevaluationBimodule C Q D w lamPlus j ν).deg
        (-(D * boxShift C w (lamPlus j.castSucc) : ℤ)) := by
  refine ⟨_, ?_, rfl⟩
  rw [sub_self]
  exact (instGradedAlgebraCapGrading (C := C) (Q := Q) (D := D) (w := w) (lamPlus := lamPlus)
    (j := j) (ν := ν)).toGradedMonoid.one_mem

end General

section Tilde

variable {I : Type u} {l : ℕ} {lamPlus : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)} {ν g : Multiset I}
  {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)

section Insert

open KLR.StendhalAlgebra (idemF dotF crossF upF downF)
open FloerLinks.Webster.InsertDescent (place pair redEnd adjacent step)

variable (x : CapPlace lamPlus j ν)

/-- Value. A generating diagram of `T̃^{(μ, μ*)}` goes to the one of `T̃^{λ⁺}` of the same kind: the
black strands on the left of the maximum come before its strands, and its red strands are the ends
`j`, `j + 1` of the cap. -/
theorem stendhalInsertDiagram_generators {s t : StendhalTriple (capPair lamPlus j) g} :
    Stendhal.insertDiagram (Q := Q) x (idemF s) =
        StendhalAlgebra.idem Q lamPlus (insertTriple x s) ∧
      (∀ a : Fin (Multiset.card g), ∃ b : Fin (Multiset.card (ν + g)), (b : ℕ) = x.pos + a ∧
        Stendhal.insertDiagram (Q := Q) x (dotF a s) =
          StendhalAlgebra.dot Q lamPlus b (insertTriple x s)) ∧
      (∀ (a : Fin (Multiset.card g - 1)) (h : s.Adjacent a),
        ∃ (b : Fin (Multiset.card (ν + g) - 1)) (h' : (insertTriple x s).Adjacent b),
          (b : ℕ) = x.pos + a ∧ Stendhal.insertDiagram (Q := Q) x (crossF a s h) =
            StendhalAlgebra.cross Q lamPlus b (insertTriple x s) h') ∧
      ∀ (m : Fin 2) (h : s.Step m t),
        ∃ (r : Fin (l + 2)) (h' : (insertTriple x s).Step r (insertTriple x t)), (r : ℕ) = j + m ∧
          Stendhal.insertDiagram (Q := Q) x (upF h) = StendhalAlgebra.up Q lamPlus h' ∧
            Stendhal.insertDiagram (Q := Q) x (downF h) = StendhalAlgebra.down Q lamPlus h' := by
  simp only [Stendhal.insertDiagram_eq]
  exact ⟨by simp, fun a => ⟨place x a, rfl, by simp⟩,
    fun a h => ⟨pair x a, adjacent x h, rfl, by simp⟩,
    fun m h => ⟨redEnd j m, step x h, rfl, by simp, by simp⟩⟩

/-- Property. Cut to the arrangements outside straight, the placed diagrams satisfy all the local
relations, before violated diagrams are killed: there is a non-unital homomorphism out of
`T̃^{(μ, μ*)}` that agrees with them there. -/
theorem stendhalInsertDiagram_respects :
    ∃ Φ : StendhalAlgebra Q (capPair lamPlus j) g →ₙₐ[k] StendhalAlgebra Q lamPlus (ν + g),
      ∀ v, Φ (StendhalAlgebra.mk Q _ v) = Stendhal.insertDiagram x v *
        ∑ᶠ s : StendhalTriple (capPair lamPlus j) g,
          StendhalAlgebra.idem Q lamPlus (insertTriple x s) :=
  Stendhal.exists_hom_insertDiagram Q x

/-- Property. Where violated diagrams are zero they are the diagrams placed in `T^{λ⁺}`. -/
theorem mk_stendhalInsertDiagram (v : FreeAlgebra k (StendhalAlgebra.Gen (capPair lamPlus j) g)) :
    TensorProductAlgebra.mk Q lamPlus (Stendhal.insertDiagram x v) = insertDiagram x v :=
  Stendhal.mk_insertDiagram x v

end Insert

/-- The diagrams that are zero in `T` are spanned by those with a violated arrangement. -/
theorem mem_span_of_mk_eq_zero {n : ℕ} (lam : Fin n → I → ℕ) {x : StendhalAlgebra Q lam ν}
    (hx : TensorProductAlgebra.mk Q lam x = 0) :
    x ∈ Ideal.span {y : StendhalAlgebra Q lam ν |
      ∃ s b, StendhalTriple.IsViolated s ∧ y = StendhalAlgebra.idem Q lam s * b} := by
  let V := Ideal.span {y : StendhalAlgebra Q lam ν |
    ∃ s b, StendhalTriple.IsViolated s ∧ y = StendhalAlgebra.idem Q lam s * b}
  have hV : ∀ {y z}, y ∈ V → y * z ∈ V := fun {y z} hy => by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨s, b, hs, rfl⟩ := hy
      exact Submodule.subset_span ⟨s, b * z, hs, mul_assoc _ _ _⟩
    | zero => exact (zero_mul z).symm ▸ V.zero_mem
    | add a b _ _ ha hb => exact (add_mul a b z).symm ▸ V.add_mem ha hb
    | smul a b _ hb => exact (mul_assoc a b z).symm ▸ V.mul_mem_left a hb
  have hs : ∀ s, StendhalTriple.IsViolated s → StendhalAlgebra.idem Q lam s ∈ V := fun s hs =>
    Submodule.subset_span ⟨s, 1, hs, (mul_one _).symm⟩
  exact (TwoSidedIdeal.mem_mk' (V : Set (StendhalAlgebra Q lam ν)) V.zero_mem V.add_mem V.neg_mem
    (V.mul_mem_left _) hV x).1 (TensorProductAlgebra.mem_of_mk_eq_zero Q lam _ (fun s h =>
      (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).2 (hs s h)) hx)

variable (C : CartanDatum I) (w : List I)

/-- The violated diagrams of `K̃`, as elements of `T̃^λ ⊗ T̃^{λ⁺}`: those with a violated
arrangement above the cap or below it. -/
def violated (lamPlus : Fin (l + 2) → I → ℕ) (j : Fin (l + 1)) (ν : Multiset I) :
    Set (StendhalAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
      StendhalAlgebra Q lamPlus (ν + capContent C w lamPlus j)) :=
  {z | ∃ s b, StendhalTriple.IsViolated s ∧ z = (StendhalAlgebra.idem Q _ s * b) ⊗ₜ 1} ∪
    {z | ∃ s b, StendhalTriple.IsViolated s ∧ z = 1 ⊗ₜ (StendhalAlgebra.idem Q _ s * b)}

/-- What the quotient map kills is spanned by the violated diagrams. -/
theorem mem_span_violated {y : StendhalAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
      StendhalAlgebra Q lamPlus (ν + capContent C w lamPlus j)}
    (hy : killViolated C Q w lamPlus j ν y = 0) :
    y ∈ Ideal.span (violated Q C w lamPlus j ν) := by
  have h := (Algebra.TensorProduct.map_ker (TensorProductAlgebra.mk Q (lamPlus ∘ gapSkip j))
    (TensorProductAlgebra.mk (ν := ν + capContent C w lamPlus j) Q lamPlus)
    (TensorProductAlgebra.mk_surjective Q _) (TensorProductAlgebra.mk_surjective Q _)).le hy
  refine (sup_le (Ideal.map_le_iff_le_comap.2 fun x hx => ?_)
    (Ideal.map_le_iff_le_comap.2 fun x hx => ?_) :
      _ ≤ Ideal.span (violated Q C w lamPlus j ν)) h
  · refine Ideal.span_le.2 (fun z hz => ?_) (mem_span_of_mk_eq_zero Q _ hx)
    obtain ⟨s, b, hs, rfl⟩ := hz
    exact Submodule.subset_span (Or.inl ⟨s, b, hs, rfl⟩)
  · refine Ideal.span_le.2 (fun z hz => ?_) (mem_span_of_mk_eq_zero Q _ hx)
    obtain ⟨s, b, hs, rfl⟩ := hz
    exact Submodule.subset_span (Or.inr ⟨s, b, hs, rfl⟩)

variable [DecidableEq I] (D : ℕ) [Fact (IsParameterPolynomials C Q)]

omit [DecidableEq I] in
/-- The scale of the grading plays no part in what is killed in `L_μ`. -/
theorem mem_span_killed_scale (D' : ℕ) {lam mu : I → ℕ} {x : Block C Q w lam mu}
    (hx : x ∈ Submodule.span (Block C Q w lam mu)
      (killed C Q D w lam mu : Set (Block C Q w lam mu))) :
    x ∈ Submodule.span (Block C Q w lam mu)
      (killed C Q D' w lam mu : Set (Block C Q w lam mu)) := by
  set S := Submodule.span (Block C Q w lam mu) (killed C Q D' w lam mu : Set (Block C Q w lam mu))
  set E := boxIdem C Q w lam mu
  induction hx using Submodule.span_induction with
  | mem z hz =>
    rcases hz with rfl | ⟨s, hs, -, y, -, rfl⟩
    · exact Submodule.subset_span (Or.inl rfl)
    · set e := TensorProductAlgebra.idem Q ![lam, mu] s
      have hy : (y : Block C Q w lam mu) ∈ ⨆ n, TensorProductAlgebra.grading (form C D')
          (symmetrizer C D') Q ![lam, mu] (content C w lam) n := by
        rw [TensorProductAlgebra.iSup_grading]; trivial
      refine Submodule.iSup_induction (motive := fun y => e * y * E ∈ S) _ hy
        (fun n y hy => Submodule.subset_span (Or.inr ⟨s, hs, n, y, hy, rfl⟩)) ?_ fun y y' h h' => ?_
      · exact (congrArg (· ∈ S) (show e * 0 * E = 0 by rw [mul_zero, zero_mul])).mpr S.zero_mem
      · exact (congrArg (· ∈ S) (show e * (y + y') * E = e * y * E + e * y' * E by
          rw [mul_add, add_mul])).mpr (S.add_mem h h')
  | zero => exact S.zero_mem
  | add y z _ _ hy hz => exact S.add_mem hy hz
  | smul a y _ hy => exact S.smul_mem a hy

/-- Property. The scale `D` of the grading plays no part in the relations. -/
theorem isStendhalCapRelation_scale (D' : ℕ) (y : StendhalAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
      StendhalAlgebra Q lamPlus (ν + capContent C w lamPlus j)) :
    IsStendhalCapRelation C Q D w y ↔ IsStendhalCapRelation C Q D' w y := by
  suffices h : ∀ {D D' : ℕ} {y}, IsStendhalCapRelation C Q D w (lamPlus := lamPlus) (j := j)
      (ν := ν) y → IsStendhalCapRelation C Q D' w y from ⟨h, h⟩
  intro D D' y h
  cases h with
  | unit => exact .unit
  | box x v hv =>
    exact .box x v ((boxElement_eq_zero_iff v).2
      (mem_span_killed_scale Q C w D D' ((boxElement_eq_zero_iff v).1 hv)))
  | dot x b => exact .dot x b
  | cross x y b h hy hpos hb => exact .cross x y b h hy hpos hb
  | up x y m h hpos => exact .up x y m h hpos
  | down x y m h hpos => exact .down x y m h hpos
  | fromLeft x y b hy hp v => exact .fromLeft x y b hy hp v
  | fromRight x y b hy hp v => exact .fromRight x y b hy hp v

/-- Property. `K` is the quotient of Webster's `K̃` by the violated diagrams: an element of
`T̃^λ ⊗ T̃^{λ⁺}` kills the generator of `K` exactly when it is a sum of one that kills the generator
of `K̃` and of violated diagrams. -/
theorem killViolated_mem_span_iff (y : StendhalAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
      StendhalAlgebra Q lamPlus (ν + capContent C w lamPlus j)) :
    killViolated C Q w lamPlus j ν y ∈ Ideal.span {z | IsCapRelation C Q D w z} ↔
      y ∈ Ideal.span {r | IsStendhalCapRelation C Q D w r} ⊔
        Ideal.span (violated Q C w lamPlus j ν) := by
  let π := killViolated C Q w lamPlus j ν
  let S := Ideal.span {r | IsStendhalCapRelation C Q D w (lamPlus := lamPlus) (j := j) (ν := ν) r} ⊔
    Ideal.span (violated Q C w lamPlus j ν)
  have hπ : Function.Surjective π := TensorProduct.map_surjective
    (TensorProductAlgebra.mk_surjective Q _) (TensorProductAlgebra.mk_surjective Q _)
  have hker : ∀ {a b}, π a = π b → b ∈ S → a ∈ S := fun {a b} h hb => by
    have h0 : a - b ∈ S := Ideal.mem_sup_right
      (mem_span_violated Q C w (by rw [map_sub]; exact sub_eq_zero.2 h))
    exact sub_add_cancel a b ▸ S.add_mem h0 hb
  constructor
  · intro h
    suffices key : ∀ z ∈ Ideal.span {z | IsCapRelation C Q D w z}, ∀ a, π a = z → a ∈ S from
      key _ h y rfl
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨r, hr, rfl⟩ := hz
      exact fun a ha => hker ha (Ideal.mem_sup_left (Submodule.subset_span hr))
    | zero => exact fun a ha => hker (ha.trans (map_zero π).symm) S.zero_mem
    | add z z' _ _ hz hz' =>
      intro a ha
      obtain ⟨b, rfl⟩ := hπ z
      obtain ⟨b', rfl⟩ := hπ z'
      exact hker (ha.trans (map_add π b b').symm) (S.add_mem (hz b rfl) (hz' b' rfl))
    | smul c z _ hz =>
      intro a ha
      obtain ⟨b, rfl⟩ := hπ z
      obtain ⟨c', rfl⟩ := hπ c
      exact hker (ha.trans (map_mul π c' b).symm) (S.mul_mem_left c' (hz b rfl))
  · refine fun h => (sup_le (Ideal.span_le.2 fun r hr => ?_) (Ideal.span_le.2 fun r hr => ?_) :
      S ≤ Ideal.comap π (Ideal.span {z | IsCapRelation C Q D w z})) h
    · exact Submodule.subset_span ⟨r, hr, rfl⟩
    · have h0 : π r = 0 := by
        rcases hr with ⟨s, b, hs, rfl⟩ | ⟨s, b, hs, rfl⟩
        · refine (Algebra.TensorProduct.map_tmul _ _ _ _).trans
            ((congrArg (· ⊗ₜ[k] _) ?_).trans (TensorProduct.zero_tmul _ _))
          exact (map_mul _ _ _).trans (mul_eq_zero_of_left
            (TensorProductAlgebra.idem_eq_zero_of_isViolated Q _ hs) _)
        · refine (Algebra.TensorProduct.map_tmul _ _ _ _).trans
            ((congrArg (_ ⊗ₜ[k] ·) ?_).trans (TensorProduct.tmul_zero _ _))
          exact (map_mul _ _ _).trans (mul_eq_zero_of_left
            (TensorProductAlgebra.idem_eq_zero_of_isViolated Q _ hs) _)
      exact (congrArg (· ∈ Ideal.span {z | IsCapRelation C Q D w z}) h0).mpr (Ideal.zero_mem _)

/-- Property. The same for the bimodule itself, for a reduced word of the longest element and dual
ends: its elements that are zero come from relations of `K̃` and violated diagrams. -/
theorem mkQ_killViolated_eq_zero_iff [Fintype I] (hw : C.IsLongestWord w)
    (hdual : lamPlus j.succ = dualWeight C w (lamPlus j.castSucc))
    (y : StendhalAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
      StendhalAlgebra Q lamPlus (ν + capContent C w lamPlus j)) :
    (Submodule.mkQ (capSpan C Q D w lamPlus j ν) (killViolated C Q w lamPlus j ν y) :
        coevaluationBimodule C Q D w lamPlus j ν) = 0 ↔
      y ∈ Ideal.span {r | IsStendhalCapRelation C Q D w r} ⊔
        Ideal.span (violated Q C w lamPlus j ν) :=
  (Submodule.Quotient.mk_eq_zero _).trans
    ((iff_of_eq (congrArg (killViolated C Q w lamPlus j ν y ∈ ·)
      (capSpan_eq_span_relations C Q D w hw hdual))).trans (killViolated_mem_span_iff Q C w D y))

end Tilde

section TrivialEnds

open FurtherTheory.WebsterTrivialCap
open KLR.StendhalAlgebra (path)

variable {I : Type u} [DecidableEq I] (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) [Fact (IsParameterPolynomials C Q)] (i : I)

/-- Value. With labels `0` at both ends of a cap and one black strand besides it, `K̃` is free of
rank three over the algebra at the top, the polynomials in the dot of that strand: its basis are the
diagrams in which the strand crosses both ends of the cap, one or none. `K` is zero, as the strand
has no red strand on its left. -/
theorem existsUnique_combination_stendhal
    (z : StendhalAlgebra Q (trivialEnds (I := I) ∘ gapSkip (0 : Fin 1)) ({i} : Multiset I) ⊗[k]
      StendhalAlgebra Q (trivialEnds (I := I)) ({i} : Multiset I)) :
    (∃! a : Fin 3 → StendhalAlgebra Q (trivialEnds (I := I) ∘ gapSkip (0 : Fin 1)) {i},
      z - ∑ q : Fin 3, a q ⊗ₜ path Q trivialEnds i 2 q ∈ Ideal.span {y |
        IsStendhalCapRelation C Q D [i] (lamPlus := trivialEnds) (j := (0 : Fin 1)) (ν := {i}) y}) ∧
      Subsingleton (capBimodule C Q D [i] trivialEnds (0 : Fin 1) {i}).carrier :=
  ⟨existsUnique_combination C D Q i z,
    subsingleton_capBimodule C D Q [i] trivialEnds (Multiset.singleton_ne_zero i)⟩

/-- Example. There `1` is no relation, as the generator of `K̃` is not zero. -/
theorem not_isStendhalCapRelation_one :
    ¬ IsStendhalCapRelation C Q D [i] (lamPlus := trivialEnds) (j := (0 : Fin 1)) (ν := {i}) 1 := by
  intro h
  have htop := (Ideal.eq_top_iff_one (relationIdeal C D Q i)).2 (Submodule.subset_span h)
  obtain ⟨a, -, ha⟩ := existsUnique_combination C D Q i 0
  have hall : ∀ b, b = a := fun b => ha b (htop ▸ Submodule.mem_top)
  have h01 := congrArg (aboveValue Q i) (congrFun ((hall 0).trans (hall 1).symm) 0)
  simp at h01

end TrivialEnds

section Beside

open KhovanovStudies.WebsterCapBeside

variable {I k : Type u} [DecidableEq I] [Field k] (C : CartanDatum I)
  (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) [Fact (IsParameterPolynomials C Q)] (i : I) {l : ℕ}
  (j : Fin (l + 1))

/-- Value. With any number of red strands on either side of a cap, all ends of weight `1`, and no
black strand besides that of the cap the bimodule is a line, as Webster's basis says: above the cap
and in `L_μ` there is one diagram each. -/
theorem exists_basis_beside :
    ∃ v : coevaluationBimodule C Q D [i] (fun _ _ => 1) j 0,
      ∀ x, ∃! c : k, x = algebraMap k (CapAlgebra Q i j C) c • v := by
  let N : Submodule (CapAlgebra Q i j C) (CapAlgebra Q i j C) :=
    Submodule.span _ (capKilled C Q D [i] (fun _ _ => 1) j 0)
  refine ⟨N.mkQ 1, fun x => ?_⟩
  obtain ⟨z, rfl⟩ := N.mkQ_surjective x
  have h : ∀ c : k, N.mkQ z = algebraMap k (CapAlgebra Q i j C) c • N.mkQ 1 ↔
      z - c • (1 : CapAlgebra Q i j C) ∈ N := fun c => by
    rw [← map_smul, Algebra.smul_def, smul_eq_mul]
    exact Submodule.Quotient.eq N
  refine ⟨value Q i j C z, (h _).2 (sub_value_smul_one_mem Q i j C D z), fun c hc => ?_⟩
  have h := value_eq_zero_of_mem_span Q i j C D ((h c).1 hc)
  rw [map_sub, map_smul, map_one, smul_eq_mul, mul_one] at h
  exact (sub_eq_zero.1 h).symm

end Beside

section Rational

/-- For `𝔰𝔩₂` over the rationals, weight `1` at both ends, no other strand and `D = 2`, the bimodule
of the coevaluation is not zero. -/
theorem toCoev_one_ne_zero_sl2 :
    toCoev (CartanDatum.typeA 1) (fun _ _ => (0 : MvPolynomial (Fin 2) ℚ)) 2 0 (fun _ => 1) 1 ≠ 0 :=
  toCoev_one_ne_zero _ _ 2 0 (fun _ => 1) le_rfl

/-- The two ends of weight `1` of the cap. -/
abbrev endsSL2 : Fin (0 + 2) → Fin 1 → ℕ := ![fun _ => 1, fun _ => 1]

/-- The parameters of `𝔰𝔩₂`. -/
noncomputable abbrev paramsSL2 : Fin 1 → Fin 1 → MvPolynomial (Fin 2) ℚ := fun _ _ => 0

/-- The algebra the bimodule is a module over, in this case. -/
abbrev AlgebraSL2 : Type :=
  TensorProductAlgebra paramsSL2 (endsSL2 ∘ gapSkip (0 : Fin 1)) (0 : Multiset (Fin 1)) ⊗[ℚ]
    TensorProductAlgebra paramsSL2 endsSL2
      (0 + capContent (CartanDatum.typeA 1) [0] endsSL2 (0 : Fin 1))

/-- Example. In this case the relations do not kill the cap. -/
theorem one_notMem_span_sl2 :
    (1 : AlgebraSL2) ∉ Ideal.span {z | IsCapRelation (CartanDatum.typeA 1) paramsSL2 2 [0]
      (lamPlus := endsSL2) (j := (0 : Fin 1)) (ν := 0) z} := fun h =>
  toCoev_one_ne_zero_sl2 ((Submodule.Quotient.mk_eq_zero _).2 (Submodule.span_le.2
    (fun _ hz => mem_capSpan (CartanDatum.typeA 1) paramsSL2 2 [0] hz) h))

/-- The diagram in which the strand of the cap leaves it to the right. -/
noncomputable abbrev leavingSL2 : AlgebraSL2 :=
  (1 : TensorProductAlgebra paramsSL2 (endsSL2 ∘ gapSkip (0 : Fin 1)) (0 : Multiset (Fin 1))) ⊗ₜ[ℚ]
    (TensorProductAlgebra.mk paramsSL2 endsSL2 (StendhalAlgebra.downAt paramsSL2 endsSL2 0 1) :
      TensorProductAlgebra paramsSL2 endsSL2 ({0} : Multiset (Fin 1)))

/-- Example. In this case the diagram in which the strand of the cap leaves it to the right is
zero, so the bimodule is the simple module and not the projective one of the cap. -/
theorem mkQ_leaving_eq_zero_sl2 :
    Submodule.mkQ (Submodule.span AlgebraSL2
        (capKilled (CartanDatum.typeA 1) paramsSL2 2 [0] endsSL2 (0 : Fin 1) 0)) leavingSL2 =
      (0 : coevaluationBimodule (CartanDatum.typeA 1) paramsSL2 2 [0] endsSL2 (0 : Fin 1) 0) := by
  refine (toCoev_eq_zero_iff (CartanDatum.typeA 1) paramsSL2 2 0 (fun _ => 1) leavingSL2).2 ?_
  rw [CupCapSanity.toPair_eq_zero_iff]
  refine Submodule.subset_span (Or.inr ⟨onePos _ 0 2, ?_, _, _,
    TensorProductAlgebra.mk_mem_grading _ _ _ _
      (StendhalAlgebra.downAt_mem_grading paramsSL2 endsSL2 0 _ _ Nat.one_lt_two), ?_⟩)
  · exact (StendhalTriple.onePos_kappa (lam := endsSL2) (i := 0) 2 1).trans_lt Nat.one_pos
  · refine (evalTop_one_tmul _ _ _ _ _).trans ?_
    rw [CupCapSanity.boxIdem_one]
    show TensorProductAlgebra.mk paramsSL2 endsSL2 (StendhalAlgebra.downAt paramsSL2 endsSL2 0 1) =
      TensorProductAlgebra.mk paramsSL2 endsSL2 (StendhalAlgebra.idemAt paramsSL2 endsSL2 0 2) *
        TensorProductAlgebra.mk paramsSL2 endsSL2 (StendhalAlgebra.downAt paramsSL2 endsSL2 0 1) *
        TensorProductAlgebra.mk paramsSL2 endsSL2 (StendhalAlgebra.idemAt paramsSL2 endsSL2 0 1)
    rw [← map_mul, ← map_mul, StendhalAlgebra.idemAt_mul_downAt, StendhalAlgebra.downAt_mul_idemAt]

/-- Example. In this case the cap has degree `0`. -/
theorem mkQ_one_mem_deg_sl2 :
    (Submodule.mkQ (Submodule.span AlgebraSL2
        (capKilled (CartanDatum.typeA 1) paramsSL2 2 [0] endsSL2 (0 : Fin 1) 0)) (1 : AlgebraSL2) :
      coevaluationBimodule (CartanDatum.typeA 1) paramsSL2 2 [0] endsSL2 (0 : Fin 1) 0) ∈
      (coevaluationBimodule (CartanDatum.typeA 1) paramsSL2 2 [0] endsSL2 (0 : Fin 1) 0).deg 0 :=
  toCoev_one_mem_deg _ _ 2 0 (fun _ => 1)

end Rational

section WeightTwo

variable {k : Type} [Field k] (P : Fin 1 → Fin 1 → MvPolynomial (Fin 2) k) (D : ℕ)
  [Fact (IsParameterPolynomials (CartanDatum.typeA 1) P)]

/-- The two ends of weight `2` of a cap for `𝔰𝔩₂`. -/
abbrev endsTwo : Fin (0 + 2) → Fin 1 → ℕ := ![fun _ => 2, fun _ => 2]

/-- The diagrams below the cap. -/
abbrev BelowTwo : Type :=
  TensorProductAlgebra P endsTwo (0 + capContent (CartanDatum.typeA 1) [0] endsTwo (0 : Fin 1))

/-- The algebra of the bimodule. -/
abbrev AlgebraTwo : Type :=
  TensorProductAlgebra P (endsTwo ∘ gapSkip (0 : Fin 1)) (0 : Multiset (Fin 1)) ⊗[k] BelowTwo P

omit [Fact (IsParameterPolynomials (CartanDatum.typeA 1) P)] in
/-- Two black strands leave the cap. -/
theorem card_capContent_two :
    Multiset.card (0 + capContent (CartanDatum.typeA 1) [0] endsTwo (0 : Fin 1)) = 2 := by decide

omit [Fact (IsParameterPolynomials (CartanDatum.typeA 1) P)] in
/-- The two strands of the cap, without those above it. -/
theorem card_capTwo :
    Multiset.card (capContent (CartanDatum.typeA 1) [0] endsTwo (0 : Fin 1)) = 2 := by decide

/-- The action on the plane. -/
noncomputable def planeRep : BelowTwo P →ₐ[k] Matrix (Fin 2) (Fin 2) k :=
  MiddleRep.rep P card_capContent_two (fun _ => le_rfl) (fun _ => le_rfl)

/-- The scalars of the empty row. -/
noncomputable def topTwo :
    TensorProductAlgebra P (endsTwo ∘ gapSkip (0 : Fin 1)) (0 : Multiset (Fin 1)) ≃ₐ[k] k :=
  (AlgEquiv.ofBijective (Algebra.ofId k _)
    (TensorProductAlgebra.algebraMap_zero_bijective P (endsTwo ∘ gapSkip (0 : Fin 1)))).symm

/-- The two algebras acting on the plane. -/
noncomputable def evalTwo : AlgebraTwo P →ₐ[k] Matrix (Fin 2) (Fin 2) k :=
  Algebra.TensorProduct.lift ((Algebra.ofId k _).comp (topTwo P).toAlgHom) (planeRep P)
    fun x y => Algebra.commute_algebraMap_left (topTwo P x) (planeRep P y)

omit [Fact (IsParameterPolynomials (CartanDatum.typeA 1) P)] in
/-- The value on `a ⊗ y`. -/
theorem evalTwo_tmul (a : TensorProductAlgebra P (endsTwo ∘ gapSkip (0 : Fin 1))
    (0 : Multiset (Fin 1)))
    (y : BelowTwo P) : evalTwo P (a ⊗ₜ[k] y) = topTwo P a • planeRep P y :=
  (Algebra.TensorProduct.lift_tmul (S := k) ((Algebra.ofId k _).comp (topTwo P).toAlgHom)
    (planeRep P) (fun x _ => Algebra.commute_algebraMap_left (topTwo P x) _) a y).trans
      (Algebra.smul_def (topTwo P a) (planeRep P y)).symm

omit [Fact (IsParameterPolynomials (CartanDatum.typeA 1) P)] in
/-- With one label the arrangement below the cap is that of the cap, read in the block below. -/
theorem insertTriple_middle_iff (x : CapPlace endsTwo (0 : Fin 1) (0 : Multiset (Fin 1)))
    (s : StendhalTriple (capPair endsTwo (0 : Fin 1))
      (capContent (CartanDatum.typeA 1) [0] endsTwo (0 : Fin 1))) :
    MiddleRep.IsMiddle (insertTriple x s) ↔ MiddleRep.IsMiddle s := by
  have hpos : x.pos = 0 := Nat.lt_one_iff.1 x.1.2.isLt
  have e : ∀ r : Fin 2, insertKappa x s r = (s.kappa r : ℕ) := fun r => by
    rw [insertKappa, dif_neg (show ¬(r : ℕ) < ((0 : Fin 1) : ℕ) by simp),
      dif_pos (show (r : ℕ) ≤ ((0 : Fin 1) : ℕ) + 1 by simp; omega), hpos, zero_add]
    congr 1
  exact and_congr (Eq.congr_left (e 0)) ((Eq.congr_left (e 1)).trans
    (Eq.congr_right (congrArg Multiset.card (zero_add _))))

omit [Fact (IsParameterPolynomials (CartanDatum.typeA 1) P)] in
/-- Diagrams placed below the maximum act as they are. -/
theorem planeRep_flip_insertDiagram (x : CapPlace endsTwo (0 : Fin 1) (0 : Multiset (Fin 1)))
    (v : FreeAlgebra k (StendhalAlgebra.Gen (capPair endsTwo (0 : Fin 1))
      (capContent (CartanDatum.typeA 1) [0] endsTwo (0 : Fin 1)))) :
    planeRep P (TensorProductAlgebra.flip P endsTwo (insertDiagram x v)) =
      MiddleRep.rep P (lam := capPair endsTwo (0 : Fin 1))
        (ν := capContent (CartanDatum.typeA 1) [0] endsTwo (0 : Fin 1)) card_capTwo
        (fun _ => le_rfl) (fun _ => le_rfl)
        (TensorProductAlgebra.flip P _
          (TensorProductAlgebra.mk P _ (StendhalAlgebra.mk P _ v))) := by
  classical
  let ψ := MiddleRep.flippedRep P (lam := endsTwo)
    (ν := 0 + capContent (CartanDatum.typeA 1) [0] endsTwo (0 : Fin 1)) card_capContent_two
    (fun _ => le_rfl) (fun _ => le_rfl)
  have hidem : ∀ t, ψ (TensorProductAlgebra.idem P endsTwo t) =
      MulOpposite.op (if MiddleRep.IsMiddle t then 1 else 0) := fun t =>
    MiddleRep.flippedRep_gen P _ _ _ (Sum.inl t)
  have hdot : ∀ b : ℕ, b < 2 → ψ (dotAt P endsTwo b) =
      MulOpposite.op (if b = 0 then MiddleRep.X k else -MiddleRep.X k) := by
    intro b hb
    obtain ⟨t₀, ht₀, huniq⟩ := MiddleRep.existsUnique_isMiddle (lam := endsTwo)
      (ν := 0 + capContent (CartanDatum.typeA 1) [0] endsTwo (0 : Fin 1))
    have := Fintype.ofFinite (StendhalTriple endsTwo
      (0 + capContent (CartanDatum.typeA 1) [0] endsTwo (0 : Fin 1)))
    rw [dotAt, dif_pos (hb.trans_eq card_capContent_two.symm), finsum_eq_sum_of_fintype, map_sum,
      Finset.sum_eq_single_of_mem t₀ (Finset.mem_univ _)]
    · exact (MiddleRep.flippedRep_gen P _ _ _ _).trans (congrArg MulOpposite.op (if_pos ht₀))
    · exact fun t _ ht => (MiddleRep.flippedRep_gen P _ _ _ _).trans
        ((congrArg MulOpposite.op (if_neg fun h => ht (huniq t h))).trans MulOpposite.op_zero)
  have hcross : ψ (crossAt P endsTwo 0) = MulOpposite.op (MiddleRep.P k) := by
    obtain ⟨t₀, ht₀, huniq⟩ := MiddleRep.existsUnique_isMiddle (lam := endsTwo)
      (ν := 0 + capContent (CartanDatum.typeA 1) [0] endsTwo (0 : Fin 1))
    have hlt :
        0 < Multiset.card (0 + capContent (CartanDatum.typeA 1) [0] endsTwo (0 : Fin 1)) - 1 := by
      rw [card_capContent_two]; omega
    have hadj : t₀.Adjacent ⟨0, hlt⟩ := fun m => by
      fin_cases m
      · exact fun e => Nat.zero_ne_one (ht₀.1.symm.trans e)
      · exact fun e => by
          have h := ht₀.2.symm.trans e
          have h' := card_capContent_two
          have h'' : (KLRAlgebra.hi (⟨0, hlt⟩ : Fin _) : ℕ) = 1 := rfl
          omega
    have := Fintype.ofFinite {t : StendhalTriple endsTwo
      (0 + capContent (CartanDatum.typeA 1) [0] endsTwo (0 : Fin 1)) // t.Adjacent ⟨0, hlt⟩}
    rw [crossAt, dif_pos hlt, finsum_eq_sum_of_fintype, map_sum,
      Finset.sum_eq_single_of_mem ⟨t₀, hadj⟩ (Finset.mem_univ _)]
    · exact (MiddleRep.flippedRep_gen P _ _ _ _).trans (congrArg MulOpposite.op (if_pos ht₀))
    · exact fun t _ ht => (MiddleRep.flippedRep_gen P _ _ _ _).trans
        ((congrArg MulOpposite.op (if_neg fun h => ht (Subtype.ext (huniq t.1 h)))).trans
          MulOpposite.op_zero)
  have hred : ∀ m, ψ (redAt P endsTwo m) = 0 := fun m => by
    have :=
      Fintype.ofFinite {t : StendhalTriple endsTwo
        (0 + capContent (CartanDatum.typeA 1) [0] endsTwo (0 : Fin 1)) ×
      StendhalTriple endsTwo (0 + capContent (CartanDatum.typeA 1) [0] endsTwo (0 : Fin 1)) //
        t.1.Step m t.2}
    rw [redAt, finsum_eq_sum_of_fintype, map_sum]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [map_add]
    refine (congrArg₂ (· + ·) (MiddleRep.flippedRep_gen P _ _ _ _)
      (MiddleRep.flippedRep_gen P _ _ _ _)).trans ?_
    simp [MiddleRep.value]
  have key : ∀ g, ψ (insertDiagram x (FreeAlgebra.ι k g)) =
      MulOpposite.op (MiddleRep.value (k := k) g) := by
    intro g
    have hx0 : x.pos = 0 := Nat.lt_one_iff.1 x.1.2.isLt
    rw [insertDiagram, FreeAlgebra.lift_ι_apply]
    rcases g with s | ⟨y, s⟩ | ⟨⟨y, s⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩
    · exact (hidem _).trans (congrArg MulOpposite.op
        (if_congr (insertTriple_middle_iff x s) rfl rfl))
    · have hlt : x.pos + y < 2 := by
        have h1 : x.pos = 0 := Nat.lt_one_iff.1 x.1.2.isLt
        have h2 : (y : ℕ) < 2 := y.isLt.trans_eq card_capTwo
        omega
      show ψ (dotAt P endsTwo (x.pos + y) *
          TensorProductAlgebra.idem P endsTwo (insertTriple x s)) = _
      rw [map_mul, hidem, hdot _ hlt, ← MulOpposite.op_mul]
      refine congrArg MulOpposite.op ?_
      rw [if_congr (insertTriple_middle_iff x s) rfl rfl, hx0, zero_add]
      simp only [MiddleRep.value, Sum.elim_inr, Sum.elim_inl]
      split_ifs <;> simp
    · have hy : (y : ℕ) = 0 := by
        have := y.isLt
        have e := card_capTwo
        omega
      show ψ (crossAt P endsTwo (x.pos + y) *
          TensorProductAlgebra.idem P endsTwo (insertTriple x s)) = _
      rw [map_mul, hidem, hy, hx0, add_zero, hcross, ← MulOpposite.op_mul]
      refine congrArg MulOpposite.op ?_
      rw [if_congr (insertTriple_middle_iff x s) rfl rfl]
      simp only [MiddleRep.value, Sum.elim_inr, Sum.elim_inl]
      split_ifs <;> simp
    all_goals
      show ψ (_ * redAt P endsTwo _ * _) = _
      rw [map_mul, map_mul, hred, mul_zero, zero_mul]
      exact MulOpposite.op_zero.symm
  let ψ' := MiddleRep.flippedRep P (lam := capPair endsTwo (0 : Fin 1))
    (ν := capContent (CartanDatum.typeA 1) [0] endsTwo (0 : Fin 1)) card_capTwo
    (fun _ => le_rfl) (fun _ => le_rfl)
  have h : ψ.comp (insertDiagram x) = ψ'.comp ((TensorProductAlgebra.mk P _).comp
      (StendhalAlgebra.mk P _)) :=
    FreeAlgebra.hom_ext (funext fun g => (key g).trans (MiddleRep.flippedRep_gen P _ _ _ g).symm)
  exact congrArg MulOpposite.unop (AlgHom.congr_fun h v)

omit [Fact (IsParameterPolynomials (CartanDatum.typeA 1) P)] in
/-- The idempotent of the cap acts as the identity. -/
theorem planeRep_capIdem (x : CapPlace endsTwo (0 : Fin 1) (0 : Multiset (Fin 1))) :
    planeRep P (TensorProductAlgebra.flip P endsTwo
      (capIdem (CartanDatum.typeA 1) P [0] x)) = 1 := by
  obtain ⟨s₀, hs₀, huniq⟩ := MiddleRep.existsUnique_isMiddle
    (lam := capPair endsTwo (0 : Fin 1))
    (ν := capContent (CartanDatum.typeA 1) [0] endsTwo (0 : Fin 1))
  refine (congrArg (fun t => planeRep P (TensorProductAlgebra.flip P endsTwo t))
    (finsum_eq_single _ ⟨s₀, hs₀.1, hs₀.2⟩ fun s hs =>
      absurd (Subtype.ext (huniq s.1 ⟨s.2.1, s.2.2⟩)) hs)).trans ?_
  rw [TensorProductAlgebra.flip_idem]
  exact (MiddleRep.rep_mk P _ _ _ _).trans ((MiddleRep.stendhalRep_gen P _ _ _ _).trans
    (if_pos ((insertTriple_middle_iff x s₀).2 hs₀)))

/-- The vectors that the box of `L_μ` fixes. -/
noncomputable abbrev boxMatrix : Matrix (Fin 2) (Fin 2) k := MiddleRep.P k * MiddleRep.X k

/-- The elements that act as zero on the box. -/
noncomputable def annihilatorTwo : Submodule (AlgebraTwo P) (AlgebraTwo P) where
  carrier := {z | evalTwo P z * boxMatrix = 0}
  zero_mem' := by show evalTwo P 0 * _ = 0; rw [map_zero, zero_mul]
  add_mem' {a b} ha hb := by
    show evalTwo P (a + b) * _ = 0
    rw [map_add, add_mul, ha, hb, add_zero]
  smul_mem' r z hz := by
    show evalTwo P (r * z) * _ = 0
    rw [map_mul, mul_assoc, hz, mul_zero]

/-- Every relation kills the box. -/
theorem mem_annihilatorTwo_of_isCapRelation {z : AlgebraTwo P}
    (hz : IsCapRelation (CartanDatum.typeA 1) P D [0] (lamPlus := endsTwo) (j := (0 : Fin 1))
      (ν := 0) z) : z ∈ annihilatorTwo P := by
  classical
  have : Subsingleton (StendhalTriple (endsTwo ∘ gapSkip (0 : Fin 1)) (0 : Multiset (Fin 1))) :=
    StendhalTriple.subsingleton_zero
  have hcap : ∀ (x : CapPlace endsTwo (0 : Fin 1) (0 : Multiset (Fin 1))) (u : BelowTwo P),
      evalTwo P (capTensor (CartanDatum.typeA 1) P [0] 1 x u) =
        planeRep P (TensorProductAlgebra.flip P endsTwo u) := fun x u => by
    have h1 : TensorProductAlgebra.idem P (endsTwo ∘ gapSkip (0 : Fin 1)) x.triple = 1 := by
      rw [← TensorProductAlgebra.sum_idem P, Fintype.sum_subsingleton _ x.triple]
    unfold capTensor
    rw [h1, one_mul]
    refine (evalTwo_tmul P _ _).trans ?_
    rw [map_one, one_smul]
    exact (congrArg (planeRep P) (TensorProductAlgebra.flip_mul P endsTwo _ _)).trans
      ((map_mul _ _ _).trans ((congrArg (_ * ·) (planeRep_capIdem P x)).trans (mul_one _)))
  cases hz with
  | unit =>
    have : Subsingleton (CapPlace endsTwo (0 : Fin 1) (0 : Multiset (Fin 1))) :=
      ⟨fun x y => Subtype.ext (Prod.ext (StendhalTriple.subsingleton_zero.elim _ _)
        (Fin.ext (by have := x.1.2.isLt; have := y.1.2.isLt; simp at *)))⟩
    let x₀ : CapPlace endsTwo (0 : Fin 1) (0 : Multiset (Fin 1)) :=
      ⟨(⟨⟨fun a => absurd a.isLt (by simp), rfl⟩, ⟨fun m => m.elim0, fun m => m.elim0⟩⟩, 0),
        fun m => m.elim0⟩
    show evalTwo P _ * _ = 0
    rw [finsum_eq_single _ x₀ fun y hy => absurd (Subsingleton.elim y x₀) hy, map_sub,
      map_one, hcap,
      TensorProductAlgebra.flip_apply, map_one, MulOpposite.unop_one, map_one, sub_self, zero_mul]
  | box x v hv =>
    show evalTwo P _ * _ = 0
    rw [hcap, planeRep_flip_insertDiagram]
    revert hv
    generalize (TensorProductAlgebra.flip P (capPair endsTwo (0 : Fin 1))
      (TensorProductAlgebra.mk P _ (StendhalAlgebra.mk P _ v))) = u
    intro hv
    induction hv using Submodule.span_induction with
    | mem y hy =>
      rcases hy with rfl | ⟨s, hs, n, y, hy, rfl⟩
      · rw [map_sub, map_one]
        refine (congrArg (fun t => (1 - t) * boxMatrix) (MiddleRep.rep_boxIdem (CartanDatum.typeA 1)
          P 0 (fun _ => 2) card_capTwo fun _ => le_rfl)).trans ?_
        ext a b
        fin_cases a <;> fin_cases b <;>
          simp [boxMatrix, MiddleRep.P, MiddleRep.X, Matrix.mul_apply, Fin.sum_univ_two]
      · have h0 : ¬MiddleRep.IsMiddle s := fun h => (Nat.ne_of_lt hs) h.2
        rw [map_mul, map_mul]
        refine (congrArg (fun t => t * _ * _ * boxMatrix) ((MiddleRep.rep_mk P _ _ _ _).trans
          ((MiddleRep.stendhalRep_gen P _ _ _ (Sum.inl s)).trans (if_neg h0)))).trans ?_
        rw [zero_mul, zero_mul, zero_mul]
    | zero => rw [map_zero, zero_mul]
    | add a b _ _ ha hb => rw [map_add, add_mul, ha, hb, add_zero]
    | smul r a _ ha =>
      exact (congrArg (· * boxMatrix) (map_mul _ r a)).trans
        ((mul_assoc _ _ _).trans ((congrArg _ ha).trans (mul_zero _)))
  | dot x b => exact absurd b.isLt (by simp)
  | cross x y b => exact absurd b.isLt (by simp)
  | up x y m => exact m.elim0
  | down x y m => exact m.elim0
  | fromLeft x y b => exact absurd b.isLt (by simp)
  | fromRight x y b => exact absurd b.isLt (by simp)

/-- Example. For `𝔰𝔩₂` and weight `2` the cap is not killed. -/
theorem one_notMem_capSpan_two :
    (1 : AlgebraTwo P) ∉ Submodule.span (AlgebraTwo P)
      (capKilled (CartanDatum.typeA 1) P D [0] endsTwo (0 : Fin 1) 0) := by
  classical
  intro h
  suffices key : ∀ y ∈ capKilled (CartanDatum.typeA 1) P D [0] endsTwo (0 : Fin 1) 0,
      evalTwo P y * boxMatrix = 0 by
    have h1 : evalTwo P 1 * boxMatrix = (0 : Matrix (Fin 2) (Fin 2) k) :=
      Submodule.span_induction (p := fun y _ => evalTwo P y * boxMatrix = 0) key
        ((congrArg (· * boxMatrix) (map_zero (evalTwo P))).trans (zero_mul _))
        (fun a b _ _ ha hb => (congrArg (· * boxMatrix) (map_add (evalTwo P) a b)).trans
          ((add_mul _ _ _).trans (by rw [ha, hb, add_zero])))
        (fun r a _ ha => (congrArg (· * boxMatrix) (map_mul (evalTwo P) r a)).trans
          ((mul_assoc _ _ _).trans ((congrArg _ ha).trans (mul_zero _)))) h
    rw [map_one, one_mul] at h1
    simpa [boxMatrix, MiddleRep.P, MiddleRep.X, Matrix.mul_apply, Fin.sum_univ_two] using
      congrFun (congrFun h1 0) 0
  rintro y ⟨z, hz, n, rfl⟩
  have hint := (GradedModuleCatB.regular
    (capGrading (CartanDatum.typeA 1) P D [0] endsTwo (0 : Fin 1) 0)).isInternal
  have hdeg : ∀ m (u : AlgebraTwo P),
      u ∈ capGrading (CartanDatum.typeA 1) P D [0] endsTwo (0 : Fin 1) 0 m →
      evalTwo P u * boxMatrix ∈ MiddleRep.degreePart (k := k) (CartanDatum.typeA 1) D 0 m := by
    intro m u hu
    have hmem := algHom_mem_of_mem_tensorGrading _ _ (evalTwo P)
      (MiddleRep.degreePart (k := k) (CartanDatum.typeA 1) D 0 m) (fun a b hab v hv u hu => by
        rw [evalTwo_tmul]
        by_cases ha : a = 0
        · rw [ha, zero_add] at hab
          exact Submodule.smul_mem _ _ (hab ▸ MiddleRep.rep_mem_degreePart P _ _ _
            (CartanDatum.typeA 1) D 0 hu)
        · rw [TensorProductAlgebra.eq_zero_of_mem_grading_zero _ _ P _ ha hv, map_zero, zero_smul]
          exact Submodule.zero_mem _) hu
    intro a b hab
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases b <;> simp [boxMatrix, MiddleRep.P, MiddleRep.X, Matrix.mul_apply, Fin.sum_univ_two]
    exact hmem a 0 hab
  show evalTwo P _ * boxMatrix = 0
  ext a b
  by_cases hab : (2 * symmetrizer (CartanDatum.typeA 1) D 0) * ((a : ℤ) - b) = n
  · obtain ⟨S, hS⟩ := GradedModule.exists_sum_component hint z
    have h0 : evalTwo P z * boxMatrix = 0 := mem_annihilatorTwo_of_isCapRelation P D hz
    replace h0 := (congrArg (fun t => evalTwo P t * boxMatrix) hS).trans h0
    replace h0 := (((congrArg (· * boxMatrix) (map_sum (evalTwo P) _ S)).trans
      (Finset.sum_mul _ _ _)).symm).trans h0
    have h1 := congrFun (congrFun h0 a) b
    rw [Matrix.sum_apply, Finset.sum_eq_single n (fun m _ hm => hdeg m _
        (GradedModule.component_mem hint m z) a b (hab ▸ hm.symm)) (fun hn => ?_)] at h1
    · exact h1
    · have : GradedModule.component hint n z = 0 := by
        conv_lhs => rw [← hS, map_sum]
        exact Finset.sum_eq_zero fun m hm => GradedModule.component_of_mem_ne _
          (GradedModule.component_mem hint m z) fun e => hn (e ▸ hm)
      exact (congrArg (fun u : AlgebraTwo
        P => (evalTwo P u * (boxMatrix : Matrix (Fin 2) (Fin 2) k)) a b) this).trans
        ((congrArg (fun t : Matrix (Fin 2) (Fin 2) k => (t * (boxMatrix : Matrix (Fin 2) (Fin 2) k))
          a b) (map_zero (evalTwo P))).trans
          (by rw [zero_mul]; rfl))
  · exact hdeg n _ (GradedModule.component_mem hint n z) a b hab

/-- Example. The relations do not kill the cap of weight `2`. -/
theorem one_notMem_span_two :
    (1 : AlgebraTwo P) ∉ Ideal.span {z | IsCapRelation (CartanDatum.typeA 1) P D [0]
      (lamPlus := endsTwo) (j := (0 : Fin 1)) (ν := 0) z} := fun h =>
  one_notMem_capSpan_two P D (Submodule.span_le.2
    (fun _ hz => mem_capSpan (CartanDatum.typeA 1) P D [0] hz) h)

/-- Example. For weight `2` and `D = 2` the cap has degree `-2`. -/
theorem mkQ_one_mem_deg_two :
    (Submodule.mkQ (Submodule.span (AlgebraTwo P)
        (capKilled (CartanDatum.typeA 1) P 2 [0] endsTwo (0 : Fin 1) 0)) (1 : AlgebraTwo P) :
      coevaluationBimodule (CartanDatum.typeA 1) P 2 [0] endsTwo (0 : Fin 1) 0) ∈
      (coevaluationBimodule (CartanDatum.typeA 1) P 2 [0] endsTwo (0 : Fin 1) 0).deg (-2) := by
  have h := mkQ_one_mem_deg (CartanDatum.typeA 1) P 2 [0] (lamPlus := endsTwo) (j := (0 : Fin 1))
    (ν := (0 : Multiset (Fin 1)))
  have e : boxShift (CartanDatum.typeA 1) [0] (endsTwo (0 : Fin 1).castSucc) = 1 := by decide
  rw [e] at h
  exact h

end WeightTwo

section Loop

open KLRAlgebra (lo hi)

open Classical in
/-- The red crossings that start at one arrangement. -/
theorem redAt_mul_idem {I : Type*} {k : Type*} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
    {n : ℕ} (lam : Fin n → I → ℕ) {ν : Multiset I} [Fintype (StendhalTriple lam ν)] (m : Fin n)
    (s : StendhalTriple lam ν) :
    redAt Q lam m * TensorProductAlgebra.idem Q lam s =
      (∑ st : {st : StendhalTriple lam ν × StendhalTriple lam ν // st.1.Step m st.2},
        if st.1.1 = s then TensorProductAlgebra.mk Q lam (StendhalAlgebra.up Q lam st.2) else 0) +
      ∑ st : {st : StendhalTriple lam ν × StendhalTriple lam ν // st.1.Step m st.2},
        if st.1.2 = s then TensorProductAlgebra.mk Q lam
          (StendhalAlgebra.down Q lam st.2) else 0 := by
  rw [redAt, finsum_eq_sum_of_fintype, ← Finset.sum_add_distrib]
  refine (Finset.sum_mul _ _ _).trans ?_
  refine Finset.sum_congr rfl fun st _ => ?_
  rw [add_mul, ← TensorProductAlgebra.mk_idem, ← map_mul, ← map_mul]
  congr 1 <;> split_ifs with h
  · rw [← h, StendhalAlgebra.up_mul_idem]
  · rw [← StendhalAlgebra.up_mul_idem Q lam st.2, mul_assoc,
      StendhalAlgebra.idem_mul_idem_of_ne Q lam h, mul_zero, map_zero]
  · rw [← h, StendhalAlgebra.down_mul_idem]
  · rw [← StendhalAlgebra.down_mul_idem Q lam st.2, mul_assoc,
      StendhalAlgebra.idem_mul_idem_of_ne Q lam h, mul_zero, map_zero]

open Classical in
/-- Of the steps from one arrangement only one is upward. -/
theorem upSum_eq {I : Type*} {k : Type*} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
    {n : ℕ} (lam : Fin n → I → ℕ) {ν : Multiset I} [Fintype (StendhalTriple lam ν)] {m : Fin n}
    {s t : StendhalTriple lam ν} (h : s.Step m t) :
    (∑ st : {st : StendhalTriple lam ν × StendhalTriple lam ν // st.1.Step m st.2},
        if st.1.1 = s then TensorProductAlgebra.mk Q lam (StendhalAlgebra.up Q lam st.2) else 0) =
      TensorProductAlgebra.mk Q lam (StendhalAlgebra.up Q lam h) := by
  rw [Finset.sum_eq_single_of_mem ⟨(s, t), h⟩ (Finset.mem_univ _)]
  · exact if_pos rfl
  · rintro ⟨⟨a, b⟩, hab⟩ - hne
    refine if_neg fun ha : a = s => hne ?_
    subst ha
    exact Subtype.ext (Prod.ext rfl (StendhalTriple.Step.unique hab h))

open Classical in
/-- Of the steps to one arrangement only one is downward. -/
theorem downSum_eq {I : Type*} {k : Type*} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
    {n : ℕ} (lam : Fin n → I → ℕ) {ν : Multiset I} [Fintype (StendhalTriple lam ν)] {m : Fin n}
    {s t : StendhalTriple lam ν} (h : s.Step m t) :
    (∑ st : {st : StendhalTriple lam ν × StendhalTriple lam ν // st.1.Step m st.2},
        if st.1.2 = t then TensorProductAlgebra.mk Q lam (StendhalAlgebra.down Q lam st.2) else 0) =
      TensorProductAlgebra.mk Q lam (StendhalAlgebra.down Q lam h) := by
  rw [Finset.sum_eq_single_of_mem ⟨(s, t), h⟩ (Finset.mem_univ _)]
  · exact if_pos rfl
  · rintro ⟨⟨a, b⟩, hab⟩ - hne
    refine if_neg fun hb : b = t => hne ?_
    subst hb
    exact Subtype.ext (Prod.ext (StendhalTriple.Step.unique_left hab h) rfl)

open Classical in
/-- The crossing at a place on one arrangement. -/
theorem crossAt_mul_idem {I : Type*} {k : Type*} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
    {n : ℕ} (lam : Fin n → I → ℕ) {ν : Multiset I} [Fintype (StendhalTriple lam ν)] {b : ℕ}
    (hb : b < Multiset.card ν - 1) {s : StendhalTriple lam ν} (h : s.Adjacent ⟨b, hb⟩) :
    crossAt Q lam b * TensorProductAlgebra.idem Q lam s =
      TensorProductAlgebra.mk Q lam (StendhalAlgebra.cross Q lam ⟨b, hb⟩ s h) := by
  rw [crossAt, dif_pos hb, finsum_eq_sum_of_fintype, ← TensorProductAlgebra.mk_idem]
  refine (Finset.sum_mul _ _ _).trans ?_
  rw [Finset.sum_eq_single_of_mem ⟨s, h⟩ (Finset.mem_univ _)]
  · rw [← map_mul, StendhalAlgebra.cross_mul_idem]
  · rintro ⟨a, ha⟩ - hne
    rw [← map_mul, ← StendhalAlgebra.cross_mul_idem Q lam ⟨b, hb⟩ a ha, mul_assoc,
      StendhalAlgebra.idem_mul_idem_of_ne Q lam (fun e => hne (Subtype.ext e)), mul_zero, map_zero]

/-- Three red strands of weight one, the cap at the last two. -/
abbrev endsThree : Fin (1 + 2) → Fin 1 → ℕ := fun _ _ => 1

/-- The content below the cap. -/
abbrev belowThree : Multiset (Fin 1) :=
  ({0} : Multiset (Fin 1)) + capContent (CartanDatum.typeA 1) [0] endsThree 1

/-- Two black strands are below the cap. -/
theorem card_belowThree : Multiset.card belowThree = 2 := by decide

/-- A place of the maximum beside the outer strand. -/
abbrev outer (p : Fin 2) : CapPlace endsThree (1 : Fin 2) ({0} : Multiset (Fin 1)) :=
  ⟨(⟨⟨fun _ => 0, rfl⟩, ⟨fun _ => 0, fun _ _ _ => le_rfl⟩⟩, p.cast rfl),
    fun m => ⟨fun _ => Fin.zero_le _, fun h => False.elim (by revert h; fin_cases m; decide)⟩⟩

/-- The arrangement with the red strands after the given numbers of black ones. -/
abbrev arr (f : Fin 3 → Fin (Multiset.card belowThree + 1)) (hf : Monotone f) :
    StendhalTriple endsThree belowThree :=
  ⟨⟨fun _ => 0, by decide⟩, ⟨f, hf⟩⟩

variable {k : Type} [Field k] (Q : Fin 1 → Fin 1 → MvPolynomial (Fin 2) k)

/-- Value. A strand that passes under the cap of weight one and back is minus itself, up to the
diagram in which the strand of the cap is outside it. -/
theorem loop_eq_neg :
    let x := outer 1
    let y := outer 0
    let t :=
      arr ![Fin.cast (by rw [card_belowThree]) (0 : Fin 3),
        Fin.cast (by rw [card_belowThree]) (2 : Fin 3),
        Fin.cast (by rw [card_belowThree]) (2 : Fin 3)] (by decide)
    let e := capIdem (CartanDatum.typeA 1) Q [0] x
    (redAt Q endsThree 1 * crossAt Q endsThree 0 * redAt Q endsThree 2 *
          capIdem (CartanDatum.typeA 1) Q [0] y) *
        (redAt Q endsThree 2 * crossAt Q endsThree 0 * redAt Q endsThree 1 * e) =
      capScalar (CartanDatum.typeA 1) Q [0] endsThree 1 0 • e -
        e * redAt Q endsThree 1 * TensorProductAlgebra.idem Q endsThree t *
          crossAt Q endsThree 0 * (redAt Q endsThree 1 * e) := by
  classical
  intro x y t e
  let r :=
    arr ![Fin.cast (by rw [card_belowThree]) (0 : Fin 3),
      Fin.cast (by rw [card_belowThree]) (0 : Fin 3),
      Fin.cast (by rw [card_belowThree]) (2 : Fin 3)] (by decide)
  let u :=
    arr ![Fin.cast (by rw [card_belowThree]) (0 : Fin 3),
      Fin.cast (by rw [card_belowThree]) (1 : Fin 3),
      Fin.cast (by rw [card_belowThree]) (2 : Fin 3)] (by decide)
  let v :=
    arr ![Fin.cast (by rw [card_belowThree]) (0 : Fin 3),
      Fin.cast (by rw [card_belowThree]) (0 : Fin 3),
      Fin.cast (by rw [card_belowThree]) (1 : Fin 3)] (by decide)
  let z :=
    arr ![Fin.cast (by rw [card_belowThree]) (0 : Fin 3),
      Fin.cast (by rw [card_belowThree]) (0 : Fin 3),
      Fin.cast (by rw [card_belowThree]) (0 : Fin 3)] (by decide)
  have := Fintype.ofFinite (StendhalTriple endsThree belowThree)
  have hru : r.Step 1 u := ⟨rfl, rfl, by decide⟩
  have hut : u.Step 1 t := ⟨rfl, rfl, by decide⟩
  have hvr : v.Step 2 r := ⟨rfl, rfl, by decide⟩
  have hzv : z.Step 2 v := ⟨rfl, rfl, by decide⟩
  have hb : 0 < Multiset.card belowThree - 1 := by rw [card_belowThree]; decide
  let a : Fin (Multiset.card belowThree - 1) := ⟨0, hb⟩
  have hr : r.Adjacent a := fun m => by
    fin_cases m <;> first | exact (by decide : (0 : ℕ) ≠ 1) | exact (by decide : (2 : ℕ) ≠ 1)
  have ht : t.Adjacent a := fun m => by
    fin_cases m <;> first | exact (by decide : (0 : ℕ) ≠ 1) | exact (by decide : (2 : ℕ) ≠ 1)
  have hz : z.Adjacent a := fun m => by
    fin_cases m <;> exact (by decide : (0 : ℕ) ≠ 1)
  have hswap : ∀ s : StendhalTriple endsThree belowThree, s.swap a = s := fun s =>
    StendhalTriple.swap_eq_self (Subsingleton.elim _ _)
  have hcap : ∀ (p : Fin 2) (w' : StendhalTriple endsThree belowThree),
      (∀ m, (w'.kappa m : ℕ) = ![0, (p : ℕ), (p : ℕ) + 1] m) →
      capIdem (CartanDatum.typeA 1) Q [0] (outer p) = TensorProductAlgebra.idem Q endsThree w' := by
    intro p w' hw
    let s₀ : StendhalTriple (capPair endsThree (1 : Fin 2))
        (capContent (CartanDatum.typeA 1) [0] endsThree 1) :=
      ⟨⟨fun _ => 0, by decide⟩, ⟨![0, Fin.last _], Fin.monotone_iff_le_succ.2 fun a => by
        obtain rfl := Subsingleton.elim a 0; exact Fin.zero_le _⟩⟩
    rw [capIdem, finsum_eq_single _ ⟨s₀, rfl, rfl⟩]
    · refine congrArg _ (StendhalTriple.ext (Subtype.ext (funext fun _ => Subsingleton.elim _ _))
        (OrderHom.ext _ _ (funext fun m => Fin.ext ((?_ : _ = _).trans (hw m).symm))))
      fin_cases p <;> fin_cases m <;> decide
    · rintro ⟨s, h0, h1⟩ hne
      refine absurd
        (Subtype.ext (StendhalTriple.ext (Subtype.ext (funext fun _ => Subsingleton.elim _ _))
        (OrderHom.ext _ _ (funext fun m => Fin.ext ?_)))) hne
      fin_cases m
      · exact h0
      · exact h1
  have he : e = TensorProductAlgebra.idem Q endsThree u :=
    hcap 1 u fun m => by fin_cases m <;> rfl
  have hey : capIdem (CartanDatum.typeA 1) Q [0] y = TensorProductAlgebra.idem Q endsThree v :=
    hcap 0 v fun m => by fin_cases m <;> rfl
  have hlast : ∀ s : StendhalTriple endsThree belowThree, (s.kappa 2 : ℕ) = 2 →
      ∀ s', ¬ s.Step 2 s' := fun s hs s' h => by
      have := h.2.1; have := (s'.kappa 2).isLt; have := card_belowThree; omega
  have hsum0 : ∀ {m : Fin 3} {s : StendhalTriple endsThree belowThree}, (∀ s', ¬ s.Step m s') →
      (∑ st : {st : StendhalTriple endsThree belowThree × StendhalTriple endsThree belowThree //
        st.1.Step m st.2}, if st.1.1 = s then
          TensorProductAlgebra.mk Q endsThree (StendhalAlgebra.up Q endsThree st.2) else 0) = 0 :=
    fun h => Finset.sum_eq_zero fun st _ => if_neg fun e' : st.1.1 = _ =>
      h st.1.2 (by rw [← e']; exact st.2)
  have hsum1 : ∀ {m : Fin 3} {s : StendhalTriple endsThree belowThree},
      (∀ s', ¬ StendhalTriple.Step s' m s) →
      (∑ st : {st : StendhalTriple endsThree belowThree × StendhalTriple endsThree belowThree //
        st.1.Step m st.2}, if st.1.2 = s then
          TensorProductAlgebra.mk Q endsThree (StendhalAlgebra.down Q endsThree st.2) else 0) = 0 :=
    fun h => Finset.sum_eq_zero fun st _ => if_neg fun e' : st.1.2 = _ =>
      h st.1.1 (by rw [← e']; exact st.2)
  have hr1 : ∀ s', ¬ StendhalTriple.Step s' 1 r := fun s' h => by
    have := h.2.1; have h0 : (r.kappa 1 : ℕ) = 0 := rfl; omega
  have hr2 := hlast r rfl
  have ht2 := hlast t rfl
  have ht2' : ∀ s', ¬ StendhalTriple.Step s' 2 t := fun s' h => by
    have h1 := h.2.1
    have h2 := s'.kappa.monotone (show (1 : Fin 3) ≤ 2 by decide)
    rw [← h.2.2 1 (by decide)] at h2
    have h3 : (t.kappa 1 : ℕ) = 2 := rfl
    have h4 : (t.kappa 2 : ℕ) = 2 := rfl
    omega
  have ht1 : ∀ s', ¬ StendhalTriple.Step t 1 s' := fun s' h => by
    have h1 := h.2.1; have := (s'.kappa 1).isLt; have := card_belowThree
    have h3 : (t.kappa 1 : ℕ) = 2 := rfl
    omega
  have hz1 : ∀ s', ¬ StendhalTriple.Step z 1 s' := fun s' h => by
    have h1 := h.2.1
    have h2 := s'.kappa.monotone (show (1 : Fin 3) ≤ 2 by decide)
    rw [h.2.2 2 (by decide)] at h2
    have h3 : (z.kappa 1 : ℕ) = 0 := rfl
    have h4 : (z.kappa 2 : ℕ) = 0 := rfl
    omega
  have hz1' : ∀ s', ¬ StendhalTriple.Step s' 1 z := fun s' h => by
    have := h.2.1; have h0 : (z.kappa 1 : ℕ) = 0 := rfl; omega
  let E : StendhalTriple endsThree belowThree → TensorProductAlgebra Q endsThree belowThree :=
    fun s => TensorProductAlgebra.idem Q endsThree s
  have A1u : redAt Q endsThree 1 * E u = TensorProductAlgebra.mk Q _ (StendhalAlgebra.up Q _ hut) +
      TensorProductAlgebra.mk Q _ (StendhalAlgebra.down Q _ hru) := by
    rw [redAt_mul_idem, upSum_eq Q _ hut, downSum_eq Q _ hru]
  have A2t : redAt Q endsThree 2 * E t = 0 := by
    rw [redAt_mul_idem, hsum0 ht2, hsum1 ht2', add_zero]
  have A2r : redAt Q endsThree 2 * E r =
      TensorProductAlgebra.mk Q _ (StendhalAlgebra.down Q _ hvr) := by
    rw [redAt_mul_idem, hsum0 hr2, downSum_eq Q _ hvr, zero_add]
  have A2v : redAt Q endsThree 2 * E v = TensorProductAlgebra.mk Q _ (StendhalAlgebra.up Q _ hvr) +
      TensorProductAlgebra.mk Q _ (StendhalAlgebra.down Q _ hzv) := by
    rw [redAt_mul_idem, upSum_eq Q _ hvr, downSum_eq Q _ hzv]
  have A1z : redAt Q endsThree 1 * E z = 0 := by
    rw [redAt_mul_idem, hsum0 hz1, hsum1 hz1', add_zero]
  have A1r : redAt Q endsThree 1 * E r =
      TensorProductAlgebra.mk Q _ (StendhalAlgebra.up Q _ hru) := by
    rw [redAt_mul_idem, upSum_eq Q _ hru, hsum1 hr1, add_zero]
  have A1t : redAt Q endsThree 1 * E t =
      TensorProductAlgebra.mk Q _ (StendhalAlgebra.down Q _ hut) := by
    rw [redAt_mul_idem, hsum0 ht1, downSum_eq Q _ hut, zero_add]
  have top : ∀ {m : Fin 3} {p q : StendhalTriple endsThree belowThree} (h : p.Step m q),
      TensorProductAlgebra.mk Q _ (StendhalAlgebra.up Q endsThree h) =
        E q * TensorProductAlgebra.mk Q _ (StendhalAlgebra.up Q endsThree h) := fun h =>
    (congrArg (TensorProductAlgebra.mk Q _) (StendhalAlgebra.idem_mul_up Q _ h)).symm.trans
      (map_mul _ _ _)
  have bot : ∀ {m : Fin 3} {p q : StendhalTriple endsThree belowThree} (h : p.Step m q),
      TensorProductAlgebra.mk Q _ (StendhalAlgebra.down Q endsThree h) =
        E p * TensorProductAlgebra.mk Q _ (StendhalAlgebra.down Q endsThree h) := fun h =>
    (congrArg (TensorProductAlgebra.mk Q _) (StendhalAlgebra.idem_mul_down Q _ h)).symm.trans
      (map_mul _ _ _)
  have cidem : ∀ {p : StendhalTriple endsThree belowThree} (h : p.Adjacent a),
      StendhalAlgebra.idem Q endsThree p * StendhalAlgebra.cross Q endsThree a p h =
        StendhalAlgebra.cross Q endsThree a p h := fun {p} h =>
    (congrArg (fun s => StendhalAlgebra.idem Q endsThree s *
      StendhalAlgebra.cross Q endsThree a p h) (hswap p).symm).trans
        (StendhalAlgebra.idem_mul_cross Q endsThree a p h)
  have ctop : ∀ {p : StendhalTriple endsThree belowThree} (h : p.Adjacent a),
      TensorProductAlgebra.mk Q _ (StendhalAlgebra.cross Q endsThree a p h) =
        E p * TensorProductAlgebra.mk Q _ (StendhalAlgebra.cross Q endsThree a p h) := fun h =>
    (congrArg (TensorProductAlgebra.mk Q _) (cidem h)).symm.trans (map_mul _ _ _)
  have hL : redAt Q endsThree 2 * crossAt Q endsThree 0 * redAt Q endsThree 1 * e =
      TensorProductAlgebra.mk Q _ (StendhalAlgebra.down Q _ hvr * StendhalAlgebra.cross Q _ a r hr *
        StendhalAlgebra.down Q _ hru) := by
    rw [he, mul_assoc _ (redAt Q endsThree 1), A1u, top hut, bot hru, mul_add]
    simp only [mul_assoc]
    rw [← mul_assoc (crossAt Q endsThree 0) (E t), crossAt_mul_idem Q _ hb ht,
      ← mul_assoc (crossAt Q endsThree 0) (E r), crossAt_mul_idem Q _ hb hr, ctop ht, ctop hr]
    simp only [← mul_assoc]
    rw [A2t, A2r, zero_mul, zero_mul, zero_add]
    simp only [← map_mul]
  have hR : redAt Q endsThree 1 * crossAt Q endsThree 0 * redAt Q endsThree 2 *
        capIdem (CartanDatum.typeA 1) Q [0] y =
      TensorProductAlgebra.mk Q _ (StendhalAlgebra.up Q _ hru * StendhalAlgebra.cross Q _ a r hr *
        StendhalAlgebra.up Q _ hvr) := by
    rw [hey, mul_assoc _ (redAt Q endsThree 2), A2v, top hvr, bot hzv, mul_add]
    simp only [mul_assoc]
    rw [← mul_assoc (crossAt Q endsThree 0) (E r), crossAt_mul_idem Q _ hb hr,
      ← mul_assoc (crossAt Q endsThree 0) (E z), crossAt_mul_idem Q _ hb hz, ctop hz, ctop hr]
    simp only [← mul_assoc]
    rw [A1z, A1r, zero_mul, zero_mul, add_zero]
    simp only [← map_mul]
  have hscalar : capScalar (CartanDatum.typeA 1) Q [0] endsThree (1 : Fin 2) 0 = -1 := by
    rw [capScalar, show capContent (CartanDatum.typeA 1) [0] endsThree (1 : Fin 2) = {0} by decide]
    simp
  have hX : e * redAt Q endsThree 1 * E t * crossAt Q endsThree 0 * (redAt Q endsThree 1 * e) =
      TensorProductAlgebra.mk Q _ (StendhalAlgebra.down Q _ hut * StendhalAlgebra.cross Q _ a t ht *
        StendhalAlgebra.up Q _ hut) := by
    rw [he, mul_assoc (TensorProductAlgebra.idem Q endsThree u), A1t, ← bot hut]
    refine (congrArg (_ * ·) A1u).trans ?_
    have c1 := (congrArg (crossAt Q endsThree 0 * ·) (top hut)).trans ((mul_assoc _ _ _).symm.trans
      ((congrArg (· * _) (crossAt_mul_idem Q _ hb ht)).trans (map_mul _ _ _).symm))
    have c2 := (congrArg (crossAt Q endsThree 0 * ·) (bot hru)).trans ((mul_assoc _ _ _).symm.trans
      ((congrArg (· * _) (crossAt_mul_idem Q _ hb hr)).trans (map_mul _ _ _).symm))
    rw [mul_add, mul_assoc _ (crossAt Q endsThree 0), mul_assoc _ (crossAt Q endsThree 0), c1, c2,
      ← map_mul, ← map_mul, ← mul_assoc, ← mul_assoc]
    rw [← cidem hr, ← StendhalAlgebra.down_mul_idem Q endsThree hut]
    rw [mul_assoc _ (StendhalAlgebra.idem Q endsThree t) (StendhalAlgebra.idem Q endsThree r * _),
      ← mul_assoc (StendhalAlgebra.idem Q endsThree t) (StendhalAlgebra.idem Q endsThree r),
      StendhalAlgebra.idem_mul_idem_of_ne Q endsThree (fun e' => by
        have : (t.kappa 1 : ℕ) = r.kappa 1 := by rw [e']
        exact absurd this (by decide : (2 : ℕ) ≠ 0))]
    simp only [zero_mul, mul_zero, map_zero, add_zero]
    rfl
  rw [hR, hL, hscalar, hX, ← map_mul, he, ← TensorProductAlgebra.mk_idem]
  rw [Algebra.smul_def, map_neg, map_one, neg_one_mul, ← map_neg, ← map_sub]
  refine congrArg _ ?_
  have h1 := StendhalAlgebra.up_mul_cross_mul_down_of_eq Q endsThree a hru hut hr ht rfl
    (Subsingleton.elim _ _)
  have keyU : ∀ {p q : StendhalTriple endsThree belowThree} (h : p.Step 1 q), p = r → q = u →
      StendhalAlgebra.up Q endsThree h = StendhalAlgebra.up Q endsThree hru := by
    rintro p q h rfl rfl; rfl
  have keyD : ∀ {p q : StendhalTriple endsThree belowThree} (h : p.Step 1 q), p = u → q = t →
      StendhalAlgebra.down Q endsThree h = StendhalAlgebra.down Q endsThree hut := by
    rintro p q h rfl rfl; rfl
  rw [keyU (hru.swap a) (hswap r) (hswap u), keyD (hut.swap a) (hswap u) (hswap t)] at h1
  have keyC : ∀ (p : StendhalTriple endsThree belowThree) (h : p.Adjacent a), p = r →
      StendhalAlgebra.cross Q endsThree a p h = StendhalAlgebra.cross Q endsThree a r hr := by
    rintro p h rfl; rfl
  have h2 : StendhalAlgebra.cross Q endsThree a r hr *
      StendhalAlgebra.cross Q endsThree a r hr = 0 := by
    have := StendhalAlgebra.cross_mul_cross_of_eq Q endsThree hr (Subsingleton.elim _ _)
    rwa [keyC (r.swap a) hr (hswap r)] at this
  have h3 : StendhalAlgebra.cross Q endsThree a r hr * StendhalAlgebra.dot Q endsThree (hi a) r *
      StendhalAlgebra.cross Q endsThree a r hr = -StendhalAlgebra.cross Q endsThree a r hr := by
    have hd := StendhalAlgebra.cross_mul_dot_hi_of_eq Q endsThree hr (Subsingleton.elim _ _)
    rw [eq_sub_of_add_eq hd, sub_mul, mul_assoc, h2, mul_zero, zero_sub]
    exact congrArg Neg.neg
      ((congrArg (fun s => StendhalAlgebra.idem Q endsThree s * _) (hswap r).symm).trans
      (StendhalAlgebra.idem_mul_cross Q endsThree a r hr))
  have h4 : StendhalAlgebra.up Q endsThree hvr * StendhalAlgebra.down Q endsThree hvr =
      StendhalAlgebra.dot Q endsThree (hi a) r := by
    rw [StendhalAlgebra.up_mul_down, show hvr.strand = hi a from Fin.ext rfl]
    show _ ^ 1 * _ = _
    rw [pow_one, StendhalAlgebra.dot_mul_idem]
  calc _ = StendhalAlgebra.up Q endsThree hru * (StendhalAlgebra.cross Q endsThree a r hr *
        (StendhalAlgebra.up Q endsThree hvr * StendhalAlgebra.down Q endsThree hvr) *
        StendhalAlgebra.cross Q endsThree a r hr) * StendhalAlgebra.down Q endsThree hru := by
          simp only [mul_assoc]
    _ = _ := by
      rw [h4, h3, mul_neg, neg_mul, h1]
      show -(_ + ∑ j ∈ Finset.range 1, _ * _ ^ j * _ ^ (1 - 1 - j)) = _
      rw [Finset.sum_range_one, pow_zero, Nat.sub_self, pow_zero, mul_one, mul_one]
      abel

end Loop

section Passing

open KhovanovStudies.WebsterCapPassing renaming ends → passEnds, below → passBelow

variable {k : Type} [Field k] (Q : Fin 1 → Fin 1 → MvPolynomial (Fin 2) k) (D : ℕ)
  [Fact (IsParameterPolynomials (CartanDatum.typeA 1) Q)]

/-- Value. For the labels `2, 1, 1` with the cap on the last two and one strand besides that of
the cap, the dot on this strand does not kill the generator: the relations that move dots past
the maximum and let the strand pass under the cap hold in a module in which the dot acts by a
nonzero element. -/
theorem dot_notMem_span_passing :
    TensorProductAlgebra.mk Q (passEnds ∘ gapSkip (1 : Fin 2)) (StendhalAlgebra.dot Q _
        (⟨0, by simp⟩ : Fin (Multiset.card ({0} : Multiset (Fin 1))))
        (onePos (passEnds ∘ gapSkip (1 : Fin 2)) 0 1)) ⊗ₜ[k]
        (1 : TensorProductAlgebra Q passEnds passBelow) ∉
      Ideal.span {z | IsCapRelation (CartanDatum.typeA 1) Q D [0] (lamPlus := passEnds)
        (j := (1 : Fin 2)) (ν := {0}) z} := fun h =>
  KhovanovStudies.WebsterCapPassing.dot_tmul_one_notMem_span Q D (Submodule.span_le.2
    (fun _ hz => mem_capSpan (CartanDatum.typeA 1) Q D [0] hz) h)

/-- Value. With a strand that passes under the cap the generator is not killed. -/
theorem one_notMem_span_passing :
    (1 : TensorProductAlgebra Q (passEnds ∘ gapSkip (1 : Fin 2)) ({0} : Multiset (Fin 1)) ⊗[k]
        TensorProductAlgebra Q passEnds passBelow) ∉
      Ideal.span {z | IsCapRelation (CartanDatum.typeA 1) Q D [0] (lamPlus := passEnds)
        (j := (1 : Fin 2)) (ν := {0}) z} := fun h =>
  KhovanovStudies.WebsterCapPassing.one_notMem_span Q D (Submodule.span_le.2
    (fun _ hz => mem_capSpan (CartanDatum.typeA 1) Q D [0] hz) h)

/-- Value. In this case the bimodule is free of rank four over `T^λ`, as Webster's basis says: there
is a basis element for each of the four places of the strand outside among the three strands of the
cap. -/
theorem exists_basis_passing :
    ∃ v : Fin 4 → coevaluationBimodule (CartanDatum.typeA 1) Q D [0] passEnds (1 : Fin 2) {0},
      ∀ x, ∃! a : Fin 4 → TensorProductAlgebra Q (passEnds ∘ gapSkip (1 : Fin 2))
          ({0} : Multiset (Fin 1)),
        x = ∑ m, (a m ⊗ₜ[k] (1 : TensorProductAlgebra Q passEnds passBelow)) • v m :=
  FurtherTheory.WebsterCapBasis.exists_basis Q D

open KhovanovStudies.WebsterCapPassing.RedCrossing renaming ends → shiftedEnds, below → shiftedBelow

/-- Value. For the labels `0, 0, 1, 1` with the cap on the first two, the crossing of the strand
with the second red strand above is not killed: below the cap it is the crossing with the fourth. -/
theorem up_notMem_span_redCrossing :
    TensorProductAlgebra.mk Q (shiftedEnds ∘ gapSkip (0 : Fin 3))
        (StendhalAlgebra.upAt Q _ (0 : Fin 1) 1) ⊗ₜ[k]
        (1 : TensorProductAlgebra Q shiftedEnds shiftedBelow) ∉
      Ideal.span {z | IsCapRelation (CartanDatum.typeA 1) Q D [0] (lamPlus := shiftedEnds)
        (j := (0 : Fin 3)) (ν := {0}) z} := fun h =>
  KhovanovStudies.WebsterCapPassing.RedCrossing.up_tmul_one_notMem_span Q D (Submodule.span_le.2
    (fun _ hz => mem_capSpan (CartanDatum.typeA 1) Q D [0] hz) h)

end Passing

section StendhalValues

/-- Property. With no strand besides those of the cap `K̃` is `L_μ`, for all labels of the two ends:
a diagram below the maximum kills the generator exactly when it is zero in `L_μ`. -/
theorem insertDiagram_mem_stendhal_iff {I : Type u} [DecidableEq I] {k : Type v} [Field k]
    (C : CartanDatum I) (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) (w : List I)
    [Fact (IsParameterPolynomials C Q)] {a b : I → ℕ}
    (x : CapPlace ![a, b] (0 : Fin 1) (0 : Multiset I))
    (v : FreeAlgebra k (StendhalAlgebra.Gen (capPair ![a, b] (0 : Fin 1))
      (capContent C w ![a, b] (0 : Fin 1)))) :
    1 ⊗ₜ StendhalAlgebra.flip Q ![a, b] (Stendhal.insertDiagram x v) ∈
        Ideal.span {r | IsStendhalCapRelation C Q D w (lamPlus := ![a, b]) (j := (0 : Fin 1))
          (ν := 0) r} ↔
      boxElement C Q D w v = 0 :=
  FurtherTheory.WebsterCups.tmul_flip_insertDiagram_mem_span_iff Q C D w x v

/-- Diagrams that do not kill the generator of `K` do not kill that of `K̃`, not even together with
violated diagrams. -/
theorem notMem_stendhal_of_notMem {I : Type u} [DecidableEq I] {l : ℕ}
    {lamPlus : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)} {ν : Multiset I} {k : Type v} [Field k]
    {C : CartanDatum I} {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} {w : List I}
    [Fact (IsParameterPolynomials C Q)] {a : StendhalAlgebra Q (lamPlus ∘ gapSkip j) ν}
    {b : StendhalAlgebra Q lamPlus (ν + capContent C w lamPlus j)}
    {z : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
      TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)}
    (hz : TensorProductAlgebra.mk Q _ a ⊗ₜ[k] TensorProductAlgebra.mk Q _ b = z)
    (h : z ∉ Ideal.span {z | IsCapRelation C Q D w z}) :
    a ⊗ₜ[k] b ∉ Ideal.span {r | IsStendhalCapRelation C Q D w r} ⊔
      RingHom.ker (killViolated C Q w lamPlus j ν) := by
  subst hz
  have hle : Ideal.span {r | IsStendhalCapRelation C Q D w (lamPlus := lamPlus) (j := j)
      (ν := ν) r} ⊔ RingHom.ker (killViolated C Q w lamPlus j ν) ≤
      Ideal.comap (killViolated C Q w lamPlus j ν) (Ideal.span {z | IsCapRelation C Q D w z}) :=
    sup_le (Ideal.span_le.2 fun r hr => Submodule.subset_span ⟨r, hr, rfl⟩) fun r hr =>
      (congrArg (· ∈ Ideal.span {z | IsCapRelation C Q D w z})
        (show killViolated C Q w lamPlus j ν r = 0 from hr)).mpr (Ideal.zero_mem _)
  exact fun h' => h (hle h')

/-- Example. For `𝔰𝔩₂` and a cap of weight `1` alone, the relations of `K̃` do not kill the cap, not
even together with the violated diagrams. -/
theorem one_notMem_stendhal_sl2 :
    (1 : StendhalAlgebra paramsSL2 (endsSL2 ∘ gapSkip (0 : Fin 1)) (0 : Multiset (Fin 1)) ⊗[ℚ]
      StendhalAlgebra paramsSL2 endsSL2
        (0 + capContent (CartanDatum.typeA 1) [0] endsSL2 (0 : Fin 1))) ∉
      Ideal.span {r | IsStendhalCapRelation (CartanDatum.typeA 1) paramsSL2 2 [0]
        (lamPlus := endsSL2) (j := (0 : Fin 1)) (ν := 0) r} ⊔
      RingHom.ker (killViolated (CartanDatum.typeA 1) paramsSL2 [0] endsSL2 (0 : Fin 1) 0) :=
  notMem_stendhal_of_notMem (congrArg₂ (· ⊗ₜ[ℚ] ·) (map_one _) (map_one _)) one_notMem_span_sl2

variable {k : Type} [Field k] (P : Fin 1 → Fin 1 → MvPolynomial (Fin 2) k) (D : ℕ)
  [Fact (IsParameterPolynomials (CartanDatum.typeA 1) P)]

/-- Example. The same for weight `2`, where two strands leave the cap. -/
theorem one_notMem_stendhal_two :
    (1 : StendhalAlgebra P (endsTwo ∘ gapSkip (0 : Fin 1)) (0 : Multiset (Fin 1)) ⊗[k]
      StendhalAlgebra P endsTwo
        (0 + capContent (CartanDatum.typeA 1) [0] endsTwo (0 : Fin 1))) ∉
      Ideal.span {r | IsStendhalCapRelation (CartanDatum.typeA 1) P D [0]
        (lamPlus := endsTwo) (j := (0 : Fin 1)) (ν := 0) r} ⊔
      RingHom.ker (killViolated (CartanDatum.typeA 1) P [0] endsTwo (0 : Fin 1) 0) :=
  notMem_stendhal_of_notMem (congrArg₂ (· ⊗ₜ[k] ·) (map_one _) (map_one _))
    (one_notMem_span_two P D)

open KhovanovStudies.WebsterCapPassing renaming ends → passEnds, below → passBelow

/-- Value. For the labels `2, 1, 1` with the cap on the last two and one strand besides that of the
cap, which may pass under it, the relations of `K̃` do not kill the generator. -/
theorem one_notMem_stendhal_passing :
    (1 : StendhalAlgebra P (passEnds ∘ gapSkip (1 : Fin 2)) ({0} : Multiset (Fin 1)) ⊗[k]
        StendhalAlgebra P passEnds passBelow) ∉
      Ideal.span {r | IsStendhalCapRelation (CartanDatum.typeA 1) P D [0] (lamPlus := passEnds)
        (j := (1 : Fin 2)) (ν := {0}) r} ⊔
      RingHom.ker (killViolated (CartanDatum.typeA 1) P [0] passEnds (1 : Fin 2) {0}) :=
  notMem_stendhal_of_notMem (congrArg₂ (· ⊗ₜ[k] ·) (map_one _) (map_one _))
    (one_notMem_span_passing P D)

/-- Value. Nor does the dot on this strand kill it. -/
theorem dot_notMem_stendhal_passing :
    StendhalAlgebra.dot P (passEnds ∘ gapSkip (1 : Fin 2))
        (⟨0, by simp⟩ : Fin (Multiset.card ({0} : Multiset (Fin 1))))
        (onePos (passEnds ∘ gapSkip (1 : Fin 2)) 0 1) ⊗ₜ[k]
        (1 : StendhalAlgebra P passEnds passBelow) ∉
      Ideal.span {r | IsStendhalCapRelation (CartanDatum.typeA 1) P D [0] (lamPlus := passEnds)
        (j := (1 : Fin 2)) (ν := {0}) r} ⊔
      RingHom.ker (killViolated (CartanDatum.typeA 1) P [0] passEnds (1 : Fin 2) {0}) :=
  notMem_stendhal_of_notMem (congrArg (_ ⊗ₜ[k] ·) (map_one _)) (dot_notMem_span_passing P D)

open KhovanovStudies.WebsterCapPassing.RedCrossing renaming ends → shiftedEnds, below → shiftedBelow

/-- Value. For the labels `0, 0, 1, 1` with the cap on the first two, the crossing of the strand
with the second red strand above does not kill the generator of `K̃`: below the cap it is the
crossing with the fourth. -/
theorem up_notMem_stendhal_redCrossing :
    StendhalAlgebra.upAt P (shiftedEnds ∘ gapSkip (0 : Fin 3)) (0 : Fin 1) 1 ⊗ₜ[k]
        (1 : StendhalAlgebra P shiftedEnds shiftedBelow) ∉
      Ideal.span {r | IsStendhalCapRelation (CartanDatum.typeA 1) P D [0] (lamPlus := shiftedEnds)
        (j := (0 : Fin 3)) (ν := {0}) r} ⊔
      RingHom.ker (killViolated (CartanDatum.typeA 1) P [0] shiftedEnds (0 : Fin 3) {0}) :=
  notMem_stendhal_of_notMem (congrArg (_ ⊗ₜ[k] ·) (map_one _)) (up_notMem_span_redCrossing P D)

end StendhalValues

section ManyStrands

section Generation

variable {I : Type u} [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} {w : List I} [Fact (IsParameterPolynomials C Q)]
  {l : ℕ} {lamPlus : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)} {ν : Multiset I}

/-- Property. In `K̃` every diagram above a cap can be moved below it: the caps with straight
strands above them generate `K̃` over the diagrams at the bottom. -/
theorem exists_sub_finsum_mem_stendhal (t : StendhalAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
    StendhalAlgebra Q lamPlus (ν + capContent C w lamPlus j)) :
    ∃ z : CapPlace lamPlus j ν → StendhalAlgebra Q lamPlus (ν + capContent C w lamPlus j),
      t - ∑ᶠ x, Stendhal.capTensor C Q w 1 x (z x) ∈
        Ideal.span {r | IsStendhalCapRelation C Q D w r} :=
  FurtherTheory.Webster.exists_sub_finsum_capTensor_mem t

/-- Property. The same for `K`. -/
theorem exists_sub_finsum_mem_span (t : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
    TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)) :
    ∃ z : CapPlace lamPlus j ν → TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j),
      t - ∑ᶠ x, capTensor C Q w 1 x (z x) ∈ Ideal.span {r | IsCapRelation C Q D w r} := by
  have : Finite (CapPlace lamPlus j ν) := by unfold CapPlace; infer_instance
  obtain ⟨t, rfl⟩ := (TensorProduct.map_surjective (TensorProductAlgebra.mk_surjective Q _)
    (TensorProductAlgebra.mk_surjective Q _) : Function.Surjective
      (killViolated C Q w lamPlus j ν)) t
  obtain ⟨z, hz⟩ := exists_sub_finsum_mem_stendhal (D := D) t
  refine ⟨fun x => TensorProductAlgebra.mk Q lamPlus (z x), (congrArg (· ∈ _) ?_).mpr
    ((killViolated_mem_span_iff Q C w D _).2 (Ideal.mem_sup_left hz))⟩
  refine .trans ?_ (map_sub (killViolated C Q w lamPlus j ν) _ _).symm
  refine congrArg (_ - ·) (.trans ?_
    ((killViolated C Q w lamPlus j ν).toAddMonoidHom.map_finsum (Set.toFinite _)).symm)
  exact finsum_congr fun x => by
    refine .trans ?_ (killViolated_capTensor _ _ _).symm
    rw [map_one]

/-- Property. In every finite type the relations of `K̃` are not too strong: for all labels, any
strands beside the cap and every place of its maximum, a diagram of the strands that leave the
maximum is zero in `K̃` exactly when it is zero in `L_μ`. -/
theorem capTensor_insertDiagram_mem_stendhal_iff [Fintype I] (hw : C.IsLongestWord w)
    (hj : lamPlus j.succ = dualWeight C w (lamPlus j.castSucc)) (x : CapPlace lamPlus j ν)
    (v : FreeAlgebra k (StendhalAlgebra.Gen (capPair lamPlus j) (capContent C w lamPlus j))) :
    Stendhal.capTensor C Q w 1 x (Stendhal.insertDiagram x v) ∈
        Ideal.span {r | IsStendhalCapRelation C Q D w r} ↔ boxElement C Q D w v = 0 :=
  FurtherNotions.Webster.capTensor_insertDiagram_mem_iff hw hj x v

end Generation

variable {k : Type v} [Field k] {P : Fin 1 → Fin 1 → MvPolynomial (Fin 2) k} {D : ℕ}
  [Fact (IsParameterPolynomials (CartanDatum.typeA 1) P)] {l : ℕ}
  {lamPlus : Fin (l + 2) → Fin 1 → ℕ} {j : Fin (l + 1)} {ν : Multiset (Fin 1)}
  (hj : lamPlus j.succ = lamPlus j.castSucc) (x : CapPlace lamPlus j ν)

include hj

end ManyStrands

section Offsets

variable {I : Type} {k : Type} [Field k] (Q : I → I → MvPolynomial (Fin 2) k) (i : I)

/-- With a cap on the right of a red strand, a crossing of the right red end of the cap is placed
at the last red strand. -/
theorem insertDiagram_up_right (a b c : I → ℕ) :
    let X : StendhalTriple (![a, b, c] ∘ gapSkip (1 : Fin 2)) (0 : Multiset I) :=
      ⟨⟨fun m => absurd m.isLt (by simp), rfl⟩, ⟨fun _ => 0, fun _ _ _ => le_rfl⟩⟩
    let x : CapPlace ![a, b, c] (1 : Fin 2) (0 : Multiset I) :=
      ⟨(X, 0), fun _ => ⟨fun _ => le_rfl, fun _ => le_rfl⟩⟩
    (insertDiagram (Q := Q) x (FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inr (Sum.inl
      ⟨((1 : Fin 2), onePos (capPair ![a, b, c] 1) i 2, onePos (capPair ![a, b, c] 1) i 1),
        StendhalTriple.onePos_step (lam := capPair ![a, b, c] 1) (i := i) (by omega : 1 < 2)⟩))))) :
      TensorProductAlgebra Q ![a, b, c] ({i} : Multiset I)) =
      TensorProductAlgebra.mk Q ![a, b, c] (StendhalAlgebra.upAt Q ![a, b, c] i 2) := by
  classical
  intro X x
  have hins : ∀ p, 1 ≤ p → p ≤ 2 →
      (insertTriple x (onePos (capPair ![a, b, c] 1) i p) : StendhalTriple ![a, b, c]
        ({i} : Multiset I)) = onePos ![a, b, c] i (p + 1) := fun p h1 h2 => by
    have := KLRAlgebra.Seq.subsingleton_of_forall_eq (KLRAlgebra.forall_eq_singleton i)
    refine StendhalTriple.ext (Subsingleton.elim (α := KLRAlgebra.Seq ({i} : Multiset I)) _ _)
      (OrderHom.ext _ _ (funext fun r => Fin.ext ?_))
    show insertKappa x _ r = _
    interval_cases p <;> fin_cases r <;> rfl
  show (FreeAlgebra.lift k (insertGen x)) (FreeAlgebra.ι k _) = _
  rw [FreeAlgebra.lift_ι_apply]
  show TensorProductAlgebra.idem (ν := ({i} : Multiset I)) Q ![a, b, c]
      (insertTriple x (onePos (capPair ![a, b, c] 1) i 1)) *
    redAt (ν := ({i} : Multiset I)) Q ![a, b, c] ⟨1 + 1, by omega⟩ *
      TensorProductAlgebra.idem (ν := ({i} : Multiset I)) Q ![a, b, c]
        (insertTriple x (onePos (capPair ![a, b, c] 1) i 2)) = _
  rw [hins 1 le_rfl (by omega), hins 2 (by omega) le_rfl]
  have hs : (onePos ![a, b, c] i (2 + 1)).Step (2 : Fin 3) (onePos ![a, b, c] i 2) :=
    StendhalTriple.onePos_step (by omega : 2 < 3)
  have := Fintype.ofFinite {st : StendhalTriple ![a, b, c] ({i} : Multiset I) ×
    StendhalTriple ![a, b, c] ({i} : Multiset I) // st.1.Step (⟨1 + 1, by omega⟩ : Fin 3) st.2}
  rw [redAt, finsum_eq_sum_of_fintype]
  refine ((congrArg (· * _) (Finset.mul_sum _ _ _)).trans (Finset.sum_mul _ _ _)).trans
    ((Finset.sum_eq_single_of_mem ⟨(_, _), hs⟩ (Finset.mem_univ _) ?_).trans ?_)
  rotate_left
  · rw [mul_add, add_mul, StendhalAlgebra.upAt, dif_pos (by omega : 2 < 3)]
    simp only [TensorProductAlgebra.idem, ← map_mul]
    have hne : onePos ![a, b, c] i (2 + 1) ≠ onePos ![a, b, c] i 2 := fun e => by
      have := StendhalTriple.onePos_injective (lam := ![a, b, c]) (i := i) le_rfl (by omega) e
      omega
    show TensorProductAlgebra.mk Q ![a, b, c]
        (StendhalAlgebra.idem Q ![a, b, c] (onePos ![a, b, c] i 2) *
        StendhalAlgebra.up Q ![a, b, c] hs *
        StendhalAlgebra.idem Q ![a, b, c] (onePos ![a, b, c] i (2 + 1))) +
      TensorProductAlgebra.mk Q ![a, b, c]
        (StendhalAlgebra.idem Q ![a, b, c] (onePos ![a, b, c] i 2) *
        StendhalAlgebra.down Q ![a, b, c] hs *
        StendhalAlgebra.idem Q ![a, b, c] (onePos ![a, b, c] i (2 + 1))) =
      TensorProductAlgebra.mk Q ![a, b, c] (StendhalAlgebra.up Q ![a, b, c] hs)
    rw [StendhalAlgebra.idem_mul_up, StendhalAlgebra.up_mul_idem,
      ← StendhalAlgebra.idem_mul_down Q _ hs,
      ← mul_assoc, StendhalAlgebra.idem_mul_idem_of_ne Q _ hne.symm, zero_mul, zero_mul,
        map_zero, add_zero]
  · rintro ⟨⟨u, v⟩, huv⟩ - hne
    obtain ⟨hu, hv⟩ := StendhalTriple.Step.pos_eq huv
    exact absurd (Subtype.ext (Prod.ext
      ((StendhalTriple.eq_onePos u).trans (congrArg (onePos _ i) hu))
      ((StendhalTriple.eq_onePos v).trans (congrArg (onePos _ i) hv)))) hne

/-- With a strand on the left of the maximum, a dot on the strand of the cap is placed on the
second strand below it. -/
theorem insertDiagram_dot_right (a b c : I → ℕ) :
    let X : StendhalTriple (![a, b, c] ∘ gapSkip (1 : Fin 2)) ({i} : Multiset I) :=
      ⟨⟨fun _ => i, rfl⟩, ⟨fun _ => 0, fun _ _ _ => le_rfl⟩⟩
    let x : CapPlace ![a, b, c] (1 : Fin 2) ({i} : Multiset I) :=
      ⟨(X, Fin.last _), fun m => ⟨fun _ => Fin.le_last _, fun h => absurd h (by simp)⟩⟩
    let s := onePos (capPair ![a, b, c] 1) i 1
    insertDiagram (Q := Q) x (FreeAlgebra.ι k (Sum.inr (Sum.inl
        ((⟨0, Nat.zero_lt_one⟩ : Fin (Multiset.card ({i} : Multiset I))), s)))) =
      TensorProductAlgebra.mk Q ![a, b, c] (StendhalAlgebra.dot Q ![a, b, c]
        (⟨1, Nat.one_lt_two⟩ : Fin (Multiset.card (({i} : Multiset I) + {i})))
        (insertTriple x s)) := by
  classical
  intro X x s
  have := Fintype.ofFinite (StendhalTriple ![a, b, c] (({i} : Multiset I) + {i}))
  show (FreeAlgebra.lift k (insertGen x)) (FreeAlgebra.ι k _) = _
  rw [FreeAlgebra.lift_ι_apply]
  show dotAt Q ![a, b, c] (1 + 0) * TensorProductAlgebra.idem Q ![a, b, c] (insertTriple x s) = _
  rw [dotAt, dif_pos (show 1 + 0 < Multiset.card (({i} : Multiset I) + {i}) from Nat.one_lt_two),
    finsum_eq_sum_of_fintype]
  refine (Finset.sum_mul _ _ _).trans ((Finset.sum_eq_single (insertTriple x s) (fun t _ ht => ?_)
    (fun h => absurd (Finset.mem_univ _) h)).trans ?_)
  · rw [← StendhalAlgebra.dot_mul_idem Q _ _ t, TensorProductAlgebra.idem, ← map_mul, mul_assoc,
      StendhalAlgebra.idem_mul_idem_of_ne Q _ ht, mul_zero, map_zero]
  · rw [TensorProductAlgebra.idem, ← map_mul]
    exact congrArg _ (StendhalAlgebra.dot_mul_idem Q _ _ _)

end Offsets

section Braid

open KLRAlgebra (lo hi divDiff)

/-- Value. For `𝔰𝔩₃` the braid relation that moves a strand labelled `0` past the strand labelled
`1` of the cap of `ω₁` leaves the straight diagram times minus the scalar, the coefficient of the
dot of the moving strand. -/
theorem braid_capScalar_sl3 {k : Type} [Field k] (Q : Fin 2 → Fin 2 → MvPolynomial (Fin 2) k)
    (a b : k) (hQ : Q 0 1 = MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b *
      MvPolynomial.X 1)
    {l : ℕ} {lam : Fin l → Fin 2 → ℕ} {ν : Multiset (Fin 2)}
    {p q : Fin (Multiset.card ν - 1)} {s : StendhalTriple lam ν}
    (hp : s.Adjacent p) (hq : s.Adjacent q) (hpq : hi p = lo q)
    (h0 : s.seq (lo p) = 0) (h1 : s.seq (hi p) = 1) (h2 : s.seq (hi q) = 0) :
    StendhalAlgebra.cross Q lam p ((s.swap p).swap q) hp *
    StendhalAlgebra.cross Q lam q (s.swap p) hq * StendhalAlgebra.cross Q lam p s hp =
      StendhalAlgebra.cross Q lam q ((s.swap q).swap p) hq *
      StendhalAlgebra.cross Q lam p (s.swap q) hp * StendhalAlgebra.cross Q lam q s hq -
        capScalar (CartanDatum.typeA 2) Q [0, 1, 0] (l := 0) ![![1, 0], ![0, 1]] 0 0 •
          StendhalAlgebra.idem Q lam s := by
  rw [StendhalAlgebra.braid_of_eq Q lam hp hq hpq (h0.trans h2.symm)
    (by rw [h0, h1]; decide), h0, h1]
  have e : capContent (CartanDatum.typeA 2) [0, 1, 0] (l := 0) ![![1, 0], ![0, 1]] 0 =
      ({0, 1} : Multiset (Fin 2)) := by decide
  have hc : capScalar (CartanDatum.typeA 2) Q [0, 1, 0] (l := 0) ![![1, 0], ![0, 1]] 0 0 = -a := by
    rw [capScalar, e]
    simp [CartanDatum.typeA, CartanDatum.ofSymm, CartanMatrix.A, hQ, MvPolynomial.coeff_X,
      Finsupp.single_left_inj]
  rw [hc, Algebra.smul_def, map_neg, neg_mul, sub_neg_eq_add, ← Algebra.smul_def, hQ]
  congr 1
  unfold divDiff
  have h10 : (Finsupp.single 0 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h => by
    simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
  rw [Finset.sum_subset (s₂ := {Finsupp.single 0 1, Finsupp.single 1 1}) ?_ fun m _ hm => by
      rw [MvPolynomial.notMem_support_iff.1 hm, zero_smul]]
  · rw [Finset.sum_pair h10]
    simp [MvPolynomial.coeff_X, h10, h10.symm]
  · intro m hm
    rw [MvPolynomial.mem_support_iff] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra hne
    push Not at hne
    exact hm (by simp [MvPolynomial.coeff_X, hne.1.symm, hne.2.symm])

end Braid

section Formula

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) {w : List I} {l : ℕ} {lamPlus : Fin (l + 2) → I → ℕ}
  {j : Fin (l + 1)}

/-- Property. For a reduced word of the longest element and the coefficients `g` with
`μ - w₀ μ = ∑ g_m α_m` the scalar of a strand `i` is `(-1) ^ g_i ∏ t_im ^ g_m`, over `m ≠ i`. -/
theorem capScalar_eq_prod (hw : C.IsLongestWord w) {g : I → ℕ}
    (hg : C.toWeight (fun m => (g m : ℤ)) = (fun m => (lamPlus j.castSucc m : ℤ)) -
      C.weightWord w fun m => (lamPlus j.castSucc m : ℤ)) (i : I) :
    capScalar C Q w lamPlus j i = (-1) ^ g i *
      ∏ m ∈ Finset.univ.erase i,
        (Q i m).coeff (Finsupp.single 0 (-C.cartan i m).toNat) ^ g m := by
  have hC := CartanDatum.IsLongestWord.isFiniteType C hw
  have hcount : ∀ m, (capContent C w lamPlus j).count m = g m := fun m => by
    have e : C.toWeight (fun i => ((capContent C w lamPlus j).count i : ℤ)) =
        C.toWeight fun i => (g i : ℤ) := by
      rw [hg, capContent, content_eq_divContent, toWeight_count_divContent,
        weightWord_eq_of_isLongestWord C hw (CartanDatum.IsLongestWord.reverse C hw)]
      exact sum_extremalSequence C hC (lamPlus j.castSucc) [] w hw.1
    exact_mod_cast congrFun (hC.toWeight_injective e) m
  rw [capScalar, Finset.prod_multiset_map_count,
    Finset.prod_subset (Finset.subset_univ _) fun m _ hm => by
      rw [Multiset.count_eq_zero.2 fun h => hm (Multiset.mem_toFinset.2 h), pow_zero],
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), if_pos rfl, hcount]
  exact congrArg _ (Finset.prod_congr rfl fun m hm => by
    rw [if_neg (Finset.ne_of_mem_erase hm), hcount])

end Formula

section LongestWords

variable {J : Type*} [Fintype J] [DecidableEq J] {C₀ : CartanDatum J} {k : Type*} [Field k]
  (Q₀ : J → J → MvPolynomial (Fin 2) k)

/-- Property. The strands that leave a cap and its scalar are the same for all reduced words of
the longest element. -/
theorem capScalar_eq_of_isLongestWord {w₀ w₁ : List J} (hw : C₀.IsLongestWord w₀)
    (hw' : C₀.IsLongestWord w₁) {l : ℕ} (lamPlus : Fin (l + 2) → J → ℕ) (j : Fin (l + 1))
    (i : J) :
    capContent C₀ w₀ lamPlus j = capContent C₀ w₁ lamPlus j ∧
      capScalar C₀ Q₀ w₀ lamPlus j i = capScalar C₀ Q₀ w₁ lamPlus j i := by
  have h : capContent C₀ w₀ lamPlus j = capContent C₀ w₁ lamPlus j :=
    content_eq_of_isLongestWord C₀ hw hw' _
  exact ⟨h, by rw [capScalar, capScalar, h]⟩

/-- Property. **The bimodule of a coevaluation does not depend on the reduced word** of the longest
element, for any type, any labels and any block: the bimodules of two such words are isomorphic.
Their blocks are the same, as the strands that leave the cap are. -/
theorem coevaluationBimodule_iso_of_isLongestWord {D l : ℕ} {P : J → J → MvPolynomial (Fin 2) k}
    [Fact (IsParameterPolynomials C₀ P)] {lamPlus : Fin (l + 2) → J → ℕ} {j : Fin (l + 1)}
    {w₀ w₁ : List J} (hw : C₀.IsLongestWord w₀) (hw' : C₀.IsLongestWord w₁) (ν : Multiset J) :
    ∃ h : GradedModuleCatB (capGrading C₀ P D w₀ lamPlus j ν) =
        GradedModuleCatB (capGrading C₀ P D w₁ lamPlus j ν),
      Nonempty (cast h (coevaluationBimodule C₀ P D w₀ lamPlus j ν) ≅
        coevaluationBimodule C₀ P D w₁ lamPlus j ν) := by
  let _ (g : Multiset J) : GradedAlgebra (sumGrading (grading C₀ P D (lamPlus ∘ gapSkip j) ν)
      (grading C₀ P D lamPlus (ν + g))) :=
    Submodule.tensorGrading.instGradedAlgebra (k := k) (grading C₀ P D (lamPlus ∘ gapSkip j) ν)
      (grading C₀ P D lamPlus (ν + g))
  let R : ℕ → KhovanovStudies.WebsterCupWord.RelationData P lamPlus j → Prop := fun σ S =>
    ∃ h : GradedModuleCatB (capGrading C₀ P D w₀ lamPlus j ν) =
        GradedModuleCatB (sumGrading (grading C₀ P D (lamPlus ∘ gapSkip j) ν)
          (grading C₀ P D lamPlus (ν + S.1))),
      Nonempty (cast h (coevaluationBimodule C₀ P D w₀ lamPlus j ν) ≅
        KhovanovStudies.WebsterCupWord.quotientBimodule C₀ P D S (-(D * σ : ℤ)) ν)
  have h : R (boxShift C₀ w₁ (lamPlus j.castSucc))
      (KhovanovStudies.WebsterCupWord.relationData C₀ P D lamPlus j w₀) := by
    rw [← FloerLinks.Webster.boxShift_eq_of_isLongestWord C₀ hw hw']
    exact ⟨rfl, ⟨CategoryTheory.Iso.refl _⟩⟩
  exact (FurtherTheory.Webster.relationData_iff hw hw' fun g S S' hS ⟨h, ⟨e⟩⟩ =>
    ⟨h, (hS _ ν).map e.trans⟩).1 h

/-- Property. For a fundamental colour of `𝔰𝔩₃` on the left end of a cap the two reduced words of
the longest element give one bimodule, in every block. -/
theorem coevaluationBimodule_heq_word_sl3 {D l : ℕ} {P : Fin 2 → Fin 2 → MvPolynomial (Fin 2) k}
    [Fact (IsParameterPolynomials (CartanDatum.typeA 2) P)] {lamPlus : Fin (l + 2) → Fin 2 → ℕ}
    {j : Fin (l + 1)} {w₀ w₁ : List (Fin 2)}
    (hmu : lamPlus j.castSucc = ![1, 0] ∨ lamPlus j.castSucc = ![0, 1])
    (hw : (CartanDatum.typeA 2).IsLongestWord w₀) (hw' : (CartanDatum.typeA 2).IsLongestWord w₁)
    (ν : Multiset (Fin 2)) :
    capContent (CartanDatum.typeA 2) w₀ lamPlus j = capContent (CartanDatum.typeA 2) w₁ lamPlus j ∧
      HEq (coevaluationBimodule (CartanDatum.typeA 2) P D w₀ lamPlus j ν)
        (coevaluationBimodule (CartanDatum.typeA 2) P D w₁ lamPlus j ν) :=
  KhovanovStudies.WebsterCupWord.coevaluationBimodule_heq_sl3 hmu hw hw' ν

end LongestWords

section Descent

variable {I : Type u} {k : Type v} [Field k] {Q : I → I → MvPolynomial (Fin 2) k} {l : ℕ}
  {lamPlus : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)} {ν g : Multiset I}

/-- Property. Placed below any maximum, with the arrangements outside straight, the diagrams of
`T^{(μ, μ*)}` satisfy all the local relations: there is a non-unital homomorphism out of
`T̃^{(μ, μ*)}` that agrees with the placed diagrams times the idempotent of these arrangements. -/
theorem insertDiagram_respects (x : CapPlace lamPlus j ν) :
    ∃ Φ : StendhalAlgebra Q (capPair lamPlus j) g →ₙₐ[k] TensorProductAlgebra Q lamPlus (ν + g),
      ∀ v, Φ (StendhalAlgebra.mk Q _ v) = insertDiagram x v *
        ∑ᶠ s : StendhalTriple (capPair lamPlus j) g,
          TensorProductAlgebra.idem Q lamPlus (insertTriple x s) :=
  FloerLinks.Webster.InsertDescent.exists_hom_insertDiagram Q x

variable [Fintype I] [DecidableEq I] {C : CartanDatum I} {w : List I}

omit [Fintype I] [DecidableEq I] in
/-- Property. Below a cap a placed combination of diagrams only depends on its class modulo the
local relations, so the relations of the box are relations on elements of `T̃^{(μ, μ*)}`. -/
theorem capTensor_insertDiagram_eq (x : CapPlace lamPlus j ν)
    (a : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν)
    (v v' : FreeAlgebra k (StendhalAlgebra.Gen (capPair lamPlus j) (capContent C w lamPlus j)))
    (h : StendhalAlgebra.mk Q _ v = StendhalAlgebra.mk Q _ v') :
    capTensor C Q w a x (insertDiagram x v) = capTensor C Q w a x (insertDiagram x v') :=
  FloerLinks.Webster.InsertDescent.capTensor_insertDiagram_congr Q x C w a v v' h

omit [Fintype I] [DecidableEq I] in
/-- Property. A violated arrangement below a cap, or above it, gives zero: the relations of the
cap are read where violated diagrams vanish. -/
theorem capTensor_violated (x : CapPlace lamPlus j ν)
    (a : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν)
    (z : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j))
    (s : StendhalTriple lamPlus (ν + capContent C w lamPlus j)) (hs : s.IsViolated) :
    capTensor C Q w a x (TensorProductAlgebra.idem Q lamPlus s * z) = 0 ∧
      (x.triple.IsViolated → capTensor C Q w a x z = 0) := by
  refine ⟨?_, fun hx => ?_⟩
  · rw [capTensor, TensorProductAlgebra.idem_eq_zero_of_isViolated Q lamPlus hs, zero_mul,
      mul_zero, map_zero, TensorProduct.tmul_zero]
  · rw [capTensor, TensorProductAlgebra.idem_eq_zero_of_isViolated Q _ hx, mul_zero,
      TensorProduct.zero_tmul]

/-- Property. With symmetric coefficients `t` the scalar is the printed one, the sign of `g_i`
times the product of the `t_mi ^ g_m` over the labels `m ≠ i`. -/
theorem capScalar_eq_printed_of_symm (i : I)
    (hsymm : ∀ m, m ≠ i → (Q i m).coeff (Finsupp.single 0 (-C.cartan i m).toNat) =
      (Q m i).coeff (Finsupp.single 0 (-C.cartan m i).toNat)) :
    capScalar C Q w lamPlus j i = (-1) ^ (capContent C w lamPlus j).count i *
      ∏ m ∈ Finset.univ.erase i, (Q m i).coeff (Finsupp.single 0 (-C.cartan m i).toNat) ^
        (capContent C w lamPlus j).count m := by
  classical
  rw [capScalar, Finset.prod_multiset_map_count,
    Finset.prod_subset (Finset.subset_univ _) fun m _ hm => by
      rw [Multiset.count_eq_zero.2 (by simpa using hm), pow_zero],
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), if_pos rfl]
  refine congrArg _ (Finset.prod_congr rfl fun m hm => ?_)
  rw [if_neg (Finset.ne_of_mem_erase hm), hsymm m (Finset.ne_of_mem_erase hm)]

omit [Fintype I] [DecidableEq I] in
/-- Property. The degree of the generator is the same for all reduced words of the longest
element. -/
theorem boxShift_eq_longestWord {w' : List I} (hw : C.IsLongestWord w) (hw' : C.IsLongestWord w')
    (mu : I → ℕ) : boxShift C w mu = boxShift C w' mu :=
  FloerLinks.Webster.boxShift_eq_of_isLongestWord C hw hw' mu

/-- Property. With the parameters `u + b v` of `𝔰𝔩₃`, for which `t 0 1 = 1` and `t 1 0 = b`, and
`b ≠ 0, 1`: they are parameters, the braid relation of the strands `0 1 0` holds with the scalar of
the cap, and, as we formalise it, it fails in Lean with the printed one, which, as we read it, has `t 1 0` in place of `t 0 1`. -/
theorem braid_printed_scalar_fails {k : Type} [Field k] (b : k) (h0 : b ≠ 0) (h1 : b ≠ 1)
    (lam : Fin 1 → Fin 2 → ℕ) :
    let P := KhovanovStudies.WebsterCapScalar.asymmetricDatum b
    IsParameterPolynomials (CartanDatum.typeA 2) P ∧
    (P 0 1).coeff (Finsupp.single 0 1) = 1 ∧ (P 1 0).coeff (Finsupp.single 0 1) = b ∧
    ∃ (p q : Fin (Multiset.card KLRAlgebra.edgeNu - 1))
      (s : StendhalTriple lam KLRAlgebra.edgeNu) (hp : s.Adjacent p) (hq : s.Adjacent q),
      let left := StendhalAlgebra.cross P lam p ((s.swap p).swap q) hp *
        StendhalAlgebra.cross P lam q (s.swap p) hq * StendhalAlgebra.cross P lam p s hp
      let right := StendhalAlgebra.cross P lam q ((s.swap q).swap p) hq *
        StendhalAlgebra.cross P lam p (s.swap q) hp * StendhalAlgebra.cross P lam q s hq
      left = right - capScalar (CartanDatum.typeA 2) P [0, 1, 0] (l := 0) ![![1, 0], ![0, 1]] 0 0 •
          StendhalAlgebra.idem P lam s ∧
        left ≠ right - (-b) • StendhalAlgebra.idem P lam s := by
  obtain ⟨p, q, s, hp, hq, hpq, e0, e1, e2⟩ := KhovanovStudies.WebsterCapScalar.exists_triple lam
  obtain ⟨ht, ht'⟩ := KhovanovStudies.WebsterCapScalar.coeff_asymmetricDatum b
  have h := KhovanovStudies.WebsterCapScalar.braid_ne_printed b h1 lam hp hq hpq e0 e1 e2
  exact ⟨KhovanovStudies.WebsterCapScalar.isParameterPolynomials b h0, ht, ht', p, q, s, hp, hq, h.1,
    fun e => h.2 (e.trans (congrArg (fun c => _ - -c • StendhalAlgebra.idem _ lam s) ht'.symm))⟩

end Descent

end FoamCat.WebsterCoevaluationSanity

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
