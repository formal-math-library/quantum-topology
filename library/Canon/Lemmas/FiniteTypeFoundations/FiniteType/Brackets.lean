/-
Brackets of a cobordism with pairs, and the linking matrix of a class.
-/
import Canon.FiniteTypeFoundations.BottomTopTangle.LinkingMatrix
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.Universality

/-!
# Brackets

The alternating sum of the composites of a cobordism with `k` juxtaposed pairs, as an element of
the span of a Y-equivalence class, and the linking matrix of a Lagrangian class, through which
the brackets are compared.

## Main definitions

* `FiniteTypeFoundations.pairBracket`: the bracket.
* `FiniteTypeFoundations.LagrangianClass.HasLinking`: the linking matrix of a class.
* `FiniteTypeFoundations.incidenceMatrix`: a matrix with entries one at given places.
-/

noncomputable section

namespace FiniteTypeFoundations

variable {g f : ℕ}

/-- The matrix `L` is the linking matrix of the class `c`. -/
def LagrangianClass.HasLinking (c : LagrangianClass g f)
    (L : Matrix (ArcIndex g f) (ArcIndex g f) ℤ) : Prop :=
  ∃ M : Cobordism g f, Quot.mk _ M = c.1 ∧ M.IsLinkingMatrix L

/-- A cobordism equivalent to a presented one is presented by the same tangle. -/
theorem BottomTopTangle.Presents.of_equivalent {T : BottomTopTangle g f} {M N : Cobordism g f}
    (h : T.Presents M) (e : M.Equivalent N) : T.Presents N := by
  obtain ⟨F, hF, -⟩ := e
  obtain ⟨j, hj, hrange, hside, hbot, htube, htop, hloop⟩ := h
  have hG : ∀ p, F.symm (N.param p) = M.param p := fun p =>
    (F.symm_apply_eq).mpr (hF p).symm
  refine ⟨j.comp (F.symm : C(N.carrier, M.carrier)), hj.comp F.symm.isEmbedding, ?_,
    fun p => ?_, fun q q' hq => ?_, fun i t θ q hq => ?_, ?_, fun i => ?_⟩
  · rw [← hrange]
    exact (F.symm.surjective.range_comp j)
  · exact (congrArg j (hG _)).trans (hside p)
  · exact (congrArg j (hG _)).trans (hbot q q' hq)
  · exact (congrArg j (hG _)).trans (htube i t θ q hq)
  · rw [← htop]
    exact congrArg Set.range (funext fun x => congrArg j (hG _))
  · simp only [ContinuousMap.comp_apply, ContinuousMap.coe_coe, Cobordism.top, hG]
    exact hloop i

/-- A class has at most one linking matrix. -/
theorem LagrangianClass.HasLinking.unique {c : LagrangianClass g f}
    {L L' : Matrix (ArcIndex g f) (ArcIndex g f) ℤ} (h : c.HasLinking L) (h' : c.HasLinking L') :
    L = L' := by
  obtain ⟨M, hM, hL⟩ := h
  obtain ⟨M', hM', hL'⟩ := h'
  obtain ⟨T, hT, hTM, hTL⟩ := hL
  exact Cobordism.IsLinkingMatrix.unique
    ⟨T, hT, hTM.of_equivalent (Cobordism.equivalent_of_mk_eq (hM.trans hM'.symm)), hTL⟩ hL'

/-- The matrix with entry `1` at the places listed and `0` elsewhere. -/
def incidenceMatrix (m n : ℕ) (l : List (ℕ × ℕ)) : Matrix (Fin m) (Fin n) ℤ :=
  Matrix.of fun i j => if ((i : ℕ), (j : ℕ)) ∈ l then 1 else 0

variable (E Y : LagrangianClass 3 0)

open Classical in
/-- The alternating sum of the composites of `R` with `k` juxtaposed pairs, or `0` if one of
them leaves the Y-equivalence class. -/
def pairBracket (M₀ : LagrangianClass g f) {k : ℕ} (R : LagrangianClass g (f + 3 * k)) :
    yGraphClass M₀ →₀ ℚ :=
  if h : ∀ p, LagrangianClass.comp R (idTensorPair E Y f k p) ∈ yGraphClass M₀ then
    ∑ p, ((-1 : ℚ) ^ p.card) • Finsupp.single ⟨_, h p⟩ 1
  else 0

/-- The bracket, when all composites are in the class. -/
theorem pairBracket_eq (M₀ : LagrangianClass g f) {k : ℕ} (R : LagrangianClass g (f + 3 * k))
    (W : Finset (Fin k) → yGraphClass M₀)
    (hW : ∀ p, (W p).1 = LagrangianClass.comp R (idTensorPair E Y f k p)) :
    pairBracket E Y M₀ R = ∑ p, ((-1 : ℚ) ^ p.card) • Finsupp.single (W p) 1 := by
  have h : ∀ p, LagrangianClass.comp R (idTensorPair E Y f k p) ∈ yGraphClass M₀ := fun p =>
    hW p ▸ (W p).2
  rw [pairBracket, dif_pos h]
  exact Finset.sum_congr rfl fun p _ =>
    congrArg (fun c => ((-1 : ℚ) ^ p.card) • Finsupp.single c 1) (Subtype.ext (hW p).symm)

/-- Every element of the spanning set of a step of the Y-filtration is a bracket. -/
theorem SurgeriesFactor.exists_pairBracket_eq {E Y : LagrangianClass 3 0}
    (hfac : SurgeriesFactor E Y)
    {M₀ : LagrangianClass g f} {k : ℕ} {x : yGraphClass M₀ →₀ ℚ}
    (hx : x ∈ surgeryBrackets M₀ k) :
    ∃ R : LagrangianClass g (f + 3 * k),
      (∀ p, LagrangianClass.comp R (idTensorPair E Y f k p) ∈ yGraphClass M₀) ∧
        pairBracket E Y M₀ R = x := by
  obtain ⟨R, W, hW, rfl⟩ := hfac M₀ k x hx
  exact ⟨R, fun p => hW p ▸ (W p).2, pairBracket_eq E Y M₀ R W hW⟩

end FiniteTypeFoundations

end
