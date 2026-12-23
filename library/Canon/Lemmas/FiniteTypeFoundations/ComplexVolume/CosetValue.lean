/-
The class of the cosets of a principally decorated tetrahedron.
-/
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.RogersValue
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.SymCoset
import Canon.Lemmas.Ptolemy.TupleTarget

/-!
# The class of four cosets of quadratic forms

For four signed vectors with the principal decoration the coordinates of their cosets are the
squares of the areas and twice the products of three areas, so the regulator of the class of the
cosets is four times the Rogers dilogarithm up to the corrections of the faces.

## Main results

* `FiniteTypeFoundations.cosetDet_symCoset`: the coordinates.
* `FiniteTypeFoundations.regulatorHom_cosetClass_symCoset`: the regulator of the class.
* `FiniteTypeFoundations.quadGeneric_symCoset`: the cosets are in general position.
-/

noncomputable section

open Complex CrossRatioCocycle DecoratedSimplex Ptolemy Finset RogersSheets Matrix
open scoped Real MatrixGroups

namespace FiniteTypeFoundations

/-- The first two columns of the action of a matrix on quadratic forms. -/
theorem colSeq_symPowerRep_three (g : SL(2, ℂ)) :
    colSeq ((symPowerRep 3 g : SL(3, ℂ)) : Matrix (Fin 3) (Fin 3) ℂ) 0 =
        ![g 0 0 ^ 2, 2 * g 0 0 * g 1 0, g 1 0 ^ 2] ∧
      colSeq ((symPowerRep 3 g : SL(3, ℂ)) : Matrix (Fin 3) (Fin 3) ℂ) 1 =
        ![g 0 0 * g 0 1, g 0 0 * g 1 1 + g 0 1 * g 1 0, g 1 0 * g 1 1] := by
  constructor <;> funext r <;> rw [colSeq_apply _ (by norm_num), coe_symPowerRep_three] <;>
    fin_cases r <;> rfl

/-- Two columns of one matrix and the first of another. -/
theorem seqDet_pair (g h : SL(2, ℂ)) (U : ℕ → Fin 3 → ℂ)
    (e₀ : U 0 = ![g 0 0 ^ 2, 2 * g 0 0 * g 1 0, g 1 0 ^ 2])
    (e₁ : U 1 = ![g 0 0 * g 0 1, g 0 0 * g 1 1 + g 0 1 * g 1 0, g 1 0 * g 1 1])
    (e₂ : U 2 = ![h 0 0 ^ 2, 2 * h 0 0 * h 1 0, h 1 0 ^ 2]) :
    seqDet U = area (g 0 0, g 1 0) (h 0 0, h 1 0) ^ 2 := by
  have hd := g.2
  rw [det_fin_two] at hd
  simp [seqDet, det_fin_three, e₀, e₁, e₂, area]
  linear_combination (g 0 0 * h 1 0 - g 1 0 * h 0 0) ^ 2 * hd

/-- The first column of one matrix and two of another. -/
theorem seqDet_pair' (g h : SL(2, ℂ)) (U : ℕ → Fin 3 → ℂ)
    (e₀ : U 0 = ![g 0 0 ^ 2, 2 * g 0 0 * g 1 0, g 1 0 ^ 2])
    (e₁ : U 1 = ![h 0 0 ^ 2, 2 * h 0 0 * h 1 0, h 1 0 ^ 2])
    (e₂ : U 2 = ![h 0 0 * h 0 1, h 0 0 * h 1 1 + h 0 1 * h 1 0, h 1 0 * h 1 1]) :
    seqDet U = area (g 0 0, g 1 0) (h 0 0, h 1 0) ^ 2 := by
  have hd := h.2
  rw [det_fin_two] at hd
  simp [seqDet, det_fin_three, e₀, e₁, e₂, area]
  linear_combination (g 0 0 * h 1 0 - g 1 0 * h 0 0) ^ 2 * hd

/-- Three first columns. -/
theorem seqDet_triple (g h u : SL(2, ℂ)) (U : ℕ → Fin 3 → ℂ)
    (e₀ : U 0 = ![g 0 0 ^ 2, 2 * g 0 0 * g 1 0, g 1 0 ^ 2])
    (e₁ : U 1 = ![h 0 0 ^ 2, 2 * h 0 0 * h 1 0, h 1 0 ^ 2])
    (e₂ : U 2 = ![u 0 0 ^ 2, 2 * u 0 0 * u 1 0, u 1 0 ^ 2]) :
    seqDet U = 2 * (area (g 0 0, g 1 0) (h 0 0, h 1 0) * area (g 0 0, g 1 0) (u 0 0, u 1 0) *
      area (h 0 0, h 1 0) (u 0 0, u 1 0)) := by
  simp [seqDet, det_fin_three, e₀, e₁, e₂, area]
  ring

/-- The exponential of the logarithm at an exponent of three. -/
def subValue (σ : Simplex 4) (x a b : Fin 4) : ℂ :=
  if x = a then area (σ.vertex x).rep (σ.vertex b).rep ^ 2
  else if x = b then area (σ.vertex a).rep (σ.vertex x).rep ^ 2
  else if x < a then tripleArea σ x a b
  else if x < b then tripleArea σ a x b else tripleArea σ a b x

/-- **The coordinates of the cosets** of four signed vectors. -/
theorem cosetDet_symCoset (σ : Simplex 4) (m a b : Fin 4) (hab : a < b) :
    cosetDet (fun i => symCoset (σ.vertex i)) (Pi.single m 1 + Pi.single a 1 + Pi.single b 1) =
      subValue σ m a b := by
  choose g hg₀ hg₁ using fun i => exists_firstColumn (σ.vertex i).rep_ne_zero
  have hA : ∀ i, ((symPowerRep 3 (g i) : SL(3, ℂ)) : Coset 3) = symCoset (σ.vertex i) := fun i => by
    have hne : ((g i) 0 0, (g i) 1 0) ≠ 0 := by rw [hg₀, hg₁]; exact (σ.vertex i).rep_ne_zero
    rw [← symCoset_mk (g i) hne]
    conv_rhs => rw [← (σ.vertex i).mk_rep]
    congr 2
    exact Prod.ext (hg₀ i) (hg₁ i)
  have hrep : ∀ i, (σ.vertex i).rep = ((g i) 0 0, (g i) 1 0) := fun i =>
    Prod.ext (hg₀ i).symm (hg₁ i).symm
  rw [← cosetDet_eq (A := fun i => symPowerRep 3 (g i)) (fun i _ => hA i)
    (by simp [Finset.sum_add_distrib])]
  have h0 := fun i => (colSeq_symPowerRep_three (g i)).1
  have h1 := fun i => (colSeq_symPowerRep_three (g i)).2
  simp only [blockDet, subValue, tripleArea, hrep]
  fin_cases m <;> fin_cases a <;> fin_cases b <;> simp at hab <;> simp <;>
    first
      | (refine seqDet_pair _ _ _ ?_ ?_ ?_ <;> simp [blockCol, h0, h1]; done)
      | (refine seqDet_pair' _ _ _ ?_ ?_ ?_ <;> simp [blockCol, h0, h1])
      | (refine seqDet_triple _ _ _ _ ?_ ?_ ?_ <;> simp [blockCol, h0])

/-- The areas of different vertices make the cosets generic. -/
theorem subValue_ne_zero (σ : Simplex 4) (m a b : Fin 4) (hab : a < b) :
    subValue σ m a b ≠ 0 := by
  unfold subValue
  split_ifs with h₁ h₂
  · exact pow_ne_zero 2 (σ.area_ne_zero (h₁ ▸ hab.ne))
  · exact pow_ne_zero 2 (σ.area_ne_zero (h₂ ▸ hab.ne))
  all_goals
    refine tripleArea_ne_zero σ ?_ ?_ ?_ <;>
      first | exact hab.ne | exact h₁ | exact Ne.symm h₁ | exact h₂ | exact Ne.symm h₂

/-- The principal decoration of the cosets has the logarithms of the coordinates. -/
theorem log_subValue (v : Fin 4 → SignedVec) (h : ∀ i j, i ≠ j → areaSq (v i) (v j) ≠ 0)
    (m a b : Fin 4) (hab : a < b) :
    log (subValue (Simplex.ofVertices v h) m a b) = subEdge (Simplex.ofVertices v h) m a b := by
  set σ := Simplex.ofVertices v h
  have hlen : ∀ i j : Fin 4, i ≠ j → 2 * σ.len i j = log (areaSq (v i) (v j)) := fun i j hij => by
    simp only [σ, Simplex.ofVertices, if_neg hij]
    ring
  simp only [subValue, subEdge]
  split_ifs with h₁ h₂
  · exact (hlen m b (h₁ ▸ hab.ne)).symm
  · rw [σ.len_comm m a]
    exact (hlen a m (h₂ ▸ hab.ne)).symm
  all_goals rfl

/-- **The regulator of the class of the cosets** is four times the Rogers dilogarithm up to the
corrections of the faces. -/
theorem regulatorHom_cosetClass_symCoset (v : Fin 4 → SignedVec)
    (h : ∀ i j, i ≠ j → areaSq (v i) (v j) ≠ 0) :
    ExtendedBloch.regulatorHom (cosetClass fun i => symCoset (v i)) =
      fourRogers (Simplex.ofVertices v h) +
        ∑ a : Fin 4, (-1 : ℤ) ^ (a : ℕ) • faceTerm ((Simplex.ofVertices v h).face a) := by
  classical
  rw [← sum_regulatorHom_subEdge, cosetClass, map_sum]
  refine (Finset.sum_bij (fun m _ => Pi.single m 1) (fun m _ => ?_) (fun m _ m' _ e => ?_)
    (fun α hα => ?_) fun m _ => ?_).symm
  · simp [Finset.Nat.mem_antidiagonalTuple]
  · by_contra hne
    have := congrFun e m
    simp [Pi.single_eq_of_ne hne] at this
  · have hs : ∑ i, α i = 1 := Finset.Nat.mem_antidiagonalTuple.1 hα
    rw [Fin.sum_univ_four] at hs
    obtain ⟨m, hm⟩ : ∃ m, α m = 1 := by
      by_contra hc
      push Not at hc
      have := hc 0; have := hc 1; have := hc 2; have := hc 3
      omega
    refine ⟨m, Finset.mem_univ _, funext fun j => ?_⟩
    fin_cases m <;> fin_cases j <;> simp at * <;> omega
  · have hL : ∀ a b : Fin 4, a < b →
        pairValue (fun t => Complex.log (cosetDet (fun i => symCoset (v i)) t)) (Pi.single m 1) a b =
          subEdge (Simplex.ofVertices v h) m a b := fun a b hab => by
      rw [← log_subValue v h m a b hab, ← cosetDet_symCoset _ m a b hab]
      rfl
    refine congrArg (fun w => ExtendedBloch.regulatorHom (flatClass w)) ?_
    simp only [pointFlattening, pairFlattening, id_eq]
    rw [hL 0 3 (by decide), hL 1 2 (by decide), hL 0 2 (by decide), hL 1 3 (by decide),
      hL 0 1 (by decide), hL 2 3 (by decide)]

/-- The cosets of vectors with nonzero areas are in general position. -/
theorem quadGeneric_symCoset (v : Fin 4 → SignedVec)
    (h : ∀ i j, i ≠ j → areaSq (v i) (v j) ≠ 0) : QuadGeneric fun i => symCoset (v i) := by
  intro t ht
  have hcases : (∃ m a b, a < b ∧ t = Pi.single m 1 + Pi.single a 1 + Pi.single b 1) ∨
      ∃ m, t = Pi.single m 3 := by
    rw [Fin.sum_univ_four] at ht
    have key : ∀ a b c d : ℕ, a + b + c + d = 3 →
        (![a, b, c, d] : Fin 4 → ℕ) ∈ Finset.Nat.antidiagonalTuple 4 3 := fun a b c d e => by
      simp [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_four, e]
    have hall : ∀ t ∈ Finset.Nat.antidiagonalTuple 4 3, (∃ m a b : Fin 4, a < b ∧
        t = Pi.single m 1 + Pi.single a 1 + Pi.single b 1) ∨ ∃ m : Fin 4, t = Pi.single m 3 := by
      decide
    have e : (![t 0, t 1, t 2, t 3] : Fin 4 → ℕ) = t := funext fun j => by fin_cases j <;> rfl
    exact e ▸ hall _ (key _ _ _ _ ht)
  rcases hcases with ⟨m, a, b, hab, rfl⟩ | ⟨m, rfl⟩
  · exact (cosetDet_symCoset (Simplex.ofVertices v h) m a b hab).trans_ne
      (subValue_ne_zero _ m a b hab)
  · refine (cosetDet_ne_zero_iff _ (by simp)).2 (top_le_iff.1 ?_)
    refine le_trans (le_of_eq ?_) (le_iSup _ m)
    rw [Pi.single_eq_same, cosetFlag_self]

end FiniteTypeFoundations

end
