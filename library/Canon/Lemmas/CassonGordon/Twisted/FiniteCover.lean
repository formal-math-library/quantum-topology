/-
Cochains twisted by a character and the cover of a cocycle in a finite group.
-/
import Canon.Lemmas.AlgebraicTopology.CochainCup
import Canon.Lemmas.CassonGordon.Twisted.Lifts
import Mathlib.Algebra.Group.AddChar
import Mathlib.Analysis.Complex.Basic

/-!
# Cochains twisted by a character of a finite group

Let `a` be a cocycle with values in a finite group `G`, `χ` a character of `G` and `p : E → X`
with `b` a cover of `a`.  The cochains of `X` twisted by `χ ∘ a` become cochains of `E` by the
weight `χ ∘ b`, and the sums over the lifts with the inverse weights go back; both commute with
the differentials.  The twisted intersection number of two cochains on a chain is the cup product
upstairs on the sum of the lifts of the chain.

## Main definitions

* `Knot.CassonGordon.coverCochain`, `Knot.CassonGordon.IsCocycleCover.lowerCochain`.
* `Knot.CassonGordon.IsCocycleCover.liftChain`: the sum of the lifts of a chain.
* `Knot.CassonGordon.twistedCupValue`: the twisted intersection number of complex cochains.

## Main results

* `Knot.CassonGordon.IsCocycleCover.linearCombination_cup_liftChain`: the cup product upstairs.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex
open scoped ComplexConjugate

noncomputable section

namespace Knot.CassonGordon

/-- The complex conjugate of a character value is the value at the opposite element. -/
theorem conj_addChar {G : Type} [AddCommGroup G] [Finite G] (χ : AddChar G ℂ) (g : G) :
    conj (χ g) = χ (-g) := by
  have := Fintype.ofFinite G
  have h : ‖χ g‖ = 1 := by
    refine Complex.norm_eq_one_of_pow_eq_one (n := Fintype.card G) ?_ Fintype.card_ne_zero
    rw [← AddChar.map_nsmul_eq_pow, card_nsmul_eq_zero, AddChar.map_zero_eq_one]
  rw [← Complex.inv_eq_conj h, ← eq_inv_of_mul_eq_one_left]
  rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]

variable {X E : Type} [TopologicalSpace X] [TopologicalSpace E] {G : Type} [AddCommGroup G]
  {a : singularCochain X G 1} {p : C(E, X)} {b : E → G}

/-- The multipliers of a cocycle under a character. -/
abbrev charMultiplier (χ : AddChar G ℂ) (a : singularCochain X G 1) : singularCochain X ℂ 1 :=
  fun e => χ (a e)

/-- The cochain of the cover with the weight `χ ∘ b` at the vertex `0`. -/
def coverCochain (χ : AddChar G ℂ) (p : C(E, X)) (b : E → G) (n : ℕ) :
    singularCochain X ℂ n →ₗ[ℂ] singularCochain E ℂ n where
  toFun φ τ := χ (b (toMap τ (stdSimplex.vertex 0))) * φ (singularSimplexMap n p τ)
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _

/-- The weighted cochain of a lift. -/
theorem IsCocycleCover.coverCochain_liftSimplex (hp : IsCocycleCover a p b) (χ : AddChar G ℂ)
    {n : ℕ} (φ : singularCochain X ℂ n) (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (g : G) :
    coverCochain χ p b n φ (hp.liftSimplex σ g) = χ g * φ σ := by
  obtain ⟨h1, h2⟩ := hp.liftSimplex_spec σ g
  show χ (b _) * φ _ = _
  rw [h1, h2]

variable [Fintype G]

/-- The sum of a cochain of the cover over the lifts, with the inverse weights. -/
def IsCocycleCover.lowerCochain (hp : IsCocycleCover a p b) (χ : AddChar G ℂ) (n : ℕ) :
    singularCochain E ℂ n →ₗ[ℂ] singularCochain X ℂ n where
  toFun Φ σ := ∑ g, χ (-g) * Φ (hp.liftSimplex σ g)
  map_add' Φ Ψ := funext fun σ => by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c Φ := funext fun σ => by simp [Finset.mul_sum, mul_left_comm]

/-- The value of a lowered cochain. -/
theorem IsCocycleCover.lowerCochain_apply (hp : IsCocycleCover a p b) (χ : AddChar G ℂ) {n : ℕ}
    (Φ : singularCochain E ℂ n) (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    hp.lowerCochain χ n Φ σ = ∑ g, χ (-g) * Φ (hp.liftSimplex σ g) :=
  rfl

/-- Lowering a weighted cochain multiplies it by the order of the group. -/
theorem IsCocycleCover.lowerCochain_coverCochain (hp : IsCocycleCover a p b) (χ : AddChar G ℂ)
    {n : ℕ} (φ : singularCochain X ℂ n) :
    hp.lowerCochain χ n (coverCochain χ p b n φ) = (Fintype.card G : ℂ) • φ := by
  funext σ
  simp only [hp.lowerCochain_apply, hp.coverCochain_liftSimplex, ← mul_assoc,
    ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one, one_mul,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Pi.smul_apply, smul_eq_mul]

omit [Fintype G] in
/-- The weighting commutes with the differentials. -/
theorem IsCocycleCover.singularCoboundary_coverCochain (hp : IsCocycleCover a p b)
    (χ : AddChar G ℂ) (n : ℕ) (φ : singularCochain X ℂ n) :
    singularCoboundary ℂ E ℂ n (coverCochain χ p b n φ) =
      coverCochain χ p b (n + 1) (twistedDifferential (charMultiplier χ a) n φ) := by
  funext τ
  rw [singularCoboundary_apply_eq_sum, Fin.sum_univ_succ]
  simp only [coverCochain, LinearMap.coe_mk, AddHom.coe_mk, twistedDifferential, mul_add,
    Finset.mul_sum, ← δ_singularSimplexMap, Fin.val_zero, pow_zero, one_smul]
  congr 1
  · rw [← mul_assoc, ← AddChar.map_add_eq_mul]
    have he := hp.edge (firstEdge τ)
    rw [firstEdge, map_eq_reindex, toMap_reindex_vertex, toMap_reindex_vertex] at he
    congr 2
    rw [δ_eq_reindex, toMap_reindex_vertex]
    refine Eq.trans ?_ (he.symm.trans (congrArg (b _ + ·) (congrArg a ?_)))
    · rfl
    · rfl
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [δ_eq_reindex i.succ τ, toMap_reindex_vertex,
      Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero i), mul_smul_comm]

/-- Lowering commutes with the differentials. -/
theorem IsCocycleCover.lowerCochain_singularCoboundary (hp : IsCocycleCover a p b)
    (χ : AddChar G ℂ) (n : ℕ) (Φ : singularCochain E ℂ n) :
    hp.lowerCochain χ (n + 1) (singularCoboundary ℂ E ℂ n Φ) =
      twistedDifferential (charMultiplier χ a) n (hp.lowerCochain χ n Φ) := by
  funext σ
  simp only [hp.lowerCochain_apply, twistedDifferential, LinearMap.coe_mk, AddHom.coe_mk,
    singularCoboundary_apply_eq_sum, Fin.sum_univ_succ (n := n + 1), (hp.δ_liftSimplex σ _).1,
    (hp.δ_liftSimplex σ _).2, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.smul_sum,
    Fin.val_zero, pow_zero, one_smul]
  congr 1
  · refine Fintype.sum_equiv (Equiv.addRight (a (firstEdge σ))) _ _ fun g => ?_
    rw [Equiv.coe_addRight, ← mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2
    rw [neg_add_rev, ← add_assoc, add_neg_cancel, zero_add]
  · rw [Finset.sum_comm]
    simp only [mul_smul_comm]

/-- The sum of the lifts of a chain. -/
def IsCocycleCover.liftChain (hp : IsCocycleCover a p b) (n : ℕ) :
    singularChain X n →ₗ[ℤ] singularChain E n :=
  Finsupp.linearCombination ℤ fun σ => ∑ g, Finsupp.single (hp.liftSimplex σ g) 1

/-- The lifts of a multiple of a simplex. -/
theorem IsCocycleCover.liftChain_single (hp : IsCocycleCover a p b) {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (j : ℤ) :
    hp.liftChain n (Finsupp.single σ j) =
      j • ∑ g, Finsupp.single (hp.liftSimplex σ g) (1 : ℤ) :=
  Finsupp.linearCombination_single ℤ j σ

/-- The sum of the lifts commutes with the boundaries. -/
theorem IsCocycleCover.singularChainBoundary_liftChain (hp : IsCocycleCover a p b) (n : ℕ)
    (c : singularChain X (n + 1)) :
    singularChainBoundary E (n + 1) (hp.liftChain (n + 1) c) =
      hp.liftChain n (singularChainBoundary X (n + 1) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg, map_add]
  | single σ j =>
    simp only [hp.liftChain_single, singularChainBoundary_single_succ, map_zsmul, map_sum,
      Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases i using Fin.cases with
    | zero =>
      refine Fintype.sum_equiv (Equiv.addRight (a (firstEdge σ))) _ _ fun g => ?_
      rw [(hp.δ_liftSimplex σ g).1]
      simp
    | succ k =>
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [(hp.δ_liftSimplex σ g).2 k]
      simp [mul_comm]

/-- The twisted intersection number of two complex cochains on a chain. -/
def twistedCupValue (u : singularCochain X ℂ 1) (z : singularChain X 4)
    (φ ψ : singularCochain X ℂ 2) : ℂ :=
  Finsupp.linearCombination ℤ (fun σ =>
    φ ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace 2 4).op σ) *
      conj (u ((TopCat.toSSet.obj (TopCat.of X)).δ 1
          ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace 2 4).op σ)) *
        ψ ((TopCat.toSSet.obj (TopCat.of X)).map (backFace 2 4).op σ))) z

/-- The cup product upstairs of a weighted cochain with a real one, on the sum of the lifts, is
the twisted intersection number with the lowered real cochain. -/
theorem IsCocycleCover.linearCombination_cup_liftChain (hp : IsCocycleCover a p b)
    (χ : AddChar G ℂ) (φ : singularCochain X ℂ 2) {Ψ : singularCochain E ℂ 2}
    (hΨ : ∀ τ, conj (Ψ τ) = Ψ τ) (z : singularChain X 4) :
    Finsupp.linearCombination ℤ
        (cochainCupAux (LinearMap.mul ℂ ℂ) 2 2 4 (coverCochain χ p b 2 φ) Ψ) (hp.liftChain 4 z) =
      twistedCupValue (charMultiplier χ a) z φ (hp.lowerCochain χ 2 Ψ) := by
  induction z using Finsupp.induction_linear with
  | zero => simp [twistedCupValue]
  | add f g hf hg =>
    simp only [twistedCupValue] at hf hg ⊢
    rw [map_add, map_add, map_add, hf, hg]
  | single σ j =>
    simp only [twistedCupValue, hp.liftChain_single, map_zsmul, map_sum,
      Finsupp.linearCombination_single, one_smul, cochainCupAux_apply, LinearMap.mul_apply']
    congr 1
    rw [hp.lowerCochain_apply, map_mul, map_sum, Finset.mul_sum, Finset.mul_sum]
    set e := (TopCat.toSSet.obj (TopCat.of X)).δ 1
      ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace 2 4).op σ) with he
    refine Fintype.sum_equiv (Equiv.addRight (a e)) _ _ fun g => ?_
    obtain ⟨h1, h2⟩ := hp.liftSimplex_spec σ g
    set τ := hp.liftSimplex σ g
    have hf : (TopCat.toSSet.obj (TopCat.of E)).map (frontFace 2 4).op τ =
        hp.liftSimplex ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace 2 4).op σ) g :=
      (hp.lift 2 _ g).choose_spec.2 _ ⟨by rw [← h1]; rfl, by
        rw [map_eq_reindex, toMap_reindex_vertex]
        exact h2⟩
    have hb : (TopCat.toSSet.obj (TopCat.of E)).map (backFace 2 4).op τ =
        hp.liftSimplex ((TopCat.toSSet.obj (TopCat.of X)).map (backFace 2 4).op σ) (g + a e) :=
      (hp.lift 2 _ _).choose_spec.2 _ ⟨by rw [← h1]; rfl, by
        have hedge := hp.edge (reindex ![0, 2] τ)
        rw [toMap_reindex_vertex, toMap_reindex_vertex] at hedge
        rw [map_eq_reindex, toMap_reindex_vertex, ← h2]
        refine hedge.symm.trans (congrArg (b _ + ·) (congrArg a ?_))
        rw [he, δ_eq_reindex, map_eq_reindex, reindex_reindex, ← h1]
        have hv : ((frontFace 2 4).toOrderHom : Fin 3 → Fin 5) ∘ (1 : Fin 3).succAbove = ![0, 2] := by
          funext i
          fin_cases i <;> rfl
        rw [hv]
        rfl⟩
    rw [hf, hb, hp.coverCochain_liftSimplex, Equiv.coe_addRight, map_mul, conj_addChar,
      conj_addChar, hΨ, neg_neg, ← mul_assoc (χ (-a e)), ← AddChar.map_add_eq_mul,
      show -a e + (g + a e) = g by abel]
    ring

end Knot.CassonGordon
