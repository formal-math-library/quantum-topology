import Canon.RingTheory.FormalGroup.UniversalStrictIsomorphism
import Canon.Lemmas.ComplementaryLemmas.FormalGroup.MvBaseChange

/-!
# The image of a formal group law under an invertible tuple

For a formal group law `F` of dimension `m` and an `m`-tuple `ξ(X) ≡ X` modulo degree `2` over the
same ring, `G(X, Y) = ξ(F(ξ⁻¹(X), ξ⁻¹(Y)))` is a formal group law, and `ξ` is a strict isomorphism
from `F` to `G`. This gives the target of `MvFormalGroup.hazewinkelXi`.
-/

noncomputable section

open Finset MvPowerSeries

namespace ComplementaryLemmas.FunctionalEquation

open FormalAModule MvFormalGroup

variable {R : Type*} [CommRing R] {m : ℕ} {τ : Type*}

/-- Substitution into `P(a, b)`. -/
theorem subst_subst₂ {σ : Type*} (P : Fin m → MvPowerSeries (Fin 2 × Fin m) R)
    {a b : Fin m → MvPowerSeries τ R} (ha : ∀ j, constantCoeff (a j) = 0)
    (hb : ∀ j, constantCoeff (b j) = 0) {c : τ → MvPowerSeries σ R} (hc : HasSubst c) (i : Fin m) :
    (subst₂ P a b i).subst c = subst₂ P (fun j ↦ (a j).subst c) (fun j ↦ (b j).subst c) i := by
  rw [subst₂, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (constantCoeff_pair ha hb)) hc,
    subst₂]
  congr 1
  funext ⟨k, j⟩
  fin_cases k <;> rfl

/-- Associativity of a formal group law for tuples of series. -/
theorem law_assoc (F : MvFormalGroup R m) {a b c : Fin m → MvPowerSeries τ R}
    (ha : ∀ j, constantCoeff (a j) = 0) (hb : ∀ j, constantCoeff (b j) = 0)
    (hc : ∀ j, constantCoeff (c j) = 0) :
    subst₂ F.toFun (subst₂ F.toFun a b) c = subst₂ F.toFun a (subst₂ F.toFun b c) := by
  have hF := constantCoeff_law F
  have hX (k : Fin 3) (j : Fin m) :
      constantCoeff (X (k, j) : MvPowerSeries (Fin 3 × Fin m) R) = 0 := constantCoeff_X _
  have hs : HasSubst fun p : Fin 3 × Fin m ↦ ![a, b, c] p.1 p.2 := by
    refine hasSubst_of_constantCoeff_zero ?_
    rintro ⟨k, j⟩
    fin_cases k
    exacts [ha j, hb j, hc j]
  funext i
  have h := congrArg (subst fun p : Fin 3 × Fin m ↦ ![a, b, c] p.1 p.2) (congrFun F.assoc i)
  rw [subst_subst₂ _ (constantCoeff_subst₂ hF (hX 0) (hX 1)) (hX 2) hs,
    subst_subst₂ _ (hX 0) (constantCoeff_subst₂ hF (hX 1) (hX 2)) hs] at h
  simp only [subst_subst₂ _ (hX _) (hX _) hs, subst_X hs] at h
  exact h

variable {ξ : Fin m → MvPowerSeries (Fin m) R}

/-- `ξ⁻¹(ξ(y)) = y`. -/
theorem compInv_subst_subst (hξ : ∀ j, ModEqDegree 2 (ξ j) (X j)) {y : Fin m → MvPowerSeries τ R}
    (hy : ∀ j, constantCoeff (y j) = 0) (j : Fin m) :
    (compInv ξ j).subst (fun i ↦ (ξ i).subst y) = y j := by
  have hs := hasSubst_of_constantCoeff_zero hy
  have h := subst_comp_subst_apply
    (hasSubst_of_constantCoeff_zero (constantCoeff_of_modEqDegree hξ)) hs (compInv ξ j)
  rw [compInv_subst hξ, subst_X hs] at h
  exact h.symm

/-- For a formal group law `F` and an invertible tuple `ξ` there is a formal group law `G` with
`G(ξ(X), ξ(Y)) = ξ(F(X, Y))`. -/
theorem exists_conjugateLaw (F : MvFormalGroup R m) (hξ : ∀ j, ModEqDegree 2 (ξ j) (X j)) :
    ∃ G : MvFormalGroup R m, ∀ i,
      subst₂ G.toFun
          (fun j ↦ (ξ j).subst fun k ↦ (X (0, k) : MvPowerSeries (Fin 2 × Fin m) R))
          (fun j ↦ (ξ j).subst fun k ↦ (X (1, k) : MvPowerSeries (Fin 2 × Fin m) R)) i =
        (ξ i).subst F.toFun := by
  have hF := constantCoeff_law F
  have hξ0 := constantCoeff_of_modEqDegree hξ
  have hη := modEqDegree_two_compInv hξ
  have hX {τ : Type} (s : Fin m → τ) (j : Fin m) :
      constantCoeff (X (s j) : MvPowerSeries τ R) = 0 := constantCoeff_X _
  -- the inverse of `ξ` at a tuple
  let η {τ : Type} (y : Fin m → MvPowerSeries τ R) (j : Fin m) := (compInv ξ j).subst y
  have hη0 {τ : Type} {y : Fin m → MvPowerSeries τ R} (hy : ∀ j, constantCoeff (y j) = 0)
      (j : Fin m) : constantCoeff (η y j) = 0 := constantCoeff_compInv_subst hξ hy j
  let P (i : Fin m) : MvPowerSeries (Fin 2 × Fin m) R := (ξ i).subst
    (subst₂ F.toFun (η fun k ↦ X (0, k)) (η fun k ↦ X (1, k)))
  have hP {τ : Type} {a b : Fin m → MvPowerSeries τ R} (ha : ∀ j, constantCoeff (a j) = 0)
      (hb : ∀ j, constantCoeff (b j) = 0) (i : Fin m) :
      subst₂ P a b i = (ξ i).subst (subst₂ F.toFun (η a) (η b)) := by
    have hs := hasSubst_of_constantCoeff_zero (constantCoeff_pair ha hb)
    rw [subst₂, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero
      (constantCoeff_subst₂ hF (hη0 (hX _)) (hη0 (hX _)))) hs]
    congr 1
    funext j
    rw [subst_subst₂ _ (hη0 (hX _)) (hη0 (hX _)) hs]
    simp only [η, subst_comp_subst_apply (hasSubst_X_comp _) hs, subst_X hs]
    rfl
  have hξy {τ : Type} {y : Fin m → MvPowerSeries τ R} (hy : ∀ j, constantCoeff (y j) = 0)
      (j : Fin m) : constantCoeff ((ξ j).subst y) = 0 :=
    constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hy) hy (hξ0 j)
  have hηξ {τ : Type} {y : Fin m → MvPowerSeries τ R} (hy : ∀ j, constantCoeff (y j) = 0) :
      (η fun i ↦ (ξ i).subst y) = y := funext (compInv_subst_subst hξ hy)
  refine ⟨{ toFun := P, truncTotal_two := fun i ↦ ?_, assoc := ?_ }, fun i ↦ ?_⟩
  · have h1 : ModEqDegree 2 (P i) (X (0, i) + X (1, i)) := by
      refine modEqDegree_trans (modEqDegree_two_subst (hξ i)
        (constantCoeff_subst₂ hF (hη0 (hX _)) (hη0 (hX _)))) ?_
      have h2 : ModEqDegree 2 (F.toFun i) (X (0, i) + X (1, i)) := fun e he ↦ by
        have h := congrArg (MvPolynomial.coeff e) (F.truncTotal_two i)
        rwa [coeff_truncTotal _ he, coeff_truncTotal _ he] at h
      have hp := constantCoeff_pair (hη0 (hX fun k ↦ ((0 : Fin 2), k)))
        (hη0 (hX fun k ↦ ((1 : Fin 2), k)))
      refine modEqDegree_trans (modEqDegree_subst_left h2 hp) ?_
      have hs := hasSubst_of_constantCoeff_zero hp
      rw [subst_add hs, subst_X hs, subst_X hs]
      intro e he
      rw [map_add, map_add]
      exact congrArg₂ (· + ·) (modEqDegree_two_subst (hη i) (hX _) e he)
        (modEqDegree_two_subst (hη i) (hX _) e he)
    ext e
    rw [coeff_truncTotal_eq_ite, coeff_truncTotal_eq_ite]
    split_ifs with he
    · exact h1 e he
    · rfl
  · funext i
    have h2 {a b : Fin m → MvPowerSeries (Fin 3 × Fin m) R} (ha : ∀ j, constantCoeff (a j) = 0)
        (hb : ∀ j, constantCoeff (b j) = 0) :
        η (subst₂ P a b) = subst₂ F.toFun (η a) (η b) := by
      rw [show subst₂ P a b = _ from funext (hP ha hb)]
      exact hηξ (constantCoeff_subst₂ hF (hη0 ha) (hη0 hb))
    have h3 {a b : Fin m → MvPowerSeries (Fin 3 × Fin m) R} (ha : ∀ j, constantCoeff (a j) = 0)
        (hb : ∀ j, constantCoeff (b j) = 0) (j : Fin m) : constantCoeff (subst₂ P a b j) = 0 := by
      rw [hP ha hb]
      exact hξy (constantCoeff_subst₂ hF (hη0 ha) (hη0 hb)) j
    rw [hP (h3 (hX _) (hX _)) (hX _), hP (hX _) (h3 (hX _) (hX _)), h2 (hX _) (hX _),
      h2 (hX _) (hX _), law_assoc F (hη0 (hX _)) (hη0 (hX _)) (hη0 (hX _))]
  · rw [hP (hξy (hX _)) (hξy (hX _)), hηξ (hX _), hηξ (hX _), subst₂_X]

/-- A formal group law `G` is determined by `G(ξ(X), ξ(Y))`. -/
theorem eq_of_subst₂_eq (hξ : ∀ j, ModEqDegree 2 (ξ j) (X j)) {G G' : MvFormalGroup R m}
    (h : ∀ i, subst₂ G.toFun
          (fun j ↦ (ξ j).subst fun k ↦ (X (0, k) : MvPowerSeries (Fin 2 × Fin m) R))
          (fun j ↦ (ξ j).subst fun k ↦ (X (1, k) : MvPowerSeries (Fin 2 × Fin m) R)) i =
        subst₂ G'.toFun
          (fun j ↦ (ξ j).subst fun k ↦ (X (0, k) : MvPowerSeries (Fin 2 × Fin m) R))
          (fun j ↦ (ξ j).subst fun k ↦ (X (1, k) : MvPowerSeries (Fin 2 × Fin m) R)) i) :
    G = G' := by
  have hX (c : Fin 2) (j : Fin m) :
      constantCoeff (X (c, j) : MvPowerSeries (Fin 2 × Fin m) R) = 0 := constantCoeff_X _
  have hξX (c : Fin 2) (j : Fin m) : constantCoeff
      ((ξ j).subst fun k ↦ (X (c, k) : MvPowerSeries (Fin 2 × Fin m) R)) = 0 :=
    constantCoeff_subst_eq_zero (hasSubst_X_comp c) (hX c) (constantCoeff_of_modEqDegree hξ j)
  let η (c : Fin 2) (j : Fin m) : MvPowerSeries (Fin 2 × Fin m) R :=
    (compInv ξ j).subst fun k ↦ (X (c, k) : MvPowerSeries (Fin 2 × Fin m) R)
  have hs := hasSubst_of_constantCoeff_zero
    (constantCoeff_pair (constantCoeff_compInv_subst hξ (hX 0))
      (constantCoeff_compInv_subst hξ (hX 1)))
  refine MvFormalGroup.ext (funext fun i ↦ ?_)
  have h' := congrArg (subst fun p : Fin 2 × Fin m ↦ ![η 0, η 1] p.1 p.2) (h i)
  rw [subst_subst₂ _ (hξX 0) (hξX 1) hs, subst_subst₂ _ (hξX 0) (hξX 1) hs] at h'
  simp only [subst_comp_subst_apply (hasSubst_X_comp _) hs, subst_X hs] at h'
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, subst_compInv_subst hξ (hX _),
    subst₂_X] at h'
  exact h'

/-- `ξ(X) = Σ S_n X^n` is congruent to `X` modulo degree `2`. -/
theorem modEqDegree_hazewinkelXi (i : Fin m) : ModEqDegree 2 (hazewinkelXi R m i) (X i) := by
  intro n hn
  change hazewinkelS R m i n = _
  rw [hazewinkelS, hazewinkelU, dif_neg (by omega), coeff_X]
  split_ifs
  · rw [map_one]
  · rw [map_zero]

/-- The target of the strict isomorphism `ξ(X) = Σ S_n X^n` exists. -/
theorem exists_hazewinkelXiLaw (χ : HazewinkelChoice) :
    ∃ G : MvFormalGroup (MvPolynomial (HazewinkelIndex m ⊕ HazewinkelIndex m) ℤ) m, ∀ i,
      subst₂ G.toFun (fun j ↦ (hazewinkelXi ℤ m j).subst fun k ↦
          (X (0, k) : MvPowerSeries (Fin 2 × Fin m) _))
        (fun j ↦ (hazewinkelXi ℤ m j).subst fun k ↦ X (1, k)) i =
      (hazewinkelXi ℤ m i).subst fun j ↦
        ((hazewinkelUniversal m χ).toFun j).map (MvPolynomial.rename Sum.inl).toRingHom :=
  exists_conjugateLaw (mapLaw (hazewinkelUniversal m χ) (MvPolynomial.rename Sum.inl).toRingHom)
    modEqDegree_hazewinkelXi

end ComplementaryLemmas.FunctionalEquation
