/-
Koszul complexes of operators with a splitting.
-/
import Canon.Lemmas.ClassicalLanglands.Koszul.Complete.Transfer
import Canon.Lemmas.ClassicalLanglands.Koszul.Slope.Good
import Canon.Lemmas.ClassicalLanglands.Koszul.Slope.Parts
import Canon.Lemmas.ClassicalLanglands.Koszul.Slope.Powers

/-!
# Koszul complexes of operators with a splitting

Some of the commuting operators are exchanged with their partners, so that the slope filtration is a
good filtration of a module over a polynomial ring. So the Koszul complex of the operators lives in
one degree.

## Main result

* `Koszul.IsSymbol.isExactAt`
-/

open MvPolynomial

namespace Koszul

variable {n : ℕ}

/-- Commuting operators make a module a module over a polynomial ring. -/
private theorem exists_module {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    {y : Fin n → Module.End A M} (hy : ∀ i j, Commute (y i) (y j)) :
    ∃ _ : Module (MvPolynomial (Fin n) A) M, IsScalarTower A (MvPolynomial (Fin n) A) M ∧
      ∀ i a, (X i : MvPolynomial (Fin n) A) • a = y i a := by
  have h1 : ∀ a ∈ Set.range y, ∀ b ∈ Set.range y, a * b = b * a := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact hy i j
  have h2 := Algebra.isMulCommutative_adjoin A h1
  open scoped IsMulCommutative in
  let f : MvPolynomial (Fin n) A →ₐ[A] Module.End A M := (Algebra.adjoin A (Set.range y)).val.comp
    (aeval fun i => ⟨y i, Algebra.subset_adjoin ⟨i, rfl⟩⟩)
  have hf (i : Fin n) : f (X i) = y i := congrArg Subtype.val (aeval_X _ i)
  let _ := Module.compHom M f.toRingHom
  refine ⟨inferInstance, ⟨fun r p a => ?_⟩, fun i a => LinearMap.congr_fun (hf i) a⟩
  exact LinearMap.congr_fun (map_smul f r p) a

variable {A S M G : Type*} [CommRing A] [IsNoetherianRing A] [Algebra ℚ A] [CommRing S]
  [AddCommGroup M] [AddCommGroup G] [Module A M] [Algebra A S] [Module S G] {κ : Fin n → ℕ}
  {η θ : Fin n → S} {K : ℤ → AddSubgroup M} {𝒢 : ℤ → AddSubgroup G} {σ : ℤ → M → G}

/-- **The Koszul complex of operators with a splitting** lives in one degree: near the common zeros
the symbols outside `H` generate a reduction of the ideal of all symbols, and modulo this ideal the
graded module is finite over the partners in `H`. The complex is exact in this degree only if the
symbols generate the graded module, and its cohomology there is finitely generated. -/
theorem IsSymbol.isExactAt [IsNoetherianRing S] [Module.Finite S G] {u w : Fin n → Module.End A M}
    (hu : ∀ i j, Commute (u i) (u j)) (hw : ∀ i j, Commute (w i) (w j))
    (huw : ∀ i j a, u i (w j a) = w j (u i a) + if i = j then a else 0)
    (h : IsSymbol (fun i => u i) κ η K 𝒢 σ)
    (hp : IsPartner A (fun i => (w i).toAddMonoidHom) κ θ K σ) {H : Finset (Fin n)}
    (hH : ∃ r, Ideal.span (η '' H) ^ (r + 1) ≤ Ideal.span (η '' Hᶜ) *
      Ideal.span (Set.range η) ^ r ⊔ Ideal.span (Set.range η) ^ (r + 2) ⊔ Module.annihilator S G)
    (hθ : Module.Finite (Algebra.adjoin A (θ '' H))
      (G ⧸ Ideal.span (Set.range η) • (⊤ : Submodule S G)))
    (hK : ∃ m₀, ∀ m ≤ m₀, ∀ a : Finset (Fin n) → M, (∀ t, a t ∈ K (shift κ m t)) →
      deriv u a = 0 → ∃ b : Finset (Fin n) → M, (∀ t, b t ∈ K (shift κ m t)) ∧ deriv u b = a) :
    (∀ p ≠ Hᶜ.card, IsExactAt u Finset.univ p) ∧ (IsExactAt u Finset.univ Hᶜ.card →
      Ideal.span (Set.range η) • (⊤ : Submodule S G) = ⊤) ∧
        IsFiniteAt (fun (r : A) x => r • x) u Finset.univ Hᶜ.card := by
  obtain ⟨P, _, _, x, hx, hd⟩ := exists_commRing hu
  have h' : IsSymbol (fun i a => x i • a) κ η K 𝒢 σ := by simpa only [hx] using h
  have huw' (i j : Fin n) (hij : i ≠ j) : Commute (u i) (w j) :=
    LinearMap.ext fun a => (huw i j a).trans (by rw [if_neg hij, add_zero]; rfl)
  obtain ⟨_, _, hX⟩ := exists_module (y := fun i => if i ∈ H then w i else u i) fun i j => by
    split_ifs with hi hj hj
    · exact hw i j
    · exact (huw' j i (ne_of_mem_of_not_mem hi hj).symm).symm
    · exact huw' i j (ne_of_mem_of_not_mem hj hi).symm
    · exact hu i j
  have hXH (i : Fin n) (hi : i ∈ H) (a : M) : (X i : MvPolynomial (Fin n) A) • a = w i a := by
    rw [hX, if_pos hi]
  have hXu (i : Fin n) (hi : i ∉ H) (a : M) : (X i : MvPolynomial (Fin n) A) • a = u i a := by
    rw [hX, if_neg hi]
  have hv (i j : Fin n) (a : M) : x i • (w j).toAddMonoidHom a =
      (w j).toAddMonoidHom (x i • a) + if i = j then a else 0 := by
    rw [hx, hx]
    exact huw i j a
  obtain ⟨c, hc⟩ := h'.exists_forall_mem_powers
  obtain ⟨q₀, hq₀⟩ := h'.exists_isGood_slope hp hv (fun i r a => by rw [hx, hx, map_smul]) hH hθ
    (fun r a => algebraMap_smul (MvPolynomial (Fin n) A) r a) hXH
    fun i hi a => (hXu i hi a).trans (hx i a).symm
  obtain ⟨q₁, hq₁⟩ := h'.exists_slope_bound hc (by simpa only [hd] using hK)
  let q := q₀ + q₁ + c + 1
  have hq : (0 : ℤ) < q := by lia
  have hκ (i : Fin n) : (0 : ℤ) ≤ q * κ i := by positivity
  refine ((hq₀ q (by lia)).isExactAt (H := H) (u := u)
    (D := fun i => if i ∈ H then u i else -w i)
    (δ := fun i => if i ∈ H then -(q * κ i + 1) else q * (κ i + 1))
    (fun i => ?_) (fun i hi => ?_) (fun i j a => ?_) (fun i hi j hj => ?_) (fun i m a ha => ?_)
    (fun i hi => (if_pos hi).symm) (fun i hi a => (hXu i hi a).symm)
    (by simpa only [hd] using hq₁ q (by lia))).imp_right
      (And.imp_left fun h1 h2 => h'.smul_top_eq_of_slope hc (by lia) (h1 h2))
  · split_ifs with hi
    · exact iff_of_true hi (by positivity)
    · exact iff_of_false hi (by linarith [hκ i])
  · rw [if_pos hi]
    linarith [hκ i]
  · by_cases hi : i ∈ H <;> by_cases hj : j ∈ H
    · simp only [hXH j hj, if_pos hi, huw]
    · simp only [hXu j hj, if_pos hi]
      rw [if_neg (ne_of_mem_of_not_mem hi hj), add_zero]
      exact LinearMap.congr_fun (hu i j) a
    · simp only [hXH j hj, if_neg hi]
      rw [if_neg (ne_of_mem_of_not_mem hj hi).symm, add_zero, LinearMap.neg_apply,
        LinearMap.neg_apply, map_neg]
      exact congrArg _ (LinearMap.congr_fun (hw i j) a)
    · simp only [hXu j hj, if_neg hi, LinearMap.neg_apply, map_neg, huw, eq_comm (a := i)]
      abel
  · rw [if_pos hi, if_pos hj]
    exact hu i j
  · by_cases hi : i ∈ H
    · rw [if_pos hi, if_pos hi, ← hx, ← sub_eq_add_neg]
      exact h'.smul_mem_slope i ha
    · rw [if_neg hi, if_neg hi, LinearMap.neg_apply]
      exact neg_mem (h'.apply_mem_slope hp hv (by lia) i ha)

end Koszul
