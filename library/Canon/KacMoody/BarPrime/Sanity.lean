/-
Tests for Rouquier's 2-category `Ā′`.
-/
import Canon.KacMoody.BarPrime
import Canon.KacMoody.CandidateUnit.Sanity
import Canon.KacMoody.CartanMatrix
import Canon.KacMoody.Grading
import Canon.KacMoody.RootDatumAlgebra
import Canon.Lemmas.KacMoody.BarPrime
import Canon.Lemmas.KacMoody.BarPrimeRankOne
import Canon.Lemmas.KacMoody.CandidateUnit
import Canon.Lemmas.KacMoody.RankOneCounit
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Tests for the 2-category `Ā′`

The tests follow the steps of its construction.

* Words and their right adjoints: `dualWord_E_F`, `dualWord_E_E`, `dualWord_involutive`,
  `dualWord_comp`, `wordAct_dualWord_eq`; the units and counits of the one-letter words are the
  generators (`unitCell_E`, `unitCell_F`, `counitCell_E`, `counitCell_F`).
* The relations `ε^l = ε̃` and `η^l = η̂`: the
  diagram of `η̂` is that of the candidate unit of Rouquier's 2-category `KacMoody.A`
  (`candidateUnit_eq_cellOf_unitHat`). The class `candidateCounit` in `A` of the diagram of `ε̃`
  has the values that the source gives to `ε̃` in its two cases:
  `sigmaSelf_comp_candidateCounit_of_neg` and `unitDot_comp_candidateCounit_of_neg` (with
  `unit_comp_cellOf_counitTilde` at `⟨h_s, λ⟩ = -1`), `sigmaSelf_comp_candidateCounit_of_nonneg`
  and `sigmaSelf_comp_candidateCounit_of_eq_zero`.
* Degrees: for a Cartan datum the diagrams of `η̂` and `ε̃` have the degrees that the source
  gives to `η^l` and `ε^l` (`unitHat_mem_homogeneousPart`, `counitTilde_mem_homogeneousPart`).
* The source's setting, a Cartan matrix `C`, a root datum of type `C` and a matrix `Q` with
  `Q s s = 0`: `corootPairing_add_root`.
-/

namespace KacMoody.ABarPrime

universe u v w

open CategoryTheory PresentedBicategory Bicategory

section Words

variable {I : Type u} {X : Type v} [AddCommGroup X]

/-- The right adjoint of `E_i F_j` is `E_j F_i`: the opposite letters in the opposite order. -/
theorem dualWord_E_F (i j : I) : dualWord [((1 : ℤˣ), i), (-1, j)] = [(1, j), (-1, i)] := by
  simp [dualWord, dualLetter]

/-- The right adjoint of `E_i E_j` is `F_j F_i`: the order of the letters is reversed. -/
theorem dualWord_E_E (i j : I) : dualWord [((1 : ℤˣ), i), (1, j)] = [(-1, j), (-1, i)] := by
  simp [dualWord, dualLetter]

/-- `(b^∨)^∨ = b` for every word `b`. -/
theorem dualWord_involutive : Function.Involutive (dualWord (I := I)) :=
  dualWord_dualWord

/-- `(b' b'')^∨ = b''^∨ b'^∨`. -/
theorem dualWord_comp (b' b'' : List (Letter I)) :
    dualWord (b' ++ b'') = dualWord b'' ++ dualWord b' :=
  dualWord_append b' b''

/-- The right adjoint of a word from `λ` to `μ` is a word from `μ` to `λ`. -/
theorem wordAct_dualWord_eq (α : I → X) (b : List (Letter I)) (lam mu : X)
    (hb : wordAct (act α) b lam = mu) : wordAct (act α) (dualWord b) mu = lam := by
  rw [← hb, wordAct_dualWord]

end Words

section Diagrams

variable {I : Type u} {X : Type v} [AddCommGroup X] (k : Type w) [CommRing k] (α : I → X)
  (h : I → X →+ ℤ)

/-- The identity `1_λ` is its own right adjoint, with identity unit and counit. -/
theorem unitCell_nil_and_counitCell_nil (lam : X) :
    unitCell h k α lam [] = 1 ∧ counitCell h k α lam [] = 1 :=
  ⟨rfl, rfl⟩

/-- The unit of the word `E_i` is `η_i`. -/
theorem unitCell_E (i : I) (lam : X) :
    unitCell h k α lam [(1, i)] = gen k α lam [] (Gen.unit i) [] := by
  simp [unitCell, gen, Gen.unitOf, dualWord]

/-- The unit of the word `F_i` is `η^l_i`. -/
theorem unitCell_F (i : I) (lam : X) :
    unitCell h k α lam [(-1, i)] = gen k α lam [] (Gen.unitL h i) [] := by
  simp [unitCell, gen, Gen.unitOf, dualWord]

/-- The counit of the word `E_i` is `ε_i`. -/
theorem counitCell_E (i : I) (mu : X) :
    counitCell h k α mu [(1, i)] = gen k α mu [] (Gen.counit i) [] := by
  simp [counitCell, gen, Gen.counitOf]

/-- The counit of the word `F_i` is `ε^l_i`. -/
theorem counitCell_F (i : I) (mu : X) :
    counitCell h k α mu [(-1, i)] = gen k α mu [] (Gen.counitL h i) [] := by
  simp [counitCell, gen, Gen.counitOf]

end Diagrams

section Candidates

variable {I : Type u} {X : Type v} [AddCommGroup X] (k : Type w) [CommRing k] (α : I → X)
  (h : I → X →+ ℤ) (Q : I → I → MvPolynomial (Fin 2) k)

/-- The diagram `KacMoody.unitHat` of the candidate unit is the diagram of the candidate unit
`KacMoody.A.candidateUnit` of Rouquier's 2-category `A`. -/
theorem candidateUnit_eq_cellOf_unitHat (s : I) (lam : X) :
    A.candidateUnit k α h Q s lam = Presented.cellOf _ _ (KacMoody.unitHat k α h lam s) :=
  rfl

/-- The candidate counit `ε̃_{s,λ}` of Rouquier's 2-category `A`, from `F_s E_s 1_λ` to `1_λ`:
the class in `A` of the diagram `KacMoody.counitTilde`. -/
noncomputable def candidateCounit (s : I) (lam : X) :
    A.E k α h Q s lam (lam + α s) rfl ≫
        A.F k α h Q s (lam + α s) lam (add_sub_cancel_right lam (α s)) ⟶
      𝟙 (A.obj k α h Q lam) :=
  Presented.cellOf _ _ (KacMoody.counitTilde k α h lam s)

/-- For `n = ⟨h_s, λ⟩ < 0` the candidate counit of `A` is `(-1)^{n+1}` times the class of the
generator `χ_{-n-1}`, the entry of the inverse of `ρ_{s,λ}` on the last copy of `1_λ`. -/
theorem candidateCounit_eq_smul_of_neg (s : I) (lam : X) (hn : h s lam < 0) :
    candidateCounit k α h Q s lam =
      (-1 : k) ^ ((-h s lam).toNat + 1) •
        A.chiFrom k α h Q s lam ⟨(-h s lam).toNat - 1, by omega⟩ := by
  rw [candidateCounit, KacMoody.counitTilde, dif_pos hn]
  exact cellOf_smul _ (id (chi_mem_cells h lam s _))

/-- For `n = ⟨h_s, λ⟩ ≥ 0` the candidate counit of `A` is `(-1)^{n+1} ε_s ∘ (x_s^n F_s) ∘ ψ`,
where `ψ` is the entry of the inverse of `ρ_{s,λ}` from `F_s E_s 1_λ` to `E_s F_s 1_λ`. -/
theorem candidateCounit_eq_smul_of_nonneg (s : I) (lam : X) (hn : 0 ≤ h s lam) :
    candidateCounit k α h Q s lam =
      (-1 : k) ^ ((h s lam).toNat + 1) •
        (A.psiSelf k α h Q s lam ≫ A.dotCounit k α h Q s lam (h s lam).toNat) := by
  have hd : gen k α lam [] (Gen.dot s) [(-1, s)] ^ (h s lam).toNat *
      gen k α lam [] (Gen.counit s) [] ∈
      cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) lam
        [(1, s), (-1, s)] [] := dot_pow_mul_counit_mem_cells lam s _
  have hp := psi_mem_cells (k := k) (α := α) h lam s s
  have h1 : candidateCounit k α h Q s lam =
      cell (A.E k α h Q s lam (lam + α s) rfl ≫
          A.F k α h Q s (lam + α s) lam (add_sub_cancel_right lam (α s)))
        (𝟙 (A.obj k α h Q lam))
        ((-1 : k) ^ ((h s lam).toNat + 1) • (psi k h lam s s *
          (gen k α lam [] (Gen.dot s) [(-1, s)] ^ (h s lam).toNat *
            gen k α lam [] (Gen.counit s) [])))
        (id (Submodule.smul_mem _ _ (mul_mem_cells hp hd))) := by
    rw [candidateCounit, KacMoody.counitTilde, dif_neg (not_lt.2 hn), mul_assoc]
    exact Presented.cellOf_eq_cell _
  have h2 : A.dotCounit k α h Q s lam (h s lam).toNat =
      cell (A.F k α h Q s lam (lam - α s) rfl ≫
          A.E k α h Q s (lam - α s) lam (sub_add_cancel lam (α s)))
        (𝟙 (A.obj k α h Q lam))
        (gen k α lam [] (Gen.dot s) [(-1, s)] ^ (h s lam).toNat *
          gen k α lam [] (Gen.counit s) []) (id hd) :=
    Presented.cellOf_eq_cell _
  have h3 : A.psiSelf k α h Q s lam =
      cell (A.E k α h Q s lam (lam + α s) rfl ≫
          A.F k α h Q s (lam + α s) lam (add_sub_cancel_right lam (α s)))
        (A.F k α h Q s lam (lam - α s) rfl ≫
          A.E k α h Q s (lam - α s) lam (sub_add_cancel lam (α s)))
        (psi k h lam s s) (id hp) :=
    Presented.cellOf_eq_cell _
  rw [h1, h2, h3]
  rfl

/-- The first case of `ε̃`: for `n = ⟨h_s, λ⟩ < 0`, the component of `ε̃_{s,λ} ∘ ρ_{s,λ}` on
`E_s F_s 1_λ` is zero, `ε̃_{s,λ} ∘ σ_ss = 0` in `A`. -/
theorem sigmaSelf_comp_candidateCounit_of_neg (s : I) (lam : X) (hn : h s lam < 0) :
    A.sigmaSelf k α h Q s lam ≫ candidateCounit k α h Q s lam = 0 := by
  rw [candidateCounit_eq_smul_of_neg k α h Q s lam hn, Linear.comp_smul,
    A.sigmaSelf_comp_chiFrom, smul_zero]

/-- The first case of `ε̃`: for `n = ⟨h_s, λ⟩ < 0`, the component of `ε̃_{s,λ} ∘ ρ_{s,λ}` on the
`j`-th copy of `1_λ`, which is `ε̃_{s,λ} ∘ (F_s x_s^j) ∘ η_s`, is `(-1)^{n+1}` times the
identity for the last copy, `j = -n - 1`, and zero for the other copies, in `A`. -/
theorem unitDot_comp_candidateCounit_of_neg (s : I) (lam : X) (hn : h s lam < 0)
    (j : Fin (-h s lam).toNat) :
    A.unitDot k α h Q s lam j ≫ candidateCounit k α h Q s lam =
      if (j : ℕ) + 1 = (-h s lam).toNat then
        (-1 : k) ^ ((-h s lam).toNat + 1) • 𝟙 (𝟙 (A.obj k α h Q lam))
      else 0 := by
  rw [candidateCounit_eq_smul_of_neg k α h Q s lam hn, Linear.comp_smul]
  split_ifs with hj
  · have hj' : j = ⟨(-h s lam).toNat - 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [hj', A.unitDot_comp_chiFrom_self]
  · rw [A.unitDot_comp_chiFrom_of_ne k α h Q s lam (fun e => hj (by rw [e]; simp; omega)),
      smul_zero]

/-- For `⟨h_s, λ⟩ = -1` the candidate counit `ε̃_{s,λ}` of Rouquier's 2-category `A` is a
retraction of the unit `η_s`: this is the component `ε̃_{s,λ} ∘ η_s = (-1)^{⟨h_s, λ⟩ + 1}` of
`ε̃_{s,λ} ∘ ρ_{s,λ}` on the only copy of `1_λ`. -/
theorem unit_comp_cellOf_counitTilde (s : I) (lam : X) (hn : h s lam = -1) :
    A.unit k α h Q s lam ≫
        Presented.cellOf
          (A.E k α h Q s lam (lam + α s) rfl ≫
            A.F k α h Q s (lam + α s) lam (add_sub_cancel_right lam (α s)))
          (𝟙 (A.obj k α h Q lam)) (KacMoody.counitTilde k α h lam s) =
      𝟙 (𝟙 (A.obj k α h Q lam)) := by
  have h1 : (-h s lam).toNat = 1 := by omega
  have hlt : h s lam < 0 := by omega
  have e : KacMoody.counitTilde k α h lam s = chi k h lam s ⟨0, by omega⟩ := by
    rw [KacMoody.counitTilde, dif_pos hlt]
    have h2 : (⟨(-h s lam).toNat - 1, by omega⟩ : Fin (-h s lam).toNat) = ⟨0, by omega⟩ :=
      Fin.ext (by simp [h1])
    have h5 : (-1 : k) ^ ((-h s lam).toNat + 1) = 1 := by
      rw [h1]
      norm_num
    rw [h2, h5, one_smul]
  rw [e]
  have h3 := A.unitDot_comp_chiFrom_self k α h Q s lam ⟨0, by omega⟩
  have h4 := A.unit_comp_dot_pow_whiskerRight k α h Q s lam 0
  rw [pow_zero, End.one_def, id_whiskerRight, Category.comp_id] at h4
  rw [h4]
  exact h3

/-- The second case of `ε̃`: for `n = ⟨h_s, λ⟩ ≥ 0`, the 2-morphism `ε̃_{s,λ} ∘ σ_ss` of `A` is
`(-1)^{n+1} ε_s ∘ (x_s^n F_s)` modulo the sum of the subspaces
`End(1_λ) · ε_s ∘ (x_s^i F_s)`, `0 ≤ i < n`. -/
theorem sigmaSelf_comp_candidateCounit_of_nonneg (s : I) (lam : X) (hn : 0 ≤ h s lam) :
    ∃ c : Fin (h s lam).toNat → (𝟙 (A.obj k α h Q lam) ⟶ 𝟙 (A.obj k α h Q lam)),
      A.sigmaSelf k α h Q s lam ≫ candidateCounit k α h Q s lam =
        (-1 : k) ^ ((h s lam).toNat + 1) • A.dotCounit k α h Q s lam (h s lam).toNat +
          ∑ i : Fin (h s lam).toNat, A.dotCounit k α h Q s lam i ≫ c i := by
  refine ⟨fun i => -(A.phiTo k α h Q s lam i ≫
    ((-1 : k) ^ ((h s lam).toNat + 1) • A.dotCounit k α h Q s lam (h s lam).toNat)), ?_⟩
  have e : A.sigmaSelf k α h Q s lam ≫ A.psiSelf k α h Q s lam =
      𝟙 _ - ∑ n : Fin (h s lam).toNat, A.dotCounit k α h Q s lam n ≫ A.phiTo k α h Q s lam n :=
    eq_sub_of_add_eq (A.sigmaSelf_comp_psiSelf_add_sum k α h Q s lam)
  rw [candidateCounit_eq_smul_of_nonneg k α h Q s lam hn, Linear.comp_smul, ← Category.assoc, e,
    ← Linear.comp_smul]
  simp [Preadditive.sum_comp, sub_eq_add_neg, Finset.sum_neg_distrib, Finset.smul_sum]

/-- The second case of `ε̃` at `⟨h_s, λ⟩ = 0`, where `ρ_{s,λ} = σ_ss`: the candidate counit of
`A` is the 2-morphism whose composite with `σ_ss` is `-ε_s`. -/
theorem sigmaSelf_comp_candidateCounit_of_eq_zero (s : I) (lam : X) (hd : h s lam = 0) :
    A.sigmaSelf k α h Q s lam ≫ candidateCounit k α h Q s lam = -A.counit k α h Q s lam := by
  obtain ⟨c, hc⟩ := sigmaSelf_comp_candidateCounit_of_nonneg k α h Q s lam hd.ge
  have h0 : (h s lam).toNat = 0 := by omega
  have : IsEmpty (Fin (h s lam).toNat) := by
    rw [h0]
    infer_instance
  have h1 := A.whiskerLeft_dotTo_pow_comp_counit k α h Q s lam 0
  rw [pow_zero, End.one_def, whiskerLeft_id, Category.id_comp] at h1
  rw [← Preadditive.eq_of_add_sum_eq_of_isEmpty hc.symm, h0, ← h1]
  simp

end Candidates

section Degrees

variable {I : Type u} {X : Type v} [AddCommGroup X] (k : Type w) [CommRing k] (α : I → X)
  (h : I → X →+ ℤ) (C : QuantumGroup.CartanDatum I)

/-- For a Cartan datum the candidate unit `η̂_{s,λ}` has the degree `d_s (1 - ⟨h_s, λ⟩)` that the
source gives to `η^l_{s,λ}`, in both cases of its definition. -/
theorem unitHat_mem_homogeneousPart (s : I) (lam : X) :
    KacMoody.unitHat k α h lam s ∈
      PreCell.homogeneousPart k (Gen.deg C h (invDeg C h)) ((C.d s : ℤ) * (1 - h s lam)) := by
  unfold KacMoody.unitHat
  split_ifs with hn
  · refine Submodule.smul_mem _ _ (mem_homogeneousPart_of_eq (phi_mem_homogeneousPart lam s _) ?_)
    have e : (((h s lam).toNat - 1 : ℕ) : ℤ) = h s lam - 1 := by omega
    rw [e]
    ring
  · refine Submodule.smul_mem _ _ (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
      (mul_mem_homogeneousPart (gen_unit_mem_homogeneousPart C h (invDeg C h) lam [] s [])
        (pow_mem_homogeneousPart
          (gen_dot_mem_homogeneousPart C h (invDeg C h) lam [(-1, s)] s []) _))
      (psi_mem_homogeneousPart lam s s)) ?_)
    have e : ((-h s lam).toNat : ℤ) = -h s lam := by omega
    simp only [wordAct_nil, e]
    ring

/-- For a Cartan datum the candidate counit `ε̃_{s,λ}` has the degree `d_s (1 + ⟨h_s, λ⟩)` that
the source gives to `ε^l_{s,λ}`, in both cases of its definition. -/
theorem counitTilde_mem_homogeneousPart (s : I) (lam : X) :
    KacMoody.counitTilde k α h lam s ∈
      PreCell.homogeneousPart k (Gen.deg C h (invDeg C h)) ((C.d s : ℤ) * (1 + h s lam)) := by
  unfold KacMoody.counitTilde
  split_ifs with hn
  · refine Submodule.smul_mem _ _ (mem_homogeneousPart_of_eq (chi_mem_homogeneousPart lam s _) ?_)
    have e : (((-h s lam).toNat - 1 : ℕ) : ℤ) = -h s lam - 1 := by omega
    rw [e]
    ring
  · refine Submodule.smul_mem _ _ (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
      (mul_mem_homogeneousPart (psi_mem_homogeneousPart lam s s)
        (pow_mem_homogeneousPart
          (gen_dot_mem_homogeneousPart C h (invDeg C h) lam [] s [(-1, s)]) _))
      (gen_counit_mem_homogeneousPart C h (invDeg C h) lam [] s [])) ?_)
    have e : ((h s lam).toNat : ℤ) = h s lam := by omega
    simp only [wordAct_nil, e]
    ring

end Degrees

section CartanRegime

variable {I : Type u} {X : Type v} {Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
  {C : Matrix I I ℤ} (hC : IsCartanMatrix C) (D : C.RootDatumOfType X Y) (k : Type w)
  [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)

/-- In the source's setting the 1-morphism `E_t` changes the number `⟨αₛ^∨, -⟩` that decides the
case of `η̂_s` and `ε̃_s` by the entry `a_st` of the Cartan matrix, so by `2` for `t = s`. -/
theorem corootPairing_add_root (s t : I) (lam : X) :
    D.corootPairing s (lam + D.root t) = D.corootPairing s lam + C s t := by
  rw [map_add]
  exact congrArg _ (D.pairing_coroot_root s t)

include hC in
/-- For a Cartan matrix no simple root is zero. -/
theorem root_ne_zero (s : I) : D.root s ≠ 0 := by
  intro h0
  have h1 := D.pairing_coroot_root s s
  rw [h0, map_zero, hC.diag] at h1
  exact absurd h1 (by norm_num)

end CartanRegime

section RankOne

open RankOne

open Matrix.RootDatumOfType (ofInt)

/-- The matrix of the root datum `ofInt 2 1` of `SL₂` is the Cartan matrix `(2)`, and its simple
root and coroot are those of the rank-one model. -/
theorem sl2_rootDatum :
    IsCartanMatrix (Matrix.of fun _ _ : Unit => (1 : ℤ) * 2) ∧ (ofInt 2 1).root = root ∧
      (ofInt 2 1).corootPairing = coroot := by
  refine ⟨⟨fun _ => by simp, fun i j hij => absurd (Subsingleton.elim i j) hij, fun _ _ => ?_⟩,
    rfl, funext fun _ => AddMonoidHom.ext fun x => one_mul x⟩
  simp

end RankOne

end KacMoody.ABarPrime
