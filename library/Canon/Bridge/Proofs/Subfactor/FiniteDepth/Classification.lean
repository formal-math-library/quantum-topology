import Canon.Bridge.Proofs.Subfactor.Assembly
import Canon.Bridge.Proofs.Subfactor.Extremality
import Canon.Bridge.Proofs.Subfactor.FiniteDepth.SmallIndex
import Canon.Bridge.Proofs.Subfactor.Hyperfinite
import Canon.Bridge.Proofs.Subfactor.Invariant
import Canon.Lemmas.LambdaLattice.CommutingSquaresMap
import Canon.Lemmas.LambdaLattice.CommutingSquaresTracial
import Canon.Lemmas.Subfactor.TowerLatticeIso
import Canon.Subfactor.Conjugacy
import Canon.Subfactor.Witnesses.GapLattice
import Canon.Subfactor.Witnesses.RelativeCommutantTracial

/-!
# Classification in index below `4` by the tracial lattice of relative commutants

An inclusion of factors of type II₁ of index below `4` is extremal, so the relative commutants of
a Jones tower form a tracial standard λ-lattice. For hyperfinite `M` this lattice determines the
inclusion up to conjugacy: the model in the other part of the library has finite depth, and Popa's theorem
applies there.

## Main results

* `Subfactor.isExtremal_of_jonesIndex_lt_four`
* `Subfactor.exists_lambdaLattice_of_jonesIndex_lt_four`
* `Subfactor.areConjugate_of_isomorphic_of_jonesIndex_lt_four`
-/

open scoped ENNReal

universe u v

namespace Subfactor

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H}

/-- A model of an inclusion of finite index in the other part of the library, with a Jones tower whose levels
form a Jones tower of the inclusion, and with the same index. -/
theorem exists_model_tower (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hle : N ≤ M)
    (hfin : VonNeumannAlgebra.jonesIndex N M ≠ ⊤) :
    ∃ (τ : (H →L[ℂ] H) → ℂ) (M' : Type u) (_ : CStarAlgebra M')
      (_ : Canon.FiniteVonNeumannAlgebra M') (_ : Canon.IIOneFactor M')
      (θ : M' ≃⋆ₐ[ℂ] M.toStarSubalgebra) (P : Canon.Subfactor M') (T' : P.JonesTower)
      (U : ℕ → StarSubalgebra ℂ T'.Union) (e' : ℕ → T'.Union),
      M.IsTrace τ ∧ (∀ x, Canon.FiniteVonNeumannAlgebra.tr x = τ (θ x)) ∧
      (∀ x, (θ x : H →L[ℂ] H) ∈ N ↔ x ∈ P) ∧ (∀ j x, x ∈ U j ↔ ∃ X, T'.toUnion j X = x) ∧
      (∀ n, e' (n + 1) = T'.toUnion (n + 2) (T'.proj n)) ∧
      IsJonesTower N M U e' T'.unionTr ∧
      T'.unionTr (e' 1) = ((P.index.toReal⁻¹ : ℝ) : ℂ) ∧
      VonNeumannAlgebra.jonesIndex N M = P.index := by
  obtain ⟨τ, hτ⟩ := hM.2.2
  obtain ⟨M', _, _, _, θ, P, hθ, hP⟩ := VonNeumannAlgebra.exists_other_model hN hM hle hτ
  obtain ⟨T'⟩ :=
    P.nonempty_jonesTower (hasFiniteIndex_other_of_starAlgEquiv hM.1 hle hτ hfin θ hθ P hP)
  obtain ⟨U, e', hU, he', hJ'⟩ := exists_isJonesTower_union hN hM hle hτ hfin θ hθ P hP T'
  have h1 : T'.unionTr (e' 1) = ((P.index.toReal⁻¹ : ℝ) : ℂ) := by
    have := T'.tr_incl_mul_proj 0 1
    rwa [map_one, one_mul, Canon.FiniteVonNeumannAlgebra.tr_one, mul_one,
      ← T'.unionTr_toUnion (0 + 2), ← he' 0] at this
  refine ⟨τ, M', _, _, _, θ, P, T', U, e', hτ, hθ, hP, hU, he', hJ', h1, ?_⟩
  rw [hJ'.jonesIndex_eq, h1, Complex.ofReal_re, inv_inv,
    ENNReal.ofReal_toReal T'.hasFiniteIndex]

/-- An inclusion of factors of type II₁ of index below `4` is extremal. -/
theorem isExtremal_of_jonesIndex_lt_four (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor)
    (hle : N ≤ M) (hlt : VonNeumannAlgebra.jonesIndex N M < 4) : IsExtremal N M := by
  obtain ⟨-, M', _, _, _, -, P, T', U, e', -, -, -, hU, he', hJ', h1, hind⟩ :=
    exists_model_tower hN hM hle (ne_top_of_lt hlt)
  have hext : P.IsExtremal := Canon.Subfactor.isExtremal_of_index_lt_four (hind ▸ hlt)
  refine Tower.isExtremal_of_tr_e_one_mul_eq hJ' fun z hz => ?_
  obtain ⟨Z, rfl⟩ := (hU 2 z).1 (Tower.mem_of_mem_relativeCommutant hz)
  have hZ := (mem_higherRelativeCommutant_iff_toUnion T' hU one_le_two Z).2 hz
  have h2 := T'.tr_mul_proj_mul_of_isExtremal hext (j := 0) (k := 2) le_rfl 1 hZ
  rw [map_one, map_one, one_mul, T'.inclLE_self, Canon.FiniteVonNeumannAlgebra.tr_one,
    one_mul] at h2
  rw [h1, he' 0, ← map_mul, T'.unionTr_toUnion, T'.unionTr_toUnion]
  exact h2

section Lattice

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-- In index below `4` the relative commutants of a Jones tower form a tracial standard
λ-lattice. -/
theorem exists_lambdaLattice_of_jonesIndex_lt_four (hJ : IsJonesTower N M T e tr)
    (hlt : VonNeumannAlgebra.jonesIndex N M < 4) :
    ∃ L : LambdaLattice (Tower.relativeCommutantUnion T),
      L.toCommutingSquareLattice = Tower.lattice hJ ∧
        (∀ x : Tower.relativeCommutantUnion T, L.tr x = tr (x : B)) ∧ L.IsStandard ∧
          L.modulus < 2 ∧ VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal (L.modulus ^ 2) := by
  obtain ⟨r, hr, hidx⟩ : ∃ r : ℝ, 0 < r ∧ VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal r :=
    by
    obtain ⟨-, M', _, _, _, -, P, -, -, -, -, -, -, -, -, -, -, hind⟩ :=
      exists_model_tower hJ.isIIOneFactor_fst hJ.isIIOneFactor_snd hJ.le hJ.index_ne_top
    exact ⟨_, ENNReal.toReal_pos (fun h0 => by
      simpa [← hind, h0] using Canon.Subfactor.one_le_index P) hJ.index_ne_top,
      (ENNReal.ofReal_toReal hJ.index_ne_top).symm⟩
  obtain ⟨L, h₁, h₂, h₃, h₄⟩ := Tower.exists_lambdaLattice_isStandard_of_isExtremal hJ
    (isExtremal_of_jonesIndex_lt_four hJ.isIIOneFactor_fst hJ.isIIOneFactor_snd hJ.le hlt) hr hidx
  refine ⟨L, h₁, h₂, h₃, ?_, h₄ ▸ hidx⟩
  rw [hidx, ← h₄, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp,
    ENNReal.ofReal_lt_ofReal_iff (by norm_num)] at hlt
  nlinarith [L.modulus_pos]

/-- A tracial λ-lattice over the relative commutants of a Jones tower is isomorphic to one on an
algebra of the lowest universe, which is then a standard invariant of the inclusion. -/
theorem exists_isStandardInvariant_type (hJ : IsJonesTower N M T e tr) (hext : IsExtremal N M)
    (L : LambdaLattice (Tower.relativeCommutantUnion T))
    (hL : L.toCommutingSquareLattice = Tower.lattice hJ) :
    ∃ (𝔅 : Type) (_ : Ring 𝔅) (_ : StarRing 𝔅) (_ : Algebra ℂ 𝔅) (_ : StarModule ℂ 𝔅)
      (L₀ : LambdaLattice 𝔅),
      L₀.Isomorphic L ∧ IsStandardInvariant N M L₀.toCommutingSquareLattice := by
  obtain ⟨𝔅, i₁, i₂, i₃, i₄, G, hG⟩ := (Tower.lattice hJ).exists_isomorphic_type
  have hG' := hG.symm
  obtain ⟨τ, hτ⟩ := hG'.exists_isTrace.2 ⟨_, Tower.isTrace_lattice hJ hext⟩
  have hinv : IsStandardInvariant N M G := by
    obtain ⟨φ, h₁, h₂, h₃, h₄⟩ := id hG'
    refine ⟨hG'.isStandard (Tower.lattice_isStandard hJ), B, _, _, _, _, T, e, tr, hJ, φ,
      fun i j x => h₁ i j x, fun j => congrArg Subtype.val (h₂ j), fun i j x z hz => ?_,
      fun i => ?_⟩
    · rw [h₃ i j x ⟨φ x, (h₁ i (j + 1) x).1 x.2⟩ rfl]
      exact Tower.tr_lattice_condR_mul hJ i j _ hz
    · obtain ⟨n, a, b, hab⟩ := Tower.exists_isBasisPairAt hJ.isAlgebraic i
      refine ⟨n, a, b, hab.1, hab.2.1, hab.2.2, fun j x => ?_⟩
      rw [h₄ i j x ⟨φ x, (h₁ i j x).1 x.2⟩ rfl]
      exact Tower.lattice_condL hJ hab j _
  refine ⟨𝔅, i₁, i₂, i₃, i₄, hτ.toLambdaLattice,
    LambdaLattice.isomorphic_toCommutingSquareLattice_iff.1 ?_,
    by rwa [hτ.toCommutingSquareLattice_toLambdaLattice]⟩
  rw [hτ.toCommutingSquareLattice_toLambdaLattice, hL]
  exact hG'

end Lattice

/-- An inclusion of index below `4` in a hyperfinite factor has a model in the other part of the library,
with hyperfinite ambient factor and the same standard invariant. -/
theorem exists_model_of_jonesIndex_lt_four (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor)
    (hle : N ≤ M) (hM' : M.IsHyperfiniteB) (hlt : VonNeumannAlgebra.jonesIndex N M < 4)
    {𝔄 : Type} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}
    (hL : L.IsStandard) (hinv : IsStandardInvariant N M L.toCommutingSquareLattice) :
    ∃ (M' : Type u) (_ : CStarAlgebra M') (_ : Canon.FiniteVonNeumannAlgebra M')
      (_ : Canon.IIOneFactor M') (θ : M' ≃⋆ₐ[ℂ] M.toStarSubalgebra) (P : Canon.Subfactor M'),
      (∀ x, (θ x : H →L[ℂ] H) ∈ N ↔ x ∈ P) ∧ Canon.IsHyperfinite M' ∧ P.index < 4 ∧
        P.IsStandardInvariant (L.toOther hL) := by
  obtain ⟨τ, M', _, _, _, θ, P, T', U, e', hτ, hθ, hP, hU, he', hJ', -, hind⟩ :=
    exists_model_tower hN hM hle (ne_top_of_lt hlt)
  exact ⟨M', _, _, _, θ, P, hP,
    VonNeumannAlgebra.isHyperfinite_other_of_starAlgEquiv hτ hM' θ hθ, hind ▸ hlt,
    ⟨T', isStandardInvariant_other_of_isJonesTower T' U e' hU he' hJ' L hinv hL⟩⟩

/-- **Classification in index below `4`.** Inclusions of index below `4` in hyperfinite factors
whose tracial lattices of relative commutants are isomorphic are conjugate. -/
theorem areConjugate_of_isomorphic_of_jonesIndex_lt_four {K : Type v} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {P Q : VonNeumannAlgebra K}
    {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}
    {B' : Type v} [Ring B'] [StarRing B'] [Algebra ℂ B'] [StarModule ℂ B']
    {T' : ℕ → StarSubalgebra ℂ B'} {e' : ℕ → B'} {tr' : B' →ₗ[ℂ] ℂ}
    (hM' : M.IsHyperfiniteB) (hQ' : Q.IsHyperfiniteB) (hJ : IsJonesTower N M T e tr)
    (hJ' : IsJonesTower P Q T' e' tr') (hlt : VonNeumannAlgebra.jonesIndex N M < 4)
    (hlt' : VonNeumannAlgebra.jonesIndex P Q < 4)
    {L : LambdaLattice (Tower.relativeCommutantUnion T)}
    {L' : LambdaLattice (Tower.relativeCommutantUnion T')}
    (hL : L.toCommutingSquareLattice = Tower.lattice hJ)
    (hL' : L'.toCommutingSquareLattice = Tower.lattice hJ') (hiso : L.Isomorphic L') :
    AreConjugate N M P Q := by
  obtain ⟨𝔄, _, _, _, _, L₀, hL₀, hinv⟩ := exists_isStandardInvariant_type hJ
    (isExtremal_of_jonesIndex_lt_four hJ.isIIOneFactor_fst hJ.isIIOneFactor_snd hJ.le hlt) L hL
  obtain ⟨𝔅, _, _, _, _, L₁, hL₁, hinv'⟩ := exists_isStandardInvariant_type hJ'
    (isExtremal_of_jonesIndex_lt_four hJ'.isIIOneFactor_fst hJ'.isIIOneFactor_snd hJ'.le hlt') L'
    hL'
  have hst : L₀.IsStandard := hinv.1
  have hst' : L₁.IsStandard := hinv'.1
  obtain ⟨M₀, _, _, _, α, N₀, hα, hMh, hNlt, hN₀⟩ := exists_model_of_jonesIndex_lt_four
    hJ.isIIOneFactor_fst hJ.isIIOneFactor_snd hJ.le hM' hlt hst hinv
  obtain ⟨Q₀, _, _, _, β, P₀, hβ, hQh, hPlt, hP₀⟩ := exists_model_of_jonesIndex_lt_four
    hJ'.isIIOneFactor_fst hJ'.isIIOneFactor_snd hJ'.le hQ' hlt' hst' hinv'
  exact exists_starAlgEquiv_of_areConjugate N M P Q α N₀ hα β P₀ hβ
    (Canon.Subfactor.areConjugate_of_isIsomorphic_of_index_lt_four hMh hQh hNlt hPlt hN₀ hP₀
      (LambdaLattice.toOther_isIsomorphic hst hst' ((hL₀.trans hiso).trans hL₁.symm)))

end Subfactor
