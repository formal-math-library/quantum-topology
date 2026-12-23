import Canon.Hecke.Wenzl.Statements
import Canon.Lemmas.Hecke.Bead.Subfactor
import Canon.Lemmas.Subfactor.TowerGNSUnique

/-!
# Wenzl's type A subfactors: proof
-/

open scoped Real

namespace HeckeAlgebraB

-- the directed order of the tower is found as in the statement
attribute [local instance high] IsStrictOrderedRing.toIsOrderedRing

/-- Proof of `HeckeAlgebraB.wenzl_subfactor_of_root`.

Route: the source cites Wenzl (Invent. Math. 92, 1988). The Markov trace is positive by the path
model (`HeckeAlgebraB.Bead.limit_trace_nonneg`) and gives tracial data; the trace is
multiplicative on disjoint intervals of generators, so the weak closures are hyperfinite factors
of type II₁ (`HeckeAlgebraB.MarkovSequence.isIIOneFactor_of_relations`). Departure: the index is
not read from the Bratteli diagrams; the antisymmetriser on `k` strands reduces the whole algebra
to that of the positive indices, and the ratio of its traces is the inverse of the index
(`HeckeAlgebraB.SignStep.exists_index_idem`). A unitary carries this to every GNS representation
(`Subfactor.IsTowerGNS.exists_pair_transfer`). -/
theorem wenzl_subfactor_of_root_proved (k ℓ : ℕ) (hk : 2 ≤ k) (hkl : k + 2 ≤ ℓ) (q : ℂ)
    (hq : q = Complex.exp (2 * π * Complex.I / ℓ)) :
    let ι := fun n => DirectLimit.Algebra.of (HeckeAlgebraB ℂ (q - 1) q)
      (fun _ _ h => incl (q - 1) q h) n
    let g : ∀ n, Fin (n - 1) → HeckeAlgebraB ℂ (q - 1) q n :=
      fun n i => q • 1 - (1 + q) • idem q i
    let η : ℝ := Real.sin ((k - 1) * π / ℓ) / (2 * Real.cos (π / ℓ) * Real.sin (k * π / ℓ))
    (∀ n, ∃! s : HeckeAlgebraB ℂ (q - 1) q n → HeckeAlgebraB ℂ (q - 1) q n,
      IsStarStructure q s) ∧
    (∃! tr : DirectLimit (HeckeAlgebraB ℂ (q - 1) q) (fun _ _ h => incl (q - 1) q h) →ₗ[ℂ] ℂ,
      IsMarkovTrace q tr ∧ tr (ι 2 (idem q 0)) = (η : ℂ)) ∧
    ∀ (s : ∀ n, HeckeAlgebraB ℂ (q - 1) q n → HeckeAlgebraB ℂ (q - 1) q n)
      (tr : DirectLimit (HeckeAlgebraB ℂ (q - 1) q) (fun _ _ h => incl (q - 1) q h) →ₗ[ℂ] ℂ),
      (∀ n, IsStarStructure q (s n)) → IsMarkovTrace q tr →
      tr (ι 2 (idem q 0)) = (η : ℂ) →
      let j := fun n : ℕ => incl (q - 1) q n.le_succ
      let f := fun n : ℕ => tr.comp (ι n).toLinearMap
      (∀ (n : ℕ) (i : Fin (n - 1)),
        s n (g _ i) * g _ i = 1 ∧ g _ i * s n (g _ i) = 1 ∧
          idem q i * idem q i = idem q i) ∧
      (∀ n x, 0 ≤ (f n (s n x * x)).re ∧ (f n (s n x * x)).im = 0) ∧
      (∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (π' : ∀ n, HeckeAlgebraB ℂ (q - 1) q n →ₐ[ℂ] (H →L[ℂ] H)) (Ω : H),
        Subfactor.IsTowerGNS j s f π' Ω) ∧
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (π' : ∀ n, HeckeAlgebraB ℂ (q - 1) q n →ₐ[ℂ] (H →L[ℂ] H)) (Ω : H),
        Subfactor.IsTowerGNS j s f π' Ω →
        let S : Set (H →L[ℂ] H) :=
          {A | ∃ (n : ℕ) (i : Fin (n - 1)), 1 ≤ i.val ∧ A = π' n (g _ i)}
        ∃ M N : VonNeumannAlgebra H,
          (M : Set (H →L[ℂ] H)) = Set.centralizer (Set.centralizer (⋃ n, Set.range (π' n))) ∧
          (N : Set (H →L[ℂ] H)) = Set.centralizer (Set.centralizer (S ∪ star '' S)) ∧
          M.IsIIOneFactor ∧ M.IsHyperfiniteB ∧
          (∃ τ, M.IsTrace τ ∧ ∀ n x, τ (π' n x) = f n x) ∧
          N ≤ M ∧ N.IsIIOneFactor ∧ N.IsHyperfiniteB ∧
          VonNeumannAlgebra.jonesIndex N M =
            ENNReal.ofReal (Real.sin (k * π / ℓ) ^ 2 / Real.sin (π / ℓ) ^ 2) := by
  intro ι g η
  have : NeZero ℓ := ⟨by omega⟩
  obtain rfl : q = Bead.root ℓ := hq.trans Bead.exp_eq_root
  have hl : 3 ≤ ℓ := by omega
  have hk1 : 1 ≤ k := by omega
  have hkl' : k < ℓ := by omega
  have hone := Bead.one_add_root_ne_zero (l := ℓ) hl
  have hg : ∀ (n : ℕ) (i : Fin (n - 1)),
      g n i = T (Bead.root ℓ - 1) (Bead.root ℓ) i := fun n i => by
    simp only [g, idem, smul_smul, mul_inv_cancel₀ hone, one_smul, sub_sub_cancel]
  have heta : Bead.weightEta ℓ k = (η : ℂ) := by
    rw [show Bead.weightEta ℓ k = _ from Bead.eta_eq_sin hl hk1 hkl']
    simp only [η, Nat.cast_sub hk1, Nat.cast_one, mul_comm π]
  refine ⟨fun n => ⟨Bead.conjStar hl n, ?_, fun s hs => funext (Bead.eq_conjStar hl hs)⟩,
    heta ▸ Bead.existsUnique_markovTrace hl hk1 hkl', ?_⟩
  · exact ⟨starAnti_add hone _, starAnti_smul hone _, starAnti_mul hone _,
      starAnti_starAnti hone _, starAnti_idem hone _⟩
  intro s tr hs htr hw j f
  have hseq : s = fun n => Bead.conjStar hl n :=
    funext fun n => funext (Bead.eq_conjStar hl (hs n))
  have hη := htr.apply_mul_idem (hw.trans heta.symm)
  subst hseq
  obtain ⟨H, _, _, _, π₀, Ω, M, N, hgns, hM, hN, hMf, hMh, hτ, hle, hNf, hNh, hd⟩ :=
    Bead.exists_gns_subfactor hl hk hkl htr.1 htr.2.1 hη
  refine ⟨fun n i => ?_, fun n x => ?_, ⟨H, _, _, _, π₀, Ω, hgns⟩, ?_⟩
  · rw [hg]
    exact ⟨(Bead.conjStar_T_inverse hl i).1, (Bead.conjStar_T_inverse hl i).2,
      idem_mul_idem_self hone i⟩
  · rw [show f n _ = Bead.pathTrace hl k n _ from
      Bead.trace_eq_of_markov hl hk1 hkl' htr.1 htr.2.1 hη n _]
    obtain ⟨hre, him⟩ :=
      Complex.nonneg_iff.1 (Bead.trace_starAnti_mul_self_nonneg hl hk1 hkl' x)
    exact ⟨hre, him.symm⟩
  intro H' _ _ _ π' Ω' h' S
  have hS : S = ⋃ n, π' n '' {a | ∃ i : Fin (n - 1), 1 ≤ i.val ∧ a = T _ _ i} := by
    ext A
    simp only [S, hg, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image]
    exact ⟨fun ⟨n, i, hi, h⟩ => ⟨n, _, ⟨i, hi, rfl⟩, h.symm⟩,
      fun ⟨n, a, ⟨i, hi, ha⟩, h⟩ => ⟨n, i, hi, by rw [← h, ha]⟩⟩
  rw [hS, show (k : ℝ) * π / ℓ = π * k / ℓ by ring]
  exact hgns.exists_pair_transfer h' _ hM hN hMf hMh hτ hle hNf hNh hd

end HeckeAlgebraB
