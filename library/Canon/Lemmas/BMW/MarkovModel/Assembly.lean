import Canon.BMW.RootOfUnity
import Canon.Lemmas.BMW.MarkovModel.Subfactor
import Canon.Lemmas.BMW.MinusTraceComm
import Canon.Lemmas.Subfactor.BratteliDiagramMap

/-!
# The Markov trace on the Hilbert space of its tower

For `r`, `q` of modulus one such that every model of the tower has a positive trace and a given
Bratteli diagram, the algebras `C_n(r, q)` have exactly one Markov trace, it is positive, and its
representation gives a subfactor of the hyperfinite factor of type II₁, of finite index.

## Main results

* `BWMAlgebra.conj_loopValue`: the loop value is real.
* `BWMAlgebra.exists_positive_markovTrace`: the trace and its representation.
-/

open scoped InnerProductSpace ComplexConjugate

namespace BWMAlgebra

variable {r q : ℂˣ}

/-- For parameters of modulus one the loop value is real. -/
theorem conj_loopValue (hr : conj (r : ℂ) = (r : ℂ)⁻¹) (hqc : conj (q : ℂ) = (q : ℂ)⁻¹) :
    conj (loopValue (r : ℂ) q) = loopValue (r : ℂ) q := by
  simp only [loopValue, map_add, map_div₀, map_sub, map_inv₀, hr, hqc, map_one, inv_inv]
  rw [← neg_sub (r : ℂ), ← neg_sub (q : ℂ), neg_div_neg_eq]

/-- **The positive Markov trace and its representation.** -/
theorem exists_positive_markovTrace (hr : conj (r : ℂ) = (r : ℂ)⁻¹)
    (hqc : conj (q : ℂ) = (q : ℂ)⁻¹) (hq : (q : ℂ) - (q : ℂ)⁻¹ ≠ 0)
    (hd : loopValue (r : ℂ) q ≠ 0) (hd1 : loopValue (r : ℂ) q ^ 2 ≠ 1)
    {ι : Type*} {V : ℕ → Set ι} {mult : ι → ι → ℕ}
    (hmodel : ∀ (B : Type) [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
      (M : BMW.StarMarkovModel r q B),
      (∀ n, ∀ a ∈ M.level n, 0 ≤ (M.tr (star a * a)).re) ∧
        Subfactor.IsBratteliDiagram M.level V mult) :
    ∃ (tr : ∀ n : ℕ, BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n →ₗ[ℂ] ℂ)
      (st : ∀ n : ℕ, BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n → BWMAlgebra ℂ r
          (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n),
      IsMarkovTrace r q tr ∧ (∀ tr', IsMarkovTrace r q tr' → tr' = tr) ∧
      (∀ n, IsUnitaryAdjoint r q n (st n)) ∧
      (∀ n a, 0 ≤ (tr n (st n a * a)).re ∧ (tr n (st n a * a)).im = 0) ∧
      (∀ n a, (∀ b, tr n (a * b) = 0) ↔
        ∀ b, tr (n + 1) (incl r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) (Nat.le_succ n) a * b) = 0) ∧
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (π : ∀ n : ℕ, BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n →ₐ[ℂ] (H →L[ℂ] H))
            (Ω : H)
        (M P : VonNeumannAlgebra H),
        (∀ n a, π (n + 1) (incl r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) (Nat.le_succ n) a) = π n a)
            ∧
        (∀ n a, π n (st n a) = star (π n a)) ∧
        (∀ n a, ⟪Ω, π n a Ω⟫_ℂ = tr n a) ∧
        (Submodule.span ℂ {v : H | ∃ n a, v = π n a Ω}).topologicalClosure = ⊤ ∧
        (∀ n a, π n a = 0 ↔ ∀ b, tr n (a * b) = 0) ∧
        (∀ n, FiniteDimensional ℂ (π n).range) ∧
        ContinuousLinearMapWOT.ofCLM '' (M : Set (H →L[ℂ] H)) =
          closure (ContinuousLinearMapWOT.ofCLM '' ⋃ n, ((π n).range : Set (H →L[ℂ] H))) ∧
        M.IsHyperfiniteB ∧ M.IsIIOneFactor ∧
        (∀ (n : ℕ) (i : Fin (n - 1)), 1 ≤ i.val →
          π n (g r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) i : BWMAlgebra ℂ r (loopValue (r : ℂ) q)
              ((q : ℂ)⁻¹ - q) n) ∈ P ∧ π n (e r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) i) ∈ P) ∧
        (∀ Q : VonNeumannAlgebra H, (∀ (n : ℕ) (i : Fin (n - 1)), 1 ≤ i.val →
          π n (g r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) i : BWMAlgebra ℂ r (loopValue (r : ℂ) q)
              ((q : ℂ)⁻¹ - q) n) ∈ Q ∧ π n (e r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) i) ∈ Q) → P ≤
              Q) ∧
        P.IsIIOneFactor ∧ Subfactor.IsSubfactor P M ∧ VonNeumannAlgebra.jonesIndex P M ≠ ⊤ ∧
        Subfactor.IsBratteliDiagram (fun n => (π n).range) V mult := by
  obtain ⟨tr, h⟩ := exists_isMarkovTrace r q hq hd
  obtain ⟨B, _, _, _, _, M, p, hpf, hpg, hpe, hptr, hpstar, hp0, hprange, hpall⟩ :=
    h.exists_starMarkovModel hr hqc hq hd
  obtain ⟨hpos, hbr⟩ := hmodel B M
  have hall : ∀ b : B, ∃ n, b ∈ M.level n := fun b => by
    obtain ⟨n, a, rfl⟩ := hpall b
    exact ⟨n, hprange n ▸ ⟨a, rfl⟩⟩
  have hdre : loopValue (r : ℂ) q = (((loopValue (r : ℂ) q).re : ℝ) : ℂ) :=
    (Complex.conj_eq_iff_re.1 (conj_loopValue hr hqc)).symm
  obtain ⟨H, _, _, _, ρ, Ω, N, P, hΩ, hinj, hcyc, hN, hhyp, hfac, hPmem, hPmin, hPfac, hsub,
      hindex⟩ := M.exists_subfactor (loopValue (r : ℂ) q).re hdre
    (fun h0 => hd (by rw [hdre, h0, Complex.ofReal_zero]))
    (fun h1 => hd1 (by rw [hdre, ← Complex.ofReal_pow, h1, Complex.ofReal_one])) hall hpos
  have hsame : ∀ n a, (∀ b, tr n (a * b) = 0) ↔ ∀ b, tr n (b * a) = 0 := fun n a =>
    ⟨fun hab b => (h.map_mul_comm n b a).trans (hab b),
      fun hab b => (h.map_mul_comm n a b).trans (hab b)⟩
  let π : ∀ n : ℕ, BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n →ₐ[ℂ] (H →L[ℂ] H) := fun
      n =>
    ρ.toAlgHom.comp (p n)
  have hrange : ∀ n, (π n).range = (M.level n).map ρ.toAlgHom := fun n => by
    rw [AlgHom.range_comp, hprange]
  refine ⟨tr, adjointMap hr hqc hq, h, fun tr' h' => h'.eq h,
    fun n => ⟨fun c a b => by rw [adjointMap_add, adjointMap_smul], adjointMap_mul hr hqc hq,
      adjointMap_adjointMap hr hqc hq, adjointMap_g hr hqc hq, adjointMap_e hr hqc hq⟩,
    fun n a => ?_, fun n a => ?_, H, inferInstance, inferInstance, inferInstance, π, Ω, N, P,
    fun n a => congrArg ρ (hpf n a), fun n a => ?_, fun n a => ?_, ?_, fun n a => ?_,
    fun n => ?_, ?_, hhyp, hfac, fun n i hi => ⟨?_, ?_⟩, fun Q hQ => hPmin Q fun i hi => ?_,
    hPfac, hsub, hindex ▸ ENNReal.ofReal_ne_top, ?_⟩
  · have hb : tr n (adjointMap hr hqc hq n a * a) = M.tr (star (p n a) * p n a) := by
      rw [← hpstar, ← map_mul, hptr]
    rw [hb]
    refine ⟨hpos n _ (hprange n ▸ ⟨a, rfl⟩), ?_⟩
    have h1 := congrArg Complex.im (M.tr_star (star (p n a) * p n a))
    simp only [star_mul, star_star, Complex.star_def, Complex.conj_im] at h1
    linarith
  · rw [hsame, hsame, ← hp0, ← hp0, hpf]
  · show ρ (p n _) = star (ρ (p n a))
    rw [hpstar, map_star]
  · exact (hΩ (p n a)).trans (hptr n a)
  · rw [← hcyc]
    congr 2
    ext v
    refine ⟨fun ⟨n, a, hv⟩ => ⟨p n a, hv⟩, fun ⟨b, hv⟩ => ?_⟩
    obtain ⟨n, a, rfl⟩ := hpall b
    exact ⟨n, a, hv⟩
  · rw [hsame, ← hp0]
    exact (injective_iff_map_eq_zero' ρ).1 hinj _
  · have := M.finite n
    rw [hrange]
    exact Module.Finite.equiv ((M.level n).equivMapOfInjective ρ.toAlgHom hinj).toLinearEquiv
  · rw [hN]
    congr 2
    ext y
    simp only [Set.mem_range, Set.mem_iUnion, SetLike.mem_coe, AlgHom.mem_range]
    constructor
    · rintro ⟨b, rfl⟩
      obtain ⟨n, a, rfl⟩ := hpall b
      exact ⟨n, a, rfl⟩
    · rintro ⟨n, a, rfl⟩
      exact ⟨p n a, rfl⟩
  · show ρ (p n _) ∈ P
    rw [hpg]
    exact (hPmem i.val hi).1
  · show ρ (p n _) ∈ P
    rw [hpe]
    exact (hPmem i.val hi).2
  · have h2 := hQ (i + 2) ⟨i, by omega⟩ hi
    change ρ (p (i + 2) _) ∈ Q ∧ ρ (p (i + 2) _) ∈ Q at h2
    rwa [hpg, hpe] at h2
  · simp only [hrange]
    exact hbr.map hinj

end BWMAlgebra
