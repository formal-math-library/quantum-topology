import Canon.BMW.RootOfUnity.Statements
import Canon.Lemmas.BMW.MarkovModel.Assembly
import Canon.Lemmas.BMW.MarkovModel.Positive
import Canon.Lemmas.BMW.MarkovModel.RootOfUnity

/-!
# Wenzl's subfactors of types B, C and D: proof
-/

open scoped InnerProductSpace ComplexConjugate

namespace BWMAlgebra

open BMW BMW.Residues

-- the inner product of the Hilbert space, as in the statement
attribute [local instance 2000] InnerProductSpace.toInner

variable {q r : ℂˣ}

/-- The standard map of the tower commutes with the unitary adjoints of the two levels. -/
theorem incl_adjoint {n : ℕ}
    {st : BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n →
      BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n}
    {st' : BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) (n + 1) →
      BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) (n + 1)}
    (h : IsUnitaryAdjoint r q n st) (h' : IsUnitaryAdjoint r q (n + 1) st')
    (x : BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n) :
    incl r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) (Nat.le_succ n) (st x) =
      st' (incl r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) (Nat.le_succ n) x) := by
  have hsc : ∀ {m : ℕ} {s : BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) m →
      BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) m}, IsUnitaryAdjoint r q m s →
      (∀ a b, s (a + b) = s a + s b) ∧ ∀ c : ℂ, s (algebraMap ℂ _ c) = algebraMap ℂ _ (conj c) := by
    intro m s hs
    have hadd : ∀ a b, s (a + b) = s a + s b := fun a b => by simpa using hs.map_add_smul 1 a b
    have h0 : s 0 = 0 := by simpa using hadd 0 0
    have h1 : s 1 = 1 := by
      have h2 := hs.map_mul (s 1) 1
      rw [mul_one, hs.involutive, mul_one] at h2
      exact h2.symm
    refine ⟨hadd, fun c => ?_⟩
    have h2 := hs.map_add_smul c 0 1
    rw [zero_add, h0, zero_add, h1] at h2
    rw [Algebra.algebraMap_eq_smul_one, h2, Algebra.algebraMap_eq_smul_one]
  induction x using induction r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) with
  | halg c => rw [(hsc h).2, AlgHom.commutes, AlgHom.commutes, (hsc h').2]
  | hg i => rw [h.map_g, incl_g_inv, incl_g, h'.map_g]
  | hginv i => rw [← h.map_g, h.involutive, incl_g, h.map_g, incl_g_inv, ← h'.map_g, h'.involutive]
  | he i => rw [h.map_e, incl_e, h'.map_e]
  | hadd x y hx hy => rw [(hsc h).1, map_add, map_add, hx, hy, (hsc h').1]
  | hmul x y hx hy => rw [h.map_mul, map_mul, map_mul, hx, hy, h'.map_mul]

/-- **Wenzl's subfactors of types `B`, `C` and `D`** from the Birman–Murakami–Wenzl algebras at
roots of unity.

Route: Wenzl proves positivity and the structure of the quotients by path representations and
the quantum dimensions of the orthogonal and symplectic groups, and obtains the factor and the
index from the connectedness and periodicity of the Bratteli diagram.  The trace exists by
Kauffman's invariant (`BWMAlgebra.exists_isMarkovTrace`) and is unique by its rules
(`BWMAlgebra.IsMarkovTrace.eq`).  Its quotients form a model
(`BWMAlgebra.IsMarkovTrace.exists_starMarkovModel`), where walk projections built along the tower
from the spectral measures of the Jucys–Murphy elements give positivity
(`BMW.StarMarkovModel.tr_star_mul_self_nonneg`) and the Bratteli diagram
(`BMW.MarkovModel.isBratteliDiagram_level`), for the walk graphs of the diagrams in the alcove
with their quantum dimensions (`BMW.Orthogonal.walkGraph`, `BMW.Symplectic.walkGraph`).  These
are the fusion graphs (`BWMAlgebra.fusionAdj_orthogonal`, `BWMAlgebra.fusionAdj_symplectic`).
Departure: the factor, the subfactor and the index `x²` are found without the diagram, from the
shift by crossings and the product rule of the trace (`BMW.StarMarkovModel.exists_subfactor`); the
bound on `ℓ` is `2 m + 6`. -/
theorem wenzl_subfactor_types_BCD_proved (t : ClassicalGroup) (hm : 3 ≤ t.2)
    (ht : t.1 = true → Even t.2) :
    ∃ bound : ℕ, ∀ ℓ : ℕ, bound < ℓ → (t.1 = true → Even ℓ) →
    ∀ q r : ℂˣ, (q : ℂ) = Complex.exp (Real.pi * Complex.I / ℓ) → r = t.parameter q →
    loopValue (r : ℂ) q ≠ 0 ∧
    ∃ (tr : ∀ n : ℕ, BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n →ₗ[ℂ] ℂ)
      (st : ∀ n : ℕ, BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n →
        BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n),
      IsMarkovTrace r q tr ∧ (∀ tr', IsMarkovTrace r q tr' → tr' = tr) ∧
      (∀ n, IsUnitaryAdjoint r q n (st n)) ∧
      (∀ n a, 0 ≤ (tr n (st n a * a)).re ∧ (tr n (st n a * a)).im = 0) ∧
      (∀ (n : ℕ) (ι : BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n →ₐ[ℂ]
          BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) (n + 1)),
        (∀ i : Fin (n - 1),
          ι (g r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) i) =
              g r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q)
                (Fin.castLE (Nat.sub_le_sub_right n.le_succ 1) i) ∧
            ι (e r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) i) =
              e r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q)
                (Fin.castLE (Nat.sub_le_sub_right n.le_succ 1) i)) →
        ∀ a, (∀ b, tr n (a * b) = 0) ↔ ∀ b, tr (n + 1) (ι a * b) = 0) ∧
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (π : ∀ n : ℕ, BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n →ₐ[ℂ] (H →L[ℂ] H))
        (Ω : H) (M P : VonNeumannAlgebra H),
        (∃ j : ∀ n, BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n →ₐ[ℂ]
            BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) (n + 1),
          (∀ n (i : Fin (n - 1)),
            j n (g r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) i) =
                g r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q)
                  (Fin.castLE (Nat.sub_le_sub_right n.le_succ 1) i) ∧
              j n (e r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) i) =
                e r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q)
                  (Fin.castLE (Nat.sub_le_sub_right n.le_succ 1) i)) ∧
          Subfactor.IsTowerGNS j st tr π Ω) ∧
        (∀ n, Subfactor.IsRadicalCStarQuotient (tr n) (st n) (π n)) ∧
        ContinuousLinearMapWOT.ofCLM '' (M : Set (H →L[ℂ] H)) =
          closure (ContinuousLinearMapWOT.ofCLM '' ⋃ n, ((π n).range : Set (H →L[ℂ] H))) ∧
        M.IsHyperfiniteB ∧ M.IsIIOneFactor ∧
        P.IsGeneratedBy {x | ∃ (n : ℕ) (i : Fin (n - 1)), 1 ≤ i.val ∧
          (x = π n (g r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) i :
              BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n) ∨
            x = π n (e r _ _ i))} ∧
        P.IsIIOneFactor ∧ Subfactor.IsSubfactor P M ∧ VonNeumannAlgebra.jonesIndex P M ≠ ⊤ ∧
        Subfactor.IsBratteliDiagram (fun n => (π n).range) (fusionLevel t ℓ)
          (fun lam mu => {nu | FusionAdj t ℓ lam nu}.indicator (fun _ => 1) mu) := by
  have ht' : t = .orthogonal t.2 ∨ ∃ k, t.2 = 2 * k ∧ t = .symplectic (2 * k) := by
    rcases t with ⟨_ | _, m, he⟩
    · exact Or.inl rfl
    · obtain ⟨k, rfl⟩ := even_iff_two_dvd.1 (ht rfl)
      exact Or.inr ⟨k, rfl, rfl⟩
  refine ⟨2 * t.2 + 6, fun ℓ hℓ heven q r hq₀ hr => ?_⟩
  have hq := hq₀.trans (exp_pi_mul_I_div ℓ)
  obtain ⟨hrc, hx, hx1, Γ, φ, hΓ, hφ, hφ0, hadj⟩ := exists_walkGraph t t.2 hm ht' hℓ
    heven hq hr
  have hqc := conj_of_eq_exp hq
  have hη : BMW.eta q ≠ 0 := sub_inv_ne_zero (by omega) hq
  refine ⟨hx, ?_⟩
  obtain ⟨tr, st, htr, huniq, hst, hpos, hrad, H, _, _, _, π, Ω, M, P, hincl, hstar, hΩ, hcyc,
      hker, hfin, hclos, hhyp, hfac, hPmem, hPmin, hPfac, hsub, hindex, hbr⟩ :=
    exists_positive_markovTrace hrc hqc hη hx hx1 fun B _ _ _ _ M =>
      ⟨fun n a ha => (M.tr_star_mul_self_nonneg Γ hΓ hx hη hrc hqc ha).1,
        isBratteliDiagram_fusion M.toMarkovModel Γ hx hη φ hφ hφ0 hadj⟩
  refine ⟨tr, st, htr, huniq, hst, hpos, fun n ι hι a => ?_, H, inferInstance, inferInstance,
    inferInstance, π, Ω, M, P,
    ⟨fun n => incl r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) (Nat.le_succ n),
      fun n i => ⟨incl_g .., incl_e ..⟩, fun n => (hst n).map_add_smul, fun n => (hst n).map_mul,
      fun n => (hst n).involutive, fun n => incl_adjoint (hst n) (hst (n + 1)), hincl, hstar,
      hΩ, hcyc⟩,
    fun n => ⟨(hst n).map_add_smul, (hst n).map_mul, (hst n).involutive, hpos n, hker n, hstar n,
      hfin n⟩, hclos, hhyp, hfac,
    ⟨?_, fun Q hQ => hPmin Q fun n i hi => ⟨hQ ⟨n, i, hi, Or.inl rfl⟩, hQ ⟨n, i, hi, Or.inr rfl⟩⟩⟩,
    hPfac, hsub, hindex, hbr⟩
  · rw [show ι = incl r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) (Nat.le_succ n) from algHom_ext
        (fun i => by rw [(hι i).1, incl_g]) fun i => by rw [(hι i).2, incl_e]]
    exact hrad n a
  · rintro x ⟨n, i, hi, rfl | rfl⟩
    exacts [(hPmem n i hi).1, (hPmem n i hi).2]

end BWMAlgebra
