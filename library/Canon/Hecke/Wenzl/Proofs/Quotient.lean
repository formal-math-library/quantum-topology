import Canon.Hecke.Wenzl.Statements
import Canon.Lemmas.Hecke.Bead.MarkovWeight
import Canon.Lemmas.Hecke.Bead.Quotient
import Canon.Lemmas.Hecke.TraceRadical

/-!
# The tower of the Hecke algebras modulo the radical of the Markov trace: proof
-/

open scoped Real ComplexOrder

namespace HeckeAlgebraB

/-- A functional that is nonnegative on every `star a * a` and real at the unit sends adjoints to
conjugates, by polarisation at `1 + a` and `1 + i a`. -/
private theorem apply_star_of_nonneg {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] (τ : A →ₗ[ℂ] ℂ) (hpos : ∀ b, 0 ≤ τ (star b * b)) (h1 : τ 1 = 1) (a : A) :
    τ (star a) = (starRingEnd ℂ) (τ a) := by
  have key : ∀ b : A, (τ b + τ (star b)).im = 0 := fun b => by
    have h := (Complex.nonneg_iff.1 (hpos (1 + b))).2
    have hb := (Complex.nonneg_iff.1 (hpos b)).2
    simp only [star_add, star_one, add_mul, mul_add, one_mul, mul_one, map_add, h1,
      Complex.add_im, Complex.one_im] at h ⊢
    linarith
  have h₂ := key (Complex.I • a)
  have h₁ := key a
  simp only [star_smul, Complex.star_def, Complex.conj_I, map_smul, smul_eq_mul, Complex.add_im,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im] at h₁ h₂
  apply Complex.ext <;> simp only [Complex.conj_re, Complex.conj_im] <;> linarith

/-- Proof of `HeckeAlgebraB.radical_quotient_tower_of_root`.

Route: the source cites Jones (Ann. of Math. 126, 1987) for the existence and uniqueness of the
Markov trace (`HeckeAlgebraB.Bead.existsUnique_markovTrace`) and Wenzl (Invent. Math. 92, 1988) for
its representation as a sum over `(k, ℓ)`-diagrams. Here the trace is the weighted trace of the
unitary representation on paths of bead configurations, which are these diagrams
(`HeckeAlgebraB.Bead.isOcneanuTrace_trace`). The Jucys–Murphy elements separate the paths, so the
representation is onto the matrices that respect the ends of the paths
(`HeckeAlgebraB.Bead.blocks_surjective`), which gives the products of matrix algebras
(`HeckeAlgebraB.Bead.exists_star_blocks`); the maps between them and the traces on them are those
induced by the inclusions and by the trace.

Departure: the source compares the radical with the null space by the Cauchy–Schwarz inequality.
Here the weights are positive, and both are the kernel of this representation
(`HeckeAlgebraB.Bead.radical_iff`, `HeckeAlgebraB.Bead.null_iff`). -/
theorem radical_quotient_tower_of_root_proved (k ℓ : ℕ) (hk : 2 ≤ k) (hkl : k < ℓ) (q : ℂ)
    (hq : q = Complex.exp (2 * π * Complex.I / ℓ)) :
    let ι := fun n => DirectLimit.Algebra.of (HeckeAlgebraB ℂ (q - 1) q)
      (fun _ _ h => incl (q - 1) q h) n
    let g : ∀ n, Fin (n - 1) → HeckeAlgebraB ℂ (q - 1) q n :=
      fun n i => q • 1 - (1 + q) • idem q i
    let η : ℂ := (q - q ^ k) / ((1 + q) * (1 - q ^ k))
    let qInt : ℕ → ℝ := fun m => Real.sin (m * π / ℓ) / Real.sin (π / ℓ)
    η = ((qInt (k - 1) / (qInt 2 * qInt k) : ℝ) : ℂ) ∧
    (∀ n, ∃! s : HeckeAlgebraB ℂ (q - 1) q n → HeckeAlgebraB ℂ (q - 1) q n,
      IsStarStructure q s) ∧
    (∃! tr : DirectLimit (HeckeAlgebraB ℂ (q - 1) q) (fun _ _ h => incl (q - 1) q h) →ₗ[ℂ] ℂ,
      IsMarkovTrace q tr ∧ tr (ι 2 (idem q 0)) = η) ∧
    ∀ (s : ∀ n, HeckeAlgebraB ℂ (q - 1) q n → HeckeAlgebraB ℂ (q - 1) q n)
      (tr : DirectLimit (HeckeAlgebraB ℂ (q - 1) q) (fun _ _ h => incl (q - 1) q h) →ₗ[ℂ] ℂ),
      (∀ n, IsStarStructure q (s n)) → IsMarkovTrace q tr →
      tr (ι 2 (idem q 0)) = η →
      (∀ (n : ℕ) (i : Fin (n - 1)),
        s n (g _ i) * g _ i = 1 ∧ g _ i * s n (g _ i) = 1 ∧
          idem q i * idem q i = idem q i) ∧
      (∀ n x, s (n + 1) (incl (q - 1) q n.le_succ x) = incl (q - 1) q n.le_succ (s n x)) ∧
      (∀ n,
        (∃ I : TwoSidedIdeal (HeckeAlgebraB ℂ (q - 1) q n),
          (I : Set (HeckeAlgebraB ℂ (q - 1) q n)) = traceRadical q k n ∧
            ∀ x ∈ I, s n x ∈ I) ∧
        (∀ x, x ∈ traceRadical q k n ↔ tr (ι n (s n x * x)) = 0) ∧
        (∀ x, x ∈ traceRadical q k n ↔
          incl (q - 1) q n.le_succ x ∈ traceRadical q k (n + 1))) ∧
      ∃ (m : ℕ → ℕ) (d : ∀ n, Fin (m n) → ℕ)
        (φ : ∀ n, HeckeAlgebraB ℂ (q - 1) q n →ₐ[ℂ] MultiMatrixAlgebra (d n)),
        (∀ n, Function.Surjective (φ n) ∧
          (∀ x, φ n x = 0 ↔ x ∈ traceRadical q k n) ∧
          ∀ x, φ n (s n x) = star (φ n x)) ∧
        (∀ n, ∃ ψ : MultiMatrixAlgebra (d n) →ₐ[ℂ] MultiMatrixAlgebra (d (n + 1)),
          Function.Injective ψ ∧ (∀ a, ψ (star a) = star (ψ a)) ∧
            ∀ x, ψ (φ n x) = φ (n + 1) (incl (q - 1) q n.le_succ x)) ∧
        ∀ n, ∃ τ : MultiMatrixAlgebra (d n) →ₗ[ℂ] ℂ,
          (∀ x, τ (φ n x) = tr (ι n x)) ∧ τ.IsFaithfulTracialState := by
  intro ι g η qInt
  have : NeZero ℓ := ⟨by omega⟩
  obtain rfl : q = Bead.root ℓ := hq.trans Bead.exp_eq_root
  have hl : 3 ≤ ℓ := by omega
  have hk1 : 1 ≤ k := by omega
  have hone := Bead.one_add_root_ne_zero (l := ℓ) hl
  have hg : ∀ (n : ℕ) (i : Fin (n - 1)),
      g n i = T (Bead.root ℓ - 1) (Bead.root ℓ) i := fun n i => by
    simp only [g, idem, smul_smul, mul_inv_cancel₀ hone, one_smul, sub_sub_cancel]
  have hlr : (3 : ℝ) ≤ ℓ := by exact_mod_cast hl
  have hsin : Real.sin (π / ℓ) ≠ 0 := by
    refine (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
    rw [div_lt_iff₀ (by linarith)]
    nlinarith [Real.pi_pos]
  refine ⟨?_, fun n => ⟨Bead.conjStar hl n, ?_, fun s hs => funext (Bead.eq_conjStar hl hs)⟩,
    Bead.existsUnique_markovTrace hl hk1 hkl, ?_⟩
  · rw [show η = _ from Bead.eta_eq_sin hl hk1 hkl]
    congr 1
    simp only [qInt]
    rw [Nat.cast_two, show (2 : ℝ) * π / ℓ = 2 * (π / ℓ) by ring, Real.sin_two_mul,
      mul_comm π ((k - 1 : ℕ) : ℝ), mul_comm π (k : ℝ)]
    field_simp
  · exact ⟨starAnti_add hone _, starAnti_smul hone _, starAnti_mul hone _,
      starAnti_starAnti hone _, starAnti_idem hone _⟩
  intro s tr hs htr hw
  have hseq : ∀ n x, s n x = Bead.conjStar hl n x := fun n => Bead.eq_conjStar hl (hs n)
  have hη := htr.apply_mul_idem hw
  have hrad : ∀ (n : ℕ) x, x ∈ traceRadical (Bead.root ℓ) k n ↔
      Bead.rep hl k n x = 0 := fun n x => by
    rw [← Bead.radical_iff hl hk1 hkl htr.1 htr.2.1 hη, mem_traceRadical_iff hone htr hw]
    simp only [← map_mul]
  refine ⟨fun n i => ⟨?_, ?_, idem_mul_idem_self hone i⟩,
    fun n x => by rw [hseq, hseq, Bead.conjStar, starAnti_incl], fun n => ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hg, hseq, (Bead.conjStar_T_inverse hl i).1]
  · rw [hg, hseq, (Bead.conjStar_T_inverse hl i).2]
  · refine ⟨TwoSidedIdeal.ker (Bead.rep hl k n), ?_, fun x hx => ?_⟩
    · ext x
      rw [SetLike.mem_coe, SetLike.mem_coe, TwoSidedIdeal.mem_ker, hrad]
    · rw [TwoSidedIdeal.mem_ker] at hx ⊢
      rwa [hseq, Bead.rep_conjStar_eq_zero_iff]
  · intro x
    rw [hrad, hseq, map_mul]
    exact (Bead.null_iff hl hk1 hkl htr.1 htr.2.1 hη x).symm
  · intro x
    rw [hrad, hrad, Bead.rep_incl_eq_zero_iff hl hk1 hkl]
  choose m d φ hsurj hker hstar using fun n => Bead.exists_star_blocks hl hk hkl n
  refine ⟨m, d, φ, fun n => ⟨hsurj n, fun x => (hker n x).trans (hrad n x).symm,
    fun x => by rw [hseq, hstar]⟩, fun n => ?_, fun n => ?_⟩
  · set χ := (φ (n + 1)).comp (incl (Bead.root ℓ - 1) (Bead.root ℓ) n.le_succ) with hχ
    have hk0 : ∀ x, φ n x = 0 ↔ χ x = 0 := fun x => by
      rw [hχ, AlgHom.comp_apply, hker, hker, Bead.rep_incl_eq_zero_iff hl hk1 hkl]
    obtain ⟨σ, hσ⟩ := (φ n).toLinearMap.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.2 (hsurj n))
    have hlift : ∀ x, χ (σ (φ n x)) = χ x := fun x => by
      rw [← sub_eq_zero, ← map_sub, ← hk0, map_sub]
      exact sub_eq_zero.2 (LinearMap.congr_fun hσ (φ n x))
    let ψ := AlgHom.ofLinearMap (χ.toLinearMap.comp σ)
      (show χ (σ 1) = 1 by rw [← map_one (φ n), hlift, map_one])
      fun a b => by
        obtain ⟨x, rfl⟩ := hsurj n a
        obtain ⟨y, rfl⟩ := hsurj n b
        show χ (σ _) = χ (σ _) * χ (σ _)
        rw [← map_mul (φ n), hlift, hlift, hlift, map_mul]
    have hψ : ∀ x, ψ (φ n x) = χ x := hlift
    refine ⟨ψ, (injective_iff_map_eq_zero ψ).2 fun a ha => ?_, fun a => ?_, hψ⟩
    · obtain ⟨x, rfl⟩ := hsurj n a
      rw [hψ, ← hk0] at ha
      exact ha
    · obtain ⟨x, rfl⟩ := hsurj n a
      rw [← hstar, hψ, hψ, hχ, AlgHom.comp_apply, AlgHom.comp_apply, ← hstar]
      exact congrArg (φ (n + 1)) (starAnti_incl hone _ _ x).symm
  · have htr0 : ∀ x, φ n x = 0 → tr (ι n x) = 0 := fun x hx => by
      have h := (mem_traceRadical_iff hone htr hw).1 ((hrad n x).2 ((hker n x).1 hx)) 1
      rwa [mul_one] at h
    obtain ⟨σ, hσ⟩ := (φ n).toLinearMap.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.2 (hsurj n))
    set τ := (tr.comp (ι n).toLinearMap).comp σ
    have hτ : ∀ x, τ (φ n x) = tr (ι n x) := fun x => by
      have h0 : φ n (σ (φ n x) - x) = 0 := by
        rw [map_sub]
        exact sub_eq_zero.2 (LinearMap.congr_fun hσ (φ n x))
      have h := htr0 _ h0
      rw [map_sub, map_sub, sub_eq_zero] at h
      exact h
    have htr1 : τ 1 = 1 := by rw [← map_one (φ n), hτ, map_one, htr.1]
    have hcomm : ∀ a b, τ (a * b) = τ (b * a) := fun a b => by
      obtain ⟨x, rfl⟩ := hsurj n a
      obtain ⟨y, rfl⟩ := hsurj n b
      rw [← map_mul (φ n), ← map_mul (φ n), hτ, hτ, map_mul (ι n), map_mul (ι n), htr.2.1]
    have hnonneg : ∀ a, 0 ≤ τ (star a * a) ∧ (τ (star a * a) = 0 → a = 0) := fun a => by
      obtain ⟨x, rfl⟩ := hsurj n a
      rw [← hstar, ← map_mul, hτ,
        show tr (ι n (Bead.conjStar hl n x * x)) = Bead.pathTrace hl k n (Bead.conjStar hl n x * x)
          from Bead.trace_eq_of_markov hl hk1 hkl htr.1 htr.2.1 hη n _]
      exact ⟨Bead.trace_starAnti_mul_self_nonneg hl hk1 hkl x, fun h => (hker n x).2
        ((Bead.trace_starAnti_mul_self_eq_zero_iff hl hk1 hkl x).1 h)⟩
    refine ⟨τ, hτ, htr1, hcomm, fun a => ?_, fun a ha => ?_⟩
    · exact apply_star_of_nonneg τ (fun b => (hnonneg b).1) htr1 a
    · exact lt_of_le_of_ne (hnonneg a).1 fun h => ha ((hnonneg a).2 h.symm)

end HeckeAlgebraB
