import Canon.Lemmas.BMW.MarkovFactor
import Canon.Lemmas.BMW.MarkovModel.Star
import Canon.Lemmas.BMW.MarkovModel.Quotient
import Canon.Lemmas.VonNeumann.TracialAF.Model

/-!
# The subfactor of a model with positive trace

A model of the tower of Birman–Murakami–Wenzl algebras that is the union of its levels and has a
positive trace is represented faithfully on the Hilbert space of the trace; the weak closure is
the hyperfinite factor of type II₁, and the generators of positive index give a subfactor of
finite index.

## Main results

* `BMW.StarMarkovModel.exists_subfactor`: the representation and the subfactor.
-/

open scoped InnerProductSpace ComplexOrder

namespace BMW

namespace StarMarkovModel

open BWMAlgebra BWMAlgebra.Sequence

variable {r q : ℂˣ} {B : Type} [Ring B] [Algebra ℂ B] [StarRing B] [StarModule ℂ B]
  (M : StarMarkovModel r q B)

/-- **The subfactor of a model.** If a model is the union of its levels, its trace is positive
and the loop value is a real number `x` with `x ≠ 0` and `x² ≠ 1`, then the representation on the
Hilbert space of the trace is faithful, the weak closure of the union of the levels is the
hyperfinite factor of type II₁, and the smallest von Neumann algebra that contains the generators
of positive index is a subfactor of finite index. -/
theorem exists_subfactor (x : ℝ) (hx : loopValue (r : ℂ) q = (x : ℂ)) (hx0 : x ≠ 0)
    (hx1 : x ^ 2 ≠ 1) (hall : ∀ b : B, ∃ n, b ∈ M.level n)
    (hpos : ∀ n, ∀ a ∈ M.level n, 0 ≤ (M.tr (star a * a)).re) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (ρ : B →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H) (N P : VonNeumannAlgebra H),
      (∀ b, ⟪Ω, ρ b Ω⟫_ℂ = M.tr b) ∧ Function.Injective ρ ∧
      (Submodule.span ℂ {v : H | ∃ b, v = ρ b Ω}).topologicalClosure = ⊤ ∧
      ContinuousLinearMapWOT.ofCLM '' (N : Set (H →L[ℂ] H)) =
        closure (ContinuousLinearMapWOT.ofCLM '' Set.range ρ) ∧
      N.IsHyperfiniteB ∧ N.IsIIOneFactor ∧
      (∀ i, 1 ≤ i → ρ (M.G i) ∈ P ∧ ρ (M.E i) ∈ P) ∧
      (∀ Q : VonNeumannAlgebra H, (∀ i, 1 ≤ i → ρ (M.G i) ∈ Q ∧ ρ (M.E i) ∈ Q) → P ≤ Q) ∧
      P.IsIIOneFactor ∧ Subfactor.IsSubfactor P N ∧
      VonNeumannAlgebra.jonesIndex P N = ENNReal.ofReal (x ^ 2) := by
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx0
  have hE : ∀ i, M.E i * M.E i = (x : ℂ) • M.E i := fun i => by
    rw [← hx]
    exact (M.relations (i + 2)).e_mul_e ⟨i, by omega⟩
  have hnn : ∀ a, 0 ≤ M.tr (star a * a) := by
    intro a
    obtain ⟨n, hn⟩ := hall a
    have him : (M.tr (star a * a)).im = 0 := by
      have h := congrArg Complex.im (M.tr_star (star a * a))
      simp only [star_mul, star_star, Complex.star_def, Complex.conj_im] at h
      linarith
    exact Complex.nonneg_iff.2 ⟨hpos n a hn, him.symm⟩
  set S : Set B := Set.range (fun i => (M.G i : B)) ∪ Set.range fun i => (x : ℂ)⁻¹ • M.E i
  have hgen : Algebra.adjoin ℂ S = ⊤ := by
    refine eq_top_iff.2 fun b _ => ?_
    obtain ⟨n, hn⟩ := hall b
    refine Algebra.adjoin_le ?_ hn
    rintro _ (⟨i, -, rfl⟩ | ⟨i, -, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)
    · have h : (x : ℂ)⁻¹ • M.E i ∈ Algebra.adjoin ℂ S := Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)
      have h' := Subalgebra.smul_mem _ h (x : ℂ)
      rwa [smul_smul, mul_inv_cancel₀ hxC, one_smul] at h'
  have hS : ∀ a ∈ S, star a * a * (star a * a) = star a * a := by
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · simp [M.star_G]
    · have h : star ((x : ℂ)⁻¹ • M.E i) = (x : ℂ)⁻¹ • M.E i := by
        rw [star_smul, M.star_E, Complex.star_def, map_inv₀, Complex.conj_ofReal]
      have h2 : (x : ℂ)⁻¹ • M.E i * ((x : ℂ)⁻¹ • M.E i) = (x : ℂ)⁻¹ • M.E i := by
        rw [smul_mul_smul_comm, hE, smul_smul, mul_assoc, inv_mul_cancel₀ hxC, mul_one]
      rw [h, h2, h2]
  obtain ⟨K, _, _, _, D, π, hπsurj, hπtr, hfaith⟩ := TracialData.exists_starAlgHom_of_tracial
    M.tr M.tr_one M.tr_mul_comm M.tr_star hnn S hgen hS
  let G' : ℕ → (D.alg)ˣ := fun i => Units.map (π : B →* D.alg) (M.G i)
  let E' : ℕ → D.alg := fun i => π (M.E i)
  have hrel : ∀ n, Relations r (x : ℂ) ((q : ℂ)⁻¹ - q) (fun i : Fin (n - 1) => G' i)
      (fun i => E' i) := fun n => by
    rw [← hx]
    exact (M.relations n).map π.toAlgHom
  have hG' : ∀ i, star (G' i : D.alg) = (((G' i)⁻¹ : (D.alg)ˣ) : D.alg) := fun i => by
    show star (π (M.G i)) = π ((M.G i)⁻¹ : Bˣ)
    rw [← map_star, M.star_G]
  have hE' : ∀ i, star (E' i) = E' i := fun i => by
    show star (π (M.E i)) = π (M.E i)
    rw [← map_star, M.star_E]
  have hgens : ∀ n, gens (R := ℂ) G' E' (Set.Iio n) = (M.level (n + 1)).map π.toAlgHom := by
    intro n
    rw [show M.level (n + 1) = BMW.levelOf M.G M.E (n + 1) from rfl, BMW.levelOf,
      AlgHom.map_adjoin, Set.image_union, Set.image_image, Set.image_image,
      show {i | i + 1 < n + 1} = Set.Iio n by ext i; simp]
    rfl
  have hmark : ∀ n, ∀ w ∈ gens (R := ℂ) G' E' (Set.Iio n),
      D.tr (w * G' n) = (r : ℂ) / loopValue (r : ℂ) q * D.tr w ∧
      D.tr (w * E' n) = (x : ℂ)⁻¹ * D.tr w := by
    intro n w hw
    rw [hgens] at hw
    obtain ⟨a, ha, rfl⟩ := hw
    constructor
    · show D.tr (π a * π (M.G n)) = _ * D.tr (π a)
      rw [← map_mul, hπtr, hπtr, M.tr_mul_G n a ha]
    · show D.tr (π a * π (M.E n)) = _ * D.tr (π a)
      rw [← map_mul, hπtr, hπtr, M.tr_mul_E n a ha, hx]
  have hall' : ∀ a : D.alg, a ∈ starGens G' E' Set.univ := by
    intro a
    obtain ⟨b, rfl⟩ := hπsurj a
    obtain ⟨n, hn⟩ := hall b
    refine (mem_starGens_iff hrel hG' hE').2 (gens_mono (Set.subset_univ (Set.Iio n)) ?_)
    rw [hgens]
    exact ⟨b, M.level_mono (Nat.le_succ n) hn, rfl⟩
  have hmg := fun n w hw => (hmark n w hw).1
  have hme := fun n w hw => (hmark n w hw).2
  refine ⟨D.Space, inferInstance, inferInstance, inferInstance, D.repHom.comp π, D.Ω,
    D.subAlg (starGens G' E' Set.univ), D.subAlg (starGens G' E' (Set.Ici 1)), fun b => ?_,
    fun b c hbc => ?_, ?_, ?_, isHyperfinite hrel hG' hE' _,
    isIIOneFactor hrel hG' hE' hmg hme hx0 hx1 hfaith, fun i hi => ⟨?_, ?_⟩, fun Q hQ => ?_,
    isIIOneFactor_succ hrel hG' hE' hmg hme hx0 hx1 hfaith,
    isSubfactor_succ hrel hG' hE' hmg hme hx0 hx1 hfaith,
    jonesIndex_succ hrel hG' hE' hmg hme hx0 hx1 hfaith⟩
  · exact (D.inner_Ω_rep (π b)).trans (hπtr b)
  · have h0 : D.rep (π (b - c)) = 0 := by
      show (D.repHom.comp π) (b - c) = 0
      rw [map_sub, hbc, sub_self]
    obtain ⟨n, hn⟩ := hall (b - c)
    refine sub_eq_zero.1 (M.nondegenerate n _ hn fun d _ => ?_)
    rw [← hπtr, ← D.inner_Ω_rep, map_mul, D.rep_mul, h0, mul_zero]
    simp
  · refine eq_top_iff.2 fun ξ _ => ?_
    refine closure_mono ?_ (D.denseRange_vec ξ)
    rintro _ ⟨a, rfl⟩
    obtain ⟨b, rfl⟩ := hπsurj a
    exact Submodule.subset_span ⟨b, (D.rep_Ω (π b)).symm⟩
  · have hA : ((starGens G' E' Set.univ).map D.repHom : Set (D.Space →L[ℂ] D.Space)) =
        Set.range (D.repHom.comp π) := by
      ext y
      constructor
      · intro hy
        obtain ⟨a, -, rfl⟩ := StarSubalgebra.mem_map.mp hy
        obtain ⟨b, rfl⟩ := hπsurj a
        exact ⟨b, rfl⟩
      · rintro ⟨b, rfl⟩
        exact StarSubalgebra.mem_map.mpr ⟨π b, hall' _, rfl⟩
    rw [← hA, ← Bicommutant.image_ofCLM_centralizer_centralizer]
    congr 1
    ext y
    exact ⟨fun hy => VonNeumannAlgebra.mem_centralizer_centralizer_of_mem_bicommutant hy,
      fun hy => VonNeumannAlgebra.mem_bicommutant_iff.2 fun g hg => hy g fun a ha => hg a ha⟩
  · exact TracialData.rep_mem_subAlg (StarAlgebra.subset_adjoin ℂ _ (Or.inl ⟨i, hi, rfl⟩))
  · exact TracialData.rep_mem_subAlg (StarAlgebra.subset_adjoin ℂ _ (Or.inr ⟨i, hi, rfl⟩))
  · refine VonNeumannAlgebra.bicommutant_le fun y hy => ?_
    obtain ⟨a, ha, rfl⟩ := StarSubalgebra.mem_map.mp hy
    refine StarAlgebra.adjoin_le (S := Q.toStarSubalgebra.comap D.repHom) ?_ ha
    rintro _ (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact (hQ i hi).1
    · exact (hQ i hi).2

end StarMarkovModel

end BMW
