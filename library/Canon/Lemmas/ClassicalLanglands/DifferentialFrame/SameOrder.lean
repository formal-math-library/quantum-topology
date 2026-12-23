/-
Differential frames with the same order filtration.
-/
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Holonomic

/-!
# Frames with the same functions and the same orders

Two differential frames of `D` over `R` with the same functions and the same operators of each
order, for example those of two coordinate systems, differ by a change of the variables of the
symbols: the bounds on the characteristic variety of a module are the same for both.

## Main results

* `DifferentialFrame.HasCharDimLE.of_orderLT_eq`.
-/

noncomputable section

open MvPolynomial

universe u v w

namespace DifferentialFrame

variable {R : Type u} {D : Type v} [CommRing R] [Ring D] {n n' : ℕ}
  {Φ : DifferentialFrame R D n} {Ψ : DifferentialFrame R D n'}
  {M : Type w} [AddCommGroup M] [Module D M]

variable (Φ Ψ) in
/-- The symbols for one frame read in the variables of the other. -/
def symbolChange : MvPolynomial (Fin n') R →ₐ[R] MvPolynomial (Fin n) R :=
  aeval fun i => Φ.symbol 1 (Ψ.op i)

variable (hc : Φ.coeff = Ψ.coeff) (ho : ∀ d, Φ.orderLT d = Ψ.orderLT d)

/-- A filtration for one frame as one for the other. -/
def Filtration.ofOrderEq (G : Φ.Filtration M) (ho : ∀ d, Φ.orderLT d = Ψ.orderLT d) :
    Ψ.Filtration M where
  level := G.level
  level_zero := G.level_zero
  mono' := G.mono'
  exhaustive := G.exhaustive
  smul_mem' hP hm := G.smul_mem' (by rw [ho]; exact hP) hm

include hc ho in
theorem symbolChange_surjective : Function.Surjective (Φ.symbolChange Ψ) := by
  rw [← AlgHom.range_eq_top, eq_top_iff, ← MvPolynomial.adjoin_range_X, Algebra.adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  obtain ⟨t, ht, hti⟩ : Φ.op i ∈ Ψ.orderLT 2 := ho 2 ▸ Φ.op_mem_orderLT i
  refine ⟨homogeneousComponent 1 t, ?_⟩
  have key : Φ.symbol 1 (Ψ.nf t) = Φ.symbolChange Ψ (homogeneousComponent 1 t) := by
    refine polyLT_induction
      (P := fun t => Φ.symbol 1 (Ψ.nf t) = Φ.symbolChange Ψ (homogeneousComponent 1 t))
      (by simp) (fun p q hp hq => by simp only [map_add, hp, hq]) (fun α c hα => ?_) ht
    rw [homogeneousComponent_of_mem (isHomogeneous_monomial c (rfl : α.degree = α.degree))]
    rcases eq_or_ne α 0 with rfl | h0
    · rw [if_neg (by simp), map_zero, monomial_zero', nf_C, ← hc,
        Φ.symbol_eq_zero (Φ.coeff_mem_orderLT c)]
    · obtain ⟨β, j, rfl⟩ := exists_eq_add_single h0
      rw [map_add, Finsupp.degree_single] at hα
      obtain rfl : β = 0 := (Finsupp.degree_eq_zero_iff β).1 (by omega)
      rw [zero_add, if_pos (Finsupp.degree_single j 1).symm, nf_monomial, opMonomial_single, ← hc,
        show (1 : ℕ) = 0 + 1 from rfl, Φ.symbol_mul (Φ.coeff_mem_orderLT c)
          (by rw [ho]; exact Ψ.op_mem_orderLT j),
        ← Φ.nf_C, Φ.symbol_nf (isHomogeneous_C _ c), symbolChange,
        show monomial (Finsupp.single j (0 + 1)) c = C c * X j by
          rw [X, C_mul_monomial, mul_one],
        map_mul, aeval_C, aeval_X, algebraMap_eq]
  show Φ.symbolChange Ψ _ = _
  rw [← key, show Ψ.nf t = Φ.nf (X i) from hti.trans (Φ.nf_X i).symm,
    Φ.symbol_nf (isHomogeneous_X R i)]

/-- The graded module as an abelian group does not depend on the frame. -/
def Filtration.grOfOrderEq (G : Φ.Filtration M) : G.Gr ≃+ (G.ofOrderEq ho).Gr :=
  AddEquiv.refl (DirectSum ℕ fun j => G.Piece j)

theorem Filtration.grOfOrderEq_cls (G : Φ.Filtration M) (j : ℕ) (x : G.level (j + 1)) :
    G.grOfOrderEq ho (G.cls j x) = (G.ofOrderEq ho).cls j x :=
  rfl

include hc in
theorem Filtration.grOfOrderEq_smul (G : Φ.Filtration M) (s : MvPolynomial (Fin n') R) :
    ∀ y : G.Gr, G.grOfOrderEq ho (Φ.symbolChange Ψ s • y) = s • G.grOfOrderEq ho y := by
  induction s using MvPolynomial.induction_on with
  | C c =>
    intro y
    rw [symbolChange, aeval_C, algebraMap_eq]
    induction y using G.gr_induction with
    | zero => simp
    | add p q hp hq => simp only [smul_add, map_add, hp, hq]
    | cls j x =>
      rw [G.smul_cls (isHomogeneous_C _ c), grOfOrderEq_cls, grOfOrderEq_cls]
      refine Eq.trans ?_ ((G.ofOrderEq ho).smul_cls (isHomogeneous_C _ c) j x).symm
      exact (G.ofOrderEq ho).cls_congr rfl (by simp [hc])
  | add p q hp hq =>
    intro y
    rw [map_add, add_smul, map_add, hp, hq, add_smul]
  | mul_X p i hp =>
    intro y
    rw [map_mul, mul_smul, hp, mul_smul]
    congr 1
    rw [symbolChange, aeval_X]
    induction y using G.gr_induction with
    | zero => simp
    | add p q hp hq => simp only [smul_add, map_add, hp, hq]
    | cls j x =>
      rw [G.symbol_smul_cls (by rw [ho]; exact Ψ.op_mem_orderLT i), grOfOrderEq_cls,
        grOfOrderEq_cls]
      refine Eq.trans ?_ ((G.ofOrderEq ho).smul_cls (isHomogeneous_X R i) j x).symm
      exact (G.ofOrderEq ho).cls_congr rfl (by simp)

include hc ho in
/-- The bound on the characteristic variety depends only on the functions and the orders. -/
theorem HasCharDimLE.of_orderLT_eq {d : ℕ} (h : Φ.HasCharDimLE M d) : Ψ.HasCharDimLE M d := by
  obtain ⟨G, hG, hd⟩ := h.exists_isGood
  have : Module.Finite (MvPolynomial (Fin n) R) G.Gr := hG
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := MvPolynomial (Fin n) R) (M := G.Gr)
  classical
  have hgood : (G.ofOrderEq ho).IsGood := by
    refine ⟨⟨s.image (G.grOfOrderEq ho), eq_top_iff.2 fun z hz => ?_⟩⟩
    clear hz
    obtain ⟨y, rfl⟩ := (G.grOfOrderEq ho).surjective z
    have hy : y ∈ Submodule.span (MvPolynomial (Fin n) R) (s : Set G.Gr) := hs ▸ trivial
    induction hy using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx))
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul q a _ ha =>
      obtain ⟨q, rfl⟩ := symbolChange_surjective hc ho q
      rw [G.grOfOrderEq_smul hc ho]
      exact Submodule.smul_mem _ _ ha
  refine hasCharDimLE_of_isGood hgood fun P hP hle => ?_
  have hsurj := symbolChange_surjective hc ho
  have hker : RingHom.ker (Φ.symbolChange Ψ) ≤ P := fun q hq => hle <| by
    rw [Module.mem_annihilator]
    intro z
    obtain ⟨y, rfl⟩ := (G.grOfOrderEq ho).surjective z
    rw [← G.grOfOrderEq_smul hc ho, RingHom.mem_ker.1 hq, zero_smul, map_zero]
  have hQ : (P.map (Φ.symbolChange Ψ)).IsPrime :=
    Ideal.map_isPrime_of_surjective hsurj hker
  refine le_trans ?_ (hd _ hQ fun q hq => ?_)
  · refine (ringKrullDim_eq_of_ringEquiv (RingEquiv.ofBijective (Ideal.quotientMap
      (P.map (Φ.symbolChange Ψ)) (Φ.symbolChange Ψ).toRingHom Ideal.le_comap_map)
      ⟨Ideal.quotientMap_injective' ?_, Ideal.quotientMap_surjective hsurj⟩)).le
    show (P.map (Φ.symbolChange Ψ)).comap (Φ.symbolChange Ψ) ≤ P
    rw [Ideal.comap_map_of_surjective _ hsurj]
    exact sup_le le_rfl hker
  · obtain ⟨p, rfl⟩ := hsurj q
    refine Ideal.mem_map_of_mem _ (hle ?_)
    rw [Module.mem_annihilator] at hq ⊢
    intro z
    obtain ⟨y, rfl⟩ := (G.grOfOrderEq ho).surjective z
    rw [← G.grOfOrderEq_smul hc ho, hq, map_zero]

end DifferentialFrame
