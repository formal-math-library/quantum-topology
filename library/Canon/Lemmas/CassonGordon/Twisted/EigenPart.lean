/-
The real cohomology of a finite cover in a pair of conjugate characters.
-/
import Canon.Lemmas.CassonGordon.Twisted.RootsOfUnity
import Canon.Lemmas.Duality.SmallCochains
import Canon.Lemmas.RelativeCohomology.Basic.Basic
import Mathlib.Analysis.Complex.Order

/-!
# The eigen-part of a finite cover

Let `p : E → X` be a cover of a cocycle in a finite group `G` with translations `t` and `χ` a
character with `χ² ≠ 1`.  The real part of a weighted cochain turns the cochains twisted by `χ`
into real cochains of `E`: translations become multiplication by the values of `χ`, the cup product
on the sum of the lifts of a chain becomes the real part of the twisted intersection number, and
the sum of the translates of any relative cocycle weighted by `Re χ` comes from a twisted one.  So
the part of the pair of characters `χ`, `χ̄` is the realification of the twisted form.

## Main definitions

* `Knot.CassonGordon.realCover χ p b n`.

## Main results

* `Knot.CassonGordon.IsCocycleCover.linearCombination_cup_realCover`.
* `Knot.CassonGordon.IsCocycleCover.realCover_lowerCochain`.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex
open scoped LaurentPolynomial ComplexConjugate

noncomputable section

namespace Knot.CassonGordon

variable {X E : Type} [TopologicalSpace X] [TopologicalSpace E] {G : Type} [AddCommGroup G]
  {a : singularCochain X G 1} {p : C(E, X)} {b : E → G}

/-- The real part of the weighted cochain. -/
def realCover (χ : AddChar G ℂ) (p : C(E, X)) (b : E → G) (n : ℕ) :
    singularCochain X ℂ n →ₗ[ℝ] singularCochain E ℝ n :=
  Complex.reLm.compLeft _ ∘ₗ (coverCochain χ p b n).restrictScalars ℝ

/-- The value of the real part of the weighted cochain. -/
theorem realCover_apply (χ : AddChar G ℂ) (p : C(E, X)) (b : E → G) {n : ℕ}
    (φ : singularCochain X ℂ n) (τ : (TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌) :
    realCover χ p b n φ τ = (coverCochain χ p b n φ τ).re :=
  rfl

/-- A translation carries lifts to lifts. -/
theorem IsCocycleCover.translate_liftSimplex (hp : IsCocycleCover a p b) {g : G} {t : C(E, E)}
    (ht : ∀ e, p (t e) = p e) (htb : ∀ e, b (t e) = g + b e) {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (h : G) :
    singularSimplexMap n t (hp.liftSimplex σ h) = hp.liftSimplex σ (g + h) := by
  obtain ⟨h1, h2⟩ := hp.liftSimplex_spec σ h
  refine (hp.lift n σ (g + h)).choose_spec.2 _ ⟨ext_toMap fun s => ?_, ?_⟩
  · exact (ht _).trans (congrArg (fun q => toMap q s) h1)
  · exact (htb _).trans (congrArg (g + ·) h2)

variable [Fintype G]

/-- The squares of the values of a character with nontrivial square sum to zero. -/
theorem sum_addChar_add_self {χ : AddChar G ℂ} {g₀ : G} (h : χ (g₀ + g₀) ≠ 1) :
    ∑ g, χ (g + g) = 0 := by
  have h1 : χ * χ ≠ 0 := fun h0 => h (by
    rw [AddChar.map_add_eq_mul, ← AddChar.mul_apply, h0, AddChar.zero_apply])
  refine Eq.trans ?_ (AddChar.sum_eq_zero_iff_ne_zero.2 h1)
  exact Finset.sum_congr rfl fun g _ => by rw [AddChar.map_add_eq_mul, AddChar.mul_apply]

omit [Fintype G] in
/-- The real part of a weighted relative cocycle is a relative cocycle. -/
theorem IsCocycleCover.realCover_mem_relativeCocycles (hp : IsCocycleCover a p b)
    (χ : AddChar G ℂ) {S : Set X} {n : ℕ} {φ : singularCochain X ℂ n}
    (hφ : φ ∈ relativeTwistedCocycles (charMultiplier χ a) S n) :
    realCover χ p b n φ ∈ relativeCocycles ℝ E ℝ (p ⁻¹' S) n := by
  refine mem_relativeCocycles_iff.2 ⟨mem_relativeCochains_iff_forall.2 fun τ hτ => ?_, ?_⟩
  · have h : φ (singularSimplexMap n p τ) = 0 :=
      (isVanishingOn_iff_comp_singularSimplexMap φ).2 (congrFun hφ.1) _ hτ
    show (χ _ * φ _).re = 0
    rw [h, mul_zero, Complex.zero_re]
  · have h := hp.singularCoboundary_coverCochain χ n φ
    rw [show twistedDifferential (charMultiplier χ a) n φ = 0 from hφ.2, map_zero] at h
    rw [show realCover χ p b n φ = (Complex.reAddGroupHom ∘ coverCochain χ p b n φ) from rfl,
      singularCoboundary_comp_addMonoidHom_ringChange ℂ ℝ, h]
    exact funext fun τ => rfl

/-- **The cup product of real parts** on the sum of the lifts. -/
theorem IsCocycleCover.linearCombination_cup_realCover (hp : IsCocycleCover a p b)
    {χ : AddChar G ℂ} {g₀ : G} (hχ : χ (g₀ + g₀) ≠ 1) (z : singularChain X 4)
    (φ ψ : singularCochain X ℂ 2) :
    Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℝ ℝ) 2 2 4
        (realCover χ p b 2 φ) (realCover χ p b 2 ψ)) (hp.liftChain 4 z) =
      Fintype.card G / 2 * (twistedCupValue (charMultiplier χ a) z φ ψ).re := by
  induction z using Finsupp.induction_linear with
  | zero => simp [twistedCupValue]
  | add f g hf hg =>
    simp only [twistedCupValue] at hf hg ⊢
    rw [map_add, map_add, map_add, hf, hg, Complex.add_re, mul_add]
  | single σ j =>
    simp only [twistedCupValue, hp.liftChain_single, map_zsmul, map_sum,
      Finsupp.linearCombination_single, one_smul, cochainCupAux_apply, LinearMap.mul_apply']
    set σf := (TopCat.toSSet.obj (TopCat.of X)).map (frontFace 2 4).op σ with hσf
    set σb := (TopCat.toSSet.obj (TopCat.of X)).map (backFace 2 4).op σ with hσb
    set e := (TopCat.toSSet.obj (TopCat.of X)).δ 1 σf with he
    have key : ∀ g, realCover χ p b 2 φ
          ((TopCat.toSSet.obj (TopCat.of E)).map (frontFace 2 4).op (hp.liftSimplex σ g)) *
        realCover χ p b 2 ψ
          ((TopCat.toSSet.obj (TopCat.of E)).map (backFace 2 4).op (hp.liftSimplex σ g)) =
        ((χ (g + g) * (φ σf * (χ (a e) * ψ σb)) + φ σf * conj (χ (a e) * ψ σb)) / 2).re := by
      intro g
      obtain ⟨h1, h2⟩ := hp.liftSimplex_spec σ g
      set τ := hp.liftSimplex σ g
      have hf : coverCochain χ p b 2 φ
          ((TopCat.toSSet.obj (TopCat.of E)).map (frontFace 2 4).op τ) = χ g * φ σf := by
        show χ (b (toMap _ (stdSimplex.vertex 0))) * φ _ = _
        rw [map_eq_reindex, toMap_reindex_vertex]
        refine congrArg₂ (χ · * φ ·) h2 ?_
        rw [hσf, ← h1]
        rfl
      have hb : coverCochain χ p b 2 ψ
          ((TopCat.toSSet.obj (TopCat.of E)).map (backFace 2 4).op τ) =
          χ g * (χ (a e) * ψ σb) := by
        have hedge := hp.edge (reindex ![0, 2] τ)
        rw [toMap_reindex_vertex, toMap_reindex_vertex] at hedge
        show χ (b (toMap _ (stdSimplex.vertex 0))) * ψ _ = _
        rw [map_eq_reindex, toMap_reindex_vertex, ← mul_assoc, ← AddChar.map_add_eq_mul, ← h2]
        refine congrArg₂ (χ · * ψ ·) ?_ ?_
        · refine hedge.symm.trans (congrArg (b _ + ·) (congrArg a ?_))
          have hv : ((frontFace 2 4).toOrderHom : Fin 3 → Fin 5) ∘ (1 : Fin 3).succAbove =
              ![0, 2] := by
            funext i
            fin_cases i <;> rfl
          rw [he, hσf, δ_eq_reindex, map_eq_reindex, reindex_reindex, hv, ← h1]
          rfl
        · rw [hσb, ← h1]
          rfl
      rw [realCover_apply, realCover_apply, hf, hb]
      generalize χ (a e) * ψ σb = B
      have hconj : conj (χ g) * χ g = 1 := by
        rw [conj_addChar, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
      have hre : (χ g * φ σf).re * (χ g * B).re =
          (((χ g * φ σf) * (χ g * B) + (χ g * φ σf) * conj (χ g * B)) / 2).re := by
        simp only [Complex.div_ofNat_re, Complex.add_re, Complex.mul_re, Complex.conj_re,
          Complex.conj_im]
        ring
      rw [hre, AddChar.map_add_eq_mul, map_mul]
      congr 2
      linear_combination (φ σf * conj B) * hconj
    rw [Finset.sum_congr rfl fun g _ => key g, ← Complex.re_sum, ← Finset.sum_div,
      Finset.sum_add_distrib, ← Finset.sum_mul, sum_addChar_add_self hχ, zero_mul, zero_add,
      Finset.sum_const, Finset.card_univ, zsmul_eq_mul, zsmul_eq_mul, nsmul_eq_mul,
      Complex.div_ofNat_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      Complex.mul_re (j : ℂ), Complex.intCast_re, Complex.intCast_im]
    simp only [zero_mul, sub_zero]
    ring

/-- **The projection to the part of a pair of conjugate characters.**  The translates of a real
cochain weighted by `Re χ` sum to the real part of its lowered cochain. -/
theorem IsCocycleCover.realCover_lowerCochain (hp : IsCocycleCover a p b) (χ : AddChar G ℂ)
    (t : G → C(E, E)) (ht : ∀ g e, p (t g e) = p e) (htb : ∀ g e, b (t g e) = g + b e) {n : ℕ}
    (Ψ : singularCochain E ℝ n) :
    realCover χ p b n (hp.lowerCochain χ n (fun τ => (Ψ τ : ℂ))) =
      ∑ g, (χ g).re • singularCochainMap ℝ ℝ n (t (-g)) Ψ := by
  funext τ
  set σ := singularSimplexMap n p τ
  set h := b (toMap τ (stdSimplex.vertex 0))
  have hτ : hp.liftSimplex σ h = τ := ((hp.lift n σ h).choose_spec.2 τ ⟨rfl, rfl⟩).symm
  rw [← hτ, realCover_apply, hp.coverCochain_liftSimplex, hp.lowerCochain_apply, Finset.mul_sum,
    Complex.re_sum, Finset.sum_apply]
  refine Fintype.sum_equiv (Equiv.subLeft h) _ _ fun g => ?_
  rw [Pi.smul_apply, smul_eq_mul, Equiv.subLeft_apply]
  show _ = (χ (h - g)).re * Ψ (singularSimplexMap n (t (-(h - g))) (hp.liftSimplex σ h))
  rw [hp.translate_liftSimplex (ht _) (htb _) σ h,
    show -(h - g) + h = g by abel, ← mul_assoc, ← AddChar.map_add_eq_mul,
    show h + -g = h - g by abel, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero]

/-- A lowered real relative cocycle is a twisted relative cocycle. -/
theorem IsCocycleCover.lowerCochain_mem_relativeTwistedCocycles (hp : IsCocycleCover a p b)
    (χ : AddChar G ℂ) {S : Set X} {n : ℕ} {Ψ : singularCochain E ℝ n}
    (hΨ : Ψ ∈ relativeCocycles ℝ E ℝ (p ⁻¹' S) n) :
    hp.lowerCochain χ n (fun τ => (Ψ τ : ℂ)) ∈
      relativeTwistedCocycles (charMultiplier χ a) S n := by
  obtain ⟨hΨS, hΨd⟩ := mem_relativeCocycles_iff.1 hΨ
  refine ⟨funext fun σ => ?_, ?_⟩
  · show hp.lowerCochain χ n (fun τ => (Ψ τ : ℂ))
      (singularSimplexMap n (subsetInclusion S) σ) = 0
    rw [hp.lowerCochain_apply]
    refine Finset.sum_eq_zero fun g _ => ?_
    have h : Ψ (hp.liftSimplex (singularSimplexMap n (subsetInclusion S) σ) g) = 0 :=
      mem_relativeCochains_iff_forall.1 hΨS _ fun s => by
        show p _ ∈ S
        rw [show p (toMap (hp.liftSimplex _ g) s) =
            toMap (singularSimplexMap n (subsetInclusion S) σ) s from
          congrArg (fun q => toMap q s) (hp.liftSimplex_spec _ g).1]
        exact (toMap σ s).2
    simp [h]
  · show twistedDifferential (charMultiplier χ a) n _ = 0
    rw [show (fun τ => (Ψ τ : ℂ)) = (Complex.ofRealHom.toAddMonoidHom ∘ Ψ) from rfl,
      ← hp.lowerCochain_singularCoboundary, singularCoboundary_comp_addMonoidHom_ringChange ℝ ℂ,
      hΨd]
    refine (congrArg _ (funext fun τ => ?_)).trans (map_zero _)
    exact map_zero Complex.ofRealHom

omit [TopologicalSpace E] in
/-- The twisted intersection numbers of combinations of the values of cochains at a unit complex
number are given by the values of their intersection numbers. -/
theorem twistedCupValue_sum_eval_circle {m k : ℕ} (ζ : Circle)
    (a : singularCochain X (ZMod m × ℤ) 1) (z : singularChain X 4)
    (φ : Fin k → singularCochain X ℂ[T;T⁻¹] 2) (c d : Fin k → ℂ) :
    twistedCupValue (evalMultiplier a (Circle.toUnits ζ)) z
        (∑ i, c i • evalCochain (Circle.toUnits ζ) (φ i)) (∑ j, d j • evalCochain (Circle.toUnits ζ) (φ j)) =
      ∑ i, ∑ j, c i * evalUnit (Circle.toUnits ζ)
        (IsTwistedIntersectionMatrix.twistedPairing a z (φ i) (φ j)) * conj (d j) := by
  simp only [evalUnit_twistedPairing_circle]
  induction z using Finsupp.induction_linear with
  | zero => simp [twistedCupValue]
  | add f g hf hg =>
    simp only [twistedCupValue, map_add, mul_add, add_mul, Finset.sum_add_distrib] at hf hg ⊢
    rw [hf, hg]
  | single σ j =>
    simp only [twistedCupValue, Finsupp.linearCombination_single, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, zsmul_eq_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring

end Knot.CassonGordon
