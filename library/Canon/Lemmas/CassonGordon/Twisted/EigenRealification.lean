/-
The eigen-part of the relative cup form of a finite cover is the realification of a twisted form.
-/
import Canon.Lemmas.CassonGordon.Signature.RelativeWeighted
import Canon.Lemmas.CassonGordon.Twisted.EigenPart
import Canon.Lemmas.Knot.AveragedSignature

/-!
# The signature of the eigen-part of a finite cover

Let `p : E → X` be the cover of a cocycle in a finite group with character `χ`, `χ² ≠ 1`, and let
cocycles of `(X, S)` twisted by `χ` span their cohomology, with hermitian matrix of intersection
numbers `A`.  The relative cup form of `E` has twice the signature of `A` on the part of the pair
of characters `χ`, `χ⁻¹`.

## Main results

* `Knot.CassonGordon.signatureOn_realification`: a hermitian matrix as a real form.
* `Knot.CassonGordon.IsCocycleCover.signatureOn_eigenPart`.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex Matrix
open scoped ComplexConjugate

noncomputable section

namespace Knot.CassonGordon

open IsCassonGordonSignature (hermitianSignature hermitianSignature_eq_card_sub)

/-- **The realification of a hermitian matrix.**  A real form with the values
`∑ c i * A i j * conj (c j)` has twice the signature of the matrix. -/
theorem signatureOn_realification {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ} (hA : A.IsHermitian)
    {B : LinearMap.BilinForm ℝ (Fin k → ℂ)} (hB : B.IsSymm)
    (hv : ∀ c, B c c = (∑ i, ∑ j, c i * A i j * conj (c j)).re) :
    B.signatureOn ⊤ = 2 * hermitianSignature A := by
  classical
  set U : Matrix (Fin k) (Fin k) ℂ := (hA.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ)
  let L : (Fin k → ℂ) →ₗ[ℝ] (Fin k → ℂ) :=
    (Complex.conjAe.toLinearMap.compLeft (Fin k)) ∘ₗ U.mulVecLin.restrictScalars ℝ
  have hL : ∀ w i, L w i = conj ((U *ᵥ w) i) := fun w i => rfl
  have hq : ∀ w, B (L w) (L w) = ∑ i, hA.eigenvalues i * Complex.normSq (w i) := fun w => by
    rw [hv, ← hA.re_star_dotProduct_mulVec_eigenvectorUnitary]
    refine congrArg Complex.re ?_
    simp only [hL, U, Complex.conj_conj, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum,
      RCLike.star_def]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun l _ => mul_assoc _ _ _
  have hsurj : Function.Surjective L := fun c => by
    refine ⟨Uᴴ *ᵥ fun i => conj (c i), funext fun i => ?_⟩
    rw [hL, mulVec_mulVec, show U * Uᴴ = 1 from Unitary.coe_mul_star_self hA.eigenvectorUnitary,
      one_mulVec, Complex.conj_conj]
  let u : Bool → ℂ := fun b => if b then 1 else Complex.I
  let e : Fin k × Bool → (⊤ : Submodule ℝ (Fin k → ℂ)) :=
    fun x => ⟨L (Pi.single x.1 (u x.2)), Submodule.mem_top⟩
  have hd : ∀ x, B (e x : Fin k → ℂ) (e x) = hA.eigenvalues x.1 := fun x => by
    rw [hq, Finset.sum_eq_single x.1 (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]
    rcases x with ⟨i, (_ | _)⟩ <;> simp [u]
  have ho : ∀ x y, x ≠ y → B (e x : Fin k → ℂ) (e y) = 0 := fun x y hxy => by
    have h1 : B (L (Pi.single x.1 (u x.2) + Pi.single y.1 (u y.2)))
        (L (Pi.single x.1 (u x.2) + Pi.single y.1 (u y.2))) =
          B (e x : Fin k → ℂ) (e x) + B (e y : Fin k → ℂ) (e y) := by
      simp only [e, hq, ← Finset.sum_add_distrib, ← mul_add]
      refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
      rcases x with ⟨a, ba⟩
      rcases y with ⟨b, bb⟩
      rcases eq_or_ne a i with rfl | ha
      · rcases eq_or_ne b a with rfl | hb
        · cases ba <;> cases bb <;> simp_all [u, Complex.normSq_apply]
        · simp [Pi.single_eq_of_ne hb.symm]
      · simp [Pi.single_eq_of_ne ha.symm]
    simp only [map_add, LinearMap.add_apply] at h1
    have h2 : B (e y : Fin k → ℂ) (e x) = B (e x : Fin k → ℂ) (e y) := hB.eq _ _
    simp only [e] at h1 h2 ⊢
    linarith
  rw [LinearMap.BilinForm.signatureOn_eq_sum_sign B hB e ho fun c => ?_]
  · rw [Fintype.sum_prod_type]
    simp only [hd, Fintype.sum_bool, ← two_mul]
    rw [← Finset.mul_sum, hermitianSignature_eq_card_sub hA, Fintype.card_subtype,
      Fintype.card_subtype, Finset.card_filter, Finset.card_filter]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rcases lt_trichotomy (hA.eigenvalues i) 0 with h | h | h
    · rw [sign_neg h, if_neg (by linarith), if_pos (by linarith)]; rfl
    · simp [h]
    · rw [sign_pos h, if_pos (by linarith), if_neg (by linarith)]; rfl
  · obtain ⟨w, hw⟩ := hsurj c
    refine ⟨fun x => if x.2 then (w x.1).re else (w x.1).im, Subtype.ext ?_⟩
    rw [Submodule.coe_sum, ← hw]
    simp only [Submodule.coe_smul, e, ← map_smul, ← map_sum]
    refine congrArg L (funext fun i => ?_)
    rw [Finset.sum_apply, Fintype.sum_prod_type]
    refine (Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)).trans ?_
    · simp [Pi.single_eq_of_ne hj.symm]
    · simp [u, Complex.re_add_im]

variable {X E : Type} [TopologicalSpace X] [TopologicalSpace E] {G : Type} [AddCommGroup G]
  {a : singularCochain X G 1} {p : C(E, X)} {b : E → G}

/-- The real part of a weighted relative twisted coboundary is a relative coboundary. -/
theorem IsCocycleCover.realCover_mem_relativeCoboundaries (hp : IsCocycleCover a p b)
    (χ : AddChar G ℂ) {S : Set X} {n : ℕ} {φ : singularCochain X ℂ (n + 1)}
    (hφ : φ ∈ relativeTwistedCoboundaries (charMultiplier χ a) S n) :
    realCover χ p b (n + 1) φ ∈ relativeCoboundaries ℝ E ℝ (p ⁻¹' S) (n + 1) := by
  obtain ⟨η, hη, rfl⟩ := hφ
  refine ⟨realCover χ p b n η, mem_relativeCochains_iff_forall.2 fun τ hτ => ?_, ?_⟩
  · have h : η (singularSimplexMap n p τ) = 0 :=
      (isVanishingOn_iff_comp_singularSimplexMap η).2 (congrFun hη) _ hτ
    show (χ _ * η _).re = 0
    rw [h, mul_zero, Complex.zero_re]
  · rw [show realCover χ p b n η = (Complex.reAddGroupHom ∘ coverCochain χ p b n η) from rfl,
      singularCoboundary_comp_addMonoidHom_ringChange ℂ ℝ, hp.singularCoboundary_coverCochain]
    rfl

variable [Fintype G] [MulAction (Multiplicative G) E] [ContinuousConstSMul (Multiplicative G) E]

/-- The sum of the lifts is fixed by the translations. -/
theorem IsCocycleCover.push_liftChain (hp : IsCocycleCover a p b)
    (hpt : ∀ (g : Multiplicative G) (e : E), p (g • e) = p e)
    (hbt : ∀ (g : Multiplicative G) (e : E), b (g • e) = Multiplicative.toAdd g + b e)
    (g : Multiplicative G) {n : ℕ} (z : singularChain X n) :
    singularChainPush n ((Homeomorph.smul g : E ≃ₜ E) : C(E, E)) (hp.liftChain n z) =
      hp.liftChain n z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add f h hf hh => rw [map_add, map_add, hf, hh]
  | single σ j =>
    simp only [hp.liftChain_single, map_zsmul, map_sum, singularChainPush_single]
    refine congrArg _ (Fintype.sum_equiv (Equiv.addLeft (Multiplicative.toAdd g)) _ _ fun h => ?_)
    rw [Equiv.coe_addLeft, hp.translate_liftSimplex (t := ((Homeomorph.smul g : E ≃ₜ E) : C(E, E)))
      (hpt g) (hbt g) σ h]

omit [MulAction (Multiplicative G) E] [ContinuousConstSMul (Multiplicative G) E] in
/-- Lowering the real part of a weighted cochain multiplies it by half the order, if the square
of the character is not trivial. -/
theorem IsCocycleCover.lowerCochain_realCover (hp : IsCocycleCover a p b) {χ : AddChar G ℂ}
    {g₀ : G} (hχ : χ (g₀ + g₀) ≠ 1) (ψ : singularCochain X ℂ 2) :
    hp.lowerCochain χ 2 (fun τ => (realCover χ p b 2 ψ τ : ℂ)) =
      ((Fintype.card G / 2 : ℝ) : ℂ) • ψ := by
  funext s
  rw [hp.lowerCochain_apply]
  have h2 : ∀ g, χ (-g) * ((realCover χ p b 2 ψ (hp.liftSimplex s g) : ℝ) : ℂ) =
      (1 / 2 : ℂ) * ψ s + (1 / 2 : ℂ) * conj (χ (g + g) * ψ s) := by
    intro g
    rw [realCover_apply, hp.coverCochain_liftSimplex, Complex.re_eq_add_conj, map_mul,
      conj_addChar, map_mul, conj_addChar, neg_add, AddChar.map_add_eq_mul]
    have h1 : χ (-g) * χ g = 1 := by
      rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
    linear_combination (ψ s / 2) * h1
  rw [Finset.sum_congr rfl fun g _ => h2 g, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, ← Finset.mul_sum, ← map_sum, ← Finset.sum_mul, sum_addChar_add_self hχ]
  simp only [zero_mul, map_zero, mul_zero, add_zero, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

/-- The idempotent of the pair of characters is the real part of the lowered cochain. -/
theorem IsCocycleCover.eigenIdempotent_mk (hp : IsCocycleCover a p b)
    (hpt : ∀ (g : Multiplicative G) (e : E), p (g • e) = p e)
    (hbt : ∀ (g : Multiplicative G) (e : E), b (g • e) = Multiplicative.toAdd g + b e)
    {χ : AddChar G ℂ} (χc : Multiplicative G →* Circle)
    (hχc : ∀ g, (χc g : ℂ) = χ (Multiplicative.toAdd g)) {g₀ : G} (hχ : χ (g₀ + g₀) ≠ 1)
    {S : Set X} (hS : ∀ g : Multiplicative G, Set.MapsTo (g • ·) (p ⁻¹' S) (p ⁻¹' S))
    (Ψ : relativeCocycles ℝ E ℝ (p ⁻¹' S) 2) :
    (relativeRep (Multiplicative G) E (p ⁻¹' S) hS 2).asAlgebraHom
        (MonoidAlgebra.eigenIdempotent χc 1) (Submodule.Quotient.mk Ψ) =
      (2 / (Fintype.card G : ℝ)) • Submodule.Quotient.mk
        (⟨_, hp.realCover_mem_relativeCocycles χ
          (hp.lowerCochain_mem_relativeTwistedCocycles χ Ψ.2)⟩ :
            relativeCocycles ℝ E ℝ (p ⁻¹' S) 2) := by
  classical
  have hmult : (MonoidAlgebra.eigenMultiplicity χc 1 : ℝ) = 2 := by
    rw [MonoidAlgebra.eigenMultiplicity, if_neg]
    · norm_num
    · intro h
      refine hχ ?_
      have h0 := h (Multiplicative.ofAdd g₀)
      rwa [hχc, mul_one, toAdd_ofAdd, pow_two, ← AddChar.map_add_eq_mul] at h0
  have hlow := hp.realCover_lowerCochain χ
    (fun g => ((Homeomorph.smul (Multiplicative.ofAdd g) : E ≃ₜ E) : C(E, E)))
    (fun g e => hpt _ e) (fun g e => (hbt _ e).trans (by rw [toAdd_ofAdd])) Ψ.1
  have hsum : (⟨_, hp.realCover_mem_relativeCocycles χ
      (hp.lowerCochain_mem_relativeTwistedCocycles χ Ψ.2)⟩ :
        relativeCocycles ℝ E ℝ (p ⁻¹' S) 2) =
      ∑ g : G, (χ g).re • relativeCocycleMap ℝ ℝ 2
        ((Homeomorph.smul (Multiplicative.ofAdd g)⁻¹ : E ≃ₜ E) : C(E, E))
        (hS (Multiplicative.ofAdd g)⁻¹) Ψ := by
    refine Subtype.ext ?_
    rw [Submodule.coe_sum]
    refine hlow.trans (Finset.sum_congr rfl fun g _ => ?_)
    rw [ofAdd_neg]
    rfl
  rw [MonoidAlgebra.eigenIdempotent, map_sum, LinearMap.sum_apply, hsum]
  refine Eq.trans ?_ (congrArg (_ • ·) (map_sum (Submodule.mkQ _) _ _).symm)
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv Multiplicative.toAdd _ _ fun g => ?_
  rw [Representation.asAlgebraHom_single, LinearMap.smul_apply, map_smul, smul_smul, hmult,
    pow_one, hχc, Fintype.card_multiplicative]
  refine congrArg₂ (· • ·) (by ring) ?_
  exact relativeRep_mk hS g Ψ

/-- **The signature of the part of a pair of conjugate characters.**  It is twice that of the
hermitian matrix of the twisted intersection numbers of spanning cocycles. -/
theorem IsCocycleCover.signatureOn_eigenPart (hp : IsCocycleCover a p b)
    (hpt : ∀ (g : Multiplicative G) (e : E), p (g • e) = p e)
    (hbt : ∀ (g : Multiplicative G) (e : E), b (g • e) = Multiplicative.toAdd g + b e)
    {χ : AddChar G ℂ} (χc : Multiplicative G →* Circle)
    (hχc : ∀ g, (χc g : ℂ) = χ (Multiplicative.toAdd g)) {g₀ : G} (hχ : χ (g₀ + g₀) ≠ 1)
    {S : Set X} (hS : ∀ g : Multiplicative G, Set.MapsTo (g • ·) (p ⁻¹' S) (p ⁻¹' S))
    {z : singularChain X 4} [FiniteDimensional ℝ (relativeCohomology ℝ E ℝ (p ⁻¹' S) 2)]
    {P : LinearMap.BilinForm ℝ (relativeCohomology ℝ E ℝ (p ⁻¹' S) 2)}
    (hPv : ∀ φ : relativeCocycles ℝ E ℝ (p ⁻¹' S) 2,
      P (Submodule.Quotient.mk φ) (Submodule.Quotient.mk φ) = Finsupp.linearCombination ℤ
        (cochainCupAux (LinearMap.mul ℝ ℝ) 2 2 4 φ.1 φ.1) (hp.liftChain 4 z))
    {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ} (hA : A.IsHermitian)
    (φ : Fin k → singularCochain X ℂ 2)
    (hφ : ∀ i, φ i ∈ relativeTwistedCocycles (charMultiplier χ a) S 2)
    (hspan : ∀ ψ ∈ relativeTwistedCocycles (charMultiplier χ a) S 2, ∃ c : Fin k → ℂ,
      ψ - ∑ i, c i • φ i ∈ relativeTwistedCoboundaries (charMultiplier χ a) S 1)
    (hAφ : ∀ c : Fin k → ℂ, twistedCupValue (charMultiplier χ a) z (∑ i, c i • φ i)
      (∑ i, c i • φ i) = ∑ i, ∑ j, c i * A i j * conj (c j)) :
    P.signatureOn (LinearMap.BilinForm.eigenPart χc
        (relativeRep (Multiplicative G) E (p ⁻¹' S) hS 2) 1) = 2 * hermitianSignature A := by
  classical
  have hn : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  let R : (Fin k → ℂ) →ₗ[ℝ] relativeCocycles ℝ E ℝ (p ⁻¹' S) 2 :=
    (realCover χ p b 2 ∘ₗ (Fintype.linearCombination ℂ φ).restrictScalars ℝ).codRestrict _
      fun c => hp.realCover_mem_relativeCocycles χ (by
        rw [LinearMap.restrictScalars_apply, Fintype.linearCombination_apply]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hφ i))
  have hRv : ∀ c, (R c : singularCochain E ℝ 2) = realCover χ p b 2 (∑ i, c i • φ i) := fun c => by
    show realCover χ p b 2 (Fintype.linearCombination ℂ φ c) = _
    rw [Fintype.linearCombination_apply]
  -- the range of the real parts is the eigen-part
  let r : (Fin k → ℂ) →ₗ[ℝ] relativeCohomology ℝ E ℝ (p ⁻¹' S) 2 := (Submodule.mkQ _).comp R
  have hrange : LinearMap.range r = LinearMap.BilinForm.eigenPart χc
      (relativeRep (Multiplicative G) E (p ⁻¹' S) hS 2) 1 := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨c, rfl⟩
      refine ⟨r c, (hp.eigenIdempotent_mk hpt hbt χc hχc hχ hS (R c)).trans ?_⟩
      show _ = Submodule.Quotient.mk (R c)
      rw [← Submodule.Quotient.mk_smul]
      refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
      rw [SetLike.val_smul]
      simp only [hRv, hp.lowerCochain_realCover hχ, Complex.coe_smul, map_smul, smul_smul]
      rw [show (2 : ℝ) / Fintype.card G * (Fintype.card G / 2) = 1 by field_simp, one_smul]
    · rintro _ ⟨x, rfl⟩
      obtain ⟨Ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rw [hp.eigenIdempotent_mk hpt hbt χc hχc hχ hS Ψ]
      refine Submodule.smul_mem _ _ ?_
      obtain ⟨c, hc⟩ := hspan _ (hp.lowerCochain_mem_relativeTwistedCocycles χ Ψ.2)
      refine ⟨c, ((Submodule.Quotient.eq _).2 ?_).symm⟩
      show realCover χ p b 2 _ - (R c : singularCochain E ℝ 2) ∈
        relativeCoboundaries ℝ E ℝ (p ⁻¹' S) 2
      rw [hRv, ← map_sub]
      exact hp.realCover_mem_relativeCoboundaries χ hc
  -- the values of the form
  have hval : ∀ c, P (r c) (r c) =
      (Fintype.card G : ℝ) / 2 * (∑ i, ∑ j, c i * A i j * conj (c j)).re := fun c => by
    show P (Submodule.Quotient.mk (R c)) (Submodule.Quotient.mk (R c)) = _
    rw [hPv]
    simp only [hRv, hp.linearCombination_cup_realCover hχ, hAφ]
  let C : LinearMap.BilinForm ℝ (Fin k → ℂ) :=
    LinearMap.mk₂ ℝ (fun c d => (∑ i, ∑ j, c i * A i j * conj (d j)).re)
      (fun c c' d => by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, Complex.add_re])
      (fun t c d => by
        simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
          Complex.re_ofReal_mul])
      (fun c d d' => by
        simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib, Complex.add_re])
      (fun t c d => by
        simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul, map_mul, Complex.conj_ofReal,
          mul_left_comm _ (t : ℂ), ← Finset.mul_sum, Complex.re_ofReal_mul])
  have hC : C.IsSymm := ⟨fun c d => by
    show (∑ i, ∑ j, c i * A i j * conj (d j)).re = (∑ i, ∑ j, d i * A i j * conj (c j)).re
    rw [← Complex.conj_re, map_sum, Finset.sum_comm]
    simp only [map_sum]
    rw [Finset.sum_comm]
    refine congrArg Complex.re ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    simp only [map_mul, Complex.conj_conj]
    rw [show conj (A j i) = A i j from hA.apply i j]
    ring⟩
  rw [← signatureOn_realification hA hC fun c => rfl, ← hrange]
  refine LinearMap.BilinForm.signatureOn_eq_of_pullback P C (p := r)
    (p' := Real.sqrt ((Fintype.card G : ℝ) / 2) • LinearMap.id) rfl ?_ fun c => ?_
  · rw [LinearMap.range_smul _ _ (Real.sqrt_pos.2 (half_pos hn)).ne', LinearMap.range_id]
  · simp only [hval, LinearMap.smul_apply, LinearMap.id_apply, map_smul, smul_eq_mul, ← mul_assoc,
      Real.mul_self_sqrt (half_pos hn).le]
    rfl

end Knot.CassonGordon
