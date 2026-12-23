import Canon.Lemmas.Manifold3.LensClassification.CrossedHomomorphism
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ClosureAlexander
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SignRoute.AuxiliaryLink

/-!
# The Alexander–Conway function along a degree and fillings with cyclic group

For a link and a degree `g ↦ ∑ aᵢ lkᵢ g` on its group, the Burau matrix of a closed braid of the
link presents the crossed homomorphisms along the degree.  So, when one element normally generates
the kernel of the degree, the Alexander–Conway function on the line `u = i θ a` is, in absolute
value, a divisor `D` of the annihilator of that element over `‖T - 1‖`.

## Main result

* `Canon.Link.exists_dvd_norm_eq`
-/

noncomputable section

open Complex Matrix LaurentPolynomial

namespace Canon.BraidWord

/-- The crossing sum of imaginary logarithms is imaginary. -/
theorem re_crossingSum_eq_zero {n : ℕ} : ∀ (w : BraidWord n) (y : Fin n → ℂ),
    (∀ p, (y p).re = 0) → (crossingSum w y).re = 0 := by
  intro w
  induction w with
  | nil => simp [crossingSum]
  | cons l w ih =>
    intro y hy
    simp only [crossingSum, add_re]
    rw [ih _ fun p => by simp only [labelBelow, Function.comp_apply, hy]]
    split_ifs <;> simp [hy]

/-- Generators cut out by the closing of a braid word present the crossed homomorphisms along a
degree `∑ aᵢ φᵢ` by a matrix whose leading minor is, in absolute value on the unit circle, the
numerator of the Alexander–Conway function. -/
theorem exists_weighted_presentation {m k : ℕ} {w : BraidWord (m + 1)} {π : Type} [Group π]
    (μ : Fin (m + 1) → π) (hgen : Subgroup.closure (Set.range μ) = ⊤)
    (hμ : colourThrough w μ = μ)
    (hext : ∀ (G : Type) [Group G] (x : Fin (m + 1) → G), colourThrough w x = x →
      ∃ ψ : π →* G, ∀ p, ψ (μ p) = x p)
    (φ : π →* Multiplicative (Fin k → ℤ)) (a : Fin k → ℤ) (ψ : π →* Multiplicative ℤ)
    (hψ : ∀ g, (ψ g).toAdd = ∑ i, a i * (φ g).toAdd i) {c : Fin (m + 1) → Fin k}
    (hdeg : ∀ p, (φ (μ p)).toAdd = Pi.single (c p) 1) :
    ∃ A : Matrix (Fin m) (Fin (m + 1)) ℤ[T;T⁻¹],
      (∀ F : π → ℤ[T;T⁻¹], (∀ g h, F (g * h) = F g + T (ψ g).toAdd * F h) →
        ∀ i, ∑ j, A i j * F (μ j) = 0) ∧
      (∀ (Q : Type) [AddCommGroup Q] [Module ℤ[T;T⁻¹] Q] (Y : Fin (m + 1) → Q),
        (∀ i, ∑ j, A i j • Y j = 0) → ∃ F : π → Q,
          (∀ g h, F (g * h) = F g + (T (ψ g).toAdd : ℤ[T;T⁻¹]) • F h) ∧ ∀ j, F (μ j) = Y j) ∧
      ∀ (θ : ℝ) (t : ℂˣ), (t : ℂ) = exp (2 * (θ * I)) →
        ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ) t (A.submatrix id Fin.castSucc).det‖ =
          ‖w.potentialNumerator fun p => (a (c p) : ℂ) * (θ * I)‖ := by
  obtain ⟨-, hrel', hext'⟩ := closure_relations μ hgen hμ hext φ hdeg
  let Φ : AddMonoidAlgebra ℤ (Fin k → ℤ) →+* ℤ[T;T⁻¹] := AddMonoidAlgebra.mapDomainRingHom ℤ
    (-(∑ i, a i • Pi.evalAddMonoidHom (fun _ : Fin k => ℤ) i))
  have hΦ : ∀ v : Fin k → ℤ, Φ (AddMonoidAlgebra.single v 1) = T (-∑ i, a i * v i) := fun v => by
    simp [Φ, AddMonoidHom.finsetSum_apply]
  have hwt : ∀ g, Φ (AddMonoidAlgebra.single (-(φ g).toAdd) 1) = T (ψ g).toAdd := fun g => by
    rw [hΦ, hψ]
    simp
  let M := (burauMatrix w (positionVariable c) - 1).submatrix Fin.castSucc id
  refine ⟨M.map Φ, fun F hF i => ?_, fun Q _ _ Y hY => ?_, fun θ t ht => ?_⟩
  · let := Module.compHom ℤ[T;T⁻¹] Φ
    exact hrel' ℤ[T;T⁻¹] F (fun g h => (hF g h).trans
      (congrArg (_ + ·) (congrArg (· * F h) (hwt g)).symm)) i
  · let := Module.compHom Q Φ
    obtain ⟨F, hF, hFμ⟩ := hext' Q Y hY
    exact ⟨F, fun g h => (hF g h).trans (congrArg (_ + ·) (congrArg (· • F h) (hwt g))), hFμ⟩
  · let E := (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) t).comp Φ
    have hT : Units.map E.toMonoidHom ∘ positionVariable c =
        fun p => Units.mk0 (exp (2 * ((a (c p) : ℂ) * (θ * I)))) (exp_ne_zero _) := by
      funext p
      refine Units.ext ?_
      show E (positionVariable c p : AddMonoidAlgebra ℤ _) = _
      simp only [positionVariable, Function.comp_apply, inverseMonomialHom_apply, toAdd_ofAdd,
        E, RingHom.comp_apply, hΦ, Units.val_mk0, LaurentPolynomial.eval₂_T,
        Units.val_zpow_eq_zpow_val, ht, ← exp_int_mul]
      congr 1
      simp [Pi.single_apply]
      ring
    have hre : (∑ p : Fin m, (a (c p.castSucc) : ℂ) * (θ * I) -
        crossingSum w fun p => (a (c p) : ℂ) * (θ * I)).re = 0 := by
      simp [re_crossingSum_eq_zero w (fun p => (a (c p) : ℂ) * (θ * I)) fun p => by simp]
    rw [potentialNumerator, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_exp, hre, Real.exp_zero, one_mul, RingHom.map_det, RingHom.mapMatrix_apply, ← hT,
      ← map_burauMatrix]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [M, E, hij]

end Canon.BraidWord

namespace Canon.Link

variable (L : Link)

/-- The exponents of all variables, combined with the weights `a`. -/
def weightHom (a : Fin L.numComponents → ℤ) : (Fin L.numComponents → ℤ) →+ ℤ :=
  ∑ i, a i • Pi.evalAddMonoidHom (fun _ : Fin L.numComponents => ℤ) i

/-- The degree `g ↦ ∑ aᵢ lkᵢ g` on the group of the link. -/
def weightedDegree (a : Fin L.numComponents → ℤ) (X : ↥(L.sphereImage)ᶜ) :
    knotGroup L.sphereImage X →* Multiplicative ℤ :=
  (AddMonoidHom.toMultiplicative (L.weightHom a)).comp
    (L.angleHom X)

theorem weightedDegree_apply (a : Fin L.numComponents → ℤ) (X : ↥(L.sphereImage)ᶜ)
    (g : knotGroup L.sphereImage X) :
    (L.weightedDegree a X g).toAdd = ∑ i, a i * (L.angleHom X g).toAdd i := by
  simp [weightedDegree, weightHom, AddMonoidHom.finsetSum_apply]

/-- For a closed braid of the link, the crossed homomorphisms along a degree are presented by a
matrix whose leading minor is, in absolute value, the Alexander–Conway function times the
distance of the last variable from one. -/
theorem exists_minor {f : (Fin L.numComponents → ℂ) → ℂ} (hf : L.IsAlexanderConwayFunction f)
    (a : Fin L.numComponents → ℤ) :
    ∃ (x : ↥L.complement) (m : ℕ)
      (μ : Fin (m + 1) → knotGroup L.sphereImage (L.complementMap x))
      (A : Matrix (Fin m) (Fin (m + 1)) ℤ[T;T⁻¹]) (l : Fin L.numComponents),
      Subgroup.closure (Set.range μ) = ⊤ ∧
      (L.weightedDegree a (L.complementMap x) (μ (Fin.last m))).toAdd = a l ∧
      (∀ F : knotGroup L.sphereImage (L.complementMap x) → ℤ[T;T⁻¹],
        (∀ g h, F (g * h) =
          F g + T (L.weightedDegree a (L.complementMap x) g).toAdd * F h) →
        ∀ i, ∑ j, A i j * F (μ j) = 0) ∧
      (∀ (Q : Type) [AddCommGroup Q] [Module ℤ[T;T⁻¹] Q] (Y : Fin (m + 1) → Q),
        (∀ i, ∑ j, A i j • Y j = 0) → ∃ F : knotGroup L.sphereImage (L.complementMap x) → Q,
          (∀ g h, F (g * h) =
            F g + (T (L.weightedDegree a (L.complementMap x) g).toAdd : ℤ[T;T⁻¹]) • F h) ∧
          ∀ j, F (μ j) = Y j) ∧
      ∀ (θ : ℝ) (t : ℂˣ), (t : ℂ) = exp (2 * (θ * I)) → (t : ℂ) ^ a l ≠ 1 →
        ‖f fun i => (a i : ℂ) * (θ * I)‖ * ‖(t : ℂ) ^ a l - 1‖ =
          ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ) t (A.submatrix id Fin.castSucc).det‖ := by
  obtain ⟨L₁, hiso, hg⟩ := L.exists_isIsotopic_isGeneric
  obtain ⟨⟨L', φ', hφ'⟩, rfl, -⟩ :=
    (L₁.blackboard hg.immersed).exists_isIsotopic_toLink_eq hiso.symm
  obtain ⟨N, β, c, hc⟩ := BraidGroup.exists_isLabelledClosure ⟨L', φ', hφ'⟩
  obtain ⟨w, rfl⟩ := BraidGroup.ofWord_surjective β
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := by
    obtain ⟨p, -⟩ := hc.surjective ⟨0, Nat.pos_of_ne_zero hf.1.1⟩
    exact ⟨N - 1, by have := p.isLt; omega⟩
  have hnum := hf.2 φ' hφ' n w c hc
  obtain ⟨v, hvw, L₀, hL₀, strand, e, hP, hlab, ψ, g, H, -⟩ := hc
  obtain ⟨x, φ, hφ, μ, hgen, hμ, hdeg, hext⟩ :=
    BraidWord.exists_closure_generators_of_isotopy (hP.visits hL₀) (f := e.symm ∘ c) hlab e ψ g H
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at hdeg
  have hφang : φ = L'.angleHom (L'.complementMap x) := hφ.unique _ (L'.isLinkingHom_angleHom x)
  have hψ : ∀ g, (L'.weightedDegree a (L'.complementMap x) g).toAdd =
      ∑ i, a i * (φ g).toAdd i := fun g => by rw [hφang]; exact L'.weightedDegree_apply a _ g
  obtain ⟨A, hA, hA', hval⟩ := BraidWord.exists_weighted_presentation μ hgen hμ hext φ a
    (L'.weightedDegree a (L'.complementMap x)) hψ hdeg
  refine ⟨x, n, μ, A, c (Fin.last n), hgen, ?_, hA, hA', fun θ t ht hne => ?_⟩
  · rw [hψ, hdeg]
    simp [Pi.single_apply]
  · set u : Fin L'.numComponents → ℂ := fun i => (a i : ℂ) * (θ * I)
    have hexp : ∀ i, exp (2 * u i) = (t : ℂ) ^ a i := fun i => by
      rw [ht, ← exp_int_mul]
      congr 1
      simp only [u]
      ring
    have hne' : exp (u (c (Fin.last n))) ≠ exp (-u (c (Fin.last n))) := fun h => hne <| by
      rw [← hexp, two_mul, exp_add]
      nth_rw 2 [h]
      rw [← exp_add, add_neg_cancel, exp_zero]
    have hone : ‖exp (u (c (Fin.last n)))‖ = 1 := by
      rw [norm_exp]; simp [u]
    have h := hnum u hne'
    rw [BraidWord.potentialNumerator_eq_of_ofWord_eq hvw.symm] at h
    rw [hval θ t ht, show (fun p => (a (c p) : ℂ) * (θ * I)) = u ∘ c from rfl, ← h, norm_mul, ← hexp,
      show exp (2 * u (c (Fin.last n))) - 1 = exp (u (c (Fin.last n))) *
        (exp (u (c (Fin.last n))) - exp (-u (c (Fin.last n)))) by
      rw [mul_sub, ← exp_add, ← exp_add, add_neg_cancel, exp_zero, two_mul],
      norm_mul, hone, one_mul]

/-- **The Alexander–Conway function under a filling with cyclic group.** Suppose that the kernel
of the degree `∑ aᵢ lkᵢ` is normally generated by `s`, that some element has degree one and that
`d` annihilates the values at `s` of all crossed homomorphisms. Then some divisor `D` of `d` has
the absolute value of `(T - 1)` times the Alexander–Conway function along the line of the
weights. -/
theorem exists_dvd_norm_eq {f : (Fin L.numComponents → ℂ) → ℂ}
    (hf : L.IsAlexanderConwayFunction f) (a : Fin L.numComponents → ℤ) {X : ↥(L.sphereImage)ᶜ}
    {s g₁ : knotGroup L.sphereImage X}
    (hg₁ : L.weightedDegree a X g₁ = Multiplicative.ofAdd 1) (hs : L.weightedDegree a X s = 1)
    (hker : (L.weightedDegree a X).ker ≤ Subgroup.normalClosure {s}) {d : ℤ[T;T⁻¹]}
    (hd : ∀ (Q : Type) [AddCommGroup Q] [Module ℤ[T;T⁻¹] Q] (F : knotGroup L.sphereImage X → Q),
      (∀ g h, F (g * h) = F g + (T (L.weightedDegree a X g).toAdd : ℤ[T;T⁻¹]) • F h) →
        d • F s = 0) :
    ∃ D : ℤ[T;T⁻¹], D ∣ d ∧ ∀ (θ : ℝ) (t : ℂˣ), (t : ℂ) = exp (2 * (θ * I)) →
      (∀ i, (t : ℂ) ^ a i ≠ 1) →
      ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ) t D‖ =
        ‖(t : ℂ) - 1‖ * ‖f fun i => (a i : ℂ) * (θ * I)‖ := by
  obtain ⟨x, m, μ, A, l, hgen, hl, hrel, hext, hval⟩ := L.exists_minor hf a
  have := L.pathConnectedSpace_compl_sphereImage
  let p := PathConnectedSpace.somePath X (L.complementMap x)
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPath p
  have he : ∀ g, L.weightedDegree a (L.complementMap x) (e g) = L.weightedDegree a X g := fun g => by
    refine Multiplicative.toAdd.injective ?_
    rw [weightedDegree_apply, weightedDegree_apply, L.angleHom_conj p g]
  obtain ⟨D, hD, hDm⟩ := Manifold3.LensClassification.exists_dvd_and_mul_eq
    (L.weightedDegree a (L.complementMap x)) μ hgen A hrel hext (s := e s) (g₁ := e g₁)
    ((he _).trans hg₁) ((he _).trans hs) (fun g hg => by
      obtain ⟨g, rfl⟩ := e.surjective g
      have hg' : g ∈ (L.weightedDegree a X).ker := (he g).symm.trans hg
      have := Subgroup.mem_map_of_mem e.toMonoidHom (hker hg')
      rwa [Subgroup.map_normalClosure _ _ e.surjective, Set.image_singleton] at this)
    (d := d) fun Q _ _ F hF => hd Q (fun g => F (e g)) fun g h => by
      rw [← he g, map_mul, hF]
  rw [hl] at hDm
  refine ⟨D, hD, fun θ t ht hne => ?_⟩
  have h := congrArg norm (congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) t) hDm)
  rw [map_mul, map_mul, map_sub, map_sub, map_one, LaurentPolynomial.eval₂_T,
    LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, zpow_one,
    norm_mul, norm_mul, ← hval θ t ht (hne l), ← mul_assoc] at h
  exact mul_right_cancel₀ (norm_ne_zero_iff.2 (sub_ne_zero.2 (hne l))) h

end Canon.Link

end
