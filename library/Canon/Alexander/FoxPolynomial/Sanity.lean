/-
Tests for the Alexander polynomials of links computed by free differential calculus.
-/
import Canon.Alexander.FoxPolynomial
import Canon.Lemmas.Alexander.FoxPolynomial
import Canon.Lemmas.Alexander.FoxPolynomialCyclic
import Canon.Lemmas.Alexander.SmallPresentations
import Canon.Lemmas.Alexander.IntProdFreeGroup
import Canon.Lemmas.Kirby.HopfComplement
import Canon.Lemmas.Knot.ChainLinkGroup
import Canon.Lemmas.Knot.GreatCircleGroup

/-!
# Tests for `Knot.Link.IsFoxAlexanderPolynomial`

The notion agrees with `Knot.Link.IsMultivariableAlexanderPolynomial`, the orders of the
Alexander module, for knots and for links; so it is unique up to units, whichever presentation,
base point and abelianisation are used, and it contains every associate of a member.  The great
circle has the units `± t^k`, the Hopf link the units `± t₀^a t₁^b`, and the chain of three
circles, a great circle with two circles linked with it, exactly the associates of `t₀ - 1` for
the variable of the middle circle: `1`, `0` and `t₁ - 1` are none of them.
-/

namespace Knot.Link.FoxSanity

open scoped Manifold
open Metric AddMonoidAlgebra

/-- Link. For a knot or a link every Alexander polynomial in the sense of Fox is an order of
the Alexander module. -/
theorem isMultivariable {n : ℕ} (hn : 0 < n)
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (Δ : AddMonoidAlgebra ℤ (Fin n → ℤ)) (h : L.IsFoxAlexanderPolynomial Δ) :
    L.IsMultivariableAlexanderPolynomial Δ :=
  h.isMultivariableAlexanderPolynomial_of_pos hn

/-- Property. An associate of a polynomial is a polynomial. -/
theorem of_associated {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {Δ Δ' : AddMonoidAlgebra ℤ (Fin n → ℤ)} (h : L.IsFoxAlexanderPolynomial Δ)
    (hΔ : Associated Δ Δ') : L.IsFoxAlexanderPolynomial Δ' := by
  obtain ⟨x, ψ, k, m, r, e, hψ, hker, hmer, hle, hdvd⟩ := h
  exact ⟨x, ψ, k, m, r, e, hψ, hker, hmer,
    hle.trans (Ideal.span_singleton_eq_span_singleton.2 hΔ).le,
    fun d hd => hΔ.dvd_iff_dvd_right.1 (hdvd d hd)⟩

/-- Link. For a knot or a link with a finitely presented group, the Alexander polynomials in the
sense of Fox are the orders of the Alexander module, so any finite presentation gives the same
ones. -/
theorem iff_isMultivariable {n : ℕ} (hn : 0 < n)
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) {x : L.complement} {k m : ℕ}
    (r : Fin m → FreeGroup (Fin k))
    (e : PresentedGroup (Set.range r) ≃* FundamentalGroup L.complement x)
    (Δ : AddMonoidAlgebra ℤ (Fin n → ℤ)) :
    L.IsFoxAlexanderPolynomial Δ ↔ L.IsMultivariableAlexanderPolynomial Δ := by
  refine ⟨fun h => h.isMultivariableAlexanderPolynomial_of_pos hn, fun h => ?_⟩
  obtain ⟨Δ₀, h₀⟩ := exists_isFoxAlexanderPolynomial_of_mulEquiv hn r e
  exact of_associated h₀
    ((h₀.isMultivariableAlexanderPolynomial_of_pos hn).associated_sphere h)

/-- Property. For a knot or a link the polynomial is determined up to units: it depends neither
on the presentation, nor on the base point, nor on the abelianisation. -/
theorem associated {n : ℕ} (hn : 0 < n)
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (Δ Δ' : AddMonoidAlgebra ℤ (Fin n → ℤ)) (h : L.IsFoxAlexanderPolynomial Δ)
    (h' : L.IsFoxAlexanderPolynomial Δ') : Associated Δ Δ' :=
  h.associated_of_pos h' hn

/-- Value. The great circle, one generator and no relator: the empty minor is `1`, so `1` is a
polynomial of the unknot. -/
theorem greatCircle_one :
    SphereTube.greatCircle.IsFoxAlexanderPolynomial (1 : AddMonoidAlgebra ℤ (Fin 1 → ℤ)) := by
  obtain ⟨x⟩ := (inferInstance : PathConnectedSpace SphereTube.greatCircle.complement).nonempty
  obtain ⟨r, ⟨e⟩⟩ := PresentedGroup.exists_mulEquiv_int
  obtain ⟨ψ, hψ, hker, hmer⟩ := SphereTube.greatCircle.exists_monoidHom_meridian x
  refine ⟨x, ψ, 1, 0, r, e.trans (SphereTube.groupEquiv x).symm, hψ, hker, hmer, ?_, ?_⟩
  · rw [Ideal.span_singleton_one]
    exact le_top
  · intro d hd
    refine Ideal.mem_span_singleton.1 (hd (Ideal.subset_span ?_))
    refine ⟨fun i => absurd i.isLt (by simp), fun i => absurd i.isLt (by simp), ?_⟩
    have : IsEmpty (Fin (Fintype.card (Fin 1) - 1)) := ⟨fun i => absurd i.isLt (by simp)⟩
    exact Matrix.det_isEmpty.symm

/-- Value. The great circle has exactly the units for polynomials, so not `0`. -/
theorem greatCircle_iff (Δ : AddMonoidAlgebra ℤ (Fin 1 → ℤ)) :
    SphereTube.greatCircle.IsFoxAlexanderPolynomial Δ ↔ IsUnit Δ := by
  rw [← associated_one_iff_isUnit]
  exact ⟨fun h => associated one_pos _ _ _ h greatCircle_one,
    fun h => of_associated greatCircle_one h.symm⟩

/-- Value. The Hopf link has exactly the units for polynomials, so not `0`. -/
theorem hopf_iff (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (h₀ : ∀ t : ℝ, ((L 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0])
    (h₁ : ∀ t : ℝ, ((L 1 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = !₂[0, 0, Real.cos t, Real.sin t])
    (Δ : AddMonoidAlgebra ℤ (Fin 2 → ℤ)) :
    L.IsFoxAlexanderPolynomial Δ ↔ IsUnit Δ := by
  obtain rfl := Kirby.eq_complexHopf h₀ h₁
  have := Kirby.complexHopf.pathConnectedSpace_complement_sphere
  obtain ⟨x⟩ := (inferInstance : Nonempty Kirby.complexHopf.complement)
  obtain ⟨ψ, hψ, hker, -⟩ := Kirby.complexHopf.exists_monoidHom_meridian x
  have hbot := Kirby.commutator_fundamentalGroup_complement_complexHopf x
  have hinj : Function.Injective ψ := (MonoidHom.ker_eq_bot_iff ψ).1 (hker.trans hbot)
  obtain ⟨e⟩ := PresentedGroup.exists_mulEquiv_int_prod_int
  rw [isFoxAlexanderPolynomial_iff_of_mulEquiv le_rfl _
    (e.trans (MulEquiv.ofBijective ψ ⟨hinj, hψ⟩).symm)]
  have hc := Kirby.commutator_fundamentalGroup_complement_complexHopf
  refine ⟨fun h => h.isUnit_of_commutator_eq_bot hc, fun hΔ => ?_⟩
  obtain ⟨Δ₀, hΔ₀⟩ := Kirby.complexHopf.exists_isMultivariableAlexanderPolynomial
  exact hΔ₀.of_associated
    (associated_of_dvd_dvd (hΔ₀.isUnit_of_commutator_eq_bot hc).dvd hΔ.dvd)

/-- Value. The chain of three circles has exactly the associates of `t₀ - 1`, the variable of
the middle circle. -/
theorem chain_iff (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3)
    (h₀ : ∀ t : ℝ, ((L 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0])
    (h₁ : ∀ t : ℝ, ((L 1 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = !₂[0, 0, Real.cos t, Real.sin t])
    (h₂ : ∀ t : ℝ, ((L 2 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) =
        !₂[√2 / 2, 0, √2 / 2 * Real.cos t, √2 / 2 * Real.sin t])
    (Δ : AddMonoidAlgebra ℤ (Fin 3 → ℤ)) :
    L.IsFoxAlexanderPolynomial Δ ↔ Associated Δ (single (Pi.single 0 1) 1 - 1) := by
  obtain rfl := ChainLink.eq_chainLink L h₀ h₁ h₂
  obtain ⟨e, he⟩ := ChainLink.exists_mulEquiv
  obtain ⟨e'⟩ := PresentedGroup.exists_mulEquiv_int_prod_freeGroup
  rw [isFoxAlexanderPolynomial_iff_of_mulEquiv (by lia) _ (e'.trans e.symm)]
  obtain ⟨ψ, hψ, hker, hmer⟩ := ChainLink.chainLink.exists_monoidHom_meridian ChainLink.base
  have hΔ := Alexander.isOrder_multiModule_iff_single_sub_one e ψ hψ hker 0 fun j hj =>
    toAdd_apply_eq_zero_of_map_complementInclusion_eq_one ψ hker hmer (he j hj)
  constructor
  · intro h
    exact h.associated_sphere ⟨ChainLink.base, ψ, hψ, hker, hmer, (hΔ _).2 (Associated.refl _)⟩
  · intro h
    exact ⟨ChainLink.base, ψ, hψ, hker, hmer, (hΔ Δ).2 h⟩

/-- Non-example. Neither `1`, nor `0`, nor `t₁ - 1` is a polynomial of the chain of three
circles. -/
theorem chain_not (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3)
    (h₀ : ∀ t : ℝ, ((L 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0])
    (h₁ : ∀ t : ℝ, ((L 1 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = !₂[0, 0, Real.cos t, Real.sin t])
    (h₂ : ∀ t : ℝ, ((L 2 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) =
        !₂[√2 / 2, 0, √2 / 2 * Real.cos t, √2 / 2 * Real.sin t]) :
    ¬L.IsFoxAlexanderPolynomial 1 ∧ ¬L.IsFoxAlexanderPolynomial 0 ∧
      ¬L.IsFoxAlexanderPolynomial (single (Pi.single 1 1) 1 - 1) := by
  simp only [chain_iff L h₀ h₁ h₂]
  have key : ∀ q : (Fin 3 → ℤ) →+ ℤ, q (Pi.single 0 1) = 0 → ∀ p,
      Associated p (single (Pi.single 0 1) 1 - 1) → mapDomainRingHom ℤ q p = 0 := by
    intro q hq p hp
    have h := hp.map (mapDomainRingHom ℤ q)
    rw [← associated_zero_iff_eq_zero]
    refine h.trans (Associated.of_eq ?_)
    rw [map_sub, map_one, mapDomainRingHom_apply, mapDomain_single, hq]
    exact sub_self _
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h' := key 0 rfl 1 h
    rw [map_one] at h'
    exact one_ne_zero h'
  · have h' := (associated_zero_iff_eq_zero _).1 h.symm
    have h'' := congrArg (fun p => p.coeff (Pi.single (0 : Fin 3) 1)) h'
    simp [AddMonoidAlgebra.one_def] at h''
  · have h' := key (Pi.evalAddMonoidHom (fun _ : Fin 3 => ℤ) 1) (by simp) _ h
    rw [map_sub, map_one, mapDomainRingHom_apply, mapDomain_single] at h'
    have he : Pi.evalAddMonoidHom (fun _ : Fin 3 => ℤ) 1 (Pi.single (1 : Fin 3) (1 : ℤ)) = 1 := by
      simp
    rw [he, sub_eq_zero, AddMonoidAlgebra.one_def] at h'
    exact absurd (AddMonoidAlgebra.single_left_injective one_ne_zero h') one_ne_zero

/-- Example. The Hopf link and the chain of three circles exist, with the polynomials `1` and
`t₀ - 1`. -/
theorem exists_hopf_chain :
    (∃ L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2,
      L.IsFoxAlexanderPolynomial 1 ∧ ¬L.IsFoxAlexanderPolynomial 0) ∧
    ∃ L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3,
      L.IsFoxAlexanderPolynomial (single (Pi.single 0 1) 1 - 1) ∧
        ¬L.IsFoxAlexanderPolynomial 1 := by
  have h₀ := fun t => (ChainLink.chainLink_apply 0 t).trans (ChainLink.curve_zero_eq t)
  have h₁ := fun t => (ChainLink.chainLink_apply 1 t).trans (ChainLink.curve_one_eq t)
  have h₂ := fun t => (ChainLink.chainLink_apply 2 t).trans (ChainLink.curve_two_eq t)
  refine ⟨⟨Kirby.complexHopf,
    (hopf_iff _ Kirby.coe_complexHopf_zero Kirby.coe_complexHopf_one 1).2 isUnit_one,
    fun h => not_isUnit_zero
      ((hopf_iff _ Kirby.coe_complexHopf_zero Kirby.coe_complexHopf_one 0).1 h)⟩,
    ChainLink.chainLink, (chain_iff _ h₀ h₁ h₂ _).2 (Associated.refl _),
    (chain_not _ h₀ h₁ h₂).1⟩

end Knot.Link.FoxSanity
