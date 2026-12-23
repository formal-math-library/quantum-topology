/-
The Alexander polynomial of a link from the homology of its universal abelian covering.
-/
import Canon.Lemmas.Alexander.ClosedBraid
import Canon.Lemmas.Alexander.FoxPolynomialCyclic
import Canon.Lemmas.Alexander.McMullen.RationalSplitting
import Canon.Lemmas.Alexander.MultivariableInvariance
import Canon.Lemmas.Checks.FibreHomology.Presentation
import Canon.Lemmas.Covering.InfiniteCyclic
import Canon.Lemmas.Covering.Existence
import Canon.Lemmas.Knot.KnotGroupPresentation
import Canon.Lemmas.StandardForms.Torres.ClosedBraid
import Canon.Lemmas.StandardForms.Torres.DeficiencyOne

/-!
# The Alexander polynomial and the universal abelian covering

Let `L` be a link with `n ≥ 1` components in the 3-sphere, `X` its complement and `p : E → X` the
universal abelian covering, with the group `ℤⁿ` of covering transformations: a path over a meridian
of the `i`-th component ends at the translate of its start by the `i`-th basis vector.  The homology
of `E` relative to the fibre of a point is a module over `ℤ[t₁^{±1}, …, tₙ^{±1}]`.  The Alexander
polynomials `Knot.Link.IsFoxAlexanderPolynomial` are the greatest common divisors of the minors of
size `k - 1` of its presentation matrices, `k` being the number of generators.

## Main results

* `Checks.FibreHomology.isFoxAlexanderPolynomial_iff`: this agreement.
* `Checks.FibreHomology.exists_covering`: the covering exists.
* `Checks.FibreHomology.range_map_eq_commutator`: the covering is the universal abelian one.
-/

open scoped Manifold
open Metric Set Alexander AddMonoidAlgebra Function

noncomputable section

namespace Checks.FibreHomology

section Ideal

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The element `Δ` is a greatest common divisor of the ideal `I`. -/
def IsIdealGCD (I : Ideal R) (Δ : R) : Prop :=
  I ≤ Ideal.span {Δ} ∧ ∀ d, I ≤ Ideal.span {d} → d ∣ Δ

/-- Associated elements are greatest common divisors of the same ideals. -/
theorem IsIdealGCD.of_associated {I : Ideal R} {Δ Δ' : R} (h : IsIdealGCD I Δ)
    (hΔ : Associated Δ Δ') : IsIdealGCD I Δ' :=
  ⟨h.1.trans (Ideal.span_singleton_le_span_singleton.2 hΔ.symm.dvd), fun d hd =>
    (h.2 d hd).trans hΔ.dvd⟩

/-- Isomorphisms of rings preserve greatest common divisors of ideals. -/
theorem IsIdealGCD.map {I : Ideal R} {Δ : R} (h : IsIdealGCD I Δ) (σ : R ≃+* S) :
    IsIdealGCD (I.map (σ : R →+* S)) (σ Δ) := by
  refine ⟨?_, fun d hd => ?_⟩
  · have h1 := Ideal.map_mono (f := (σ : R →+* S)) h.1
    rwa [Ideal.map_span, image_singleton] at h1
  · have h1 : I ≤ Ideal.span {σ.symm d} := fun x hx => by
      have h2 := hd (Ideal.mem_map_of_mem (σ : R →+* S) hx)
      rw [Ideal.mem_span_singleton] at h2 ⊢
      simpa using map_dvd σ.symm h2
    simpa using map_dvd σ (h.2 _ h1)

/-- Isomorphisms of rings preserve and reflect greatest common divisors of ideals. -/
theorem isIdealGCD_map_iff {I : Ideal R} {Δ : R} (σ : R ≃+* S) :
    IsIdealGCD (I.map (σ : R →+* S)) (σ Δ) ↔ IsIdealGCD I Δ := by
  refine ⟨fun h => ?_, fun h => h.map σ⟩
  have h1 := h.map σ.symm
  rwa [Ideal.map_of_equiv, RingEquiv.symm_apply_apply] at h1

end Ideal

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {Δ : AddMonoidAlgebra ℤ (Fin n → ℤ)}

/-- An element associated to an Alexander polynomial is an Alexander polynomial. -/
theorem isFoxAlexanderPolynomial_of_associated (h : L.IsFoxAlexanderPolynomial Δ)
    {Δ' : AddMonoidAlgebra ℤ (Fin n → ℤ)} (hΔ : Associated Δ Δ') :
    L.IsFoxAlexanderPolynomial Δ' := by
  obtain ⟨x, ψ, k, m, r, e, hψ, hker, hmer, h⟩ := h
  exact ⟨x, ψ, k, m, r, e, hψ, hker, hmer, IsIdealGCD.of_associated h hΔ⟩

/-- The Alexander polynomials are read from any finite presentation of the group at any base point
and the character that sends the meridians to the basis vectors. -/
theorem isFoxAlexanderPolynomial_iff_isIdealGCD (hn : 0 < n) {x : L.complement}
    {ψ : FundamentalGroup L.complement x →* Multiplicative (Fin n → ℤ)} (hψ : Surjective ψ)
    (hmer : ∀ i g, L.IsMeridian i g → ψ g = Multiplicative.ofAdd (Pi.single i 1)) {k m : ℕ}
    (r : Fin m → FreeGroup (Fin k))
    (e : PresentedGroup (range r) ≃* FundamentalGroup L.complement x) :
    L.IsFoxAlexanderPolynomial Δ ↔ IsIdealGCD ((multiMatrix r (ψ.comp
      (e.toMonoidHom.comp (PresentedGroup.mk (range r))))).elementaryIdeal 1) Δ := by
  obtain ⟨a⟩ := L.nonempty_abelianization_addEquiv_sphere x
  have hker := Abelianization.ker_eq_commutator_of_surjective a ψ hψ
  have key : ∀ Δ, IsIdealGCD ((multiMatrix r (ψ.comp
      (e.toMonoidHom.comp (PresentedGroup.mk (range r))))).elementaryIdeal 1) Δ →
        L.IsFoxAlexanderPolynomial Δ := fun Δ h => by
    rw [← MonoidHom.comp_assoc, ← matrix_map_lift] at h
    exact ⟨x, ψ, k, m, r, e, hψ, hker, hmer, h⟩
  refine ⟨fun h => ?_, key Δ⟩
  have := isGCDMonoid_int_pi n
  obtain ⟨Δ₀, h₀⟩ := Module.exists_isOrder (R := AddMonoidAlgebra ℤ (Fin n → ℤ))
    (M := MultiModule ψ hψ)
  have h1 : IsIdealGCD ((multiMatrix r (ψ.comp
      (e.toMonoidHom.comp (PresentedGroup.mk (range r))))).elementaryIdeal 1) Δ₀ := by
    rw [← MonoidHom.comp_assoc, ← matrix_map_lift]
    rcases (show n = 1 ∨ 2 ≤ n by lia) with rfl | hn'
    · exact (isOrder_multiModule_iff_matrix_one ψ hψ r e Δ₀).1 h₀
    · exact (isOrder_multiModule_iff_matrix hn' ψ hψ r e Δ₀).1 h₀
  exact h1.of_associated ((key Δ₀ h1).associated_of_pos h hn)

/-- The inversion of all variables. -/
def invert (n : ℕ) : AddMonoidAlgebra ℤ (Fin n → ℤ) ≃+* AddMonoidAlgebra ℤ (Fin n → ℤ) :=
  mapDomainRingEquiv ℤ (AddEquiv.neg (Fin n → ℤ))

/-- The inversion of all variables is an involution. -/
theorem invert_invert (q : AddMonoidAlgebra ℤ (Fin n → ℤ)) : invert n (invert n q) = q :=
  mapDomain_neg_mapDomain_neg q

/-- The inversion of all variables changes an Alexander polynomial by a unit. -/
theorem associated_invert (hn : 0 < n) (h : L.IsMultivariableAlexanderPolynomial Δ) :
    Associated (invert n Δ) Δ := by
  rcases (show n = 1 ∨ 2 ≤ n by lia) with rfl | hn'
  · have := L.pathConnectedSpace_complement_sphere
    let A := mapDomainRingEquiv ℤ (AddEquiv.funUnique (Fin 1) ℤ)
    have hA : ∀ q, LaurentPolynomial.invert (A q) = A (invert 1 q) := fun q => by
      induction q using AddMonoidAlgebra.induction_on with
      | of v =>
        change LaurentPolynomial.invert (mapDomain _ (single _ _)) =
          mapDomain _ (mapDomain _ (single _ _))
        rw [mapDomain_single, mapDomain_single, mapDomain_single]
        exact LaurentPolynomial.invert_T _
      | add x y hx hy => simp only [map_add, hx, hy]
      | smul c x hx => simp only [map_zsmul, hx]
    have h2 := h.isAlexanderPolynomial.associated_invert_of_knot.map A.symm
    rwa [hA, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply] at h2
  · obtain ⟨ν, hν, -⟩ := StandardForms.Torres.exists_symmetry_exponents hn' L h
    have h2 : invert n Δ = (-1) ^ n * single (fun i => ν i - 1) 1 * Δ := hν
    rw [h2]
    exact associated_unit_mul_left _ _ ((isUnit_one.neg.pow n).mul (int_isUnit_iff.2 ⟨_, .inl rfl⟩))

/-- The inversion of all variables preserves the Alexander polynomials. -/
theorem isFoxAlexanderPolynomial_invert_iff (hn : 0 < n) :
    L.IsFoxAlexanderPolynomial (invert n Δ) ↔ L.IsFoxAlexanderPolynomial Δ := by
  have key {Δ} (h : L.IsFoxAlexanderPolynomial Δ) : L.IsFoxAlexanderPolynomial (invert n Δ) :=
    isFoxAlexanderPolynomial_of_associated h
      (associated_invert hn (h.isMultivariableAlexanderPolynomial_of_pos hn)).symm
  exact ⟨fun h => invert_invert Δ ▸ key h, key⟩

/-- The matrix of free differentials along the inverse character. -/
theorem multiMatrix_inv {α ι : Type*} [DecidableEq α] (r : ι → FreeGroup α)
    (χ : FreeGroup α →* Multiplicative (Fin n → ℤ)) :
    multiMatrix r ((MulEquiv.inv (Multiplicative (Fin n → ℤ))).toMonoidHom.comp χ) =
      (multiMatrix r χ).map (invert n) := by
  refine Matrix.ext fun i j => ?_
  change multiHom _ (FreeGroup.foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) (r i))) =
    invert n (multiHom χ (FreeGroup.foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) (r i))))
  induction FreeGroup.foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) (r i)) using
    MonoidAlgebra.induction_on with
  | of g =>
    rw [multiHom_of, multiHom_of]
    exact (mapDomain_single (f := AddEquiv.neg (Fin n → ℤ)) (r := (1 : ℤ))).symm
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul c x hx => simp only [map_zsmul, hx]

section Covering

variable {X E A : Type} [TopologicalSpace X] [TopologicalSpace E] [AddCommGroup A] [AddAction A E]
  {p : E → X} (hp : IsAddQuotientCoveringMap p A) {e : E}

/-- The loop below a path from `e` to `a +ᵥ e`. -/
def loopOver {a : A} (Γ : Path e (a +ᵥ e)) : FundamentalGroup X (p e) :=
  FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk ((Γ.map hp.continuous).cast rfl (hp.map_vadd a).symm))

/-- The character `deckChar` on the loop below a path from `e` to `a +ᵥ e`. -/
theorem deckChar_loopOver {a : A} (Γ : Path e (a +ᵥ e)) :
    deckChar hp e (loopOver hp Γ) = Multiplicative.ofAdd (-a) := by
  have h : loopOver hp Γ = (loopBelow hp Γ.symm)⁻¹ := by
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
    change p (Γ t) = p (Γ (unitInterval.symm (unitInterval.symm t)))
    rw [unitInterval.symm_symm]
  rw [h, map_inv, deckChar_loopBelow, ofAdd_neg]

/-- Every loop of the base is the loop below a path that starts at `e`. -/
theorem exists_loopOver_eq (g : FundamentalGroup X (p e)) :
    ∃ (a : A) (Γ : Path e (a +ᵥ e)), loopOver hp Γ = g := by
  obtain ⟨a, Γ, rfl⟩ := exists_loopBelow_eq hp g
  exact ⟨-a, (shift hp (-a) Γ).cast (neg_vadd_vadd a e).symm rfl,
    congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => hp.map_vadd (-a)))⟩

end Covering

section Main

variable {E : Type} [TopologicalSpace E] [AddAction (Fin n → ℤ) E] [PathConnectedSpace E]
  {p : E → L.complement} (hp : IsAddQuotientCoveringMap p (Fin n → ℤ)) {e : E}
  (hmer : ∀ i a (Γ : Path e (a +ᵥ e)), L.IsMeridian i (loopOver hp Γ) → a = Pi.single i 1)

include hmer in
/-- **The Alexander polynomial of a link is read from its universal abelian covering.**  Let
`p : E → X` be the universal abelian covering of the complement `X` of a link with `n ≥ 1`
components, on which `ℤⁿ` acts so that a path over a meridian of the `i`-th component ends at the
translate of its start by the `i`-th basis vector.  Let the matrix `R` present the homology of `E`
relative to the fibre of a point: `f` is onto and the rows of `R` span its kernel.  The Alexander
polynomials of the link are the greatest common divisors of the first elementary ideal of `R`. -/
theorem isFoxAlexanderPolynomial_iff (hn : 0 < n) {ι κ : Type*} [Fintype κ]
    (R : Matrix ι κ (AddMonoidAlgebra ℤ (Fin n → ℤ)))
    (f : (κ → AddMonoidAlgebra ℤ (Fin n → ℤ)) →ₗ[AddMonoidAlgebra ℤ (Fin n → ℤ)]
      FibreModule hp (p e)) (hf : Surjective f)
    (hR : LinearMap.ker f = Submodule.span (AddMonoidAlgebra ℤ (Fin n → ℤ)) (range R)) :
    L.IsFoxAlexanderPolynomial Δ ↔ IsIdealGCD (R.elementaryIdeal 1) Δ := by
  obtain ⟨k, m, r, ⟨φ⟩⟩ : ∃ (k m : ℕ) (r : Fin m → FreeGroup (Fin k)),
      Nonempty (PresentedGroup (range r) ≃* FundamentalGroup L.complement (p e)) := by
    rcases (show n = 1 ∨ 2 ≤ n by lia) with rfl | hn'
    · obtain ⟨m, r, h⟩ := Knot.Link.exists_deficiency_one_presentation L (p e)
      exact ⟨_, m, r, h⟩
    · obtain ⟨m, r, h⟩ := StandardForms.Torres.exists_deficiencyOne_presentation hn' L (p e)
      exact ⟨_, m, r, h⟩
  let π := φ.toMonoidHom.comp (PresentedGroup.mk (range r))
  have hπ : Surjective π := φ.surjective.comp (PresentedGroup.mk_surjective _)
  have hker : π.ker = Subgroup.normalClosure (range r) := by
    rw [← MonoidHom.comap_ker, (MonoidHom.ker_eq_bot_iff _).2 φ.injective, MonoidHom.comap_bot]
    exact QuotientGroup.ker_mk' _
  obtain ⟨f₀, hf₀, hker₀⟩ := exists_presentation hp hπ hker
  rw [Matrix.elementaryIdeal_eq_of_surjective R _ f f₀ hf hf₀ hR hker₀ 1,
    ← isIdealGCD_map_iff (invert n), ← isFoxAlexanderPolynomial_invert_iff hn]
  let ψ := (MulEquiv.inv (Multiplicative (Fin n → ℤ))).toMonoidHom.comp (deckChar hp e)
  have hψ : Surjective ψ :=
    (MulEquiv.inv (Multiplicative (Fin n → ℤ))).surjective.comp (deckChar_surjective hp)
  have hψm : ∀ i g, L.IsMeridian i g → ψ g = Multiplicative.ofAdd (Pi.single i 1) := by
    intro i g hg
    obtain ⟨a, Γ, rfl⟩ := exists_loopOver_eq hp g
    change (deckChar hp e (loopOver hp Γ))⁻¹ = _
    rw [deckChar_loopOver, hmer i a Γ hg, ofAdd_neg, inv_inv]
  rw [isFoxAlexanderPolynomial_iff_isIdealGCD hn hψ hψm r φ, MonoidHom.comp_assoc, multiMatrix_inv]
  exact iff_of_eq (congrArg (IsIdealGCD · _) (McMullen.elementaryIdeal_map
    (invert n : AddMonoidAlgebra ℤ (Fin n → ℤ) →+* AddMonoidAlgebra ℤ (Fin n → ℤ)) 1 _))

/-- A covering of the complement of a link with path connected total space and group `ℤⁿ` is the
universal abelian covering: its fundamental group is the commutator subgroup. -/
theorem range_map_eq_commutator :
    (FundamentalGroup.map ⟨p, hp.continuous⟩ e).range =
      commutator (FundamentalGroup L.complement (p e)) := by
  obtain ⟨a⟩ := L.nonempty_abelianization_addEquiv_sphere (p e)
  rw [← Abelianization.ker_eq_commutator_of_surjective a (deckChar hp e) (deckChar_surjective hp)]
  refine le_antisymm ?_ fun g hg => ?_
  · rintro _ ⟨g, rfl⟩
    exact map_mem_ker_deckChar hp g
  · obtain ⟨a, Γ, rfl⟩ := exists_loopOver_eq hp g
    rw [MonoidHom.mem_ker, deckChar_loopOver, ofAdd_eq_one, neg_eq_zero] at hg
    subst hg
    exact ⟨FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (Γ.cast rfl (zero_vadd (Fin n → ℤ) e).symm)), rfl⟩

end Main

/-- **The universal abelian covering exists.**  The complement of a link is the base of a covering
with path connected total space and group `ℤⁿ`, in which every path from a given point over a
meridian of the `i`-th component ends at the translate of this point by the `i`-th basis vector. -/
theorem exists_covering (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (x : L.complement) :
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : AddAction (Fin n → ℤ) E) (p : E → L.complement)
      (hp : IsAddQuotientCoveringMap p (Fin n → ℤ)) (e : E), PathConnectedSpace E ∧ p e = x ∧
        ∀ i a (Γ : Path e (a +ᵥ e)), L.IsMeridian i (loopOver hp Γ) → a = Pi.single i 1 := by
  obtain ⟨ψ, hψ, -, hmer⟩ := L.exists_monoidHom_meridian x
  have := L.pathConnectedSpace_complement_sphere
  have : LocallyPathConnectedSpace L.complement :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) L.complement
  obtain ⟨E, _, _, p, hp, ⟨e, rfl⟩, he⟩ :=
    exists_isQuotientCoveringMap_fundamentalGroupToMulOpposite_eq (G := Multiplicative (Fin n → ℤ))
      ((MulOpposite.opMulEquiv (M := Multiplicative (Fin n → ℤ))).toMonoidHom.comp ψ)
      (ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin 3)) L.complement)
  let act : AddAction (Fin n → ℤ) E :=
    inferInstanceAs (AddAction (Additive (Multiplicative (Fin n → ℤ))) E)
  have hpa : IsAddQuotientCoveringMap p (Fin n → ℤ) := hp.toAdditive _
  refine ⟨E, inferInstance, act, p, hpa, e, ?_, rfl, fun i a Γ hΓ => ?_⟩
  · refine hp.pathConnectedSpace_of_surjective ⟨e, rfl⟩ ?_
    rw [he]
    exact (MulOpposite.opMulEquiv (M := Multiplicative (Fin n → ℤ))).surjective.comp hψ
  · have h1 : hp.fundamentalGroupToMulOpposite ⟨e, rfl⟩ (loopOver hpa Γ) =
        MulOpposite.op (Multiplicative.ofAdd (Pi.single i 1)) := by
      rw [he]
      exact congrArg MulOpposite.op (hmer i _ hΓ)
    have h2 := hp.isCoveringMap.monodromy_eq_of_map_eq (ex := ⟨e, rfl⟩)
      (ey := ⟨a +ᵥ e, hpa.map_vadd a⟩) (γ := loopOver hpa Γ) (Γ := Path.Homotopic.Quotient.mk Γ) rfl
    have h3 : a +ᵥ e = (Pi.single i 1 : Fin n → ℤ) +ᵥ e := (congrArg Subtype.val h2).symm.trans
      (hp.fundamentalGroupToMulOpposite_apply_eq_Iff.1 h1).symm
    have := hpa.isCancelVAdd
    exact IsCancelVAdd.right_cancel a (Pi.single i 1) e h3

end Checks.FibreHomology
