/-
Invariance of the multivariable Alexander polynomials of links in the 3-sphere: reversal,
diffeomorphisms of the sphere, isotopy.
-/
import Canon.Lemmas.Alexander.Multivariable
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.Knot.TubeFlip
import Canon.Lemmas.Manifold3.OrientedSurgery

/-!
# Invariance of the multivariable Alexander polynomial

A homeomorphism between the complements of two links in the 3-sphere that carries meridians to
meridians carries the multivariable Alexander polynomials of the one link to those of the other;
if it carries meridians to inverses of meridians, every variable is inverted.  A tube of a link
gives a tube of the reversed link and of the image of the link under a diffeomorphism of the
sphere, so this applies to the reversal of all components, to diffeomorphisms of the sphere and,
by the isotopy extension theorem, to isotopies.

## Main results

* `Knot.Link.IsMultivariableAlexanderPolynomial.of_homeomorph`,
  `Knot.Link.IsMultivariableAlexanderPolynomial.of_homeomorph_inv`: transport along a
  homeomorphism of complements that respects, or inverts, the meridians.
* `Knot.Link.IsMeridian.inv_reverse`: the inverse of a meridian of a link is a meridian of the
  reversed link.
* `Knot.Link.isMultivariableAlexanderPolynomial_reverse_iff`: the multivariable Alexander
  polynomials of the reversed link are those of the link with every variable inverted;
  `Knot.Link.isSymmetrizedAlexanderPolynomial_reverse_iff`: a link and its reverse have the same
  symmetrised polynomials.
* `Knot.Link.isMultivariableAlexanderPolynomial_mapDiffeo_iff`: invariance under
  orientation-preserving diffeomorphisms of the sphere;
  `Knot.Link.isMultivariableAlexanderPolynomial_mapDiffeo_iff_of_reverses`: an
  orientation-reversing diffeomorphism inverts every variable.
* `Knot.Link.IsotopicB.isMultivariableAlexanderPolynomial_iff`,
  `Knot.Link.IsotopicB.isSymmetrizedAlexanderPolynomial_iff`: isotopic links have the same
  multivariable Alexander polynomials and the same symmetrised ones.
* `Knot.Link.isSymmetrizedAlexanderPolynomial_mapDiffeo_iff`: the symmetrised polynomials are
  invariant under every diffeomorphism of the sphere, mirror images included.
-/

open scoped Manifold ContDiff
open Metric FundamentalGroup

namespace AddMonoidAlgebra

/-- Pushing forward along two maps of the exponents, one after the other. -/
theorem mapDomain_mapDomain' {A B C : Type*} (g : B → C) (f : A → B)
    (p : AddMonoidAlgebra ℤ A) :
    AddMonoidAlgebra.mapDomain g (AddMonoidAlgebra.mapDomain f p) =
      AddMonoidAlgebra.mapDomain (g ∘ f) p := by
  ext : 1
  simp [AddMonoidAlgebra.mapDomain, Finsupp.mapDomain_comp]

/-- Pushing forward along the identity of the exponents changes nothing. -/
theorem mapDomain_id' {A : Type*} (p : AddMonoidAlgebra ℤ A) :
    AddMonoidAlgebra.mapDomain (fun a : A => a) p = p := by
  ext : 1
  exact Finsupp.mapDomain_id

/-- Inverting the variables twice gives the polynomial back. -/
theorem mapDomain_neg_mapDomain_neg {A : Type*} [AddCommGroup A] (p : AddMonoidAlgebra ℤ A) :
    AddMonoidAlgebra.mapDomain (fun w : A => -w)
      (AddMonoidAlgebra.mapDomain (fun w : A => -w) p) = p := by
  ext v
  rw [coeff_mapDomain_neg, coeff_mapDomain_neg, neg_neg]

end AddMonoidAlgebra

/-- Carrying the class of a loop along a path depends only on the points of the loop and of the
path. -/
theorem FundamentalGroup.fundamentalGroupMulEquivOfPath_mk_congr {X : Type*} [TopologicalSpace X]
    {p q r : X} (h : p = q) (μ₁ : Path p p) (μ₂ : Path q q) (hμ : ∀ s, μ₁ s = μ₂ s)
    (γ₁ : Path p r) (γ₂ : Path q r) (hγ : ∀ s, γ₁ s = γ₂ s) :
    fundamentalGroupMulEquivOfPath γ₁ (fromPath (Path.Homotopic.Quotient.mk μ₁)) =
      fundamentalGroupMulEquivOfPath γ₂ (fromPath (Path.Homotopic.Quotient.mk μ₂)) := by
  subst h
  have h1 : μ₁ = μ₂ := Path.ext (funext hμ)
  have h2 : γ₁ = γ₂ := Path.ext (funext hγ)
  rw [h1, h2]

namespace Knot

namespace Link

variable {n : ℕ} {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- The conjugate of the point `e^{2πis}` of the unit circle is the point `e^{2πi(1 - s)}`. -/
theorem conj_exp_meridian (s : unitInterval) :
    (starRingEnd ℂ) (Complex.exp (((1 : ℤ) : ℂ) * (2 * Real.pi * (s : ℝ)) * Complex.I)) =
      Complex.exp (((1 : ℤ) : ℂ) * (2 * Real.pi * ((unitInterval.symm s : unitInterval) : ℝ)) *
        Complex.I) := by
  rw [← Complex.exp_conj, unitInterval.coe_symm_eq]
  have h1 : (starRingEnd ℂ) (((1 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * ((s : ℝ) : ℂ)) * Complex.I) =
      ((1 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * (((1 - (s : ℝ) : ℝ)) : ℂ)) * Complex.I -
        2 * Real.pi * Complex.I := by
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat, map_intCast]
    push_cast
    ring
  rw [h1, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]

section Transport

/-- Meridians through a homeomorphism of complements, same direction: if a homeomorphism `c`
from the complement of `L'` to the complement of `L` carries the meridian loop of a tube `T'` of
`L'` that preserves orientation to the meridian loop of a tube `T` of `L`, then every class
whose image under `c` is a transport of the meridian class of `T` is a meridian of `L'`. -/
theorem IsMeridian.of_tube_of_homeomorph (c : L'.complement ≃ₜ L.complement) {i : Fin n}
    (T : Tube L) (T' : Tube L') (hT' : T'.PreservesOrientation (Manifold.sphereOrientation 3))
    (hb : c (T'.basePoint i) = T.basePoint i)
    (hloop : ∀ s, c (T'.torusLoop i 1 0 s) = T.torusLoop i 1 0 s)
    {x : L'.complement} {g : FundamentalGroup L'.complement x} (γ : Path (T.basePoint i) (c x))
    (hγ : fundamentalGroupMulEquivOfPath γ (T.meridianClass i) =
      FundamentalGroup.map (c : C(L'.complement, L.complement)) x g) :
    L'.IsMeridian i g := by
  have hb' : T'.basePoint i = c.symm (T.basePoint i) := by
    rw [← hb, Homeomorph.symm_apply_apply]
  refine ⟨T', hT', (γ.map c.symm.continuous).cast hb' (c.symm_apply_apply x).symm, ?_⟩
  apply (FundamentalGroup.map_homeomorph_bijective c x).1
  rw [← hγ, map_fundamentalGroupMulEquivOfPath]
  refine fundamentalGroupMulEquivOfPath_mk_congr hb
    ((T'.torusLoop i 1 0).map c.continuous) (T.torusLoop i 1 0) hloop _ _ (fun s => ?_)
  apply Subtype.ext
  simp

/-- Meridians through a homeomorphism of complements, opposite direction: if a homeomorphism
`c` from the complement of `L'` to the complement of `L` carries the meridian loop of a tube `T'`
of `L'` that preserves orientation to the reversed meridian loop of a tube `T` of `L`, then the
inverse of every class whose image under `c` is a transport of the meridian class of `T` is a
meridian of `L'`. -/
theorem IsMeridian.inv_of_tube_of_homeomorph (c : L'.complement ≃ₜ L.complement) {i : Fin n}
    (T : Tube L) (T' : Tube L') (hT' : T'.PreservesOrientation (Manifold.sphereOrientation 3))
    (hb : c (T'.basePoint i) = T.basePoint i)
    (hloop : ∀ s, c (T'.torusLoop i 1 0 s) = (T.torusLoop i 1 0).symm s)
    {x : L'.complement} {g : FundamentalGroup L'.complement x} (γ : Path (T.basePoint i) (c x))
    (hγ : fundamentalGroupMulEquivOfPath γ (T.meridianClass i) =
      FundamentalGroup.map (c : C(L'.complement, L.complement)) x g) :
    L'.IsMeridian i g⁻¹ := by
  have hb' : T'.basePoint i = c.symm (T.basePoint i) := by
    rw [← hb, Homeomorph.symm_apply_apply]
  refine ⟨T', hT', (γ.map c.symm.continuous).cast hb' (c.symm_apply_apply x).symm, ?_⟩
  apply (FundamentalGroup.map_homeomorph_bijective c x).1
  rw [map_inv, ← hγ, ← map_inv, map_fundamentalGroupMulEquivOfPath]
  refine fundamentalGroupMulEquivOfPath_mk_congr hb
    ((T'.torusLoop i 1 0).map c.continuous) (T.torusLoop i 1 0).symm hloop _ _ (fun s => ?_)
  apply Subtype.ext
  simp

/-- The multivariable Alexander polynomials through a homeomorphism of complements that respects
the meridians: if a homeomorphism `c` from the complement of `L'` to the complement of `L` is
such that every class of the group of `L'` whose image is a meridian of `L` is a meridian of
`L'`, then every multivariable Alexander polynomial of `L'` is one of `L`. -/
theorem IsMultivariableAlexanderPolynomial.of_homeomorph (c : L'.complement ≃ₜ L.complement)
    (hc : ∀ (i : Fin n) (x : L'.complement) (g : FundamentalGroup L'.complement x),
      L.IsMeridian i (FundamentalGroup.map (c : C(L'.complement, L.complement)) x g) →
        L'.IsMeridian i g)
    {Δ : AddMonoidAlgebra ℤ (Fin n → ℤ)} (h : L'.IsMultivariableAlexanderPolynomial Δ) :
    L.IsMultivariableAlexanderPolynomial Δ := by
  obtain ⟨x, ψ, hψ, hker, hmer, hΔ⟩ := h
  let e : FundamentalGroup L'.complement x ≃* FundamentalGroup L.complement (c x) :=
    MulEquiv.ofBijective (FundamentalGroup.map (c : C(L'.complement, L.complement)) x)
      (map_homeomorph_bijective c x)
  let ψ' : FundamentalGroup L.complement (c x) →* Multiplicative (Fin n → ℤ) :=
    ψ.comp e.symm.toMonoidHom
  have hψ'e : ∀ g, ψ' (e g) = ψ g := fun g => by
    show ψ (e.symm (e g)) = ψ g
    rw [MulEquiv.symm_apply_apply]
  have hψ' : Function.Surjective ψ' := fun a => by
    obtain ⟨g, hg⟩ := hψ a
    exact ⟨e g, by rw [hψ'e, hg]⟩
  refine ⟨c x, ψ', hψ', le_antisymm (fun g hg => ?_)
    (Abelianization.commutator_subset_ker _), fun i g hg => ?_, ?_⟩
  · have h1 : e.symm g ∈ ψ.ker := hg
    rw [hker] at h1
    have h2 := Abelianization.commutator_subset_ker
      ((Abelianization.of).comp e.toMonoidHom) h1
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.apply_symm_apply] at h2
    rw [← Abelianization.ker_of]
    exact h2
  · have h1 : L'.IsMeridian i (e.symm g) := by
      apply hc i x
      have h2 : FundamentalGroup.map (c : C(L'.complement, L.complement)) x (e.symm g) = g :=
        e.apply_symm_apply g
      rw [h2]
      exact hg
    exact hmer i _ h1
  · have h3 := (Alexander.isOrder_multiModule_congr ψ hψ ψ' hψ' e (AddEquiv.refl (Fin n → ℤ))
      (fun g => by rw [hψ'e]; rfl) Δ).2 hΔ
    have h4 : AddMonoidAlgebra.mapDomainRingEquiv ℤ (AddEquiv.refl (Fin n → ℤ)) Δ = Δ :=
      AddMonoidAlgebra.mapDomain_id' Δ
    rw [h4] at h3
    exact h3

/-- The multivariable Alexander polynomials through a homeomorphism of complements that inverts
the meridians: if a homeomorphism `c` from the complement of `L'` to the complement of `L` is
such that the inverse of every class of the group of `L'` whose image is a meridian of `L` is a
meridian of `L'`, then for every multivariable Alexander polynomial `Δ` of `L'` the polynomial
`Δ(t₁⁻¹, …, tₙ⁻¹)` is one of `L`. -/
theorem IsMultivariableAlexanderPolynomial.of_homeomorph_inv (c : L'.complement ≃ₜ L.complement)
    (hc : ∀ (i : Fin n) (x : L'.complement) (g : FundamentalGroup L'.complement x),
      L.IsMeridian i (FundamentalGroup.map (c : C(L'.complement, L.complement)) x g) →
        L'.IsMeridian i g⁻¹)
    {Δ : AddMonoidAlgebra ℤ (Fin n → ℤ)} (h : L'.IsMultivariableAlexanderPolynomial Δ) :
    L.IsMultivariableAlexanderPolynomial
      (AddMonoidAlgebra.mapDomain (fun v : Fin n → ℤ => -v) Δ) := by
  obtain ⟨x, ψ, hψ, hker, hmer, hΔ⟩ := h
  let e : FundamentalGroup L'.complement x ≃* FundamentalGroup L.complement (c x) :=
    MulEquiv.ofBijective (FundamentalGroup.map (c : C(L'.complement, L.complement)) x)
      (map_homeomorph_bijective c x)
  let ψ' : FundamentalGroup L.complement (c x) →* Multiplicative (Fin n → ℤ) :=
    (MulEquiv.inv (Multiplicative (Fin n → ℤ))).toMonoidHom.comp (ψ.comp e.symm.toMonoidHom)
  have hψ'e : ∀ g, ψ' (e g) = (ψ g)⁻¹ := fun g => by
    show (ψ (e.symm (e g)))⁻¹ = (ψ g)⁻¹
    rw [MulEquiv.symm_apply_apply]
  have hψ' : Function.Surjective ψ' := fun a => by
    obtain ⟨g, hg⟩ := hψ a⁻¹
    exact ⟨e g, by rw [hψ'e, hg, inv_inv]⟩
  refine ⟨c x, ψ', hψ', le_antisymm (fun g hg => ?_)
    (Abelianization.commutator_subset_ker _), fun i g hg => ?_, ?_⟩
  · have h1 : e.symm g ∈ ψ.ker := by
      rw [MonoidHom.mem_ker] at hg ⊢
      exact inv_eq_one.1 hg
    rw [hker] at h1
    have h2 := Abelianization.commutator_subset_ker
      ((Abelianization.of).comp e.toMonoidHom) h1
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.apply_symm_apply] at h2
    rw [← Abelianization.ker_of]
    exact h2
  · have h1 : L'.IsMeridian i (e.symm g)⁻¹ := by
      apply hc i x
      have h2 : FundamentalGroup.map (c : C(L'.complement, L.complement)) x (e.symm g) = g :=
        e.apply_symm_apply g
      rw [h2]
      exact hg
    have h3 := hmer i _ h1
    rw [map_inv] at h3
    exact h3
  · exact (Alexander.isOrder_multiModule_congr ψ hψ ψ' hψ' e (AddEquiv.neg (Fin n → ℤ))
      (fun g => by rw [hψ'e]; rfl) Δ).2 hΔ

/-- The symmetrised polynomials through a homeomorphism of complements that inverts the
meridians: if `Δ(t₁⁻¹, …, tₙ⁻¹)` is a multivariable Alexander polynomial of `L` for every
multivariable Alexander polynomial `Δ` of `L'`, then every symmetrised polynomial of `L'` is one
of `L`. -/
theorem IsSymmetrizedAlexanderPolynomial.of_forall_mapDomain_neg
    (hLL' : ∀ Δ₀ : AddMonoidAlgebra ℤ (Fin n → ℤ), L'.IsMultivariableAlexanderPolynomial Δ₀ →
      L.IsMultivariableAlexanderPolynomial
        (AddMonoidAlgebra.mapDomain (fun v : Fin n → ℤ => -v) Δ₀))
    {Δ : AddMonoidAlgebra ℤ (Fin n → ℚ)} (h : L'.IsSymmetrizedAlexanderPolynomial Δ) :
    L.IsSymmetrizedAlexanderPolynomial Δ := by
  obtain ⟨Δ₀, s, h₀, hΔ, hsym⟩ := h
  have h₀' := hLL' Δ₀ h₀
  have hbar : AddMonoidAlgebra.mapDomain (fun v : Fin n → ℚ => -v) Δ =
      AddMonoidAlgebra.single (-s) (1 : ℤ) *
        AddMonoidAlgebra.mapDomain (fun (u : Fin n → ℤ) (i : Fin n) => (u i : ℚ))
          (AddMonoidAlgebra.mapDomain (fun v : Fin n → ℤ => -v) Δ₀) := by
    have h1 := AddMonoidAlgebra.mapDomain_mul (R := ℤ)
      (negAddMonoidHom : (Fin n → ℚ) →+ (Fin n → ℚ)) (AddMonoidAlgebra.single s (1 : ℤ))
      (AddMonoidAlgebra.mapDomain (fun (u : Fin n → ℤ) (i : Fin n) => (u i : ℚ)) Δ₀)
    have h2 : AddMonoidAlgebra.mapDomain (fun v : Fin n → ℚ => -v)
        (AddMonoidAlgebra.single s (1 : ℤ) *
          AddMonoidAlgebra.mapDomain (fun (u : Fin n → ℤ) (i : Fin n) => (u i : ℚ)) Δ₀) =
        AddMonoidAlgebra.mapDomain (fun v : Fin n → ℚ => -v) (AddMonoidAlgebra.single s (1 : ℤ)) *
          AddMonoidAlgebra.mapDomain (fun v : Fin n → ℚ => -v)
            (AddMonoidAlgebra.mapDomain (fun (u : Fin n → ℤ) (i : Fin n) => (u i : ℚ)) Δ₀) := h1
    rw [hΔ, h2, AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.mapDomain_mapDomain',
      AddMonoidAlgebra.mapDomain_mapDomain']
    congr 2
  rcases hsym with hs | hs
  · exact ⟨_, -s, h₀', by rw [← hbar, hs], Or.inl hs⟩
  · refine ⟨-AddMonoidAlgebra.mapDomain (fun v : Fin n → ℤ => -v) Δ₀, -s,
      h₀'.of_associated ⟨-1, by simp⟩, ?_, Or.inr hs⟩
    rw [AddMonoidAlgebra.mapDomain_neg', mul_neg, ← hbar, hs, neg_neg]

end Transport

section Reverse

variable (L)

/-- The complement of the reversed link is the complement of the link: the identity on
points. -/
def reverseComplementHomeomorph : L.reverse.complement ≃ₜ L.complement :=
  Homeomorph.setCongr (show L.reverse.carrierᶜ = L.carrierᶜ by rw [carrier_reverse])

@[simp]
theorem coe_reverseComplementHomeomorph (x : L.reverse.complement) :
    (L.reverseComplementHomeomorph x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = x :=
  rfl

/-- **Reversing a link inverts its meridians.**  If the class of a loop in the complement of the
reversed link is a meridian of the `i`-th component of the link, its inverse is a meridian of the
`i`-th component of the reversed link: the right-hand rule turns the other way around the
reversed component. -/
theorem IsMeridian.inv_reverse {i : Fin n} {x : L.reverse.complement}
    {g : FundamentalGroup L.reverse.complement x}
    (h : L.IsMeridian i (FundamentalGroup.map
      (L.reverseComplementHomeomorph : C(L.reverse.complement, L.complement)) x g)) :
    L.reverse.IsMeridian i g⁻¹ := by
  obtain ⟨T, hT, γ, hγ⟩ := h
  refine IsMeridian.inv_of_tube_of_homeomorph _ T T.rev (fun j => Tube.rev_preserves (hT j)) ?_
    (fun s => ?_) γ hγ
  · apply Subtype.ext
    show T.rev i (0, 1) = T i (0, 1)
    simp
  · apply Subtype.ext
    show T.rev i (((0 : ℤ) : ℝ) * (2 * Real.pi * s),
        Complex.exp (((1 : ℤ) : ℂ) * (2 * Real.pi * s) * Complex.I)) =
      T i (((0 : ℤ) : ℝ) * (2 * Real.pi * (unitInterval.symm s : ℝ)),
        Complex.exp (((1 : ℤ) : ℂ) * (2 * Real.pi * (unitInterval.symm s : ℝ)) * Complex.I))
    rw [Tube.rev_apply, conj_exp_meridian]
    simp

variable {L}

/-- If `Δ` is a multivariable Alexander polynomial of the reversed link, then `Δ(t₁⁻¹, …, tₙ⁻¹)` is
one of the link. -/
theorem IsMultivariableAlexanderPolynomial.of_reverse {Δ : AddMonoidAlgebra ℤ (Fin n → ℤ)}
    (h : L.reverse.IsMultivariableAlexanderPolynomial Δ) :
    L.IsMultivariableAlexanderPolynomial
      (AddMonoidAlgebra.mapDomain (fun v : Fin n → ℤ => -v) Δ) :=
  h.of_homeomorph_inv L.reverseComplementHomeomorph fun _ _ _ hg => IsMeridian.inv_reverse L hg

variable (L)

/-- **Reversing a link inverts the variables.**  The multivariable Alexander polynomials of the
reversed link are the polynomials `Δ(t₁⁻¹, …, tₙ⁻¹)` for the multivariable Alexander polynomials
`Δ` of the link. -/
theorem isMultivariableAlexanderPolynomial_reverse_iff (Δ : AddMonoidAlgebra ℤ (Fin n → ℤ)) :
    L.reverse.IsMultivariableAlexanderPolynomial Δ ↔
      L.IsMultivariableAlexanderPolynomial
        (AddMonoidAlgebra.mapDomain (fun v : Fin n → ℤ => -v) Δ) := by
  refine ⟨fun h => h.of_reverse, fun h => ?_⟩
  have h1 : L.reverse.reverse.IsMultivariableAlexanderPolynomial
      (AddMonoidAlgebra.mapDomain (fun v : Fin n → ℤ => -v) Δ) := by
    rw [reverse_reverse]
    exact h
  have h2 := h1.of_reverse
  rw [AddMonoidAlgebra.mapDomain_neg_mapDomain_neg] at h2
  exact h2

/-- **The symmetrised polynomial does not depend on the overall orientation.**  A link and its
reverse, in which the direction of every component is reversed, have the same symmetrised
multivariable Alexander polynomials. -/
theorem isSymmetrizedAlexanderPolynomial_reverse_iff (Δ : AddMonoidAlgebra ℤ (Fin n → ℚ)) :
    L.reverse.IsSymmetrizedAlexanderPolynomial Δ ↔ L.IsSymmetrizedAlexanderPolynomial Δ := by
  have key : ∀ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n,
      K.reverse.IsSymmetrizedAlexanderPolynomial Δ → K.IsSymmetrizedAlexanderPolynomial Δ :=
    fun K => IsSymmetrizedAlexanderPolynomial.of_forall_mapDomain_neg fun _ h₀ => h₀.of_reverse
  refine ⟨key L, fun h => ?_⟩
  have h1 : L.reverse.reverse.IsSymmetrizedAlexanderPolynomial Δ := by
    rw [reverse_reverse]
    exact h
  exact key L.reverse h1

end Reverse

section Diffeomorph

variable (L)

/-- The complement of the image of a link under a diffeomorphism of the 3-sphere, carried back
to the complement of the link by the inverse diffeomorphism. -/
noncomputable def mapDiffeoComplementHomeomorph
    (Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (L.mapDiffeo Φ).complement ≃ₜ L.complement :=
  Φ.symm.toHomeomorph.subtype fun y => by
    show y ∈ (L.mapDiffeo Φ).carrierᶜ ↔ Φ.symm y ∈ L.carrierᶜ
    rw [carrier_mapDiffeo]
    refine not_congr ⟨?_, fun h => ⟨Φ.symm y, h, Φ.apply_symm_apply y⟩⟩
    rintro ⟨x, hx, rfl⟩
    rwa [Φ.symm_apply_apply]

@[simp]
theorem coe_mapDiffeoComplementHomeomorph
    (Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (y : (L.mapDiffeo Φ).complement) :
    (L.mapDiffeoComplementHomeomorph Φ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      Φ.symm y :=
  rfl

variable {L}

/-- A multivariable Alexander polynomial of the image of a link under an orientation-preserving
diffeomorphism of the 3-sphere is one of the link. -/
theorem IsMultivariableAlexanderPolynomial.of_mapDiffeo
    {Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hΦ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ)
    {Δ : AddMonoidAlgebra ℤ (Fin n → ℤ)}
    (h : (L.mapDiffeo Φ).IsMultivariableAlexanderPolynomial Δ) :
    L.IsMultivariableAlexanderPolynomial Δ := by
  refine h.of_homeomorph (L.mapDiffeoComplementHomeomorph Φ) fun i x g hg => ?_
  obtain ⟨T, hT, γ, hγ⟩ := hg
  refine IsMeridian.of_tube_of_homeomorph _ T (T.mapDiffeo Φ) (hT.mapDiffeo hΦ) ?_
    (fun s => ?_) γ hγ
  · apply Subtype.ext
    show Φ.symm (Φ (T i (0, 1))) = T i (0, 1)
    rw [Φ.symm_apply_apply]
  · apply Subtype.ext
    show Φ.symm (Φ (T i _)) = T i _
    rw [Φ.symm_apply_apply]

/-- **Invariance under orientation-preserving diffeomorphisms.**  A link in the 3-sphere and its
image under an orientation-preserving diffeomorphism of the sphere have the same multivariable
Alexander polynomials. -/
theorem isMultivariableAlexanderPolynomial_mapDiffeo_iff
    (Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hΦ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ)
    (Δ : AddMonoidAlgebra ℤ (Fin n → ℤ)) :
    (L.mapDiffeo Φ).IsMultivariableAlexanderPolynomial Δ ↔
      L.IsMultivariableAlexanderPolynomial Δ := by
  refine ⟨fun h => h.of_mapDiffeo hΦ, fun h => ?_⟩
  have hΦ' : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ.symm :=
    Manifold.Orientation.Preserves.of_inverse hΦ Φ.apply_symm_apply
      (Φ.mdifferentiable (by simp)) (Φ.symm.mdifferentiable (by simp))
  have h1 : ((L.mapDiffeo Φ).mapDiffeo Φ.symm).IsMultivariableAlexanderPolynomial Δ := by
    rw [mapDiffeo_mapDiffeo_symm]
    exact h
  exact h1.of_mapDiffeo hΦ'

/-- **The multivariable Alexander polynomial is an isotopy invariant.**  Isotopic links in the
3-sphere have the same multivariable Alexander polynomials. -/
theorem IsotopicB.isMultivariableAlexanderPolynomial_iff (h : L.IsotopicB L')
    (Δ : AddMonoidAlgebra ℤ (Fin n → ℤ)) :
    L.IsMultivariableAlexanderPolynomial Δ ↔ L'.IsMultivariableAlexanderPolynomial Δ := by
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := h.exists_diffeomorph_family_sphere
  obtain rfl : L.mapDiffeo (ψ 1) = L' := Link.ext hψ1
  exact (isMultivariableAlexanderPolynomial_mapDiffeo_iff (ψ 1)
    ((Manifold.sphereOrientation 3).preserves_of_diffeomorph_family ψ hψ hψ0 1) Δ).symm

/-- **The symmetrised polynomial is an isotopy invariant.**  Isotopic links in the 3-sphere have
the same symmetrised multivariable Alexander polynomials. -/
theorem IsotopicB.isSymmetrizedAlexanderPolynomial_iff (h : L.IsotopicB L')
    (Δ : AddMonoidAlgebra ℤ (Fin n → ℚ)) :
    L.IsSymmetrizedAlexanderPolynomial Δ ↔ L'.IsSymmetrizedAlexanderPolynomial Δ :=
  exists_congr fun Δ₀ => exists_congr fun _ =>
    and_congr (h.isMultivariableAlexanderPolynomial_iff Δ₀) Iff.rfl

/-- If `Δ` is a multivariable Alexander polynomial of the image of a link under an
orientation-reversing diffeomorphism of the 3-sphere, then `Δ(t₁⁻¹, …, tₙ⁻¹)` is one of the link:
the image of a meridian turns the other way. -/
theorem IsMultivariableAlexanderPolynomial.of_mapDiffeo_of_reverses
    {Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hΦ : (Manifold.sphereOrientation 3).Reverses (Manifold.sphereOrientation 3) Φ)
    {Δ : AddMonoidAlgebra ℤ (Fin n → ℤ)}
    (h : (L.mapDiffeo Φ).IsMultivariableAlexanderPolynomial Δ) :
    L.IsMultivariableAlexanderPolynomial
      (AddMonoidAlgebra.mapDomain (fun v : Fin n → ℤ => -v) Δ) := by
  refine h.of_homeomorph_inv (L.mapDiffeoComplementHomeomorph Φ) fun i x g hg => ?_
  obtain ⟨T, hT, γ, hγ⟩ := hg
  have hT' : (T.mapDiffeo Φ).conj.PreservesOrientation (Manifold.sphereOrientation 3) := by
    intro j
    have h1 := Tube.conj_preserves_neg ((hT.mapDiffeo
      (hΦ : (Manifold.sphereOrientation 3).Preserves (-Manifold.sphereOrientation 3) Φ)) j)
    rwa [Manifold.Orientation.neg_neg] at h1
  refine IsMeridian.inv_of_tube_of_homeomorph _ T (T.mapDiffeo Φ).conj hT' ?_ (fun s => ?_) γ hγ
  · apply Subtype.ext
    show Φ.symm (Φ (T i (0, (starRingEnd ℂ) 1))) = T i (0, 1)
    rw [Φ.symm_apply_apply, map_one]
  · apply Subtype.ext
    show Φ.symm (Φ (T i (((0 : ℤ) : ℝ) * (2 * Real.pi * s), (starRingEnd ℂ)
        (Complex.exp (((1 : ℤ) : ℂ) * (2 * Real.pi * s) * Complex.I))))) =
      T i (((0 : ℤ) : ℝ) * (2 * Real.pi * (unitInterval.symm s : ℝ)),
        Complex.exp (((1 : ℤ) : ℂ) * (2 * Real.pi * (unitInterval.symm s : ℝ)) * Complex.I))
    rw [Φ.symm_apply_apply, conj_exp_meridian]
    simp

/-- A diffeomorphism of the 3-sphere preserves or reverses the standard orientation. -/
theorem preserves_or_reverses_sphereOrientation
    (Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ ∨
      (Manifold.sphereOrientation 3).Reverses (Manifold.sphereOrientation 3) Φ := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  let x₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hbij : ∀ x, Function.Bijective (mfderiv (𝓡 3) (𝓡 3) Φ x) := fun x =>
    (Φ.mfderivToContinuousLinearEquiv (by simp) x).bijective
  have hsm : ∀ x, ContMDiffAt (𝓡 3) (𝓡 3) 1 Φ x := fun x =>
    (Φ.contMDiff.of_le (by simp)).contMDiffAt
  rcases Manifold.Orientation.preservesAt_or_neg (Manifold.sphereOrientation 3)
    (Manifold.sphereOrientation 3) (hbij x₀) with h | h
  · exact Or.inl fun x => Manifold.Orientation.PreservesAt.of_isPreconnected isPreconnected_univ
      (fun y _ => hsm y) (fun y _ => hbij y) (Set.mem_univ x₀) h (Set.mem_univ x)
  · exact Or.inr fun x => Manifold.Orientation.PreservesAt.of_isPreconnected isPreconnected_univ
      (fun y _ => hsm y) (fun y _ => hbij y) (Set.mem_univ x₀) h (Set.mem_univ x)

/-- A symmetrised multivariable Alexander polynomial of the image of a link under a
diffeomorphism of the 3-sphere is one of the link. -/
theorem IsSymmetrizedAlexanderPolynomial.of_mapDiffeo
    {Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {Δ : AddMonoidAlgebra ℤ (Fin n → ℚ)}
    (h : (L.mapDiffeo Φ).IsSymmetrizedAlexanderPolynomial Δ) :
    L.IsSymmetrizedAlexanderPolynomial Δ := by
  rcases preserves_or_reverses_sphereOrientation Φ with hΦ | hΦ
  · obtain ⟨Δ₀, s, h₀, hΔ, hsym⟩ := h
    exact ⟨Δ₀, s, h₀.of_mapDiffeo hΦ, hΔ, hsym⟩
  · exact IsSymmetrizedAlexanderPolynomial.of_forall_mapDomain_neg
      (fun Δ₀ h₀ => h₀.of_mapDiffeo_of_reverses hΦ) h

/-- **The symmetrised polynomial is invariant under every diffeomorphism of the 3-sphere**,
orientation-preserving or not: a link and its image, for instance its mirror image under a
reflection, have the same symmetrised multivariable Alexander polynomials. -/
theorem isSymmetrizedAlexanderPolynomial_mapDiffeo_iff
    (Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (Δ : AddMonoidAlgebra ℤ (Fin n → ℚ)) :
    (L.mapDiffeo Φ).IsSymmetrizedAlexanderPolynomial Δ ↔
      L.IsSymmetrizedAlexanderPolynomial Δ := by
  refine ⟨fun h => h.of_mapDiffeo, fun h => ?_⟩
  have h1 : ((L.mapDiffeo Φ).mapDiffeo Φ.symm).IsSymmetrizedAlexanderPolynomial Δ := by
    rw [mapDiffeo_mapDiffeo_symm]
    exact h
  exact h1.of_mapDiffeo

/-- **Mirror images.**  The multivariable Alexander polynomials of the image of a link under an
orientation-reversing diffeomorphism of the 3-sphere are the polynomials `Δ(t₁⁻¹, …, tₙ⁻¹)` for
the multivariable Alexander polynomials `Δ` of the link. -/
theorem isMultivariableAlexanderPolynomial_mapDiffeo_iff_of_reverses
    (Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hΦ : (Manifold.sphereOrientation 3).Reverses (Manifold.sphereOrientation 3) Φ)
    (Δ : AddMonoidAlgebra ℤ (Fin n → ℤ)) :
    (L.mapDiffeo Φ).IsMultivariableAlexanderPolynomial Δ ↔
      L.IsMultivariableAlexanderPolynomial
        (AddMonoidAlgebra.mapDomain (fun v : Fin n → ℤ => -v) Δ) := by
  refine ⟨fun h => h.of_mapDiffeo_of_reverses hΦ, fun h => ?_⟩
  have h0 : (-Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ.symm :=
    Manifold.Orientation.Preserves.of_inverse
      (hΦ : (Manifold.sphereOrientation 3).Preserves (-Manifold.sphereOrientation 3) Φ)
      Φ.apply_symm_apply (Φ.mdifferentiable (by simp)) (Φ.symm.mdifferentiable (by simp))
  have hΦ' : (Manifold.sphereOrientation 3).Reverses (Manifold.sphereOrientation 3) Φ.symm := by
    have h0' : (-Manifold.sphereOrientation 3).Preserves (-(-Manifold.sphereOrientation 3))
        Φ.symm := by
      rw [Manifold.Orientation.neg_neg]
      exact h0
    exact Manifold.Orientation.preserves_neg_neg_iff.1 h0'
  have h1 : ((L.mapDiffeo Φ).mapDiffeo Φ.symm).IsMultivariableAlexanderPolynomial
      (AddMonoidAlgebra.mapDomain (fun v : Fin n → ℤ => -v) Δ) := by
    rw [mapDiffeo_mapDiffeo_symm]
    exact h
  have h2 := h1.of_mapDiffeo_of_reverses hΦ'
  rwa [AddMonoidAlgebra.mapDomain_neg_mapDomain_neg] at h2

end Diffeomorph

end Link

end Knot
