/-
The Alexander polynomial of a knot with a lens space surgery at the roots of unity.
-/
import Canon.Alexander.NormalizedPolynomial
import Canon.Lemmas.Alexander.SpacePolynomial
import Canon.Lemmas.Alexander.TorresReduction

/-!
# The torsion identity from separated links

Let the complement of a link `(K, c)` of linking number `l` be homeomorphic to that of a link
`(A, J)`, `A` the great circle, by a homeomorphism that carries the meridians of `K` and `c` to
`-l μ_A + b μ_J` and `p μ_A - q l μ_J` in homology, with `p b = q l² + 1`.  This is the shape of a
surgery of slope `p` on `K` that gives the lens space `L(p, q)`.  The two reductions of Torres then
give `Δ_K(t) (t ^ l - 1) (t ^ (q l) - 1) = ± t ^ j (t - 1) ^ 2` in `ℤ[t] / (t ^ p - 1)`.

## Main results

* `FarFloer.LensSpace.exists_monoidHom_meridian_comp`: a homeomorphism of complements in the coordinates of
  the meridians.
* `FarFloer.LensSpace.exists_torsion_identity_of_homeomorph`.
-/

open scoped Manifold LaurentPolynomial
open Metric AddMonoidAlgebra

noncomputable section

namespace FarFloer.LensSpace

open Knot

/-- The change of the coordinates of the meridians, with inverse of columns `(q l, b)`, `(p, l)`. -/
def meridianChange {p q l b : ℤ} (h : p * b = q * l ^ 2 + 1) : (Fin 2 → ℤ) ≃+ (Fin 2 → ℤ) where
  toFun s := ![-l * s 0 + p * s 1, b * s 0 - q * l * s 1]
  invFun u := ![q * l * u 0 + p * u 1, b * u 0 + l * u 1]
  left_inv s := by
    funext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination s 0 * h
    · simp only [Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination s 1 * h
  right_inv u := by
    funext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination u 0 * h
    · simp only [Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination u 1 * h
  map_add' s t := by
    funext i
    fin_cases i <;> simp <;> ring

/-- A homomorphism from the integers to `ZMod p`, on a single coordinate. -/
def coordMod (p : ℕ) (m : ℕ) [NeZero m] (a : ℤ) : (Fin m → ℤ) →+ ZMod p :=
  ((Int.castAddHom (ZMod p)).comp (AddMonoidHom.mulLeft a)).comp (Pi.evalAddMonoidHom (fun _ => ℤ) 0)

/-- The value of `coordMod`. -/
theorem coordMod_apply (p m : ℕ) [NeZero m] (a : ℤ) (s : Fin m → ℤ) :
    coordMod p m a s = ((a * s 0 : ℤ) : ZMod p) :=
  rfl

/-- A unit of a group ring of `ℤⁿ` goes to a monomial with coefficient `± 1`. -/
theorem exists_mapDomainRingHom_unit {n : ℕ} {A : Type*} [AddCommGroup A]
    (u : (AddMonoidAlgebra ℤ (Fin n → ℤ))ˣ) (f : (Fin n → ℤ) →+ A) :
    ∃ (η : ℤˣ) (a : A), mapDomainRingHom ℤ f (u : AddMonoidAlgebra ℤ (Fin n → ℤ)) =
      single a (η : ℤ) := by
  obtain ⟨a, ha | ha⟩ := int_isUnit_iff.1 u.isUnit
  · exact ⟨1, f a, by rw [ha]; simp [mapDomainRingHom]⟩
  · exact ⟨-1, f a, by rw [ha]; exact mapDomain_single⟩

/-- A monomial of coefficient `± 1` is undone by another. -/
theorem single_mul_single_neg {A : Type*} [AddCommGroup A] (a : A) (η : ℤˣ) :
    (single a (η : ℤ) : AddMonoidAlgebra ℤ A) * single (-a) (η : ℤ) = 1 := by
  rw [single_mul_single, add_neg_cancel, ← Units.val_mul, Int.units_mul_self, Units.val_one,
    one_def]

/-- The two relations of Torres give the identity: no factor is cancelled. -/
theorem exists_eq_smul_of_relations {A : Type*} [AddCommGroup A] {τ : A} {η₁ η₂ η₃ : ℤˣ}
    {a₁ a₂ a₃ : A} {P D x y : AddMonoidAlgebra ℤ A}
    (e₁ : (single τ 1 - 1) * D * single a₁ (η₁ : ℤ) = (x - 1) * (single a₃ (η₃ : ℤ) * P))
    (e₂ : (y - 1) * D * single a₂ (η₂ : ℤ) = single (-τ) 1 - 1) :
    ∃ (η : ℤˣ) (j : A),
      P * (x - 1) * (y - 1) = (η : ℤ) • (single j 1 * (single τ 1 - 1) ^ 2) := by
  have hτ : (single (-τ) 1 : AddMonoidAlgebra ℤ A) * single τ 1 = 1 := by
    rw [single_mul_single, neg_add_cancel, mul_one, one_def]
  refine ⟨-(η₁ * η₂ * η₃), a₁ + -a₂ + -a₃ + -τ, ?_⟩
  have hj : (((-(η₁ * η₂ * η₃) : ℤˣ) : ℤ)) • single (a₁ + -a₂ + -a₃ + -τ) (1 : ℤ) =
      -((single a₁ (η₁ : ℤ) : AddMonoidAlgebra ℤ A) * single (-a₂) (η₂ : ℤ) *
        single (-a₃) (η₃ : ℤ) * single (-τ) 1) := by
    simp only [single_mul_single, smul_single, smul_eq_mul, mul_one, Units.val_neg, Units.val_mul,
      single_neg]
  rw [← smul_mul_assoc, hj]
  linear_combination (-(y - 1) * single (-a₃) (η₃ : ℤ)) * e₁ +
    (single τ 1 - 1) * single a₁ (η₁ : ℤ) * single (-a₃) (η₃ : ℤ) * single (-a₂) (η₂ : ℤ) * e₂ -
    (y - 1) * (x - 1) * P * single_mul_single_neg a₃ η₃ -
    (y - 1) * (single τ 1 - 1) * D * single a₁ (η₁ : ℤ) * single (-a₃) (η₃ : ℤ) *
      single_mul_single_neg a₂ η₂ +
    (single τ 1 - 1) * single a₁ (η₁ : ℤ) * single (-a₂) (η₂ : ℤ) * single (-a₃) (η₃ : ℤ) * hτ

/-- A multivariable polynomial of a knot, modulo `t ^ p - 1`, is a monomial times the normalised
one. -/
theorem exists_mapDomain_eq_of_isNormalized (p : ℕ)
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {P : AddMonoidAlgebra ℤ (Fin 1 → ℤ)} (hP : K.IsMultivariableAlexanderPolynomial P)
    {Δ : ℤ[T;T⁻¹]} (hΔ : Alexander.IsNormalizedAlexanderPolynomial K.complement Δ) :
    ∃ (η : ℤˣ) (a : ZMod p), mapDomainRingHom ℤ (coordMod p 1 1) P =
      single a (η : ℤ) * mapDomain (Int.cast : ℤ → ZMod p) Δ := by
  have := K.pathConnectedSpace_complement_sphere
  set P₁ : ℤ[T;T⁻¹] := mapDomainRingEquiv ℤ (AddEquiv.funUnique (Fin 1) ℤ) P with hP₁
  have hP1 : Alexander.IsAlexanderPolynomial K.complement P₁ := hP.isAlexanderPolynomial
  have hassoc : Associated P₁ Δ := by
    rcases hP1.associated_or hΔ.1 with h | h
    · exact h
    · rwa [hΔ.2.1] at h
  have hθP : mapDomainRingHom ℤ (coordMod p 1 1) P = mapDomain (Int.cast : ℤ → ZMod p) P₁ := by
    rw [hP₁]
    change mapDomain (coordMod p 1 1) P =
      mapDomain Int.cast (mapDomain (AddEquiv.funUnique (Fin 1) ℤ) P)
    rw [mapDomain_mapDomain']
    exact congrArg (mapDomain · P) (funext fun s => by simp [coordMod_apply])
  obtain ⟨v, hv⟩ := hassoc.symm
  obtain ⟨a, ha⟩ := int_isUnit_iff.1 v.isUnit
  let cast := mapDomainRingHom ℤ (Int.castAddHom (ZMod p))
  have hmul : mapDomainRingHom ℤ (coordMod p 1 1) P = cast Δ * cast (v : ℤ[T;T⁻¹]) := by
    rw [hθP, ← hv, ← map_mul]
    rfl
  have hcast : ∀ η : ℤ, cast (single a η) = single (a : ZMod p) η := fun η => mapDomain_single
  rcases ha with ha | ha
  · exact ⟨1, (a : ZMod p), by rw [hmul, ha, hcast, mul_comm]; rfl⟩
  · exact ⟨-1, (a : ZMod p), by rw [hmul, ha, hcast, mul_comm]; rfl⟩

/-- A homeomorphism of complements that carries a meridian of each component to the value given by
a linear map carries the homomorphism to `ℤ²` to that of the other link composed with this map. -/
theorem exists_monoidHom_meridian_comp {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
    (c : L.complement ≃ₜ L'.complement) (x : L.complement)
    {ψ : FundamentalGroup L.complement x →* Multiplicative (Fin 2 → ℤ)}
    (hψk : ψ.ker = commutator (FundamentalGroup L.complement x))
    (hψm : ∀ i g, L.IsMeridian i g → ψ g = Multiplicative.ofAdd (Pi.single i 1))
    (ψ' : FundamentalGroup L'.complement (c x) →* Multiplicative (Fin 2 → ℤ))
    (α : (Fin 2 → ℤ) →+ (Fin 2 → ℤ))
    (hc : ∀ i, ∃ g, L.IsMeridian i g ∧
      (ψ' (FundamentalGroup.map (c : C(L.complement, L'.complement)) x g)).toAdd =
        α (Pi.single i 1))
    (g : FundamentalGroup L.complement x) :
    (ψ' (FundamentalGroup.map (c : C(L.complement, L'.complement)) x g)).toAdd =
      α (ψ g).toAdd := by
  set w := ψ'.comp (FundamentalGroup.map (c : C(L.complement, L'.complement)) x) with hw
  obtain ⟨g₀, hg₀, h₀⟩ := hc 0
  obtain ⟨g₁, hg₁, h₁⟩ := hc 1
  set s : Fin 2 → ℤ := (ψ g).toAdd with hs
  have hsplit : s = s 0 • Pi.single 0 1 + s 1 • Pi.single 1 1 := by
    funext i
    fin_cases i <;> simp
  have hψ : ψ (g₀ ^ s 0 * g₁ ^ s 1) = ψ g := by
    apply Multiplicative.toAdd.injective
    rw [map_mul, map_zpow, map_zpow, hψm 0 g₀ hg₀, hψm 1 g₁ hg₁, toAdd_mul, toAdd_zpow,
      toAdd_zpow, toAdd_ofAdd, toAdd_ofAdd, ← hsplit]
  have hker : (g₀ ^ s 0 * g₁ ^ s 1)⁻¹ * g ∈ ψ.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hψ, inv_mul_cancel]
  rw [hψk] at hker
  have hwk := MonoidHom.mem_ker.1 (Abelianization.commutator_subset_ker w hker)
  rw [map_mul, map_inv, inv_mul_eq_one] at hwk
  have hwg : ∀ h, (ψ' (FundamentalGroup.map (c : C(L.complement, L'.complement)) x h)) = w h :=
    fun h => rfl
  rw [hwg] at h₀ h₁ ⊢
  rw [← hwk, map_mul, map_zpow, map_zpow, toAdd_mul, toAdd_zpow, toAdd_zpow, h₀, h₁]
  conv_rhs => rw [hsplit, map_add, map_zsmul, map_zsmul]

/-- **The torsion identity.**  If the complement of `(K, c)` is carried onto that of `(A, J)`, `A`
the great circle, both of linking number `l`, with the meridians going to `(-l, b)` and
`(p, -q l)` and `p b = q l² + 1`, the normalised Alexander polynomial of `K` satisfies
`Δ (t ^ l - 1) (t ^ (q l) - 1) = ± t ^ j (t - 1) ^ 2` modulo `t ^ p - 1`. -/
theorem exists_torsion_identity_of_homeomorph {p : ℕ} {q l b : ℤ}
    (hdet : (p : ℤ) * b = q * l ^ 2 + 1)
    (L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (hA : L'.component 0 = SphereTube.greatCircle)
    (hl : L.sphereLinkingNumber 0 1 = l) (hl' : L'.sphereLinkingNumber 0 1 = l)
    (c : L.complement ≃ₜ L'.complement) (x : L.complement)
    (hc : ∀ ψ' : FundamentalGroup L'.complement (c x) →* Multiplicative (Fin 2 → ℤ),
      (∀ i g, L'.IsMeridian i g → ψ' g = Multiplicative.ofAdd (Pi.single i 1)) →
      ∀ i, ∃ g, L.IsMeridian i g ∧
        (ψ' (FundamentalGroup.map (c : C(L.complement, L'.complement)) x g)).toAdd =
          ![![-l, b], ![(p : ℤ), -(q * l)]] i)
    {Δ : ℤ[T;T⁻¹]} (hΔ : Alexander.IsNormalizedAlexanderPolynomial (L.component 0).complement Δ) :
    ∃ (η : ℤˣ) (j : ZMod p),
      mapDomain (Int.cast : ℤ → ZMod p) Δ * (single (l : ZMod p) 1 - 1) *
          (single ((q * l : ℤ) : ZMod p) 1 - 1) =
        (η : ℤ) • (single j 1 * (single 1 1 - 1) ^ 2) := by
  have := L.pathConnectedSpace_complement_sphere
  obtain ⟨ψ, hψ, hψk, hψm⟩ := L.exists_monoidHom_meridian x
  obtain ⟨ψ', hψ', hψk', hψm'⟩ := L'.exists_monoidHom_meridian (c x)
  set α := meridianChange hdet with hα
  let e : FundamentalGroup L.complement x ≃* FundamentalGroup L'.complement (c x) :=
    MulEquiv.ofBijective (FundamentalGroup.map (c : C(L.complement, L'.complement)) x)
      (FundamentalGroup.map_homeomorph_bijective c x)
  have he : ∀ g, (ψ' (e g)).toAdd = α (ψ g).toAdd := fun g =>
    exists_monoidHom_meridian_comp c x hψk hψm ψ' α.toAddMonoidHom (fun i => by
      obtain ⟨g, hg, hv⟩ := hc ψ' hψm' i
      refine ⟨g, hg, hv.trans ?_⟩
      fin_cases i <;> · funext k; fin_cases k <;> simp [hα, meridianChange]) g
  -- the two polynomials of two variables
  have := AddMonoidAlgebra.isGCDMonoid_int_pi 2
  obtain ⟨D₀, hD₀⟩ := Module.exists_isOrder (R := AddMonoidAlgebra ℤ (Fin 2 → ℤ))
    (M := Alexander.MultiModule ψ hψ)
  have hDL : L.IsMultivariableAlexanderPolynomial D₀ := ⟨x, ψ, hψ, hψk, hψm, hD₀⟩
  have hDL' : L'.IsMultivariableAlexanderPolynomial (mapDomainRingEquiv ℤ α D₀) :=
    ⟨c x, ψ', hψ', hψk', hψm',
      (Alexander.isOrder_multiModule_congr ψ hψ ψ' hψ' e α he D₀).2 hD₀⟩
  -- the reductions of Torres
  obtain ⟨P, hP⟩ := (L.component 0).exists_isMultivariableAlexanderPolynomial
  have hU : (L'.component 0).IsMultivariableAlexanderPolynomial 1 := by
    rw [hA]
    exact (SphereTube.isMultivariableAlexanderPolynomial_greatCircle_iff 1).2 isUnit_one
  obtain ⟨u, hu⟩ := Link.associated_mapDomain_castSucc_of_eq_one hDL hP
  obtain ⟨u', hu'⟩ := Link.associated_mapDomain_castSucc_of_eq_one hDL' hU
  rw [hl] at hu
  rw [hl', mul_one] at hu'
  -- in the group ring of `ℤ / p`
  set θ := mapDomainRingHom ℤ (coordMod p 1 1) with hθ
  set θ' := mapDomainRingHom ℤ (coordMod p 1 (q * l)) with hθ'
  have hθs : ∀ a : ℤ, θ (single (fun _ => a) 1) = single (a : ZMod p) 1 := fun a => by
    simp [hθ, mapDomainRingHom, coordMod_apply]
  have hθs' : ∀ a : ℤ, θ' (single (fun _ => a) 1) = single ((q * l * a : ℤ) : ZMod p) 1 :=
    fun a => by simp [hθ', mapDomainRingHom, coordMod_apply]
  have hcompat : θ' (mapDomain (fun (s : Fin 2 → ℤ) (_ : Fin 1) => s 0)
        (mapDomainRingEquiv ℤ α D₀)) =
      θ (mapDomain (fun (s : Fin 2 → ℤ) (_ : Fin 1) => s 0) D₀) := by
    change mapDomain (coordMod p 1 (q * l)) (mapDomain (fun (s : Fin 2 → ℤ) (_ : Fin 1) => s 0)
        (mapDomain α D₀)) =
      mapDomain (coordMod p 1 1) (mapDomain (fun (s : Fin 2 → ℤ) (_ : Fin 1) => s 0) D₀)
    simp only [mapDomain_mapDomain']
    congr 1
    funext s
    simp only [Function.comp_apply, coordMod_apply, hα, meridianChange, AddEquiv.coe_mk,
      Equiv.coe_fn_mk, Matrix.cons_val_zero, one_mul]
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    exact ⟨b * s 0 - q * l * s 1, by linear_combination -s 0 * hdet⟩
  set D' := θ (mapDomain (fun (s : Fin 2 → ℤ) (_ : Fin 1) => s 0) D₀) with hD'
  obtain ⟨η₁, a₁, h₁⟩ := exists_mapDomainRingHom_unit u (coordMod p 1 1)
  obtain ⟨η₂, a₂, h₂⟩ := exists_mapDomainRingHom_unit u' (coordMod p 1 (q * l))
  have e₁ := congrArg θ hu
  have e₂ := congrArg θ' hu'
  rw [map_mul, map_mul, map_mul, map_sub, map_sub, hθs, hθs, map_one, ← hD', h₁,
    Int.cast_one] at e₁
  rw [map_mul, map_mul, map_sub, map_sub, hθs', hθs', map_one, hcompat, h₂, mul_one] at e₂
  have hql : ((q * l * l : ℤ) : ZMod p) = -1 := by
    rw [← Int.cast_one, ← Int.cast_neg, ZMod.intCast_eq_intCast_iff_dvd_sub]
    exact ⟨-b, by linear_combination hdet⟩
  rw [hql] at e₂
  obtain ⟨η₃, a₃, h₃⟩ := exists_mapDomain_eq_of_isNormalized p hP hΔ
  rw [← hθ] at h₃
  rw [h₃] at e₁
  exact exists_eq_smul_of_relations e₁ e₂

end FarFloer.LensSpace
