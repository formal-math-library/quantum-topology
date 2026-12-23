/-
The Alexander polynomial of a connected sum of knots.
-/
import Canon.Lemmas.Alexander.Pushout
import Canon.Lemmas.Alexander.ClosedBraid
import Canon.Lemmas.Alexander.TorusKnot
import Canon.Lemmas.Knot.SumHomCount
import Canon.Knot.Torus.Witnesses.Trefoil
import Canon.Knot.SphereConnectedSum

/-!
# The Alexander polynomial of a connected sum

The Alexander polynomial is multiplicative for the connected sum of knots: if `Δ₁` and `Δ₂` are
Alexander polynomials of `K₁` and `K₂`, then `Δ₁ Δ₂` is an Alexander polynomial of every
connected sum of `K₁` and `K₂` (`Knot.IsConnectedSum.isAlexanderPolynomial_mul` for knots of
`ℝ³`, `Knot.IsSphereConnectedSum.isAlexanderPolynomial_mul` for knots of the 3-sphere).  Here the
Alexander polynomials of a knot `K` of `ℝ³` are those of the complement of its image in the
3-sphere, `Alexander.IsAlexanderPolynomial ↥K.toSphere.complement`.

Consequences:

* the Alexander polynomials of a connected sum are the Laurent polynomials `± T ^ n Δ₁ Δ₂`
  (`Knot.IsConnectedSum.isAlexanderPolynomial_iff`), and the Conway-normalised Alexander
  polynomial of a connected sum is the product of the Conway-normalised Alexander polynomials of
  the summands (`Knot.IsConnectedSum.isAlexanderPolynomial_and_isConwayNormalized_iff`);
* both summands of a trivial knot have trivial Alexander polynomial
  (`Knot.IsConnectedSum.isUnit_of_isotopic_unknot`);
* the trefoils have the Alexander polynomial `T² - T + 1`
  (`Knot.isAlexanderPolynomial_leftTrefoil_iff`, `Knot.isAlexanderPolynomial_rightTrefoil_iff`),
  the granny knot and the square knot have `(T² - T + 1)²`
  (`Knot.IsConnectedSum.isAlexanderPolynomial_of_trefoils`), and a sum of `n` trefoils has
  `(T² - T + 1) ^ n` (`Knot.IsIteratedConnectedSum.isAlexanderPolynomial_of_trefoils`);
* the Alexander polynomials of a sum of two torus knots
  (`Knot.IsSphereConnectedSum.isAlexanderPolynomial_torusKnot_iff`), for instance
  `(t² - t + 1) (t⁴ - t³ + t² - t + 1)` for the sum of `T(2, 3)` and `T(2, 5)`.

## Route

The group of a connected sum is the pushout of the groups of the summands over the infinite
cyclic group of a meridian (`Knot.IsConnectedSum.exists_pushout`), so its Alexander module is the
direct sum of the Alexander modules of the summands
(`Alexander.exists_linearEquiv_module_prod_of_pushout`), and orders multiply on direct sums
(`Alexander.IsAlexanderPolynomialOfGroup.mul_of_pushout`).  This gives `Δ₁ Δ₂` up to the
substitution `T ↦ T⁻¹` in one factor, which does not matter because the Alexander polynomials of
a knot are symmetric (`Alexander.IsAlexanderPolynomial.associated_invert_of_knot`).  The
Alexander polynomial is an isotopy invariant because isotopic links have homeomorphic
complements.  The trefoils are torus knots, whose Alexander polynomials are computed from their
groups in `Canon.Lemmas.Alexander.TorusKnot`.
-/

open scoped Manifold ContDiff LaurentPolynomial
open Set Metric LaurentPolynomial

noncomputable section

namespace Knot

/-! ### Invariance and uniqueness -/

open scoped EuclideanSpace in
/-- **The Alexander polynomial is an isotopy invariant.**  Isotopic links of the 3-sphere have
the same Alexander polynomials. -/
theorem Link.IsotopicB.isAlexanderPolynomial_complement_iff {n : ℕ}
    {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (h : L.IsotopicB L')
    (Δ : ℤ[T;T⁻¹]) :
    Alexander.IsAlexanderPolynomial ↥L.complement Δ ↔
      Alexander.IsAlexanderPolynomial ↥L'.complement Δ := by
  obtain ⟨φ, hφ⟩ := h.coarseEquivalent_carrier_sphere
  have hc : φ '' L.carrierᶜ = L'.carrierᶜ := by rw [image_compl_eq φ.bijective, hφ]
  exact Alexander.isAlexanderPolynomial_iff_of_homeomorph
    ((φ.image _).trans (Homeomorph.setCongr hc)) Δ

open scoped EuclideanSpace in
/-- **The Alexander polynomial of a knot is unique up to units.**  If `Δ₀` is an Alexander
polynomial of a knot of the 3-sphere, the Alexander polynomials of the knot are the Laurent
polynomials `± T ^ n Δ₀`. -/
theorem isAlexanderPolynomial_complement_iff_associated
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {Δ₀ : ℤ[T;T⁻¹]}
    (h₀ : Alexander.IsAlexanderPolynomial ↥K.complement Δ₀) (Δ : ℤ[T;T⁻¹]) :
    Alexander.IsAlexanderPolynomial ↥K.complement Δ ↔ Associated Δ Δ₀ := by
  rw [h₀.iff_associated_or Δ]
  exact ⟨fun h => h.elim id fun h' => h'.trans h₀.associated_invert_of_knot, Or.inl⟩

open scoped EuclideanSpace in
/-- **The Conway-normalised Alexander polynomial of a knot.**  If `Δ₀` is a Conway-normalised
Alexander polynomial of a knot of the 3-sphere, it is the only one. -/
theorem isAlexanderPolynomial_complement_and_isConwayNormalized_iff
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {Δ₀ : ℤ[T;T⁻¹]}
    (h₀ : Alexander.IsAlexanderPolynomial ↥K.complement Δ₀)
    (hn : Alexander.IsConwayNormalized Δ₀) (Δ : ℤ[T;T⁻¹]) :
    Alexander.IsAlexanderPolynomial ↥K.complement Δ ∧ Alexander.IsConwayNormalized Δ ↔
      Δ = Δ₀ := by
  constructor
  · rintro ⟨h, hΔ⟩
    exact hΔ.eq_of_isAlexanderPolynomial hn h h₀
  · rintro rfl
    exact ⟨h₀, hn⟩

/-- The Alexander polynomials of a knot of `ℝ³`, that is, of the complement of its image in the
3-sphere, are the Alexander polynomials of the group of the knot, the fundamental group of its
complement in `ℝ³`, at any base point. -/
theorem isAlexanderPolynomial_toSphere_complement_iff
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (x : ↥(K.carrierᶜ)) (Δ : ℤ[T;T⁻¹]) :
    Alexander.IsAlexanderPolynomial ↥K.toSphere.complement Δ ↔
      Alexander.IsAlexanderPolynomialOfGroup (FundamentalGroup ↥(K.carrierᶜ) x) Δ := by
  have := Link.pathConnectedSpace_complement_knot K.toSphere
  obtain ⟨y⟩ : Nonempty ↥K.toSphere.complement := inferInstance
  have := pathConnectedSpace_compl_range K
  obtain ⟨x'⟩ : Nonempty ↥(range (K 0))ᶜ := inferInstance
  obtain ⟨f⟩ := nonempty_mulEquiv_fundamentalGroup_complement_toSphere K x' y
  obtain ⟨f'⟩ := (Link.IsotopicB.refl K).nonempty_mulEquiv_fundamentalGroup_compl_range x x'
  rw [Alexander.isAlexanderPolynomial_iff_of_pathConnectedSpace y Δ]
  exact ⟨fun h => h.congr (f.trans f'.symm), fun h => h.congr (f.trans f'.symm).symm⟩

/-- The abelianised group of a knot of `ℝ³` is cyclic, at every base point of the complement of
the image of the knot. -/
theorem isCyclic_abelianization_fundamentalGroup_compl_carrier
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (x : ↥(K.carrierᶜ)) : IsCyclic (Abelianization (FundamentalGroup ↥(K.carrierᶜ) x)) := by
  have := pathConnectedSpace_compl_range K
  obtain ⟨y⟩ : Nonempty ↥(range (K 0))ᶜ := inferInstance
  obtain ⟨e⟩ := (Link.IsotopicB.refl K).nonempty_mulEquiv_fundamentalGroup_compl_range x y
  have := isCyclic_abelianization_fundamentalGroup_compl_range K y
  exact isCyclic_of_surjective e.symm.abelianizationCongr e.symm.abelianizationCongr.surjective

/-! ### Connected sums of knots of `ℝ³` -/

/-- **The Alexander polynomial of a connected sum is the product of the Alexander polynomials of
the summands.**  If `Δ₁` and `Δ₂` are Alexander polynomials of the knots `K₁` and `K₂`, then
`Δ₁ Δ₂` is an Alexander polynomial of every connected sum of `K₁` and `K₂`. -/
theorem IsConnectedSum.isAlexanderPolynomial_mul
    {K₁ K₂ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsConnectedSum K₁ K₂ K) {Δ₁ Δ₂ : ℤ[T;T⁻¹]}
    (h₁ : Alexander.IsAlexanderPolynomial ↥K₁.toSphere.complement Δ₁)
    (h₂ : Alexander.IsAlexanderPolynomial ↥K₂.toSphere.complement Δ₂) :
    Alexander.IsAlexanderPolynomial ↥K.toSphere.complement (Δ₁ * Δ₂) := by
  have hs := h₂.associated_invert_of_knot
  have := pathConnectedSpace_compl_carrier K₁
  have := pathConnectedSpace_compl_carrier K₂
  have := pathConnectedSpace_compl_carrier K
  obtain ⟨x₁⟩ : Nonempty ↥(K₁.carrierᶜ) := inferInstance
  obtain ⟨x₂⟩ : Nonempty ↥(K₂.carrierᶜ) := inferInstance
  obtain ⟨x⟩ : Nonempty ↥(K.carrierᶜ) := inferInstance
  rw [isAlexanderPolynomial_toSphere_complement_iff K₁ x₁] at h₁
  rw [isAlexanderPolynomial_toSphere_complement_iff K₂ x₂] at h₂
  rw [isAlexanderPolynomial_toSphere_complement_iff K x]
  obtain ⟨m₁, m₂, χ₁, χ₂, j₁, j₂, hχ₁, hχ₂, hj, hex, huniq⟩ := h.exists_pushout.{0} x₁ x₂ x
  have := isCyclic_abelianization_fundamentalGroup_compl_carrier K₁ x₁
  have := isCyclic_abelianization_fundamentalGroup_compl_carrier K₂ x₂
  exact Alexander.IsAlexanderPolynomialOfGroup.mul_of_pushout_of_associated j₁ j₂ hj hex huniq
    (SumCount.zpowers_abelianization_eq_top_of_isCyclic χ₁ hχ₁)
    (SumCount.zpowers_abelianization_eq_top_of_isCyclic χ₂ hχ₂) h₁ h₂ hs

/-- **The Alexander polynomials of a connected sum.**  If `Δ₁` and `Δ₂` are Alexander
polynomials of the summands, the Alexander polynomials of a connected sum are the Laurent
polynomials `± T ^ n Δ₁ Δ₂`. -/
theorem IsConnectedSum.isAlexanderPolynomial_iff
    {K₁ K₂ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsConnectedSum K₁ K₂ K) {Δ₁ Δ₂ : ℤ[T;T⁻¹]}
    (h₁ : Alexander.IsAlexanderPolynomial ↥K₁.toSphere.complement Δ₁)
    (h₂ : Alexander.IsAlexanderPolynomial ↥K₂.toSphere.complement Δ₂) (Δ : ℤ[T;T⁻¹]) :
    Alexander.IsAlexanderPolynomial ↥K.toSphere.complement Δ ↔ Associated Δ (Δ₁ * Δ₂) :=
  isAlexanderPolynomial_complement_iff_associated (h.isAlexanderPolynomial_mul h₁ h₂) Δ

/-- **The Conway-normalised Alexander polynomial of a connected sum is the product of those of
the summands.**  If `Δ₁` and `Δ₂` are the Conway-normalised Alexander polynomials of `K₁` and
`K₂`, then `Δ₁ Δ₂` is the Conway-normalised Alexander polynomial of every connected sum of `K₁`
and `K₂`. -/
theorem IsConnectedSum.isAlexanderPolynomial_and_isConwayNormalized_iff
    {K₁ K₂ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsConnectedSum K₁ K₂ K) {Δ₁ Δ₂ : ℤ[T;T⁻¹]}
    (h₁ : Alexander.IsAlexanderPolynomial ↥K₁.toSphere.complement Δ₁)
    (n₁ : Alexander.IsConwayNormalized Δ₁)
    (h₂ : Alexander.IsAlexanderPolynomial ↥K₂.toSphere.complement Δ₂)
    (n₂ : Alexander.IsConwayNormalized Δ₂) (Δ : ℤ[T;T⁻¹]) :
    Alexander.IsAlexanderPolynomial ↥K.toSphere.complement Δ ∧ Alexander.IsConwayNormalized Δ ↔
      Δ = Δ₁ * Δ₂ :=
  isAlexanderPolynomial_complement_and_isConwayNormalized_iff
    (h.isAlexanderPolynomial_mul h₁ h₂) (n₁.mul n₂) Δ

/-- **Summands of a trivial knot have trivial Alexander polynomial.**  If a connected sum of two
knots is isotopic to the round circle, the Alexander polynomials of the first summand are
units. -/
theorem IsConnectedSum.isUnit_of_isotopic_unknot
    {K₁ K₂ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsConnectedSum K₁ K₂ K) (hK : K.IsotopicB unknot) {Δ₁ : ℤ[T;T⁻¹]}
    (h₁ : Alexander.IsAlexanderPolynomial ↥K₁.toSphere.complement Δ₁) : IsUnit Δ₁ := by
  obtain ⟨Δ₂, h₂⟩ := Alexander.exists_isAlexanderPolynomial_knot_complement K₂.toSphere
  have h3 := ((Link.isotopic_toSphere_iff.2 hK).isAlexanderPolynomial_complement_iff _).1
    (h.isAlexanderPolynomial_mul h₁ h₂)
  exact isUnit_of_mul_isUnit_left ((Alexander.isAlexanderPolynomial_unknot_complement_iff _).1 h3)

/-! ### Trefoils -/

open scoped EuclideanSpace in
/-- The Alexander polynomials of the left-handed trefoil are the Laurent polynomials
`± T ^ n (T² - T + 1)`. -/
theorem isAlexanderPolynomial_leftTrefoil_iff (Δ : ℤ[T;T⁻¹]) :
    Alexander.IsAlexanderPolynomial ↥leftTrefoil.toSphere.complement Δ ↔
      Associated Δ (T 2 - T 1 + 1) :=
  ((TrefoilTorus.leftTrefoil_toSphere_isotopic_torusKnot
    (by decide)).isAlexanderPolynomial_complement_iff Δ).trans
    (Alexander.isAlexanderPolynomial_torusKnot_neg_three_two_complement_iff (by decide) Δ)

open scoped EuclideanSpace in
/-- The Alexander polynomials of the right-handed trefoil are the Laurent polynomials
`± T ^ n (T² - T + 1)`. -/
theorem isAlexanderPolynomial_rightTrefoil_iff (Δ : ℤ[T;T⁻¹]) :
    Alexander.IsAlexanderPolynomial ↥rightTrefoil.toSphere.complement Δ ↔
      Associated Δ (T 2 - T 1 + 1) :=
  ((TrefoilTorus.rightTrefoil_toSphere_isotopic_torusKnot
    (by decide)).isAlexanderPolynomial_complement_iff Δ).trans
    (Alexander.isAlexanderPolynomial_torusKnot_three_two_complement_iff (by decide) Δ)

/-- The polynomial `T² - T + 1` is an Alexander polynomial of both trefoils. -/
theorem isAlexanderPolynomial_of_eq_trefoil
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : K = leftTrefoil ∨ K = rightTrefoil) :
    Alexander.IsAlexanderPolynomial ↥K.toSphere.complement (T 2 - T 1 + 1) := by
  rcases h with rfl | rfl
  · exact (isAlexanderPolynomial_leftTrefoil_iff _).2 (Associated.refl _)
  · exact (isAlexanderPolynomial_rightTrefoil_iff _).2 (Associated.refl _)

/-- **The granny knot and the square knot.**  The Alexander polynomials of a connected sum of two
trefoils, each of them left-handed or right-handed, are the Laurent polynomials
`± T ^ n (T² - T + 1)²`. -/
theorem IsConnectedSum.isAlexanderPolynomial_of_trefoils
    {K₁ K₂ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsConnectedSum K₁ K₂ K) (h₁ : K₁ = leftTrefoil ∨ K₁ = rightTrefoil)
    (h₂ : K₂ = leftTrefoil ∨ K₂ = rightTrefoil) (Δ : ℤ[T;T⁻¹]) :
    Alexander.IsAlexanderPolynomial ↥K.toSphere.complement Δ ↔
      Associated Δ ((T 2 - T 1 + 1) ^ 2) := by
  rw [pow_two]
  exact h.isAlexanderPolynomial_iff (isAlexanderPolynomial_of_eq_trefoil h₁)
    (isAlexanderPolynomial_of_eq_trefoil h₂) Δ

/-- The Conway-normalised Alexander polynomial of a connected sum of two trefoils, each of them
left-handed or right-handed, is `(T - 1 + T⁻¹)²`. -/
theorem IsConnectedSum.isAlexanderPolynomial_and_isConwayNormalized_of_trefoils
    {K₁ K₂ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsConnectedSum K₁ K₂ K) (h₁ : K₁ = leftTrefoil ∨ K₁ = rightTrefoil)
    (h₂ : K₂ = leftTrefoil ∨ K₂ = rightTrefoil) (Δ : ℤ[T;T⁻¹]) :
    Alexander.IsAlexanderPolynomial ↥K.toSphere.complement Δ ∧ Alexander.IsConwayNormalized Δ ↔
      Δ = (T 1 - 1 + T (-1)) ^ 2 := by
  have a : ∀ {P : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1},
      P = leftTrefoil ∨ P = rightTrefoil →
      Alexander.IsAlexanderPolynomial ↥P.toSphere.complement (T 1 - 1 + T (-1)) := fun hP =>
    (isAlexanderPolynomial_of_eq_trefoil hP).of_associated
      Alexander.associated_T_sub_one_add_T_neg.symm
  rw [pow_two]
  exact h.isAlexanderPolynomial_and_isConwayNormalized_iff (a h₁)
    Alexander.isConwayNormalized_T_sub_one_add_T_neg (a h₂)
    Alexander.isConwayNormalized_T_sub_one_add_T_neg Δ

/-! ### Sums of several knots -/

/-- **The Alexander polynomial of a sum of several knots.**  If every knot `P` of a list has the
Alexander polynomial `d P`, the product of the polynomials `d P` is an Alexander polynomial of a
connected sum of the knots of the list. -/
theorem IsIteratedConnectedSum.isAlexanderPolynomial_prod
    (d : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → ℤ[T;T⁻¹]) :
    ∀ {Ps : List (Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)}
      {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1},
      IsIteratedConnectedSum Ps K →
      (∀ P ∈ Ps, Alexander.IsAlexanderPolynomial ↥P.toSphere.complement (d P)) →
      Alexander.IsAlexanderPolynomial ↥K.toSphere.complement (Ps.map d).prod
  | [], K, h, _ => by
    have hK : K.IsotopicB unknot := h
    rw [(Link.isotopic_toSphere_iff.2 hK).isAlexanderPolynomial_complement_iff,
      Alexander.isAlexanderPolynomial_unknot_complement_iff, List.map_nil, List.prod_nil]
    exact isUnit_one
  | [P], K, h, hP => by
    have hK : K.IsotopicB P := h
    rw [(Link.isotopic_toSphere_iff.2 hK).isAlexanderPolynomial_complement_iff,
      List.map_singleton, List.prod_singleton]
    exact hP P (List.mem_singleton.2 rfl)
  | P :: Q :: Ps, K, h, hP => by
    obtain ⟨K', hK', hsum⟩ := h
    have ih := IsIteratedConnectedSum.isAlexanderPolynomial_prod d hK'
      (fun R hR => hP R (List.mem_cons_of_mem _ hR))
    rw [List.map_cons, List.prod_cons]
    exact hsum.isAlexanderPolynomial_mul (hP P List.mem_cons_self) ih

/-- **The Alexander polynomial of a sum of trefoils.**  The polynomial `(T² - T + 1) ^ n` is an
Alexander polynomial of a connected sum of `n` trefoils, each of them left-handed or
right-handed. -/
theorem IsIteratedConnectedSum.isAlexanderPolynomial_of_trefoils
    {Ps : List (Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)}
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsIteratedConnectedSum Ps K) (hT : ∀ P ∈ Ps, P = leftTrefoil ∨ P = rightTrefoil) :
    Alexander.IsAlexanderPolynomial ↥K.toSphere.complement ((T 2 - T 1 + 1) ^ Ps.length) := by
  have key := IsIteratedConnectedSum.isAlexanderPolynomial_prod (fun _ => T 2 - T 1 + 1) h
    (fun P hP => isAlexanderPolynomial_of_eq_trefoil (hT P hP))
  rwa [List.map_const', List.prod_replicate] at key

/-! ### Connected sums of knots of the 3-sphere -/

open scoped EuclideanSpace in
/-- **The Alexander polynomial of a connected sum of knots of the 3-sphere.**  If `Δ₁` and `Δ₂`
are Alexander polynomials of the knots `K₁` and `K₂` of the 3-sphere, then `Δ₁ Δ₂` is an
Alexander polynomial of every connected sum of `K₁` and `K₂`. -/
theorem IsSphereConnectedSum.isAlexanderPolynomial_mul
    {K₁ K₂ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsSphereConnectedSum K₁ K₂ K) {Δ₁ Δ₂ : ℤ[T;T⁻¹]}
    (h₁ : Alexander.IsAlexanderPolynomial ↥K₁.complement Δ₁)
    (h₂ : Alexander.IsAlexanderPolynomial ↥K₂.complement Δ₂) :
    Alexander.IsAlexanderPolynomial ↥K.complement (Δ₁ * Δ₂) := by
  obtain ⟨k₁, k₂, k, hk₁, hk₂, hk, hsum⟩ := h
  rw [hk₁.isAlexanderPolynomial_complement_iff] at h₁
  rw [hk₂.isAlexanderPolynomial_complement_iff] at h₂
  rw [hk.isAlexanderPolynomial_complement_iff]
  exact hsum.isAlexanderPolynomial_mul h₁ h₂

open scoped EuclideanSpace in
/-- **The Alexander polynomials of a connected sum of knots of the 3-sphere.**  If `Δ₁` and `Δ₂`
are Alexander polynomials of the summands, the Alexander polynomials of a connected sum are the
Laurent polynomials `± T ^ n Δ₁ Δ₂`. -/
theorem IsSphereConnectedSum.isAlexanderPolynomial_iff
    {K₁ K₂ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsSphereConnectedSum K₁ K₂ K) {Δ₁ Δ₂ : ℤ[T;T⁻¹]}
    (h₁ : Alexander.IsAlexanderPolynomial ↥K₁.complement Δ₁)
    (h₂ : Alexander.IsAlexanderPolynomial ↥K₂.complement Δ₂) (Δ : ℤ[T;T⁻¹]) :
    Alexander.IsAlexanderPolynomial ↥K.complement Δ ↔ Associated Δ (Δ₁ * Δ₂) :=
  isAlexanderPolynomial_complement_iff_associated (h.isAlexanderPolynomial_mul h₁ h₂) Δ

open scoped EuclideanSpace in
/-- **The Conway-normalised Alexander polynomial of a connected sum of knots of the 3-sphere is
the product of those of the summands.** -/
theorem IsSphereConnectedSum.isAlexanderPolynomial_and_isConwayNormalized_iff
    {K₁ K₂ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsSphereConnectedSum K₁ K₂ K) {Δ₁ Δ₂ : ℤ[T;T⁻¹]}
    (h₁ : Alexander.IsAlexanderPolynomial ↥K₁.complement Δ₁)
    (n₁ : Alexander.IsConwayNormalized Δ₁)
    (h₂ : Alexander.IsAlexanderPolynomial ↥K₂.complement Δ₂)
    (n₂ : Alexander.IsConwayNormalized Δ₂) (Δ : ℤ[T;T⁻¹]) :
    Alexander.IsAlexanderPolynomial ↥K.complement Δ ∧ Alexander.IsConwayNormalized Δ ↔
      Δ = Δ₁ * Δ₂ :=
  isAlexanderPolynomial_complement_and_isConwayNormalized_iff
    (h.isAlexanderPolynomial_mul h₁ h₂) (n₁.mul n₂) Δ

open scoped EuclideanSpace in
/-- **Summands of the trivial knot of the 3-sphere have trivial Alexander polynomial.**  If a
connected sum of two knots of the 3-sphere is isotopic to the unknot, the Alexander polynomials
of the first summand are units. -/
theorem IsSphereConnectedSum.isUnit_of_isotopic_unknot
    {K₁ K₂ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsSphereConnectedSum K₁ K₂ K) (hK : K.IsotopicB unknot.toSphere) {Δ₁ : ℤ[T;T⁻¹]}
    (h₁ : Alexander.IsAlexanderPolynomial ↥K₁.complement Δ₁) : IsUnit Δ₁ := by
  obtain ⟨Δ₂, h₂⟩ := Alexander.exists_isAlexanderPolynomial_knot_complement K₂
  have h3 := (hK.isAlexanderPolynomial_complement_iff _).1 (h.isAlexanderPolynomial_mul h₁ h₂)
  exact isUnit_of_mul_isUnit_left ((Alexander.isAlexanderPolynomial_unknot_complement_iff _).1 h3)

open scoped EuclideanSpace in
/-- **The Alexander polynomials of a connected sum of two torus knots.**  For coprime nonzero
`p`, `q` and coprime nonzero `p'`, `q'`, the Alexander polynomials `Δ` of a connected sum of the
torus knots `T(p, q)` and `T(p', q')` are the solutions, up to units, of
`Δ (t ^ p - 1) (t ^ q - 1) (t ^ p' - 1) (t ^ q' - 1) =
  (t ^ (p q) - 1) (t - 1) (t ^ (p' q') - 1) (t - 1)`. -/
theorem IsSphereConnectedSum.isAlexanderPolynomial_torusKnot_iff (p q p' q' : ℤ)
    (h : Int.gcd p q = 1) (h' : Int.gcd p' q' = 1) (hp : p ≠ 0) (hq : q ≠ 0) (hp' : p' ≠ 0)
    (hq' : q' ≠ 0) {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : IsSphereConnectedSum (torusKnot p q h) (torusKnot p' q' h') K) (Δ : ℤ[T;T⁻¹]) :
    Alexander.IsAlexanderPolynomial ↥K.complement Δ ↔
      Associated (Δ * (((T p - 1) * (T q - 1)) * ((T p' - 1) * (T q' - 1))))
        (((T (p * q) - 1) * (T 1 - 1)) * ((T (p' * q') - 1) * (T 1 - 1))) := by
  obtain ⟨Δ₁, h₁⟩ := Alexander.exists_isAlexanderPolynomial_knot_complement (torusKnot p q h)
  obtain ⟨Δ₂, h₂⟩ := Alexander.exists_isAlexanderPolynomial_knot_complement (torusKnot p' q' h')
  have hA₁ : ((T p - 1) * (T q - 1) : ℤ[T;T⁻¹]) ≠ 0 :=
    mul_ne_zero (Alexander.T_sub_one_ne_zero hp) (Alexander.T_sub_one_ne_zero hq)
  have hA₂ : ((T p' - 1) * (T q' - 1) : ℤ[T;T⁻¹]) ≠ 0 :=
    mul_ne_zero (Alexander.T_sub_one_ne_zero hp') (Alexander.T_sub_one_ne_zero hq')
  have a₁ := (Alexander.isAlexanderPolynomial_torusKnot_complement_iff p q h hp hq Δ₁).1 h₁
  have a₂ := (Alexander.isAlexanderPolynomial_torusKnot_complement_iff p' q' h' hp' hq' Δ₂).1 h₂
  rw [hK.isAlexanderPolynomial_iff h₁ h₂ Δ]
  have e : Δ₁ * Δ₂ * ((T p - 1) * (T q - 1) * ((T p' - 1) * (T q' - 1))) =
      Δ₁ * ((T p - 1) * (T q - 1)) * (Δ₂ * ((T p' - 1) * (T q' - 1))) := by ring
  constructor
  · intro h3
    refine (h3.mul_right _).trans ?_
    rw [e]
    exact a₁.mul_mul a₂
  · intro h3
    refine Associated.of_mul_right (h3.trans ?_) (Associated.refl _) (mul_ne_zero hA₁ hA₂)
    rw [e]
    exact (a₁.mul_mul a₂).symm

open scoped EuclideanSpace in
/-- The Alexander polynomials of a connected sum of the torus knots `T(2, 3)`, a trefoil, and
`T(2, 5)` are the Laurent polynomials `± t ^ n (t² - t + 1) (t⁴ - t³ + t² - t + 1)`. -/
theorem IsSphereConnectedSum.isAlexanderPolynomial_torusKnot_two_three_two_five_iff
    (h₃ : Int.gcd 2 3 = 1) (h₅ : Int.gcd 2 5 = 1)
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : IsSphereConnectedSum (torusKnot 2 3 h₃) (torusKnot 2 5 h₅) K) (Δ : ℤ[T;T⁻¹]) :
    Alexander.IsAlexanderPolynomial ↥K.complement Δ ↔
      Associated Δ ((T 2 - T 1 + 1) * (T 4 - T 3 + T 2 - T 1 + 1)) :=
  hK.isAlexanderPolynomial_iff
    ((Alexander.isAlexanderPolynomial_torusKnot_two_three_complement_iff h₃ _).2
      (Associated.refl _))
    ((Alexander.isAlexanderPolynomial_torusKnot_two_five_complement_iff h₅ _).2
      (Associated.refl _)) Δ

end Knot
