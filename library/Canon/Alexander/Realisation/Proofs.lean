/-
The theorems of Seifert and Levine on the Alexander polynomials and Alexander modules of knots:
proofs.
-/
import Canon.Alexander.Realisation.Statements
import Canon.Lemmas.Alexander.Blanchfield.KnotPairing
import Canon.Lemmas.Alexander.BlanchfieldRealisation
import Canon.Lemmas.Alexander.Realisation
import Canon.Lemmas.Alexander.TameKnotModule

/-!
# Which polynomials and modules are those of knots: proofs

The four statements of `Canon.Alexander.Realisation.Statements` are put together from the
lemmas on the Alexander modules of tame knots, on closed braids and on Seifert matrices.
-/

open scoped Manifold LaurentPolynomial

namespace Alexander

/-- The group of a tame knot has an abelianisation map. -/
theorem exists_isAbelianizationMap_of_isTameKnot
    {K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hK : Knot.IsTameKnot K)
    (x : ↥Kᶜ) : ∃ φ : FundamentalGroup ↥Kᶜ x →* Multiplicative ℤ, IsAbelianizationMap φ := by
  obtain ⟨L, ⟨h⟩⟩ := hK.exists_link_homeomorph
  obtain ⟨y, rfl⟩ := h.surjective x
  let e : FundamentalGroup ↥L.complement y ≃* FundamentalGroup ↥Kᶜ (h y) :=
    FundamentalGroup.mulEquivOfHomotopyEquiv h.toHomotopyEquiv y
  obtain ⟨φ, hφ⟩ := L.exists_surjective_fundamentalGroup_complement y
  exact ⟨φ.comp e.symm.toMonoidHom, hφ.comp e.symm.surjective,
    (Module.exists_square_presentation_of_isTameKnot hK (h y) _
      (hφ.comp e.symm.surjective)).1⟩

/-- A unit of the integral Laurent polynomials is `± T ^ k`. -/
theorem exists_eq_T_mul_of_associated {f g : ℤ[T;T⁻¹]} (h : Associated f g) :
    ∃ k : ℤ, g = LaurentPolynomial.T k * f ∨ g = -(LaurentPolynomial.T k * f) := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨k, hk | hk⟩ := LaurentPolynomial.int_isUnit_iff.1 u.isUnit
  · exact ⟨k, Or.inl (by rw [← hu, hk, mul_comm])⟩
  · exact ⟨k, Or.inr (by rw [← hu, hk, mul_neg, mul_comm])⟩

/-- The extended involution restricts to the involution. -/
theorem conjugation_algebraMap_apply (r : ℤ[T;T⁻¹]) :
    conjugation (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) r) =
      algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (LaurentPolynomial.invert r) := by
  simp [conjugation]

/-- The extended involution is an involution. -/
theorem conjugation_conjugation (q : FractionRing ℤ[T;T⁻¹]) :
    conjugation (conjugation q) = q := by
  have h : conjugation.comp conjugation = RingHom.id (FractionRing ℤ[T;T⁻¹]) :=
    IsLocalization.ringHom_ext (nonZeroDivisors ℤ[T;T⁻¹]) (RingHom.ext fun r => by
      simp only [RingHom.comp_apply, conjugation_algebraMap_apply, RingHom.id_apply]
      rw [LaurentPolynomial.involutive_invert r])
  exact DFunLike.congr_fun h q

/-- Conjugation of the rational functions modulo the Laurent polynomials, as a semilinear map. -/
theorem exists_quotient_conjugation :
    ∃ c : (FractionRing ℤ[T;T⁻¹] ⧸ (1 : Submodule ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])))
        →ₛₗ[(LaurentPolynomial.invert (R := ℤ)).toRingEquiv.toRingHom]
      (FractionRing ℤ[T;T⁻¹] ⧸ (1 : Submodule ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]))),
      (∀ q, c (Submodule.Quotient.mk q) = Submodule.Quotient.mk (conjugation q)) ∧
        ∀ v, c (c v) = v := by
  let f : FractionRing ℤ[T;T⁻¹] →ₛₗ[(LaurentPolynomial.invert (R := ℤ)).toRingEquiv.toRingHom]
      FractionRing ℤ[T;T⁻¹] :=
    { toFun := conjugation
      map_add' := map_add conjugation
      map_smul' := fun r q => by
        simp [Algebra.smul_def, conjugation_algebraMap_apply] }
  have hf : (1 : Submodule ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])) ≤
      (1 : Submodule ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])).comap f := by
    intro q hq
    obtain ⟨r, rfl⟩ := Submodule.mem_one.1 hq
    exact Submodule.mem_one.2 ⟨_, (conjugation_algebraMap_apply r).symm⟩
  refine ⟨Submodule.mapQ _ _ f hf, fun q => rfl, fun v => ?_⟩
  obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  exact congrArg Submodule.Quotient.mk (conjugation_conjugation q)

/-- The Alexander polynomial of a tame knot is symmetric up to units and takes the value `± 1`
at `1`; proved.

Route: a tame knot has the complement of a smooth knot (`Knot.IsTameKnot.exists_link_homeomorph`),
whose group has a presentation of deficiency one, so the Fox matrix with one more row is a square
presentation of the module (`Alexander.Module.exists_square_presentation_of_isTameKnot`), and the
Alexander polynomials are the associates of its determinant
(`Alexander.IsAlexanderPolynomial.iff_associated_of_isTameKnot`).  The value at `1` is a unit
because `T - 1` maps the module onto itself
(`Alexander.IsAlexanderPolynomial.eval₂_one_of_isTameKnot`).

Departure: the page calls the two properties known and cites no proof; the usual one reads them off
a Seifert matrix.  Here a smooth knot is isotopic to the closure of a braid
(`Alexander.exists_isClosure_of_knot`), so its Alexander polynomials are units times the Burau
determinant of the braid (`Alexander.exists_eq_alexander_of_isClosure`), which is symmetric
(`Alexander.invert_alexander_of_isClosure`); together
`Alexander.IsAlexanderPolynomial.associated_invert_of_isTameKnot`. -/
theorem invert_alexanderPolynomial_and_eval_one_proved
    (K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (hK : Knot.IsTameKnot K)
    (x : ↥Kᶜ) :
    (∃ φ : FundamentalGroup ↥Kᶜ x →* Multiplicative ℤ, IsAbelianizationMap φ) ∧
      (∀ (φ : FundamentalGroup ↥Kᶜ x →* Multiplicative ℤ) (hφ : IsAbelianizationMap φ),
        _root_.Module.Finite ℤ[T;T⁻¹] (Alexander.Module φ hφ.1) ∧
          ∃ (n : ℕ) (P : Matrix (Fin n) (Fin n) ℤ[T;T⁻¹]),
            Nonempty (((Fin n → ℤ[T;T⁻¹]) ⧸ LinearMap.range P.mulVecLin) ≃ₗ[ℤ[T;T⁻¹]]
              Alexander.Module φ hφ.1) ∧
            ∀ Δ : ℤ[T;T⁻¹], IsAlexanderPolynomial ↥Kᶜ Δ ↔ Associated P.det Δ) ∧
      ∀ Δ : ℤ[T;T⁻¹], IsAlexanderPolynomial ↥Kᶜ Δ →
        (∃ k : ℤ, LaurentPolynomial.invert Δ = LaurentPolynomial.T k * Δ ∨
          LaurentPolynomial.invert Δ = -(LaurentPolynomial.T k * Δ)) ∧
        (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 Δ = 1 ∨
          LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 Δ = -1) := by
  refine ⟨exists_isAbelianizationMap_of_isTameKnot hK x, fun φ hφ => ?_, fun Δ hΔ =>
    ⟨exists_eq_T_mul_of_associated (hΔ.associated_invert_of_isTameKnot hK).symm,
      hΔ.eval₂_one_of_isTameKnot hK⟩⟩
  obtain ⟨-, n, P, ⟨E⟩, -, hP⟩ := Module.exists_square_presentation_of_isTameKnot hK x φ hφ.1
  exact ⟨Module.finite_of_isTameKnot hK x φ hφ.1, n, P, ⟨E.symm⟩, fun Δ =>
    (IsAlexanderPolynomial.iff_associated_of_isTameKnot hK hP Δ).trans Associated.comm⟩

/-- Seifert's realisation theorem; proved.

Route: `Δ` is a unit times a Conway-normalised polynomial
(`Alexander.existsUnique_isConwayNormalized_of_associated_invert`), which is `C(T - T⁻¹)` in the
square root of the variable for a polynomial `C` in `z ^ 2` with constant term `1`
(`Alexander.IsConwayNormalized.existsUnique_aeval_eq`).  Such a `C` is the Conway polynomial of a
braid whose permutation is one cycle (`Braid.exists_isCycleOn_conwayPolynomial_eq`), and in the same
way `C` gives the Burau determinant of the braid (`Burau.aeval_conwayPolynomial_of_even`).  The
closure of the braid is a knot, whose Alexander polynomials are this determinant times units
(`Alexander.isAlexanderPolynomial_iff_of_isClosure`).  `Alexander.exists_knot_of_associated_invert`
puts this together.

Departure: the page calls the theorem known and cites no proof; closed braids take the place of
Seifert's surfaces with a prescribed Seifert matrix. -/
theorem exists_knot_alexanderPolynomial_proved (Δ : ℤ[T;T⁻¹])
    (hsym : ∃ k : ℤ, LaurentPolynomial.invert Δ = LaurentPolynomial.T k * Δ ∨
      LaurentPolynomial.invert Δ = -(LaurentPolynomial.T k * Δ))
    (hone : LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 Δ = 1 ∨
      LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 Δ = -1) :
    ∃ K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      ∃ ΔK : ℤ[T;T⁻¹], IsAlexanderPolynomial ↥K.complement ΔK ∧
        ∃ k : ℤ, ΔK = LaurentPolynomial.T k * Δ ∨ ΔK = -(LaurentPolynomial.T k * Δ) := by
  obtain ⟨j, hj⟩ := hsym
  have ha : Associated Δ (LaurentPolynomial.invert Δ) := by
    rcases hj with hj | hj
    · exact ⟨(LaurentPolynomial.isUnit_T (R := ℤ) j).unit, by rw [hj, IsUnit.unit_spec, mul_comm]⟩
    · exact ⟨(LaurentPolynomial.isUnit_T (R := ℤ) j).neg.unit,
        by rw [hj, IsUnit.unit_spec, mul_neg, mul_comm]⟩
  obtain ⟨k, hk⟩ := exists_knot_of_associated_invert (Int.isUnit_iff.2 hone) ha.symm
  exact ⟨k.toSphere, Δ, hk, 0, Or.inl (by simp)⟩

/-- Knot modules are of Levine's type K; proved.

Route: the first homology of the complement is infinite cyclic
(`Alexander.exists_isAbelianizationMap_of_isTameKnot`).  For the presentation by an equivariant
linking matrix stands a finite square presentation of the module
(`Alexander.Module.exists_square_presentation_of_isTameKnot`), so it is finitely generated
(`Alexander.Module.finite_of_isTameKnot`).  For the nonzero determinant of that matrix at `1` stands
that `T - 1` maps the module onto itself (`Alexander.Module.surjective_T_smul_sub`): a surjective
endomorphism of a finitely generated module over a commutative ring is injective
(`Alexander.Module.bijective_one_sub_T_smul`).

Departure: the page has rational coefficients and starts from a surgery presentation of the knot.
Here they are integral, the homology of the infinite cyclic covering is the abelianised kernel of
the abelianisation of the knot group, and the presentation comes from the Fox calculus.  So the
theorem of Lickorish and Wallace, the surgery presentations of Garoufalidis and Kricker, the
homology of the covering for a trivial knot, equivariant linking numbers, invariant factors and the
exact sequence of the covering are not used. -/
theorem finite_and_bijective_one_sub_T_smul_proved
    (K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (hK : Knot.IsTameKnot K)
    (x : ↥Kᶜ) :
    (∃ φ : FundamentalGroup ↥Kᶜ x →* Multiplicative ℤ, IsAbelianizationMap φ) ∧
      ∀ (φ : FundamentalGroup ↥Kᶜ x →* Multiplicative ℤ) (hφ : IsAbelianizationMap φ),
        _root_.Module.Finite ℤ[T;T⁻¹] (Alexander.Module φ hφ.1) ∧
          Function.Bijective fun m : Alexander.Module φ hφ.1 =>
            (1 - LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) • m := by
  refine ⟨exists_isAbelianizationMap_of_isTameKnot hK x, fun φ hφ => ?_⟩
  have := Module.finite_of_isTameKnot hK x φ hφ.1
  exact ⟨this, Module.bijective_one_sub_T_smul φ hφ.1 hφ.2⟩

/-- Levine's characterisation of the Alexander modules of knots; proved.

Route: for a knot, a Seifert surface gives a presentation `T V - Vᵀ` of the module
(`Alexander.Module.exists_seifert_presentation_of_isTameKnot`).  The three properties are
`Alexander.Module.bijective_one_sub_T_smul`,
`Alexander.Module.eq_zero_of_zsmul_eq_zero_of_isTameKnot` and
`Alexander.Module.exists_hermitian_pairing_of_isTameKnot`.  Conversely a module with such a
pairing has a Seifert matrix, by Trotter's lattice argument
(`Alexander.Blanchfield.exists_seifertMatrix_of_pairing`), and every Seifert matrix occurs
(`Alexander.exists_knot_presentation_of_seifertMatrix`); together
`Alexander.exists_knot_linearEquiv_of_pairing`.

Departures: the pairing of a knot is the one given by the presentation matrix
(`Alexander.exists_hermitian_pairing_of_seifertMatrix`), in place of Blanchfield's duality theorem
for the covering.  In place of Seifert's surfaces of discs and bands, a congruence turns the matrix
into that of a chain of generators followed by bands in a braid, and the presentation is computed
by the Fox calculus and the Burau matrices. -/
theorem exists_knot_alexanderModule_iff_proved (A : Type) [AddCommGroup A]
    [_root_.Module ℤ[T;T⁻¹] A] [_root_.Module.Finite ℤ[T;T⁻¹] A] :
    (∃ (K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (_ : Knot.IsTameKnot K)
        (x : ↥Kᶜ) (φ : FundamentalGroup ↥Kᶜ x →* Multiplicative ℤ)
        (hφ : IsAbelianizationMap φ),
        Nonempty (A ≃ₗ[ℤ[T;T⁻¹]] Alexander.Module φ hφ.1)) ↔
      Function.Bijective (fun a : A => (1 - LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) • a) ∧
        (∀ a : A, IsOfFinAddOrder a → a = 0) ∧
        ∃ β : A →ₗ[ℤ[T;T⁻¹]] A → BlanchfieldTarget, IsHermitianLinkingForm β := by
  constructor
  · rintro ⟨K, hK, x, φ, hφ, ⟨e⟩⟩
    have := Module.finite_of_isTameKnot hK x φ hφ.1
    have hb := Module.bijective_one_sub_T_smul φ hφ.1 hφ.2
    refine ⟨⟨fun a b hab => e.injective (hb.1 ?_), fun a => ?_⟩, fun a ha => ?_, ?_⟩
    · simpa only [← map_smul] using congrArg e hab
    · obtain ⟨m, hm⟩ := hb.2 (e a)
      exact ⟨e.symm m, e.injective (by simpa using hm)⟩
    · refine e.injective ?_
      rw [map_zero]
      refine Module.eq_zero_of_zsmul_eq_zero_of_isTameKnot hK x φ hφ.1
        (n := (addOrderOf a : ℤ)) (by exact_mod_cast ha.addOrderOf_pos.ne') ?_
      rw [natCast_zsmul, ← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero]
    · obtain ⟨β, hadd, hsmul, hherm, hinj, hsurj⟩ :=
        Module.exists_hermitian_pairing_of_isTameKnot hK x φ hφ.1 conjugation
          conjugation_algebraMap_apply
      let β' : A →ₗ[ℤ[T;T⁻¹]] A → FractionRing ℤ[T;T⁻¹] ⧸
          (1 : Submodule ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])) :=
        { toFun := fun a b => β (e a) (e b)
          map_add' := fun a a' => funext fun b => by rw [map_add, hadd]; rfl
          map_smul' := fun r a => funext fun b => by rw [map_smul, hsmul]; rfl }
      refine ⟨β', fun a b q h => hherm _ _ q h, fun a a' h => ?_, fun f => ?_⟩
      · refine sub_eq_zero.1 (e.injective ?_)
        rw [map_zero]
        refine hinj _ fun b => ?_
        obtain ⟨b, rfl⟩ := e.surjective b
        have h0 : β' (a - a') b = 0 := by rw [map_sub, h, sub_self]; rfl
        exact h0
      · obtain ⟨m, hm⟩ := hsurj (fun b => f (e.symm b))
          (fun b b' => by rw [map_add, map_add])
          (fun r b => by rw [map_smul, map_smulₛₗ]; rfl)
        exact ⟨e.symm m, funext fun b => by
          change β (e (e.symm m)) (e b) = f b
          rw [e.apply_symm_apply, hm, e.symm_apply_apply]⟩
  · rintro ⟨h1T, -, β, hβ⟩
    obtain ⟨c, hc, hcc⟩ := exists_quotient_conjugation
    have hsw : ∀ a b, β b a = c (β a b) := fun a b => by
      obtain ⟨q, hq⟩ := Submodule.Quotient.mk_surjective _ (β a b)
      rw [← hq, hc, hβ.map_swap a b q hq.symm]
    obtain ⟨k, hk, hmod⟩ := exists_knot_linearEquiv_of_pairing h1T conjugation
      conjugation_algebraMap_apply (fun a b => β a b)
      (fun a a' b => congrFun (map_add β a a') b) (fun r a b => congrFun (map_smul β r a) b)
      hβ.map_swap (fun φ => by
        let f : A →ₛₗ[(LaurentPolynomial.invert (R := ℤ)).toRingEquiv.toRingHom]
            FractionRing ℤ[T;T⁻¹] ⧸ (1 : Submodule ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])) :=
          { toFun := fun b => c (φ b)
            map_add' := fun b b' => by rw [map_add, map_add]
            map_smul' := fun r b => by rw [map_smul, map_smulₛₗ] }
        obtain ⟨a, ha⟩ := hβ.surjective f
        refine ⟨a, fun b => ?_, fun a' ha' => hβ.injective (funext fun b => ?_)⟩
        · rw [hsw a b, show β a b = c (φ b) from congrFun ha b, hcc]
        · rw [hsw b a', show β b a' = φ b from ha' b]
          exact (congrFun ha b).symm)
    have := Knot.Link.pathConnectedSpace_complement_knot k.toSphere
    obtain ⟨x⟩ : Nonempty ↥k.toSphere.complement := inferInstance
    obtain ⟨φ, hφ, he⟩ := hmod x
    exact ⟨k.toSphere.carrier, hk, x, φ,
      ⟨hφ, (Module.exists_square_presentation_of_isTameKnot hk x φ hφ).1⟩, he⟩

end Alexander
