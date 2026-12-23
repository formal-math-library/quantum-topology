import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Localisation.ZeroHomology
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Tangent.Localisation

/-!
# Maps that localise `H₀` and the classes of degree two

A map `g : A → B` localises `H₀` and the classes of degree two at `a` when it inverts `a`, every
element of `H₀(B)` and every class of `B` comes from `A` up to powers of `a`, only what powers of
`a` kill dies, and every class of `A` has exactly one related class.

* `DerivedGeometry.IsClassLocalisation`: the property;
* `DerivedGeometry.isClassLocalisation_incl`: localisations have it.
-/

universe u

open CategoryTheory CommDGAlgCat

namespace DerivedGeometry

open DG

variable {k : Type u} [CommRing k] {A B : CommDGAlgCat.{u} k} [Fact (IsSemifree A)]
  [Fact (IsSemifree B)]

/-- `g` localises `H₀` and the classes of degree two at `a`. -/
structure IsClassLocalisation (g : A ⟶ B) (a : A.zeroHomology) : Prop where
  isUnit : IsUnit (zeroHomologyMap g a)
  exists_pow_mul_eq : ∀ w, ∃ (N : ℕ) (u : A.zeroHomology),
    zeroHomologyMap g a ^ N * w = zeroHomologyMap g u
  exists_pow_mul_eq_zero : ∀ u, zeroHomologyMap g u = 0 → ∃ N : ℕ, a ^ N * u = 0
  existsUnique_class : ∀ c, ∃! d, IsRelatedClass g c d
  exists_pow_smul_class : ∀ d, ∃ (N : ℕ) (c : DegreeTwoClass A),
    IsRelatedClass g c (zeroHomologyMap g a ^ N • d)
  exists_pow_smul_eq_zero : ∀ c, IsRelatedClass g c 0 → ∃ N : ℕ, a ^ N • c = 0

variable [Algebra ℚ k]

omit [Algebra ℚ k] in
/-- Differences of related classes are related. -/
theorem isRelatedClass_sub {f : A ⟶ B} {c d : DegreeTwoClass A} {c' d' : DegreeTwoClass B}
    (h : IsRelatedClass f c c') (h' : IsRelatedClass f d d') :
    IsRelatedClass f (c - d) (c' - d') := by
  have h'' := isRelatedClass_smul (-1 : A.zeroHomology) h'
  rw [map_neg, map_one, neg_one_smul, neg_one_smul] at h''
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact isRelatedClass_add h h''

/-- Localisation at a cycle localises `H₀` and the classes of degree two at its class, when the
algebra satisfies the amplitude conditions. -/
theorem isClassLocalisation_incl (G : FreeGenerators A) [IsNoetherianRing A.zeroHomology] {n : ℕ}
    {x : Fin n → A.zeroCycles} (hx : Function.Surjective (Presentation.classMap x))
    (hexact : Amplitude.IsExactAfterTensor G) (hfin : Amplitude.IsFiniteDegreeOne G)
    (a : A.zeroCycles) (h : B = Localisation.algebra a) :
    IsClassLocalisation (Localisation.incl a ≫ eqToHom h.symm) (A.toZeroHomology a) := by
  subst h
  rw [eqToHom_refl, Category.comp_id]
  have hz : zeroHomologyMap (Localisation.incl a) = Localisation.zeroMap a :=
    (mapZeroHomology_eq_zeroHomologyMap _).symm
  refine ⟨?_, fun w => ?_, fun u hu => ?_, fun c => ?_, fun d => ?_, fun c hc => ?_⟩
  · rw [hz]
    exact Localisation.isUnit_mapZeroHomology a G
  · obtain ⟨u, m, rfl⟩ := Localisation.exists_eq_mul_inverse_pow a G w
    refine ⟨m, u, ?_⟩
    rw [hz, mul_comm, mul_assoc, ← mul_pow,
      mul_comm ((Localisation.algebra a).toZeroHomology _),
      Localisation.mapZeroHomology_mul_inverse a G, one_pow, mul_one]
  · rw [hz] at hu
    exact Localisation.exists_pow_mul_eq_zero a G hu
  · exact Localisation.existsUnique_isRelatedClass_incl a G hexact
      (Amplitude.exists_contraction G x hx hexact hfin)
      (Localisation.exists_contraction_generators a G hexact hx hfin) c
  · rw [hz]
    exact Localisation.exists_pow_smul_isRelatedClass_incl a G hexact hx hfin d
  · exact Localisation.exists_pow_smul_eq_zero_of_isRelatedClass_incl a G hexact hx hfin c hc

end DerivedGeometry
