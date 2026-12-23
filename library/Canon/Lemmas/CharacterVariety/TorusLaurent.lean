/-
The coordinate ring of the characters of the torus inside the Laurent polynomials.
-/
import Canon.Lemmas.CharacterVariety.TraceCoordinatePoints
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.FieldTheory.Fixed

/-!
# The characters of the free abelian group of rank two and Laurent polynomials

A pair `(l, m)` of nonzero complex numbers gives the diagonal representation
`λ ↦ diag(l, l⁻¹)`, `μ ↦ diag(m, m⁻¹)` of the free abelian group of rank two, whose character
takes the value `l ^ a * m ^ b + l ^ (-a) * m ^ (-b)` at `(a, b)`.  Pulling regular functions on
the set of characters back along this map identifies their ring with the Laurent polynomials in
`l`, `m` that are fixed by the involution `l ↦ l⁻¹`, `m ↦ m⁻¹`.  The Laurent polynomials are
the group algebra of the free abelian group of rank two, the element `(a, b)` being the
monomial `l ^ a * m ^ b`.

## Main results

* `CharacterVariety.character_diagRep`: the values of the character of a diagonal
  representation.
* `CharacterVariety.eq_zero_of_forall_lift_torusWeight_eq_zero`: a Laurent polynomial that
  vanishes at all pairs of nonzero complex numbers is zero.
* `CharacterVariety.exists_algHom_characterCoordinateRing_torus`: the injective homomorphism
  from the coordinate ring of the set of characters to the Laurent polynomials, and its image.
-/

namespace CharacterVariety

open Matrix

/-- The homomorphism `u ↦ diag(u, u⁻¹)` from the nonzero complex numbers to `SL₂(ℂ)`. -/
noncomputable def sl2DiagHom : ℂˣ →* SpecialLinearGroup (Fin 2) ℂ where
  toFun u := sl2Diag (u : ℂ) ((u⁻¹ : ℂˣ) : ℂ) (by simp)
  map_one' := by
    apply Subtype.ext
    simp [coe_sl2Diag, Matrix.one_fin_two]
  map_mul' u v := by
    rw [sl2Diag_mul]
    congr 1
    simp [mul_comm]

/-- The trace of `diag(u, u⁻¹)` is `u + u⁻¹`. -/
theorem trace_sl2DiagHom (u : ℂˣ) :
    Matrix.trace (sl2DiagHom u).1 = (u : ℂ) + ((u⁻¹ : ℂˣ) : ℂ) :=
  trace_sl2Diag (u : ℂ) ((u⁻¹ : ℂˣ) : ℂ) (by simp)

/-- The character `(a, b) ↦ l ^ a * m ^ b` of the free abelian group of rank two attached to
two nonzero complex numbers `l` and `m`. -/
noncomputable def torusWeight (l m : ℂˣ) : Multiplicative ℤ × Multiplicative ℤ →* ℂˣ :=
  (zpowersHom ℂˣ l).coprod (zpowersHom ℂˣ m)

/-- The value of `torusWeight l m` at `(a, b)` is `l ^ a * m ^ b`. -/
theorem torusWeight_apply (l m : ℂˣ) (g : Multiplicative ℤ × Multiplicative ℤ) :
    torusWeight l m g = l ^ g.1.toAdd * m ^ g.2.toAdd := by
  simp [torusWeight, zpowersHom_apply]

/-- The diagonal representation of the free abelian group of rank two attached to `l`, `m` is
the character `torusWeight l m` followed by `u ↦ diag(u, u⁻¹)`. -/
theorem diagRep_eq_comp (l m : ℂˣ) :
    diagRep l m l.ne_zero m.ne_zero = sl2DiagHom.comp (torusWeight l m) := by
  refine MonoidHom.ext fun g => ?_
  rw [diagRep, commRep_apply, MonoidHom.comp_apply, torusWeight_apply, map_mul, map_zpow,
    map_zpow]
  congr 2 <;> exact Subtype.ext (by simp [sl2DiagHom, coe_sl2Diag])

/-- The character of the diagonal representation attached to `l`, `m` takes the value
`l ^ a * m ^ b + l ^ (-a) * m ^ (-b)` at `g = (a, b)`. -/
theorem character_diagRep (l m : ℂˣ) (g : Multiplicative ℤ × Multiplicative ℤ) :
    character (diagRep l m l.ne_zero m.ne_zero) g =
      (torusWeight l m g : ℂ) + (torusWeight l m g⁻¹ : ℂ) := by
  rw [character, diagRep_eq_comp, MonoidHom.comp_apply, map_inv]
  exact trace_sl2DiagHom _

/-- The integer powers of `2` in `ℂ` are pairwise distinct. -/
theorem two_zpow_injective : Function.Injective fun n : ℤ => (2 : ℂ) ^ n := by
  intro a b h
  have h' : ((2 : ℝ) ^ a : ℝ) = (2 : ℝ) ^ b := by
    apply Complex.ofReal_injective
    simpa using h
  exact zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num) h'

/-- The homomorphism `(l, m) ↦ l ^ a * m ^ b` from pairs of nonzero complex numbers to the
multiplicative monoid of `ℂ`, for `g = (a, b)`. -/
noncomputable def torusMonomial (g : Multiplicative ℤ × Multiplicative ℤ) : ℂˣ × ℂˣ →* ℂ :=
  (Units.coeHom ℂ).comp
    (((zpowGroupHom g.1.toAdd).comp (MonoidHom.fst ℂˣ ℂˣ)) *
      ((zpowGroupHom g.2.toAdd).comp (MonoidHom.snd ℂˣ ℂˣ)))

/-- The value of `torusMonomial g` at `(l, m)` is the value of `torusWeight l m` at `g`. -/
theorem torusMonomial_apply (g : Multiplicative ℤ × Multiplicative ℤ) (x : ℂˣ × ℂˣ) :
    torusMonomial g x = (torusWeight x.1 x.2 g : ℂ) := by
  simp [torusMonomial, torusWeight_apply]

/-- Distinct elements of the free abelian group of rank two give distinct monomials. -/
theorem torusMonomial_injective : Function.Injective torusMonomial := by
  intro g g' h
  have h1 := DFunLike.congr_fun h (Units.mk0 2 two_ne_zero, 1)
  have h2 := DFunLike.congr_fun h (1, Units.mk0 2 two_ne_zero)
  simp only [torusMonomial_apply, torusWeight_apply, one_zpow, mul_one, one_mul,
    Units.val_zpow_eq_zpow_val, Units.val_mk0] at h1 h2
  have e1 : g.1.toAdd = g'.1.toAdd := two_zpow_injective h1
  have e2 : g.2.toAdd = g'.2.toAdd := two_zpow_injective h2
  exact Prod.ext e1 e2

/-- A Laurent polynomial in `l`, `m`, an element of the group algebra of the free abelian group
of rank two, is zero if it vanishes at every pair of nonzero complex numbers. -/
theorem eq_zero_of_forall_lift_torusWeight_eq_zero
    (P : MonoidAlgebra ℂ (Multiplicative ℤ × Multiplicative ℤ))
    (h : ∀ l m : ℂˣ, MonoidAlgebra.lift ℂ ℂ (Multiplicative ℤ × Multiplicative ℤ)
      ((Units.coeHom ℂ).comp (torusWeight l m)) P = 0) : P = 0 := by
  have hli := (linearIndependent_monoidHom (ℂˣ × ℂˣ) ℂ).comp torusMonomial
    torusMonomial_injective
  have key : Finsupp.linearCombination ℂ
      (fun g : Multiplicative ℤ × Multiplicative ℤ => (torusMonomial g : ℂˣ × ℂˣ → ℂ))
      P.coeff = 0 := by
    funext x
    have hx := h x.1 x.2
    rw [MonoidAlgebra.lift_apply] at hx
    rw [Finsupp.linearCombination_apply, Finsupp.sum_apply']
    simpa [torusMonomial_apply] using hx
  have := linearIndependent_iff.1 hli P.coeff key
  exact MonoidAlgebra.coeff_injective (by simpa using this)

/-- Every character of the free abelian group of rank two is the character of a diagonal
representation. -/
theorem exists_characterMap_diagRep_eq
    (χ : characterSet (Multiplicative ℤ × Multiplicative ℤ)) :
    ∃ l m : ℂˣ, characterMapB (diagRep l m l.ne_zero m.ne_zero) = χ := by
  obtain ⟨_, ρ, rfl⟩ := χ
  obtain ⟨l, m, hl, hm, h⟩ := Point.exists_ofRep_diagRep_eq (Point.ofRep ρ)
  refine ⟨Units.mk0 l hl, Units.mk0 m hm, Subtype.ext ?_⟩
  exact (Point.ofRep_eq_ofRep_iff_character_eq _ _).1 h

/-- The Laurent polynomial `l ^ a * m ^ b + l ^ (-a) * m ^ (-b)`, evaluated at `(l, m)`, is
the value at `g = (a, b)` of the character of the diagonal representation attached to `l`,
`m`. -/
theorem lift_torusWeight_of_add_of_inv (l m : ℂˣ) (g : Multiplicative ℤ × Multiplicative ℤ) :
    MonoidAlgebra.lift ℂ ℂ (Multiplicative ℤ × Multiplicative ℤ)
        ((Units.coeHom ℂ).comp (torusWeight l m))
        (MonoidAlgebra.of ℂ _ g + MonoidAlgebra.of ℂ _ g⁻¹) =
      character (diagRep l m l.ne_zero m.ne_zero) g := by
  rw [map_add, MonoidAlgebra.lift_of, MonoidAlgebra.lift_of, character_diagRep]
  rfl

/-- **The coordinate ring of the characters of the torus in Laurent polynomials.**  Pulling
regular functions on the set of characters of the free abelian group of rank two back along
the map sending `(l, m)` to the character of the diagonal representation
`λ ↦ diag(l, l⁻¹)`, `μ ↦ diag(m, m⁻¹)` gives an injective homomorphism of algebras to the
Laurent polynomials in `l`, `m`, here the group algebra of the free abelian group of rank two,
in which `(a, b)` is the monomial `l ^ a * m ^ b`.  It sends the trace function of `g` to
`g + g⁻¹`, and its image is the subalgebra fixed by the involution `l ↦ l⁻¹`, `m ↦ m⁻¹`. -/
theorem exists_algHom_characterCoordinateRing_torus :
    ∃ φ : characterCoordinateRing (Multiplicative ℤ × Multiplicative ℤ) →ₐ[ℂ]
        MonoidAlgebra ℂ (Multiplicative ℤ × Multiplicative ℤ),
      (∀ (f : characterCoordinateRing (Multiplicative ℤ × Multiplicative ℤ)) (l m : ℂˣ),
        MonoidAlgebra.lift ℂ ℂ (Multiplicative ℤ × Multiplicative ℤ)
            ((Units.coeHom ℂ).comp (torusWeight l m)) (φ f) =
          f.1 (characterMapB (diagRep l m l.ne_zero m.ne_zero))) ∧
      (∀ g : Multiplicative ℤ × Multiplicative ℤ,
        φ ⟨traceFunction g, Algebra.subset_adjoin ⟨g, rfl⟩⟩ =
          MonoidAlgebra.of ℂ _ g + MonoidAlgebra.of ℂ _ g⁻¹) ∧
      Function.Injective φ ∧
      ∀ P : MonoidAlgebra ℂ (Multiplicative ℤ × Multiplicative ℤ),
        P ∈ φ.range ↔ MonoidAlgebra.mapDomainAlgHom ℂ ℂ
          (invMonoidHom : Multiplicative ℤ × Multiplicative ℤ →* _) P = P := by
  classical
  -- evaluation of Laurent polynomials at all pairs of nonzero numbers
  let evAll : MonoidAlgebra ℂ (Multiplicative ℤ × Multiplicative ℤ) →ₐ[ℂ] (ℂˣ × ℂˣ → ℂ) :=
    AlgHom.pi fun x => MonoidAlgebra.lift ℂ ℂ (Multiplicative ℤ × Multiplicative ℤ)
      ((Units.coeHom ℂ).comp (torusWeight x.1 x.2))
  have hev : Function.Injective evAll := by
    rw [injective_iff_map_eq_zero]
    intro P hP
    exact eq_zero_of_forall_lift_torusWeight_eq_zero P fun l m => congrFun hP (l, m)
  -- pull-back of regular functions to pairs of nonzero numbers
  let pull : characterCoordinateRing (Multiplicative ℤ × Multiplicative ℤ) →ₐ[ℂ]
      (ℂˣ × ℂˣ → ℂ) :=
    AlgHom.pi fun x => (Pi.evalAlgHom ℂ _
      (characterMapB (diagRep x.1 x.2 x.1.ne_zero x.2.ne_zero))).comp
      (characterCoordinateRing (Multiplicative ℤ × Multiplicative ℤ)).val
  have hpull : ∀ (f : characterCoordinateRing (Multiplicative ℤ × Multiplicative ℤ))
      (x : ℂˣ × ℂˣ),
      pull f x = f.1 (characterMapB (diagRep x.1 x.2 x.1.ne_zero x.2.ne_zero)) := fun _ _ => rfl
  have hevAll : ∀ (P : MonoidAlgebra ℂ (Multiplicative ℤ × Multiplicative ℤ)) (x : ℂˣ × ℂˣ),
      evAll P x = MonoidAlgebra.lift ℂ ℂ (Multiplicative ℤ × Multiplicative ℤ)
        ((Units.coeHom ℂ).comp (torusWeight x.1 x.2)) P := fun _ _ => rfl
  have hinv : ∀ g : Multiplicative ℤ × Multiplicative ℤ,
      MonoidAlgebra.mapDomainAlgHom ℂ ℂ
        (invMonoidHom : Multiplicative ℤ × Multiplicative ℤ →* _) (MonoidAlgebra.of ℂ _ g) =
      MonoidAlgebra.of ℂ _ g⁻¹ := fun g => by
    simp [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.of_apply]
  have htr : ∀ g : Multiplicative ℤ × Multiplicative ℤ,
      pull ⟨traceFunction g, Algebra.subset_adjoin ⟨g, rfl⟩⟩ =
        evAll (MonoidAlgebra.of ℂ _ g + MonoidAlgebra.of ℂ _ g⁻¹) := fun g => by
    funext x
    rw [hpull, hevAll, lift_torusWeight_of_add_of_inv]
    rfl
  -- every pulled-back regular function is a Laurent polynomial fixed by the involution
  have h3' : ∀ f : characterSet (Multiplicative ℤ × Multiplicative ℤ) → ℂ,
      f ∈ Submodule.span ℂ
        (Set.range (traceFunction (G := Multiplicative ℤ × Multiplicative ℤ))) →
      ∃ P : MonoidAlgebra ℂ (Multiplicative ℤ × Multiplicative ℤ),
        MonoidAlgebra.mapDomainAlgHom ℂ ℂ
          (invMonoidHom : Multiplicative ℤ × Multiplicative ℤ →* _) P = P ∧
        ∀ x : ℂˣ × ℂˣ,
          evAll P x = f (characterMapB (diagRep x.1 x.2 x.1.ne_zero x.2.ne_zero)) := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨g, rfl⟩ := hf
      refine ⟨MonoidAlgebra.of ℂ _ g + MonoidAlgebra.of ℂ _ g⁻¹, ?_, fun x => ?_⟩
      · rw [map_add, hinv, hinv, inv_inv, add_comm]
      · exact (congrFun (htr g) x).symm
    | zero => exact ⟨0, map_zero _, fun x => by rw [map_zero]; rfl⟩
    | add f f' _ _ ih ih' =>
      obtain ⟨P, hP, hPf⟩ := ih
      obtain ⟨P', hP', hPf'⟩ := ih'
      refine ⟨P + P', by rw [map_add, hP, hP'], fun x => ?_⟩
      rw [map_add, Pi.add_apply, hPf, hPf']
      rfl
    | smul c f _ ih =>
      obtain ⟨P, hP, hPf⟩ := ih
      refine ⟨c • P, by rw [map_smul, hP], fun x => ?_⟩
      rw [map_smul, Pi.smul_apply, hPf]
      rfl
  have h3 : ∀ f : characterCoordinateRing (Multiplicative ℤ × Multiplicative ℤ),
      ∃ P : MonoidAlgebra ℂ (Multiplicative ℤ × Multiplicative ℤ),
        MonoidAlgebra.mapDomainAlgHom ℂ ℂ
          (invMonoidHom : Multiplicative ℤ × Multiplicative ℤ →* _) P = P ∧
        evAll P = pull f := by
    rintro ⟨f, hf⟩
    rw [← Subalgebra.mem_toSubmodule, ← span_range_traceFunction] at hf
    obtain ⟨P, hP, hPf⟩ := h3' f hf
    exact ⟨P, hP, funext hPf⟩
  -- every symmetrised Laurent polynomial is a pulled-back regular function
  have h4 : ∀ P : MonoidAlgebra ℂ (Multiplicative ℤ × Multiplicative ℤ),
      ∃ f : characterCoordinateRing (Multiplicative ℤ × Multiplicative ℤ),
        evAll (P + MonoidAlgebra.mapDomainAlgHom ℂ ℂ
          (invMonoidHom : Multiplicative ℤ × Multiplicative ℤ →* _) P) = pull f := by
    intro P
    induction P using MonoidAlgebra.induction_on with
    | of g => exact ⟨⟨traceFunction g, Algebra.subset_adjoin ⟨g, rfl⟩⟩, by rw [hinv, htr]⟩
    | add P Q hP hQ =>
      obtain ⟨f, hf⟩ := hP
      obtain ⟨f', hf'⟩ := hQ
      refine ⟨f + f', ?_⟩
      have e : P + Q + MonoidAlgebra.mapDomainAlgHom ℂ ℂ
          (invMonoidHom : Multiplicative ℤ × Multiplicative ℤ →* _) (P + Q) =
          (P + MonoidAlgebra.mapDomainAlgHom ℂ ℂ
            (invMonoidHom : Multiplicative ℤ × Multiplicative ℤ →* _) P) +
          (Q + MonoidAlgebra.mapDomainAlgHom ℂ ℂ
            (invMonoidHom : Multiplicative ℤ × Multiplicative ℤ →* _) Q) := by
        rw [map_add]
        abel
      rw [e, map_add, hf, hf', map_add]
    | smul c P hP =>
      obtain ⟨f, hf⟩ := hP
      refine ⟨c • f, ?_⟩
      have e : c • P + MonoidAlgebra.mapDomainAlgHom ℂ ℂ
          (invMonoidHom : Multiplicative ℤ × Multiplicative ℤ →* _) (c • P) =
          c • (P + MonoidAlgebra.mapDomainAlgHom ℂ ℂ
            (invMonoidHom : Multiplicative ℤ × Multiplicative ℤ →* _) P) := by
        rw [map_smul, smul_add]
      rw [e, map_smul, hf, map_smul]
  have hrange : ∀ f, pull f ∈ evAll.range := fun f => by
    obtain ⟨P, -, hP⟩ := h3 f
    exact ⟨P, hP⟩
  let φ : characterCoordinateRing (Multiplicative ℤ × Multiplicative ℤ) →ₐ[ℂ]
      MonoidAlgebra ℂ (Multiplicative ℤ × Multiplicative ℤ) :=
    ((AlgEquiv.ofInjective evAll hev).symm : evAll.range →ₐ[ℂ] _).comp
      (pull.codRestrict evAll.range hrange)
  have hφ : ∀ f, evAll (φ f) = pull f := fun f => by
    have h := AlgEquiv.apply_symm_apply (AlgEquiv.ofInjective evAll hev)
      (pull.codRestrict evAll.range hrange f)
    have h' := congrArg Subtype.val h
    rw [AlgEquiv.ofInjective_apply] at h'
    exact h'
  refine ⟨φ, fun f l m => ?_, fun g => ?_, fun f f' h => ?_, fun P => ⟨?_, fun hP => ?_⟩⟩
  · exact congrFun (hφ f) (l, m)
  · exact hev ((hφ _).trans (htr g))
  · have h' : pull f = pull f' := by rw [← hφ, ← hφ, h]
    refine Subtype.ext (funext fun χ => ?_)
    obtain ⟨l, m, rfl⟩ := exists_characterMap_diagRep_eq χ
    exact congrFun h' (l, m)
  · intro hP
    obtain ⟨f, rfl⟩ := (AlgHom.mem_range φ).1 hP
    obtain ⟨P, hP, hPf⟩ := h3 f
    have : P = φ f := hev (hPf.trans (hφ f).symm)
    rw [← this, hP]
  · obtain ⟨f, hf⟩ := h4 P
    rw [hP] at hf
    refine (AlgHom.mem_range φ).2 ⟨(1 / 2 : ℂ) • f, hev ?_⟩
    rw [hφ, map_smul, ← hf, ← map_smul, ← two_smul ℂ P, smul_smul]
    norm_num

end CharacterVariety
