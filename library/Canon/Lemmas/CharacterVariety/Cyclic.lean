/-
The character variety of the infinite cyclic group is a line.
-/
import Canon.AlgebraicSet.Curve
import Canon.CharacterVariety.InvariantRing
import Canon.Lemmas.AlgebraicSet.Basic
import Canon.Lemmas.AlgebraicSet.Line
import Canon.Lemmas.CharacterVariety.CharacterSetAlgebraic
import Canon.Lemmas.CharacterVariety.CoordinateRings
import Canon.Lemmas.CharacterVariety.InfiniteCyclic
import Canon.Lemmas.CharacterVariety.TraceCoordinatePoints
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Roots

/-!
# The character variety of the infinite cyclic group

Write `t` for the generator `Multiplicative.ofAdd 1` of the infinite cyclic group
`Multiplicative ℤ`.  A character `χ` of this group is determined by the complex number `χ t`,
which is arbitrary, and the regular functions on the set of characters are the polynomials in
the coordinate `χ ↦ χ t`.

The file begins with two facts valid for every group: the representations are the `ℂ`-points
of the ring of regular functions on the representation variety, and the characters are the
`ℂ`-points of the ring of regular functions on the set of characters; for a finitely generated
group both rings are finitely generated.  So the Zariski closed, irreducible, one-dimensional
subsets of these two algebraic sets are affine curves.

## Main statements

* `CharacterVariety.coordinateRing.exists_forall_eq_apply`,
  `CharacterVariety.characterCoordinateRing.exists_forall_eq_apply`: every homomorphism of
  `ℂ`-algebras from the regular functions to `ℂ` is the evaluation at a representation,
  respectively at a character.
* `CharacterVariety.Cyclic.exists_polynomial_traceFunction`: every trace function is a
  polynomial in the trace function of `t`.
* `CharacterVariety.Cyclic.evalT`: the bijection `χ ↦ χ t` of the set of characters with `ℂ`.
* `CharacterVariety.Cyclic.polyEquiv`: the isomorphism of `ℂ[X]` with the ring of regular
  functions on the set of characters, `X` going to the coordinate.
* `CharacterVariety.Cyclic.isClosed_iff_finite_or_eq_univ`: the Zariski closed sets of
  characters are the finite sets and the whole set.
* `CharacterVariety.Cyclic.curve`: the whole set of characters as an irreducible curve.
-/

namespace CharacterVariety

open Matrix AlgebraicSet Topology

variable {G : Type*} [Group G]

/-! ### The points of the representation variety and of the character variety -/

/-- The regular functions separate the representations. -/
theorem coordinateRing.eq_of_forall_apply_eq (ρ η : G →* SpecialLinearGroup (Fin 2) ℂ)
    (h : ∀ f : coordinateRing G, (f : (G →* SpecialLinearGroup (Fin 2) ℂ) → ℂ) ρ =
      (f : (G →* SpecialLinearGroup (Fin 2) ℂ) → ℂ) η) : ρ = η :=
  MonoidHom.ext fun γ => Subtype.ext (Matrix.ext fun i j =>
    h ⟨fun ρ => (ρ γ).1 i j, Algebra.subset_adjoin (Set.mem_range_self (γ, i, j))⟩)

/-- Every homomorphism of `ℂ`-algebras from the regular functions on the representation variety
to `ℂ` is the evaluation at a representation: the one that the homomorphism defines on the
universal representation ring. -/
theorem coordinateRing.exists_forall_eq_apply (φ : coordinateRing G →ₐ[ℂ] ℂ) :
    ∃ ρ : G →* SpecialLinearGroup (Fin 2) ℂ, ∀ f : coordinateRing G,
      φ f = (f : (G →* SpecialLinearGroup (Fin 2) ℂ) → ℂ) ρ := by
  have hmem : ∀ x : RepRing ℂ G, evalRep G x ∈ coordinateRing G := fun x => by
    rw [← range_evalRep]
    exact ⟨x, rfl⟩
  obtain ⟨ρ, hρ⟩ := exists_liftHom_eq (φ.comp ((evalRep G).codRestrict (coordinateRing G) hmem))
  refine ⟨ρ, fun f => ?_⟩
  refine algHom_eq_eval_of_adjoin φ _ ?_ f
  rintro _ ⟨x, rfl⟩
  have h := congrArg (fun ψ : RepRing ℂ G →ₐ[ℂ] ℂ => ψ (RepRing.mk ℂ G (MvPolynomial.X x))) hρ
  have h2 := congrFun (evalRep_mk_X (G := G) x) ρ
  rw [evalRep_apply] at h2
  simp only [AlgHom.comp_apply] at h
  refine Eq.trans ?_ (h.symm.trans h2)
  congr 1
  exact Subtype.ext (evalRep_mk_X x).symm

/-- The regular functions on the representation variety of a finitely generated group form a
finitely generated algebra. -/
instance coordinateRing.finiteType [Group.FG G] : Algebra.FiniteType ℂ (coordinateRing G) := by
  have := RepRing.finiteType (k := ℂ) (G := G)
  rw [← range_evalRep]
  exact Algebra.FiniteType.of_surjective (evalRep G).rangeRestrict
    (AlgHom.rangeRestrict_surjective _)

/-- The regular functions separate the characters. -/
theorem characterCoordinateRing.eq_of_forall_apply_eq (χ ψ : characterSet G)
    (h : ∀ f : characterCoordinateRing G,
      (f : characterSet G → ℂ) χ = (f : characterSet G → ℂ) ψ) : χ = ψ :=
  Subtype.ext (funext fun γ =>
    h ⟨traceFunction γ, Algebra.subset_adjoin (Set.mem_range_self γ)⟩)

/-- Every homomorphism of `ℂ`-algebras from the regular functions on the set of characters to
`ℂ` is the evaluation at a character: its values on the trace functions satisfy the trace
identity, so by Helling's theorem they are the values of a character. -/
theorem characterCoordinateRing.exists_forall_eq_apply (φ : characterCoordinateRing G →ₐ[ℂ] ℂ) :
    ∃ χ : characterSet G, ∀ f : characterCoordinateRing G, φ f = (f : characterSet G → ℂ) χ := by
  let I : G → characterCoordinateRing G := fun γ =>
    ⟨traceFunction γ, Algebra.subset_adjoin (Set.mem_range_self γ)⟩
  have h1 : I 1 = algebraMap ℂ (characterCoordinateRing G) 2 :=
    Subtype.ext (funext fun χ => ((mem_characterSet_iff_traceIdentity χ.1).1 χ.2).1)
  have h2 : ∀ g h : G, I (g * h) + I (g * h⁻¹) = I g * I h := fun g h =>
    Subtype.ext (funext fun χ => ((mem_characterSet_iff_traceIdentity χ.1).1 χ.2).2 g h)
  have hmem : (fun γ => φ (I γ)) ∈ characterSet G := by
    rw [mem_characterSet_iff_traceIdentity]
    refine ⟨?_, fun g h => ?_⟩
    · rw [h1, AlgHom.commutes]
      rfl
    · rw [← map_add, h2, map_mul]
  refine ⟨⟨_, hmem⟩, fun f => ?_⟩
  refine algHom_eq_eval_of_adjoin φ _ ?_ f
  rintro _ ⟨γ, rfl⟩
  rfl

/-- The regular functions on the set of characters of a finitely generated group form a
finitely generated algebra. -/
instance characterCoordinateRing.finiteType [hG : Group.FG G] :
    Algebra.FiniteType ℂ (characterCoordinateRing G) := by
  obtain ⟨T, hT, hfin⟩ := Group.fg_iff.1 hG
  have hfinT : Finite T := hfin
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin T
  have ha : Subgroup.closure (Set.range fun i : Fin n => ((e.symm i : T) : G)) = ⊤ := by
    have : (Set.range fun i : Fin n => ((e.symm i : T) : G)) = T := by
      ext g
      constructor
      · rintro ⟨i, rfl⟩
        exact (e.symm i).2
      · intro hg
        exact ⟨e ⟨g, hg⟩, by simp⟩
    rw [this]
    exact hT
  have := finiteType_invariantRing _ ha
  exact Algebra.FiniteType.equiv this characterCoordinateRingEquivInvariantRing.symm

end CharacterVariety

namespace CharacterVariety.Cyclic

open Polynomial AlgebraicSet Topology

/-- On the characters of the infinite cyclic group, the trace function of every element is a
polynomial in the trace function of the generator. -/
theorem exists_polynomial_traceFunction (g : Multiplicative ℤ) :
    ∃ p : ℂ[X], ∀ χ : characterSet (Multiplicative ℤ),
      traceFunction g χ = p.eval (χ.1 (Multiplicative.ofAdd 1)) := by
  refine traceFunction_int_induction
    (P := fun a => ∃ p : ℂ[X], ∀ χ : characterSet (Multiplicative ℤ),
      a χ = p.eval (χ.1 (Multiplicative.ofAdd 1))) ⟨C 2, fun χ => ?_⟩ ⟨X, fun χ => ?_⟩ ?_ g
  · rw [traceFunction_ofAdd_zero]
    simp
  · simp [traceFunction]
  · rintro a b ⟨p, hp⟩ ⟨q, hq⟩
    exact ⟨p * X - q, fun χ => by simp [hp χ, hq χ, traceFunction]⟩

/-- The coordinate function of the character variety of the infinite cyclic group: the trace
function of the generator, as a regular function on the set of characters. -/
def coordinate : characterCoordinateRing (Multiplicative ℤ) :=
  ⟨traceFunction (Multiplicative.ofAdd 1), Algebra.subset_adjoin (Set.mem_range_self _)⟩

/-- The value of the coordinate function at a character is its value at the generator. -/
theorem coordinate_apply (χ : characterSet (Multiplicative ℤ)) :
    (coordinate : characterSet (Multiplicative ℤ) → ℂ) χ = χ.1 (Multiplicative.ofAdd 1) :=
  rfl

/-- Substitution of the coordinate function in a polynomial, as a homomorphism from the
polynomial ring to the ring of regular functions on the characters of the infinite cyclic
group. -/
noncomputable def polyHom : ℂ[X] →ₐ[ℂ] characterCoordinateRing (Multiplicative ℤ) :=
  aeval coordinate

/-- The regular function attached to a polynomial `p` sends a character `χ` to the value of
`p` at `χ t`, where `t` is the generator. -/
theorem polyHom_apply (p : ℂ[X]) (χ : characterSet (Multiplicative ℤ)) :
    (polyHom p : characterSet (Multiplicative ℤ) → ℂ) χ =
      p.eval (χ.1 (Multiplicative.ofAdd 1)) := by
  have h := aeval_algHom_apply
    ((Pi.evalAlgHom ℂ (fun _ : characterSet (Multiplicative ℤ) => ℂ) χ).comp
      (characterCoordinateRing (Multiplicative ℤ)).val) coordinate p
  rw [coe_aeval_eq_eval] at h
  exact h.symm

/-- A character of the infinite cyclic group is given by its value at the generator, which can
be any complex number: the set of characters is a line. -/
noncomputable def evalT : characterSet (Multiplicative ℤ) ≃ ℂ :=
  Equiv.ofBijective (fun χ => χ.1 (Multiplicative.ofAdd 1))
    ⟨fun _ _ h => eq_of_traceFunction_ofAdd_one_eq h, exists_traceFunction_ofAdd_one_eq⟩

/-- The bijection of the set of characters with the line is evaluation at the generator. -/
theorem evalT_apply (χ : characterSet (Multiplicative ℤ)) :
    evalT χ = χ.1 (Multiplicative.ofAdd 1) :=
  rfl

/-- Different polynomials give different regular functions on the set of characters. -/
theorem polyHom_injective : Function.Injective polyHom := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  refine Polynomial.funext fun c => ?_
  have h := congrArg (fun f : characterCoordinateRing (Multiplicative ℤ) =>
    (f : characterSet (Multiplicative ℤ) → ℂ) (evalT.symm c)) hp
  simpa [polyHom_apply, ← evalT_apply] using h

/-- Every regular function on the set of characters of the infinite cyclic group is a
polynomial in the coordinate function. -/
theorem polyHom_surjective : Function.Surjective polyHom := by
  rintro ⟨f, hf⟩
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨g, rfl⟩ := hf
    obtain ⟨p, hp⟩ := exists_polynomial_traceFunction g
    exact ⟨p, Subtype.ext (funext fun χ => (polyHom_apply p χ).trans (hp χ).symm)⟩
  | algebraMap r => exact ⟨C r, Subtype.ext (funext fun χ => by simp [polyHom_apply])⟩
  | add f g hf hg ihf ihg =>
    obtain ⟨p, hp⟩ := ihf
    obtain ⟨q, hq⟩ := ihg
    exact ⟨p + q, by rw [map_add, hp, hq]; rfl⟩
  | mul f g hf hg ihf ihg =>
    obtain ⟨p, hp⟩ := ihf
    obtain ⟨q, hq⟩ := ihg
    exact ⟨p * q, by rw [map_mul, hp, hq]; rfl⟩

/-- The ring of regular functions on the set of characters of the infinite cyclic group is the
polynomial ring in the coordinate function. -/
noncomputable def polyEquiv : ℂ[X] ≃ₐ[ℂ] characterCoordinateRing (Multiplicative ℤ) :=
  AlgEquiv.ofBijective polyHom ⟨polyHom_injective, polyHom_surjective⟩

/-- The regular function attached to a polynomial `p` sends a character `χ` to the value of
`p` at `χ t`, where `t` is the generator. -/
theorem polyEquiv_apply (p : ℂ[X]) (χ : characterSet (Multiplicative ℤ)) :
    (polyEquiv p : characterSet (Multiplicative ℤ) → ℂ) χ =
      p.eval (χ.1 (Multiplicative.ofAdd 1)) :=
  polyHom_apply p χ

/-- The polynomial `X` corresponds to the coordinate function. -/
theorem polyEquiv_X : polyEquiv X = coordinate := by
  simp [polyEquiv, polyHom]

/-- A nonzero regular function on the set of characters of the infinite cyclic group has
finitely many zeros. -/
theorem finite_zeroLocus_of_ne_zero (f : characterCoordinateRing (Multiplicative ℤ)) (hf : f ≠ 0) :
    (zeroLocus (characterCoordinateRing (Multiplicative ℤ)) {f}).Finite := by
  obtain ⟨p, rfl⟩ := polyEquiv.surjective f
  have hp : p ≠ 0 := fun h => hf (by rw [h, map_zero])
  have hroots : {c : ℂ | p.IsRoot c}.Finite := by
    have : {c : ℂ | p.IsRoot c} = (p.roots.toFinset : Set ℂ) := by
      ext c
      simp [hp]
    rw [this]
    exact Finset.finite_toSet _
  refine Set.Finite.subset (hroots.preimage evalT.injective.injOn) fun χ hχ => ?_
  have h := hχ (polyEquiv p) (Set.mem_singleton _)
  rw [polyEquiv_apply] at h
  exact h

/-- The points of the set of characters of the infinite cyclic group are Zariski closed. -/
theorem isClosed_singleton (χ : characterSet (Multiplicative ℤ)) :
    IsClosed[zariskiTopology (characterCoordinateRing (Multiplicative ℤ))] ({χ} : Set _) := by
  rw [isClosed_iff]
  refine ⟨{polyEquiv (X - C (evalT χ))}, ?_⟩
  ext χ'
  simp only [Set.mem_singleton_iff, mem_zeroLocus, forall_eq, polyEquiv_apply, eval_sub, eval_X,
    eval_C, sub_eq_zero, ← evalT_apply, evalT.apply_eq_iff_eq]

/-- The Zariski closed subsets of the set of characters of the infinite cyclic group are the
finite subsets and the whole set. -/
theorem isClosed_iff_finite_or_eq_univ (W : Set (characterSet (Multiplicative ℤ))) :
    IsClosed[zariskiTopology (characterCoordinateRing (Multiplicative ℤ))] W ↔ W.Finite ∨ W =
        Set.univ :=
  AlgebraicSet.isClosed_iff_finite_or_eq_univ _ finite_zeroLocus_of_ne_zero isClosed_singleton W

/-- The set of characters of the infinite cyclic group is infinite. -/
theorem infinite_univ : (Set.univ : Set (characterSet (Multiplicative ℤ))).Infinite := by
  have : Infinite (characterSet (Multiplicative ℤ)) := Infinite.of_injective _ evalT.symm.injective
  exact Set.infinite_univ

/-- The whole character variety of the infinite cyclic group, as an irreducible curve: it is
Zariski closed, irreducible and of dimension one. -/
noncomputable def curve : Curve (characterCoordinateRing (Multiplicative ℤ)) where
  carrier := Set.univ
  isClosed := @isClosed_univ _ (zariskiTopology _)
  isIrreducible := isIrreducible_of_infinite _ infinite_univ
    (inter_zeroLocus_finite_of_ne_zero _ finite_zeroLocus_of_ne_zero)
  dim_eq_one := dim_eq_one_of_infinite _ infinite_univ
    (inter_zeroLocus_finite_of_ne_zero _ finite_zeroLocus_of_ne_zero)
    fun χ _ => isClosed_singleton χ
  finiteType := finiteType_quotient _ _
  existsUnique_eval := existsUnique_eval_of_isClosed _ characterCoordinateRing.eq_of_forall_apply_eq
    characterCoordinateRing.exists_forall_eq_apply (@isClosed_univ _ (zariskiTopology _))

/-- The curve is the whole set of characters. -/
theorem curve_carrier : curve.carrier = Set.univ :=
  rfl

/-- No nonzero regular function vanishes on the whole character variety of the infinite cyclic
group. -/
theorem vanishingIdeal_curve :
    vanishingIdeal (characterCoordinateRing (Multiplicative ℤ)) curve.carrier = ⊥ :=
  vanishingIdeal_univ _

end CharacterVariety.Cyclic
