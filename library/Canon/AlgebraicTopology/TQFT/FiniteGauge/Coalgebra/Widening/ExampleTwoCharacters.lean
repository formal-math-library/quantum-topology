import Canon.AlgebraicTopology.TQFT.FiniteGauge.Coalgebra
import Mathlib.RingTheory.Ideal.Prod
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.SetTheory.Cardinal.Finite

namespace LabelSetTwoCharacters

open CategoryTheory

variable {R : Type} [CommRing R]

/-- The annihilator of a label: for a simple module `M` over a commutative ring `R`, the ideal of
all `r` with `r • M = 0`. It does not depend on the choice of `M` within its isomorphism class,
since isomorphic modules have the same annihilator.
See more: Freed–Quinn, Chern–Simons theory with finite gauge group, p. 25, prose (following
Proposition 4.2).

Catalogue: qt-def-label-set-of-irreducible-corepresentations. -/
def annihilatorOf : ModuleCat.SimpleIsoClass R → Ideal R :=
  Quotient.lift (fun M => Module.annihilator R M.obj) fun _ _ h =>
    h.elim fun i => ((ObjectProperty.ι _).mapIso i).toLinearEquiv.annihilator_eq

/-- Over a commutative ring the annihilator of a label is a maximal ideal.
See more: Freed–Quinn, Chern–Simons theory with finite gauge group, p. 25, prose (following
Proposition 4.2).

Catalogue: qt-def-label-set-of-irreducible-corepresentations. -/
theorem annihilatorOf_isMaximal (x : ModuleCat.SimpleIsoClass R) : (annihilatorOf x).IsMaximal :=
  Quotient.inductionOn x fun M => by
    have := M.property
    exact IsSimpleModule.annihilator_isMaximal (R := R) (M := M.obj)

/-- Over a commutative ring two labels with the same annihilator are equal: a simple module is
`R ⧸ I` for a maximal ideal `I`, and `I` is its annihilator.
See more: Freed–Quinn, Chern–Simons theory with finite gauge group, p. 25, prose (following
Proposition 4.2).

Catalogue: qt-def-label-set-of-irreducible-corepresentations. -/
theorem annihilatorOf_injective : Function.Injective (annihilatorOf (R := R)) := by
  intro x y
  refine Quotient.inductionOn₂ x y fun M N h => Quotient.sound ?_
  obtain ⟨I, -, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp M.property
  obtain ⟨J, -, ⟨f⟩⟩ := isSimpleModule_iff_quot_maximal.mp N.property
  have h' : Module.annihilator R M.obj = Module.annihilator R N.obj := h
  rw [e.annihilator_eq, f.annihilator_eq, Ideal.annihilator_quotient,
    Ideal.annihilator_quotient] at h'
  subst h'
  exact ⟨ObjectProperty.isoMk _ (e.trans f.symm).toModuleIso⟩

/-- The label of the simple module `R ⧸ I`, for a maximal ideal `I` of `R`.
See more: Freed–Quinn, Chern–Simons theory with finite gauge group, p. 25, prose (following
Proposition 4.2).

Catalogue: qt-def-label-set-of-irreducible-corepresentations. -/
def quotientLabel (I : Ideal R) (hI : I.IsMaximal) : ModuleCat.SimpleIsoClass R :=
  Quotient.mk _ ⟨ModuleCat.of R (R ⧸ I),
    isSimpleModule_iff_quot_maximal.mpr ⟨I, hI, ⟨LinearEquiv.refl R _⟩⟩⟩

/-- The annihilator of the label of `R ⧸ I` is `I`.
See more: Freed–Quinn, Chern–Simons theory with finite gauge group, p. 25, prose (following
Proposition 4.2).

Catalogue: qt-def-label-set-of-irreducible-corepresentations. -/
theorem annihilatorOf_quotientLabel (I : Ideal R) (hI : I.IsMaximal) :
    annihilatorOf (quotientLabel I hI) = I :=
  Ideal.annihilator_quotient

/-- The ideal `0 × ℂ` of `ℂ × ℂ` is maximal: it is the kernel of the first coordinate character
`(a, b) ↦ a` (for `ℂ[ℤ/2] ≅ ℂ × ℂ`, the trivial character), a surjection onto a field.
See more: Freed–Quinn, Chern–Simons theory with finite gauge group, p. 25, prose (following
Proposition 4.2).

Catalogue: qt-def-label-set-of-irreducible-corepresentations. -/
theorem isMaximal_prod_bot_top : (Ideal.prod (⊥ : Ideal ℂ) (⊤ : Ideal ℂ)).IsMaximal := by
  have h : RingHom.ker (RingHom.fst ℂ ℂ) = Ideal.prod ⊥ ⊤ := by
    ext x
    simp [Ideal.mem_prod]
  exact h ▸ RingHom.ker_isMaximal_of_surjective _ Prod.fst_surjective

/-- The ideal `ℂ × 0` of `ℂ × ℂ` is maximal: it is the kernel of the second coordinate character
`(a, b) ↦ b` (for `ℂ[ℤ/2] ≅ ℂ × ℂ`, the sign character), a surjection onto a field.
See more: Freed–Quinn, Chern–Simons theory with finite gauge group, p. 25, prose (following
Proposition 4.2).

Catalogue: qt-def-label-set-of-irreducible-corepresentations. -/
theorem isMaximal_prod_top_bot : (Ideal.prod (⊤ : Ideal ℂ) (⊥ : Ideal ℂ)).IsMaximal := by
  have h : RingHom.ker (RingHom.snd ℂ ℂ) = Ideal.prod ⊤ ⊥ := by
    ext x
    simp [Ideal.mem_prod]
  exact h ▸ RingHom.ker_isMaximal_of_surjective _ Prod.snd_surjective

/-- The first label of `ℂ × ℂ`: the class of the simple module `ℂ` on which `(a, b)` acts by `a`
(realised as `(ℂ × ℂ) ⧸ (0 × ℂ)`).
See more: Freed–Quinn, Chern–Simons theory with finite gauge group, p. 25, prose (following
Proposition 4.2).
Catalogue: qt-def-label-set-of-irreducible-corepresentations. -/
def firstLabel : ModuleCat.SimpleIsoClass (ℂ × ℂ) :=
  quotientLabel _ isMaximal_prod_bot_top

/-- The second label of `ℂ × ℂ`: the class of the simple module `ℂ` on which `(a, b)` acts by `b`
(realised as `(ℂ × ℂ) ⧸ (ℂ × 0)`).
See more: Freed–Quinn, Chern–Simons theory with finite gauge group, p. 25, prose (following
Proposition 4.2).
Catalogue: qt-def-label-set-of-irreducible-corepresentations. -/
def secondLabel : ModuleCat.SimpleIsoClass (ℂ × ℂ) :=
  quotientLabel _ isMaximal_prod_top_bot

/-- The two labels differ: the idempotent `(0, 1)` kills the first simple module and not the
second. So the label set of `ℂ × ℂ` is not a single point.
See more: Freed–Quinn, Chern–Simons theory with finite gauge group, p. 25, prose (following
Proposition 4.2).
Catalogue: qt-def-label-set-of-irreducible-corepresentations. -/
theorem firstLabel_ne_secondLabel : firstLabel ≠ secondLabel := by
  intro h
  have h' := congrArg annihilatorOf h
  rw [firstLabel, secondLabel, annihilatorOf_quotientLabel, annihilatorOf_quotientLabel] at h'
  have hmem : ((0 : ℂ), (1 : ℂ)) ∈ Ideal.prod (⊥ : Ideal ℂ) (⊤ : Ideal ℂ) := by
    simp [Ideal.mem_prod]
  rw [h'] at hmem
  simp [Ideal.mem_prod] at hmem

/-- Every label of `ℂ × ℂ` is one of the two: every simple `ℂ × ℂ`-module is, up to isomorphism,
`ℂ` through the first or through the second coordinate.
See more: Freed–Quinn, Chern–Simons theory with finite gauge group, p. 25, prose (following
Proposition 4.2).
Catalogue: qt-def-label-set-of-irreducible-corepresentations. -/
theorem eq_firstLabel_or_eq_secondLabel (x : ModuleCat.SimpleIsoClass (ℂ × ℂ)) :
    x = firstLabel ∨ x = secondLabel := by
  have hmax := annihilatorOf_isMaximal x
  have hbot : ∀ p : Ideal ℂ, p.IsPrime → p = ⊥ := fun p hp =>
    (Ideal.eq_bot_or_top p).resolve_right hp.ne_top
  rcases (Ideal.ideal_prod_prime (annihilatorOf x)).mp hmax.isPrime with
    ⟨p, hp, hx⟩ | ⟨p, hp, hx⟩
  · left
    apply annihilatorOf_injective
    rw [firstLabel, annihilatorOf_quotientLabel, hx, hbot p hp]
  · right
    apply annihilatorOf_injective
    rw [secondLabel, annihilatorOf_quotientLabel, hx, hbot p hp]

/-- The label set of `ℂ × ℂ` has exactly two elements, as many as the matrix factors `ℂ`, `ℂ` of
`ℂ × ℂ` and as the characters of `ℤ/2`.
See more: Freed–Quinn, Chern–Simons theory with finite gauge group, p. 25, prose (following
Proposition 4.2).
Catalogue: qt-def-label-set-of-irreducible-corepresentations. -/
theorem card_simpleIsoClass_prod : Nat.card (ModuleCat.SimpleIsoClass (ℂ × ℂ)) = 2 := by
  refine Nat.card_eq_two_iff.mpr ⟨firstLabel, secondLabel, firstLabel_ne_secondLabel, ?_⟩
  ext x
  simpa using eq_firstLabel_or_eq_secondLabel x

end LabelSetTwoCharacters
