import Canon.AlgebraicGeometry.CharacterVariety.Basic.Sanity
import Canon.AlgebraicGeometry.CharacterVariety.Tangent
import Canon.Lemmas.ComplementaryLemmas.FiniteMatrixGroup
import Canon.Lemmas.ComplementaryLemmas.SchemeSmoothClasses
import Canon.Lemmas.CharacterVariety.GLOneRepresentations
import Canon.Lemmas.CharacterVariety.GLTwoInvolutions
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Tests for `Canon.AlgebraicGeometry.CharacterVariety.Tangent`

## Scheme smooth representations and the scheme smooth locus

`IsSchemeSmoothRep ρ` says that the local ring of the representation scheme `Hom(Γ, G)` at the
point `ρ` is regular, and `schemeSmoothCharacterLocus Γ G` is the set of points of the character
variety `X_G(Γ)` that are classes of such representations.

* Scheme smoothness is the equality of the dimension of the Zariski cotangent space at the point
  with the dimension of the local ring there. It is invariant under conjugation, so it only
  depends on the orbit, and under isomorphisms of the group `Γ`; the locus is invariant too.
* For a finite group `G` of matrices and a finitely generated `Γ`, such as the fundamental group of a
  compact manifold, the points of the character variety are the conjugacy classes of
  representations, and all of them lie in the locus.
* `Hom(ℤ, GL₁) = 𝔾_m` is a smooth curve: over an infinite field, so over `ℂ`, every representation
  `ℤ → GL₁` is scheme smooth. The locus is then the set of all classes of representations, and
  distinct representations have distinct classes.
* `Hom(ℤ/2, GL₁) = μ₂ = Spec k[x]/(x² - 1)`. In characteristic other than `2`, so over `ℂ`, it is
  two reduced points and both representations are scheme smooth. Over an infinite field of characteristic `2` it is
  the double point `Spec k[x]/(x - 1)²`: its underlying set is a single point, but its only
  representation is not scheme smooth, and the locus is empty although the character variety
  is not. The condition is on the scheme, not on the reduced algebraic set.
* In `GL₂` over an infinite field of characteristic `2` the involutions `1` and `[[1, 1], [0, 1]]`
  have the same class. The second is scheme smooth and the first is not, so the class lies in the
  locus: one scheme smooth representative is enough, and not every representative has to be one.

In the examples the group `GL₁(k)` is the subgroup `G = ⊤` of `GL (Fin 1) k`; it is bound by name
so that the field shows in the statements. The field is infinite where the whole group `GL₁(k)`
has to be Zariski dense in the algebraic group `GL₁`.
-/

namespace SchemeSmoothSanity

open Matrix.GeneralLinearGroup

/-! ### General properties -/

/-- The tangent dimension criterion: for a finitely generated group `Γ`, a representation `ρ` is
scheme smooth exactly when the Zariski cotangent space of `Hom(Γ, G)` at `ρ` has the dimension of
the local ring at `ρ`. -/
theorem isSchemeSmoothRep_iff_finrank_cotangentSpace {n k Γ : Type} [Fintype n] [DecidableEq n]
    [Field k] [Group Γ] [Group.FG Γ] {G : Subgroup (GL n k)} (ρ : Γ →* G) :
    haveI := RingHom.ker_isPrime (repPoint ρ)
    IsSchemeSmoothRep ρ ↔
      (Module.finrank (IsLocalRing.ResidueField (Localization.AtPrime (RingHom.ker (repPoint ρ))))
        (IsLocalRing.CotangentSpace (Localization.AtPrime (RingHom.ker (repPoint ρ)))) :
          WithBot ℕ∞) = ringKrullDim (Localization.AtPrime (RingHom.ker (repPoint ρ))) :=
  haveI := RingHom.ker_isPrime (repPoint ρ)
  haveI := RepresentationSchemeSanity.finiteType_representationAlgebra (Γ := Γ) (G := G)
  haveI : IsNoetherianRing (RepresentationAlgebra Γ G) := Algebra.FiniteType.isNoetherianRing k _
  IsRegularLocalRing.iff_finrank_cotangentSpace _

/-- Scheme smoothness is invariant under conjugation: conjugation by `g` is an automorphism of
the scheme `Hom(Γ, G)` carrying `ρ` to `g ρ g⁻¹`. -/
theorem isSchemeSmoothRep_repConj_iff {n k Γ : Type} [Fintype n] [DecidableEq n] [Field k]
    [Group Γ] {G : Subgroup (GL n k)} (g : G) (ρ : Γ →* G) :
    IsSchemeSmoothRep (repConj g ρ) ↔ IsSchemeSmoothRep ρ :=
  RepresentationAlgebra.isRegularLocalRing_repConj_iff g ρ

/-- Scheme smoothness only depends on the group up to isomorphism: restriction along a group
isomorphism `e : Γ ≃ Γ'` is an isomorphism `Hom(Γ', G) ≃ Hom(Γ, G)` carrying `σ` to `σ ∘ e`. -/
theorem isSchemeSmoothRep_comp_mulEquiv_iff {n k Γ Γ' : Type} [Fintype n] [DecidableEq n]
    [Field k] [Group Γ] [Group Γ'] {G : Subgroup (GL n k)} (e : Γ ≃* Γ') (σ : Γ' →* G) :
    IsSchemeSmoothRep (σ.comp e.toMonoidHom) ↔ IsSchemeSmoothRep σ :=
  RepresentationAlgebra.isRegularLocalRing_comp_mulEquiv_iff e σ

/-- What a class is: the class of `σ` lies in the locus exactly when there is a scheme smooth
representation on which every invariant function has the same value as on `σ`. It need not be
conjugate to `σ`, and `σ` itself need not be scheme smooth. -/
theorem ofRep_mem_schemeSmoothCharacterLocus_iff {n k Γ : Type} [Fintype n] [DecidableEq n]
    [Field k] [Group Γ] {G : Subgroup (GL n k)} (σ : Γ →* G) :
    characterVariety.ofRep σ ∈ schemeSmoothCharacterLocus Γ G ↔
      ∃ ρ : Γ →* G, IsSchemeSmoothRep ρ ∧ ∀ f ∈ characterRing Γ G, f ρ = f σ :=
  ComplementaryLemmas.ofRep_mem_schemeSmoothCharacterLocus_iff σ

/-- The locus is closed under passing to a conjugate representative: the class of `g ρ g⁻¹` is
the class of `ρ`, and it lies in the locus as soon as `ρ` is scheme smooth. -/
theorem mk_repConj_mem_schemeSmoothCharacterLocus {n k Γ : Type} [Fintype n] [DecidableEq n]
    [Field k] [Group Γ] {G : Subgroup (GL n k)} (g : G) {ρ : Γ →* G} (hρ : IsSchemeSmoothRep ρ) :
    characterVariety.ofRep (repConj g ρ) = characterVariety.ofRep ρ ∧
      characterVariety.ofRep (repConj g ρ) ∈ schemeSmoothCharacterLocus Γ G :=
  ⟨characterVariety.mk_repConj g ρ, repConj g ρ, (isSchemeSmoothRep_repConj_iff g ρ).2 hρ, rfl⟩

/-- The locus only depends on the group up to isomorphism: for `e : Γ ≃ Γ'` the class of `ρ ∘ e`
lies in the locus of `Γ` exactly when the class of `ρ` lies in the locus of `Γ'`. For fundamental
groups this makes the locus independent of the basepoint. -/
theorem mk_comp_mulEquiv_mem_schemeSmoothCharacterLocus_iff {n k Γ Γ' : Type} [Fintype n]
    [DecidableEq n] [Field k] [Group Γ] [Group Γ'] {G : Subgroup (GL n k)} (e : Γ ≃* Γ')
    (ρ : Γ' →* G) :
    characterVariety.ofRep (ρ.comp e.toMonoidHom) ∈ schemeSmoothCharacterLocus Γ G ↔
      characterVariety.ofRep ρ ∈ schemeSmoothCharacterLocus Γ' G := by
  constructor
  · rintro ⟨τ, hτ, hmk⟩
    obtain ⟨σ, rfl⟩ := exists_eq_comp_mulEquiv e τ
    exact ⟨σ, (isSchemeSmoothRep_comp_mulEquiv_iff e σ).1 hτ,
      (characterVariety.mk_comp_mulEquiv_eq_iff e σ ρ).1 hmk⟩
  · rintro ⟨σ, hσ, hmk⟩
    exact ⟨σ.comp e.toMonoidHom, (isSchemeSmoothRep_comp_mulEquiv_iff e σ).2 hσ,
      (characterVariety.mk_comp_mulEquiv_eq_iff e σ ρ).2 hmk⟩

/-! ### Finite groups -/

/-- For a finite group `G` of matrices and a finitely generated group `Γ`, every point of the
character variety is the class of a representation `Γ → G`, and two representations have the same
class exactly when they are conjugate. -/
theorem characterVariety_of_finite {n k Γ : Type} [Fintype n] [DecidableEq n] [Field k] [Group Γ]
    [Group.FG Γ] {G : Subgroup (GL n k)} [Finite G] :
    Function.Surjective (characterVariety.ofRep : (Γ →* G) → characterVariety Γ G) ∧
      ∀ ρ σ : Γ →* G, characterVariety.ofRep ρ = characterVariety.ofRep σ ↔
        ∃ g : G, repConj g ρ = σ := by
  obtain ⟨S, hS⟩ := Group.FG.out (G := Γ)
  have : Finite (Γ →* G) := Finite.of_injective (fun ρ (x : S) => ρ x) fun ρ σ h =>
    MonoidHom.eq_of_eqOn_dense hS fun x hx => congrFun h ⟨x, hx⟩
  exact ⟨ComplementaryLemmas.FiniteMatrixGroup.ofRep_surjective,
    ComplementaryLemmas.FiniteMatrixGroup.ofRep_eq_ofRep_iff⟩

/-- For a finite group `G` of matrices the scheme smooth locus is the whole character variety: the
representation scheme has only reduced points. -/
theorem schemeSmoothCharacterLocus_of_finite {n k Γ : Type} [Fintype n] [DecidableEq n] [Field k]
    [Group Γ] [Group.FG Γ] {G : Subgroup (GL n k)} [Finite G] :
    schemeSmoothCharacterLocus Γ G = Set.univ :=
  Set.eq_univ_of_forall fun x => (characterVariety_of_finite.1 x).imp fun ρ h =>
    ⟨ComplementaryLemmas.FiniteMatrixGroup.isSchemeSmoothRep ρ, h⟩

/-! ### The infinite cyclic group: `Hom(ℤ, GL₁)` is the torus -/

/-- Over an infinite field every representation `ℤ → GL₁(k)` is scheme smooth: `Hom(ℤ, GL₁)` is
the torus `Spec k[T, T⁻¹]`, a smooth curve. -/
theorem isSchemeSmoothRep_int_glOne {k : Type} [Field k] [Infinite k]
    (G : Subgroup (GL (Fin 1) k)) (hG : G = ⊤) (ρ : Multiplicative ℤ →* G) :
    IsSchemeSmoothRep ρ := by
  subst hG
  have := isRegularRing_representationAlgebra_int k
  have := RingHom.ker_isPrime (repPoint ρ)
  exact IsRegularRing.isRegularLocalRing_localization _

/-- The complex case: every representation `ℤ → GL₁(ℂ)` is scheme smooth. -/
theorem isSchemeSmoothRep_int_glOne_complex (G : Subgroup (GL (Fin 1) ℂ)) (hG : G = ⊤)
    (ρ : Multiplicative ℤ →* G) : IsSchemeSmoothRep ρ :=
  isSchemeSmoothRep_int_glOne G hG ρ

/-- The class of every representation `ℤ → GL₁(k)` lies in the scheme smooth locus. -/
theorem mk_mem_schemeSmoothCharacterLocus_int_glOne {k : Type} [Field k] [Infinite k]
    (G : Subgroup (GL (Fin 1) k)) (hG : G = ⊤) (ρ : Multiplicative ℤ →* G) :
    characterVariety.ofRep ρ ∈ schemeSmoothCharacterLocus (Multiplicative ℤ) G :=
  ⟨ρ, isSchemeSmoothRep_int_glOne G hG ρ, rfl⟩

/-- For `ℤ` and `GL₁(k)` the locus is the set of all classes of representations. -/
theorem schemeSmoothCharacterLocus_int_glOne {k : Type} [Field k] [Infinite k]
    (G : Subgroup (GL (Fin 1) k)) (hG : G = ⊤) :
    schemeSmoothCharacterLocus (Multiplicative ℤ) G = Set.range characterVariety.ofRep :=
  Set.Subset.antisymm (fun _ ⟨ρ, _, h⟩ => ⟨ρ, h⟩)
    (fun _ ⟨ρ, h⟩ => h ▸ mk_mem_schemeSmoothCharacterLocus_int_glOne G hG ρ)

/-- Distinct representations `ℤ → GL₁(k)` have distinct classes, so this locus is a copy of
`Hom(ℤ, GL₁(k)) = kˣ` and not a point. -/
theorem mk_injective_int_glOne {k : Type} [Field k] (G : Subgroup (GL (Fin 1) k)) (hG : G = ⊤) :
    Function.Injective
      (characterVariety.ofRep : (Multiplicative ℤ →* G) → characterVariety (Multiplicative ℤ) G) := by
  subst hG
  exact characterVariety.mk_injective_glOne

/-! ### The group of order two: `Hom(ℤ/2, GL₁)` is `μ₂` -/

/-- In characteristic other than `2`, so over `ℂ`, every representation `ℤ/2 → GL₁(k)` is scheme
smooth:
`μ₂ = Spec k[x]/(x² - 1)` is two reduced points. -/
theorem isSchemeSmoothRep_zmod_two_glOne_of_ringChar_ne_two {k : Type} [Field k]
    (h2 : ringChar k ≠ 2) (G : Subgroup (GL (Fin 1) k)) (hG : G = ⊤)
    (ρ : Multiplicative (ZMod 2) →* G) : IsSchemeSmoothRep ρ := by
  subst hG
  exact isRegularLocalRing_zmod_two_glOne_of_two_ne_zero k (Ring.two_ne_zero h2) ρ

/-- In characteristic `2` the group of order two has a single representation in `GL₁(k)`: the
underlying set of `Hom(ℤ/2, GL₁) = μ₂` is one point. -/
theorem subsingleton_hom_zmod_two_glOne {k : Type} [Field k] [CharP k 2]
    (G : Subgroup (GL (Fin 1) k)) (hG : G = ⊤) :
    Subsingleton (Multiplicative (ZMod 2) →* G) := by
  subst hG
  exact ⟨fun ρ σ => (eq_one_of_zmod_two_glOne k ρ).trans (eq_one_of_zmod_two_glOne k σ).symm⟩

/-- Yet over an infinite field of characteristic `2` that representation is not scheme smooth:
`μ₂ = Spec k[x]/(x - 1)²` is not reduced. Scheme smoothness is a condition on the scheme
`Hom(Γ, G)`, not on its underlying reduced algebraic set. -/
theorem not_isSchemeSmoothRep_zmod_two_glOne {k : Type} [Field k] [CharP k 2] [Infinite k]
    (G : Subgroup (GL (Fin 1) k)) (hG : G = ⊤) (ρ : Multiplicative (ZMod 2) →* G) :
    ¬ IsSchemeSmoothRep ρ := by
  subst hG
  exact not_isRegularLocalRing_zmod_two_glOne k ρ

/-- In characteristic other than `2` the scheme smooth locus of `X_{GL₁}(ℤ/2)` is the set of all
classes. -/
theorem schemeSmoothCharacterLocus_zmod_two_glOne_of_ringChar_ne_two {k : Type} [Field k]
    (h2 : ringChar k ≠ 2) (G : Subgroup (GL (Fin 1) k)) (hG : G = ⊤) :
    schemeSmoothCharacterLocus (Multiplicative (ZMod 2)) G = Set.range characterVariety.ofRep :=
  Set.Subset.antisymm (fun _ ⟨ρ, _, h⟩ => ⟨ρ, h⟩)
    (fun _ ⟨ρ, h⟩ => ⟨ρ, isSchemeSmoothRep_zmod_two_glOne_of_ringChar_ne_two h2 G hG ρ, h⟩)

/-- Over an infinite field of characteristic `2` the scheme smooth locus of `X_{GL₁}(ℤ/2)` is
empty, although the character variety has a point, the class of the trivial representation. -/
theorem schemeSmoothCharacterLocus_zmod_two_glOne {k : Type} [Field k] [CharP k 2] [Infinite k]
    (G : Subgroup (GL (Fin 1) k)) (hG : G = ⊤) :
    schemeSmoothCharacterLocus (Multiplicative (ZMod 2)) G = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨ρ, hρ, _⟩ => not_isSchemeSmoothRep_zmod_two_glOne G hG ρ hρ

/-- An instance: the algebraic closure of `𝔽₂` is an infinite field of characteristic `2`, so
the scheme smooth locus of `X_{GL₁}(ℤ/2)` over it is empty. -/
theorem schemeSmoothCharacterLocus_zmod_two_glOne_algebraicClosure
    (G : Subgroup (GL (Fin 1) (AlgebraicClosure (ZMod 2)))) (hG : G = ⊤) :
    schemeSmoothCharacterLocus (Multiplicative (ZMod 2)) G = ∅ :=
  schemeSmoothCharacterLocus_zmod_two_glOne G hG

/-! ### A class with smooth and singular representatives: the group of order two in `GL₂` -/

/-- Over an infinite field of characteristic `2` the trivial representation of the group of order
two in `GL₂(k)` is not scheme smooth, but its class lies in the scheme smooth locus: it is also
the class of the scheme smooth representation by `[[1, 1], [0, 1]]`. -/
theorem mk_one_mem_schemeSmoothCharacterLocus_zmod_two_glTwo {k : Type} [Field k] [CharP k 2]
    [Infinite k] (G : Subgroup (GL (Fin 2) k)) (hG : G = ⊤) :
    characterVariety.ofRep (1 : Multiplicative (ZMod 2) →* G) ∈
        schemeSmoothCharacterLocus (Multiplicative (ZMod 2)) G ∧
      ¬ IsSchemeSmoothRep (1 : Multiplicative (ZMod 2) →* G) := by
  subst hG
  exact ⟨⟨unipotentInvolutionRep 1, isRegularLocalRing_unipotentInvolutionRep,
    characterVariety.mk_unipotentInvolutionRep_one⟩, not_isRegularLocalRing_one_glTwo⟩

/-- An instance over the algebraic closure of `𝔽₂`. -/
theorem mk_one_mem_schemeSmoothCharacterLocus_zmod_two_glTwo_algebraicClosure
    (G : Subgroup (GL (Fin 2) (AlgebraicClosure (ZMod 2)))) (hG : G = ⊤) :
    characterVariety.ofRep (1 : Multiplicative (ZMod 2) →* G) ∈
        schemeSmoothCharacterLocus (Multiplicative (ZMod 2)) G ∧
      ¬ IsSchemeSmoothRep (1 : Multiplicative (ZMod 2) →* G) :=
  mk_one_mem_schemeSmoothCharacterLocus_zmod_two_glTwo G hG

end SchemeSmoothSanity
