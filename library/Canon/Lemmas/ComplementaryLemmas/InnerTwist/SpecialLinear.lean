import Canon.Lemmas.AlgebraicGroup.SL2
import Canon.Lemmas.ComplementaryLemmas.InnerTwist.ImperfectField
import Canon.RepresentationTheory.Endoscopy.KGroup

/-!
# An inner twist of `SL₂` over an imperfect field

Conjugation by `diag(a, 1)`, for a unit `a` of a separable closure `Ω` of `F`, is an automorphism of
the group scheme `SL₂` over `Ω`.  It differs from its conjugate by an element `τ` of the Galois group by
conjugation by `diag(a / τ a, 1)`.  Over every algebra in which `a / τ a` is a square this is
conjugation by a point of `SL₂`: it is a point of the adjoint group.  Over an imperfect field of
characteristic two it need not be conjugation by an element of `SL(2, Ω)`.

## Main results

* `ComplementaryLemmas.InnerTwist.diagConjIso`: the automorphism of `SL₂` over `Ω`.
* `ComplementaryLemmas.InnerTwist.diagConjIso_twist`: its difference from its Galois conjugates.
* `ComplementaryLemmas.InnerTwist.exists_conj_of_isSquare`: this is conjugation by a point of `SL₂` over an
  algebra in which `a / τ a` becomes a square.
* `ComplementaryLemmas.InnerTwist.exists_twist_not_conj`, `exists_twist_not_conj_ratFunc`: over an imperfect
  field of characteristic two, for instance that of the rational functions in one variable, it need
  not be so over `Ω`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGroup Matrix

namespace ComplementaryLemmas.InnerTwist

variable (F : Type u) [Field F] {Ω : Type u} [Field Ω] [Algebra F Ω]

/-- The image of a unit of `Ω` in an `Ω`-algebra. -/
abbrev unitIn (R : CommAlgCat.{u} Ω) (c : Ωˣ) : Rˣ :=
  Units.map (algebraMap Ω R).toMonoidHom c

/-- Conjugation by `diag(c, 1)`, an automorphism of the group scheme `SL₂` over `Ω`. -/
def diagConjIso (c : Ωˣ) :
    AffineGroupScheme.restrictBase Ω (SL2.functor F) ≅
      AffineGroupScheme.restrictBase Ω (SL2.functor F) :=
  NatIso.ofComponents (fun R => MulEquiv.toGrpIso (diagConj (unitIn R c))) fun {R S} f => by
    apply GrpCat.hom_ext
    ext y : 1
    refine Subtype.ext ?_
    have h (d : Ωˣ) : f.hom (algebraMap Ω R (d : Ω)) = algebraMap Ω S (d : Ω) := f.hom.commutes _
    ext i j
    fin_cases i <;> fin_cases j
    · rfl
    · exact ((map_mul f.hom _ _).trans (congrArg (· * _) (h c))).symm
    · exact ((map_mul f.hom _ _).trans (congrArg (· * _) (h c⁻¹))).symm
    · rfl

/-- If `c` becomes a square in the `Ω`-algebra `R`, then conjugation by `diag(c, 1)` on the points of
`SL₂` over `R` is conjugation by a point of `SL₂`. -/
theorem exists_conj_of_isSquare (c : Ωˣ) (R : CommAlgCat.{u} Ω)
    (h : IsSquare (unitIn R c)) :
    ∃ g : (AffineGroupScheme.restrictBase Ω (SL2.functor F)).obj R,
      ∀ y, ((diagConjIso F c).hom.app R).hom y = g * y * g⁻¹ := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨g, hg⟩ := diagConj_sq s
  refine ⟨g, fun y => Eq.trans ?_ (hg y)⟩
  rw [pow_two, ← hs]
  rfl

/-- The automorphism `diag(a, 1)` composed with the inverse of its conjugate by `τ`, on points over
`Ω`: this is conjugation by `diag(a / τ a, 1)`. -/
theorem diagConjIso_twist (a : Ωˣ) (τ : Ω ≃ₐ[F] Ω)
    (y : (SL2.functor F).obj ((CommAlgCat.restrictScalarsAlgebraMap F Ω).obj (.of Ω Ω))) :
    ((diagConjIso F a).hom.app (.of Ω Ω)).hom (((SL2.functor F).map (galoisEnd Ω τ)).hom
      (((diagConjIso F a).inv.app (.of Ω Ω)).hom
        (((SL2.functor F).map (galoisEnd Ω τ.symm)).hom y))) =
      ((diagConjIso F (a / Units.map τ.toAlgHom.toRingHom.toMonoidHom a)).hom.app (.of Ω Ω)).hom
        y := by
  refine Subtype.ext ?_
  have h (z : Ω) : τ (τ.symm z) = z := τ.apply_symm_apply z
  let w : SpecialLinearGroup (Fin 2) Ω := y
  ext i j
  fin_cases i <;> fin_cases j
  · exact h _
  · change (a : Ω) * τ (((a⁻¹ : Ωˣ) : Ω) * τ.symm (w.1 0 1)) =
      ((a / Units.map τ.toAlgHom.toRingHom.toMonoidHom a : Ωˣ) : Ω) * w.1 0 1
    rw [map_mul, h, ← mul_assoc, Units.val_div_eq_div_val, div_eq_mul_inv, Units.val_inv_eq_inv_val,
      map_inv₀]
    rfl
  · change ((a⁻¹ : Ωˣ) : Ω) * τ (((a⁻¹⁻¹ : Ωˣ) : Ω) * τ.symm (w.1 1 0)) =
      (((a / Units.map τ.toAlgHom.toRingHom.toMonoidHom a)⁻¹ : Ωˣ) : Ω) * w.1 1 0
    rw [map_mul, h, ← mul_assoc, inv_div, Units.val_div_eq_div_val, div_eq_mul_inv, inv_inv,
      mul_comm ((a⁻¹ : Ωˣ) : Ω), Units.val_inv_eq_inv_val]
    rfl
  · exact h _

/-- **An inner twist of `SL₂` which points of `SL₂` do not give.** Let `F` have characteristic two and
let `t ∈ F` be no square and not of the form `x² + x`.  There are a unit `a` of a separable closure
`Ω` and `τ` such that conjugation by `diag(a, 1)` differs from its conjugate by `τ` by an automorphism
of `SL(2, Ω)` that is not conjugation by an element. -/
theorem exists_twist_not_conj [CharP F 2] [IsSepClosed Ω] [Algebra.IsSeparable F Ω] {t : F}
    (ht : ¬ IsSquare t) (ht' : ∀ x : F, x ^ 2 + x ≠ t) :
    ∃ (a : Ωˣ) (τ : Ω ≃ₐ[F] Ω), ¬ ∃ g : (SL2.functor F).obj
        ((CommAlgCat.restrictScalarsAlgebraMap F Ω).obj (.of Ω Ω)), ∀ y,
      ((diagConjIso F a).hom.app (.of Ω Ω)).hom (((SL2.functor F).map (galoisEnd Ω τ)).hom
        (((diagConjIso F a).inv.app (.of Ω Ω)).hom
          (((SL2.functor F).map (galoisEnd Ω τ.symm)).hom y))) = g * y * g⁻¹ := by
  obtain ⟨a, τ, -, h⟩ := exists_div_not_isSquare Ω ht ht'
  refine ⟨a, τ, fun ⟨g, hg⟩ => h ?_⟩
  have := isSquare_of_diagConj_eq_conj (c := a / Units.map τ.toAlgHom.toRingHom.toMonoidHom a)
    (g := g) fun y => ((diagConjIso_twist F a τ y).symm.trans (hg y))
  rwa [Units.val_div_eq_div_val] at this

/-- The example over the rational functions in one variable over a field of characteristic two. -/
theorem exists_twist_not_conj_ratFunc (k : Type u) [Field k] [CharP k 2] [Algebra (RatFunc k) Ω]
    [IsSepClosed Ω] [Algebra.IsSeparable (RatFunc k) Ω] :
    ∃ (a : Ωˣ) (τ : Ω ≃ₐ[RatFunc k] Ω), ¬ ∃ g : (SL2.functor (RatFunc k)).obj
        ((CommAlgCat.restrictScalarsAlgebraMap (RatFunc k) Ω).obj (.of Ω Ω)), ∀ y,
      ((diagConjIso (RatFunc k) a).hom.app (.of Ω Ω)).hom
        (((SL2.functor (RatFunc k)).map (galoisEnd Ω τ)).hom
          (((diagConjIso (RatFunc k) a).inv.app (.of Ω Ω)).hom
            (((SL2.functor (RatFunc k)).map (galoisEnd Ω τ.symm)).hom y))) = g * y * g⁻¹ :=
  have : CharP (RatFunc k) 2 := charP_of_injective_algebraMap (algebraMap k _).injective 2
  exists_twist_not_conj (RatFunc k) (not_isSquare_ratFunc_X k) ratFunc_sq_add_ne_X

end ComplementaryLemmas.InnerTwist
