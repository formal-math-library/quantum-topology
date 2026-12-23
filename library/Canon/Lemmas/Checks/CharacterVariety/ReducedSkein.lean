/-
Skein algebras of finite and of commutative groups have no nilpotent elements.
-/
import Canon.Lemmas.Algebra.ComplexCharacter
import Canon.Lemmas.CharacterVariety.GroupSkeinCharacters
import Canon.Lemmas.CharacterVariety.SkeinAbelian
import Canon.Lemmas.CharacterVariety.SkeinCharRingInjective
import Mathlib.RepresentationTheory.Maschke

/-!
# Groups whose skein algebra is the coordinate ring of the set of characters

Przytycki and Sikora (Theorem 7.3) list groups `G` whose skein algebra over `ℂ` has no nilpotent
elements, so that it is the coordinate ring of the set of characters, the class `[g]` being the
trace function of `g`.  This file proves it for the first two classes of groups of their list, the
finite groups and the finitely generated commutative ones.

## Main results

* `Checks.Characters.isReduced_groupSkeinAlgebra_of_finite`: the skein algebra of a finite group
  over a field of characteristic zero is reduced.
* `Checks.Characters.isReduced_groupSkeinAlgebra_of_comm`: the complex skein algebra of a
  commutative group is reduced.
* `Checks.Characters.exists_algEquiv_characterCoordinateRing_of_finite` and
  `Checks.Characters.exists_algEquiv_characterCoordinateRing_of_comm`: the isomorphisms with the
  coordinate ring of the set of characters.
-/

open CharacterVariety

noncomputable section

namespace Checks.Characters

/-! ### Finite groups -/

/-- A central element of square zero of a semisimple ring is zero. -/
theorem eq_zero_of_mul_self_eq_zero {B : Type*} [Ring B] [IsSemisimpleRing B] {z : B}
    (hz : ∀ b, b * z = z * b) (h : z * z = 0) : z = 0 := by
  obtain ⟨q, hq⟩ := exists_isCompl (Ideal.span {z})
  have h1 : (1 : B) ∈ Ideal.span {z} ⊔ q := hq.sup_eq_top ▸ Submodule.mem_top
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 h1
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hu
  have h2 : z * v ∈ Ideal.span {z} ⊓ q :=
    ⟨Ideal.mem_span_singleton'.2 ⟨v, hz v⟩, q.mul_mem_left z hv⟩
  rw [hq.inf_eq_bot, Submodule.mem_bot] at h2
  calc z = z * (b * z + v) := by rw [huv, mul_one]
    _ = 0 := by rw [mul_add, h2, add_zero, ← mul_assoc, ← hz, mul_assoc, h, mul_zero]

section Finite

variable (k G : Type*) [Field k] [Group G]

/-- The homomorphism from the group algebra to the matrices over the universal representation ring
that sends every group element to its universal matrix. -/
def univMatrixHom : MonoidAlgebra k G →ₐ[k] Matrix (Fin 2) (Fin 2) (RepRing k G) :=
  MonoidAlgebra.lift k _ G
    { toFun := RepRing.univMatrix k G
      map_one' := RepRing.univMatrix_one k G
      map_mul' := RepRing.univMatrix_mul k G }

/-- The homomorphism `univMatrixHom` sends a group element to its universal matrix. -/
theorem univMatrixHom_of (g : G) :
    univMatrixHom k G (MonoidAlgebra.of k G g) = RepRing.univMatrix k G g := by
  simp [univMatrixHom]

/-- The sum of the universal matrices of an element and of its inverse is the scalar matrix of the
trace. -/
theorem univMatrix_add_univMatrix_inv (g : G) :
    RepRing.univMatrix k G g + RepRing.univMatrix k G g⁻¹ =
      algebraMap (RepRing k G) _ (RepRing.univMatrix k G g).trace := by
  have h : RepRing.univMatrix k G g⁻¹ = (RepRing.univMatrix k G g).adjugate :=
    congrArg Subtype.val (map_inv (RepRing.univRep k G) g)
  rw [h, Matrix.add_adjugate_fin_two, Algebra.algebraMap_eq_smul_one]

variable [CharZero k]

/-- The scalar matrices with entries in the universal character ring come from the group
algebra. -/
theorem algebraMap_mem_range (x : CharRing k G) :
    algebraMap (RepRing k G) (Matrix (Fin 2) (Fin 2) (RepRing k G)) x ∈
      (univMatrixHom k G).range := by
  have h : (⊤ : Subalgebra k (CharRing k G)) ≤ (univMatrixHom k G).range.comap
      ((IsScalarTower.toAlgHom k (RepRing k G) _).comp (CharRing k G).val) := by
    rw [← CharRing.adjoin_range_tr k G, Algebra.adjoin_le_iff]
    rintro _ ⟨g, rfl⟩
    change algebraMap (RepRing k G) _ (RepRing.univMatrix k G g).trace ∈ (univMatrixHom k G).range
    rw [← univMatrix_add_univMatrix_inv]
    exact add_mem ⟨_, univMatrixHom_of k G g⟩ ⟨_, univMatrixHom_of k G g⁻¹⟩
  exact h (Algebra.mem_top (x := x))

/-- **Przytycki–Sikora, Theorem 7.3(1)**: the skein algebra of a finite group over a field of
characteristic zero has no nilpotent elements. -/
theorem isReduced_groupSkeinAlgebra_of_finite [Finite G] : IsReduced (GroupSkeinAlgebra k G) := by
  have : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩
  have : IsSemisimpleRing (univMatrixHom k G).range :=
    (univMatrixHom k G).rangeRestrict.toRingHom.isSemisimpleRing_of_surjective
      (univMatrixHom k G).rangeRestrict_surjective
  have : IsReduced (CharRing k G) := by
    refine (isReduced_iff_pow_one_lt 2 one_lt_two).2 fun x hx => ?_
    have hz := @eq_zero_of_mul_self_eq_zero (univMatrixHom k G).range _ _
      ⟨_, algebraMap_mem_range k G x⟩ (fun b => Subtype.ext (Algebra.commutes _ _).symm)
      (Subtype.ext (by
        change algebraMap (RepRing k G) (Matrix (Fin 2) (Fin 2) (RepRing k G)) x *
          algebraMap (RepRing k G) _ x = 0
        rw [← map_mul, ← pow_two, ← Subalgebra.coe_pow, hx, ZeroMemClass.coe_zero, map_zero]))
    exact Subtype.ext (congrFun (congrFun (congrArg Subtype.val hz) 0) 0)
  exact isReduced_of_injective (GroupSkeinAlgebra.equivCharRing k G)
    (GroupSkeinAlgebra.equivCharRing k G).injective

end Finite

/-! ### Commutative groups -/

/-- The complex group algebra of a commutative group has no nilpotent elements: the homomorphisms
to `ℂ` given by the characters of the group separate its elements. -/
theorem isReduced_monoidAlgebra (Γ : Type*) [CommGroup Γ] : IsReduced (MonoidAlgebra ℂ Γ) := by
  let ev : Γ → (Γ →* ℂˣ) →* ℂ := fun g =>
    (Units.coeHom ℂ).comp (MonoidHom.eval g)
  have hev : Function.Injective ev := fun g h hgh => by
    by_contra hne
    obtain ⟨χ, hχ⟩ := CommGroup.exists_character_apply_ne_one (a := g * h⁻¹)
      (fun h1 => hne (mul_inv_eq_one.1 h1))
    refine hχ ?_
    rw [map_mul, map_inv, mul_inv_eq_one]
    exact Units.ext (DFunLike.congr_fun hgh χ)
  have hli := linearIndependent_iff.1 ((linearIndependent_monoidHom (Γ →* ℂˣ) ℂ).comp ev hev)
  refine ⟨fun x hx => MonoidAlgebra.coeff_injective (hli x.coeff (funext fun χ => ?_))⟩
  have h := (hx.map (MonoidAlgebra.lift ℂ ℂ Γ ((Units.coeHom ℂ).comp χ))).eq_zero
  rw [MonoidAlgebra.lift_apply] at h
  rw [Finsupp.linearCombination_apply, Finsupp.sum_apply']
  exact h

/-- **Przytycki–Sikora, Theorem 7.3(2)**: the complex skein algebra of a commutative group has no
nilpotent elements. -/
theorem isReduced_groupSkeinAlgebra_of_comm (Γ : Type*) [CommGroup Γ] :
    IsReduced (GroupSkeinAlgebra ℂ Γ) :=
  have := isReduced_monoidAlgebra Γ
  have : Invertible (2 : ℂ) := invertibleOfNonzero two_ne_zero
  isReduced_of_injective (GroupSkeinAlgebra.traceHom (R := ℂ) (GroupSkeinAlgebra.diagRep ℂ Γ))
    GroupSkeinAlgebra.traceHom_diagRep_injective

/-! ### The coordinate ring of the set of characters -/

/-- If the complex skein algebra of a finitely generated group has no nilpotent elements, it is the
coordinate ring of the set of characters: the class of `g` is the trace function of `g`. -/
theorem exists_algEquiv_characterCoordinateRing (G : Type*) [Group G] [Group.FG G]
    [IsReduced (GroupSkeinAlgebra ℂ G)] :
    ∃ e : GroupSkeinAlgebra ℂ G ≃ₐ[ℂ] characterCoordinateRing G,
      ∀ g : G, (e (GroupSkeinAlgebra.of ℂ g) : characterSet G → ℂ) = traceFunction g := by
  obtain ⟨e, he⟩ := exists_algEquiv_groupSkeinAlgebra_quotient_nilradical (G := G)
  have hbot : nilradical (GroupSkeinAlgebra ℂ G) = ⊥ := nilradical_eq_zero _
  refine ⟨(AlgEquiv.ofBijective (Ideal.Quotient.mkₐ ℂ (nilradical (GroupSkeinAlgebra ℂ G)))
    ⟨?_, Ideal.Quotient.mkₐ_surjective ℂ _⟩).trans e, he⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h := Ideal.Quotient.eq_zero_iff_mem.1 hx
  rwa [hbot, Ideal.mem_bot] at h

/-- The complex skein algebra of a finite group is the coordinate ring of its set of
characters. -/
theorem exists_algEquiv_characterCoordinateRing_of_finite (G : Type*) [Group G] [Finite G] :
    ∃ e : GroupSkeinAlgebra ℂ G ≃ₐ[ℂ] characterCoordinateRing G,
      ∀ g : G, (e (GroupSkeinAlgebra.of ℂ g) : characterSet G → ℂ) = traceFunction g :=
  have := isReduced_groupSkeinAlgebra_of_finite ℂ G
  exists_algEquiv_characterCoordinateRing G

/-- The complex skein algebra of a finitely generated commutative group is the coordinate ring of
its set of characters. -/
theorem exists_algEquiv_characterCoordinateRing_of_comm (Γ : Type*) [CommGroup Γ] [Group.FG Γ] :
    ∃ e : GroupSkeinAlgebra ℂ Γ ≃ₐ[ℂ] characterCoordinateRing Γ,
      ∀ g : Γ, (e (GroupSkeinAlgebra.of ℂ g) : characterSet Γ → ℂ) = traceFunction g :=
  have := isReduced_groupSkeinAlgebra_of_comm Γ
  exists_algEquiv_characterCoordinateRing Γ

end Checks.Characters

end
