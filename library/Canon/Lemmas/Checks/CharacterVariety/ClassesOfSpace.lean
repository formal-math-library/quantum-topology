/-
Conjugacy classes of homomorphisms from the fundamental group of a space.
-/
import Canon.AlgebraicGeometry.CharacterVariety.OutAction
import Canon.Lemmas.SingularHomology.HurewiczCovering

/-!
# Conjugacy classes of representations of the fundamental group

Goldman starts from two remarks on the set `Hom(π, G)/G` for the fundamental group `π` of a space
`S`.  It is attached to `S` in a canonical way, although the fundamental group needs a base point;
and for a commutative group `G` it is the first cohomology group of `S` with coefficients in `G`.
This file proves both for `CharacterVariety.HomConj` and path-connected spaces, the cohomology group
being read as the group of the homomorphisms from the first homology group of `S` to `G`.

## Main results

* `Checks.Characters.readAlong_eq`: the bijection between the classes at two base points that a
  path gives does not depend on the path.
* `Checks.Characters.bijective_mk_periodHom`: for a commutative group every class comes from exactly
  one cohomology class.
-/

open CategoryTheory CharacterVariety

noncomputable section

namespace Checks.Characters

universe u

variable {S : Type u} [TopologicalSpace S]

section BasePoint

variable {G : Type*} [Group G] {x y : S}

/-- The bijection between the classes of homomorphisms at two base points that a path gives. -/
def readAlong (γ : Path x y) :
    HomConj (FundamentalGroup S y) G ≃ HomConj (FundamentalGroup S x) G where
  toFun := Quotient.map
    (fun φ => φ.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).toMonoidHom)
    fun _ _ ⟨g, h⟩ => ⟨g, by rw [h]; rfl⟩
  invFun := Quotient.map
    (fun φ => φ.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm.toMonoidHom)
    fun _ _ ⟨g, h⟩ => ⟨g, by rw [h]; rfl⟩
  left_inv c := Quotient.inductionOn c fun φ => congrArg HomConj.mk (MonoidHom.ext fun p =>
    congrArg φ ((FundamentalGroup.fundamentalGroupMulEquivOfPath γ).apply_symm_apply p))
  right_inv c := Quotient.inductionOn c fun φ => congrArg HomConj.mk (MonoidHom.ext fun p =>
    congrArg φ ((FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm_apply_apply p))

/-- The changes of base point along two paths differ by an inner automorphism. -/
theorem exists_conj_eq (γ δ : Path x y) :
    ∃ c : FundamentalGroup S y, ∀ p : FundamentalGroup S x,
      FundamentalGroup.fundamentalGroupMulEquivOfPath δ p =
        c * FundamentalGroup.fundamentalGroupMulEquivOfPath γ p * c⁻¹ := by
  let i := (Groupoid.isoEquivHom (FundamentalGroupoid.mk x) (FundamentalGroupoid.mk y)).symm ⟦γ⟧
  let j := (Groupoid.isoEquivHom (FundamentalGroupoid.mk x) (FundamentalGroupoid.mk y)).symm ⟦δ⟧
  refine ⟨i.inv ≫ j.hom, fun p => ?_⟩
  rw [eq_mul_inv_iff_mul_eq]
  change (i.inv ≫ j.hom) ≫ j.inv ≫ p ≫ j.hom = (i.inv ≫ p ≫ i.hom) ≫ i.inv ≫ j.hom
  simp

/-- **The set of classes is attached to the space**: the bijection between the classes at two base
points does not depend on the path that joins them. -/
theorem readAlong_eq (γ δ : Path x y) :
    (readAlong γ : HomConj (FundamentalGroup S y) G ≃ HomConj (FundamentalGroup S x) G) =
      readAlong δ := by
  obtain ⟨c, hc⟩ := exists_conj_eq γ δ
  refine Equiv.ext fun a => Quotient.inductionOn a fun φ => Quotient.sound ⟨φ c, ?_⟩
  refine MonoidHom.ext fun p => ?_
  change φ (FundamentalGroup.fundamentalGroupMulEquivOfPath δ p) =
    φ c * φ (FundamentalGroup.fundamentalGroupMulEquivOfPath γ p) * (φ c)⁻¹
  rw [hc, map_mul, map_mul, map_inv]

end BasePoint

/-! ### Commutative groups -/

variable {B₀ : ModuleCat.{u} ℤ} (ψ : B₀ ≃ₗ[ℤ] ℤ) {A : Type*} [CommGroup A]

/-- The homomorphism from the fundamental group given by the periods of a cohomology class: a loop
goes to the value of the class on the homology class of the loop. -/
def periodHom (x : S) (h : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    B₀).obj (TopCat.of S) →+ Additive A) : FundamentalGroup S x →* A :=
  MonoidHom.toAdditive.symm (h.comp (Hurewicz.loopClass ψ x))

/-- **Commutative groups**: for a path-connected space and a commutative group `A`, every class of
homomorphisms from the fundamental group to `A` is given by the periods of exactly one homomorphism
from the first homology group to `A`, that is, of one class in `H¹(S; A)`. -/
theorem bijective_mk_periodHom [PathConnectedSpace S] (x : S) :
    Function.Bijective fun h => HomConj.mk (periodHom ψ (A := A) x h) := by
  refine ⟨fun h h' hh => ?_, fun c => Quotient.inductionOn c fun φ => ?_⟩
  · obtain ⟨a, ha⟩ := Quotient.exact hh
    refine AddMonoidHom.ext fun z => ?_
    obtain ⟨p, rfl⟩ := Hurewicz.loopClass_surjective ψ x z
    have hp : periodHom ψ x h' p.toMul = a * periodHom ψ x h p.toMul * a⁻¹ :=
      DFunLike.congr_fun ha p.toMul
    rw [mul_comm a, mul_inv_cancel_right] at hp
    exact hp.symm
  · refine ⟨(MonoidHom.toAdditive (Abelianization.lift φ)).comp
      (Hurewicz.hurewiczAddEquiv ψ x).symm.toAddMonoidHom, congrArg HomConj.mk ?_⟩
    refine MonoidHom.ext fun p => ?_
    change (MonoidHom.toAdditive (Abelianization.lift φ) ((Hurewicz.hurewiczAddEquiv ψ x).symm
      (Hurewicz.loopClass ψ x (Additive.ofMul p)))).toMul = φ p
    rw [← Hurewicz.hurewiczAddEquiv_apply, AddEquiv.symm_apply_apply]
    exact Abelianization.lift_apply_of φ p

end Checks.Characters

end
