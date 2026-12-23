import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.LineClass
import Canon.Lemmas.ClassicalLanglands.Picard.Jacobian.Group
import Canon.Lemmas.ClassicalLanglands.Picard.StackSplit.Coproduct

/-!
# The class of a universal bundle

Let `P` represent the degree `d` part of the rigidified Picard functor of `(X, x)` with universal
bundle `U`, and `u` the class of `U` on `X × P`. Then `u` is trivial along `x`, its values separate
the points of `P`, and every class on `X × S` trivial along `x` and of fibre degree `d` is the value
at exactly one `S`-point. If the law of `P` is the tensor product, the value at `1` is trivial.

## Main results

* `AlgebraicGeometry.UniversalClass.along_lift_eq_one`, `injective_along`,
  `existsUnique_along_eq`.
* `AlgebraicGeometry.UniversalClass.along_lift_mul`, `eq_one_iff_along_eq_one`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite
open scoped MonObj

noncomputable section

namespace AlgebraicGeometry.UniversalClass

open Scheme Scheme.LineClass

variable {B : Scheme.{u}} {X : Over B} {x : 𝟙_ (Over B) ⟶ X} {d : ℤ} {P : Over B}
  {U : RigidifiedLineBundle x P}

/-- The class of a rigidified line bundle is trivial along the section. -/
theorem along_lift_eq_one (U : RigidifiedLineBundle x P) {S : Over B} (a : S ⟶ P) :
    along (lift (toUnit S ≫ x) a) (LineClass.mk U.bundle.1 U.bundle.2) = 1 := by
  have h : lift (toUnit S ≫ x) a = a ≫ sectionAlong x P := by
    rw [sectionAlong, comp_lift, Category.comp_id, ← Category.assoc,
      toUnit_unique (a ≫ toUnit P) (toUnit S)]
  have h1 : along (sectionAlong x P) (LineClass.mk U.bundle.1 U.bundle.2) = 1 :=
    mk_eq_mk_iff.2 ⟨U.rigidification⟩
  rw [h, ← along_along, h1, along_one]

variable (r : (picardDegreeFunctor x d).RepresentableBy P)
  (hU : (r.homEquiv (𝟙 P)).1 = Quotient.mk'' U)

include r hU in
/-- The universal bundle has degree `d` on the fibres. -/
theorem hasFibreDegree : HasFibreDegree U.bundle.1 d := by
  obtain ⟨M, hM, hd⟩ := (r.homEquiv (𝟙 P)).2
  obtain ⟨e, -⟩ : M.Isomorphic U :=
    Quotient.exact (s := RigidifiedLineBundle.setoid x P) (hM.symm.trans hU)
  exact hd.of_iso e

include hU in
/-- The point of the functor at an `S`-point is the class of the inverse image of the universal
bundle. -/
theorem homEquiv_val {S : Over B} (a : S ⟶ P) :
    (r.homEquiv a).1 = Quotient.mk'' (U.pullback a) := by
  rw [r.homEquiv_eq a]
  change (rigidifiedPicard x).map a.op (r.homEquiv (𝟙 P)).1 = _
  rw [hU]
  rfl

variable (hS : ∀ (S : Over B) (V : S.left.Opens), Function.Surjective ((snd X S).left.app V))

include r hU hS in
/-- The values of the universal class separate points. -/
theorem injective_along {S : Over B} :
    Function.Injective fun a : S ⟶ P ↦ along (X ◁ a) (LineClass.mk U.bundle.1 U.bundle.2) := by
  intro a b h
  obtain ⟨e⟩ := mk_eq_mk_iff.1 h
  refine r.homEquiv.injective (Subtype.ext ?_)
  rw [homEquiv_val r hU, homEquiv_val r hU, ← classOf_bundle x hS, ← classOf_bundle x hS]
  exact classOf_eq_of_iso x hS e

include r hU hS in
/-- A class trivial along the section and of fibre degree `d` is the value at exactly one
point. -/
theorem existsUnique_along_eq {S : Over B} {L : (X ⊗ S).left.Modules} (hL : L.IsInvertible)
    (hx : along (sectionAlong x S) (LineClass.mk L hL) = 1) (hd : HasFibreDegree L d) :
    ∃! a : S ⟶ P, along (X ◁ a) (LineClass.mk U.bundle.1 U.bundle.2) = LineClass.mk L hL := by
  obtain ⟨ρ⟩ := mk_eq_one_iff.1 hx
  let M : RigidifiedLineBundle x S := ⟨⟨L, hL⟩, ρ⟩
  let a : S ⟶ P := r.homEquiv.symm ⟨Quotient.mk'' M, M, rfl, hd⟩
  have ha : (r.homEquiv a).1 = Quotient.mk'' M :=
    congrArg Subtype.val (r.homEquiv.apply_symm_apply _)
  obtain ⟨e, -⟩ : (U.pullback a).Isomorphic M :=
    Quotient.exact (s := RigidifiedLineBundle.setoid x S) ((homEquiv_val r hU a).symm.trans ha)
  have hae : along (X ◁ a) (LineClass.mk U.bundle.1 U.bundle.2) = LineClass.mk L hL :=
    mk_eq_mk_iff.2 ⟨e⟩
  exact ⟨a, hae, fun b hb ↦ injective_along r hU hS (hb.trans hae.symm)⟩

section Group

variable [GrpObj P] {u : (X ⊗ P).left.LineClass}
  (hmul : ∀ (S : Over B) (a b : S ⟶ P),
    along (X ◁ (a * b)) u = along (X ◁ a) u * along (X ◁ b) u)

include hmul in
/-- If the law is the tensor product of the bundles, values along a point of the curve add. -/
theorem along_lift_mul {S : Over B} (y : S ⟶ X) (a b : S ⟶ P) :
    along (lift y (a * b)) u = along (lift y a) u * along (lift y b) u := by
  have h : ∀ c : S ⟶ P, along (lift y c) u = along (lift y (𝟙 S)) (along (X ◁ c) u) := fun c ↦ by
    rw [along_along, lift_whiskerLeft, Category.id_comp]
  rw [h, h, h, hmul, along_mul]

include hmul in
/-- If the law is the tensor product of the bundles, the value at `1` is trivial. -/
theorem along_one_eq_one (S : Over B) : along (X ◁ (1 : S ⟶ P)) u = 1 :=
  left_eq_mul.1 (Eq.trans (by rw [_root_.one_mul]) (hmul S 1 1))

include hmul in
/-- If the law is the tensor product of the bundles, the value at the neutral point is trivial. -/
theorem along_unit_eq_one : along (X ◁ η[P]) u = 1 := by
  have h : η[P] = (1 : 𝟙_ (Over B) ⟶ P) := by
    rw [Hom.one_def, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
  rw [h]
  exact along_one_eq_one hmul _

end Group

include r hU hS in
/-- If the law is the tensor product of the bundles, a point is `1` exactly when the value there
is trivial. -/
theorem eq_one_iff_along_eq_one [GrpObj P]
    (hmul : ∀ (S : Over B) (a b : S ⟶ P),
      along (X ◁ (a * b)) (LineClass.mk U.bundle.1 U.bundle.2) =
        along (X ◁ a) (LineClass.mk U.bundle.1 U.bundle.2) *
          along (X ◁ b) (LineClass.mk U.bundle.1 U.bundle.2))
    {S : Over B} (a : S ⟶ P) :
    a = 1 ↔ along (X ◁ a) (LineClass.mk U.bundle.1 U.bundle.2) = 1 :=
  ⟨fun h ↦ h ▸ along_one_eq_one hmul S,
    fun h ↦ injective_along r hU hS (h.trans (along_one_eq_one hmul S).symm)⟩

/-- The isomorphisms making the law of `P` the tensor product, read on classes. -/
theorem along_mul_of_nonempty_iso [GrpObj P]
    (h : ∀ (S : Over B) (a b : S ⟶ P),
      Nonempty ((Scheme.Modules.pullback (X ◁ (a * b)).left).obj U.bundle.1 ≅
        Scheme.Modules.tensorObj ((Scheme.Modules.pullback (X ◁ a).left).obj U.bundle.1)
          ((Scheme.Modules.pullback (X ◁ b).left).obj U.bundle.1)))
    (S : Over B) (a b : S ⟶ P) :
    along (X ◁ (a * b)) (LineClass.mk U.bundle.1 U.bundle.2) =
      along (X ◁ a) (LineClass.mk U.bundle.1 U.bundle.2) *
        along (X ◁ b) (LineClass.mk U.bundle.1 U.bundle.2) :=
  mk_eq_mk_iff.2 (h S a b)

end AlgebraicGeometry.UniversalClass
