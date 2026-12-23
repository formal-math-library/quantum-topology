import Canon.AlgebraicGeometry.Perverse.SixFunctor
import Canon.Lemmas.ComplementaryLemmas.FourFunctors.VectorSpaces
import Mathlib.CategoryTheory.Limits.Preorder

/-!
# The formalism of four functors of one map

Let `L ⊣ R` be adjoint triangulated endofunctors of a triangulated category `T`. They give a
formalism of four functors on two spaces `false` and `true` with one map `f : false ⟶ true`: the
sheaves on both spaces are the objects of `T`, and `f^* = f_* = 𝟭`, `f_! = L`, `f^! = R`. The
point is `true`, so the constant sheaf of `false` is the unit and its dualizing complex is `R` of
the unit. For `T` the vector spaces and `L = R = 0` the two differ.
-/

open CategoryTheory Limits Pretriangulated Triangulated

noncomputable section

namespace ComplementaryLemmas.Arrow

universe v u

variable {T : Type u} [Category.{v} T] (L : T ⥤ T)

/-- The functor attached to `X ≤ Y` in `Bool`: `L` for `false ⟶ true`, the identity otherwise. -/
def along : Bool → Bool → (T ⥤ T)
  | false, true => L
  | false, false => 𝟭 T
  | true, true => 𝟭 T
  | true, false => 𝟭 T

/-- `along L X X` is the identity. -/
def alongId : ∀ X, along L X X ≅ 𝟭 T
  | false => Iso.refl _
  | true => Iso.refl _

/-- Transitivity of `along L` on `X ≤ Y ≤ Z`. -/
def alongComp : ∀ X Y Z : Bool, X ≤ Y → Y ≤ Z → (along L X Z ≅ along L Y Z ⋙ along L X Y)
  | false, false, false, _, _ => (Functor.leftUnitor _).symm
  | false, false, true, _, _ => (Functor.rightUnitor _).symm
  | false, true, true, _, _ => (Functor.leftUnitor _).symm
  | true, true, true, _, _ => (Functor.leftUnitor _).symm
  | false, true, false, _, h => absurd h (by decide)
  | true, false, _, h, _ => absurd h (by decide)
  | true, true, false, _, h => absurd h (by decide)

/-- `alongComp` is associative. -/
theorem alongComp_assoc {X Y Z W : Bool} (hf : X ≤ Y) (hg : Y ≤ Z) (hh : Z ≤ W) :
    (alongComp L X Z W (hf.trans hg) hh).hom ≫
      Functor.whiskerLeft (along L Z W) (alongComp L X Y Z hf hg).hom ≫
        (Functor.associator _ _ _).inv ≫
          Functor.whiskerRight (alongComp L Y Z W hg hh).inv (along L X Y) ≫
            (alongComp L X Y W hf (hg.trans hh)).inv = 𝟙 _ := by
  cases X <;> cases Y <;> cases Z <;> cases W <;>
    first
    | exact absurd hf (by decide) | exact absurd hg (by decide) | exact absurd hh (by decide)
    | (ext K; simp [along, alongComp])

/-- The left unit law of `alongComp`. -/
theorem alongComp_id_left {X Y : Bool} (hf : X ≤ Y) :
    (alongComp L X X Y le_rfl hf).hom ≫ Functor.whiskerLeft (along L X Y) (alongId L X).hom ≫
      (Functor.rightUnitor _).hom = 𝟙 _ := by
  cases X <;> cases Y <;>
    first | exact absurd hf (by decide) | (ext K; simp [along, alongComp, alongId])

/-- The right unit law of `alongComp`. -/
theorem alongComp_id_right {X Y : Bool} (hf : X ≤ Y) :
    (alongComp L X Y Y hf le_rfl).hom ≫ Functor.whiskerRight (alongId L Y).hom (along L X Y) ≫
      (Functor.leftUnitor _).hom = 𝟙 _ := by
  cases X <;> cases Y <;>
    first | exact absurd hf (by decide) | (ext K; simp [along, alongComp, alongId])

variable {L} {R : T ⥤ T}

/-- `along L ⊣ along R`. -/
def alongAdj (adj : L ⊣ R) : ∀ X Y, along L X Y ⊣ along R X Y
  | false, true => adj
  | false, false => Adjunction.id
  | true, true => Adjunction.id
  | true, false => Adjunction.id

variable [Preadditive T] [HasZeroObject T] [HasShift T ℤ]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]

variable (L) in
/-- `along L` commutes with the shift. -/
@[instance_reducible]
def alongCommShift [L.CommShift ℤ] : ∀ X Y, (along L X Y).CommShift ℤ
  | false, true => inferInstanceAs (L.CommShift ℤ)
  | false, false => inferInstanceAs ((𝟭 T).CommShift ℤ)
  | true, true => inferInstanceAs ((𝟭 T).CommShift ℤ)
  | true, false => inferInstanceAs ((𝟭 T).CommShift ℤ)

variable (L) in
/-- `along L` is triangulated. -/
theorem alongIsTriangulated [L.CommShift ℤ] [L.IsTriangulated] :
    ∀ X Y, letI := alongCommShift L X Y; (along L X Y).IsTriangulated
  | false, true => inferInstanceAs L.IsTriangulated
  | false, false => inferInstanceAs (𝟭 T).IsTriangulated
  | true, true => inferInstanceAs (𝟭 T).IsTriangulated
  | true, false => inferInstanceAs (𝟭 T).IsTriangulated

/-- The map `f_! → f_*` that forgets supports: zero along the arrow. -/
def alongForget : ∀ X Y, along L X Y ⟶ 𝟭 T
  | false, true => 0
  | false, false => 𝟙 _
  | true, true => 𝟙 _
  | true, false => 𝟙 _

/-- The formalism of four functors with one map, `f_! = L` and `f^! = R`. -/
def formalism [L.CommShift ℤ] [R.CommShift ℤ] [L.IsTriangulated] [R.IsTriangulated]
    (adj : L ⊣ R) : FourFunctorFormalism Bool (fun _ => T) where
  pushforward _ := 𝟭 T
  pushforwardProper {X Y} _ := along L X Y
  pullback _ := 𝟭 T
  pullbackShriek {X Y} _ := along R X Y
  commShift_pushforwardProper {X Y} _ := alongCommShift L X Y
  commShift_pullbackShriek {X Y} _ := alongCommShift R X Y
  isTriangulated_pushforwardProper {X Y} _ := alongIsTriangulated L X Y
  isTriangulated_pullbackShriek {X Y} _ := alongIsTriangulated R X Y
  adjPullback _ := Adjunction.id
  adjShriek {X Y} _ := alongAdj adj X Y
  pullbackId _ := Iso.refl _
  pullbackComp _ _ := (Functor.leftUnitor _).symm
  pullbackShriekId := alongId R
  pullbackShriekComp {X Y Z} f g := alongComp R X Y Z (leOfHom f) (leOfHom g)
  pullbackShriek_assoc f g h :=
    (alongComp_assoc R (leOfHom f) (leOfHom g) (leOfHom h)).trans (eqToHom_refl _ _).symm
  pullbackShriek_id_comp f := (alongComp_id_left R (leOfHom f)).trans (eqToHom_refl _ _).symm
  pullbackShriek_comp_id f := (alongComp_id_right R (leOfHom f)).trans (eqToHom_refl _ _).symm
  forgetSupports {X Y} _ := alongForget X Y
  forgetSupports_id X := by
    cases X <;>
    · ext K
      rw [NatTrans.comp_app, conjugateIsoEquiv_symm_apply_hom, conjugateIsoEquiv_apply_inv,
        conjugateEquiv_symm_apply_app, conjugateEquiv_apply_app]
      simp [along, alongForget, alongId, alongAdj]
  forgetSupports_comp {X Y Z} f g := by
    have hf := leOfHom f; have hg := leOfHom g
    cases X <;> cases Y <;> cases Z <;>
      first
      | exact absurd hf (by decide) | exact absurd hg (by decide)
      | (ext K
         rw [NatTrans.comp_app, NatTrans.comp_app, conjugateIsoEquiv_symm_apply_hom,
           conjugateIsoEquiv_apply_inv, conjugateEquiv_symm_apply_app, conjugateEquiv_apply_app]
         simp [along, alongForget, alongComp, alongAdj]
         first | done | exact zero_comp.symm | exact comp_zero.symm)

end ComplementaryLemmas.Arrow
