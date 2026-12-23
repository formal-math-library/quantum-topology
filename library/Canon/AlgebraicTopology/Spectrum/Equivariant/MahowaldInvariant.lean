import Canon.AlgebraicTopology.Spectrum.Equivariant.MahowaldInvariant.Monoid
import Mathlib.Algebra.GradedMonoid
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Shift.Pullback
import Mathlib.CategoryTheory.Shift.ShiftedHom

universe v v' u u'

open CategoryTheory MonoidalCategory

noncomputable section

namespace CategoryTheory

variable {R : Type*} [AddCommGroup R]

section Stems

variable {C : Type u} [Category.{v} C] [HasShift C R]

/-- The `R`-graded endomorphisms `End_τ(X) = [S^τ ∧ X, X] ≅ [X, X⟦-τ⟧]` of an object `X` of a
stable homotopy category with shifts by `R`: `ShiftedHom X X (-τ)`. This is not the homotopy
`π_τ(X) = [S^τ, X]` of `X`; the two agree for `X` the sphere, where `End_τ(S) = π_τ(S)`.
See more: Hopkins–Lin–Shi–Xu, Intersection forms of spin 4-manifolds and the Pin(2)-equivariant
Mahowald invariant, §1.4, unnumbered, opening paragraph.
Catalogue: ht-def-ro-g-graded-equivariant-stable-homotopy-groups. -/
def ShiftedGradedEnd (X : C) (τ : R) : Type v := ShiftedHom X X (-τ)

/-- The classes of one degree can be added if the maps of `C` can. -/
instance ShiftedGradedEnd.addCommGroup [Preadditive C] (X : C) (τ : R) :
    AddCommGroup (ShiftedGradedEnd X τ) := inferInstanceAs (AddCommGroup (X ⟶ X⟦-τ⟧))

/-- If `X` has only one map to its shift, then there is only one class. -/
instance ShiftedGradedEnd.subsingleton (X : C) (τ : R) [h : Subsingleton (X ⟶ X⟦-τ⟧)] :
    Subsingleton (ShiftedGradedEnd X τ) := h

/-- The unit of the graded endomorphisms `End_★(X)`: `𝟙 X` in degree `0` (for `X` the sphere,
the unit of `π_★(S)`).
See more: Hopkins–Lin–Shi–Xu, Intersection forms of spin 4-manifolds and the Pin(2)-equivariant
Mahowald invariant, §1.4, unnumbered, opening paragraph.
Catalogue: ht-def-ro-g-graded-equivariant-stable-homotopy-groups. -/
instance ShiftedGradedEnd.gOne (X : C) : GradedMonoid.GOne (ShiftedGradedEnd (R := R) X) :=
  ⟨ShiftedHom.mk₀ _ neg_zero (𝟙 X)⟩

/-- The product of the graded endomorphisms `End_★(X)`: `x y` is `x` followed by the shift of
`y`, `X → X⟦-a⟧ → X⟦-a-b⟧` (for `X` the sphere, the product of `π_★(S)`).
See more: Hopkins–Lin–Shi–Xu, Intersection forms of spin 4-manifolds and the Pin(2)-equivariant
Mahowald invariant, §1.4, unnumbered, opening paragraph.
Catalogue: ht-def-ro-g-graded-equivariant-stable-homotopy-groups. -/
instance ShiftedGradedEnd.gMul (X : C) : GradedMonoid.GMul (ShiftedGradedEnd (R := R) X) :=
  ⟨fun x y => ShiftedHom.comp x y (by abel)⟩

/-- The graded endomorphisms `End_★(X)` form a graded monoid (for `X` the sphere, `π_★(S)`).
See more: Hopkins–Lin–Shi–Xu, Intersection forms of spin 4-manifolds and the Pin(2)-equivariant
Mahowald invariant, §1.4, unnumbered, opening paragraph.
Catalogue: ht-def-ro-g-graded-equivariant-stable-homotopy-groups. -/
instance ShiftedGradedEnd.gMonoid (X : C) : GradedMonoid.GMonoid (ShiftedGradedEnd (R := R) X) where
  one_mul := by
    rintro ⟨i, f⟩
    have key : ∀ c (_ : c = i) (h : -i + -0 = -c), (⟨c, ShiftedHom.comp
        (ShiftedHom.mk₀ (-0 : R) neg_zero (𝟙 X)) f h⟩ : GradedMonoid (ShiftedGradedEnd X)) =
          ⟨i, f⟩ := by
      rintro c rfl h; exact congrArg (Sigma.mk c) (ShiftedHom.mk₀_id_comp _ _ f)
    exact key _ (zero_add i) _
  mul_one := by
    rintro ⟨i, f⟩
    have key : ∀ c (_ : c = i) (h : -0 + -i = -c), (⟨c, ShiftedHom.comp f
        (ShiftedHom.mk₀ (-0 : R) neg_zero (𝟙 X)) h⟩ : GradedMonoid (ShiftedGradedEnd X)) =
          ⟨i, f⟩ := by
      rintro c rfl h; exact congrArg (Sigma.mk c) (ShiftedHom.comp_mk₀_id f _ _)
    exact key _ (add_zero i) _
  mul_assoc := by
    rintro ⟨a, x⟩ ⟨b, y⟩ ⟨c, z⟩
    have key : ∀ d (_ : a + b + c = d) (h : -(b + c) + -a = -d),
        (⟨a + b + c, ShiftedHom.comp (ShiftedHom.comp x y (neg_add_rev a b).symm) z
          (neg_add_rev (a + b) c).symm⟩ : GradedMonoid (ShiftedGradedEnd X)) =
        ⟨d, ShiftedHom.comp x (ShiftedHom.comp y z (neg_add_rev b c).symm) h⟩ := by
      rintro d rfl h; exact congrArg (Sigma.mk _) (ShiftedHom.comp_assoc x y z _ _ (by abel))
    exact key _ (add_assoc a b c) _

variable (C) in
/-- The `RO(G)`-graded equivariant stable stems `π_τ^G(S⁰) = [S^τ, S⁰]^G`: `ShiftedGradedEnd` of the
sphere `𝟙_ C` of the `G`-equivariant stable homotopy category `C` (shifts by `R = RO(G)`).
See more: Hopkins–Lin–Shi–Xu, Intersection forms of spin 4-manifolds and the Pin(2)-equivariant
Mahowald invariant, §1.4, unnumbered, opening paragraph.
Catalogue: ht-def-ro-g-graded-equivariant-stable-homotopy-groups. -/
abbrev EquivariantStem [MonoidalCategory C] (τ : R) : Type v := ShiftedGradedEnd (𝟙_ C) τ

/-- The `G`-equivariant Mahowald invariant `M_β^G(α) ⊆ π_★^G(S⁰)`, for `α, β ∈ π_★^G(S⁰)` with
`β` non-nilpotent (`β^n ≠ 0` for every `n`, the hypothesis `_hβ`; `Preadditive C` supplies the
zero of each stem, the source's stable category being additive).
See more: Hopkins–Lin–Shi–Xu, Intersection forms of spin 4-manifolds and the Pin(2)-equivariant
Mahowald invariant, Definition 1.25.
Catalogue: ht-def-equivariant-mahowald-invariant. -/
abbrev equivariantMahowaldInvariant [MonoidalCategory C] [Preadditive C]
    (β α : GradedMonoid (EquivariantStem (R := R) C)) (_hβ : ∀ n : ℕ, (β ^ n).2 ≠ 0) :
    Set (GradedMonoid (EquivariantStem (R := R) C)) :=
  Monoid.mahowaldInvariant β α

/-- The smash product of a stable homotopy category `D`; it does not change if `D` is regraded. -/
class SmashProduct (D : Type u') [Category.{v'} D] where
  /-- The monoidal structure. -/
  monoidalCategory : MonoidalCategory D

/-- The smash product of a monoidal category is its tensor product. -/
instance SmashProduct.ofMonoidalCategory {D : Type u'} [Category.{v'} D] [h : MonoidalCategory D] :
    SmashProduct D := ⟨h⟩

variable {D : Type u'} [Category.{v'} D] [HasShift D R] [Preadditive C] [Preadditive D]
  [MonoidalCategory C] [SmashProduct D]

/-- A functor of stable homotopy categories commuting with the shifts by `R`, additive, monoidal
(it preserves smash products), carrying the sphere `X` to the sphere `Y` (`F X ≅ Y`). With
`D = PullbackShift Sp φ`, `φ(V) = dim V^G`, this is the geometric fixed point functor `Φ^G`; the
map it induces on stems is `onStems`.
See more: Hopkins–Lin–Shi–Xu, Intersection forms of spin 4-manifolds and the Pin(2)-equivariant
Mahowald invariant, §1.4, unnumbered (item (2)).
Catalogue: ht-con-geometric-fixed-points-functor. -/
structure SphereFunctor (X : C) (Y : D) where
  /-- The functor `Φ`. -/
  functor : C ⥤ D
  /-- `Φ` commutes with the shifts: `Φ(S^τ ∧ A) ≅ S^τ ∧ Φ(A)`, compatibly with `τ + τ'`. -/
  [commShift : functor.CommShift R]
  /-- `Φ` is additive on morphism groups. -/
  [additive : functor.Additive]
  /-- `Φ` preserves smash products: `Φ(A ∧ B) ≅ Φ(A) ∧ Φ(B)` and `Φ(S⁰) ≅ S⁰`, coherently. -/
  [monoidal : letI := SmashProduct.monoidalCategory (D := D); functor.Monoidal]
  /-- `Φ(S) ≅ S`. -/
  unitIso : functor.obj X ≅ Y

attribute [instance] SphereFunctor.commShift SphereFunctor.additive SphereFunctor.monoidal

/-- The homomorphism `Φ : π_τ(X) → π_τ(Y)`, `x ↦ (Y ≅ Φ X → Φ(X)⟦-τ⟧ ≅ Y⟦-τ⟧)`.
See more: Hopkins–Lin–Shi–Xu, Intersection forms of spin 4-manifolds and the Pin(2)-equivariant
Mahowald invariant, §1.4, unnumbered (item (2)).
Catalogue: ht-con-geometric-fixed-points-functor. -/
def SphereFunctor.onStems {X : C} {Y : D} (F : SphereFunctor (R := R) X Y) {τ : R}
    (x : ShiftedGradedEnd X τ) : ShiftedGradedEnd Y τ :=
  F.unitIso.inv ≫ ShiftedHom.map x F.functor ≫ (shiftFunctor D (-τ)).map F.unitIso.hom

end Stems

/-- The regraded category `PullbackShift D φ` keeps the smash product of `D` (it is `D` with
only the shift changed), so that `Φ^G` into it can be monoidal.
See more: Hopkins–Lin–Shi–Xu, Intersection forms of spin 4-manifolds and the Pin(2)-equivariant
Mahowald invariant, §1.4, unnumbered (item (2)).
Catalogue: ht-con-geometric-fixed-points-functor. -/
instance SmashProduct.pullbackShift {D : Type u'} [Category.{v'} D] {A B : Type*}
    [AddMonoid A] [AddMonoid B] [HasShift D B] [h : MonoidalCategory D] (φ : A →+ B) :
    SmashProduct (PullbackShift D φ) := ⟨h⟩

/-- A stem of `PullbackShift D φ` in degree `τ` as a stem of `D` in degree `φ τ`.
See more: Hopkins–Lin–Shi–Xu, Intersection forms of spin 4-manifolds and the Pin(2)-equivariant
Mahowald invariant, §1.4, unnumbered (item (2)).
Catalogue: ht-con-geometric-fixed-points-functor. -/
def ShiftedGradedEnd.ofPullback {D : Type u'} [Category.{v'} D] [HasShift D ℤ] (φ : R →+ ℤ)
    {X : D}
    {τ : R} (x : ShiftedGradedEnd (C := PullbackShift D φ) X τ) : ShiftedGradedEnd X (φ τ) :=
  x ≫ (pullbackShiftIso D φ (-τ) (-(φ τ)) (map_neg φ τ).symm).hom.app X

end CategoryTheory
