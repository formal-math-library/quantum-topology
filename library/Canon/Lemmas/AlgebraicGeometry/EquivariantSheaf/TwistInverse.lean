/-
Twists undo each other.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.BoundedCoherent

/-!
# Twists undo each other

Twisting by `m'` and then by `m` is the identity when `m + m' = 0`, and a morphism whose twist is
zero is zero.  This moves a twist from one end of a sequence of kernels to the other.

## Main definitions and results

* `AlgebraicGeometry.GradedRingDiagram.twistTwistIso`, `GradedRingDiagram.twistTwistFunctorIso`,
  `GradedRingDiagram.twistZeroIso`
* `AlgebraicGeometry.GradedRingDiagram.eq_zero_of_twist_map_eq_zero`
-/

open CategoryTheory

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P : Type} [Preorder P] {X : GradedRingDiagram P}

/-- Renaming the weights of the two ends does not change an arrow. -/
theorem Site.comp_eqToHom_eq {U V : P} {a a' b b' : ℤ} (ha : a' = a) (hb : b' = b)
    (g : (⟨U, a'⟩ : X.Site) ⟶ ⟨V, b'⟩) (f : (⟨U, a⟩ : X.Site) ⟶ ⟨V, b⟩) (h : g.1 = f.1) :
    g ≫ eqToHom (congrArg (Site.mk V) hb) = eqToHom (congrArg (Site.mk U) ha) ≫ f := by
  subst ha hb
  obtain rfl : g = f := Subtype.ext h
  simp

/-- Lowering the weights by `m` and then by `m'` does nothing if `m + m' = 0`. -/
def Site.shiftWeightShiftWeightIso {m m' : ℤ} (h : m + m' = 0) :
    Site.shiftWeight (X := X) m ⋙ Site.shiftWeight m' ≅ 𝟭 X.Site :=
  NatIso.ofComponents
    (fun A => eqToIso (congrArg (Site.mk A.pos) (show A.wt - m - m' = A.wt by omega)))
    fun {A B} f => Site.comp_eqToHom_eq (show A.wt - m - m' = A.wt by omega)
      (show B.wt - m - m' = B.wt by omega) _ f
        ((Site.shiftWeight_map_coe m' _).trans (Site.shiftWeight_map_coe m f))

/-- Lowering the weights by zero does nothing. -/
def Site.shiftWeightZeroIso : Site.shiftWeight (X := X) 0 ≅ 𝟭 X.Site :=
  NatIso.ofComponents (fun A => eqToIso (congrArg (Site.mk A.pos) (sub_zero A.wt)))
    fun {A B} f => Site.comp_eqToHom_eq (sub_zero A.wt) (sub_zero B.wt) _ f
      (Site.shiftWeight_map_coe 0 f)

/-- **Twisting by `m'` and then by `m` is the identity if `m + m' = 0`.** -/
def twistTwistIso (M : X.Modules) {m m' : ℤ} (h : m + m' = 0) :
    (X.twist m).obj ((X.twist m').obj M) ≅ M :=
  ObjectProperty.isoMk _ ((Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Site.shiftWeightShiftWeightIso h) M.obj ≪≫ Functor.leftUnitor _)

/-- The same as functors. -/
def twistTwistFunctorIso {m m' : ℤ} (h : m + m' = 0) : X.twist m' ⋙ X.twist m ≅ 𝟭 X.Modules :=
  NatIso.ofComponents (fun M => twistTwistIso M h) fun {M N} g => by
    ext A y
    exact (ConcreteCategory.congr_hom
      (g.hom.naturality ((Site.shiftWeightShiftWeightIso h).hom.app A)) y).symm

/-- The twist by zero is the identity. -/
def twistZeroIso (M : X.Modules) : (X.twist 0).obj M ≅ M :=
  ObjectProperty.isoMk _
    (Functor.isoWhiskerRight Site.shiftWeightZeroIso M.obj ≪≫ Functor.leftUnitor _)

/-- A morphism whose twist vanishes vanishes. -/
theorem eq_zero_of_twist_map_eq_zero {M N : X.Modules} (m : ℤ) {g : M ⟶ N}
    (h : (X.twist m).map g = 0) : g = 0 := by
  ext A y
  have key : ∀ (B : X.Site), B = A → (∀ z, g.hom.app B z = 0) → g.hom.app A y = 0 := by
    rintro B rfl hB
    exact hB y
  exact key ⟨A.pos, A.wt + m - m⟩ (congrArg (Site.mk A.pos) (add_sub_cancel_right A.wt m))
    fun z => congr($(h).hom.app ⟨A.pos, A.wt + m⟩ z)

end AlgebraicGeometry.GradedRingDiagram

end
