import Canon.AlgebraicGeometry.Stack.BunG.HiggsHodge
import Canon.Lemmas.ComplementaryLemmas.HiggsForms.Functions
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Etale.Kaehler

/-!
# Schemes with a coordinate

A function `x` on an affine scheme `X` over `S` is a coordinate if the forms on `X` over `S` are the
multiples of `dx`. So it is for the affine line and for its generic point.

## Main definitions

* `ComplementaryLemmas.HiggsForms.dx`: the differential of a function.
* `ComplementaryLemmas.HiggsForms.IsCoordinate`: coordinates.
* `ComplementaryLemmas.HiggsForms.nearFunction`: the function `a + b dx` of pairs of near points.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry TensorProduct

namespace ComplementaryLemmas.HiggsForms

variable {X S : Scheme.{u}} (p : X ⟶ S) (x : Γ(X, ⊤))

/-- The differential `dx` of a function `x`, as a function of the pairs of near points: the
difference of its values. -/
def dx : Γ(Scheme.diagonalNeighbourhood p 1, ⊤) :=
  (Scheme.diagonalNeighbourhood.snd p 1).appTop x - (Scheme.diagonalNeighbourhood.fst p 1).appTop x

/-- The function `x` is a coordinate of `X` over `S`: both `X` and its first neighbourhood in
`X ×_S X` are affine, and the functions on the latter are the sums `a + b dx`. -/
structure IsCoordinate : Prop where
  isAffine : IsAffine X
  isAffine_near : IsAffine (Scheme.diagonalNeighbourhood p 1)
  dx_mul_dx : dx p x * dx p x = 0
  bijective : Function.Bijective fun ab : Γ(X, ⊤) × Γ(X, ⊤) =>
    (Scheme.diagonalNeighbourhood.fst p 1).appTop ab.1 +
      (Scheme.diagonalNeighbourhood.fst p 1).appTop ab.2 * dx p x

/-- If the differential of `x` is a basis of the differentials of an algebra, then `x` is a
coordinate. -/
theorem isCoordinate_of_equiv (R : Type u) {A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    {x : A} (e : Ω[A⁄R] ≃ₗ[A] A) (he : e.symm 1 = KaehlerDifferential.D R A x) :
    IsCoordinate (str R A) ((Scheme.ΓSpecIso (.of A)).inv x) :=
  have h := bijective_functions R A x e he
  ⟨inferInstance, h.1, h.2.1, h.2.2⟩

/-- The coordinate of the affine line. -/
theorem isCoordinate_line (k : Type u) [CommRing k] :
    IsCoordinate (line k) ((Scheme.ΓSpecIso (.of (Polynomial k))).inv Polynomial.X) :=
  isCoordinate_of_equiv k (KaehlerDifferential.polynomialEquiv k)
    ((KaehlerDifferential.polynomialEquiv_symm k 1).trans (one_smul _ _))

/-- The coordinate of the generic point of the affine line. -/
theorem isCoordinate_ratFunc (k : Type u) [Field k] :
    IsCoordinate (str k (RatFunc k)) ((Scheme.ΓSpecIso (.of (RatFunc k))).inv RatFunc.X) := by
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := RatFunc k) (nonZeroDivisors (Polynomial k))
  refine isCoordinate_of_equiv k ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k
    (Polynomial k) (RatFunc k)).symm ≪≫ₗ (TensorProduct.AlgebraTensorModule.congr
      (LinearEquiv.refl (RatFunc k) (RatFunc k)) (KaehlerDifferential.polynomialEquiv k)) ≪≫ₗ
      TensorProduct.AlgebraTensorModule.rid _ _ _) ((LinearEquiv.symm_apply_eq _).2 ?_)
  rw [← RatFunc.algebraMap_X, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    TensorProduct.AlgebraTensorModule.congr_tmul, KaehlerDifferential.polynomialEquiv_D]
  simp

section Near

variable {p x} {T : Over X}

variable (p x) in
/-- The function `a + b dx` on the near points over `T`. -/
def nearFunction (a b : Γ(T.left, ⊤)) : Γ((T ⊗ nearPoints p).left, ⊤) :=
  (fst T (nearPoints p)).left.appTop a +
    (fst T (nearPoints p)).left.appTop b * (snd T (nearPoints p)).left.appTop (dx p x)

/-- For a coordinate `x`, every function on the near points is `a + b dx` for unique `a` and `b`. -/
theorem IsCoordinate.bijective_nearFunction (hx : IsCoordinate p x) (T : Over X) :
    Function.Bijective fun ab : Γ(T.left, ⊤) × Γ(T.left, ⊤) => nearFunction p x ab.1 ab.2 :=
  have := hx.isAffine
  have : IsAffine (nearPoints p).left := hx.isAffine_near
  bijective_pullback_functions (IsPullback.of_hasPullback T.hom (nearPoints p).hom) (dx p x)
    hx.bijective

theorem IsCoordinate.snd_dx_mul_self (hx : IsCoordinate p x) :
    (snd T (nearPoints p)).left.appTop (dx p x) * (snd T (nearPoints p)).left.appTop (dx p x) =
      0 := by
  rw [← map_mul, hx.dx_mul_dx, map_zero]

theorem appTop_lift_fst {T' : Over X} (g : T' ⟶ T) (e : T' ⟶ nearPoints p) (a : Γ(T.left, ⊤)) :
    (lift g e).left.appTop ((fst T (nearPoints p)).left.appTop a) = g.left.appTop a := by
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, ← Over.comp_left, lift_fst]

theorem appTop_lift_nearFunction {T' : Over X} (g : T' ⟶ T) (e : T' ⟶ nearPoints p)
    (a b : Γ(T.left, ⊤)) : (lift g e).left.appTop (nearFunction p x a b) =
      g.left.appTop a + g.left.appTop b * e.left.appTop (dx p x) := by
  have h : (lift g e).left.appTop ((snd T (nearPoints p)).left.appTop (dx p x)) =
      e.left.appTop (dx p x) := by
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, ← Over.comp_left, lift_snd]
  rw [nearFunction, map_add, map_mul, appTop_lift_fst, appTop_lift_fst, h]

/-- The differential of a function vanishes at the pairs `(x, x)`. -/
theorem appTop_dx_eq_zero (e : T ⟶ nearPoints p)
    (he : e.left ≫ Scheme.diagonalNeighbourhood.snd p 1 = T.hom) : e.left.appTop (dx p x) = 0 := by
  rw [dx, map_sub, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
    ← Scheme.Hom.comp_appTop, he, show e.left ≫ Scheme.diagonalNeighbourhood.fst p 1 = T.hom
      from Over.w e, sub_self]

variable (p T) in
/-- The pairs `(x, x)` are near points. -/
theorem exists_diagonalPoint [IsSeparated p] :
    ∃ e : T ⟶ nearPoints p, e.left ≫ Scheme.diagonalNeighbourhood.snd p 1 = T.hom := by
  have h {f : X ⟶ X} (hf : f = 𝟙 X) : T.hom ≫ f = T.hom := by rw [hf, Category.comp_id]
  exact ⟨Over.homMk (T.hom ≫ Scheme.diagonalNeighbourhood.diag p 1) ((Category.assoc _ _ _).trans
    (h (Scheme.diagonalNeighbourhood.diag_fst p 1))), (Category.assoc _ _ _).trans
    (h (Scheme.diagonalNeighbourhood.diag_snd p 1))⟩

/-- The scaling by `l` multiplies differentials by `l`. -/
theorem appTop_dx_of_isScaling {l : Γ(T.left, ⊤)} {m : T ⊗ nearPoints p ⟶ nearPoints p}
    (hm : IsScaling p l m) : m.left.appTop (dx p x) = (fst T (nearPoints p)).left.appTop l *
      (snd T (nearPoints p)).left.appTop (dx p x) := by
  have hdx (e : T ⊗ nearPoints p ⟶ nearPoints p) : e.left.appTop (dx p x) =
      (e.left ≫ Scheme.diagonalNeighbourhood.snd p 1).appTop x -
        (T ⊗ nearPoints p).hom.appTop x := by
    rw [← Over.w e, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, dx, map_sub]
    rfl
  have hle {Y Z : Scheme.{u}} (f : Y ⟶ Z) (h : ⊤ ≤ f ⁻¹ᵁ ⊤) : f.appLE ⊤ ⊤ h = f.appTop :=
    f.appLE_eq_app
  have h1 := hm ⊤ ⊤ le_top le_top le_top x
  rwa [hle (m.left ≫ _) le_top, hle (T ⊗ nearPoints p).hom le_top,
    hle ((snd T (nearPoints p)).left ≫ _) le_top,
    hle (fst T (nearPoints p)).left le_top, ← hdx, ← hdx] at h1

end Near

end ComplementaryLemmas.HiggsForms
