/-
Double cosets of group functors on algebras, and central extensions by vector functors.
-/
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Algebras
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Linear
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-!
# Double cosets in a cospan of group functors

For homomorphisms `L → M ← R` of group functors on `k`-algebras the groupoid of double cosets
over `A` has the objects `M(A)` and the arrows `(l, r)` from `g` to `g'` with `l g = g' r`.
`Cospan.Extension` is a central extension of such a cospan by vector functors.

## Main definitions

* `Cospan.HasIsoms`: arrows between two objects are represented by algebras of finite
  presentation.
* `Cospan.IsAtlas s N`: the fibre of `s : 𝔸^r → M` over every object is an affine space of
  dimension `N`.
* `Cospan.Extension.equation_iff`: lifts of an arrow solve a linear equation.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct

namespace BunUnipotent

variable (k : Type u) [Field k]

/-- A group valued functor on `k`-algebras. -/
abbrev GroupFunctor := CommAlgCat.{u} k ⥤ GrpCat.{u}

variable {k}

/-- Natural maps of group functors commute with changes of algebra. -/
theorem app_map {M N : GroupFunctor k} (φ : M ⟶ N) {A B : CommAlgCat.{u} k} (f : A ⟶ B)
    (x : M.obj A) : φ.app B (M.map f x) = N.map f (φ.app A x) :=
  ConcreteCategory.congr_hom (φ.naturality f) x

/-- Changes of algebra compose. -/
theorem map_map (M : GroupFunctor k) {A B C : CommAlgCat.{u} k} (f : A ⟶ B) (g : B ⟶ C)
    (x : M.obj A) : M.map g (M.map f x) = M.map (f ≫ g) x := by
  rw [M.map_comp]; rfl

/-- The identity changes nothing. -/
theorem map_id_apply (M : GroupFunctor k) {A : CommAlgCat.{u} k} (x : M.obj A) :
    M.map (𝟙 A) x = x := by
  rw [M.map_id]; rfl

/-- A central extension `M → M'` with kernel the vector functor of `V`. -/
structure VectorExtension (M M' : GroupFunctor k) (V : Type u) [AddCommGroup V] [Module k V] where
  /-- The projection. -/
  proj : M ⟶ M'
  /-- The inclusion of the kernel. -/
  incl : ∀ A : CommAlgCat.{u} k, A ⊗[k] V → M.obj A
  incl_add : ∀ A x y, incl A (x + y) = incl A x * incl A y
  incl_injective : ∀ A, Function.Injective (incl A)
  map_incl : ∀ {A B : CommAlgCat.{u} k} (f : A ⟶ B) (x : A ⊗[k] V),
    M.map f (incl A x) = incl B (tensorMap V f x)
  proj_surjective : ∀ A, Function.Surjective (proj.app A)
  proj_eq_one_iff : ∀ A g, proj.app A g = 1 ↔ ∃ x, incl A x = g
  commute : ∀ A x g, incl A x * g = g * incl A x

namespace VectorExtension

variable {M M' : GroupFunctor k} {V : Type u} [AddCommGroup V] [Module k V]
  (e : VectorExtension M M' V) {A : CommAlgCat.{u} k}

/-- The inclusion takes zero to the unit. -/
theorem incl_zero : e.incl A 0 = 1 := by
  have h := e.incl_add A 0 0
  rw [add_zero] at h
  exact mul_eq_left.mp h.symm

/-- The inclusion takes negatives to inverses. -/
theorem incl_neg (x : A ⊗[k] V) : e.incl A (-x) = (e.incl A x)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← e.incl_add, neg_add_cancel, e.incl_zero]

/-- The projection kills the kernel. -/
theorem proj_incl (x : A ⊗[k] V) : e.proj.app A (e.incl A x) = 1 :=
  (e.proj_eq_one_iff A _).mpr ⟨x, rfl⟩

/-- Elements with equal projection differ by a unique kernel element. -/
theorem exists_eq_mul_incl {g g' : M.obj A} (h : e.proj.app A g = e.proj.app A g') :
    ∃ x, g = g' * e.incl A x := by
  obtain ⟨x, hx⟩ := (e.proj_eq_one_iff A (g'⁻¹ * g)).mp (by simp [h])
  exact ⟨x, by rw [hx, mul_inv_cancel_left]⟩

end VectorExtension

variable (k) in
/-- Homomorphisms `L → M ← R` of group functors. -/
structure Cospan where
  /-- The group acting on the left. -/
  L : GroupFunctor k
  /-- The group acting on the right. -/
  R : GroupFunctor k
  /-- The objects. -/
  M : GroupFunctor k
  /-- The left leg. -/
  left : L ⟶ M
  /-- The right leg. -/
  right : R ⟶ M

namespace Cospan

variable (d : Cospan k) {A B C : CommAlgCat.{u} k}

/-- `p` is an arrow from `g` to `g'` over `C`. -/
def Carries (g g' : d.M.obj C) (p : d.L.obj C × d.R.obj C) : Prop :=
  d.left.app C p.1 * g = g' * d.right.app C p.2

/-- Change of algebra on arrows. -/
def mapArrow (f : A ⟶ B) (p : d.L.obj A × d.R.obj A) : d.L.obj B × d.R.obj B :=
  (d.L.map f p.1, d.R.map f p.2)

/-- Changes of algebra of arrows compose. -/
theorem mapArrow_mapArrow (f : A ⟶ B) (g : B ⟶ C) (p : d.L.obj A × d.R.obj A) :
    d.mapArrow g (d.mapArrow f p) = d.mapArrow (f ≫ g) p :=
  Prod.ext (map_map d.L f g p.1) (map_map d.R f g p.2)

/-- Arrows stay arrows after a change of algebra. -/
theorem Carries.map {g g' : d.M.obj A} {p : d.L.obj A × d.R.obj A} (h : d.Carries g g' p)
    (f : A ⟶ B) : d.Carries (d.M.map f g) (d.M.map f g') (d.mapArrow f p) := by
  unfold Carries mapArrow at *
  rw [app_map, app_map, ← map_mul, ← map_mul, h]

/-- The arrows between any two objects over `A` are represented by an `A`-algebra of finite
presentation. -/
def HasIsoms : Prop :=
  ∀ (A : CommAlgCat.{u} k) (g g' : d.M.obj A), ∃ (B : CommAlgCat.{u} k) (j : A ⟶ B)
    (p : d.L.obj B × d.R.obj B), j.hom.toRingHom.FinitePresentation ∧
      d.Carries (d.M.map j g) (d.M.map j g') p ∧
      ∀ (C : CommAlgCat.{u} k) (i : A ⟶ C) (q : d.L.obj C × d.R.obj C),
        d.Carries (d.M.map i g) (d.M.map i g') q → ∃! h : B ⟶ C, j ≫ h = i ∧ d.mapArrow h p = q

/-- A natural map `𝔸^ι → M` such that, over every object `g`, the pairs of a point `v` and an arrow
from its image to `g` form an affine space of dimension `N`. -/
structure IsAtlas {ι : Type*} (s : ∀ A : CommAlgCat.{u} k, (ι → A) → d.M.obj A) (N : ℕ) : Prop where
  map_apply : ∀ {A B : CommAlgCat.{u} k} (f : A ⟶ B) (v : ι → A),
    d.M.map f (s A v) = s B fun t ↦ f (v t)
  exists_fibre : ∀ (A : CommAlgCat.{u} k) (g : d.M.obj A), ∃ (B : CommAlgCat.{u} k) (j : A ⟶ B)
    (x : Fin N → B) (v : ι → B) (p : d.L.obj B × d.R.obj B),
    IsFreeExtension j x ∧ d.Carries (s B v) (d.M.map j g) p ∧
      ∀ (C : CommAlgCat.{u} k) (i : A ⟶ C) (w : ι → C) (q : d.L.obj C × d.R.obj C),
        d.Carries (s C w) (d.M.map i g) q →
          ∃! h : B ⟶ C, j ≫ h = i ∧ (∀ t, h (v t) = w t) ∧ d.mapArrow h p = q

variable {d} in
/-- The property of being an atlas depends on the values only. -/
theorem IsAtlas.congr {ι : Type*} {s s' : ∀ A : CommAlgCat.{u} k, (ι → A) → d.M.obj A} {N : ℕ}
    (h : d.IsAtlas s N) (hs : ∀ A v, s A v = s' A v) : d.IsAtlas s' N :=
  (funext₂ hs : s = s') ▸ h

/-- There is an atlas with `r` parameters whose fibres have dimension `N`. -/
def HasAtlas (r N : ℕ) : Prop :=
  ∃ s : ∀ A : CommAlgCat.{u} k, (Fin r → A) → d.M.obj A, d.IsAtlas s N

/-- A central extension of cospans by vector functors. -/
structure Extension (d' : Cospan k) (VL VR V : Type u) [AddCommGroup VL] [Module k VL]
    [AddCommGroup VR] [Module k VR] [AddCommGroup V] [Module k V] where
  /-- The extension on the left. -/
  extL : VectorExtension d.L d'.L VL
  /-- The extension on the right. -/
  extR : VectorExtension d.R d'.R VR
  /-- The extension in the middle. -/
  extM : VectorExtension d.M d'.M V
  /-- The left leg on the kernels. -/
  leftLinear : VL →ₗ[k] V
  /-- The right leg on the kernels. -/
  rightLinear : VR →ₗ[k] V
  left_proj : ∀ A x, extM.proj.app A (d.left.app A x) = d'.left.app A (extL.proj.app A x)
  right_proj : ∀ A x, extM.proj.app A (d.right.app A x) = d'.right.app A (extR.proj.app A x)
  left_incl : ∀ A x, d.left.app A (extL.incl A x) = extM.incl A (leftLinear.lTensor A x)
  right_incl : ∀ A x, d.right.app A (extR.incl A x) = extM.incl A (rightLinear.lTensor A x)

namespace Extension

variable {d} {d' : Cospan k} {VL VR V : Type u} [AddCommGroup VL] [Module k VL] [AddCommGroup VR]
  [Module k VR] [AddCommGroup V] [Module k V] (E : d.Extension d' VL VR V)

/-- The linear map `(x, y) ↦ left x - right y` of the layer. -/
def difference : (VL × VR) →ₗ[k] V :=
  E.leftLinear.coprod (-E.rightLinear)

/-- The left component of an element of the kernels. -/
abbrev fstPart (u : C ⊗[k] (VL × VR)) : C ⊗[k] VL := (LinearMap.fst k VL VR).lTensor C u

/-- The right component of an element of the kernels. -/
abbrev sndPart (u : C ⊗[k] (VL × VR)) : C ⊗[k] VR := (LinearMap.snd k VL VR).lTensor C u

/-- The layer map over an algebra. -/
theorem lTensor_difference (u : C ⊗[k] (VL × VR)) :
    E.difference.lTensor C u =
      E.leftLinear.lTensor C (fstPart u) - E.rightLinear.lTensor C (sndPart u) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul a v => simp [difference, fstPart, sndPart, tmul_add, sub_eq_add_neg, ← tmul_neg]
  | add x y hx hy => simp only [fstPart, sndPart, map_add] at *; rw [hx, hy]; abel

/-- The two components determine the element. -/
theorem eq_of_parts_eq {u u' : C ⊗[k] (VL × VR)} (h₁ : fstPart u = fstPart u')
    (h₂ : sndPart u = sndPart u') : u = u' := by
  have h (w : C ⊗[k] (VL × VR)) : w = (LinearMap.inl k VL VR).lTensor C (fstPart w) +
      (LinearMap.inr k VL VR).lTensor C (sndPart w) := by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul a v => simp [fstPart, sndPart, ← tmul_add]
    | add x y hx hy =>
      conv_lhs => rw [hx, hy]
      simp only [fstPart, sndPart, map_add]
      abel
  rw [h u, h u', h₁, h₂]

/-- The arrow lifted from `(l, r)` by an element of the kernels. -/
def lift (l : d.L.obj C) (r : d.R.obj C) (u : C ⊗[k] (VL × VR)) : d.L.obj C × d.R.obj C :=
  (l * E.extL.incl C (fstPart u), r * E.extR.incl C (sndPart u))

/-- Lifting is natural. -/
theorem mapArrow_lift (f : B ⟶ C) (l : d.L.obj B) (r : d.R.obj B) (u : B ⊗[k] (VL × VR)) :
    d.mapArrow f (E.lift l r u) =
      E.lift (d.L.map f l) (d.R.map f r) (tensorMap (VL × VR) f u) := by
  simp [mapArrow, lift, map_mul, VectorExtension.map_incl, fstPart, sndPart, tensorMap_lTensor]

/-- Lifts are determined by the element of the kernels. -/
theorem lift_injective (l : d.L.obj C) (r : d.R.obj C) : Function.Injective (E.lift l r) :=
  fun _ _ h ↦ eq_of_parts_eq
    (E.extL.incl_injective C (mul_left_cancel (congrArg Prod.fst h)))
    (E.extR.incl_injective C (mul_left_cancel (congrArg Prod.snd h)))

/-- Every arrow with the projection of `(l, r)` is a lift of it. -/
theorem exists_lift {l : d.L.obj C} {r : d.R.obj C} {q : d.L.obj C × d.R.obj C}
    (hl : E.extL.proj.app C q.1 = E.extL.proj.app C l)
    (hr : E.extR.proj.app C q.2 = E.extR.proj.app C r) : ∃ u, E.lift l r u = q := by
  obtain ⟨x, hx⟩ := E.extL.exists_eq_mul_incl hl
  obtain ⟨y, hy⟩ := E.extR.exists_eq_mul_incl hr
  refine ⟨(LinearMap.inl k VL VR).lTensor C x + (LinearMap.inr k VL VR).lTensor C y, ?_⟩
  refine Prod.ext ?_ ?_
  · simp [lift, fstPart, map_add, ← LinearMap.lTensor_comp_apply, hx]
  · simp [lift, sndPart, map_add, ← LinearMap.lTensor_comp_apply, hy]

/-- A lift is an arrow exactly when the element of the kernels solves the layer's equation. -/
theorem equation_iff {l : d.L.obj C} {r : d.R.obj C} {m m' : d.M.obj C} {c : C ⊗[k] V}
    (hc : d.left.app C l * m = m' * d.right.app C r * E.extM.incl C c)
    (u : C ⊗[k] (VL × VR)) :
    d.Carries m m' (E.lift l r u) ↔ E.difference.lTensor C u = -c := by
  unfold Carries lift
  rw [map_mul, map_mul, E.left_incl, E.right_incl, mul_assoc, E.extM.commute, ← mul_assoc, hc,
    mul_assoc _ (E.extM.incl C c), ← E.extM.incl_add, ← mul_assoc, mul_left_cancel_iff,
    (E.extM.incl_injective C).eq_iff, E.lTensor_difference, eq_neg_iff_add_eq_zero, ← sub_eq_zero]
  constructor <;> intro h <;> rw [← h] <;> abel

/-- The projection of an arrow is an arrow. -/
theorem carries_proj {m m' : d.M.obj C} {q : d.L.obj C × d.R.obj C} (h : d.Carries m m' q) :
    d'.Carries (E.extM.proj.app C m) (E.extM.proj.app C m')
      (E.extL.proj.app C q.1, E.extR.proj.app C q.2) := by
  unfold Carries at *
  rw [← E.left_proj, ← E.right_proj, ← map_mul, ← map_mul, h]

/-- A lift of an arrow of the quotient fails by a kernel element. -/
theorem exists_obstruction {m m' : d.M.obj C} {l : d.L.obj C} {r : d.R.obj C}
    (h : d'.Carries (E.extM.proj.app C m) (E.extM.proj.app C m')
      (E.extL.proj.app C l, E.extR.proj.app C r)) :
    ∃ c, d.left.app C l * m = m' * d.right.app C r * E.extM.incl C c := by
  refine E.extM.exists_eq_mul_incl ?_
  rw [map_mul, map_mul, E.left_proj, E.right_proj]
  exact h

end Extension

end Cospan

end BunUnipotent
