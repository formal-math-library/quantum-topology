import Canon.Lemmas.DerivedGeometry.AnimatedDG.SphereFilling
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# The homotopy fibre of a polynomial map with invertible Jacobian is discrete

Let `X` be a simplicial commutative `C`-algebra and let `δ : Y → X` be a map of simplicial
`X`-modules out of a module in which every sphere has a filler; the image of `δ` then consists of
the null-homotopic components (`DerivedGeometry.BoundingData`).  Maps from `C[x₁, …, xₙ]` with
`n` more generators bounding `f₁, …, fₙ` into a connective dg algebra give this situation, with
`X` the cycles of degree `0` and `Y` the elements of degree `1` tensored with forms.

The simplices of the homotopy fibre of `f` over `0` are the pairs `(a, y)` with `f(a) = δ y`.  If
the Jacobian of `f` at `a` is invertible modulo null-homotopic elements, every sphere of such
pairs whose vertices represent one solution has a filler
(`DerivedGeometry.BoundingData.exists_fill`): the space of maps out of an étale algebra is
discrete, its components are the solutions in `π₀`.

The argument needs no homotopy groups: a product of a null-homotopic element with an element
without faces bounds, so an element without faces only sees the Jacobian of `f`, linearly.
-/

universe u v

open CategoryTheory Simplicial Opposite

namespace DerivedGeometry

variable {C : Type u} [CommRing C]

variable (C) in
/-- The functor taking a commutative algebra to its additive group. -/
def additiveGroupFunctor : CommAlgCat.{v} C ⥤ AddCommGrpCat.{v} where
  obj A := AddCommGrpCat.of A
  map f := AddCommGrpCat.ofHom f.hom.toLinearMap.toAddMonoidHom

/-- The simplicial abelian group underlying a simplicial algebra. -/
abbrev additiveGroups (X : SimplicialObject (CommAlgCat.{v} C)) :
    SimplicialObject AddCommGrpCat.{v} :=
  X ⋙ additiveGroupFunctor C

/-- A simplicial module over a simplicial algebra in which every sphere has a filler, with a
linear map to the algebra whose image is detected at the vertices: the image consists of the
null-homotopic components. -/
structure BoundingData (X : SimplicialObject (CommAlgCat.{v} C)) where
  /-- The simplicial group of bounding elements. -/
  Y : SimplicialObject AddCommGrpCat.{v}
  /-- The element that is bounded. -/
  δ : Y ⟶ additiveGroups X
  /-- The action of the algebra on bounding elements. -/
  act (d : SimplexCategoryᵒᵖ) : X.obj d →+ Y.obj d →+ Y.obj d
  /-- The action is natural. -/
  act_map {d e : SimplexCategoryᵒᵖ} (θ : d ⟶ e) (c : X.obj d) (y : Y.obj d) :
    Y.map θ (act d c y) = act e (X.map θ c) (Y.map θ y)
  /-- The map to the algebra is linear. -/
  δ_act (d : SimplexCategoryᵒᵖ) (c : X.obj d) (y : Y.obj d) :
    (show X.obj d from δ.app d (act d c y)) = c * (show X.obj d from δ.app d y)
  /-- Every sphere of bounding elements has a filler. -/
  fill {m : ℕ} (y : Fin (m + 2) → Y _⦋m⦌) : IsSphere y → ∃ z, ∀ j, SimplicialObject.δ Y j z = y j
  /-- An element is bounded as soon as one of its vertices is. -/
  mem_range {d : SimplexCategoryᵒᵖ} (θ : d ⟶ op ⦋0⦌) (x : X.obj d) :
    (show (additiveGroups X).obj (op ⦋0⦌) from X.map θ x) ∈ (δ.app (op ⦋0⦌)).hom.range →
      (show (additiveGroups X).obj d from x) ∈ (δ.app d).hom.range

namespace BoundingData

variable {X : SimplicialObject (CommAlgCat.{v} C)} (D : BoundingData X)

/-- The element of the algebra bounded by a bounding element. -/
def dX (d : SimplexCategoryᵒᵖ) : D.Y.obj d →+ X.obj d :=
  (D.δ.app d).hom

/-- The map to the algebra is natural. -/
theorem dX_map {d e : SimplexCategoryᵒᵖ} (θ : d ⟶ e) (y : D.Y.obj d) :
    X.map θ (D.dX d y) = D.dX e (D.Y.map θ y) :=
  (ConcreteCategory.congr_hom (D.δ.naturality θ) y).symm

/-- The map to the algebra is linear over it. -/
theorem dX_act (d : SimplexCategoryᵒᵖ) (c : X.obj d) (y : D.Y.obj d) :
    D.dX d (D.act d c y) = c * D.dX d y :=
  D.δ_act d c y

/-- The ideal of bounded elements. -/
def bounded (d : SimplexCategoryᵒᵖ) : Ideal (X.obj d) where
  carrier := Set.range (D.dX d)
  add_mem' := by
    rintro _ _ ⟨y, rfl⟩ ⟨z, rfl⟩
    exact ⟨y + z, map_add _ _ _⟩
  zero_mem' := ⟨0, map_zero _⟩
  smul_mem' := by
    rintro c _ ⟨y, rfl⟩
    exact ⟨D.act d c y, D.dX_act d c y⟩

/-- Bounded elements go to bounded elements. -/
theorem map_mem_bounded {d e : SimplexCategoryᵒᵖ} (θ : d ⟶ e) {x : X.obj d}
    (hx : x ∈ D.bounded d) : X.map θ x ∈ D.bounded e := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨D.Y.map θ y, (D.dX_map θ y).symm⟩

/-- An element with one bounded face is bounded. -/
theorem mem_bounded_of_face {m : ℕ} (j : Fin (m + 2)) {x : X _⦋m + 1⦌}
    (hx : X.δ j x ∈ D.bounded (op ⦋m⦌)) : x ∈ D.bounded (op ⦋m + 1⦌) := by
  let v : (op ⦋m⦌ : SimplexCategoryᵒᵖ) ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op
  obtain ⟨y, hy⟩ := D.map_mem_bounded v hx
  refine D.mem_range ((SimplexCategory.δ j).op ≫ v) x ⟨y, hy.trans ?_⟩
  rw [X.map_comp]
  rfl

/-- A multiple of a bounding element without faces has no faces. -/
theorem act_noFaces : ∀ {m : ℕ} (c : X _⦋m⦌) {y : D.Y _⦋m⦌}, HasNoFaces y →
    HasNoFaces (D.act _ c y)
  | 0, _, _, _ => trivial
  | _ + 1, c, y, hy => fun l => by
    refine (D.act_map _ c y).trans ?_
    rw [show D.Y.map (SimplexCategory.δ l).op y = 0 from hy l, map_zero]

/-- The ideal of elements bounded by elements without faces. -/
def null (m : ℕ) : Ideal (X _⦋m⦌) where
  carrier := {x | ∃ y : D.Y _⦋m⦌, HasNoFaces y ∧ D.dX _ y = x}
  add_mem' := by
    rintro _ _ ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩
    refine ⟨y + z, ?_, map_add _ _ _⟩
    cases m with
    | zero => trivial
    | succ m => exact fun l => by rw [map_add, hy l, hz l, add_zero]
  zero_mem' := by
    refine ⟨0, ?_, map_zero _⟩
    cases m with
    | zero => trivial
    | succ m => exact fun l => map_zero _
  smul_mem' := by
    rintro c _ ⟨y, hy, rfl⟩
    exact ⟨D.act _ c y, D.act_noFaces c hy, D.dX_act _ c y⟩

/-- A bounded element times an element without faces is null. -/
theorem mul_mem_null {m : ℕ} {c e : X _⦋m⦌} (hc : c ∈ D.bounded _)
    (he : HasNoFaces (A := additiveGroups X) e) : c * e ∈ D.null m := by
  obtain ⟨y, rfl⟩ := hc
  refine ⟨D.act _ e y, ?_, (D.dX_act _ e y).trans (mul_comm _ _)⟩
  cases m with
  | zero => trivial
  | succ m =>
    intro l
    refine (D.act_map _ e y).trans ?_
    rw [show X.map (SimplexCategory.δ l).op e = 0 from he l, map_zero, AddMonoidHom.zero_apply]

/-- The bounding elements of zero. -/
def kernel : SimplicialObject AddCommGrpCat.{v} where
  obj d := AddCommGrpCat.of (D.dX d).ker
  map {d e} θ := AddCommGrpCat.ofHom
    (((D.Y.map θ).hom.comp (D.dX d).ker.subtype).codRestrict _ fun y => by
      show D.dX e (D.Y.map θ (y : D.Y.obj d)) = 0
      rw [← dX_map, show D.dX d (y : D.Y.obj d) = 0 from y.2, map_zero])
  map_id d := by
    ext y
    exact ConcreteCategory.congr_hom (D.Y.map_id d) _
  map_comp θ η := by
    ext y
    exact ConcreteCategory.congr_hom (D.Y.map_comp θ η) _

/-- A bounded element whose faces vanish away from the zeroth has a bounding element with the
same property, so its zeroth face is null. -/
theorem face_zero_mem_null {m : ℕ} {x : X _⦋m + 1⦌} (hx : x ∈ D.bounded _)
    (h : ∀ j, j ≠ 0 → X.δ j x = 0) : X.δ 0 x ∈ D.null m := by
  obtain ⟨w, rfl⟩ := hx
  let r : Fin (m + 2) → D.kernel _⦋m⦌ := fun j => ⟨if j = 0 then 0 else D.Y.δ j w, by
    show D.dX _ _ = 0
    by_cases hj : j = 0
    · rw [if_pos hj, map_zero]
    · rw [if_neg hj]
      exact (D.dX_map _ w).symm.trans (h j hj)⟩
  have hr : IsHorn 0 r := by
    cases m with
    | zero => trivial
    | succ p =>
      intro i j hij hj hi
      refine Subtype.ext ?_
      show D.Y.δ i (r j.succ).1 = D.Y.δ j (r i.castSucc).1
      show D.Y.δ i (if j.succ = 0 then 0 else D.Y.δ j.succ w) =
        D.Y.δ j (if i.castSucc = 0 then 0 else D.Y.δ i.castSucc w)
      rw [if_neg hi, if_neg hj]
      exact isSphere_faces w i j hij
  obtain ⟨z, hz⟩ := exists_horn_eq hr
  have hwz : ∀ j, j ≠ 0 → D.Y.δ j (w - z.1) = 0 := by
    intro j hj
    rw [map_sub, sub_eq_zero]
    have := congrArg Subtype.val (hz j hj)
    exact ((if_neg hj).symm.trans this.symm)
  refine ⟨D.Y.δ 0 (w - z.1), ?_, ?_⟩
  · cases m with
    | zero => trivial
    | succ p =>
      intro l
      have h₂ := isSphere_faces (w - z.1) 0 l (Fin.zero_le _)
      rw [Fin.castSucc_zero] at h₂
      simp only at h₂
      rw [← h₂, hwz _ (Fin.succ_ne_zero l), map_zero]
  · show D.dX _ (D.Y.map _ _) = X.map _ _
    rw [← dX_map, map_sub (D.dX _), show D.dX _ z.1 = 0 from z.2, sub_zero]

end BoundingData

section Taylor

open MvPolynomial

variable {R : Type v} [CommRing R] [Algebra C R] {n : ℕ}

/-- If the products of the increments lie in an ideal, a polynomial is linear in the increment
modulo this ideal. -/
theorem aeval_add_sub_linear_mem (N : Ideal R) (b e : Fin n → R) (h : ∀ i j, e i * e j ∈ N)
    (p : MvPolynomial (Fin n) C) :
    aeval (b + e) p - aeval b p - ∑ i, aeval b (pderiv i p) * e i ∈ N := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    convert add_mem hp hq using 1
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    abel
  | mul_X p l hp =>
    have hs : ∀ i, aeval b (pderiv i (p * X l)) * e i =
        aeval b (pderiv i p) * e i * b l + if i = l then aeval b p * e l else 0 := by
      intro i
      by_cases hil : i = l
      · subst hil
        simp
        ring
      · simp [pderiv_X_of_ne (Ne.symm hil), hil]
        ring
    simp only [hs, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      ← Finset.sum_mul, map_mul, aeval_X, Pi.add_apply]
    set S := ∑ i, aeval b (pderiv i p) * e i with hS
    have hSe : S * e l ∈ N := by
      rw [hS, Finset.sum_mul]
      exact sum_mem fun i _ => by
        rw [mul_assoc]
        exact Ideal.mul_mem_left _ _ (h i l)
    convert add_mem (N.mul_mem_right (b l + e l) hp) hSe using 1
    ring

/-- The Jacobian matrix of a system at a point. -/
noncomputable def jacobianAt (f : Fin n → MvPolynomial (Fin n) C) (b : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun j i => aeval b (pderiv i (f j))

/-- Congruent points give congruent values. -/
theorem aeval_sub_mem (N : Ideal R) {a b : Fin n → R} (h : ∀ i, a i - b i ∈ N)
    (p : MvPolynomial (Fin n) C) : aeval a p - aeval b p ∈ N := by
  rw [← Ideal.Quotient.eq, ← Ideal.Quotient.mkₐ_eq_mk C, ← AlgHom.comp_apply,
    ← AlgHom.comp_apply, comp_aeval, comp_aeval]
  congr 2
  funext i
  simpa [Ideal.Quotient.mkₐ_eq_mk] using Ideal.Quotient.eq.2 (h i)

/-- Congruent points have congruent Jacobian determinants. -/
theorem det_jacobianAt_sub_mem (f : Fin n → MvPolynomial (Fin n) C) (N : Ideal R)
    {a b : Fin n → R} (h : ∀ i, a i - b i ∈ N) :
    (jacobianAt f a).det - (jacobianAt f b).det ∈ N := by
  rw [← Ideal.Quotient.eq, RingHom.map_det, RingHom.map_det]
  congr 1
  ext j i
  exact Ideal.Quotient.eq.2 (aeval_sub_mem N h _)

/-- A ring map carries the value of a polynomial to that of the image polynomial. -/
theorem map_aeval_self {S : Type v} [CommRing S] (φ : R →+* S) (b : Fin n → R)
    (p : MvPolynomial (Fin n) R) : φ (aeval b p) = aeval (φ ∘ b) (map φ p) := by
  rw [aeval_eq_eval, aeval_eq_eval, eval_map]
  exact eval₂_comp_left φ (RingHom.id R) b p

/-- The Jacobian determinant commutes with maps of rings. -/
theorem det_jacobianAt_map {S : Type v} [CommRing S] (φ : R →+* S)
    (f : Fin n → MvPolynomial (Fin n) R) (b : Fin n → R) :
    φ (jacobianAt f b).det = (jacobianAt (fun l => map φ (f l)) (φ ∘ b)).det := by
  rw [RingHom.map_det]
  congr 1
  ext j i
  simp only [jacobianAt, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
    map_aeval_self, pderiv_map]

end Taylor

namespace BoundingData

open MvPolynomial

variable {X : SimplicialObject (CommAlgCat.{v} C)} (D : BoundingData X) {n : ℕ}

/-- An element without faces killed by the Jacobian modulo null elements is null. -/
theorem mem_null_of_jacobian {m : ℕ} (f : Fin n → MvPolynomial (Fin n) (X _⦋m⦌))
    {b e : Fin n → X _⦋m⦌} {t : X _⦋m⦌}
    (ht : t * (jacobianAt f b).det - 1 ∈ D.bounded _)
    (he : ∀ i, HasNoFaces (A := additiveGroups X) (e i))
    (hJ : ∀ j, (∑ i, jacobianAt f b j i * e i) ∈ D.null m) (i : Fin n) : e i ∈ D.null m := by
  have h₁ : (jacobianAt f b).det * e i ∈ D.null m := by
    have h₂ : (jacobianAt f b).det * e i =
        ∑ j, (jacobianAt f b).adjugate i j * ((jacobianAt f b).mulVec e) j := by
      have h := congrFun (Matrix.mulVec_mulVec e (jacobianAt f b).adjugate (jacobianAt f b)) i
      rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at h
      simpa [Matrix.mulVec, dotProduct] using h.symm
    rw [h₂]
    exact sum_mem fun j _ => Ideal.mul_mem_left _ _ (hJ j)
  have h₃ : e i = t * ((jacobianAt f b).det * e i) - (t * (jacobianAt f b).det - 1) * e i := by
    ring
  rw [h₃]
  exact sub_mem (Ideal.mul_mem_left _ _ h₁) (D.mul_mem_null ht (he i))

/-- A sphere of points of the homotopy fibre of a polynomial map with coefficients in a simplex
has a filler over that simplex, if its vertices represent one point modulo bounded elements at
which the Jacobian is invertible. -/
theorem exists_fill {m : ℕ} (f : Fin n → MvPolynomial (Fin n) (X _⦋m + 1⦌))
    (a : Fin n → Fin (m + 2) → X _⦋m⦌)
    (y : Fin n → Fin (m + 2) → D.Y _⦋m⦌)
    (ha : ∀ i, IsSphere (A := additiveGroups X) (a i)) (hy : ∀ i, IsSphere (y i))
    (hf : ∀ l j, aeval (fun i => a i j) (map (X.δ j).hom.toRingHom (f l)) = D.dX _ (y l j))
    (hconn : ∀ i j, a i j - a i 0 ∈ D.bounded _) {t : X _⦋m⦌}
    (ht : t * (jacobianAt (fun l => map (X.δ 0).hom.toRingHom (f l)) fun i => a i 0).det - 1 ∈
      D.bounded _) :
    ∃ (a' : Fin n → X _⦋m + 1⦌) (y' : Fin n → D.Y _⦋m + 1⦌),
      (∀ i j, X.δ j (a' i) = a i j) ∧ (∀ i j, D.Y.δ j (y' i) = y i j) ∧
        ∀ l, aeval a' (f l) = D.dX _ (y' l) := by
  -- a horn filler, and its error `e` on the zeroth face
  obtain ⟨b, hb⟩ : ∃ b : Fin n → X _⦋m + 1⦌, ∀ i j, j ≠ 0 → X.δ j (b i) = a i j := by
    choose b hb using fun i => exists_horn_eq (A := additiveGroups X) ((ha i).isHorn 0)
    exact ⟨b, hb⟩
  choose z hz using fun i => exists_horn_eq ((hy i).isHorn 0)
  let e : Fin n → X _⦋m⦌ := fun i => a i 0 - X.δ 0 (b i)
  let b₀ : Fin n → X _⦋m⦌ := fun i => X.δ 0 (b i)
  have hb' := hb
  have hδ : ∀ (j : Fin (m + 2)) (c : Fin n → X _⦋m + 1⦌) (p : MvPolynomial (Fin n) (X _⦋m + 1⦌)),
      X.δ j (aeval c p) = aeval (fun i => X.δ j (c i)) (map (X.δ j).hom.toRingHom p) :=
    fun j c p => map_aeval_self (X.δ j).hom.toRingHom c p
  let f₀ : Fin n → MvPolynomial (Fin n) (X _⦋m⦌) := fun l => map (X.δ 0).hom.toRingHom (f l)
  have henf : ∀ i, HasNoFaces (A := additiveGroups X) (e i) := fun i =>
    hasNoFaces_sub (ha i) (hb i)
  have hebd : ∀ i, e i ∈ D.bounded _ := by
    intro i
    let u : X _⦋m + 1⦌ := b i - X.σ 0 (X.δ 1 (b i))
    have hσ : X.δ 1 (X.σ 0 (X.δ 1 (b i))) = X.δ 1 (b i) := by
      rw [← Fin.succ_zero_eq_one]
      exact δ_σ_succ (A := additiveGroups X) (0 : Fin (m + 1)) _
    have hσ' : X.δ 0 (X.σ 0 (X.δ 1 (b i))) = X.δ 1 (b i) := by
      exact δ_σ_castSucc (A := additiveGroups X) (0 : Fin (m + 1)) _
    have hu : u ∈ D.bounded _ := D.mem_bounded_of_face 1 (by
      simp only [u, map_sub, hσ, sub_self]
      exact zero_mem _)
    have h₀ : X.δ 0 u ∈ D.bounded _ := D.map_mem_bounded _ hu
    simp only [u, map_sub, hσ'] at h₀
    have he : e i = -(a i 1 - a i 0) - (X.δ 0 (b i) - X.δ 1 (b i)) := by
      rw [hb' i 1 one_ne_zero]
      simp only [e]
      ring
    rw [he]
    exact sub_mem (neg_mem (hconn i 1)) h₀
  -- the error is null
  have hlin : ∀ l, (∑ i, jacobianAt f₀ b₀ l i * e i) ∈ D.null m := by
    intro l
    let u : X _⦋m + 1⦌ := aeval b (f l) - D.dX _ (z l)
    have hu : ∀ j, j ≠ 0 → X.δ j u = 0 := by
      intro j hj
      have h₁ : X.δ j (aeval b (f l)) =
          aeval (fun i => a i j) (map (X.δ j).hom.toRingHom (f l)) :=
        (hδ j b (f l)).trans (by rw [funext fun i => hb' i j hj])
      rw [show u = aeval b (f l) - D.dX _ (z l) from rfl, map_sub, h₁, hf l j, sub_eq_zero]
      exact ((D.dX_map _ (z l)).trans (congrArg (D.dX _) (hz l j hj))).symm
    have hub : u ∈ D.bounded _ := D.mem_bounded_of_face 1 (by
      rw [hu 1 one_ne_zero]
      exact zero_mem _)
    have hu₀ := D.face_zero_mem_null hub hu
    have hy₀ : D.dX _ (y l 0 - D.Y.δ 0 (z l)) ∈ D.null m :=
      ⟨_, hasNoFaces_sub (hy l) (hz l), rfl⟩
    have hval : aeval (b₀ + e) (f₀ l) - aeval b₀ (f₀ l) ∈ D.null m := by
      have h₂ : b₀ + e = fun i => a i 0 := funext fun i => add_sub_cancel _ _
      have h₃ : X.δ 0 (aeval b (f l)) = aeval b₀ (f₀ l) := hδ 0 b (f l)
      have h₄ : aeval (b₀ + e) (f₀ l) - aeval b₀ (f₀ l) =
          D.dX _ (y l 0 - D.Y.δ 0 (z l)) - X.δ 0 u := by
        rw [h₂, show aeval (fun i => a i 0) (f₀ l) = _ from hf l 0, map_sub, show X.δ 0 u = X.δ 0 (aeval b (f l)) - X.δ 0 (D.dX _ (z l)) from
          map_sub _ _ _, h₃, show X.δ 0 (D.dX _ (z l)) = D.dX _ (D.Y.δ 0 (z l)) from D.dX_map _ _]
        ring
      rw [h₄]
      exact sub_mem hy₀ hu₀
    have htay := aeval_add_sub_linear_mem (D.null m) b₀ e
      (fun i j => D.mul_mem_null (hebd i) (henf j)) (f₀ l)
    have := sub_mem hval htay
    rw [sub_sub_cancel] at this
    exact this
  have htb : t * (jacobianAt f₀ b₀).det - 1 ∈ D.bounded _ := by
    have hd := det_jacobianAt_sub_mem f₀ (D.bounded (op ⦋m⦌)) (a := b₀) (b := fun i => a i 0)
      fun i => by simpa [e, b₀] using neg_mem (hebd i)
    convert add_mem ht (Ideal.mul_mem_left _ t hd) using 1
    ring
  -- a filler `a'` of the sphere in the algebra
  have hex : ∀ i, ∃ a' : X _⦋m + 1⦌, ∀ j, X.δ j a' = a i j := by
    intro i
    obtain ⟨ye, hye, hyd⟩ := D.mem_null_of_jacobian f₀ htb henf hlin i
    have hs : IsSphere (Pi.single (0 : Fin (m + 2)) ye) := by
      cases m with
      | zero => trivial
      | succ p =>
        intro i' j' _
        rw [Pi.single_eq_of_ne (Fin.succ_ne_zero j'), map_zero]
        rcases eq_or_ne i'.castSucc 0 with h | h
        · rw [h, Pi.single_eq_same]
          exact (hye j').symm
        · rw [Pi.single_eq_of_ne h, map_zero]
    obtain ⟨k, hk⟩ := D.fill _ hs
    refine ⟨b i + D.dX _ k, fun j => ?_⟩
    rw [map_add, show X.δ j (D.dX _ k) = D.dX _ (D.Y.δ j k) from D.dX_map _ k, hk]
    rcases eq_or_ne j 0 with rfl | hj
    · rw [Pi.single_eq_same, hyd]
      exact add_sub_cancel _ _
    · rw [Pi.single_eq_of_ne hj, map_zero, add_zero, hb' i j hj]
  choose a₁ ha₁ using hex
  choose z₁ hz₁ using fun i => D.fill _ (hy i)
  -- the remaining error has no faces, and the Jacobian corrects it
  let u : Fin n → X _⦋m + 1⦌ := fun l => aeval a₁ (f l) - D.dX _ (z₁ l)
  have hunf : ∀ l, HasNoFaces (A := additiveGroups X) (u l) := by
    intro l j
    show X.δ j (u l) = 0
    have h₁ : X.δ j (aeval a₁ (f l)) =
        aeval (fun i => a i j) (map (X.δ j).hom.toRingHom (f l)) :=
      (hδ j a₁ (f l)).trans (by rw [funext fun i => ha₁ i j])
    rw [show u l = aeval a₁ (f l) - D.dX _ (z₁ l) from rfl, map_sub, h₁, hf l j, sub_eq_zero,
      show X.δ j (D.dX _ (z₁ l)) = D.dX _ (D.Y.δ j (z₁ l)) from D.dX_map _ _, hz₁]
  let t₁ : X _⦋m + 1⦌ := X.σ 0 t
  have ht₁ : t₁ * (jacobianAt f a₁).det - 1 ∈ D.bounded _ := by
    refine D.mem_bounded_of_face 0 ?_
    have hσ : X.δ 0 t₁ = t := by
      exact δ_σ_castSucc (A := additiveGroups X) (0 : Fin (m + 1)) t
    rw [map_sub, map_mul, map_one, hσ,
      show X.δ 0 (jacobianAt f a₁).det = _ from det_jacobianAt_map (X.δ 0).hom.toRingHom f a₁]
    rw [show (⇑(X.δ 0).hom.toRingHom ∘ a₁) = fun i => a i 0 from funext fun i => ha₁ i 0]
    exact ht
  let w : Fin n → X _⦋m + 1⦌ := fun i => -(t₁ * ∑ l, (jacobianAt f a₁).adjugate i l * u l)
  have hwnf : ∀ i, HasNoFaces (A := additiveGroups X) (w i) := by
    intro i j
    show X.δ j (w i) = 0
    have : ∀ l, X.δ j (u l) = 0 := fun l => hunf l j
    simp [w, map_sum, this]
  have hwbd : ∀ i, w i ∈ D.bounded _ := fun i => D.mem_bounded_of_face 0 (by
    rw [show X.δ 0 (w i) = 0 from hwnf i 0]
    exact zero_mem _)
  have hnull : ∀ l, aeval (a₁ + w) (f l) - D.dX _ (z₁ l) ∈ D.null (m + 1) := by
    intro l
    have htay := aeval_add_sub_linear_mem (D.null (m + 1)) a₁ w
      (fun i j => D.mul_mem_null (hwbd i) (hwnf j)) (f l)
    have hJw : ∑ i, jacobianAt f a₁ l i * w i = -(t₁ * (jacobianAt f a₁).det * u l) := by
      have h := congrFun (Matrix.mulVec_mulVec u (jacobianAt f a₁) (jacobianAt f a₁).adjugate) l
      rw [Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec] at h
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
      rw [mul_assoc, ← h, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [w]; ring
    have := sub_mem htay (D.mul_mem_null ht₁ (hunf l))
    rw [show ∑ i, aeval a₁ (pderiv i (f l)) * w i = _ from hJw] at this
    convert this using 1
    simp only [u]
    ring
  choose y₂ hy₂ hy₂d using hnull
  refine ⟨a₁ + w, z₁ + y₂, fun i j => ?_, fun i j => ?_, fun l => ?_⟩
  · rw [Pi.add_apply, map_add, ha₁, show X.δ j (w i) = 0 from hwnf i j, add_zero]
  · rw [Pi.add_apply, map_add, hz₁, hy₂ i j, add_zero]
  · rw [Pi.add_apply, map_add, hy₂d, add_sub_cancel]

end BoundingData

end DerivedGeometry
