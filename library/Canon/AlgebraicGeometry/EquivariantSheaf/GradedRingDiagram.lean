/-
Diagrams of graded rings of torus-stable affine charts.
-/
import Canon.Lemmas.RingTheory.LaurentCoaction
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Order.Monotone.Basic

/-!
# Diagrams of graded rings of torus-stable affine charts

A variety with an action of `ℂˣ` that is covered by stable affine opens closed under intersection
is recorded by the ordered set of these opens, smaller opens being larger in the order, their
rings of functions, the restriction maps and the action, which is a grading of each ring by the
weights.  A quasi-coherent equivariant sheaf gives one complex vector space for each open and each
weight; the homogeneous functions act.

A function of weight `d` satisfies `f (t⁻¹ x) = t ^ d f x`.

## Main definitions

* `AlgebraicGeometry.GradedRingDiagram P`: the data above on the ordered set `P`.
* `GradedRingDiagram.point`, `GradedRingDiagram.prod`: a point and the product.
* `GradedRingDiagram.Map`: equivariant morphisms.
* `GradedRingDiagram.Site`: the opens with weights.
-/

open LaurentPolynomial LaurentCoaction TensorProduct

noncomputable section

namespace AlgebraicGeometry

/-- A diagram of rings on an ordered set, each with a grading by the integers given as a coaction
of the Laurent polynomials and with restrictions that keep the weights.  The rings of functions of
the members of a cover by torus-stable affine opens closed under intersection, ordered by reverse
inclusion, form one; that the restrictions are localisations is no part of the definition.

See more: standard textbooks -/
structure GradedRingDiagram (P : Type) [Preorder P] where
  /-- The functions on an open. -/
  ring : P → Type
  [commRing : ∀ U, CommRing (ring U)]
  [algebra : ∀ U, Algebra ℂ (ring U)]
  /-- The restriction to a smaller open. -/
  res : ∀ {U V : P}, U ≤ V → ring U →ₐ[ℂ] ring V
  res_self : ∀ U (f : ring U), res (le_refl U) f = f
  res_trans : ∀ {U V W : P} (h : U ≤ V) (h' : V ≤ W) (f : ring U),
    res h' (res h f) = res (h.trans h') f
  /-- The action of the torus. -/
  coaction : ∀ U, ring U →ₐ[ℂ] (ring U)[T;T⁻¹]
  isCoaction : ∀ U, IsCoaction (coaction U)
  res_equivariant : ∀ {U V : P} (h : U ≤ V) (f : ring U),
    coaction V (res h f) = eval₂ (C.comp (res h).toRingHom) (unitT (ring V)) (coaction U f)

namespace GradedRingDiagram

instance instCommRingRing {P : Type} [Preorder P] (X : GradedRingDiagram P) (U : P) :
    CommRing (X.ring U) :=
  X.commRing U

instance instAlgebraRing {P : Type} [Preorder P] (X : GradedRingDiagram P) (U : P) :
    Algebra ℂ (X.ring U) :=
  X.algebra U

variable {P Q S : Type} [Preorder P] [Preorder Q] [Preorder S]

/-- The functions of weight `d`. -/
abbrev piece (X : GradedRingDiagram P) (U : P) (d : ℤ) : Submodule ℂ (X.ring U) :=
  LaurentCoaction.piece (X.coaction U) d

variable {X : GradedRingDiagram P} {Y : GradedRingDiagram Q} {Z : GradedRingDiagram S}

/-- Restriction keeps weights. -/
theorem res_mem_piece {U V : P} (h : U ≤ V) {f : X.ring U} {d : ℤ} (hf : f ∈ X.piece U d) :
    X.res h f ∈ X.piece V d :=
  map_mem_piece (X.res h) (X.res_equivariant h) hf

theorem one_mem_piece (U : P) : (1 : X.ring U) ∈ X.piece U 0 :=
  SetLike.GradedMonoid.toGradedOne.one_mem

theorem mul_mem_piece {U : P} {a b : X.ring U} {i j : ℤ} (ha : a ∈ X.piece U i)
    (hb : b ∈ X.piece U j) : a * b ∈ X.piece U (i + j) :=
  SetLike.GradedMonoid.toGradedMul.mul_mem ha hb

/-- The scalars with weight zero alone. -/
theorem isCoaction_ofId : IsCoaction (Algebra.ofId ℂ ℂ[T;T⁻¹]) :=
  ⟨fun r => by simp [Algebra.ofId_apply, LaurentPolynomial.algebraMap_apply], fun r d => by
    have h : (Algebra.ofId ℂ ℂ[T;T⁻¹] r).coeff d = if d = 0 then r else 0 := by
      rw [Algebra.ofId_apply, LaurentPolynomial.algebraMap_apply, ← mul_one (C _), ← T_zero,
        coeff_C_mul_T]
      simp
    rw [h]
    split_ifs with h0
    · subst h0
      simp [Algebra.ofId_apply, LaurentPolynomial.algebraMap_apply]
    · simp⟩

theorem ofId_equivariant (r : ℂ) : Algebra.ofId ℂ ℂ[T;T⁻¹] (AlgHom.id ℂ ℂ r) =
    eval₂ (C.comp (AlgHom.id ℂ ℂ).toRingHom) (unitT ℂ) (Algebra.ofId ℂ ℂ[T;T⁻¹] r) := by
  simp [Algebra.ofId_apply, LaurentPolynomial.algebraMap_apply]

/-- A point with the trivial action, one open and the scalars as functions.

See more: standard textbooks -/
def point : GradedRingDiagram PUnit where
  ring _ := ℂ
  res _ := AlgHom.id ℂ ℂ
  res_self _ _ := rfl
  res_trans _ _ _ := rfl
  coaction _ := Algebra.ofId ℂ ℂ[T;T⁻¹]
  isCoaction _ := isCoaction_ofId
  res_equivariant _ := ofId_equivariant

/-- A ring map applied to the coefficients. -/
def mapCoeff {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (g : A →ₐ[ℂ] B) : A[T;T⁻¹] →ₐ[ℂ] B[T;T⁻¹] where
  toRingHom := eval₂ (C.comp g.toRingHom) (unitT B)
  commutes' r := by
    simp [LaurentPolynomial.algebraMap_apply]

theorem mapCoeff_C_mul_T {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (g : A →ₐ[ℂ] B) (a : A) (d : ℤ) : mapCoeff g (C a * T d) = C (g a) * T d := by
  show eval₂ (C.comp g.toRingHom) (unitT B) (C a * T d) = _
  rw [eval₂_C_mul_T, coe_unitT_zpow]
  rfl

/-- A property closed under sums that holds on every piece holds everywhere. -/
theorem piece_induction {U : P} {motive : X.ring U → Prop}
    (hpiece : ∀ d, ∀ f ∈ X.piece U d, motive f) (hadd : ∀ a b, motive a → motive b → motive (a + b))
    (f : X.ring U) : motive f :=
  Submodule.iSup_induction (X.piece U) (motive := motive)
    (iSup_piece (X.isCoaction U) ▸ Submodule.mem_top) hpiece
    (hpiece 0 0 (zero_mem _)) hadd

/-- An algebra map that keeps weights is equivariant. -/
theorem equivariant_of_piece {U : P} {V : Q} (g : Y.ring V →ₐ[ℂ] X.ring U)
    (hg : ∀ d, ∀ f ∈ Y.piece V d, g f ∈ X.piece U d) (f : Y.ring V) :
    X.coaction U (g f) = eval₂ (C.comp g.toRingHom) (unitT (X.ring U)) (Y.coaction V f) := by
  induction f using piece_induction with
  | hpiece d f hf =>
    rw [(mem_piece _).1 hf, eval₂_C_mul_T, coe_unitT_zpow]
    exact (mem_piece _).1 (hg d f hf)
  | hadd a b ha hb => simp only [map_add, ha, hb]

/-- The coaction on a tensor product. -/
def prodCoaction (X : GradedRingDiagram P) (Y : GradedRingDiagram Q) (U : P × Q) :
    X.ring U.1 ⊗[ℂ] Y.ring U.2 →ₐ[ℂ] (X.ring U.1 ⊗[ℂ] Y.ring U.2)[T;T⁻¹] :=
  Algebra.TensorProduct.lift
    ((mapCoeff Algebra.TensorProduct.includeLeft).comp (X.coaction U.1))
    ((mapCoeff Algebra.TensorProduct.includeRight).comp (Y.coaction U.2))
    fun _ _ => Commute.all _ _

theorem prodCoaction_tmul {U : P × Q} {a : X.ring U.1} {b : Y.ring U.2} {i j : ℤ}
    (ha : a ∈ X.piece U.1 i) (hb : b ∈ Y.piece U.2 j) :
    prodCoaction X Y U (a ⊗ₜ[ℂ] b) = C (a ⊗ₜ[ℂ] b) * T (i + j) := by
  rw [prodCoaction, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply, AlgHom.comp_apply,
    (mem_piece _).1 ha, (mem_piece _).1 hb, mapCoeff_C_mul_T, mapCoeff_C_mul_T, T_add,
    mul_mul_mul_comm, ← map_mul, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
    one_mul]

/-- Maps of a tensor product agree if they do on products of homogeneous elements. -/
theorem prod_induction {U : P × Q} {motive : X.ring U.1 ⊗[ℂ] Y.ring U.2 → Prop}
    (htmul : ∀ i j, ∀ a ∈ X.piece U.1 i, ∀ b ∈ Y.piece U.2 j, motive (a ⊗ₜ b))
    (hadd : ∀ s t, motive s → motive t → motive (s + t)) (s : X.ring U.1 ⊗[ℂ] Y.ring U.2) :
    motive s := by
  induction s using TensorProduct.induction_on with
  | zero => simpa using htmul 0 0 0 (zero_mem _) 0 (zero_mem _)
  | tmul a b =>
    refine piece_induction (X := X) (motive := fun a => motive (a ⊗ₜ b)) (fun i a ha => ?_)
      (fun a a' h h' => ?_) a
    · refine piece_induction (X := Y) (motive := fun b => motive (a ⊗ₜ b))
        (fun j b hb => htmul i j a ha b hb) (fun b b' h h' => ?_) b
      rw [TensorProduct.tmul_add]; exact hadd _ _ h h'
    · rw [TensorProduct.add_tmul]; exact hadd _ _ h h'
  | add s t hs ht => exact hadd _ _ hs ht

theorem isCoaction_prodCoaction (U : P × Q) : IsCoaction (prodCoaction X Y U) := by
  refine ⟨fun r => ?_, fun r d => ?_⟩
  · induction r using prod_induction with
    | htmul i j a ha b hb => rw [prodCoaction_tmul ha hb, eval₂_C_mul_T]; simp
    | hadd s t hs ht => rw [map_add, map_add, hs, ht]
  · induction r using prod_induction with
    | htmul i j a ha b hb =>
      rw [prodCoaction_tmul ha hb, coeff_C_mul_T]
      split_ifs with h
      · rw [prodCoaction_tmul ha hb, h]
      · simp
    | hadd s t hs ht =>
      rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, hs, ht, map_add,
        add_mul]

theorem prodCoaction_res {U V : P × Q} (h : U ≤ V) (f : X.ring U.1 ⊗[ℂ] Y.ring U.2) :
    prodCoaction X Y V (Algebra.TensorProduct.map (X.res h.1) (Y.res h.2) f) =
      eval₂ (C.comp (Algebra.TensorProduct.map (X.res h.1) (Y.res h.2)).toRingHom) (unitT _)
        (prodCoaction X Y U f) := by
  induction f using prod_induction with
  | htmul i j a ha b hb =>
    rw [Algebra.TensorProduct.map_tmul, prodCoaction_tmul ha hb,
      prodCoaction_tmul (res_mem_piece h.1 ha) (res_mem_piece h.2 hb), eval₂_C_mul_T,
      coe_unitT_zpow]
    rfl
  | hadd s t hs ht => simp only [map_add, hs, ht]

/-- The product, whose opens are the products of opens, with the diagonal action.

See more: standard textbooks -/
def prod (X : GradedRingDiagram P) (Y : GradedRingDiagram Q) : GradedRingDiagram (P × Q) where
  ring U := X.ring U.1 ⊗[ℂ] Y.ring U.2
  res h := Algebra.TensorProduct.map (X.res h.1) (Y.res h.2)
  res_self U f := by
    induction f using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [X.res_self, Y.res_self]
    | add s t hs ht => rw [map_add, hs, ht]
  res_trans h h' f := by
    induction f using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [X.res_trans, Y.res_trans]
    | add s t hs ht => rw [map_add, map_add, map_add, hs, ht]
  coaction := prodCoaction X Y
  isCoaction := isCoaction_prodCoaction
  res_equivariant := prodCoaction_res

/-- Keeping the coefficients changes nothing. -/
theorem eval₂_C_comp_id {A : Type} [CommRing A] [Algebra ℂ A] (p : A[T;T⁻¹]) :
    eval₂ (C.comp (AlgHom.id ℂ A).toRingHom) (unitT A) p = p :=
  AddMonoidAlgebra.ext <| Finsupp.ext (coeff_eval₂_C_comp _ p)

/-- Two maps can be applied to the coefficients one after the other. -/
theorem eval₂_C_comp_comp {A B D : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    [CommRing D] [Algebra ℂ D] (g : B →ₐ[ℂ] D) (f : A →ₐ[ℂ] B) (p : A[T;T⁻¹]) :
    eval₂ (C.comp (g.comp f).toRingHom) (unitT D) p =
      eval₂ (C.comp g.toRingHom) (unitT D) (eval₂ (C.comp f.toRingHom) (unitT B) p) :=
  AddMonoidAlgebra.ext <| Finsupp.ext fun _ => by simp only [coeff_eval₂_C_comp]; rfl

/-- An equivariant morphism: the opens of the source are carried into opens of the target, and
functions pull back compatibly with restriction and weights.

See more: standard textbooks
Convention: a map goes the way of the spaces that the diagrams record, as for ringed spaces, so functions are pulled back, from a ring of the target to one of the source. -/
structure Map (X : GradedRingDiagram P) (Y : GradedRingDiagram Q) where
  /-- An open of the target containing the image of each open of the source. -/
  base : P → Q
  base_monotone : Monotone base
  /-- The pullback of functions. -/
  app : ∀ U, Y.ring (base U) →ₐ[ℂ] X.ring U
  natural : ∀ {U V : P} (h : U ≤ V) (f : Y.ring (base U)),
    X.res h (app U f) = app V (Y.res (base_monotone h) f)
  equivariant : ∀ U (f : Y.ring (base U)),
    X.coaction U (app U f) = eval₂ (C.comp (app U).toRingHom) (unitT (X.ring U))
      (Y.coaction (base U) f)

namespace Map

theorem app_mem_piece (φ : Map X Y) {U : P} {f : Y.ring (φ.base U)} {d : ℤ}
    (hf : f ∈ Y.piece (φ.base U) d) : φ.app U f ∈ X.piece U d :=
  map_mem_piece (φ.app U) (φ.equivariant U) hf

/-- The identity morphism. -/
protected def id (X : GradedRingDiagram P) : Map X X where
  base U := U
  base_monotone := monotone_id
  app U := AlgHom.id ℂ (X.ring U)
  natural _ _ := rfl
  equivariant _ _ := (eval₂_C_comp_id _).symm

/-- The composite of two morphisms. -/
def comp (φ : Map X Y) (ψ : Map Y Z) : Map X Z where
  base U := ψ.base (φ.base U)
  base_monotone := ψ.base_monotone.comp φ.base_monotone
  app U := (φ.app U).comp (ψ.app (φ.base U))
  natural h f := by
    rw [AlgHom.comp_apply, φ.natural, ψ.natural]
    rfl
  equivariant U f := (φ.equivariant U _).trans <| (congrArg _ (ψ.equivariant _ f)).trans <|
    (eval₂_C_comp_comp _ _ _).symm

end Map

/-- An open together with a weight: a place at which functions and sections sit, as at the sites of
a lattice.  Those at the site `(U, a)` are the ones of the weight `a` on `U`.

See more: standard textbooks -/
structure Site (X : GradedRingDiagram P) where
  /-- The open. -/
  pos : P
  /-- The weight. -/
  wt : ℤ

end GradedRingDiagram

end AlgebraicGeometry

end
