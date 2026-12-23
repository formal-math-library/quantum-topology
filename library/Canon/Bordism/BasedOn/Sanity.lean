/-
Tests for theories based on a commutative Frobenius algebra.
-/
import Canon.Bordism.BallsRemoved.Sanity
import Canon.Bordism.BasedOn
import Canon.Bordism.TwoDim.FrobeniusStructure
import Canon.Lemmas.Bordism.ColouringRound
import Canon.Lemmas.Bordism.RoundPants
import Canon.Lemmas.Frobenius.Diagonal
import Canon.Lemmas.Manifold.SphereConnected

/-!
# Tests for theories based on a commutative Frobenius algebra

* In every dimension: the algebra has the dimension of the space of the sphere, the trace of its
  unit is the value of the theory on the sphere `S^d`, the notion depends only on the algebra up
  to isomorphism of Frobenius algebras, and the three cobordisms may be fixed beforehand: their
  classes are unique.
* The colouring theory with a finite set of colours `κ`, whose space on a connected manifold is
  the space of functions on `κ`.  In every dimension the trace of the unit of an algebra it is
  based on is the number of colours, so that it is not based on functions on two points with a
  trace of value `4` at the unit.  In every dimension at least two, an algebra it is based on is
  isomorphic to the algebra of functions on `κ` with the sum of the values as trace; so it is not
  based on functions on two points with the traces `1/2` and `3/2` of the two idempotents, nor
  on an algebra of another dimension.  In dimensions two and three, where the ball and the ball
  with two balls removed are built as bordisms, the converse holds: it is based on exactly the
  Frobenius algebras isomorphic to the functions on `κ` with the sum as trace; for two colours
  over `ℚ` this is `ℚ × ℚ` with the trace `f ↦ f(0) + f(1)`.
* In dimension two, a theory is based on `A` exactly when the space of the circle, with the
  multiplication, unit and trace of `BordismB.TQFT.frobeniusStructure`, is isomorphic to `A`.
-/

namespace BordismB

namespace BasedOnSanity

universe u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped TensorProduct

open Colouring BallsRemovedSanity

section General

variable {m : ℕ} {F : Type u} [Field F] {Z : TQFT m (ModuleCat.{u} F)}
  {A : Type*} [CommRing A] [Algebra F A] [Coalgebra F A] [FrobeniusAlgebra F A]

/-- An algebra on which a theory is based has the dimension of the space of the sphere. -/
theorem finrank_eq_of_isBasedOn (h : Z.IsBasedOn A) :
    Module.finrank F (Z.obj (ClosedOrientedManifold.sphere m)) = Module.finrank F A := by
  obtain ⟨-, -, -, e, -⟩ := h
  exact e.finrank_eq

/-- **The invariant of the sphere.**  If a theory is based on `A`, the trace of the unit of `A`
is the value of the theory on the sphere `S^d`, the ball followed by the sphere with a ball
removed, read as a scalar. -/
theorem exists_counit_one_eq_of_isBasedOn (h : Z.IsBasedOn A) :
    ∃ (b : 𝟙_ (ClosedOrientedManifold m) ⟶ ClosedOrientedManifold.sphere m)
      (c : ClosedOrientedManifold.sphere m ⟶ 𝟙_ (ClosedOrientedManifold m)),
      (∃ (W : BordismB (ClosedOrientedManifold.empty m) (ClosedOrientedManifold.sphere m))
          (ι : W.carrier → EuclideanSpace ℝ (Fin (m + 1))), IsStandardBall W ι ∧ b = Hom.mk W) ∧
      (∃ (W : BordismB (ClosedOrientedManifold.empty m) (ClosedOrientedManifold.sphere m))
          (ι : W.carrier → EuclideanSpace ℝ (Fin (m + 1))),
        IsStandardBall W ι ∧ c = Hom.mk W.reverse) ∧
        Coalgebra.counit (R := F) (1 : A) =
          (ε Z.toFunctor ≫ Z.map (b ≫ c) ≫ η Z.toFunctor).hom (1 : F) := by
  obtain ⟨-, b, c, e, -, hb, hc, -, hone, htr⟩ := h
  refine ⟨b, c, hb, hc, ?_⟩
  rw [← hone, ← htr, Functor.map_comp]
  rfl

/-- **Invariance.**  A theory based on `A` is based on every Frobenius algebra isomorphic to `A`:
an isomorphism of algebras that preserves the trace carries the property over. -/
theorem isBasedOn_of_algEquiv {B : Type*} [CommRing B] [Algebra F B] [Coalgebra F B]
    [FrobeniusAlgebra F B] (h : Z.IsBasedOn A) (f : A ≃ₐ[F] B)
    (hf : ∀ a : A, Coalgebra.counit (R := F) (f a) = Coalgebra.counit (R := F) a) :
    Z.IsBasedOn B := by
  obtain ⟨p, b, c, e, hp, hb, hc, hmul, hone, htr⟩ := h
  refine ⟨p, b, c, e.trans f.toLinearEquiv, hp, hb, hc, fun x y => ?_, ?_, fun x => ?_⟩
  · exact (congrArg f (hmul x y)).trans (map_mul f _ _)
  · exact (congrArg f hone).trans (map_one f)
  · exact (htr x).trans (hf _).symm

/-- **The three cobordisms may be fixed.**  Given a bordism `P` identified with the ball with two
balls removed and a bordism `B` identified with the ball, a theory is based on `A` exactly when
some linear isomorphism carries the product that `P` gives, the unit that `B` gives and the
trace that the reversed `B` gives to those of `A`: the classes of the three cobordisms are
unique, so that it does not matter which ones are taken. -/
theorem isBasedOn_iff
    {P : BordismB ((ClosedOrientedManifold.sphere m).sum (ClosedOrientedManifold.sphere m))
      (ClosedOrientedManifold.sphere m)} {π : P.carrier → EuclideanSpace ℝ (Fin (m + 1))}
    {B : BordismB (ClosedOrientedManifold.empty m) (ClosedOrientedManifold.sphere m)}
    {β : B.carrier → EuclideanSpace ℝ (Fin (m + 1))}
    (hP : IsStandardBallMinusTwoBalls P π) (hB : IsStandardBall B β) :
    Z.IsBasedOn A ↔ ∃ e : Z.obj (ClosedOrientedManifold.sphere m) ≃ₗ[F] A,
      (∀ x y : Z.obj (ClosedOrientedManifold.sphere m),
        e ((μ Z.toFunctor _ _ ≫ Z.map (Hom.mk P : ClosedOrientedManifold.sphere m ⊗
          ClosedOrientedManifold.sphere m ⟶ ClosedOrientedManifold.sphere m)).hom
            (x ⊗ₜ[F] y)) = e x * e y) ∧
      e ((ε Z.toFunctor ≫ Z.map (Hom.mk B : 𝟙_ (ClosedOrientedManifold m) ⟶
        ClosedOrientedManifold.sphere m)).hom (1 : F)) = 1 ∧
      ∀ x : Z.obj (ClosedOrientedManifold.sphere m),
        (Z.map (Hom.mk B.reverse : ClosedOrientedManifold.sphere m ⟶
          𝟙_ (ClosedOrientedManifold m)) ≫ η Z.toFunctor).hom x =
            Coalgebra.counit (R := F) (e x) := by
  constructor
  · rintro ⟨p, b, c, e, ⟨W, ι, hW, rfl⟩, ⟨W₁, ι₁, hW₁, rfl⟩, ⟨W₂, ι₂, hW₂, rfl⟩, hmul, hone, htr⟩
    rw [mk_eq_mk_of_isStandardBallMinusTwoBalls hW hP] at hmul
    rw [mk_eq_mk_of_isStandardBall hW₁ hB] at hone
    rw [mk_reverse_eq_mk_reverse_of_isStandardBall hW₂ hB] at htr
    exact ⟨e, hmul, hone, htr⟩
  · rintro ⟨e, hmul, hone, htr⟩
    exact ⟨_, _, _, e, ⟨P, π, hP, rfl⟩, ⟨B, β, hB, rfl⟩, ⟨B, β, hB, rfl⟩, hmul, hone, htr⟩

end General

section Colouring

/-- **The colouring theory is based on the functions on the colours.**  In a dimension at least
two, let `P` be a bordism identified with the ball with two balls removed and `B` one identified
with the ball.  Then the colouring theory with a finite set `κ` of colours over a field `k` is
based on the algebra of functions on the colours, with pointwise product and the sum of the
values as trace: the sphere, `P` and `B` are connected, so that `P` multiplies the values, `B`
gives the constant function `1` and the reversed `B` sums the values. -/
theorem exists_isBasedOn_colouringTQFT_of_isStandardBall {m : ℕ} [NeZero m]
    {P : BordismB ((ClosedOrientedManifold.sphere m).sum (ClosedOrientedManifold.sphere m))
      (ClosedOrientedManifold.sphere m)} {π : P.carrier → EuclideanSpace ℝ (Fin (m + 1))}
    {B : BordismB (ClosedOrientedManifold.empty m) (ClosedOrientedManifold.sphere m)}
    {β : B.carrier → EuclideanSpace ℝ (Fin (m + 1))}
    (hP : IsStandardBallMinusTwoBalls P π) (hB : IsStandardBall B β)
    (k : Type u) [Field k] (κ : Type) [Fintype κ] :
    ∃ (C : Coalgebra k (κ → k)) (hF : @FrobeniusAlgebra k (κ → k) _ _ _ C),
      (∀ f : κ → k, C.counit f = ∑ a, f a) ∧
        @TQFT.IsBasedOn m k _ (colouringTQFT k κ m) (κ → k) _ _ C hF := by
  classical
  have hS : ConnectedSpace (ClosedOrientedManifold.sphere m).carrier :=
    Manifold.connectedSpace_sphere m
  have hcP : ConnectedSpace P.carrier := connectedSpace_of_isStandardBallMinusTwoBalls hP
  have hcB : ConnectedSpace B.carrier := connectedSpace_of_isStandardBall hB
  have hcB' : ConnectedSpace B.reverse.carrier := connectedSpace_of_isStandardBall hB
  have hc : ∀ f : κ → k, Frobenius.Diagonal.counit (fun _ : κ => (1 : kˣ)) f = ∑ a, f a :=
    fun f => (Frobenius.Diagonal.counit_apply _ _).trans
      (Finset.sum_congr rfl fun a _ => (congrArg (· * _) Units.val_one).trans (one_mul _))
  refine ⟨Frobenius.Diagonal.coalgebra fun _ => 1, Frobenius.Diagonal.frobeniusAlgebra _, hc,
    (@isBasedOn_iff m k _ (colouringTQFT k κ m) (κ → k) _ _
      (Frobenius.Diagonal.coalgebra fun _ => 1) (Frobenius.Diagonal.frobeniusAlgebra _)
      P π B β hP hB).2
      ⟨evalConst k κ (ClosedOrientedManifold.sphere m), fun x y => funext fun a => ?_,
        funext fun a => ?_, fun x => ?_⟩⟩
  · have h1 := map_tensorHom_comp_apply_const
      (keepsConst_id (k := k) (κ := κ) (ClosedOrientedManifold.sphere m))
      (keepsConst_id (k := k) (κ := κ) (ClosedOrientedManifold.sphere m)) (keepsConst_mk P) x y a
    rw [id_tensorHom_id, Category.id_comp] at h1
    exact h1
  · exact map_unit_apply_const (keepsConst_mk B) a
  · have h3 := map_comp_mk_η_apply (keepsConst_id (k := k) (κ := κ)
      (ClosedOrientedManifold.sphere m)) B.reverse x
    rw [Category.id_comp] at h3
    exact h3.trans (hc _).symm

/-- **Real example, dimension two.**  The two-dimensional colouring theory with a finite set `κ`
of colours over a field `k` is based on the algebra of functions on the colours, with pointwise
product and the sum of the values as trace. -/
theorem exists_isBasedOn_colouringTQFT (k : Type u) [Field k] (κ : Type) [Fintype κ] :
    ∃ (C : Coalgebra k (κ → k)) (hF : @FrobeniusAlgebra k (κ → k) _ _ _ C),
      (∀ f : κ → k, C.counit f = ∑ a, f a) ∧
        @TQFT.IsBasedOn 1 k _ (colouringTQFT k κ 1) (κ → k) _ _ C hF :=
  exists_isBasedOn_colouringTQFT_of_isStandardBall isStandardBallMinusTwoBalls_roundPantsBordism
    isStandardBall_roundDisc k κ

/-- **Real example, dimension three.**  The three-dimensional colouring theory with a finite set
`κ` of colours over a field `k` is based on the algebra of functions on the colours, with
pointwise product and the sum of the values as trace. -/
theorem exists_isBasedOn_colouringTQFT_three (k : Type u) [Field k] (κ : Type) [Fintype κ] :
    ∃ (C : Coalgebra k (κ → k)) (hF : @FrobeniusAlgebra k (κ → k) _ _ _ C),
      (∀ f : κ → k, C.counit f = ∑ a, f a) ∧
        @TQFT.IsBasedOn 2 k _ (colouringTQFT k κ 2) (κ → k) _ _ C hF := by
  obtain ⟨P, π, hP, -, -⟩ := exists_isStandardBallMinusTwoBalls_three
  obtain ⟨B, β, hB, -, -⟩ := exists_isStandardBall_three
  exact exists_isBasedOn_colouringTQFT_of_isStandardBall hP hB k κ

/-- **Real example with two colours.**  The two-dimensional colouring theory with two colours
over `ℚ` is based on the algebra `ℚ × ℚ` of functions on two points with the trace
`f ↦ f(0) + f(1)`. -/
theorem exists_isBasedOn_colouringTQFT_rat :
    ∃ (C : Coalgebra ℚ (Fin 2 → ℚ)) (hF : @FrobeniusAlgebra ℚ (Fin 2 → ℚ) _ _ _ C),
      (∀ f : Fin 2 → ℚ, C.counit f = f 0 + f 1) ∧
        @TQFT.IsBasedOn 1 ℚ _ (colouringTQFT ℚ (Fin 2) 1) (Fin 2 → ℚ) _ _ C hF := by
  obtain ⟨C, hF, hC, h⟩ := exists_isBasedOn_colouringTQFT ℚ (Fin 2)
  exact ⟨C, hF, fun f => (hC f).trans (Fin.sum_univ_two f), h⟩

/-- **The number of colours.**  In every dimension, if the colouring theory with the set `κ` of
colours is based on `A`, the trace of the unit of `A` is the number of colours: the value of
the theory on the sphere `S^d`, which has one colouring for every colour. -/
theorem counit_one_of_isBasedOn_colouringTQFT {m : ℕ} {k : Type u} [Field k] {κ : Type}
    [Fintype κ] {A : Type*} [CommRing A] [Algebra k A] [Coalgebra k A] [FrobeniusAlgebra k A]
    (h : (colouringTQFT k κ m).IsBasedOn A) :
    Coalgebra.counit (R := k) (1 : A) = (Fintype.card κ : k) := by
  obtain ⟨-, b, c, e, -, ⟨W, ι, hW, rfl⟩, ⟨W', ι', hW', rfl⟩, -, hone, htr⟩ := h
  have hc : ConnectedSpace W.carrier := connectedSpace_of_isStandardBall hW
  have hc' : ConnectedSpace W'.reverse.carrier := connectedSpace_of_isStandardBall hW'
  have h1 := map_comp_mk_η_apply (keepsConst_id (k := k) (κ := κ)
    (ClosedOrientedManifold.sphere m)) W'.reverse
    ((ε (colouringTQFT k κ m).toFunctor ≫ (colouringTQFT k κ m).map
      (Hom.mk W : 𝟙_ (ClosedOrientedManifold m) ⟶ ClosedOrientedManifold.sphere m)).hom (1 : k))
  rw [Category.id_comp] at h1
  rw [← hone, ← htr]
  refine h1.trans ?_
  rw [Finset.sum_congr rfl fun a _ => map_unit_apply_const (keepsConst_mk W) a]
  simp

/-- **Non-example: the trace matters.**  In no dimension is the colouring theory with two
colours over `ℚ` based on the algebra of functions on two points with a trace whose value at the
unit is `4`, such as `f ↦ 2 f(0) + 2 f(1)`: there are two colours. -/
theorem not_isBasedOn_colouringTQFT_two (m : ℕ) (C : Coalgebra ℚ (Fin 2 → ℚ))
    (hF : @FrobeniusAlgebra ℚ (Fin 2 → ℚ) _ _ _ C) (h4 : C.counit (1 : Fin 2 → ℚ) = 4) :
    ¬ @TQFT.IsBasedOn m ℚ _ (colouringTQFT ℚ (Fin 2) m) (Fin 2 → ℚ) _ _ C hF := by
  intro h
  have h1 : (4 : ℚ) = (Fintype.card (Fin 2) : ℚ) :=
    h4.symm.trans (@counit_one_of_isBasedOn_colouringTQFT m ℚ _ (Fin 2) _ (Fin 2 → ℚ) _ _ C hF h)
  rw [Fintype.card_fin] at h1
  norm_num at h1

/-- **The algebra of the colouring theory.**  In every dimension at least two, if the colouring
theory with the set `κ` of colours is based on `A`, then `A` is isomorphic to the algebra of
functions on the colours, with pointwise product, by an isomorphism of algebras that carries the
trace of `A` to the sum of the values: the sphere, the ball and the ball with two balls removed
are connected, so that the space of the sphere is the space of functions on the colours, the
ball with two balls removed multiplies the values and the reversed ball sums them. -/
theorem exists_algEquiv_of_isBasedOn_colouringTQFT {m : ℕ} [NeZero m] {k : Type u} [Field k]
    {κ : Type} [Fintype κ] {A : Type*} [CommRing A] [Algebra k A] [Coalgebra k A]
    [FrobeniusAlgebra k A] (h : (colouringTQFT k κ m).IsBasedOn A) :
    ∃ f : (κ → k) ≃ₐ[k] A, ∀ x : κ → k, Coalgebra.counit (R := k) (f x) = ∑ a, x a := by
  obtain ⟨p, b, c, e, ⟨W, ι, hW, rfl⟩, ⟨W₁, ι₁, hW₁, rfl⟩, ⟨W₂, ι₂, hW₂, rfl⟩, hmul, hone,
    htr⟩ := h
  have hS : ConnectedSpace (ClosedOrientedManifold.sphere m).carrier :=
    Manifold.connectedSpace_sphere m
  have hc : ConnectedSpace W.carrier := connectedSpace_of_isStandardBallMinusTwoBalls hW
  have hc₁ : ConnectedSpace W₁.carrier := connectedSpace_of_isStandardBall hW₁
  have hc₂ : ConnectedSpace W₂.reverse.carrier := connectedSpace_of_isStandardBall hW₂
  refine ⟨AlgEquiv.ofLinearEquiv ((evalConst k κ (ClosedOrientedManifold.sphere m)).symm.trans e)
    ?_ fun x y => ?_, fun x => ?_⟩
  · rw [← hone]
    refine congrArg e ((LinearEquiv.symm_apply_eq _).2 (funext fun a => ?_))
    exact (map_unit_apply_const (keepsConst_mk W₁) a).symm
  · refine Eq.trans (congrArg e ((LinearEquiv.symm_apply_eq _).2 (funext fun a => ?_))) (hmul _ _)
    have h1 := map_tensorHom_comp_apply_const
      (keepsConst_id (k := k) (κ := κ) (ClosedOrientedManifold.sphere m))
      (keepsConst_id (k := k) (κ := κ) (ClosedOrientedManifold.sphere m)) (keepsConst_mk W)
      ((evalConst k κ (ClosedOrientedManifold.sphere m)).symm x)
      ((evalConst k κ (ClosedOrientedManifold.sphere m)).symm y) a
    rw [id_tensorHom_id, Category.id_comp] at h1
    exact (h1.trans rfl).symm
  · have h3 := map_comp_mk_η_apply (keepsConst_id (k := k) (κ := κ)
      (ClosedOrientedManifold.sphere m)) W₂.reverse
      ((evalConst k κ (ClosedOrientedManifold.sphere m)).symm x)
    rw [Category.id_comp] at h3
    exact (htr _).symm.trans h3

/-- **The algebras of the colouring theory.**  In a dimension at least two in which the ball and
the ball with two balls removed are bordisms, the colouring theory with the set `κ` of colours
is based on exactly the Frobenius algebras isomorphic to the algebra of functions on the colours
with the sum of the values as trace. -/
theorem isBasedOn_colouringTQFT_iff_of_isStandardBall {m : ℕ} [NeZero m]
    {P : BordismB ((ClosedOrientedManifold.sphere m).sum (ClosedOrientedManifold.sphere m))
      (ClosedOrientedManifold.sphere m)} {π : P.carrier → EuclideanSpace ℝ (Fin (m + 1))}
    {B : BordismB (ClosedOrientedManifold.empty m) (ClosedOrientedManifold.sphere m)}
    {β : B.carrier → EuclideanSpace ℝ (Fin (m + 1))}
    (hP : IsStandardBallMinusTwoBalls P π) (hB : IsStandardBall B β)
    {k : Type u} [Field k] {κ : Type} [Fintype κ]
    {A : Type*} [CommRing A] [Algebra k A] [Coalgebra k A] [FrobeniusAlgebra k A] :
    (colouringTQFT k κ m).IsBasedOn A ↔
      ∃ f : (κ → k) ≃ₐ[k] A, ∀ x : κ → k, Coalgebra.counit (R := k) (f x) = ∑ a, x a := by
  refine ⟨exists_algEquiv_of_isBasedOn_colouringTQFT, ?_⟩
  rintro ⟨f, hf⟩
  obtain ⟨C, hF, hC, h⟩ := exists_isBasedOn_colouringTQFT_of_isStandardBall hP hB k κ
  exact @isBasedOn_of_algEquiv m k _ (colouringTQFT k κ m) (κ → k) _ _ C hF A _ _ _ _ h f
    fun x => (hf x).trans (hC x).symm

/-- **The colouring theory in dimension two.**  The two-dimensional colouring theory with the
set `κ` of colours is based on exactly the Frobenius algebras isomorphic to the algebra of
functions on the colours with the sum of the values as trace. -/
theorem isBasedOn_colouringTQFT_iff {k : Type u} [Field k] {κ : Type} [Fintype κ]
    {A : Type*} [CommRing A] [Algebra k A] [Coalgebra k A] [FrobeniusAlgebra k A] :
    (colouringTQFT k κ 1).IsBasedOn A ↔
      ∃ f : (κ → k) ≃ₐ[k] A, ∀ x : κ → k, Coalgebra.counit (R := k) (f x) = ∑ a, x a :=
  isBasedOn_colouringTQFT_iff_of_isStandardBall isStandardBallMinusTwoBalls_roundPantsBordism
    isStandardBall_roundDisc

/-- **The colouring theory in dimension three.**  The three-dimensional colouring theory with
the set `κ` of colours is based on exactly the Frobenius algebras isomorphic to the algebra of
functions on the colours with the sum of the values as trace. -/
theorem isBasedOn_colouringTQFT_three_iff {k : Type u} [Field k] {κ : Type} [Fintype κ]
    {A : Type*} [CommRing A] [Algebra k A] [Coalgebra k A] [FrobeniusAlgebra k A] :
    (colouringTQFT k κ 2).IsBasedOn A ↔
      ∃ f : (κ → k) ≃ₐ[k] A, ∀ x : κ → k, Coalgebra.counit (R := k) (f x) = ∑ a, x a := by
  obtain ⟨P, π, hP, -, -⟩ := exists_isStandardBallMinusTwoBalls_three
  obtain ⟨B, β, hB, -, -⟩ := exists_isStandardBall_three
  exact isBasedOn_colouringTQFT_iff_of_isStandardBall hP hB

/-- **Non-example: the multiplication matters.**  In no dimension at least two is the colouring
theory with two colours over `ℚ` based on the algebra of functions on two points with a trace
whose values at the two idempotents are `1/2` and `3/2`, that is `f ↦ f(0)/2 + 3 f(1)/2`,
although this algebra has the right dimension and the trace of its unit is the number of
colours.  The function with value `1` at one colour and `0` at the other is an idempotent of
trace `1` of the algebra of the theory, and this algebra has no idempotent of trace `1`. -/
theorem not_isBasedOn_colouringTQFT_half (m : ℕ) [NeZero m] (C : Coalgebra ℚ (Fin 2 → ℚ))
    (hF : @FrobeniusAlgebra ℚ (Fin 2 → ℚ) _ _ _ C)
    (h0 : C.counit (Pi.single 0 1 : Fin 2 → ℚ) = 1 / 2)
    (h1 : C.counit (Pi.single 1 1 : Fin 2 → ℚ) = 3 / 2) :
    ¬ @TQFT.IsBasedOn m ℚ _ (colouringTQFT ℚ (Fin 2) m) (Fin 2 → ℚ) _ _ C hF := by
  intro h
  obtain ⟨f, hf⟩ := @exists_algEquiv_of_isBasedOn_colouringTQFT m _ ℚ _ (Fin 2) _ (Fin 2 → ℚ)
    _ _ C hF h
  have hid : f (Pi.single 0 1) * f (Pi.single 0 1) = f (Pi.single 0 1) := by
    rw [← map_mul, ← Pi.single_mul, mul_one]
  have h4 : C.counit (f (Pi.single 0 1)) = 1 := by
    rw [hf, Fin.sum_univ_two]
    simp
  have hsum : f (Pi.single 0 1) = f (Pi.single 0 1) 0 • (Pi.single 0 1 : Fin 2 → ℚ) +
      f (Pi.single 0 1) 1 • (Pi.single 1 1 : Fin 2 → ℚ) := by
    funext i
    fin_cases i <;> simp
  have hcou : f (Pi.single 0 1) 0 • (1 / 2 : ℚ) + f (Pi.single 0 1) 1 • (3 / 2 : ℚ) = 1 :=
    ((congrArg₂ (· + ·) ((congrArg (f (Pi.single 0 1) 0 • ·) h0).symm.trans
      (map_smul _ _ _).symm) ((congrArg (f (Pi.single 0 1) 1 • ·) h1).symm.trans
        (map_smul _ _ _).symm)).trans ((map_add _ _ _).symm.trans (congrArg _ hsum.symm))).trans h4
  have h5 : (1 / 2 : ℚ) * f (Pi.single 0 1) 0 + 3 / 2 * f (Pi.single 0 1) 1 = 1 := by
    rw [smul_eq_mul, smul_eq_mul] at hcou
    linarith
  have h60 : f (Pi.single 0 1) 0 * (f (Pi.single 0 1) 0 - 1) = 0 := by
    have := congrFun hid 0
    rw [Pi.mul_apply] at this
    linarith
  have h61 : f (Pi.single 0 1) 1 * (f (Pi.single 0 1) 1 - 1) = 0 := by
    have := congrFun hid 1
    rw [Pi.mul_apply] at this
    linarith
  rcases mul_eq_zero.1 h60 with h0' | h0' <;> rcases mul_eq_zero.1 h61 with h1' | h1' <;>
    nlinarith

/-- In every dimension at least two, an algebra on which the colouring theory is based has as
many dimensions as there are colours. -/
theorem finrank_of_isBasedOn_colouringTQFT {m : ℕ} [NeZero m] {k : Type u} [Field k]
    {κ : Type} [Fintype κ] {A : Type*} [CommRing A] [Algebra k A] [Coalgebra k A]
    [FrobeniusAlgebra k A] (h : (colouringTQFT k κ m).IsBasedOn A) :
    Module.finrank k A = Fintype.card κ := by
  obtain ⟨f, -⟩ := exists_algEquiv_of_isBasedOn_colouringTQFT h
  exact f.toLinearEquiv.finrank_eq.symm.trans (Module.finrank_fintype_fun_eq_card k)

/-- **Non-example: the dimension matters.**  In no dimension at least two is the colouring
theory with two colours based on the algebra of functions on three points, whatever its
trace. -/
theorem not_isBasedOn_colouringTQFT_three (m : ℕ) [NeZero m] (C : Coalgebra ℚ (Fin 3 → ℚ))
    (hF : @FrobeniusAlgebra ℚ (Fin 3 → ℚ) _ _ _ C) :
    ¬ @TQFT.IsBasedOn m ℚ _ (colouringTQFT ℚ (Fin 2) m) (Fin 3 → ℚ) _ _ C hF := by
  intro h
  have h1 := @finrank_of_isBasedOn_colouringTQFT m _ ℚ _ (Fin 2) _ (Fin 3 → ℚ) _ _ C hF h
  rw [Module.finrank_fintype_fun_eq_card] at h1
  simp at h1

end Colouring

section TwoDim

variable {k : Type u} [Field k] {Z : TQFT 1 (ModuleCat.{u} k)}
  {A : Type*} [CommRing A] [Algebra k A] [Coalgebra k A] [FrobeniusAlgebra k A]

/-- **Dimension two.**  A two-dimensional theory is based on `A` exactly when the space of the
circle, with the multiplication, unit and trace that the pair of pants, the disc and the cap
give it (`BordismB.TQFT.frobeniusStructure`), is isomorphic to `A` as a Frobenius algebra. -/
theorem isBasedOn_iff_frobeniusStructure :
    Z.IsBasedOn A ↔ ∃ e : Z.obj circle ≃ₗ[k] A,
      (∀ x y : Z.obj circle, e (Z.frobeniusStructure.1 (x ⊗ₜ[k] y)) = e x * e y) ∧
      e (Z.frobeniusStructure.2.1 1) = 1 ∧
      ∀ x : Z.obj circle, Z.frobeniusStructure.2.2 x = Coalgebra.counit (R := k) (e x) := by
  constructor
  · intro h
    obtain ⟨e, hmul, hone, htr⟩ := (isBasedOn_iff isStandardBallMinusTwoBalls_roundPantsBordism
      isStandardBall_roundDisc).1 h
    rw [mk_roundPantsBordism] at hmul
    refine ⟨(Z.toFunctor.mapIso circleSphereIso).toLinearEquiv.trans e, fun x y => ?_, ?_,
      fun x => ?_⟩
    · have key : (Z.map circleSphereIso.hom ⊗ₘ Z.map circleSphereIso.hom) ≫
          μ Z.toFunctor _ _ ≫ Z.map roundPants =
          (μ Z.toFunctor circle circle ≫ Z.map (Hom.mk pants)) ≫ Z.map circleSphereIso.hom := by
        have hr : (circleSphereIso.hom ⊗ₘ circleSphereIso.hom) ≫ roundPants =
            (Hom.mk pants : circle ⊗ circle ⟶ circle) ≫ circleSphereIso.hom := by
          rw [roundPants, ← Category.assoc, tensorHom_comp_tensorHom, Iso.hom_inv_id,
            id_tensorHom_id, Category.id_comp]
        rw [← Category.assoc, μ_natural, Category.assoc, ← Functor.map_comp, hr,
          Functor.map_comp, Category.assoc]
      have h1 := congrArg (fun f => f.hom (x ⊗ₜ[k] y)) key
      exact (congrArg e h1).symm.trans (hmul _ _)
    · have key : ε Z.toFunctor ≫ Z.map (Hom.mk roundDisc :
            𝟙_ (ClosedOrientedManifold 1) ⟶ ClosedOrientedManifold.sphere 1) =
          (ε Z.toFunctor ≫ Z.map (Hom.mk disc)) ≫ Z.map circleSphereIso.hom := by
        rw [mk_roundDisc, Functor.map_comp, Category.assoc]
      have h1 := congrArg (fun f => f.hom (1 : k)) key
      exact (congrArg e h1).symm.trans hone
    · have key : Z.map circleSphereIso.hom ≫ Z.map (Hom.mk roundDisc.reverse :
            ClosedOrientedManifold.sphere 1 ⟶ 𝟙_ (ClosedOrientedManifold 1)) ≫ η Z.toFunctor =
          Z.map (Hom.mk cap) ≫ η Z.toFunctor := by
        rw [mk_reverse_roundDisc, Functor.map_comp, ← Category.assoc, ← Category.assoc,
          ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
      have h1 := congrArg (fun f => f.hom x) key
      exact h1.symm.trans (htr _)
  · rintro ⟨e, hmul, hone, htr⟩
    refine ⟨roundPants, Hom.mk roundDisc, Hom.mk roundDisc.reverse,
      (Z.toFunctor.mapIso circleSphereIso.symm).toLinearEquiv.trans e,
      ⟨roundPantsBordism, roundPantsVal, isStandardBallMinusTwoBalls_roundPantsBordism,
        mk_roundPantsBordism.symm⟩,
      ⟨roundDisc, roundDiscVal, isStandardBall_roundDisc, rfl⟩,
      ⟨roundDisc, roundDiscVal, isStandardBall_roundDisc, rfl⟩, fun x y => ?_, ?_, fun x => ?_⟩
    · have key : (μ Z.toFunctor _ _ ≫ Z.map roundPants) ≫ Z.map circleSphereIso.inv =
          (Z.map circleSphereIso.inv ⊗ₘ Z.map circleSphereIso.inv) ≫
            μ Z.toFunctor circle circle ≫ Z.map (Hom.mk pants) := by
        rw [roundPants, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
          Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
          Category.comp_id, ← Category.assoc, ← μ_natural, Category.assoc]
      have h := congrArg (fun f => f.hom (x ⊗ₜ[k] y)) key
      exact (congrArg e h).trans (hmul _ _)
    · have key : (ε Z.toFunctor ≫ Z.map (Hom.mk roundDisc :
            𝟙_ (ClosedOrientedManifold 1) ⟶ ClosedOrientedManifold.sphere 1)) ≫
            Z.map circleSphereIso.inv =
          ε Z.toFunctor ≫ Z.map (Hom.mk disc) := by
        rw [mk_roundDisc, Functor.map_comp, Category.assoc, Category.assoc, ← Functor.map_comp,
          Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]
      have h := congrArg (fun f => f.hom (1 : k)) key
      exact (congrArg e h).trans hone
    · have key : Z.map (Hom.mk roundDisc.reverse :
            ClosedOrientedManifold.sphere 1 ⟶ 𝟙_ (ClosedOrientedManifold 1)) ≫ η Z.toFunctor =
          Z.map circleSphereIso.inv ≫ Z.map (Hom.mk cap) ≫ η Z.toFunctor := by
        rw [mk_reverse_roundDisc, Functor.map_comp, Category.assoc]
      have h := congrArg (fun f => f.hom x) key
      exact h.trans (htr _)

end TwoDim

end BasedOnSanity

end BordismB
