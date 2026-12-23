/-
Derived push-forwards do not depend on the resolution.
-/
import Canon.Lemmas.ChainFactorization.DerivedExtension.Universality

/-!
# Independence of the resolution

For a monoidal dg functor with invertible comparison maps the push-forward of a module is the
tensor product of `a ↦ B(f a, b)` with it, and over a field the derived push-forwards along any
two flat resolutions are joined by quasi-isomorphisms.

* `exists_isPushforward_coend`: the tensor product with `B` is the push-forward.
* `IsDerivedPushforward.eqvGen_quasiIso`: independence of the flat resolution.
-/

universe u

noncomputable section

namespace ChainFactorization

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory DerivedExtension

section CommRing

variable {R : Type u} [CommRing R] {A : Type u} [Category.{u} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A] {B : Type u} [Category.{u} B]
  [Preadditive B] [Linear R B] [ChainDGCategory R B] [DGSymmetricMonoidalCategory R B]
  {f : DGSymmetricMonoidalFunctor R A B}

/-- **`B ⊗_A M` is the push-forward**: some push-forward of `M` has at each `b` the tensor
product of `a ↦ B(f a, b)` with `M` as its value, the class of `g ⊗ x` going to `g η(x)`. -/
theorem DerivedExtension.exists_isPushforward_coend (s : Splitting f)
    (M : LeftModule.{u, u, u, u} R A) :
    ∃ (E : LeftModule.{u, u, u, u} R B) (η : M ⟶ (restrict f).obj E), IsPushforward f E η ∧
      ∀ b : B, ∃ e : coendModule (homFunctor f b) M ≃ₗ[R] E.obj b,
        (∀ z, e (coendD (homFunctor f b) M z) = E.d b (e z)) ∧
          ∀ (a : A) (g : f.obj a ⟶ b) (x : M.obj a),
            e (coendClass (homFunctor f b) M a g x) = E.act g (η.app a x) :=
  ⟨_, _, isPushforward_inducedModule s M, fun b =>
    ⟨LinearEquiv.ofBijective _ (bijective_coendToInduced M b), coendToInduced_coendD M b,
      fun a g x => (coendToInduced_class M b a g x).trans (inducedClass_eq_act_unit _ M g x)⟩⟩

end CommRing

variable {R : Type u} [Field R] {A : Type u} [Category.{u} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A] {B : Type u} [Category.{u} B]
  [Preadditive B] [Linear R B] [ChainDGCategory R B] [DGSymmetricMonoidalCategory R B]
  {f : DGSymmetricMonoidalFunctor R A B}

/-- **Independence of the resolution**: given functorial flat resolutions, any two derived
push-forwards of a module are joined by a chain of quasi-isomorphisms. -/
theorem IsDerivedPushforward.eqvGen_quasiIso (s : Splitting f) (Q : FlatResolution R A)
    {N P P' : LeftModule.{u, u, u, u} R A} {p : P ⟶ N} {p' : P' ⟶ N}
    {E E' : LeftModule.{u, u, u, u} R B} {η : P ⟶ (restrict f).obj E}
    {η' : P' ⟶ (restrict f).obj E'} (h : IsDerivedPushforward f p E η)
    (h' : IsDerivedPushforward f p' E' η') :
    Relation.EqvGen (fun X Y => ∃ φ : X ⟶ Y, quasiIso φ) E E' := by
  have key : ∀ {P : LeftModule.{u, u, u, u} R A} {p : P ⟶ N} {E : LeftModule.{u, u, u, u} R B}
      {η : P ⟶ (restrict f).obj E}, IsDerivedPushforward f p E η →
      Relation.EqvGen (fun X Y => ∃ φ : X ⟶ Y, quasiIso φ) E
        (inducedModule s (RelMorphisms.top R A) (Q.functor.obj N)) := by
    rintro P p E η ⟨hflat, hp, hpush⟩
    refine .trans _ _ _ (.symm _ _ (.rel _ _ ⟨pushforwardMap s (Q.ε.app P) ≫
        (pushforwardIso s hpush).hom, ?_⟩))
      (.rel _ _ ⟨pushforwardMap s (Q.functor.map p), quasiIso_pushforwardMap s (Q.isFlat P)
        (Q.isFlat N) (Q.quasiIso_map hp)⟩)
    exact fun b => (quasiIso_pushforwardMap s (Q.isFlat P) hflat (Q.quasiIso_ε P) b).comp
      (quasiIso_of_isIso (pushforwardIso s hpush).hom b)
  exact .trans _ _ _ (key h) (.symm _ _ (key h'))

end ChainFactorization
