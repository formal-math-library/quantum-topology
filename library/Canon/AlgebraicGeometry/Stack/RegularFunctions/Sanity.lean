import Canon.AlgebraicGeometry.Stack.RegularFunctions
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.CategoryTheory.IsConnected
import Mathlib.CategoryTheory.SingleObj

/-!
# Tests for the algebra of regular functions on a stack

`CategoryTheory.Pseudofunctor.regularFunctions X` is the algebra of regular functions on a stack
`X` over a scheme `S`, the stack being given by its categories `X(T)` of objects over the schemes
`T` over `S`.  The tests

* spell out membership, also for stacks whose categories `X(T)` are groupoids, where equal values
  are forced exactly on isomorphic objects, and read off the sums, the products and the action of
  the functions on the base value by value;
* compute the algebra for the stack of a scheme `Y` over `S`: a regular function is the pullback
  of one function on `Y`, so that the algebra is `Γ(Y, 𝒪_Y)`; the affine line over the integers
  has the polynomials `ℤ[x]` as regular functions, the point over `S` has `Γ(S, 𝒪_S)`;
* compute it for constant families of categories: with connected value, such as the one-object
  groupoid of a group, all regular functions come from the base, and a disjoint union of copies
  of `S` indexed by `ι` has the families of functions on `S` indexed by `ι`;
* give a family of functions that is not a regular function;
* compare with the regular functions of a set-valued functor on the algebras over a ring `k`:
  on the functor of points of an algebra `A` both constructions give the ring `A`.
-/

noncomputable section

namespace CategoryTheory.Pseudofunctor.RegularFunctionsSanity

open CategoryTheory Bicategory Opposite AlgebraicGeometry

universe u v w

attribute [local instance] overAlgebraGlobalSections

variable {S : Scheme.{u}}

/-! ### Membership and the algebra structure -/

/-- A family of functions is a regular function exactly when it takes equal values on the two
ends of every morphism of every `X(T)` and is compatible with every pullback. -/
theorem mem_regularFunctions_iff (X : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{v, w})
    (φ : ∀ T : Over S, X.obj (.mk (op T)) → Γ(T.left, ⊤)) :
    φ ∈ X.regularFunctions ↔
      (∀ (T : Over S) (ξ ξ' : X.obj (.mk (op T))), Nonempty (ξ ⟶ ξ') → φ T ξ = φ T ξ') ∧
        ∀ (T T' : Over S) (g : T' ⟶ T) (ξ : X.obj (.mk (op T))),
          φ T' ((X.map g.op.toLoc).toFunctor.obj ξ) = g.left.appTop.hom (φ T ξ) :=
  ⟨fun h => ⟨fun T _ _ ⟨f⟩ => h.1 T f, fun _ _ g ξ => h.2 g ξ⟩,
    fun h => ⟨fun T ξ ξ' f => h.1 T ξ ξ' ⟨f⟩, fun T T' g ξ => h.2 T T' g ξ⟩⟩

/-- When the categories `X(T)` are groupoids, as for a stack in groupoids, a family of functions
is a regular function exactly when it takes equal values on isomorphic objects and is compatible
with every pullback. -/
theorem mem_regularFunctions_iff_of_isGroupoid (X : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{v, w})
    [∀ T : Over S, IsGroupoid (X.obj (.mk (op T)))]
    (φ : ∀ T : Over S, X.obj (.mk (op T)) → Γ(T.left, ⊤)) :
    φ ∈ X.regularFunctions ↔
      (∀ (T : Over S) (ξ ξ' : X.obj (.mk (op T))), Nonempty (ξ ≅ ξ') → φ T ξ = φ T ξ') ∧
        ∀ (T T' : Over S) (g : T' ⟶ T) (ξ : X.obj (.mk (op T))),
          φ T' ((X.map g.op.toLoc).toFunctor.obj ξ) = g.left.appTop.hom (φ T ξ) :=
  ⟨fun h => ⟨fun T _ _ ⟨e⟩ => h.1 T e.hom, fun _ _ g ξ => h.2 g ξ⟩,
    fun h => ⟨fun T ξ ξ' f => h.1 T ξ ξ' ⟨asIso f⟩, fun T T' g ξ => h.2 T T' g ξ⟩⟩

/-- The value of regular functions at an object `ξ` of `X(T)`, a morphism of algebras over
`Γ(S, 𝒪_S)` from the regular functions on `X` to the functions on `T`. -/
def eval (X : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{v, w}) (T : Over S) (ξ : X.obj (.mk (op T))) :
    X.regularFunctions →ₐ[Γ(S, ⊤)] Γ(T.left, ⊤) :=
  ((Pi.evalAlgHom Γ(S, ⊤) (fun _ : X.obj (.mk (op T)) => Γ(T.left, ⊤)) ξ).comp
    (Pi.evalAlgHom Γ(S, ⊤) (fun T : Over S => X.obj (.mk (op T)) → Γ(T.left, ⊤)) T)).comp
      X.regularFunctions.val

/-- Regular functions are multiplied value by value. -/
theorem eval_mul (X : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{v, w}) (T : Over S)
    (ξ : X.obj (.mk (op T))) (φ ψ : X.regularFunctions) :
    eval X T ξ (φ * ψ) = eval X T ξ φ * eval X T ξ ψ :=
  rfl

/-- Regular functions are added value by value. -/
theorem eval_add (X : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{v, w}) (T : Over S)
    (ξ : X.obj (.mk (op T))) (φ ψ : X.regularFunctions) :
    eval X T ξ (φ + ψ) = eval X T ξ φ + eval X T ξ ψ :=
  rfl

/-- A function `s` on the base `S` is the regular function whose value at every object over `T`
is the pullback of `s` to `T`. -/
theorem eval_algebraMap (X : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{v, w}) (s : Γ(S, ⊤))
    (T : Over S) (ξ : X.obj (.mk (op T))) :
    eval X T ξ (algebraMap Γ(S, ⊤) X.regularFunctions s) = T.hom.appTop.hom s :=
  rfl

/-- A regular function takes equal values on isomorphic objects. -/
theorem eval_eq_of_iso (X : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{v, w}) (T : Over S)
    {ξ ξ' : X.obj (.mk (op T))} (e : ξ ≅ ξ') (φ : X.regularFunctions) :
    eval X T ξ φ = eval X T ξ' φ :=
  φ.2.1 T e.hom

/-- The value of a regular function at a pullback `g^* ξ` is the pullback along `g` of its value
at `ξ`. -/
theorem eval_pullback (X : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{v, w}) {T T' : Over S}
    (g : T' ⟶ T) (ξ : X.obj (.mk (op T))) (φ : X.regularFunctions) :
    eval X T' ((X.map g.op.toLoc).toFunctor.obj ξ) φ = g.left.appTop.hom (eval X T ξ φ) :=
  φ.2.2 g ξ

/-! ### The stack of a scheme -/

/-- The stack of a scheme `Y` over `S`: over `T` its objects are the morphisms `T ⟶ Y` of schemes
over `S`, with only identity morphisms, and pullback is composition. -/
def ofScheme (Y : Over S) : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u} :=
  (yoneda.obj Y ⋙ typeToCat).toPseudofunctor'

/-- Pullback in the stack of a scheme is composition. -/
theorem ofScheme_map_obj (Y : Over S) {T T' : Over S} (g : T' ⟶ T) (a : T ⟶ Y) :
    ((ofScheme Y).map g.op.toLoc).toFunctor.obj ⟨a⟩ = ⟨g ≫ a⟩ :=
  rfl

/-- The regular function on the stack of `Y` given by a function `s` on `Y`: its value at a
morphism `a : T ⟶ Y` is the pullback of `s` along `a`. -/
def ofSection (Y : Over S) (s : Γ(Y.left, ⊤)) : (ofScheme Y).regularFunctions :=
  ⟨fun _ a => a.as.left.appTop.hom s, fun _ ξ ξ' f => by
    obtain rfl : ξ = ξ' := Discrete.ext (Discrete.eq_of_hom f)
    rfl, fun T T' g ξ => by
    obtain ⟨a⟩ := ξ
    rw [ofScheme_map_obj]
    simp only [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply]⟩

/-- The value of the regular function of a function `s` on `Y` at a morphism `a : T ⟶ Y` is the
pullback of `s` along `a`. -/
theorem eval_ofSection (Y : Over S) (s : Γ(Y.left, ⊤)) {T : Over S} (a : T ⟶ Y) :
    eval (ofScheme Y) T ⟨a⟩ (ofSection Y s) = a.left.appTop.hom s :=
  rfl

/-- A regular function on the stack of a scheme `Y` is the pullback of its value at the identity
of `Y`. -/
theorem eval_ofScheme (Y : Over S) (φ : (ofScheme Y).regularFunctions) {T : Over S} (a : T ⟶ Y) :
    eval (ofScheme Y) T ⟨a⟩ φ = a.left.appTop.hom (eval (ofScheme Y) Y ⟨𝟙 Y⟩ φ) := by
  have h := φ.2.2 a ⟨𝟙 Y⟩
  rw [ofScheme_map_obj, Category.comp_id] at h
  exact h

/-- The regular functions on the stack of a scheme `Y` over `S` are the functions on `Y`: taking
the value at the identity of `Y` is a bijection from the regular functions to `Γ(Y, 𝒪_Y)`, and it
is a morphism of algebras over `Γ(S, 𝒪_S)`. -/
theorem eval_ofScheme_bijective (Y : Over S) :
    Function.Bijective (eval (ofScheme Y) Y ⟨𝟙 Y⟩) := by
  constructor
  · intro φ ψ h
    apply Subtype.ext
    funext T ξ
    obtain ⟨a⟩ := ξ
    have h₁ := eval_ofScheme Y φ a
    have h₂ := eval_ofScheme Y ψ a
    rw [h] at h₁
    exact h₁.trans h₂.symm
  · intro s
    refine ⟨ofSection Y s, ?_⟩
    rw [eval_ofSection]
    simp

/-- The scheme `S` over itself, the final scheme over `S`. -/
abbrev base (S : Scheme.{u}) : Over S :=
  Over.mk (𝟙 S)

/-- The structure morphism of `T`, as a morphism to the final scheme over `S`. -/
abbrev toBase (T : Over S) : T ⟶ base S :=
  Over.homMk T.hom

/-- The point over `S`, the stack of `S` itself, has the functions on `S` as regular
functions. -/
theorem algebraMap_ofScheme_base_bijective :
    Function.Bijective (algebraMap Γ(S, ⊤) (ofScheme (base S)).regularFunctions) := by
  have h := eval_ofScheme_bijective (base S)
  have hc : ∀ s : Γ(S, ⊤), eval (ofScheme (base S)) (base S) ⟨𝟙 _⟩
      (algebraMap Γ(S, ⊤) (ofScheme (base S)).regularFunctions s) = s := fun s => by
    change (𝟙 S : S ⟶ S).appTop.hom s = s
    simp
  constructor
  · intro s t hst
    rw [← hc s, ← hc t, hst]
  · intro φ
    exact ⟨eval (ofScheme (base S)) (base S) ⟨𝟙 _⟩ φ, h.1 (hc _)⟩

/-- The ring of global functions of the spectrum of a ring `A` is `A`. -/
def globalSectionsSpecEquiv (A : Type u) [CommRing A] : Γ(Spec (.of A), ⊤) ≃+* A :=
  (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv

/-- The regular functions on the stack of an affine scheme `Spec A` over an affine base `Spec R`
form the ring `A`. -/
theorem nonempty_ringEquiv_ofScheme_spec (R A : Type u) [CommRing R] [CommRing A] (f : R →+* A) :
    Nonempty ((ofScheme (Over.mk (Spec.map (CommRingCat.ofHom f)))).regularFunctions ≃+* A) :=
  ⟨((RingEquiv.ofBijective (eval _ _ _)
    (eval_ofScheme_bijective (Over.mk (Spec.map (CommRingCat.ofHom f)))))).trans
      (globalSectionsSpecEquiv A)⟩

/-- The regular functions on the affine line over the integers, as a stack over `Spec ℤ`, are the
polynomials in one variable with integer coefficients. -/
theorem nonempty_ringEquiv_affineLine :
    Nonempty ((ofScheme (Over.mk (Spec.map (CommRingCat.ofHom
      (algebraMap ℤ (Polynomial ℤ)))))).regularFunctions ≃+* Polynomial ℤ) :=
  nonempty_ringEquiv_ofScheme_spec ℤ (Polynomial ℤ) _

/-! ### Constant families of categories -/

/-- The constant family of categories with value `K`: over every `T` the objects and morphisms
are those of `K`, and every pullback is the identity. -/
def const (S : Scheme.{u}) (K : Type w) [Category.{v} K] :
    LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{v, w} :=
  ((Functor.const (Over S)ᵒᵖ).obj (Cat.of K)).toPseudofunctor'

/-- A regular function on a constant family is determined by its values over `S`: the value at
an object `x` over `T` is the pullback of the value at `x` over `S`. -/
theorem eval_const (K : Type w) [Category.{v} K] (φ : (const S K).regularFunctions) (T : Over S)
    (x : K) : eval (const S K) T x φ = T.hom.appTop.hom (eval (const S K) (base S) x φ) :=
  φ.2.2 (toBase T) x

/-- On a constant family with connected value, for instance the one-object groupoid of a group,
the regular functions are the functions on the base `S`: the automorphisms of the objects do not
enlarge the algebra, and objects joined by morphisms are not told apart. -/
theorem algebraMap_const_bijective (K : Type w) [Category.{v} K] [IsConnected K] :
    Function.Bijective (algebraMap Γ(S, ⊤) (const S K).regularFunctions) := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty K)
  constructor
  · intro s t h
    have h' : (𝟙 S : S ⟶ S).appTop.hom s = (𝟙 S : S ⟶ S).appTop.hom t :=
      congrArg (eval (const S K) (base S) x₀) h
    simpa using h'
  · intro φ
    refine ⟨eval (const S K) (base S) x₀ φ, Subtype.ext ?_⟩
    funext T x
    have h₁ : eval (const S K) (base S) x φ = eval (const S K) (base S) x₀ φ :=
      constant_of_preserves_morphisms (fun y : K => eval (const S K) (base S) y φ)
        (fun _ _ f => φ.2.1 (base S) f) x x₀
    have h₂ := eval_const K φ T x
    rw [h₁] at h₂
    exact h₂.symm

/-- The family of trivial torsors under a group `G` with their automorphisms, one object over
every `T` with automorphism group `G`, has only the functions on the base `S` as regular
functions. -/
theorem algebraMap_const_singleObj_bijective (G : Type w) [Group G] :
    Function.Bijective (algebraMap Γ(S, ⊤) (const S (SingleObj G)).regularFunctions) :=
  haveI : Nonempty (SingleObj G) := ⟨SingleObj.star G⟩
  haveI : IsConnected (SingleObj G) :=
    IsConnected.of_constant_of_preserves_morphisms fun _ _ _ _ => rfl
  algebraMap_const_bijective (SingleObj G)

/-- On a constant family with value a set `ι` of objects without morphisms between them, a
disjoint union of copies of `S`, the regular functions are the families of functions on `S`
indexed by `ι`. -/
theorem eval_const_discrete_bijective (ι : Type w) :
    Function.Bijective fun (φ : (const S (Discrete ι)).regularFunctions) (i : ι) =>
      eval (const S (Discrete ι)) (base S) ⟨i⟩ φ := by
  constructor
  · intro φ ψ h
    apply Subtype.ext
    funext T x
    have h₁ := eval_const (Discrete ι) φ T x
    have h₂ := eval_const (Discrete ι) ψ T x
    have h₃ : eval (const S (Discrete ι)) (base S) x φ =
        eval (const S (Discrete ι)) (base S) x ψ := congrFun h x.as
    rw [h₃] at h₁
    exact h₁.trans h₂.symm
  · intro s
    refine ⟨⟨fun T x => T.hom.appTop.hom (s x.as), fun T ξ ξ' f => ?_, fun T T' g x => ?_⟩, ?_⟩
    · obtain rfl : ξ = ξ' := Discrete.ext (Discrete.eq_of_hom f)
      rfl
    · change T'.hom.appTop.hom (s x.as) = g.left.appTop.hom (T.hom.appTop.hom (s x.as))
      rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Scheme.Hom.comp_appTop, Over.w]
    · funext i
      change (𝟙 S : S ⟶ S).appTop.hom (s i) = s i
      simp

/-! ### A family that is not a regular function -/

open Classical in
/-- A family of functions that is not a regular function: on the point over `Spec ℤ`, the stack
of `Spec ℤ` over itself, the family with value `1` on the schemes whose ring of global functions
is a domain and `0` on the others is not compatible with the pullback from `Spec ℤ` to
`Spec (ℤ × ℤ)`. -/
theorem domainIndicator_notMem :
    (fun (T : Over (Spec (.of ℤ))) (_ : (ofScheme (base (Spec (.of ℤ)))).obj (.mk (op T))) =>
      if IsDomain Γ(T.left, ⊤) then (1 : Γ(T.left, ⊤)) else 0) ∉
        (ofScheme (base (Spec (.of ℤ)))).regularFunctions := by
  rintro ⟨-, h⟩
  let T : Over (Spec (.of ℤ)) := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℤ (ℤ × ℤ))))
  have hd : IsDomain Γ((base (Spec (.of ℤ))).left, ⊤) :=
    (globalSectionsSpecEquiv ℤ).toMulEquiv.isDomain
  have hn : ¬ IsDomain Γ(T.left, ⊤) := fun hT => by
    have : IsDomain Γ(Spec (.of (ℤ × ℤ)), ⊤) := hT
    have : IsDomain (ℤ × ℤ) := (globalSectionsSpecEquiv (ℤ × ℤ)).symm.toMulEquiv.isDomain
    have h0 : ((1 : ℤ), (0 : ℤ)) * ((0 : ℤ), (1 : ℤ)) = 0 := by simp
    rcases mul_eq_zero.mp h0 with h1 | h1 <;> simp [Prod.ext_iff] at h1
  have hnt : Nontrivial Γ(T.left, ⊤) := (globalSectionsSpecEquiv (ℤ × ℤ)).toEquiv.nontrivial
  have h' := h (toBase T) ⟨𝟙 _⟩
  simp only [if_pos hd, if_neg hn, map_one] at h'
  exact zero_ne_one h'

/-! ### Comparison with the regular functions of a functor on algebras -/

end CategoryTheory.Pseudofunctor.RegularFunctionsSanity

end
