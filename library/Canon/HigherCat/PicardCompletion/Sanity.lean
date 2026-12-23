import Canon.HigherCat.PicardCompletion
import Canon.HigherCat.Gamma.Witnesses.GammaNerve
import Canon.HigherCat.GammaComplete.Sanity
import Canon.HigherCat.InvertibleTheory.Sanity
import Canon.HigherCat.PicardCompletion.Witnesses.IdempotentMonoid
import Canon.HigherCat.PicardSubgroupoid.Sanity
import Canon.HigherCat.WeakEquivalence.Sanity
import Canon.HigherCat.CoherentNat.Sanity
import Canon.Lemmas.HigherCat.CoherentNat
import Canon.Lemmas.HigherCat.DeloopGammaMonoidal
import Canon.Lemmas.HigherCat.GammaMonoidFunctor
import Canon.Lemmas.HigherCat.OrderedGammaExtComplete
import Canon.Lemmas.HigherCat.UnitEndomorphisms
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# Tests for higher Picard groupoids and Picard completions

* A symmetric monoidal complete n-fold Segal space is a higher Picard groupoid exactly when its
  identity is an invertible theory, exactly when its maximal Picard subgroupoid is all of it.
* The `Γ`-object of a commutative monoid is one exactly when the monoid is a group, in any
  number of directions: the integers are one, the natural numbers are not. A partially ordered
  commutative monoid is one exactly when it is a group and the order is equality: the integers
  with their order have all objects invertible and are not one, also when identity 2-morphisms
  are added.
* The identity of a symmetric monoidal complete n-fold Segal space is a completion exactly when
  it is a higher Picard groupoid. A map into a completion composes with it to a completion
  exactly when it is itself one, so completing again changes nothing.
* An abelian group as a groupoid with one object is a higher Picard groupoid; for the group with
  two elements it has an invertible 1-morphism that is no identity.
* Through a completion every functor into a higher Picard groupoid factors up to homotopy, in
  only one way, and every theory out of a completion is invertible.
* Neither the identity nor the constant functor at a point is a completion functor, and a
  completion functor retracts onto each higher Picard groupoid.
* A monoid of two elements with the unit and an absorbing element is no higher Picard groupoid
  and its completion is the point, by a map that is no bijection on objects: absorption makes
  every object trivial once it has an inverse.
* The natural numbers are not completed by the map to a point: the inclusion in the integers
  does not factor through it. Against every abelian group their inclusion in the integers has
  the universal property of a completion.
-/

namespace HigherCat

namespace PicardCompletionSanity

open CategoryTheory Simplicial Opposite MonoidalCategory InvertibleTheorySanity

universe u

variable {n : ℕ}

section General

variable {A B B' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- A higher Picard groupoid is a symmetric monoidal complete n-fold Segal space whose identity
theory is invertible. -/
theorem isHigherPicardGroupoid_iff_isInvertibleTheory_id :
    IsHigherPicardGroupoid B ↔ IsSymmetricMonoidalComplete B ∧
      symmMonoidalFun.IsInvertibleTheory (symmMonoidalFun.ofNatTrans (𝟙 B)) := by
  rw [isInvertibleTheory_id_iff]
  rfl

/-- A higher Picard groupoid is a symmetric monoidal complete n-fold Segal space whose maximal
Picard subgroupoid is everything. -/
theorem isHigherPicardGroupoid_iff_isIso_inclusion :
    IsHigherPicardGroupoid B ↔
      IsSymmetricMonoidalComplete B ∧ IsIso (picardSubgroupoid.inclusion B) := by
  rw [PicardSubgroupoidSanity.isIso_inclusion_iff]
  rfl

/-- Restriction along an identity changes nothing. -/
theorem restrictAlong_id (Q : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    symmMonoidalFun.restrictAlong (𝟙 A) Q = 𝟙 _ := by
  unfold symmMonoidalFun.restrictAlong
  rw [CategoryTheory.Functor.map_id, MonoidalCategory.id_whiskerRight]
  exact coherentNat.precomp_id _ _

/-- Restriction along a composite is the composite of the restrictions, in the other order. -/
theorem restrictAlong_comp (η : A ⟶ B) (φ : B ⟶ B')
    (Q : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    symmMonoidalFun.restrictAlong (η ≫ φ) Q =
      symmMonoidalFun.restrictAlong φ Q ≫ symmMonoidalFun.restrictAlong η Q := by
  unfold symmMonoidalFun.restrictAlong
  rw [Functor.map_comp, MonoidalCategory.comp_whiskerRight]
  exact coherentNat.precomp_comp _ _ _

/-- The identity is a completion exactly for higher Picard groupoids. -/
theorem isPicardCompletion_id_iff :
    IsPicardCompletion (𝟙 A) ↔ IsHigherPicardGroupoid A :=
  ⟨fun h => h.2.1, fun h => ⟨h.1, h, fun Q _ =>
    (restrictAlong_id (A := A) Q).symm ▸ isWeakEquivalence_id _⟩⟩

/-- After a completion `η`, a map `φ` gives a completion exactly when it is one: completing
again changes nothing, and two completions that a map compares are equivalent for every higher
Picard groupoid. -/
theorem isPicardCompletion_comp_iff {η : A ⟶ B} (hη : IsPicardCompletion η) (φ : B ⟶ B') :
    IsPicardCompletion (η ≫ φ) ↔ IsPicardCompletion φ :=
  ⟨fun h => ⟨hη.2.1.1, h.2.1, fun Q hQ =>
      IsWeakEquivalence.of_comp_right (hη.2.2 Q hQ)
        (restrictAlong_comp η φ Q ▸ h.2.2 Q hQ)⟩,
    fun h => ⟨hη.1, h.2.1, fun Q hQ =>
      (restrictAlong_comp η φ Q).symm ▸ (h.2.2 Q hQ).comp (hη.2.2 Q hQ)⟩⟩

/-- Into a higher Picard groupoid, every functor out of `A` factors through a completion of `A`
up to homotopy and the factorisation is unique up to homotopy. -/
theorem bijective_mapπ₀_restrictAlong {η : A ⟶ B} (hη : IsPicardCompletion η)
    {Q : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (hQ : IsHigherPicardGroupoid Q) :
    Function.Bijective (SSet.mapπ₀ (symmMonoidalFun.restrictAlong η Q)) :=
  bijective_mapπ₀_of_isWeakEquivalence (hη.2.2 Q hQ)

/-- Every field theory with values in the target of a completion is invertible. -/
theorem isInvertibleTheory_of_isPicardCompletion {η : A ⟶ B} (hη : IsPicardCompletion η)
    {A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (Z : (symmMonoidalFun A' B).Obj) :
    symmMonoidalFun.IsInvertibleTheory Z :=
  isInvertibleTheory_of_forall hη.2.1.2.1 hη.2.1.2.2 Z

end General

section Monoid

/-- The `Γ`-object of a commutative monoid, with only identity morphisms, is a higher Picard
groupoid exactly when every element has an inverse. -/
theorem isHigherPicardGroupoid_gammaConst_iff (M : Type u) [AddCommMonoid M] :
    IsHigherPicardGroupoid ((gammaConst n).obj (AddCommMonCat.of M)) ↔
      ∀ a : M, IsAddUnit a := by
  constructor
  · intro h a
    exact (isInvertibleObj_gammaConst_iff M _).1 (h.2.1 (gammaConst.ofElement n _ a))
  · exact fun h => ⟨GammaCompleteSanity.isSymmetricMonoidalComplete_monoidGamma n M,
      fun x => (isInvertibleObj_gammaConst_iff M x).2 (h _),
      fun j _ _ e => isInvertible_cellLine_gammaConst M j e⟩

/-- The integers are a higher Picard groupoid, and their identity is a completion. -/
theorem isHigherPicardGroupoid_int (n : ℕ) :
    IsHigherPicardGroupoid ((gammaConst n).obj (AddCommMonCat.of ℤ)) ∧
      IsPicardCompletion (𝟙 ((gammaConst n).obj (AddCommMonCat.of ℤ))) :=
  have h := (isHigherPicardGroupoid_gammaConst_iff (n := n) ℤ).2 AddGroup.isAddUnit
  ⟨h, isPicardCompletion_id_iff.2 h⟩

/-- The natural numbers are not a higher Picard groupoid, and they are not their own
completion. -/
theorem not_isHigherPicardGroupoid_nat (n : ℕ) :
    ¬ IsHigherPicardGroupoid ((gammaConst n).obj (AddCommMonCat.of ℕ)) ∧
      ¬ IsPicardCompletion (𝟙 ((gammaConst n).obj (AddCommMonCat.of ℕ))) :=
  have h : ¬ IsHigherPicardGroupoid ((gammaConst n).obj (AddCommMonCat.of ℕ)) := fun h =>
    not_isInvertibleTheory_id_gammaConst_nat n
      (isHigherPicardGroupoid_iff_isInvertibleTheory_id.1 h).2
  ⟨h, fun h' => h (isPicardCompletion_id_iff.1 h')⟩

/-- The map of the natural numbers to a point is not a completion, although its target is a
higher Picard groupoid: the inclusion in the integers does not factor through it. -/
theorem not_isPicardCompletion_nat_to_punit (n : ℕ) :
    IsHigherPicardGroupoid ((gammaConst n).obj (AddCommMonCat.of PUnit.{1})) ∧
      ¬ IsPicardCompletion ((gammaConst n).map
        (AddCommMonCat.ofHom (0 : ℕ →+ PUnit.{1}))) := by
  refine ⟨(isHigherPicardGroupoid_gammaConst_iff _).2 AddGroup.isAddUnit, fun h => ?_⟩
  set ι := (gammaConst n).map (AddCommMonCat.ofHom (Nat.castAddMonoidHom ℤ))
  obtain ⟨c, hc⟩ := (bijective_mapπ₀_restrictAlong h (isHigherPicardGroupoid_int n).1).2
    (SSet.π₀.mk (symmMonoidalFun.ofNatTrans ι))
  obtain ⟨Z, rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk] at hc
  let p : ℕ → (((gammaConst n).obj (AddCommMonCat.of ℕ)).obj (1 : ℕ)).Obj := fun a =>
    gammaConst.ofElement n (op (zeroIndex n)) a
  let ev := fun a => symmMonoidalFun.evalAt ((gammaConst n).obj (AddCommMonCat.of ℤ))
    (A := (gammaConst n).obj (AddCommMonCat.of ℕ)) (op (zeroIndex n)) (p a)
  have key : ∀ a : ℕ, SSet.π₀.mk ((ev a).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans ι)) =
      SSet.π₀.mk ((ev 0).app (op ⦋0⦌) ((symmMonoidalFun.restrictAlong
        ((gammaConst n).map (AddCommMonCat.ofHom (0 : ℕ →+ PUnit.{1})))
        ((gammaConst n).obj (AddCommMonCat.of ℤ))).app (op ⦋0⦌) Z)) := by
    intro a
    have e := congrArg (SSet.mapπ₀ (ev a)) hc
    simp only [SSet.mapπ₀_mk] at e
    refine e.symm.trans (congrArg SSet.π₀.mk ?_)
    have hev : ∀ b, (ev b).app (op ⦋0⦌) _ = _ := fun b => congrArg (fun t => t.app (op ⦋0⦌) Z)
      (MonoidalFunSanity.precomp_evalAt (B := (gammaConst n).obj (AddCommMonCat.of ℤ))
        ((gammaConst n).map (AddCommMonCat.ofHom (0 : ℕ →+ PUnit.{1}))) (op (zeroIndex n)) (p b))
    refine (hev a).trans (Eq.trans ?_ (hev 0).symm)
    exact congrArg (fun q => (symmMonoidalFun.evalAt _ (op (zeroIndex n)) q).app (op ⦋0⦌) Z)
      (funext fun _ => Subsingleton.elim (α := PUnit.{1}) _ _)
  have e : gammaConst.toElement ((ev 1).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans ι)) =
      gammaConst.toElement ((ev 0).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans ι)) :=
    congrArg (fun c => gammaConst.toElement (π₀DiscreteEquiv _ c)) ((key 1).trans (key 0).symm)
  rw [MonoidalFunSanity.evalAt_ofNatTrans, MonoidalFunSanity.evalAt_ofNatTrans] at e
  change ((1 : ℕ) : ℤ) = ((0 : ℕ) : ℤ) at e
  omega

/-- A simplex of coherent transformations into discrete simplicial sets is the degenerate
simplex at its vertex `0`. -/
theorem map_const_map_const {D : Type} [SmallCategory D] {F G : D ⥤ SSet.{0}} {V : D → Type}
    (hV : ∀ d, G.obj d = discrete.obj (V d)) {m : ℕ} (φ : (coherentNat F G).obj (op ⦋m⦌)) :
    (coherentNat F G).map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op
      ((coherentNat F G).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op φ) = φ := by
  rw [← Functor.map_comp_apply, ← op_comp]
  refine Subtype.ext (CoherentFamily.ext_of_evalAt_of_eq_discrete hV
    ((φ.2).comap _) φ.2 fun d x => (φ.1.evalAt_comap d x _).trans ?_)
  have key : ∀ {Z : SSet.{0}} {S : Type}, Z = discrete.obj S → ∀ f : Δ[m] ⟶ Z,
      SSet.stdSimplex.map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋m⦌ 0) ≫ f =
        f := by
    rintro _ S rfl f
    refine CoherentNatSanity.discrete_hom_ext_of_vertex (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0) ?_
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) ?_)
    exact ((Functor.map_comp SSet.stdSimplex _ _).symm.trans (congrArg _
      (SimplexCategory.Hom.ext_zero_left _ _ rfl)))
  exact key (hV d) _

/-- The value at `a` of a functor between the `Γ`-objects of monoids is its evaluation at the
object `a`. -/
theorem functorValue_eq_evalAt {M N : Type} [AddCommMonoid M] [AddCommMonoid N]
    (Z : (symmMonoidalFun ((gammaConst n).obj (AddCommMonCat.of M))
      ((gammaConst n).obj (AddCommMonCat.of N))).Obj) (a : M) :
    gammaConst.functorValue Z a =
      gammaConst.toElement ((symmMonoidalFun.evalAt ((gammaConst n).obj (AddCommMonCat.of N))
        (op (zeroIndex n)) (gammaConst.ofElement n (op (zeroIndex n)) a)).app (op ⦋0⦌) Z) := by
  unfold gammaConst.functorValue
  rw [symmMonoidalFun.evalObj_eq]
  rfl

/-- Restriction along a homomorphism of monoids composes the homomorphism of a functor with
it. -/
theorem functorHom_restrictAlong {M M' N : Type} [AddCommMonoid M] [AddCommMonoid M']
    [AddCommMonoid N] (f : M' →+ M)
    (Z : (symmMonoidalFun ((gammaConst n).obj (AddCommMonCat.of M))
      ((gammaConst n).obj (AddCommMonCat.of N))).Obj) :
    gammaConst.functorHom ((symmMonoidalFun.restrictAlong
      ((gammaConst n).map (AddCommMonCat.ofHom f))
      ((gammaConst n).obj (AddCommMonCat.of N))).app (op ⦋0⦌) Z) =
        (gammaConst.functorHom Z).comp f := by
  refine AddMonoidHom.ext fun a => ?_
  have happ : ∀ {L : Type} [AddCommMonoid L]
      (W : (symmMonoidalFun ((gammaConst n).obj (AddCommMonCat.of L))
        ((gammaConst n).obj (AddCommMonCat.of N))).Obj) (b : L),
      gammaConst.functorHom W b = gammaConst.functorValue W b := fun W b => rfl
  refine ((happ _ a).trans (functorValue_eq_evalAt _ a)).trans (Eq.trans ?_
    ((AddMonoidHom.comp_apply _ _ a).trans ((happ Z (f a)).trans
      (functorValue_eq_evalAt Z (f a)))).symm)
  have e := congrArg (fun t => t.app (op ⦋0⦌) Z)
    (MonoidalFunSanity.precomp_evalAt (B := (gammaConst n).obj (AddCommMonCat.of N))
      ((gammaConst n).map (AddCommMonCat.ofHom f)) (op (zeroIndex n))
      (gammaConst.ofElement n (op (zeroIndex n)) a))
  have e1 : (((((gammaConst n).map (AddCommMonCat.ofHom f)).app (1 : ℕ)).app (op (zeroIndex n))).app
      (op ⦋0⦌)) (gammaConst.ofElement n (op (zeroIndex n)) a) =
      gammaConst.ofElement n (op (zeroIndex n)) (f a) := rfl
  rw [e1] at e
  exact congrArg gammaConst.toElement e

/-- Into the `Γ`-object of an abelian group `N`, restriction of symmetric monoidal functors
along the inclusion of the natural numbers in the integers is a weak homotopy equivalence: a
homomorphism `ℕ →+ N` extends uniquely to the integers. -/
theorem isWeakEquivalence_restrictAlong_natCast (n : ℕ) (N : Type) [AddCommGroup N] :
    IsWeakEquivalence (symmMonoidalFun.restrictAlong
      ((gammaConst n).map (AddCommMonCat.ofHom (Nat.castAddMonoidHom ℤ)))
      ((gammaConst n).obj (AddCommMonCat.of N))) := by
  set r := symmMonoidalFun.restrictAlong
    ((gammaConst n).map (AddCommMonCat.ofHom (Nat.castAddMonoidHom ℤ)))
    ((gammaConst n).obj (AddCommMonCat.of N))
  have hr : ∀ Z, gammaConst.functorHom (r.app (op ⦋0⦌) Z) =
      (gammaConst.functorHom Z).comp (Nat.castAddMonoidHom ℤ) :=
    functorHom_restrictAlong _
  have hinj : ∀ {L : Type} [AddCommMonoid L], Function.Injective
      (gammaConst.functorHom (n := n) (M := L) (N := N)) :=
    fun {L} _ => gammaConst.functorEquiv.injective
  have hsurj : ∀ {L : Type} [AddCommMonoid L], Function.Surjective
      (gammaConst.functorHom (n := n) (M := L) (N := N)) :=
    fun {L} _ => gammaConst.functorEquiv.surjective
  have h0 : Function.Bijective (r.app (op ⦋0⦌)) := by
    refine ⟨fun Z Z' h => hinj (AddMonoidHom.ext_int ?_), fun W => ?_⟩
    · exact DFunLike.congr_fun ((hr Z).symm.trans ((congrArg _ h).trans (hr Z'))) 1
    · obtain ⟨Z, hZ⟩ := hsurj (zmultiplesHom N (gammaConst.functorHom W 1))
      refine ⟨Z, hinj ((hr Z).trans (AddMonoidHom.ext_nat ?_))⟩
      rw [hZ]
      simp
  have deg : ∀ (M : Type) [AddCommMonoid M] {m : ℕ}
      (φ : (symmMonoidalFun ((gammaConst n).obj (AddCommMonCat.of M))
        ((gammaConst n).obj (AddCommMonCat.of N))).core.obj (op ⦋m⦌)), _ :=
    fun M _ m φ => map_const_map_const (V := fun d => Fin (show ℕ from d.1) → N) (fun _ => rfl) φ
  have : ∀ Δ, IsIso (r.app Δ) := by
    intro Δ
    induction Δ using Opposite.rec with | _ Δ
    induction Δ using SimplexCategory.rec with | _ m
    rw [isIso_iff_bijective]
    refine ⟨fun φ ψ h => ?_, fun ψ => ?_⟩
    · rw [← deg ℤ φ, ← deg ℤ ψ]
      congr 1
      refine h0.1 ((NatTrans.naturality_apply r _ φ).trans ?_)
      exact (congrArg _ h).trans (NatTrans.naturality_apply r _ ψ).symm
    · obtain ⟨Z, hZ⟩ := h0.2 ((symmMonoidalFun ((gammaConst n).obj (AddCommMonCat.of ℕ))
        ((gammaConst n).obj (AddCommMonCat.of N))).core.map
          (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op ψ)
      refine ⟨(symmMonoidalFun ((gammaConst n).obj (AddCommMonCat.of ℤ))
        ((gammaConst n).obj (AddCommMonCat.of N))).core.map
          (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op Z, ?_⟩
      rw [NatTrans.naturality_apply, hZ]
      exact deg ℕ ψ
  have := NatIso.isIso_of_isIso_app r
  exact isWeakEquivalence_iso (asIso r)

/-- The monoid with a unit and an absorbing element, written additively, is no higher Picard
groupoid, and its map to the point, which is not injective on objects, exhibits the point as its
completion. So a completion need not be an equivalence, and an object without inverse is
trivialised in it. -/
theorem isPicardCompletion_absorbing :
    ¬ IsHigherPicardGroupoid ((gammaConst 0).obj (AddCommMonCat.of (Additive (ZMod 2)))) ∧
      IsPicardCompletion ((gammaConst 0).map
        (AddCommMonCat.ofHom (0 : Additive (ZMod 2) →+ PUnit.{1}))) ∧
      ¬ Function.Injective ((0 : Additive (ZMod 2) →+ PUnit.{1})) := by
  refine ⟨fun h => ?_, isPicardCompletion_toPUnit_of_add_self (by decide),
    fun h => absurd (h (a₁ := Additive.ofMul 0) (a₂ := Additive.ofMul 1) rfl) (by decide)⟩
  have h0 := (isHigherPicardGroupoid_gammaConst_iff _).1 h (Additive.ofMul (0 : ZMod 2))
  obtain ⟨b, hb⟩ := h0.exists_neg
  exact absurd hb (by revert b; decide)

end Monoid

section Ordered

/-- A partially ordered commutative monoid, as a symmetric monoidal category, is a higher Picard
groupoid exactly when every element has an inverse and only equal elements are related. -/
theorem isHigherPicardGroupoid_orderedGamma_iff (M : Type u) [CommMonoid M] [Preorder M]
    [MulLeftMono M] :
    IsHigherPicardGroupoid (orderedGamma M) ↔
      (∀ x : M, ∃ y : M, x * y = 1) ∧ ∀ x y : M, x ≤ y → x = y := by
  rw [isHigherPicardGroupoid_iff_isInvertibleTheory_id, isInvertibleTheory_id_orderedGamma_iff,
    GammaCompleteSanity.isSymmetricMonoidalComplete_orderedGamma_iff]
  refine ⟨fun ⟨h1, h2, h3⟩ => ⟨fun x => ?_, fun x y h => h1 x y h (h3 x y h)⟩,
    fun ⟨h2, h3⟩ => ⟨fun x y h _ => h3 x y h, fun x => ?_, fun x y h => (h3 x y h).ge⟩⟩
  · obtain ⟨y, hy, hy'⟩ := h2 x
    exact ⟨y, h1 _ _ hy hy'⟩
  · obtain ⟨y, hy⟩ := h2 x
    exact ⟨y, hy.le, hy.ge⟩

/-- The integers with their order: symmetric monoidal and complete, every object invertible,
and not a higher Picard groupoid, for the morphism `0 ≤ 1` is not invertible; the identity is
not a completion. -/
theorem not_isHigherPicardGroupoid_orderedGamma_int :
    (∀ x : ((orderedGamma (Multiplicative ℤ)).obj (1 : ℕ)).Obj,
        IsInvertibleObj (orderedGamma (Multiplicative ℤ)) x) ∧
      IsSymmetricMonoidalComplete (orderedGamma (Multiplicative ℤ)) ∧
        ¬ IsPicardCompletion (𝟙 (orderedGamma (Multiplicative ℤ))) := by
  refine ⟨fun x => ?_,
    (GammaCompleteSanity.isSymmetricMonoidalComplete_orderedGamma_iff _).2
      fun _ _ h h' => le_antisymm h h', fun h => ?_⟩
  · rw [← orderedGamma.object_element x]
    exact isInvertibleObj_orderedGamma_of_mul_eq_one (mul_inv_cancel _)
  · exact not_isInvertibleTheory_id_orderedGamma_int
      (isHigherPicardGroupoid_iff_isInvertibleTheory_id.1 (isPicardCompletion_id_iff.1 h)).2

/-- The integers with their order and only identity 2-morphisms: a symmetric monoidal complete
2-fold Segal space whose objects and 2-morphisms are invertible, and not a higher Picard
groupoid, for the 1-morphism `0 ≤ 1` is not invertible. -/
theorem not_isHigherPicardGroupoid_orderedGammaExt_int :
    IsSymmetricMonoidalComplete (orderedGammaExt (Multiplicative ℤ)) ∧
      ¬ IsHigherPicardGroupoid (orderedGammaExt (Multiplicative ℤ)) :=
  ⟨isSymmetricMonoidalComplete_orderedGammaExt _ fun _ _ h h' => le_antisymm h h',
    fun h => not_isInvertibleTheory_id_orderedGammaExt_int
      (isHigherPicardGroupoid_iff_isInvertibleTheory_id.1 h).2⟩

end Ordered

section Functor

variable {L : ObjectProperty.FullSubcategory (IsSymmetricMonoidalComplete.{u} (n := n)) ⥤
    SegalGamma ⥤ NUpleSimplicialSpace.{u} n} {η : ObjectProperty.ι _ ⟶ L}

/-- On a higher Picard groupoid the unit of a completion functor has a left inverse up to
homotopy, unique up to homotopy. -/
theorem exists_retraction_of_isPicardCompletionFunctor (h : IsPicardCompletionFunctor L η)
    (A : ObjectProperty.FullSubcategory (IsSymmetricMonoidalComplete.{u} (n := n)))
    (hA : IsHigherPicardGroupoid A.obj) :
    ∃! c, SSet.mapπ₀ (symmMonoidalFun.restrictAlong (η.app A) A.obj) c =
      SSet.π₀.mk (symmMonoidalFun.ofNatTrans (𝟙 A.obj)) :=
  (bijective_mapπ₀_restrictAlong (h A) hA).existsUnique _

/-- A completion functor takes a map to a completion exactly when the map followed by the unit
is one. -/
theorem isPicardCompletion_map_iff (h : IsPicardCompletionFunctor L η)
    {A A' : ObjectProperty.FullSubcategory (IsSymmetricMonoidalComplete.{u} (n := n))}
    (φ : A ⟶ A') :
    IsPicardCompletion (L.map φ) ↔ IsPicardCompletion (φ.hom ≫ η.app A') := by
  rw [← isPicardCompletion_comp_iff (h A), ← η.naturality φ]
  rfl

/-- The identity is not a completion functor: the natural numbers are not a higher Picard
groupoid. -/
theorem not_isPicardCompletionFunctor_id (n : ℕ) :
    ¬ IsPicardCompletionFunctor (ObjectProperty.ι (IsSymmetricMonoidalComplete.{0} (n := n)))
      (𝟙 _) :=
  fun h => (not_isHigherPicardGroupoid_nat n).2 (h
    ⟨_, GammaCompleteSanity.isSymmetricMonoidalComplete_monoidGamma n ℕ⟩)

/-- Although the point is a higher Picard groupoid, the constant functor at it is no completion
functor, whatever its unit. -/
theorem not_isPicardCompletionFunctor_const_punit (n : ℕ)
    (η : ObjectProperty.ι (IsSymmetricMonoidalComplete.{0} (n := n)) ⟶
      (Functor.const _).obj ((gammaConst n).obj (AddCommMonCat.of PUnit.{1}))) :
    ¬ IsPicardCompletionFunctor _ η := by
  intro h
  have e : η.app ⟨(gammaConst n).obj (AddCommMonCat.of ℕ),
      GammaCompleteSanity.isSymmetricMonoidalComplete_monoidGamma n ℕ⟩ =
      (gammaConst n).map (AddCommMonCat.ofHom (0 : ℕ →+ PUnit.{1})) := by
    ext m k l x
    exact funext fun _ => rfl
  exact (not_isPicardCompletion_nat_to_punit n).2 (e ▸ h _)

end Functor

section Groupoid

/-- An abelian group `M` as a symmetric monoidal groupoid with one object: the classification
diagrams of the groupoids with one object on the `m`-tuples of elements of `M`. -/
def groupoidGamma (M : Type u) [AddCommGroup M] : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1 :=
  gammaNerve (gammaMon.obj (AddCommMonCat.of M) ⋙ MonCat.toCat)

/-- An abelian group as a symmetric monoidal groupoid with one object is a higher Picard groupoid:
its one object is the unit and each of its arrows is invertible. -/
theorem isHigherPicardGroupoid_groupoidGamma (M : Type u) [AddCommGroup M] :
    IsHigherPicardGroupoid (groupoidGamma M) := by
  have hseg : ∀ m : ℕ, (Functor.pi' fun β : Fin m =>
      ((gammaMon.obj (AddCommMonCat.of M) ⋙ MonCat.toCat).map
        (SegalGamma.segalMorphism m β)).toFunctor).IsEquivalence := by
    intro m
    have hsur : ∀ X Y, Function.Surjective ((Functor.pi' fun β : Fin m =>
        segalEntry M m β).map (X := X) (Y := Y)) := by
      intro X Y g
      refine ⟨Multiplicative.ofAdd fun β => Multiplicative.toAdd (α := Fin 1 → M) (g β) 0,
        funext fun β => ?_⟩
      refine Multiplicative.toAdd.injective (funext fun j => ?_)
      obtain rfl : j = 0 := Subsingleton.elim _ _
      exact segalEntry_map M m β (x := X) (y := Y) _ 0
    have hinj : ∀ X Y, Function.Injective ((Functor.pi' fun β : Fin m =>
        segalEntry M m β).map (X := X) (Y := Y)) := by
      intro X Y a b h
      refine Multiplicative.toAdd.injective (funext fun β => ?_)
      exact (segalEntry_map M m β a 0).symm.trans
        ((congrArg (fun e => Multiplicative.toAdd (α := Fin 1 → M) (e β) 0) h).trans
          (segalEntry_map M m β b 0))
    have h1 : (Functor.pi' fun β : Fin m => segalEntry M m β).Faithful :=
      ⟨fun {X Y} => hinj X Y⟩
    have h2 : (Functor.pi' fun β : Fin m => segalEntry M m β).Full :=
      ⟨fun {X Y} => hsur X Y⟩
    have h3 : (Functor.pi' fun β : Fin m => segalEntry M m β).EssSurj :=
      ⟨fun Y => ⟨SingleObj.star _, ⟨eqToIso (funext fun _ => rfl)⟩⟩⟩
    show (Functor.pi' fun β : Fin m => segalEntry M m β).IsEquivalence
    exact { }
  refine ⟨⟨isSymmetricMonoidal_gammaNerve _ hseg,
    isCompleteNFoldSegal_gammaNerve_obj _⟩, fun x => ?_, fun j hj hj' f => ?_⟩
  · have hsub : ∀ a b : ((groupoidGamma M).obj (1 : ℕ)).Obj, a = b := fun a b =>
      (isoNervePoint_isoNerveObj (C := SingleObj (Multiplicative (Fin 1 → M))) a).symm.trans
        ((congrArg (isoNervePoint (C := SingleObj (Multiplicative (Fin 1 → M))))
          (Subsingleton.elim (α := SingleObj (Multiplicative (Fin 1 → M))) _ _)).trans
          (isoNervePoint_isoNerveObj (C := SingleObj (Multiplicative (Fin 1 → M))) b))
    have hrefl : ∀ a b : ((groupoidGamma M).obj (1 : ℕ)).Obj,
        IsEquivalentObj ((groupoidGamma M).obj (1 : ℕ)) a b :=
      fun a b => hsub a b ▸ IsEquivalentObj.refl _ a
    exact ⟨x, isoNervePoint (C := SingleObj (Multiplicative (Fin 2 → M))) (SingleObj.star _),
      isoNervePoint (C := SingleObj (Multiplicative (Fin 0 → M))) (SingleObj.star _),
      hrefl _ _, hrefl _ _, hrefl _ _⟩
  · obtain rfl : j = 1 := le_antisymm hj' hj
    exact (isInvertible_isoNerve_iff (SingleObj (Multiplicative (Fin 1 → M))) f).2
      (IsIso.of_groupoid _)

/-- The group with two elements as a groupoid with one object is a higher Picard groupoid with
an invertible 1-morphism that is no identity: invertible is weaker than equal. -/
theorem exists_invertible_ne_degenerate :
    IsHigherPicardGroupoid (groupoidGamma (ZMod 2)) ∧
      ∃ f : ((((groupoidGamma (ZMod 2)).obj (1 : ℕ)).cellLine 1) _⦋1⦌) _⦋0⦌,
        IsInvertible (((groupoidGamma (ZMod 2)).obj (1 : ℕ)).cellLine 1) f ∧
          ∀ x : ((((groupoidGamma (ZMod 2)).obj (1 : ℕ)).cellLine 1) _⦋0⦌) _⦋0⦌,
            f ≠ ((((groupoidGamma (ZMod 2)).obj (1 : ℕ)).cellLine 1).σ 0).app (op ⦋0⦌) x := by
  let C := SingleObj (Multiplicative (Fin 1 → ZMod 2))
  let a : SingleObj.star (Multiplicative (Fin 1 → ZMod 2)) ⟶ SingleObj.star _ :=
    Multiplicative.ofAdd fun _ => 1
  have h := isHigherPicardGroupoid_groupoidGamma (ZMod 2)
  let f := ((isoNerveIncl C).app (op ⦋1⦌)).app (op ⦋0⦌) (ComposableArrows.mk₁ a)
  refine ⟨h, f, h.2.2 1 Nat.one_pos le_rfl f, fun x hx => ?_⟩
  have hxa : (Multiplicative.ofAdd fun _ : Fin 1 => (1 : ZMod 2)) =
      (x.obj 0).of.map (homOfLE (le_refl (0 : Fin 1))) :=
    congrArg (fun y : ((isoNerve C) _⦋1⦌) _⦋0⦌ =>
      ((y.obj 0).of.map (homOfLE (Fin.zero_le (1 : Fin 2))) : Multiplicative (Fin 1 → ZMod 2))) hx
  have h0 : (Multiplicative.ofAdd fun _ : Fin 1 => (1 : ZMod 2)) = 1 :=
    hxa.trans ((x.obj 0).of.map_id 0)
  exact one_ne_zero (congrFun (congrArg Multiplicative.toAdd h0) 0)

end Groupoid

end PicardCompletionSanity

end HigherCat
