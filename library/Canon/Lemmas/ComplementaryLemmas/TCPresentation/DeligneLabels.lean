import Canon.Lemmas.ComplementaryLemmas.TCPresentation.Delooping
import Canon.Lemmas.TensorCat.CommModules.Product
import Canon.Lemmas.TensorCat.Dual.ExternalProduct
import Canon.Lemmas.TensorCat.ProductZero

/-!
# Labels of bimodule categories in a commutative monoid with one object

The clauses of `TensorCat.IsDeligneMonoidal` on products are tried out in the `Γ`-object of a
commutative monoid `M` with one object, whose arrows are the elements of `M`, multiplied by the
addition.

* For a group `M`, one element `x` labels every bimodule category, functor or transformation
  exactly when `x = 0`: the products of morphisms are seen at every level.
* For `t = t + t`, the zero bimodule categories, functors or transformations may be labelled by `t`
  and all others by `0`: a Deligne tensor product is zero exactly when one of its factors is.

## Main results

* `ComplementaryLemmas.TCPresentation.isDeligneSymmetric_iff`, `isDeligneProductTwo_iff`,
  `isDeligneProductThree_iff`: constant labels.
* `ComplementaryLemmas.TCPresentation.isDeligneSymmetric_ite_isZero`, `isDeligneProductTwo_ite_isZero`,
  `isDeligneProductThree_ite_isZero`: labels that tell zero cells from the others.
-/

namespace ComplementaryLemmas.TCPresentation

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace HigherCat.deloopGamma
open TensorCat
open TensorCat.TCPresentation (IsDeligneSymmetric IsDeligneProductTwo IsDeligneProductThree)

universe w

/-- The identity functor of a product of bimodule categories is a product of the identity functors
of the factors, and so are the identity transformations. -/
theorem isProductTransformation_id {k : Type w} [Field k]
    {A₁ A₂ A B₁ B₂ B : FinTensorCat.{w, w, w + 1} k} {M : FinBimodCat k A₁ B₁}
    {N : FinBimodCat k A₂ B₂} {TA : FinTensorCat.Product A₁ A₂ A}
    {TB : FinTensorCat.Product B₁ B₂ B} {P : FinBimodCat k A B}
    (E : FinBimodCat.ExternalProduct M N TA TB P) :
    SubThreeCat.IsProductTransformation E E (fun _ _ => Iso.refl _) (fun _ _ => Iso.refl _)
      (𝟙 (𝟙 M : M ⟶ M)) (𝟙 (𝟙 N : N ⟶ N)) (𝟙 (𝟙 P : P ⟶ P)) := by
  have h : SubThreeCat.IsProductVia E E
      (BimoduleFunctor.id k A₁.carrier B₁.carrier M.carrier : M ⟶ M)
      (BimoduleFunctor.id k A₂.carrier B₂.carrier N.carrier : N ⟶ N)
      (BimoduleFunctor.id k A.carrier B.carrier P.carrier : P ⟶ P) (fun _ _ => Iso.refl _) :=
    ⟨by intros; simp, by intros; simp, by intros; simp⟩
  refine ⟨h, h, fun m n => ?_⟩
  change 𝟙 ((E.functor.obj m).obj n) ≫ 𝟙 _ =
    𝟙 ((E.functor.obj m).obj n) ≫ (E.functor.map (𝟙 m)).app n ≫ (E.functor.obj m).map (𝟙 n)
  simp

section Group

variable {k : Type w} [Field k] {M : Type w} [AddCommGroup M]

/-- In the `Γ`-object of a commutative group with one object, the element `x` labels all bimodule
categories exactly when `x = 0`. -/
theorem isDeligneSymmetric_iff (x : M) :
    IsDeligneSymmetric (k := k) (n := 0) (deloopGamma.obj (AddCommMonCat.of M))
      (fun _ => deloopGamma.point M 1) (fun _ => deloopGamma.arrow M x) ↔ x = 0 := by
  rw [IsDeligneSymmetric, isSymmetricTensorFamily_iff_exists]
  simp only [homEquiv_arrow, homEquiv_idHom]
  constructor
  · rintro ⟨d, h, -⟩
    let T := CommModules.commProduct (Algebra.TensorProduct.rid k k k)
    let R := FinBimodCat.regular (CommModules.commAlg k k)
    obtain ⟨P, ⟨E⟩⟩ := FinBimodCat.exists_externalProduct R R T T
    have h1 := h (τ := ⟨_, _, _, T⟩) (τ' := ⟨_, _, _, T⟩) ⟨R, R, P, E⟩
    linear_combination (norm := abel) h1
  · rintro rfl
    exact ⟨fun _ => 0, by simp, by simp⟩

variable [PerfectField k]

/-- In the `Γ`-object of a commutative group with one object, the element `x` labels all bimodule
functors exactly when `x = 0`. -/
theorem isDeligneProductTwo_iff (x : M) :
    IsDeligneProductTwo (k := k) (n := 0) (deloopGamma.obj (AddCommMonCat.of M))
      (fun _ => deloopGamma.point M 1) (fun _ => deloopGamma.arrow M x) ↔ x = 0 := by
  constructor
  · intro H
    let T := CommModules.commProduct (Algebra.TensorProduct.rid k k k)
    let R := FinBimodCat.regular (CommModules.commAlg k k)
    obtain ⟨P, ⟨E⟩⟩ := FinBimodCat.exists_externalProduct R R T T
    obtain ⟨d, h, -⟩ := isSymmetricTensorFamily_iff_exists.1 (H T T)
    have h1 := h (τ := ⟨_, _, _, E⟩) (τ' := ⟨_, _, _, E⟩)
      ⟨(𝟙 _, 𝟙 _, 𝟙 _), _, isProductTransformation_id E⟩
    simp only [homEquiv_arrow] at h1
    linear_combination (norm := abel) h1
  · rintro rfl _ _ _ _ _ _ _ _
    exact isSymmetricTensorFamily_of_add (by simp [homEquiv_arrow]) fun β => β.elim

/-- In the `Γ`-object of a commutative group with one object, the element `x` labels all bimodule
transformations exactly when `x = 0`. -/
theorem isDeligneProductThree_iff (x : M) :
    IsDeligneProductThree (k := k) (n := 0) (deloopGamma.obj (AddCommMonCat.of M))
      (fun _ => deloopGamma.point M 1) (fun _ => deloopGamma.arrow M x) ↔ x = 0 := by
  constructor
  · intro H
    let T := CommModules.commProduct (Algebra.TensorProduct.rid k k k)
    let R := FinBimodCat.regular (CommModules.commAlg k k)
    obtain ⟨P, ⟨E⟩⟩ := FinBimodCat.exists_externalProduct R R T T
    obtain ⟨d, h, -⟩ := isSymmetricTensorFamily_iff_exists.1 (H E E)
    have h1 := h (τ := ⟨_, _, _, _, isProductTransformation_id E⟩)
      (τ' := ⟨_, _, _, _, isProductTransformation_id E⟩)
      ⟨(𝟙 _, 𝟙 _, 𝟙 _), isProductTransformation_id E⟩
    simp only [homEquiv_arrow] at h1
    linear_combination (norm := abel) h1
  · rintro rfl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact isSymmetricTensorFamily_of_add (by simp [homEquiv_arrow]) fun β => β.elim

end Group

section Monoid

variable {M : Type w} [AddCommMonoid M] {k : Type w} [Field k] {t : M}

/-- If `t = t + t`, and `P` holds exactly when `Q` or `R` does, then the label `t` of `P` is the sum
of those of `Q` and `R`, where a proposition that fails has the label `0`. -/
theorem ite_eq_ite_add_ite (ht : t + t = t) {P Q R : Prop} [Decidable P] [Decidable Q]
    [Decidable R] (h : P ↔ Q ∨ R) :
    (if P then t else 0) = (if Q then t else 0) + if R then t else 0 := by
  by_cases hQ : Q <;> by_cases hR : R <;> simp [h, hQ, hR, ht]

open Classical in
/-- In the `Γ`-object of a commutative monoid with one object and an element `t = t + t`, the zero
bimodule categories may be labelled by `t` and all others by `0`. -/
theorem isDeligneSymmetric_ite_isZero (ht : t + t = t) :
    IsDeligneSymmetric (k := k) (n := 0) (deloopGamma.obj (AddCommMonCat.of M))
      (fun _ => deloopGamma.point M 1)
      (fun N => deloopGamma.arrow M (if ∀ x : N.carrier, Limits.IsZero x then t else 0)) := by
  refine isSymmetricTensorFamily_of_add (fun s => ?_) fun β => ?_
  · simp only [homEquiv_arrow]
    exact ite_eq_ite_add_ite ht s.2.2.2.forall_isZero_iff
  · simp [homEquiv_idHom]

variable [PerfectField k]

open Classical in
/-- In the `Γ`-object of a commutative monoid with one object and an element `t = t + t`, the zero
bimodule functors may be labelled by `t` and all others by `0`. -/
theorem isDeligneProductTwo_ite_isZero (ht : t + t = t) :
    IsDeligneProductTwo (k := k) (n := 0) (deloopGamma.obj (AddCommMonCat.of M))
      (fun _ => deloopGamma.point M 1) (fun {_ _ N _} f => deloopGamma.arrow M
        (if ∀ x : N.carrier, 𝟙 (f.toFunctor.obj x) = 0 then t else 0)) := by
  intro _ _ _ _ _ _ _ _
  refine isSymmetricTensorFamily_of_add (fun s => ?_) fun β => β.elim
  obtain ⟨_, hs⟩ := s.2
  simp only [homEquiv_arrow]
  exact ite_eq_ite_add_ite ht hs.eq_zero_iff

open Classical in
/-- In the `Γ`-object of a commutative monoid with one object and an element `t = t + t`, the zero
bimodule transformations may be labelled by `t` and all others by `0`. -/
theorem isDeligneProductThree_ite_isZero (ht : t + t = t) :
    IsDeligneProductThree (k := k) (n := 0) (deloopGamma.obj (AddCommMonCat.of M))
      (fun _ => deloopGamma.point M 1) (fun {_ _ N _ _ _} η => deloopGamma.arrow M
        (if ∀ x : N.carrier, η.1.app x = 0 then t else 0)) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  refine isSymmetricTensorFamily_of_add (fun s => ?_) fun β => β.elim
  simp only [homEquiv_arrow]
  exact ite_eq_ite_add_ite ht s.2.eq_zero_iff

end Monoid

end ComplementaryLemmas.TCPresentation
