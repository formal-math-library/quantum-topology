/-
Classes of 1-morphisms in the split Grothendieck category of a bicategory.
-/
import Canon.Bicategory.Decategorification
import Canon.Bicategory.Shifted
import Canon.Lemmas.Bicategory.Hcomp
import Canon.Lemmas.Bicategory.Preadditive
import Mathlib.CategoryTheory.Center.Preadditive

/-!
# Classes of 1-morphisms in the split Grothendieck category

Rules for the classes `classOfIdem f e` and `classOf f` in the split Grothendieck category of
a locally preadditive bicategory: composition, identities, isomorphic summands, orthogonal
idempotents, and central families of 1-endomorphisms.

For a graded bicategory, the identity 1-morphisms with a grading shift `Shifted.idShift a t`
form central families in the bicategory of shifted 1-morphisms; their classes add the shifts
and give the invertible element `shiftCenter` of the centre of the split Grothendieck
category.
-/

namespace CategoryTheory.Bicategory

open Bicategory Idempotents KTheory Limits

universe w v u

namespace SplitGrothendieck

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [LocallyPreadditive B]

/-- The class of a 1-morphism with an idempotent is the class of the corresponding object of
the idempotent completion. -/
theorem classOfIdem_eq {a b : B} (f : a ⟶ b) (e : f ⟶ f) (he : e ≫ e = e) :
    classOfIdem f e he = SplitK0.of (karOfIdem f e he) :=
  rfl

/-- The composite of two morphisms of the split Grothendieck category given by classes of
objects is the class of the composite object. -/
theorem of_comp_of {a b c : B} (P : Karoubi (Mat_ (a ⟶ b))) (Q : Karoubi (Mat_ (b ⟶ c))) :
    @CategoryStruct.comp (SplitGrothendieck B) _ (mk a) (mk b) (mk c) (SplitK0.of P)
      (SplitK0.of Q) = SplitK0.of (karComp P Q) :=
  splitK0Comp_of_of P Q

/-- The class only depends on the idempotent, not on the proof that it is one. -/
theorem classOfIdem_congr {a b : B} (f : a ⟶ b) {e e' : f ⟶ f} (h : e = e') (he : e ≫ e = e)
    (he' : e' ≫ e' = e') : classOfIdem f e he = classOfIdem f e' he' := by
  subst h
  rfl

/-- The composite of the classes of two 1-morphisms with idempotents is the class of the
composite 1-morphism with the horizontal composite of the idempotents. -/
theorem classOfIdem_comp {a b c : B} (f : a ⟶ b) (e : f ⟶ f) (he : e ≫ e = e) (g : b ⟶ c)
    (e' : g ⟶ g) (he' : e' ≫ e' = e') :
    classOfIdem f e he ≫ classOfIdem g e' he' =
      classOfIdem (f ≫ g) (e ▷ g ≫ f ◁ e') (by
        have h := hcomp₂_comp e e e' e'
        rw [he, he'] at h
        exact h.symm) := by
  rw [classOfIdem_eq, classOfIdem_eq, of_comp_of]
  exact SplitK0.of_iso (karOfIdemComp f e he g e' he')

/-- The composite of the classes of two 1-morphisms is the class of their composite. -/
theorem classOf_comp {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    classOf f ≫ classOf g = classOf (f ≫ g) := by
  unfold classOf
  rw [classOfIdem_comp]
  exact classOfIdem_congr _ (by simp) _ _

/-- The class of the identity 1-morphism is the identity. -/
theorem classOf_id (a : B) : classOf (𝟙 a) = 𝟙 (mk a : SplitGrothendieck B) := by
  show SplitK0.of (karOfIdem (𝟙 a) (𝟙 _) (Category.id_comp _)) = SplitK0.of (karOne a)
  congr 1
  refine Karoubi.ext rfl ?_
  show matOfMap (𝟙 (𝟙 a)) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 (matOne a)
  rw [Category.comp_id, Category.id_comp, matOfMap_id]

/-- Two 1-morphisms with idempotents have the same class when 2-morphisms `η` and `θ` factor
the idempotents as `η ≫ θ` and `θ ≫ η`. -/
theorem classOfIdem_eq_of_factor {a b : B} {f g : a ⟶ b} {e : f ⟶ f} {e' : g ⟶ g}
    (he : e ≫ e = e) (he' : e' ≫ e' = e') (η : f ⟶ g) (θ : g ⟶ f) (h₁ : η ≫ θ = e)
    (h₂ : θ ≫ η = e') : classOfIdem f e he = classOfIdem g e' he' :=
  SplitK0.of_iso (karOfIdemIso he he' η θ h₁ h₂)

/-- Isomorphic 1-morphisms have the same class. -/
theorem classOf_eq_of_iso {a b : B} {f g : a ⟶ b} (i : f ≅ g) : classOf f = classOf g :=
  classOfIdem_eq_of_factor _ _ i.hom i.inv i.hom_inv_id i.inv_hom_id

/-- The class of a sum of two orthogonal idempotents is the sum of the classes. -/
theorem classOfIdem_add {a b : B} (f : a ⟶ b) (e₁ e₂ : f ⟶ f) (he₁ : e₁ ≫ e₁ = e₁)
    (he₂ : e₂ ≫ e₂ = e₂) (h₁₂ : e₁ ≫ e₂ = 0) (h₂₁ : e₂ ≫ e₁ = 0) :
    classOfIdem f (e₁ + e₂) (by
      rw [Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_add, he₁, he₂, h₁₂, h₂₁,
        add_zero, zero_add]) = classOfIdem f e₁ he₁ + classOfIdem f e₂ he₂ := by
  have he : (e₁ + e₂) ≫ (e₁ + e₂) = e₁ + e₂ := by
    rw [Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_add, he₁, he₂, h₁₂, h₂₁,
      add_zero, zero_add]
  have h1 : (e₁ + e₂) ≫ e₁ = e₁ := by rw [Preadditive.add_comp, he₁, h₂₁, add_zero]
  have h2 : (e₁ + e₂) ≫ e₂ = e₂ := by rw [Preadditive.add_comp, he₂, h₁₂, zero_add]
  have h1' : e₁ ≫ (e₁ + e₂) = e₁ := by rw [Preadditive.comp_add, he₁, h₁₂, add_zero]
  have h2' : e₂ ≫ (e₁ + e₂) = e₂ := by rw [Preadditive.comp_add, he₂, h₂₁, zero_add]
  let P := karOfIdem f (e₁ + e₂) he
  let P₁ := karOfIdem f e₁ he₁
  let P₂ := karOfIdem f e₂ he₂
  let b : BinaryBicone P₁ P₂ :=
    { pt := P
      fst := ⟨matOfMap e₁, by
        show matOfMap (e₁ + e₂) ≫ matOfMap e₁ ≫ matOfMap e₁ = matOfMap e₁
        rw [matOfMap_comp, matOfMap_comp, he₁, h1]⟩
      snd := ⟨matOfMap e₂, by
        show matOfMap (e₁ + e₂) ≫ matOfMap e₂ ≫ matOfMap e₂ = matOfMap e₂
        rw [matOfMap_comp, matOfMap_comp, he₂, h2]⟩
      inl := ⟨matOfMap e₁, by
        show matOfMap e₁ ≫ matOfMap e₁ ≫ matOfMap (e₁ + e₂) = matOfMap e₁
        rw [matOfMap_comp, matOfMap_comp, h1', he₁]⟩
      inr := ⟨matOfMap e₂, by
        show matOfMap e₂ ≫ matOfMap e₂ ≫ matOfMap (e₁ + e₂) = matOfMap e₂
        rw [matOfMap_comp, matOfMap_comp, h2', he₂]⟩
      inl_fst := Karoubi.hom_ext _ _ (by
        show matOfMap e₁ ≫ matOfMap e₁ = matOfMap e₁
        rw [matOfMap_comp, he₁])
      inl_snd := Karoubi.hom_ext _ _ (by
        show matOfMap e₁ ≫ matOfMap e₂ = 0
        rw [matOfMap_comp, h₁₂]
        rfl)
      inr_fst := Karoubi.hom_ext _ _ (by
        show matOfMap e₂ ≫ matOfMap e₁ = 0
        rw [matOfMap_comp, h₂₁]
        rfl)
      inr_snd := Karoubi.hom_ext _ _ (by
        show matOfMap e₂ ≫ matOfMap e₂ = matOfMap e₂
        rw [matOfMap_comp, he₂]) }
  have hb : b.IsBilimit := isBinaryBilimitOfTotal b (Karoubi.hom_ext _ _ (by
    show matOfMap e₁ ≫ matOfMap e₁ + matOfMap e₂ ≫ matOfMap e₂ = matOfMap (e₁ + e₂)
    rw [matOfMap_comp, matOfMap_comp, he₁, he₂, matOfMap_add]))
  exact SplitK0.of_eq_add_of_isBilimit b hb

/-- A trace on the category of 1-morphisms from `a` to `b` induces an additive map on the
morphisms from `a` to `b` of the split Grothendieck category, which takes the class of a
1-morphism with an idempotent to the trace of the idempotent. -/
theorem exists_trace {a b : B} {G : Type*} [AddCommGroup G] (τ : ∀ f : a ⟶ b, (f ⟶ f) →+ G)
    (hτ : ∀ {f g : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ f), τ f (η ≫ θ) = τ g (θ ≫ η)) :
    ∃ χ : ((mk a : SplitGrothendieck B) ⟶ mk b) →+ G,
      ∀ (f : a ⟶ b) (e : f ⟶ f) (he : e ≫ e = e), χ (classOfIdem f e he) = τ f e := by
  refine ⟨KTheory.SplitK0.matTraceHom τ hτ, fun f e he => ?_⟩
  rw [classOfIdem_eq]
  erw [KTheory.SplitK0.matTraceHom_of]
  show ∑ _i : PUnit, τ f e = τ f e
  exact Fintype.sum_unique _

/-- When `B` has no 1-morphism from `a` to `b`, zero is the only morphism from `a` to `b` of
the split Grothendieck category. -/
theorem subsingleton_hom_of_isEmpty (a b : B) [IsEmpty (a ⟶ b)] :
    Subsingleton ((mk a : SplitGrothendieck B) ⟶ mk b) := by
  have hz : ∀ P : Karoubi (Mat_ (a ⟶ b)), IsZero P := fun P =>
    (IsZero.iff_id_eq_zero P).2 (Karoubi.hom_ext _ _ (by
      funext i
      exact isEmptyElim (P.X.X i)))
  have h : ∀ x : (mk a : SplitGrothendieck B) ⟶ mk b, x = 0 := fun x => by
    obtain ⟨P, Q, rfl⟩ := SplitK0.exists_of_sub_of x
    rw [SplitK0.of_isZero (hz P), SplitK0.of_isZero (hz Q), sub_zero]
  exact ⟨fun x y => (h x).trans (h y).symm⟩

/-- The class of a central family of 1-endomorphisms commutes with every morphism of the
split Grothendieck category. -/
theorem classOf_central (u : ∀ a : B, a ⟶ a) (β : ∀ {a b : B} (g : a ⟶ b), u a ≫ g ≅ g ≫ u b)
    (hβ : ∀ {a b : B} {g g' : a ⟶ b} (η : g ⟶ g'),
      u a ◁ η ≫ (β g').hom = (β g).hom ≫ η ▷ u b)
    {a b : B} (y : (mk a : SplitGrothendieck B) ⟶ mk b) :
    classOf (u a) ≫ y = y ≫ classOf (u b) := by
  have key : Preadditive.leftComp (mk b : SplitGrothendieck B) (classOf (u a)) =
      Preadditive.rightComp (mk a : SplitGrothendieck B) (classOf (u b)) :=
    SplitK0.hom_ext fun Q => (of_comp_of _ _).trans
      ((SplitK0.of_iso (karCentral u β hβ Q)).trans (of_comp_of _ _).symm)
  exact DFunLike.congr_fun key y

end SplitGrothendieck

end CategoryTheory.Bicategory

namespace CategoryTheory.Bicategory

universe w v u

open Bicategory

namespace Shifted

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]

/-- The identity 1-morphism of `a` with grading shift `t`. -/
def idShift (a : Shifted B) (t : ℤ) : a ⟶ a :=
  Hom.mk (𝟙 a.as) t

/-- The identity 1-morphism with shift zero is the identity. -/
theorem idShift_zero (a : Shifted B) : idShift a 0 = 𝟙 a :=
  rfl

/-- A shifted identity commutes with every 1-morphism, up to isomorphism. -/
noncomputable def idShiftComm (t : ℤ) {a b : Shifted B} (g : a ⟶ b) :
    idShift a t ≫ g ≅ g ≫ idShift b t where
  hom := ⟨(λ_ g.hom).hom ≫ (ρ_ g.hom).inv, Grading.mem_of_eq (by
    show (0 : ℤ) + 0 = (t + g.shift) - (g.shift + t)
    omega) (Grading.comp_mem (Grading.leftUnitor_hom_mem _) (Grading.rightUnitor_inv_mem _))⟩
  inv := ⟨(ρ_ g.hom).hom ≫ (λ_ g.hom).inv, Grading.mem_of_eq (by
    show (0 : ℤ) + 0 = (g.shift + t) - (t + g.shift)
    omega) (Grading.comp_mem (Grading.rightUnitor_hom_mem _) (Grading.leftUnitor_inv_mem _))⟩
  hom_inv_id := Subtype.ext (by
    show ((λ_ g.hom).hom ≫ (ρ_ g.hom).inv) ≫ (ρ_ g.hom).hom ≫ (λ_ g.hom).inv = 𝟙 _
    simp)
  inv_hom_id := Subtype.ext (by
    show ((ρ_ g.hom).hom ≫ (λ_ g.hom).inv) ≫ (λ_ g.hom).hom ≫ (ρ_ g.hom).inv = 𝟙 _
    simp)

/-- The isomorphisms commuting a shifted identity with 1-morphisms are natural. -/
theorem idShiftComm_naturality (t : ℤ) {a b : Shifted B} {g g' : a ⟶ b} (η : g ⟶ g') :
    idShift a t ◁ η ≫ (idShiftComm t g').hom = (idShiftComm t g).hom ≫ η ▷ idShift b t :=
  Subtype.ext (by
    show 𝟙 a.as ◁ η.1 ≫ (λ_ g'.hom).hom ≫ (ρ_ g'.hom).inv =
      ((λ_ g.hom).hom ≫ (ρ_ g.hom).inv) ≫ η.1 ▷ 𝟙 b.as
    simp)

/-- The composite of two shifted identities is the identity shifted by the sum. -/
def idShiftAdd (a : Shifted B) (s t : ℤ) : idShift a s ≫ idShift a t ≅ idShift a (s + t) where
  hom := ⟨(λ_ (𝟙 a.as)).hom, Grading.mem_of_eq (by
    show (0 : ℤ) = (s + t) - (s + t)
    omega) (Grading.leftUnitor_hom_mem _)⟩
  inv := ⟨(λ_ (𝟙 a.as)).inv, Grading.mem_of_eq (by
    show (0 : ℤ) = (s + t) - (s + t)
    omega) (Grading.leftUnitor_inv_mem _)⟩
  hom_inv_id := Subtype.ext (Iso.hom_inv_id _)
  inv_hom_id := Subtype.ext (Iso.inv_hom_id _)

/-- Composing a shifted 1-morphism with a shifted identity adds to its shift. -/
def compIdShift {a b : Shifted B} (f : a ⟶ b) (t : ℤ) :
    f ≫ idShift b t ≅ (Hom.mk f.hom (f.shift + t) : Hom a b) where
  hom := ⟨(ρ_ f.hom).hom, Grading.mem_of_eq (by
    show (0 : ℤ) = (f.shift + t) - (f.shift + t)
    omega) (Grading.rightUnitor_hom_mem _)⟩
  inv := ⟨(ρ_ f.hom).inv, Grading.mem_of_eq (by
    show (0 : ℤ) = (f.shift + t) - (f.shift + t)
    omega) (Grading.rightUnitor_inv_mem _)⟩
  hom_inv_id := Subtype.ext (Iso.hom_inv_id _)
  inv_hom_id := Subtype.ext (Iso.inv_hom_id _)

end Shifted

namespace SplitGrothendieck

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]

/-- The classes of the shifted identities multiply by adding the shifts. -/
theorem classOf_idShift_comp (a : Shifted B) (s t : ℤ) :
    classOf (Shifted.idShift a s) ≫ classOf (Shifted.idShift a t) =
      classOf (Shifted.idShift a (s + t)) := by
  rw [classOf_comp]
  exact classOf_eq_of_iso (Shifted.idShiftAdd a s t)

/-- The class of a shifted identity commutes with every morphism. -/
theorem classOf_idShift_central (t : ℤ) {a b : Shifted B}
    (y : (mk a : SplitGrothendieck (Shifted B)) ⟶ mk b) :
    classOf (Shifted.idShift a t) ≫ y = y ≫ classOf (Shifted.idShift b t) :=
  classOf_central (fun a => Shifted.idShift a t) (Shifted.idShiftComm t)
    (Shifted.idShiftComm_naturality t) y

variable (B) in
/-- The unit of the centre of the split Grothendieck category of `Shifted B` whose component
at an object `a` is the class of the identity 1-morphism of `a` shifted by one. -/
noncomputable def shiftCenter : (CatCenter (SplitGrothendieck (Shifted B)))ˣ where
  val :=
    { app := fun a => classOf (Shifted.idShift a.as 1)
      naturality := fun _ _ y => (classOf_idShift_central 1 y).symm }
  inv :=
    { app := fun a => classOf (Shifted.idShift a.as (-1))
      naturality := fun _ _ y => (classOf_idShift_central (-1) y).symm }
  val_inv := by
    ext a
    rw [CatCenter.mul_app']
    exact (classOf_idShift_comp a.as (-1) 1).trans (classOf_id a.as)
  inv_val := by
    ext a
    rw [CatCenter.mul_app']
    exact (classOf_idShift_comp a.as 1 (-1)).trans (classOf_id a.as)

/-- The component at an object `a` of the `n`-th power of the central unit `shiftCenter` is
the class of the identity 1-morphism of `a` shifted by `n`. -/
theorem shiftCenter_zpow_app (n : ℤ) (a : Shifted B) :
    ((shiftCenter B ^ n : (CatCenter (SplitGrothendieck (Shifted B)))ˣ) :
        CatCenter (SplitGrothendieck (Shifted B))).app (mk a) =
      classOf (Shifted.idShift a n) := by
  induction n using Int.induction_on with
  | zero =>
    rw [zpow_zero]
    exact (classOf_id a).symm
  | succ k ih =>
    rw [zpow_add_one, Units.val_mul, CatCenter.mul_app', ih]
    exact classOf_idShift_comp a 1 k |>.trans (by rw [add_comm])
  | pred k ih =>
    rw [zpow_sub_one, Units.val_mul, CatCenter.mul_app', ih]
    exact classOf_idShift_comp a (-1) (-k) |>.trans (by
      rw [show (-1 : ℤ) + -k = -k - 1 by ring])

section Poly

attribute [local instance] polyGrading

/-- A graded trace on the split Grothendieck category of the shifted 1-morphisms of the
one-object bicategory of the polynomial ring `ℤ[X]`, graded by the degree: an additive map from
the endomorphisms of the object to the Laurent polynomials that takes the class of a shifted
1-morphism `X` with an idempotent `η` to the constant term of `η` times `T` to the shift of
`X`. In particular the shifts of the 1-morphism by different integers have different classes. -/
theorem exists_polyTrace :
    ∃ χ : ((mk (Shifted.mk (RingBicat.star (AddMonoidAlgebra ℤ ℕ))) :
          SplitGrothendieck (Shifted (RingBicat (AddMonoidAlgebra ℤ ℕ)))) ⟶
        mk (Shifted.mk (RingBicat.star _))) →+ LaurentPolynomial ℤ,
      ∀ (X : (Shifted.mk (RingBicat.star (AddMonoidAlgebra ℤ ℕ)) :
            Shifted (RingBicat (AddMonoidAlgebra ℤ ℕ))) ⟶ Shifted.mk (RingBicat.star _))
        (η : X ⟶ X) (he : η ≫ η = η),
        χ (classOfIdem X η he) =
          LaurentPolynomial.C ((η.1 : AddMonoidAlgebra ℤ ℕ).coeff 0) *
            LaurentPolynomial.T X.shift := by
  let c0 : AddMonoidAlgebra ℤ ℕ →+ ℤ :=
    { toFun := fun η => η.coeff 0
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let τ : ∀ X : Shifted.mk (RingBicat.star (AddMonoidAlgebra ℤ ℕ)) ⟶ Shifted.mk (RingBicat.star _),
      (X ⟶ X) →+ LaurentPolynomial ℤ := fun X =>
    (AddMonoidHom.mulRight (LaurentPolynomial.T X.shift)).comp
      ((LaurentPolynomial.C (R := ℤ)).toAddMonoidHom.comp (c0.comp
        (AddSubgroup.subtype (Grading.deg X.hom X.hom (X.shift - X.shift)))))
  have hτ : ∀ {X Y : Shifted.mk (RingBicat.star (AddMonoidAlgebra ℤ ℕ)) ⟶
      Shifted.mk (RingBicat.star _)} (f : X ⟶ Y) (g : Y ⟶ X), τ X (f ≫ g) = τ Y (g ≫ f) := by
    have key : ∀ (F G : AddMonoidAlgebra ℤ ℕ) (s t : ℤ),
        RingBicat.cell F ∈ Grading.deg (RingBicat.one _) (RingBicat.one _) (s - t) →
        RingBicat.cell G ∈ Grading.deg (RingBicat.one _) (RingBicat.one _) (t - s) →
        LaurentPolynomial.C (c0 (F * G)) * LaurentPolynomial.T s =
          LaurentPolynomial.C (c0 (G * F)) * LaurentPolynomial.T t := by
      intro F G s t hF hG
      rcases lt_trichotomy s t with h | h | h
      · rw [RingBicat.eq_zero_of_mem_polyGrading_deg (by omega) F hF]
        simp
      · rw [h, mul_comm F]
      · rw [RingBicat.eq_zero_of_mem_polyGrading_deg (by omega) G hG]
        simp
    intro X Y f g
    exact key f.1 g.1 X.shift Y.shift f.2 g.2
  refine ⟨KTheory.SplitK0.matTraceHom τ hτ, fun X η he => ?_⟩
  rw [classOfIdem_eq]
  erw [KTheory.SplitK0.matTraceHom_of]
  show ∑ _i : PUnit, LaurentPolynomial.C ((η.1 : AddMonoidAlgebra ℤ ℕ).coeff 0) *
    LaurentPolynomial.T X.shift = _
  exact Fintype.sum_unique _

end Poly

end SplitGrothendieck

end CategoryTheory.Bicategory
