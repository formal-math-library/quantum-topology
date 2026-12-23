/-
Tests for the split Grothendieck category of a graded bicategory.
-/
import Canon.Bicategory.GradedDecategorification
import Canon.Bicategory.Shifted.Sanity
import Canon.Lemmas.Bicategory.GradedDecategorification
import Canon.Lemmas.Bicategory.NilHecke

namespace CategoryTheory.Bicategory

universe w v u

open Bicategory KTheory

section General

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]

/-- The linear structure over the Laurent polynomials found by instance search is
`laurentLinear`. -/
theorem instLinearLaurent_eq :
    (inferInstance : Linear (LaurentPolynomial ℤ) (SplitGrothendieck (Shifted B))) =
      SplitGrothendieck.laurentLinear B :=
  rfl

/-- The class `[f{t}, 1]` is the class of the shifted 1-morphism `f{t}`. -/
theorem classOfShiftedIdem_id {a b : B} (f : a ⟶ b) (t : ℤ) :
    SplitGrothendieck.classOfShiftedIdem f t (𝟙 f) (Category.id_comp _) (Grading.id_mem f) =
      SplitGrothendieck.classOf (Shifted.Hom.mk f t : Shifted.Hom (Shifted.mk a) (Shifted.mk b)) :=
  rfl

/-- The class of the identity 1-morphism without shift is the identity. -/
theorem classOfShiftedIdem_one (a : B) :
    SplitGrothendieck.classOfShiftedIdem (𝟙 a) 0 (𝟙 _) (Category.id_comp _) (Grading.id_mem _) =
      𝟙 (SplitGrothendieck.mk (Shifted.mk a) : SplitGrothendieck (Shifted B)) :=
  SplitGrothendieck.classOf_id (Shifted.mk a)

/-- The class of a composite is the composite of the classes, with the shifts added and the
idempotents composed horizontally. -/
theorem classOfShiftedIdem_comp {a b c : B} (f : a ⟶ b) (s : ℤ) (e : f ⟶ f) (he : e ≫ e = e)
    (hdeg : e ∈ Grading.deg f f 0) (g : b ⟶ c) (t : ℤ) (e' : g ⟶ g) (he' : e' ≫ e' = e')
    (hdeg' : e' ∈ Grading.deg g g 0) (h : (e ▷ g ≫ f ◁ e') ≫ (e ▷ g ≫ f ◁ e') = e ▷ g ≫ f ◁ e') :
    SplitGrothendieck.classOfShiftedIdem f s e he hdeg ≫
        SplitGrothendieck.classOfShiftedIdem g t e' he' hdeg' =
      SplitGrothendieck.classOfShiftedIdem (f ≫ g) (s + t) (e ▷ g ≫ f ◁ e') h
        (Grading.mem_of_eq (add_zero 0) (Grading.comp_mem (Grading.whiskerRight_mem g hdeg)
          (Grading.whiskerLeft_mem f hdeg'))) :=
  SplitGrothendieck.classOfIdem_comp _ _ _ _ _ _

/-- The sign of the shift: if the idempotents factor as `e = η ≫ θ` and `e' = θ ≫ η` through
2-morphisms `η : f ⟶ g` of degree `n` and `θ : g ⟶ f` of degree `-n`, then the class of
`(f{t + n}, e)` is the class of `(g{t}, e')`. -/
theorem classOfShiftedIdem_eq_of_factor {a b : B} {f g : a ⟶ b} (t n : ℤ) (η : f ⟶ g)
    (θ : g ⟶ f) (hη : η ∈ Grading.deg f g n) (hθ : θ ∈ Grading.deg g f (-n))
    (he : (η ≫ θ) ≫ η ≫ θ = η ≫ θ) (he' : (θ ≫ η) ≫ θ ≫ η = θ ≫ η) :
    SplitGrothendieck.classOfShiftedIdem f (t + n) (η ≫ θ) he
        (Grading.mem_of_eq (add_neg_cancel n) (Grading.comp_mem hη hθ)) =
      SplitGrothendieck.classOfShiftedIdem g t (θ ≫ η) he'
        (Grading.mem_of_eq (neg_add_cancel n) (Grading.comp_mem hθ hη)) :=
  SplitGrothendieck.classOfIdem_eq_of_factor _ _
    (⟨η, Grading.mem_of_eq (by ring) hη⟩ :
      (Shifted.Hom.mk f (t + n) : Shifted.Hom (Shifted.mk a) (Shifted.mk b)) ⟶
        Shifted.Hom.mk g t)
    (⟨θ, Grading.mem_of_eq (by ring) hθ⟩ :
      (Shifted.Hom.mk g t : Shifted.Hom (Shifted.mk a) (Shifted.mk b)) ⟶
        Shifted.Hom.mk f (t + n)) rfl rfl

/-- Additivity over orthogonal idempotents: the class `[f{t}, e₁ + e₂]` of a sum of two
orthogonal idempotents of degree zero is the sum of the classes `[f{t}, e₁]` and
`[f{t}, e₂]`. -/
theorem classOfShiftedIdem_add {a b : B} (f : a ⟶ b) (t : ℤ) (e₁ e₂ : f ⟶ f)
    (he₁ : e₁ ≫ e₁ = e₁) (hdeg₁ : e₁ ∈ Grading.deg f f 0) (he₂ : e₂ ≫ e₂ = e₂)
    (hdeg₂ : e₂ ∈ Grading.deg f f 0) (h₁₂ : e₁ ≫ e₂ = 0) (h₂₁ : e₂ ≫ e₁ = 0)
    (he : (e₁ + e₂) ≫ (e₁ + e₂) = e₁ + e₂) (hdeg : e₁ + e₂ ∈ Grading.deg f f 0) :
    SplitGrothendieck.classOfShiftedIdem f t (e₁ + e₂) he hdeg =
      SplitGrothendieck.classOfShiftedIdem f t e₁ he₁ hdeg₁ +
        SplitGrothendieck.classOfShiftedIdem f t e₂ he₂ hdeg₂ :=
  SplitGrothendieck.classOfShiftedIdem_add f t e₁ e₂ he₁ hdeg₁ he₂ hdeg₂ h₁₂ h₂₁ he hdeg

/-- The complement: the class of `f{t}` is the sum of the classes `[f{t}, e]` and
`[f{t}, 𝟙 - e]`. -/
theorem classOfShiftedIdem_add_complement {a b : B} (f : a ⟶ b) (t : ℤ) (e : f ⟶ f)
    (he : e ≫ e = e) (hdeg : e ∈ Grading.deg f f 0) (he' : (𝟙 f - e) ≫ (𝟙 f - e) = 𝟙 f - e)
    (hdeg' : 𝟙 f - e ∈ Grading.deg f f 0) :
    SplitGrothendieck.classOfShiftedIdem f t (𝟙 f) (Category.id_comp _) (Grading.id_mem f) =
      SplitGrothendieck.classOfShiftedIdem f t e he hdeg +
        SplitGrothendieck.classOfShiftedIdem f t (𝟙 f - e) he' hdeg' := by
  have h12 : e ≫ (𝟙 f - e) = 0 := by rw [Preadditive.comp_sub, Category.comp_id, he, sub_self]
  have h21 : (𝟙 f - e) ≫ e = 0 := by rw [Preadditive.sub_comp, Category.id_comp, he, sub_self]
  have hsum : e + (𝟙 f - e) = 𝟙 f := by abel
  rw [← SplitGrothendieck.classOfShiftedIdem_add f t e (𝟙 f - e) he hdeg he' hdeg' h12 h21
    (by rw [hsum, Category.id_comp]) (by rw [hsum]; exact Grading.id_mem f)]
  exact SplitGrothendieck.classOfShiftedIdem_congr f rfl hsum.symm _ _ _ _

attribute [local instance] Limits.hasBinaryBiproducts_of_finite_biproducts in
/-- The defining relation of the split Grothendieck group on the classes `[f{t}, e]`: if, in the
category of shifted 1-morphisms from `a` to `b` completed by formal finite direct sums and
images of idempotents, the image of `e` on `f{t}` is isomorphic to the direct sum of the image
of `e'` on `f'{t'}` and of the image of `e''` on `f''{t''}`, then
`[f{t}, e] = [f'{t'}, e'] + [f''{t''}, e'']`. -/
theorem classOfShiftedIdem_eq_add_of_iso {a b : B} {f f' f'' : a ⟶ b} (t t' t'' : ℤ)
    {e : f ⟶ f} {e' : f' ⟶ f'} {e'' : f'' ⟶ f''} (he : e ≫ e = e)
    (hdeg : e ∈ Grading.deg f f 0) (he' : e' ≫ e' = e') (hdeg' : e' ∈ Grading.deg f' f' 0)
    (he'' : e'' ≫ e'' = e'') (hdeg'' : e'' ∈ Grading.deg f'' f'' 0)
    (i : karOfIdem (B := Shifted B) (a := Shifted.mk a) (b := Shifted.mk b)
          (Shifted.Hom.mk f t) ⟨e, Grading.mem_of_eq (sub_self t).symm hdeg⟩ (Subtype.ext he) ≅
        karOfIdem (B := Shifted B) (a := Shifted.mk a) (b := Shifted.mk b)
            (Shifted.Hom.mk f' t') ⟨e', Grading.mem_of_eq (sub_self t').symm hdeg'⟩
            (Subtype.ext he') ⊞
          karOfIdem (B := Shifted B) (a := Shifted.mk a) (b := Shifted.mk b)
            (Shifted.Hom.mk f'' t'') ⟨e'', Grading.mem_of_eq (sub_self t'').symm hdeg''⟩
            (Subtype.ext he'')) :
    SplitGrothendieck.classOfShiftedIdem f t e he hdeg =
      SplitGrothendieck.classOfShiftedIdem f' t' e' he' hdeg' +
        SplitGrothendieck.classOfShiftedIdem f'' t'' e'' he'' hdeg'' :=
  SplitK0.of_eq_add_of_iso i

/-- Two strands of the nil Hecke algebra: if 2-endomorphisms `t` of degree `-2 d` and `x`, `y`
of degree `2 d` of a 1-morphism `f` satisfy `x ≫ t = t ≫ y + 𝟙`, `y ≫ t = t ≫ x - 𝟙` and
`t ≫ t = 0`, then `t ≫ x` is an idempotent of degree zero and `f` is the sum of the shifts by
`d` and by `-d` of its image shifted by `-d`: `[f] = (T ^ d + T ^ (-d)) [f{-d}, t ≫ x]`. -/
theorem classOfShiftedIdem_nilHecke {a b : B} (f : a ⟶ b) (d : ℤ) (t x y : f ⟶ f)
    (ht : t ∈ Grading.deg f f (-(2 * d))) (hx : x ∈ Grading.deg f f (2 * d))
    (hy : y ∈ Grading.deg f f (2 * d))
    (h1 : x ≫ t = t ≫ y + 𝟙 f) (h2 : y ≫ t = t ≫ x - 𝟙 f) (h3 : t ≫ t = 0)
    (he : (t ≫ x) ≫ t ≫ x = t ≫ x) (hdeg : t ≫ x ∈ Grading.deg f f 0) :
    letI := SplitGrothendieck.laurentLinear B
    SplitGrothendieck.classOfShiftedIdem f 0 (𝟙 f) (Category.id_comp _) (Grading.id_mem f) =
      (LaurentPolynomial.T d + LaurentPolynomial.T (-d) : LaurentPolynomial ℤ) •
        SplitGrothendieck.classOfShiftedIdem f (-d) (t ≫ x) he hdeg :=
  SplitGrothendieck.classOf_eq_smul_of_nilHecke f d t x y ht hx hy h1 h2 h3

/-- The component at an object `a` of the `n`-th power of the central unit `shiftCenter` is
the class of the identity 1-morphism of `a` shifted by `n`. -/
theorem shiftCenter_zpow_app (n : ℤ) (a : Shifted B) :
    ((SplitGrothendieck.shiftCenter B ^ n : (CatCenter (SplitGrothendieck (Shifted B)))ˣ) :
        CatCenter (SplitGrothendieck (Shifted B))).app (SplitGrothendieck.mk a) =
      SplitGrothendieck.classOf (Shifted.idShift a n) :=
  SplitGrothendieck.shiftCenter_zpow_app n a

/-- The monomial `T ^ n` goes to the central element whose components are the classes of the
identity 1-morphisms shifted by `n`. -/
theorem laurentToCenter_T (n : ℤ) (a : Shifted B) :
    (SplitGrothendieck.laurentToCenter B (LaurentPolynomial.T n)).app (SplitGrothendieck.mk a) =
      SplitGrothendieck.classOf (Shifted.idShift a n) :=
  SplitGrothendieck.laurentToCenter_T n a

/-- The monomial `T ^ n` acts by the grading shift by `n`: `T ^ n • [f{t}, e] = [f{t + n}, e]`.
For `n = 1` this is the rule that the variable acts by the shift by one. -/
theorem T_smul_classOfShiftedIdem {a b : B} (f : a ⟶ b) (t n : ℤ) (e : f ⟶ f) (he : e ≫ e = e)
    (hdeg : e ∈ Grading.deg f f 0) :
    letI := SplitGrothendieck.laurentLinear B
    (LaurentPolynomial.T n : LaurentPolynomial ℤ) •
        SplitGrothendieck.classOfShiftedIdem f t e he hdeg =
      SplitGrothendieck.classOfShiftedIdem f (t + n) e he hdeg :=
  SplitGrothendieck.T_smul_classOfShiftedIdem f t n e he hdeg

/-- The variable acts by the grading shift by one on the class of a shifted 1-morphism. -/
theorem T_one_smul_classOf {a b : B} (f : a ⟶ b) (t : ℤ) :
    letI := SplitGrothendieck.laurentLinear B
    (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) •
        SplitGrothendieck.classOf (B := Shifted B) (a := Shifted.mk a) (b := Shifted.mk b)
          (Shifted.Hom.mk f t : Shifted.Hom (Shifted.mk a) (Shifted.mk b)) =
      SplitGrothendieck.classOf (B := Shifted B) (a := Shifted.mk a) (b := Shifted.mk b)
        (Shifted.Hom.mk f (t + 1) : Shifted.Hom (Shifted.mk a) (Shifted.mk b)) :=
  SplitGrothendieck.T_one_smul_classOf f t

/-- The quantum integer `T ^ d + T ^ (-d)` acts by the sum of the shifts by `d` and by `-d`:
`(T ^ d + T ^ (-d)) • [f{t}, e] = [f{t + d}, e] + [f{t - d}, e]`. -/
theorem T_add_T_neg_smul_classOfShiftedIdem {a b : B} (f : a ⟶ b) (t d : ℤ) (e : f ⟶ f)
    (he : e ≫ e = e) (hdeg : e ∈ Grading.deg f f 0) :
    letI := SplitGrothendieck.laurentLinear B
    (LaurentPolynomial.T d + LaurentPolynomial.T (-d) : LaurentPolynomial ℤ) •
        SplitGrothendieck.classOfShiftedIdem f t e he hdeg =
      SplitGrothendieck.classOfShiftedIdem f (t + d) e he hdeg +
        SplitGrothendieck.classOfShiftedIdem f (t - d) e he hdeg := by
  rw [add_smul, T_smul_classOfShiftedIdem, T_smul_classOfShiftedIdem, sub_eq_add_neg]

/-- A constant Laurent polynomial acts as the corresponding integer multiple. -/
theorem C_smul_eq_zsmul {a b : Shifted B} (n : ℤ)
    (x : (SplitGrothendieck.mk a : SplitGrothendieck (Shifted B)) ⟶ SplitGrothendieck.mk b) :
    letI := SplitGrothendieck.laurentLinear B
    (LaurentPolynomial.C n : LaurentPolynomial ℤ) • x = n • x := by
  rw [show (LaurentPolynomial.C n : LaurentPolynomial ℤ) = n • 1 by
    rw [zsmul_eq_mul, mul_one]; rfl, smul_assoc, one_smul]

/-- Composition in the split Grothendieck category is bilinear over the Laurent
polynomials. -/
theorem laurent_smul_comp_and_comp_smul {a b c : Shifted B} (p : LaurentPolynomial ℤ)
    (x : (SplitGrothendieck.mk a : SplitGrothendieck (Shifted B)) ⟶ SplitGrothendieck.mk b)
    (y : (SplitGrothendieck.mk b : SplitGrothendieck (Shifted B)) ⟶ SplitGrothendieck.mk c) :
    letI := SplitGrothendieck.laurentLinear B
    (p • x) ≫ y = p • (x ≫ y) ∧ x ≫ (p • y) = p • (x ≫ y) :=
  ⟨Linear.smul_comp _ _ _ p x y, Linear.comp_smul _ _ _ x p y⟩

end General

section Poly

attribute [local instance] polyGrading

/-- In the one-object bicategory of the polynomial ring `ℤ[X]`, graded by the degree, a
2-morphism of negative degree is zero. -/
theorem poly_eq_zero_of_mem_deg_neg {n : ℤ} (hn : n < 0) (η : AddMonoidAlgebra ℤ ℕ)
    (hη : RingBicat.cell η ∈ Grading.deg (RingBicat.one _) (RingBicat.one _) n) : η = 0 :=
  RingBicat.eq_zero_of_mem_polyGrading_deg hn η hη

/-- A graded trace on the split Grothendieck category of the one-object bicategory of the
polynomial ring `ℤ[X]`, graded by the degree: an additive map from the endomorphisms of the
object to the Laurent polynomials that takes the class of the 1-morphism shifted by `t` with
an idempotent `e` to the constant term of `e` times `T ^ t`. -/
theorem poly_exists_gradedTrace :
    ∃ χ : ((SplitGrothendieck.mk (Shifted.mk (RingBicat.star (AddMonoidAlgebra ℤ ℕ))) :
          SplitGrothendieck (Shifted (RingBicat (AddMonoidAlgebra ℤ ℕ)))) ⟶
        SplitGrothendieck.mk (Shifted.mk (RingBicat.star _))) →+ LaurentPolynomial ℤ,
      ∀ (t : ℤ) (e : AddMonoidAlgebra ℤ ℕ)
        (he : RingBicat.cell e ≫ RingBicat.cell e = RingBicat.cell e)
        (hdeg : RingBicat.cell e ∈ Grading.deg (RingBicat.one _) (RingBicat.one _) 0),
        χ (SplitGrothendieck.classOfShiftedIdem (RingBicat.one _) t (RingBicat.cell e) he hdeg) =
          LaurentPolynomial.C (e.coeff 0) * LaurentPolynomial.T t := by
  obtain ⟨χ, hχ⟩ := SplitGrothendieck.exists_polyTrace
  exact ⟨χ, fun t e he hdeg => hχ (Shifted.Hom.mk (RingBicat.one _) t) _ _⟩

/-- For the polynomial ring graded by the degree, the Laurent polynomials act faithfully on
the identity of the split Grothendieck category: distinct Laurent polynomials give distinct
multiples, so the shifts of the 1-morphism by different integers have different classes. -/
theorem poly_laurent_smul_id_injective :
    letI := SplitGrothendieck.laurentLinear (RingBicat (AddMonoidAlgebra ℤ ℕ))
    Function.Injective fun p : LaurentPolynomial ℤ =>
      p • 𝟙 (SplitGrothendieck.mk (Shifted.mk (RingBicat.star (AddMonoidAlgebra ℤ ℕ))) :
        SplitGrothendieck (Shifted (RingBicat (AddMonoidAlgebra ℤ ℕ)))) := by
  obtain ⟨χ, hχ⟩ := poly_exists_gradedTrace
  have key : ∀ p : LaurentPolynomial ℤ, χ (p • 𝟙 (SplitGrothendieck.mk
      (Shifted.mk (RingBicat.star (AddMonoidAlgebra ℤ ℕ))) :
        SplitGrothendieck (Shifted (RingBicat (AddMonoidAlgebra ℤ ℕ))))) = p := by
    intro p
    induction p using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [add_smul, map_add, hp, hq]
    | C_mul_T n a =>
      have he : RingBicat.cell (1 : AddMonoidAlgebra ℤ ℕ) ≫ RingBicat.cell 1 = RingBicat.cell 1 :=
        mul_one (1 : AddMonoidAlgebra ℤ ℕ)
      have hdeg : RingBicat.cell (1 : AddMonoidAlgebra ℤ ℕ) ∈
          Grading.deg (RingBicat.one _) (RingBicat.one _) 0 :=
        Grading.id_mem _
      have h1 : 𝟙 (SplitGrothendieck.mk (Shifted.mk (RingBicat.star (AddMonoidAlgebra ℤ ℕ))) :
          SplitGrothendieck (Shifted (RingBicat (AddMonoidAlgebra ℤ ℕ)))) =
          SplitGrothendieck.classOfShiftedIdem (RingBicat.one _) 0 (RingBicat.cell 1) he hdeg :=
        (SplitGrothendieck.classOf_id (Shifted.mk (RingBicat.star _))).symm
      rw [mul_smul, C_smul_eq_zsmul, map_zsmul, h1, T_smul_classOfShiftedIdem, hχ, zero_add]
      have h2 : (1 : AddMonoidAlgebra ℤ ℕ).coeff 0 = 1 := by
        simp [AddMonoidAlgebra.one_def]
      rw [h2, map_one, one_mul, zsmul_eq_mul]
      rfl
  intro p q hpq
  have := congrArg χ hpq
  rwa [key, key] at this

/-- For the polynomial ring graded by the degree the shift is not trivial: the variable `T` does
not act as the identity on the identity of the split Grothendieck category. -/
theorem poly_T_smul_id_ne :
    letI := SplitGrothendieck.laurentLinear (RingBicat (AddMonoidAlgebra ℤ ℕ))
    (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) •
        𝟙 (SplitGrothendieck.mk (Shifted.mk (RingBicat.star (AddMonoidAlgebra ℤ ℕ))) :
          SplitGrothendieck (Shifted (RingBicat (AddMonoidAlgebra ℤ ℕ)))) ≠
      𝟙 (SplitGrothendieck.mk (Shifted.mk (RingBicat.star (AddMonoidAlgebra ℤ ℕ)))) := by
  intro h
  have h1 : (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) = 1 :=
    poly_laurent_smul_id_injective (h.trans (one_smul _ _).symm)
  have h2 := congrArg LaurentPolynomial.degree h1
  rw [← LaurentPolynomial.T_zero, LaurentPolynomial.degree_T, LaurentPolynomial.degree_T] at h2
  exact absurd h2 (by decide)

end Poly

end CategoryTheory.Bicategory
