/-
Tests for the translation closure of a graded bicategory.
-/
import Canon.Bicategory.Translated
import Canon.KacMoody.TwoCategory
import Canon.Lemmas.Bicategory.GradedAdditive
import Canon.Lemmas.Bicategory.ShiftedTranslated

namespace CategoryTheory.Bicategory

universe w v u

open Bicategory

section Objects

/-- The objects of the translation closure of the 2-category `U` of Khovanov and Lauda are the
weights, each once: sending an object to the weight it stands for is a bijection onto the
weight lattice.  Grading shifts are attached to the 1-morphisms and not to the objects. -/
theorem translated_kacMoody_weight_bijective {I : Type u} {X : Type v} [AddCommGroup X]
    (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
    (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)
    [Fact (KacMoody.IsBubbleCompatible α h Q c)] :
    Function.Bijective fun x : Translated (KacMoody.U k α h Q c) =>
      PresentedBicategory.as x.as :=
  ⟨fun x y e => by
    obtain ⟨⟨a⟩⟩ := x
    obtain ⟨⟨b⟩⟩ := y
    cases e
    rfl, fun lam => ⟨⟨KacMoody.U.obj k α h Q c lam⟩, rfl⟩⟩

/-- The translation closure of the one-object bicategory of a ring `R` has only one object, as
the bicategory of `R` has. -/
theorem translated_ringBicat_eq (R : Type u) (x y : Translated (RingBicat R)) : x = y := by
  obtain ⟨⟨⟩⟩ := x
  obtain ⟨⟨⟩⟩ := y
  rfl

end Objects

section General

variable {B : Type u} [Bicategory.{w, v} B]

omit [Bicategory.{w, v} B] in
/-- The objects of `Translated B` correspond to the objects of `B`. -/
theorem translated_as_bijective : Function.Bijective (Translated.as : Translated B → B) :=
  ⟨fun a b h => by
    cases a
    cases b
    cases h
    rfl, fun b => ⟨⟨b⟩, rfl⟩⟩

/-- Every 1-morphism of the translation closure is a shifted 1-morphism `f{t}`, for exactly
one 1-morphism `f` of `B` and one integer `t`. -/
theorem translated_shift_bijective (a b : B) :
    Function.Bijective fun p : (a ⟶ b) × ℤ => Translated.shift p.1 p.2 :=
  ⟨fun _ _ h => h, fun f => ⟨f, rfl⟩⟩

/-- The identity 1-morphism of the translation closure is the identity of `B` with shift
zero. -/
theorem translated_id_eq (a : B) :
    𝟙 ({ as := a } : Translated B) = Translated.shift (𝟙 a) 0 :=
  rfl

/-- Composition of shifted 1-morphisms composes the 1-morphisms and adds the shifts:
`f{s} ≫ g{t} = (f ≫ g){s + t}`. -/
theorem translated_shift_comp_shift {a b c : B} (f : a ⟶ b) (s : ℤ) (g : b ⟶ c) (t : ℤ) :
    Translated.shift f s ≫ Translated.shift g t = Translated.shift (f ≫ g) (s + t) :=
  rfl

/-- Every 2-morphism from `f` to `g` of `B` is a 2-morphism from `f{t}` to `g{t'}` of the
translation closure, in exactly one way and whatever the shifts `t` and `t'`. -/
theorem translated_hom₂_bijective {a b : B} (f g : a ⟶ b) (t t' : ℤ) :
    Function.Bijective fun η : f ⟶ g => (η : Translated.shift f t ⟶ Translated.shift g t') :=
  Function.bijective_id

/-- The identity 2-morphisms and the vertical composition of the translation closure are those
of `B`. -/
theorem translated_id₂_and_comp₂ {a b : B} {f g h : a ⟶ b} (s t u : ℤ)
    (η : Translated.shift f s ⟶ Translated.shift g t)
    (θ : Translated.shift g t ⟶ Translated.shift h u) :
    𝟙 (Translated.shift f s) = (show f ⟶ f from 𝟙 f) ∧
      η ≫ θ = (show f ⟶ h from (show f ⟶ g from η) ≫ (show g ⟶ h from θ)) :=
  ⟨rfl, rfl⟩

/-- The whiskerings of the translation closure are those of `B`. -/
theorem translated_whisker {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c} (s s' t t' : ℤ)
    (η : Translated.shift f s ⟶ Translated.shift f' s')
    (θ : Translated.shift g t ⟶ Translated.shift g' t') :
    Translated.shift f s ◁ θ = (show f ≫ g ⟶ f ≫ g' from f ◁ (show g ⟶ g' from θ)) ∧
      η ▷ Translated.shift g t = (show f ≫ g ⟶ f' ≫ g from (show f ⟶ f' from η) ▷ g) :=
  ⟨rfl, rfl⟩

/-- The associativity and unit constraints of the translation closure are those of `B`. -/
theorem translated_constraints {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    (s t u : ℤ) :
    (α_ (Translated.shift f s) (Translated.shift g t) (Translated.shift h u)).hom =
        (show (f ≫ g) ≫ h ⟶ f ≫ g ≫ h from (α_ f g h).hom) ∧
      (λ_ (Translated.shift f s)).hom = (show 𝟙 a ≫ f ⟶ f from (λ_ f).hom) ∧
      (ρ_ (Translated.shift f s)).hom = (show f ≫ 𝟙 b ⟶ f from (ρ_ f).hom) :=
  ⟨rfl, rfl, rfl⟩

/-- In the translation closure all the shifts of one 1-morphism are isomorphic. -/
theorem translated_nonempty_iso_shift {a b : B} (f : a ⟶ b) (t t' : ℤ) :
    Nonempty (Translated.shift f t ≅ Translated.shift f t') :=
  ⟨Translated.shiftIso f t t'⟩

end General

section Graded

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [G : Grading B]

/-- A 2-morphism from `f` to `g` of `B` of degree `m` is a 2-morphism from `f{t}` to `g{t'}`
of degree `m + t' - t` of the translation closure. -/
theorem translated_mem_deg_of_mem_deg {a b : B} {f g : a ⟶ b} (t t' : ℤ) {m : ℤ} {η : f ⟶ g}
    (hη : η ∈ Grading.deg f g m) :
    η ∈ (Translated.grading (B := B)).deg (Translated.shift f t) (Translated.shift g t')
      (m + t' - t) :=
  Grading.mem_of_eq (show m = m + t' - t + t - t' by ring) hη

/-- The 2-morphisms from `f{t}` to `g{t'}` of degree `s` of the translation closure are the
2-morphisms from `f{t + s}` to `g{t'}` of the bicategory of shifted 1-morphisms, which
preserve the degree: `HOM(x, y)` has `Hom(x{s}, y)` in degree `s`. -/
theorem translated_mem_deg_iff_exists_shifted {a b : B} (f g : a ⟶ b) (t t' s : ℤ) (θ : f ⟶ g) :
    θ ∈ (Translated.grading (B := B)).deg (Translated.shift f t) (Translated.shift g t') s ↔
      ∃ η : Shifted.shift f (t + s) ⟶ Shifted.shift g t', η.1 = θ :=
  ⟨fun h => ⟨⟨θ, Grading.mem_of_eq (show s + t - t' = t + s - t' by ring) h⟩, rfl⟩,
    fun ⟨η, h⟩ => h ▸ Grading.mem_of_eq (show t + s - t' = s + t - t' by ring) η.2⟩

/-- The 2-morphisms of degree zero of the translation closure are the 2-morphisms of the
bicategory of shifted 1-morphisms: the inclusion of `Shifted B` is injective on 2-morphisms
and its image is the part of degree zero. -/
theorem translated_deg_zero_eq_shifted {a b : Shifted B} (x y : a ⟶ b) :
    (Function.Injective fun η : x ⟶ y => (Shifted.toTranslated B).map₂ η) ∧
      ∀ θ : (Shifted.toTranslated B).map x ⟶ (Shifted.toTranslated B).map y,
        θ ∈ (Translated.grading (B := B)).deg ((Shifted.toTranslated B).map x)
            ((Shifted.toTranslated B).map y) 0 ↔
          ∃ η : x ⟶ y, (Shifted.toTranslated B).map₂ η = θ :=
  ⟨Shifted.toTranslated_map₂_injective x y, Shifted.toTranslated_map₂_mem_iff x y⟩

/-- The group of 2-morphisms from `x` to `y` of the translation closure is the direct sum,
over the integers `s`, of the groups of 2-morphisms from `x{s}` to `y` of the bicategory of
shifted 1-morphisms: the sum of the underlying 2-morphisms is a bijection. -/
theorem translated_hom₂_directSum {a b : Shifted B} (x y : a ⟶ b) :
    Function.Bijective fun z : DirectSum ℤ fun s => (Shifted.translate x s ⟶ y) =>
      (Shifted.enrichedHom x y z :
        (Shifted.toTranslated B).map x ⟶ (Shifted.toTranslated B).map y) :=
  Shifted.enrichedHom_bijective x y

/-- The translation of `f{t}` to `f{t'}` in the translation closure: the identity 2-morphism
of `f` is an isomorphism of degree `t' - t`, and its inverse has degree `t - t'`. -/
theorem translated_exists_iso_shift_mem_deg {a b : B} (f : a ⟶ b) (t t' : ℤ) :
    ∃ e : Translated.shift f t ≅ Translated.shift f t',
      e.hom ∈ (Translated.grading (B := B)).deg _ _ (t' - t) ∧
        e.inv ∈ (Translated.grading (B := B)).deg _ _ (t - t') :=
  ⟨Translated.shiftIso f t t',
    Grading.mem_of_eq (show (0 : ℤ) = t' - t + t - t' by ring) (Grading.id_mem f),
    Grading.mem_of_eq (show (0 : ℤ) = t - t' + t' - t by ring) (Grading.id_mem f)⟩

/-- The translation closure of a graded additive bicategory is a graded additive bicategory
with translation. -/
theorem translated_isAdditiveWithTranslation (h : G.IsAdditive) :
    (Translated.grading (B := B)).IsAdditiveWithTranslation :=
  Translated.isAdditiveWithTranslation h

end Graded

section Poly

attribute [local instance] polyGrading

/-- In the translation closure of the one-object bicategory of the polynomial ring `ℤ[X]` the
variable `X`, which has degree `1`, is a 2-morphism from the 1-morphism shifted by `t` to the
1-morphism shifted by `t'` of degree `1 + t' - t`, and of no other degree. -/
theorem translated_poly_X_mem_deg_iff (t t' n : ℤ) :
    RingBicat.cell (AddMonoidAlgebra.single 1 1) ∈
        (Translated.grading (B := RingBicat (AddMonoidAlgebra ℤ ℕ))).deg
          (Translated.shift (RingBicat.one (AddMonoidAlgebra ℤ ℕ)) t)
          (Translated.shift (RingBicat.one (AddMonoidAlgebra ℤ ℕ)) t') n ↔
      n = 1 + t' - t := by
  have h1 : RingBicat.cell (AddMonoidAlgebra.single 1 1) ∈
      polyGrading.deg (RingBicat.one (AddMonoidAlgebra ℤ ℕ)) (RingBicat.one _) 1 :=
    AddMonoidAlgebra.single_mem_gradeBy (Nat.castAddMonoidHom ℤ) 1 1
  have hne : (AddMonoidAlgebra.single 1 1 : AddMonoidAlgebra ℤ ℕ) ≠ 0 := by
    intro h0
    have h2 := congrArg (fun p : AddMonoidAlgebra ℤ ℕ => p.coeff 1) h0
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h2
    exact one_ne_zero h2
  constructor
  · intro h
    by_contra hn
    have h' : RingBicat.cell (AddMonoidAlgebra.single 1 1) ∈
        polyGrading.deg (RingBicat.one (AddMonoidAlgebra ℤ ℕ)) (RingBicat.one _) (n + t - t') := h
    exact hne (Grading.eq_zero_of_mem_of_mem (show n + t - t' ≠ 1 by omega) h' h1)
  · rintro rfl
    exact Grading.mem_of_eq (show (1 : ℤ) = 1 + t' - t + t - t' by ring) h1

/-- In the translation closure of the one-object bicategory of the polynomial ring `ℤ[X]` the
identity 2-morphism is a 2-morphism from the 1-morphism shifted by `t` to the 1-morphism
shifted by `t'` of degree `t' - t`, and of no other degree. -/
theorem translated_poly_one_mem_deg_iff (t t' n : ℤ) :
    RingBicat.cell (1 : AddMonoidAlgebra ℤ ℕ) ∈
        (Translated.grading (B := RingBicat (AddMonoidAlgebra ℤ ℕ))).deg
          (Translated.shift (RingBicat.one (AddMonoidAlgebra ℤ ℕ)) t)
          (Translated.shift (RingBicat.one (AddMonoidAlgebra ℤ ℕ)) t') n ↔
      n = t' - t := by
  have h1 : RingBicat.cell (1 : AddMonoidAlgebra ℤ ℕ) ∈
      polyGrading.deg (RingBicat.one (AddMonoidAlgebra ℤ ℕ)) (RingBicat.one _) 0 :=
    Grading.id_mem (RingBicat.one (AddMonoidAlgebra ℤ ℕ))
  constructor
  · intro h
    by_contra hn
    have h' : RingBicat.cell (1 : AddMonoidAlgebra ℤ ℕ) ∈
        polyGrading.deg (RingBicat.one (AddMonoidAlgebra ℤ ℕ)) (RingBicat.one _) (n + t - t') := h
    have h0 : (1 : AddMonoidAlgebra ℤ ℕ) = 0 :=
      Grading.eq_zero_of_mem_of_mem (show n + t - t' ≠ 0 by omega) h' h1
    exact one_ne_zero h0
  · rintro rfl
    exact Grading.mem_of_eq (show (0 : ℤ) = t' - t + t - t' by ring) h1

/-- The bicategory of shifted 1-morphisms is not the translation closure: for the polynomial
ring `ℤ[X]` the 1-morphism without shift and the 1-morphism shifted by `1` are isomorphic in
the translation closure and are not isomorphic in the bicategory of shifted 1-morphisms, where
an isomorphism would be an invertible polynomial of degree `-1` with inverse of degree `1`. -/
theorem translated_poly_iso_and_shifted_not_iso :
    Nonempty (Translated.shift (RingBicat.one (AddMonoidAlgebra ℤ ℕ)) 0 ≅
        Translated.shift (RingBicat.one (AddMonoidAlgebra ℤ ℕ)) 1) ∧
      IsEmpty (Shifted.shift (RingBicat.one (AddMonoidAlgebra ℤ ℕ)) 0 ≅
        Shifted.shift (RingBicat.one (AddMonoidAlgebra ℤ ℕ)) 1) := by
  refine ⟨⟨Translated.shiftIso _ 0 1⟩, ⟨fun e => ?_⟩⟩
  have key : ∀ p q : AddMonoidAlgebra ℤ ℕ, p = 0 → p * q = 1 → False := fun p q hp hpq => by
    rw [hp, zero_mul] at hpq
    exact zero_ne_one hpq
  exact key e.hom.1 e.inv.1
    (RingBicat.eq_zero_of_mem_polyGrading_deg (n := 0 - 1) (by decide) e.hom.1 e.hom.2)
    (congrArg Subtype.val e.hom_inv_id)

end Poly

end CategoryTheory.Bicategory
