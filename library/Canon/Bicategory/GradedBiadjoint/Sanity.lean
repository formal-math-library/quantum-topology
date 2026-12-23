/-
Tests for biadjoint 1-morphisms up to grading shift.
-/
import Canon.Bicategory.GradedBiadjoint
import Canon.Bicategory.Graded.Sanity
import Canon.KacMoody.Grading.Sanity
import Canon.Lemmas.Bicategory.GradedAdditive
import Canon.Lemmas.Bicategory.GradedBiadjoint
import Canon.Lemmas.Bicategory.MonoidBicat

namespace CategoryTheory.Bicategory

universe w v u

open Bicategory

section General

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]

/-- Biadjointness up to grading shift is symmetric in the two 1-morphisms. -/
theorem isBiadjointUpToShift_comm (G : Grading B) {a b : B} (f : a ⟶ b) (g : b ⟶ a) :
    G.IsBiadjointUpToShift f g ↔ G.IsBiadjointUpToShift g f :=
  ⟨fun h => h.symm, fun h => h.symm⟩

/-- An identity 1-morphism is biadjoint to itself. -/
theorem isBiadjointUpToShift_id (G : Grading B) (a : B) :
    G.IsBiadjointUpToShift (𝟙 a) (𝟙 a) :=
  .id G a

/-- Biadjoint pairs compose: if `f₁`, `g₁` and `f₂`, `g₂` are biadjoint up to grading shift,
then so are `f₁ ≫ f₂` and `g₂ ≫ g₁`. -/
theorem isBiadjointUpToShift_comp {G : Grading B} {a b c : B} {f₁ : a ⟶ b} {g₁ : b ⟶ a}
    {f₂ : b ⟶ c} {g₂ : c ⟶ b} (h₁ : G.IsBiadjointUpToShift f₁ g₁)
    (h₂ : G.IsBiadjointUpToShift f₂ g₂) : G.IsBiadjointUpToShift (f₁ ≫ f₂) (g₂ ≫ g₁) :=
  h₁.comp h₂

/-- The degree of the counit of an adjunction with homogeneous unit and counit is minus the
degree of the unit, unless the left adjoint is a zero 1-morphism. -/
theorem counit_degree_eq_neg_unit_degree (G : Grading B) {a b : B} {f : a ⟶ b} {g : b ⟶ a}
    (adj : Adjunction f g) {s t : ℤ} (hs : adj.unit ∈ G.deg (𝟙 a) (f ≫ g) s)
    (ht : adj.counit ∈ G.deg (g ≫ f) (𝟙 b) t) (hf : 𝟙 f ≠ 0) : t = -s := by
  have h := G.add_eq_zero_of_adjunction adj hs ht hf
  omega

/-- Biadjointness up to grading shift does not depend on the shifts of the two 1-morphisms:
if `f` and `g` are biadjoint up to grading shift, then so are `f{s}` and `g{t}` in the
translation closure, for all integers `s` and `t`. -/
theorem translated_isBiadjointUpToShift {G : Grading B} {a b : B} {f : a ⟶ b} {g : b ⟶ a}
    (h : G.IsBiadjointUpToShift f g) (s t : ℤ) :
    (Translated.grading (G := G)).IsBiadjointUpToShift (Translated.shift f s)
      (Translated.shift g t) :=
  Translated.isBiadjointUpToShift h s t

/-- A homogeneous unit and counit become of degree zero after a shift: if `g` is a right
adjoint of `f ≠ 0` with unit of degree `n` and homogeneous counit, then in the translation
closure `g{-n}` is a right adjoint of `f`, with the same unit and counit, now of degree
zero. -/
theorem exists_shift_adjunction_degree_zero (G : Grading B) {a b : B} {f : a ⟶ b} {g : b ⟶ a}
    (adj : Adjunction f g) {n m : ℤ} (hn : adj.unit ∈ G.deg (𝟙 a) (f ≫ g) n)
    (hm : adj.counit ∈ G.deg (g ≫ f) (𝟙 b) m) (hf : 𝟙 f ≠ 0) :
    ∃ adj' : Adjunction (Translated.shift f 0) (Translated.shift g (-n)),
      adj'.unit = adj.unit ∧ adj'.counit = adj.counit ∧
      adj'.unit ∈ (Translated.grading (G := G)).deg (𝟙 _)
        (Translated.shift f 0 ≫ Translated.shift g (-n)) 0 ∧
      adj'.counit ∈ (Translated.grading (G := G)).deg
        (Translated.shift g (-n) ≫ Translated.shift f 0) (𝟙 _) 0 := by
  have h0 := G.add_eq_zero_of_adjunction adj hn hm hf
  refine ⟨Translated.adjunction adj 0 (-n), rfl, rfl, ?_, ?_⟩
  · exact @Grading.mem_of_eq _ _ _ (Translated.grading (G := G)) _ _ _ _ _ _ (by ring) _
      (Translated.adjunction_unit_mem (G := G) adj 0 (-n) hn)
  · exact @Grading.mem_of_eq _ _ _ (Translated.grading (G := G)) _ _ _ _ _ _ (by omega) _
      (Translated.adjunction_counit_mem (G := G) adj 0 (-n) hm)

end General

section KacMoody

universe w' v' u'

variable {I : Type u'} {X : Type v'} [AddCommGroup X] (k : Type w') [CommRing k] (α : I → X)
  (h : I → X →+ ℤ) (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

variable [Fact (KacMoody.IsBubbleCompatible α h Q c)]

/-- In the 2-category `U` of Khovanov and Lauda the 1-morphisms `E_i 1_λ` and `F_i 1_{λ + α_i}`
are biadjoint up to grading shift: the cups and caps of `U` are the units and counits. -/
theorem kacMoody_U_isBiadjointUpToShift (i : I) (lam : X) :
    (KacMoody.U.grading k α h Q c C hα hQ0 hQ).IsBiadjointUpToShift
      (KacMoody.U.E k α h Q c i lam (lam + α i) rfl)
      (KacMoody.U.F k α h Q c i (lam + α i) lam (add_sub_cancel_right lam (α i))) :=
  ⟨⟨KacMoody.Sanity.U_adjunction k α h Q c i lam,
      ⟨_, KacMoody.Sanity.U_unit_mem_deg k α h Q c C hα hQ0 hQ i lam⟩,
      ⟨_, KacMoody.Sanity.U_counit_mem_deg k α h Q c C hα hQ0 hQ i (lam + α i)⟩⟩,
    ⟨KacMoody.Sanity.U_adjunction' k α h Q c i lam,
      ⟨_, KacMoody.Sanity.U_lunit_mem_deg k α h Q c C hα hQ0 hQ i (lam + α i)⟩,
      ⟨_, KacMoody.Sanity.U_lcounit_mem_deg k α h Q c C hα hQ0 hQ i lam⟩⟩⟩

/-- The degrees of the units and counits of `E_i 1_λ` and `F_i 1_{λ + α_i}` in `U`: the
adjunction with `E_i 1_λ` on the left has a unit of degree `d_i (1 + ⟨h_i, λ⟩)`, and the
adjunction with `F_i 1_{λ + α_i}` on the left has a unit of degree
`d_i (1 - ⟨h_i, λ + α_i⟩)`.  Neither degree is zero in general, and the two differ. -/
theorem kacMoody_U_exists_adjunction_degrees (i : I) (lam : X) :
    (∃ adj : Adjunction (KacMoody.U.E k α h Q c i lam (lam + α i) rfl)
        (KacMoody.U.F k α h Q c i (lam + α i) lam (add_sub_cancel_right lam (α i))),
      adj.unit ∈ (KacMoody.U.grading k α h Q c C hα hQ0 hQ).deg _ _
        ((C.d i : ℤ) * (1 + h i lam)) ∧
      adj.counit ∈ (KacMoody.U.grading k α h Q c C hα hQ0 hQ).deg _ _
        ((C.d i : ℤ) * (1 - h i (lam + α i)))) ∧
    ∃ adj : Adjunction
        (KacMoody.U.F k α h Q c i (lam + α i) lam (add_sub_cancel_right lam (α i)))
        (KacMoody.U.E k α h Q c i lam (lam + α i) rfl),
      adj.unit ∈ (KacMoody.U.grading k α h Q c C hα hQ0 hQ).deg _ _
        ((C.d i : ℤ) * (1 - h i (lam + α i))) ∧
      adj.counit ∈ (KacMoody.U.grading k α h Q c C hα hQ0 hQ).deg _ _
        ((C.d i : ℤ) * (1 + h i lam)) :=
  ⟨⟨KacMoody.Sanity.U_adjunction k α h Q c i lam,
      KacMoody.Sanity.U_unit_mem_deg k α h Q c C hα hQ0 hQ i lam,
      KacMoody.Sanity.U_counit_mem_deg k α h Q c C hα hQ0 hQ i (lam + α i)⟩,
    ⟨KacMoody.Sanity.U_adjunction' k α h Q c i lam,
      KacMoody.Sanity.U_lunit_mem_deg k α h Q c C hα hQ0 hQ i (lam + α i),
      KacMoody.Sanity.U_lcounit_mem_deg k α h Q c C hα hQ0 hQ i lam⟩⟩

end KacMoody

section Ring

/-- In the one-object bicategory of `ℤ[T, T⁻¹]`, graded by the exponent, the only 1-morphism
is adjoint to itself by a unit of any given degree `n`, namely `T ^ n`, with counit `T ^ (-n)`
of degree `-n`.  So the degrees of the units of the two adjunctions of a biadjoint pair are
not related to each other. -/
theorem laurent_exists_adjunction_degree (n : ℤ) :
    ∃ adj : Adjunction (RingBicat.one (LaurentPolynomial ℤ)) (RingBicat.one _),
      adj.unit ∈ laurentGrading.deg _ _ n ∧ adj.counit ∈ laurentGrading.deg _ _ (-n) := by
  have h : (LaurentPolynomial.T n : LaurentPolynomial ℤ) * LaurentPolynomial.T (-n) = 1 := by
    rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  exact ⟨RingBicat.adjunction h, laurentGrading_T_mem n, laurentGrading_T_mem (-n)⟩

/-- The only 1-morphism of the one-object bicategory of `ℤ`, in which every 2-morphism has
degree zero, is biadjoint to itself up to grading shift. -/
theorem ringBicat_isBiadjointUpToShift :
    (trivialGrading (RingBicat ℤ)).IsBiadjointUpToShift (RingBicat.one ℤ) (RingBicat.one ℤ) :=
  ⟨⟨RingBicat.adjunction (one_mul 1), ⟨0, (trivialGrading_deg _ _ _ _ _).2 (Or.inl rfl)⟩,
      ⟨0, (trivialGrading_deg _ _ _ _ _).2 (Or.inl rfl)⟩⟩,
    ⟨RingBicat.adjunction (one_mul 1), ⟨0, (trivialGrading_deg _ _ _ _ _).2 (Or.inl rfl)⟩,
      ⟨0, (trivialGrading_deg _ _ _ _ _).2 (Or.inl rfl)⟩⟩⟩

/-- In the translation closure of the one-object bicategory of `ℤ`, the shifts `one{s}` and
`one{t}` of the 1-morphism are biadjoint up to grading shift. -/
theorem translated_ringBicat_isBiadjointUpToShift (s t : ℤ) :
    (Translated.grading (G := trivialGrading (RingBicat ℤ))).IsBiadjointUpToShift
      (Translated.shift (RingBicat.one ℤ) s) (Translated.shift (RingBicat.one ℤ) t) :=
  Translated.isBiadjointUpToShift (G := trivialGrading (RingBicat ℤ))
    ringBicat_isBiadjointUpToShift s t

/-- In the translation closure of the one-object bicategory of `ℤ`, the unit of an adjunction
between the shifts `one{s}` and `one{t}` is homogeneous of the degree `s + t` only. -/
theorem translated_ringBicat_unit_mem_iff (s t : ℤ)
    (adj : Adjunction (Translated.shift (RingBicat.one ℤ) s)
      (Translated.shift (RingBicat.one ℤ) t)) (n : ℤ) :
    adj.unit ∈ (Translated.grading (G := trivialGrading (RingBicat ℤ))).deg (𝟙 _)
        (Translated.shift (RingBicat.one ℤ) s ≫ Translated.shift (RingBicat.one ℤ) t) n ↔
      n = s + t := by
  have h1 := RingBicat.unit_mul_counit (Translated.adjunctionOfShift adj)
  have h2 : adj.unit ∈ (Translated.grading (G := trivialGrading (RingBicat ℤ))).deg (𝟙 _)
        (Translated.shift (RingBicat.one ℤ) s ≫ Translated.shift (RingBicat.one ℤ) t) n ↔
      n + 0 - (s + t) = 0 ∨ (Translated.adjunctionOfShift adj).unit = 0 :=
    trivialGrading_deg (RingBicat ℤ) _ _ (n + 0 - (s + t)) (Translated.adjunctionOfShift adj).unit
  rw [h2]
  constructor
  · rintro (h | h)
    · omega
    · rw [h] at h1
      exact absurd ((zero_mul (_ : ℤ)).symm.trans h1) zero_ne_one
  · intro h
    exact Or.inl (by omega)

/-- Biadjointness up to grading shift does not give units and counits of degree zero: in the
translation closure of the one-object bicategory of `ℤ`, the shifts `one{1}` and `one{0}` are
biadjoint up to grading shift, and no adjunction between them has a unit of degree zero. -/
theorem exists_isBiadjointUpToShift_no_degree_zero :
    ∃ (B : Type) (_ : Bicategory.{0, 0} B) (_ : ∀ a b : B, Preadditive (a ⟶ b))
      (G : Grading B) (a b : B) (f : a ⟶ b) (g : b ⟶ a), G.IsBiadjointUpToShift f g ∧
        ¬∃ adj : Adjunction f g, adj.unit ∈ G.deg (𝟙 a) (f ≫ g) 0 ∧
          adj.counit ∈ G.deg (g ≫ f) (𝟙 b) 0 := by
  refine ⟨Translated (RingBicat ℤ), inferInstance, inferInstance,
    Translated.grading (G := trivialGrading (RingBicat ℤ)), ⟨RingBicat.star ℤ⟩,
    ⟨RingBicat.star ℤ⟩, Translated.shift (RingBicat.one ℤ) 1,
    Translated.shift (RingBicat.one ℤ) 0, translated_ringBicat_isBiadjointUpToShift 1 0, ?_⟩
  rintro ⟨adj, h, -⟩
  have h1 := (translated_ringBicat_unit_mem_iff 1 0 adj 0).1 h
  omega

attribute [local instance] prodHomPreadditive

/-- A right and left adjoint need not be biadjoint up to grading shift: the units and
counits have to be homogeneous.  In the product of the one-object bicategory of `ℤ` and its
translation closure, the pairs `(one, one{0})` and `(one, one{1})` are adjoint on both sides,
and no unit is homogeneous: its first component has degree `0` and its second degree `1`. -/
theorem exists_biadjoint_not_isBiadjointUpToShift :
    ∃ (B : Type) (_ : Bicategory.{0, 0} B) (_ : ∀ a b : B, Preadditive (a ⟶ b))
      (G : Grading B) (a b : B) (f : a ⟶ b) (g : b ⟶ a), Nonempty (Adjunction f g) ∧
        Nonempty (Adjunction g f) ∧ ¬G.IsBiadjointUpToShift f g := by
  refine ⟨RingBicat ℤ × Translated (RingBicat ℤ), inferInstance, prodHomPreadditive,
    prodGrading (trivialGrading (RingBicat ℤ))
      (Translated.grading (G := trivialGrading (RingBicat ℤ))),
    (RingBicat.star ℤ, ⟨RingBicat.star ℤ⟩), (RingBicat.star ℤ, ⟨RingBicat.star ℤ⟩),
    (RingBicat.one ℤ, Translated.shift (RingBicat.one ℤ) 0),
    (RingBicat.one ℤ, Translated.shift (RingBicat.one ℤ) 1), ?_, ?_, ?_⟩
  · exact ⟨prodAdjunction (RingBicat.adjunction (one_mul 1))
      (Translated.adjunction (RingBicat.adjunction (one_mul 1)) 0 1)⟩
  · exact ⟨prodAdjunction (RingBicat.adjunction (one_mul 1))
      (Translated.adjunction (RingBicat.adjunction (one_mul 1)) 1 0)⟩
  · intro h
    obtain ⟨adj, ⟨s, hs⟩, -⟩ := h.exists_adjunction
    rw [mem_prodGrading_deg] at hs
    have h1 := RingBicat.unit_mul_counit (adjunctionFst adj)
    have h2 := (translated_ringBicat_unit_mem_iff 0 1 (adjunctionSnd adj) s).1 hs.2
    rcases (trivialGrading_deg (RingBicat ℤ) _ _ s (adjunctionFst adj).unit).1 hs.1 with h3 | h3
    · omega
    · rw [h3] at h1
      exact absurd ((zero_mul (_ : ℤ)).symm.trans h1) zero_ne_one

/-- A right adjoint with homogeneous unit and counit need not be biadjoint up to grading
shift: it has to be a left adjoint too.  In the bicategory of the monoid of the constant maps
and the identity of a two-element chain, the constant map to the least element is a left
adjoint of the constant map to the greatest element and not a right adjoint of it. -/
theorem exists_adjunction_not_isBiadjointUpToShift :
    ∃ (B : Type) (_ : Bicategory.{0, 0} B) (_ : ∀ a b : B, Preadditive (a ⟶ b))
      (G : Grading B) (a b : B) (f : a ⟶ b) (g : b ⟶ a),
        (∃ adj : Adjunction f g, (∃ s, adj.unit ∈ G.deg (𝟙 a) (f ≫ g) s) ∧
          ∃ s, adj.counit ∈ G.deg (g ≫ f) (𝟙 b) s) ∧ ¬G.IsBiadjointUpToShift f g := by
  refine ⟨MonoidBicat ℤ Chain3, inferInstance, inferInstance,
    trivialGrading (MonoidBicat ℤ Chain3), MonoidBicat.star ℤ Chain3, MonoidBicat.star ℤ Chain3,
    MonoidBicat.mor ℤ Chain3.lo, MonoidBicat.mor ℤ Chain3.hi,
    ⟨MonoidBicat.adjunction ℤ Chain3.one_le_lo_mul_hi Chain3.hi_mul_lo_le_one,
      ⟨0, (trivialGrading_deg _ _ _ _ _).2 (Or.inl rfl)⟩,
      ⟨0, (trivialGrading_deg _ _ _ _ _).2 (Or.inl rfl)⟩⟩, fun h => ?_⟩
  obtain ⟨adj, -⟩ := h.exists_adjunction_symm
  exact Chain3.not_one_le_hi_mul_lo (MonoidBicat.le_of_adjunction adj)

/-- A left adjoint with homogeneous unit and counit need not be biadjoint up to grading
shift: it has to be a right adjoint too.  In the bicategory of the monoid of the constant maps
and the identity of a two-element chain, the constant map to the greatest element is a right
adjoint of the constant map to the least element and not a left adjoint of it. -/
theorem exists_adjunction_symm_not_isBiadjointUpToShift :
    ∃ (B : Type) (_ : Bicategory.{0, 0} B) (_ : ∀ a b : B, Preadditive (a ⟶ b))
      (G : Grading B) (a b : B) (f : a ⟶ b) (g : b ⟶ a),
        (∃ adj : Adjunction g f, (∃ s, adj.unit ∈ G.deg (𝟙 b) (g ≫ f) s) ∧
          ∃ s, adj.counit ∈ G.deg (f ≫ g) (𝟙 a) s) ∧ ¬G.IsBiadjointUpToShift f g := by
  refine ⟨MonoidBicat ℤ Chain3, inferInstance, inferInstance,
    trivialGrading (MonoidBicat ℤ Chain3), MonoidBicat.star ℤ Chain3, MonoidBicat.star ℤ Chain3,
    MonoidBicat.mor ℤ Chain3.hi, MonoidBicat.mor ℤ Chain3.lo,
    ⟨MonoidBicat.adjunction ℤ Chain3.one_le_lo_mul_hi Chain3.hi_mul_lo_le_one,
      ⟨0, (trivialGrading_deg _ _ _ _ _).2 (Or.inl rfl)⟩,
      ⟨0, (trivialGrading_deg _ _ _ _ _).2 (Or.inl rfl)⟩⟩, fun h => ?_⟩
  obtain ⟨adj, -⟩ := h.exists_adjunction
  exact Chain3.not_one_le_hi_mul_lo (MonoidBicat.le_of_adjunction adj)

end Ring

end CategoryTheory.Bicategory
