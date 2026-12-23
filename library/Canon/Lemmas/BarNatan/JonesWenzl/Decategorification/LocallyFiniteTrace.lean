/-
Euler characteristics of unbounded complexes that a trace sees in finitely many degrees only.
-/
import Canon.Lemmas.BarNatan.TraceEuler

/-!
# Euler characteristics of locally finite complexes

`Canon.Lemmas.BarNatan.TraceEuler` proves that the Euler characteristic of a cochain complex of
finite length with respect to a trace is invariant under homotopy equivalences. A complex of
finite type over graded cobordisms has infinitely many chain objects, but every single trace of a
graded dimension vanishes on all but finitely many of them. The same invariance holds then, for
differentials of either direction.

## Main results

* `BarNatan.IsTraceFinite`: a trace vanishes outside finitely many degrees of a complex.
* `BarNatan.IsTraceFinite.eulerChar_eq_of_homotopyEquiv`: homotopy invariance.
* `BarNatan.IsTraceFinite.eulerChar_eq_zero`: a contractible complex has Euler characteristic
  zero.
-/

open CategoryTheory

namespace BarNatan

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C] {A : Type w} [AddCommGroup A]
  {τ : ∀ X : C, (X ⟶ X) →+ A} {c : ComplexShape ℤ} {K L : HomologicalComplex C c}

/-- The family `τ` vanishes on the endomorphisms of all but finitely many chain objects of
`K`. -/
def IsTraceFinite (τ : ∀ X : C, (X ⟶ X) →+ A) (K : HomologicalComplex C c) : Prop :=
  {r : ℤ | τ (K.X r) ≠ 0}.Finite

/-- The alternating traces of any family of endomorphisms of a trace finite complex are
supported in finitely many degrees. -/
theorem IsTraceFinite.support_finite (hK : IsTraceFinite τ K)
    (f : ∀ r : ℤ, K.X r ⟶ K.X r) :
    (Function.support fun r : ℤ => r.negOnePow • τ (K.X r) (f r)).Finite :=
  hK.subset fun r hr h => hr (by simp [show τ (K.X r) = 0 from h])

/-- In the complex shapes that step by one every degree has a successor of opposite parity. -/
theorem exists_next_equiv (hc : c = ComplexShape.up ℤ ∨ c = ComplexShape.down ℤ) :
    ∃ e : ℤ ≃ ℤ, ∀ r, c.Rel r (e r) ∧ (e r).negOnePow = -r.negOnePow := by
  rcases hc with rfl | rfl
  · exact ⟨Equiv.addRight 1, fun r => ⟨rfl, Int.negOnePow_succ r⟩⟩
  · refine ⟨Equiv.addRight (-1), fun r => ⟨by simp, ?_⟩⟩
    show (r + -1).negOnePow = _
    rw [Int.negOnePow_add, Int.negOnePow_neg, Int.negOnePow_one, mul_neg_one]

/-- Homotopic endomorphisms of a trace finite complex have the same alternating sum of
traces. -/
theorem IsTraceFinite.finsum_eq_of_homotopy (hK : IsTraceFinite τ K)
    (hc : c = ComplexShape.up ℤ ∨ c = ComplexShape.down ℤ)
    (hτ : ∀ {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X), τ X (f ≫ g) = τ Y (g ≫ f))
    {F G : K ⟶ K} (h : Homotopy F G) :
    ∑ᶠ r : ℤ, r.negOnePow • τ (K.X r) (F.f r) = ∑ᶠ r : ℤ, r.negOnePow • τ (K.X r) (G.f r) := by
  obtain ⟨e, he⟩ := exists_next_equiv hc
  set u : ℤ → A := fun r => r.negOnePow • τ (K.X r) (prevD r h.hom) with hu
  have hfin : (Function.support u).Finite := hK.support_finite fun r => prevD r h.hom
  have hfin' : (Function.support fun r : ℤ => u (e r)).Finite :=
    hfin.preimage (Set.injOn_of_injective e.injective)
  have key : ∀ r : ℤ, r.negOnePow • τ (K.X r) (F.f r) =
      (u r - u (e r)) + r.negOnePow • τ (K.X r) (G.f r) := by
    intro r
    have h1 : τ (K.X r) (dNext r h.hom) = τ (K.X (e r)) (prevD (e r) h.hom) := by
      rw [dNext_eq h.hom (he r).1, prevD_eq h.hom (he r).1, hτ]
    rw [h.comm r, map_add, map_add, h1, smul_add, smul_add, hu]
    simp only [(he r).2, Units.neg_smul]
    abel
  have hsub : (Function.support fun r : ℤ => u r - u (e r)).Finite :=
    (hfin.union hfin').subset (Function.support_sub _ _)
  rw [finsum_congr key, finsum_add_distrib hsub (hK.support_finite fun r => G.f r),
    finsum_sub_distrib hfin hfin', finsum_comp_equiv e (f := u), sub_self, zero_add]

/-- Homotopy equivalent trace finite complexes have the same alternating sum of dimensions. -/
theorem IsTraceFinite.eulerChar_eq_of_homotopyEquiv (hK : IsTraceFinite τ K)
    (hL : IsTraceFinite τ L) (hc : c = ComplexShape.up ℤ ∨ c = ComplexShape.down ℤ)
    (hτ : ∀ {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X), τ X (f ≫ g) = τ Y (g ≫ f))
    (e : HomotopyEquiv K L) :
    ∑ᶠ r : ℤ, r.negOnePow • τ (K.X r) (𝟙 (K.X r)) =
      ∑ᶠ r : ℤ, r.negOnePow • τ (L.X r) (𝟙 (L.X r)) := by
  have h1 := hK.finsum_eq_of_homotopy hc hτ e.homotopyHomInvId
  have h2 := hL.finsum_eq_of_homotopy hc hτ e.homotopyInvHomId
  simp only [HomologicalComplex.id_f, HomologicalComplex.comp_f] at h1 h2
  rw [← h1, ← h2]
  exact finsum_congr fun r => by rw [hτ]

/-- A trace finite complex whose identity is null-homotopic has alternating sum of dimensions
zero. -/
theorem IsTraceFinite.eulerChar_eq_zero (hK : IsTraceFinite τ K)
    (hc : c = ComplexShape.up ℤ ∨ c = ComplexShape.down ℤ)
    (hτ : ∀ {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X), τ X (f ≫ g) = τ Y (g ≫ f))
    (h : Homotopy (𝟙 K) 0) : ∑ᶠ r : ℤ, r.negOnePow • τ (K.X r) (𝟙 (K.X r)) = 0 := by
  have h1 := hK.finsum_eq_of_homotopy hc hτ h
  simp only [HomologicalComplex.id_f] at h1
  rw [h1]
  simp

end BarNatan
