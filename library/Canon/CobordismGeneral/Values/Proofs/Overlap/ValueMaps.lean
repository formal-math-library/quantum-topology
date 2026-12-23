import Canon.CobordismLow.Structured.Proofs.Opens.Deform

/-!
# Maps of bordisms with fields given on the values with a property

A continuous map defined on the values with a property, admissible on tangent spaces of the right
dimension, moves the bordisms all of whose values have the property to bordisms with fields of
another kind, without moving any point.  A continuous family of such maps gives homotopies.  So a
map with a strict left inverse which is also a right inverse up to such a family is a weak
equivalence at every index.

## Main definitions

* `CobordismGeneral.Values.valueMap`: the map of diagrams of a map of values.
* `CobordismGeneral.Values.valueDeform`: the homotopy of a family of maps of values.

## Main results

* `CobordismGeneral.Values.isWeakEquivalence_valueMap_app`: retractions with a deformation.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat MonoidalCategory
open CobordismLow.Opens (fieldBord valueSub value)
open scoped unitInterval

noncomputable section

namespace CobordismGeneral.Values

variable {n : ℕ} {D E : FieldType n} {P : D.Value → Prop} {Q : E.Value → Prop}

/-- A map of values is admissible on the values with a property when it keeps admissibility for
subspaces of the dimension of the bordisms. -/
def IsValueMap (v : C({x : D.Value // P x}, E.Value)) : Prop :=
  ∀ (W : Submodule ℝ (Ambient n)) (x : {x : D.Value // P x}), FiniteDimensional ℝ W →
    Module.finrank ℝ W = n → D.IsAdmissible W x.1 → E.IsAdmissible W (v x)

section Family

variable {m : ℕ} {k : Fin n → ℕ} {a : SimplexCategory}

/-- A family with the field moved, at each parameter, by a map of the values with a property at a
time. -/
def moveValue (v : C(I × {x : D.Value // P x}, E.Value))
    (hv : ∀ t, IsValueMap (v.comp ⟨fun x ↦ (t, x), continuous_const.prodMk continuous_id⟩))
    (u : C(TopologicalSimplex a.len, I)) (τ : StructuredFamily (fieldStructure D) m k a)
    (h : ∀ p, P (value τ p)) : StructuredFamily (fieldStructure E) m k a :=
  ⟨τ.family, ({
    value := fun p ↦ v (u p.1.2, ⟨value τ p, h p⟩)
    continuous_value := v.continuous.comp
      ((u.continuous.comp (continuous_snd.comp continuous_subtype_val)).prodMk
        ((τ.str : TangentField D τ.family.total).continuous_value.subtype_mk _))
    isAdmissible := fun p ↦
      let r := τ.family.finrank_verticalTangent_total p.2
      hv _ _ _ r.2 r.1 ((τ.str : TangentField D τ.family.total).isAdmissible p) } :
    TangentField E τ.family.total)⟩

/-- A family with the field composed with a map of the values with a property. -/
def applyValue (v : C({x : D.Value // P x}, E.Value)) (hv : IsValueMap v)
    (τ : StructuredFamily (fieldStructure D) m k a) (h : ∀ p, P (value τ p)) :
    StructuredFamily (fieldStructure E) m k a :=
  ⟨τ.family, ({
    value := fun p ↦ v ⟨value τ p, h p⟩
    continuous_value := v.continuous.comp
      ((τ.str : TangentField D τ.family.total).continuous_value.subtype_mk _)
    isAdmissible := fun p ↦
      let r := τ.family.finrank_verticalTangent_total p.2
      hv _ _ r.2 r.1 ((τ.str : TangentField D τ.family.total).isAdmissible p) } :
    TangentField E τ.family.total)⟩

end Family

/-- **The map of bordisms of a map of values**: it moves no point. -/
def valueMap (v : C({x : D.Value // P x}, E.Value)) (hv : IsValueMap v)
    (hQ : ∀ x, Q (v x)) : (valueSub D P).toDiagram ⟶ (valueSub E Q).toDiagram where
  app _ :=
    { app := fun _ ↦ ↾fun z ↦
        ⟨applyValue v hv (z.1 : StructuredFamily (fieldStructure D) _ _ _) z.2, fun _ ↦ hQ _⟩
      naturality := fun _ _ _ ↦ rfl }
  naturality _ _ _ := rfl

section Deform

variable (v : C(I × {x : D.Value // P x}, E.Value))
  (hv : ∀ t, IsValueMap (v.comp ⟨fun x ↦ (t, x), continuous_const.prodMk continuous_id⟩))
  (hQ : ∀ t x, Q (v (t, x)))

/-- The homotopy of a family of maps of values, at an index. -/
def valueDeform (d : CobordismLow.Local.Index n) :
    (valueSub D P).toDiagram.obj d ⊗ Δ[1] ⟶ (valueSub E Q).toDiagram.obj d where
  app _ := ↾fun z ↦
    ⟨moveValue v hv (edgeParam z.2) (z.1.1 : StructuredFamily (fieldStructure D) _ _ _) z.1.2,
      fun _ ↦ hQ _ _⟩
  naturality L L' f := ConcreteCategory.hom_ext _ _ fun z ↦ by
    refine Subtype.ext (StructuredFamily.eq_of_value_eq rfl fun p hp hp' ↦ ?_)
    exact congrArg (fun t : I ↦ v (t, _)) (DFunLike.congr_fun (edgeParam_map f z.2) p.2)

end Deform

/-- **Retractions with a deformation.** A map of values `i` with a map `r` back such that `r`
after `i` is the identity and `i` after `r` is joined to the identity by a family of maps of
values, on admissible values, gives a weak equivalence at every index. -/
theorem isWeakEquivalence_valueMap_app
    (i : C({x : D.Value // P x}, E.Value)) (hi : IsValueMap i) (hiQ : ∀ x, Q (i x))
    (r : C({x : E.Value // Q x}, D.Value)) (hr : IsValueMap r) (hrP : ∀ x, P (r x))
    (hri : ∀ x, r ⟨i x, hiQ x⟩ = x.1)
    (H : C(I × {x : E.Value // Q x}, E.Value))
    (hH : ∀ t, IsValueMap (H.comp ⟨fun x ↦ (t, x), continuous_const.prodMk continuous_id⟩))
    (hHQ : ∀ t x, Q (H (t, x)))
    (hH₀ : ∀ (W : Submodule ℝ (Ambient n)) x, E.IsAdmissible W x.1 → H (0, x) = x.1)
    (hH₁ : ∀ x, H (1, x) = i ⟨r x, hrP x⟩) (d : CobordismLow.Local.Index n) :
    HigherCat.IsWeakEquivalence ((valueMap i hi hiQ).app d) := by
  refine isWeakEquivalence_of_homotopyInverse _ ((valueMap r hr hrP).app d) ?_ ?_
  · refine congrArg HomotopyClass.mk (SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
    refine Subtype.ext (StructuredFamily.eq_of_value_eq ?_ fun p hp hp' ↦ hri _)
    rfl
  · refine (HomotopyClass.mk_eq_of_homotopy (f := 𝟙 _)
      (g := (valueMap r hr hrP).app d ≫ (valueMap i hi hiQ).app d)
      { h := valueDeform H hH hHQ d
        h₀ := ?_
        h₁ := ?_
        rel := ?_ }).symm
    · refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
      refine Subtype.ext (StructuredFamily.eq_of_value_eq ?_ fun p hp hp' ↦ ?_)
      · rfl
      have e : edgeParam ((SSet.ι₀ : (valueSub E Q).toDiagram.obj d ⟶ _).app L z).2 p.2 = (0 : I) :=
        Subtype.ext (edgeParam_ι₀ z p.2)
      exact (congrArg (fun t : I ↦ H (t, _)) e).trans (hH₀ _ _
        ((z.1.2 : TangentField E _).isAdmissible ⟨p, hp'⟩))
    · refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
      refine Subtype.ext (StructuredFamily.eq_of_value_eq ?_ fun p hp hp' ↦ ?_)
      · rfl
      have e : edgeParam ((SSet.ι₁ : (valueSub E Q).toDiagram.obj d ⟶ _).app L z).2 p.2 = (1 : I) :=
        Subtype.ext (edgeParam_ι₁ z p.2)
      exact (congrArg (fun t : I ↦ H (t, _)) e).trans (hH₁ _)
    · ext _ ⟨⟨_, hx⟩, _⟩
      simp at hx

end CobordismGeneral.Values
