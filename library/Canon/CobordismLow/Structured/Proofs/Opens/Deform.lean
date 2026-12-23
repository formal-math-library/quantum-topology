import Canon.CobordismLow.Structured.Proofs.Opens.Fields
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.EdgeParam

/-!
# Deformations of values of fields

A continuous family of maps of values over the unit interval, each keeping admissibility, gives
homotopies between the maps it induces at its ends on bordisms with fields.  So bordisms whose
values have one property model those whose values have a weaker one as soon as the values with
the weaker property deform into those with the stronger one, keeping both.

## Main definitions

* `CobordismLow.Opens.deformMap v hv d`: the homotopy at an index.

## Main results

* `CobordismLow.Opens.homotopyClass_fieldBordMap_eq`: maps of values joined by such a family
  induce homotopic maps.
* `CobordismLow.Opens.isWeakEquivalence_homOfLE_valueSub`: the inclusion of a deformation retract.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat MonoidalCategory
open scoped unitInterval

noncomputable section

namespace CobordismLow.Opens

variable {n : ℕ} {D E : FieldType n} (v : C(I × D.Value, E.Value))

/-- The map of values at a time of a family of maps of values. -/
def atTime (t : I) : C(D.Value, E.Value) :=
  v.comp ⟨fun x ↦ (t, x), continuous_const.prodMk continuous_id⟩

variable (hv : ∀ t W x, D.IsAdmissible W x → E.IsAdmissible W (atTime v t x))

section Family

variable {m : ℕ} {k : Fin n → ℕ} {a : SimplexCategory}

/-- A family with the field moved, at each parameter, by the map of values at a time. -/
def deformValue (u : C(TopologicalSimplex a.len, I))
    (τ : StructuredFamily (fieldStructure D) m k a) : StructuredFamily (fieldStructure E) m k a :=
  ⟨τ.family, ({
    value := fun p ↦ v (u p.1.2, value τ p)
    continuous_value := v.continuous.comp
      ((u.continuous.comp (continuous_snd.comp continuous_subtype_val)).prodMk
        (τ.str : TangentField D τ.family.total).continuous_value)
    isAdmissible := fun p ↦
      hv _ _ _ ((τ.str : TangentField D τ.family.total).isAdmissible p) } :
    TangentField E τ.family.total)⟩

/-- The moved field at a constant time is the field composed with the map of values then. -/
theorem deformValue_eq_mapValue (u : C(TopologicalSimplex a.len, I)) {t : I} (hu : ∀ s, u s = t)
    (τ : StructuredFamily (fieldStructure D) m k a) :
    deformValue v hv u τ = mapValue (atTime v t) τ fun p ↦
      hv _ _ _ ((τ.str : TangentField D τ.family.total).isAdmissible p) :=
  StructuredFamily.eq_of_value_eq rfl fun p _ _ ↦
    congrArg (fun s ↦ v (s, _)) (hu p.2)

/-- Moving the field commutes with reindexing. -/
theorem deformValue_reindex {m' : ℕ} {k' : Fin n → ℕ} (u : C(TopologicalSimplex a.len, I))
    (τ : StructuredFamily (fieldStructure D) m k a) (φ : Fin m → Option (Fin m'))
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) :
    deformValue v hv u (τ.reindex φ g (𝟙 a)) = (deformValue v hv u τ).reindex φ g (𝟙 a) :=
  StructuredFamily.eq_of_value_eq rfl fun p hp hp' ↦ by
    have h : u p.2 = u (TopologicalSimplex.map (𝟙 a) p.2) := by
      rw [TopologicalSimplex.map_id, ContinuousMap.id_apply]
    exact congrArg (fun t : I ↦ v (t, _)) h

end Family

/-- The homotopy of bordisms with fields given by a family of maps of values. -/
def deformMap (d : Local.Index n) : (fieldBord D).obj d ⊗ Δ[1] ⟶ (fieldBord E).obj d where
  app _ := ↾fun z ↦ deformValue v hv (edgeParam z.2) z.1
  naturality L L' f := ConcreteCategory.hom_ext _ _ fun z ↦ by
    refine StructuredFamily.eq_of_value_eq rfl fun p hp hp' ↦ ?_
    exact congrArg (fun t : I ↦ v (t, _)) (DFunLike.congr_fun (edgeParam_map f z.2) p.2)

/-- The homotopies are natural in the index. -/
theorem map_deformMap {d d' : Local.Index n} (u : d ⟶ d') :
    (fieldBord D).map u ▷ _ ≫ deformMap v hv d' = deformMap v hv d ≫ (fieldBord E).map u := by
  refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  exact (congrArg (deformValue v hv (edgeParam z.2)) (fieldBord_map_apply u z.1)).trans
    ((deformValue_reindex v hv (edgeParam z.2) _ _ _).trans (fieldBord_map_apply u _).symm)

/-- The homotopy starts at the map of values at time zero. -/
theorem ι₀_deformMap (d : Local.Index n) :
    SSet.ι₀ ≫ deformMap v hv d = (fieldBordMap (atTime v 0) (hv 0)).app d :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    deformValue_eq_mapValue v hv _ (fun s ↦ Subtype.ext (edgeParam_ι₀ x s)) _

/-- The homotopy ends at the map of values at time one. -/
theorem ι₁_deformMap (d : Local.Index n) :
    SSet.ι₁ ≫ deformMap v hv d = (fieldBordMap (atTime v 1) (hv 1)).app d :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    deformValue_eq_mapValue v hv _ (fun s ↦ Subtype.ext (edgeParam_ι₁ x s)) _

/-- Maps of values joined by a family of such maps induce homotopic maps at every index. -/
theorem homotopyClass_fieldBordMap_eq (d : Local.Index n) :
    HomotopyClass.mk ((fieldBordMap (atTime v 0) (hv 0)).app d) =
      HomotopyClass.mk ((fieldBordMap (atTime v 1) (hv 1)).app d) :=
  HomotopyClass.mk_eq_of_homotopy
    { h := deformMap v hv d
      h₀ := ι₀_deformMap v hv d
      h₁ := ι₁_deformMap v hv d
      rel := by
        ext _ ⟨⟨_, hx⟩, _⟩
        simp at hx }

/-- A family of maps of values keeping a property keeps the families having it at all values. -/
theorem deformMap_mem {P : D.Value → Prop} {Q : E.Value → Prop}
    (h : ∀ t x, P x → Q (atTime v t x)) {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    (z : ((fieldBord D).obj d ⊗ Δ[1]).obj L) (hz : (valueSub D P).Mem z.1) :
    (valueSub E Q).Mem ((deformMap v hv d).app L z) :=
  fun p ↦ h _ _ (hz p)

section Retract

variable {P Q : D.Value → Prop}

/-- A stronger property gives a smaller subdiagram. -/
theorem valueSub_mono (h : ∀ x, P x → Q x) : valueSub D P ≤ valueSub D Q :=
  fun _ _ _ hz p ↦ h _ (hz p)

/-- When the values with a property deform, through maps keeping it and a stronger one, into those
with the stronger one, the bordisms with the stronger include by a weak equivalence into those
with the weaker, at every index. -/
theorem isWeakEquivalence_homOfLE_valueSub (hPQ : ∀ x, P x → Q x) (v : C(I × D.Value, D.Value))
    (hv : ∀ t W x, D.IsAdmissible W x → D.IsAdmissible W (atTime v t x))
    (h₀ : ∀ x, atTime v 0 x = x) (h₁ : ∀ x, Q x → P (atTime v 1 x))
    (hP : ∀ t x, P x → P (atTime v t x)) (hQ : ∀ t x, Q x → Q (atTime v t x))
    (d : Local.Index n) :
    HigherCat.IsWeakEquivalence ((Local.Sub.homOfLE (valueSub_mono hPQ)).app d) := by
  let S := (valueSub D P).set d
  let T := (valueSub D Q).set d
  let i : (S : SSet.{0}) ⟶ (T : SSet.{0}) :=
    (Local.Sub.homOfLE (valueSub_mono hPQ)).app d
  have hid : (fieldBordMap (atTime v 0) (hv 0)).app d = 𝟙 _ :=
    SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
      refine StructuredFamily.eq_of_value_eq ?_ fun p hp hp' ↦ h₀ _
      rfl
  let r : (T : SSet.{0}) ⟶ (S : SSet.{0}) :=
    Subfunctor.lift (T.ι ≫ SSet.ι₁ ≫ deformMap v hv d) (by
      rintro L - ⟨z, rfl⟩
      exact fun p ↦ by
        have h : edgeParam ((SSet.ι₁ : (fieldBord D).obj d ⟶ _).app L z.1).2 p.1.2 = (1 : I) :=
          Subtype.ext (edgeParam_ι₁ z.1 p.1.2)
        exact (congrArg (fun t : I ↦ P (v (t, _))) h).mpr (h₁ _ (z.2 p)))
  let H : (S : SSet.{0}) ⊗ Δ[1] ⟶ (S : SSet.{0}) :=
    Subfunctor.lift (S.ι ▷ _ ≫ deformMap v hv d) (by
      rintro L - ⟨z, rfl⟩
      exact deformMap_mem v hv hP _ z.1.2)
  let K : (T : SSet.{0}) ⊗ Δ[1] ⟶ (T : SSet.{0}) :=
    Subfunctor.lift (T.ι ▷ _ ≫ deformMap v hv d) (by
      rintro L - ⟨z, rfl⟩
      exact deformMap_mem v hv hQ _ z.1.2)
  have hi : i ≫ T.ι = S.ι := rfl
  have hr : r ≫ S.ι = T.ι ≫ SSet.ι₁ ≫ deformMap v hv d := Subfunctor.lift_ι _ _
  have hH : H ≫ S.ι = S.ι ▷ _ ≫ deformMap v hv d := Subfunctor.lift_ι _ _
  have hK : K ≫ T.ι = T.ι ▷ _ ≫ deformMap v hv d := Subfunctor.lift_ι _ _
  have h0 : SSet.ι₀ ≫ deformMap v hv d = 𝟙 _ := (ι₀_deformMap v hv d).trans hid
  refine isWeakEquivalence_of_homotopyInverse i r ?_ ?_
  · refine (HomotopyClass.mk_eq_of_homotopy (f := 𝟙 _) (g := i ≫ r)
      { h := H
        h₀ := ?_
        h₁ := ?_
        rel := ?_ }).symm
    · rw [← cancel_mono S.ι, Category.assoc, hH, SSet.ι₀_comp_assoc, h0]
      simp
    · rw [← cancel_mono S.ι, Category.assoc, hH, SSet.ι₁_comp_assoc]
      exact (((Category.assoc _ _ _).trans (congrArg (i ≫ ·) hr)).trans
        ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) hi))).symm
    · ext _ ⟨⟨_, hx⟩, _⟩
      simp at hx
  · refine (HomotopyClass.mk_eq_of_homotopy (f := 𝟙 _) (g := r ≫ i)
      { h := K
        h₀ := ?_
        h₁ := ?_
        rel := ?_ }).symm
    · rw [← cancel_mono T.ι, Category.assoc, hK, SSet.ι₀_comp_assoc, h0]
      simp
    · rw [← cancel_mono T.ι, Category.assoc, hK, SSet.ι₁_comp_assoc]
      exact (((Category.assoc _ _ _).trans (congrArg (r ≫ ·) hi)).trans hr).symm
    · ext _ ⟨⟨_, hx⟩, _⟩
      simp at hx

end Retract

end CobordismLow.Opens
