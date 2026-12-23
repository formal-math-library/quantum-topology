/-
Restriction of relative sections along a simplicial subset on which they are prescribed.
-/
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.RestrictionAdjoint
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.Transport

/-!
# Restriction of relative sections is a trivial fibration when families extend

Let sections on `W` be prescribed on `A`, and sections on `W₁` on a part `A₁` of it.  If every
family of sections on `W₁` extends to one on `W`, any given extension over part of the parameters
being kept, then restriction to `W₁` is a trivial fibration, and so one of the two has a final
vertex when the other has.

## Main results

* `FieldTheoryResults.DefectTriple.HasExtensions`: the extensions.
* `FieldTheoryResults.DefectTriple.HasExtensions.exists_trivialFibration`.
* `FieldTheoryResults.DefectTriple.HasExtensions.exists_isStronglyFinal_iff`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {A A₁ W W₁ S V : SSet.{u}} (q : V ⟶ S) (v : W ⟶ S) (j : W₁ ⟶ W)
  (P : (W ⟶ V) → Prop) (P₁ : (W₁ ⟶ V) → Prop) (m : A ⟶ W) (m₁ : A₁ ⟶ W₁) (a : A₁ ⟶ A)
  (B : A ⟶ V)

/-- The families on `W₁` with the property `P₁` that are `B` on `A₁` extend to families on `W`
with the property `P` that are `B` on `A`, given extensions being kept. -/
def HasExtensions : Prop :=
  ∀ ⦃T₀ T : SSet.{u}⦄ (i : T₀ ⟶ T) [Mono i] (f₀ : W ⊗ T₀ ⟶ V) (f₁ : W₁ ⊗ T ⟶ V),
    f₀ ≫ q = fst W T₀ ≫ v → f₁ ≫ q = fst W₁ T ≫ j ≫ v →
      j ▷ T₀ ≫ f₀ = W₁ ◁ i ≫ f₁ → m ▷ T₀ ≫ f₀ = fst A T₀ ≫ B →
        m₁ ▷ T ≫ f₁ = fst A₁ T ≫ a ≫ B → (∀ t, P (lift (𝟙 W) (SSet.const t) ≫ f₀)) →
          (∀ t, P₁ (lift (𝟙 W₁) (SSet.const t) ≫ f₁)) →
            ∃ g : W ⊗ T ⟶ V, g ≫ q = fst W T ≫ v ∧ j ▷ T ≫ g = f₁ ∧ W ◁ i ≫ g = f₀ ∧
              m ▷ T ≫ g = fst A T ≫ B ∧ ∀ t, P (lift (𝟙 W) (SSet.const t) ≫ g)

variable {q v j P P₁ m m₁ a B}

/-- **Restriction is a trivial fibration** when families extend. -/
theorem HasExtensions.exists_trivialFibration (h : HasExtensions q v j P P₁ m m₁ a B)
    (ha : m₁ ≫ j = a ≫ m)
    (hP : ∀ f : W ⟶ V, f ≫ q = v → m ≫ f = B → P f → P₁ (j ≫ f)) :
    ∃ r : (relativeSections q v P m B : SSet.{u}) ⟶
        (relativeSections q (j ≫ v) P₁ m₁ (a ≫ B) : SSet.{u}),
      r ≫ (relativeSections q (j ≫ v) P₁ m₁ (a ≫ B)).ι =
          (relativeSections q v P m B).ι ≫ (MonoidalClosed.pre j).app V ∧
        SSet.trivialFibrations r := by
  let Y := relativeSections q v P m B
  let X := relativeSections q (j ≫ v) P₁ m₁ (a ≫ B)
  let r : (Y : SSet.{u}) ⟶ (X : SSet.{u}) := Subcomplex.lift (curry (j ▷ _ ≫ uncurry Y.ι))
    (range_curry_le_relativeSections _
      (by rw [Category.assoc, uncurry_relativeSections_comp, whiskerRight_fst_assoc])
      (by rw [← comp_whiskerRight_assoc, ha, comp_whiskerRight_assoc,
        whiskerRight_uncurry_relativeSections, whiskerRight_fst_assoc])
      fun y => by
        have e : lift (𝟙 W₁) (SSet.const y) ≫ j ▷ _ ≫ uncurry Y.ι =
            j ≫ lift (𝟙 W) (SSet.const y) ≫ uncurry Y.ι := by
          rw [lift_whiskerRight_assoc, comp_lift_assoc, Category.id_comp, Category.comp_id,
            comp_const]
        rw [e]
        refine hP _ (relativeSections_vertex y).2 ?_ (relativeSections_vertex y).1
        rw [comp_lift_assoc, Category.comp_id, comp_const]
        have h' : lift m (SSet.const y) =
            lift (𝟙 A) (SSet.const y) ≫ m ▷ (Y : SSet.{u}) := by
          rw [lift_whiskerRight, Category.id_comp]
        rw [h', Category.assoc, whiskerRight_uncurry_relativeSections, lift_fst_assoc,
          Category.id_comp])
  refine ⟨r, ?_, fun {T₀ T} i hi => ⟨fun {σ τ} sq => ?_⟩⟩
  · apply uncurry_injective
    rw [Subcomplex.lift_ι, uncurry_curry, SectionKan.uncurry_pre]
  · have : Mono i := hi
    let f₀ : W ⊗ T₀ ⟶ V := uncurry (σ ≫ Y.ι)
    let f₁ : W₁ ⊗ T ⟶ V := uncurry (τ ≫ X.ι)
    have h₀ : f₀ ≫ q = fst W T₀ ≫ v := by
      simp only [f₀]
      rw [uncurry_natural_left, Category.assoc, uncurry_relativeSections_comp,
        whiskerLeft_fst_assoc]
    have h₁ : f₁ ≫ q = fst W₁ T ≫ j ≫ v := by
      simp only [f₁]
      rw [uncurry_natural_left, Category.assoc, uncurry_relativeSections_comp,
        whiskerLeft_fst_assoc]
    have hj : j ▷ T₀ ≫ f₀ = W₁ ◁ i ≫ f₁ := by
      have := congrArg (fun φ => uncurry (φ ≫ X.ι)) sq.w
      simp only [Category.assoc] at this
      rw [uncurry_natural_left, uncurry_natural_left _ (τ ≫ X.ι), Subcomplex.lift_ι,
        uncurry_curry, ← Category.assoc, whisker_exchange, Category.assoc,
        ← uncurry_natural_left] at this
      exact this
    have hA₀ : m ▷ T₀ ≫ f₀ = fst A T₀ ≫ B := by
      simp only [f₀]
      rw [uncurry_natural_left, ← Category.assoc, ← whisker_exchange, Category.assoc,
        whiskerRight_uncurry_relativeSections, whiskerLeft_fst_assoc]
    have hA : m₁ ▷ T ≫ f₁ = fst A₁ T ≫ a ≫ B := by
      simp only [f₁]
      rw [uncurry_natural_left, ← Category.assoc, ← whisker_exchange, Category.assoc,
        whiskerRight_uncurry_relativeSections, whiskerLeft_fst_assoc]
    have hvert : ∀ {W' T' : SSet.{u}} {Z : ((ihom W').obj V).Subcomplex}
        (φ : T' ⟶ (Z : SSet.{u})) (t : T' _⦋0⦌),
        lift (𝟙 W') (SSet.const t) ≫ uncurry (φ ≫ Z.ι) =
          lift (𝟙 W') (SSet.const (φ.app _ t)) ≫ uncurry Z.ι := fun {W' T' Z} φ t => by
      rw [uncurry_natural_left, lift_whiskerLeft_assoc, const_comp]
    obtain ⟨g, hgq, hgj, hgi, hgm, hgP⟩ := h i f₀ f₁ h₀ h₁ hj hA₀ hA
      (fun t => by rw [hvert]; exact (relativeSections_vertex _).1)
      (fun t => by rw [hvert]; exact (relativeSections_vertex _).1)
    refine ⟨⟨Subcomplex.lift (curry g) (range_curry_le_relativeSections g hgq hgm hgP), ?_, ?_⟩⟩
    · rw [← cancel_mono Y.ι, Category.assoc, Subcomplex.lift_ι]
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry, hgi]
    · rw [← cancel_mono X.ι, Category.assoc, Subcomplex.lift_ι]
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry, ← Category.assoc, whisker_exchange, Category.assoc,
        ← uncurry_natural_left, Subcomplex.lift_ι, uncurry_curry, hgj]

/-- **Final vertices pass both ways** along restriction when families extend. -/
theorem HasExtensions.exists_isStronglyFinal_iff (h : HasExtensions q v j P P₁ m m₁ a B)
    (ha : m₁ ≫ j = a ≫ m)
    (hP : ∀ f : W ⟶ V, f ≫ q = v → m ≫ f = B → P f → P₁ (j ≫ f)) :
    (∃ z : (relativeSections q v P m B : SSet.{u}) _⦋0⦌, IsStronglyFinal z) ↔
      ∃ z : (relativeSections q (j ≫ v) P₁ m₁ (a ≫ B) : SSet.{u}) _⦋0⦌, IsStronglyFinal z := by
  obtain ⟨r, -, hr⟩ := h.exists_trivialFibration ha hP
  refine ⟨fun ⟨z, hz⟩ => ⟨r.app _ z, hz.app_of_trivialFibration hr⟩, fun ⟨z, hz⟩ => ?_⟩
  have : Mono (SSet.yonedaEquiv.symm z) :=
    (NatTrans.mono_iff_mono_app _).2 fun k => (mono_iff_injective _).2 fun a b _ =>
      SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _
  obtain ⟨e, he⟩ : ∃ e, r.app _ e = z := by
    have hlift := hr (SSet.Subcomplex.ι (⊥ : (Δ[0] : SSet.{u}).Subcomplex))
      (MorphismProperty.monomorphisms.infer_property _)
    let empty : ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶
        (relativeSections q v P m B : SSet.{u}) :=
      { app := fun d => ↾fun x => x.2.elim
        naturality := fun d d' f => ConcreteCategory.hom_ext _ _ fun x => x.2.elim }
    have sq : CommSq empty (SSet.Subcomplex.ι ⊥) r (SSet.yonedaEquiv.symm z) :=
      ⟨by ext d x; exact x.2.elim⟩
    refine ⟨SSet.yonedaEquiv sq.lift, ?_⟩
    have := congrArg SSet.yonedaEquiv sq.fac_right
    rwa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at this
  exact ⟨e, IsStronglyFinal.of_trivialFibration hr (he.symm ▸ hz)⟩

end FieldTheoryResults.DefectTriple

end
