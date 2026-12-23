/-
The equations of the handles at the labels of one circle.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.LocalEquations
import Canon.Lemmas.FusionFieldTheory.Boundary.LinearHoms
import Canon.Lemmas.FusionFieldTheory.Boundary.RegularCap

/-!
# The labels of a cut circle

Let a label `t` of a circle, a bimodule functor to vector spaces, have a left adjoint `s`.
The transformations from `t` into a label `b` are the value of `s ≫ b` at the unit. So if they
are a line, cutting `b` along the circle, `(t ≫ s) ≫ b`, gives `t` again, and if they vanish it
gives zero. A 1-handle on such a circle is therefore a multiple of the sum of all loops, and a
2-handle takes every loop to one multiple of a non-zero map into the cut and kills the labels
without lines.

## Main results

* `FusionFieldTheory.Handles.nonempty_cut_iso`: the cut of a label with a line.
* `FusionFieldTheory.Handles.cut_hom_eq_zero`: the cut of a label without morphisms.
* `FusionFieldTheory.Handles.cut_cell_ne_zero`: the cell of two half discs.
* `FusionFieldTheory.Handles.exists_oneHandle_eq_smul_sum`: **the equation of a 1-handle.**
* `FusionFieldTheory.Handles.exists_twoHandle_eq_smul`: **the equation of a 2-handle.**
-/

open CategoryTheory Module TensorCat TensorCat.FinBimodCat
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.Handles

open TensorCat.FinTensorCat (vect)

variable {k : Type} [Field k] {Q : FinBimodCat k (vect k) (vect k)}
  {s : regular (vect k) ⟶ Q} {t : Q ⟶ regular (vect k)} (adj : Bicategory.Adjunction s t)
  {b : Q ⟶ regular (vect k)} (σ : t ⟶ b)

open scoped MonoidalCategory in
include adj in
/-- A vector spans the value at the unit of `s ≫ b` if a morphism spans those from `t` to `b`. -/
theorem exists_span_obj_unit (hspan : ∀ x : t ⟶ b, ∃ a : k, x = a • σ) :
    ∃ v₀ : (show FGModuleCat.{0} k from (s ≫ b).toFunctor.obj (𝟙_ (FGModuleCat.{0} k))),
      (v₀ = 0 ↔ σ = 0) ∧ ∀ v, ∃ a : k, v = a • v₀ := by
  let o : FinBimodCat k (vect k) (vect k) := regular (vect k)
  have hsmul : ∀ (a : k) (x : t ≫ 𝟙 o ⟶ b),
      adj.homEquiv₁.symm (a • x) = a • adj.homEquiv₁.symm x := fun a x => by
    have this : s ◁ (a • x) = a • (s ◁ x : s ≫ t ≫ 𝟙 o ⟶ s ≫ b) :=
      (Bicategory.precomp o s).map_smul (f := x) a
    rw [Bicategory.Adjunction.homEquiv₁_symm_apply, Bicategory.Adjunction.homEquiv₁_symm_apply,
      this, Linear.comp_smul, Linear.comp_smul, Linear.comp_smul]
  have := isEquivalence_evalUnit_vect (k := k) o
  let w : 𝟙 o ⟶ s ≫ b := adj.homEquiv₁.symm ((Bicategory.rightUnitor t).hom ≫ σ)
  let V : FGModuleCat.{0} k := (s ≫ b).toFunctor.obj (𝟙_ (FGModuleCat.{0} k))
  let φ : 𝟙_ (FGModuleCat.{0} k) ⟶ V :=
    w.1.app (𝟙_ (FGModuleCat.{0} k))
  let atOne (f : 𝟙 o ⟶ s ≫ b) : V :=
    (show 𝟙_ (FGModuleCat.{0} k) ⟶ V from f.1.app (𝟙_ (FGModuleCat.{0} k))).hom.hom (1 : k)
  refine ⟨φ.hom.hom (1 : k), ⟨fun h0 => ?_, fun h0 => ?_⟩, fun v => ?_⟩
  · have hw : w = (0 : k) • w := (evalUnit o).map_injective <| by
      refine FGModuleCat.hom_ext (LinearMap.ext_ring ?_)
      change φ.hom.hom (1 : k) = (0 : k) • φ.hom.hom (1 : k)
      rw [zero_smul, h0]
    have := adj.homEquiv₁.symm.injective
      (hw.trans (hsmul 0 ((Bicategory.rightUnitor t).hom ≫ σ)).symm)
    rwa [zero_smul, Preadditive.IsIso.comp_left_eq_zero] at this
  · have hw : w = (0 : k) • w :=
      calc w = adj.homEquiv₁.symm ((0 : k) • ((Bicategory.rightUnitor t).hom ≫ σ)) :=
              congrArg adj.homEquiv₁.symm (by rw [h0, Limits.comp_zero, smul_zero])
        _ = (0 : k) • w := hsmul _ _
    exact (congrArg atOne hw).trans (zero_smul k (φ.hom.hom (1 : k)))
  · let ψ : ∀ (W : FGModuleCat.{0} k) (_ : W), 𝟙_ (FGModuleCat.{0} k) ⟶ W := fun W y =>
      FGModuleCat.ofHom (LinearMap.toSpanSingleton k W y)
    obtain ⟨x, hx⟩ := (evalUnit o).map_surjective (X := 𝟙 o) (Y := s ≫ b) (ψ V v)
    obtain ⟨a, ha⟩ := hspan ((Bicategory.rightUnitor t).inv ≫ adj.homEquiv₁ x)
    have hxw : x = a • w := by
      rw [← hsmul, ← Linear.comp_smul, ← ha, Iso.hom_inv_id_assoc, Equiv.symm_apply_apply]
    refine ⟨a, ?_⟩
    have h := congrArg atOne hxw
    simp only [atOne, show x.1.app (𝟙_ (FGModuleCat.{0} k)) = ψ V v from hx] at h
    exact (one_smul k v).symm.trans h

include adj in
/-- **The cut of a label with a line.** If a non-zero morphism spans those from `t` to `b`, then
`b` cut along the circle is `t`. -/
theorem nonempty_cut_iso (hσ : σ ≠ 0) (hspan : ∀ x : t ⟶ b, ∃ a : k, x = a • σ) :
    Nonempty ((t ≫ s) ≫ b ≅ t) := by
  obtain ⟨v₀, hv₀, hv⟩ := exists_span_obj_unit adj σ hspan
  obtain ⟨e⟩ := Boundary.nonempty_iso_id_of_finrank (s ≫ b)
    (finrank_eq_one v₀ (fun h => hσ (hv₀.1 h)) fun v => (hv v).imp fun _ h => h.symm)
  exact ⟨α_ t s b ≪≫ Bicategory.whiskerLeftIso t e ≪≫ ρ_ t⟩

include adj in
/-- **The cut of a label without morphisms.** If no non-zero morphism goes from `t` to `b`, then
none goes into `b` cut along the circle. -/
theorem cut_hom_eq_zero (h : ∀ x : t ⟶ b, x = 0) {b' : Q ⟶ regular (vect k)}
    (f : b' ⟶ (t ≫ s) ≫ b) : f = 0 := by
  obtain ⟨v₀, h₀, hv⟩ := exists_span_obj_unit adj (0 : t ⟶ b)
    fun x => ⟨0, by rw [h x, zero_smul]⟩
  have := isEquivalence_evalUnit_vect (k := k) (regular (vect k))
  have hv₀ : ∀ v, v = (0 : k) • v := fun v => by
    obtain ⟨a, rfl⟩ := hv v
    rw [h₀.2 rfl, smul_zero, smul_zero]
  have hid : 𝟙 (s ≫ b) = (0 : k) • 𝟙 (s ≫ b) := (evalUnit _).map_injective
    (FGModuleCat.hom_ext (LinearMap.ext fun v => hv₀ v))
  have := congrArg (fun x : s ≫ b ⟶ s ≫ b => (Bicategory.precomp _ t).map x) hid
  rw [(Bicategory.precomp _ t).map_smul, zero_smul, CategoryTheory.Functor.map_id] at this
  rw [← cancel_mono (α_ t s b).hom, Limits.zero_comp, ← Category.comp_id (f ≫ (α_ t s b).hom)]
  exact (congrArg (_ ≫ ·) this).trans Limits.comp_zero

variable {G : Type*} {A : G → (b ⟶ b)} {r : b ⟶ t} (hr : σ ≫ r = 𝟙 t) (hσ : σ ≠ 0)
  (hspan : ∀ x : t ⟶ b, ∃ a : k, x = a • σ) (hfix : ∀ g, σ ≫ A g = σ)

include adj hr hspan in
/-- Non-zero cells of the two halves of a disc paste to a non-zero cell of the cut. -/
theorem cut_cell_ne_zero {γ : b ⟶ t} (hγ : γ ≠ 0) {δ : 𝟙 (regular (vect k)) ⟶ s ≫ b}
    (hδ : δ ≠ 0) : γ ≫ (ρ_ t).inv ≫ t ◁ δ ≫ (α_ t s b).inv ≠ 0 := by
  intro h
  obtain ⟨a, ha⟩ := hspan ((ρ_ t).inv ≫ adj.homEquiv₁ δ)
  have h' : γ ≫ (ρ_ t).inv ≫ adj.homEquiv₁ δ = 0 := by
    rw [Bicategory.Adjunction.homEquiv₁_apply, reassoc_of% h, Limits.zero_comp]
  rw [ha, Linear.comp_smul] at h'
  rcases eq_or_ne a 0 with rfl | ha₀
  · rw [zero_smul, Preadditive.IsIso.comp_left_eq_zero] at ha
    refine hδ (adj.homEquiv₁.injective ?_)
    have hz : t ◁ (0 : 𝟙 (regular (vect k)) ⟶ s ≫ b) = 0 :=
      (Bicategory.precomp (regular (vect k)) t).map_zero _ _
    rw [ha, Bicategory.Adjunction.homEquiv₁_apply, hz, Limits.zero_comp]
  · have h'' : γ ≫ σ = 0 := (smul_eq_zero.1 h').resolve_left ha₀
    exact hγ (by rw [← Category.comp_id γ, ← hr, reassoc_of% h'', Limits.zero_comp])

variable (hline : ∀ x : b ⟶ t, ∃ a : k, x = a • r)

include adj hr hσ hspan hfix hline in
/-- **The equation of a 2-handle**: it takes every loop to one multiple of a non-zero map into
the cut. -/
theorem exists_twoHandle_eq_smul (h : 𝟙 Q ⟶ t ≫ s) {γ : b ⟶ (t ≫ s) ≫ b} (hγ : γ ≠ 0) :
    ∃ c : k, ∀ g, A g ≫ (λ_ b).inv ≫ h ▷ b = c • γ := by
  obtain ⟨e⟩ := nonempty_cut_iso adj σ hσ hspan
  obtain ⟨a, ha⟩ := hline (((λ_ b).inv ≫ h ▷ b) ≫ e.hom)
  obtain ⟨a', ha'⟩ := hline (γ ≫ e.hom)
  have ha₀ : a' ≠ 0 := fun h0 => hγ (by rwa [h0, zero_smul, Preadditive.IsIso.comp_right_eq_zero]
    at ha')
  refine ⟨a / a', fun g => ?_⟩
  rw [← cancel_mono e.hom, Linear.smul_comp, ha', smul_smul, div_mul_cancel₀ _ ha₀,
    Category.assoc, ha, Linear.comp_smul, loop_comp_retraction hr hline hfix]

variable [Group G] [Fintype G] (hmul : ∀ g g', A g ≫ A g' = A (g * g'))
  (huniq : ∀ τ : b ⟶ b, (∀ g, τ ≫ A g = τ) → ∃ ρ : b ⟶ t, ρ ≫ σ = τ)

include adj hr hσ hspan hfix hline hmul huniq in
/-- **The equation of a 1-handle**: it is a multiple of the sum of all loops. -/
theorem exists_oneHandle_eq_smul_sum (hG : (Fintype.card G : k) ≠ 0) (h : t ≫ s ⟶ 𝟙 Q)
    (γ : b ⟶ (t ≫ s) ≫ b) : ∃ c : k, γ ≫ h ▷ b ≫ (λ_ b).hom = c • ∑ g, A g := by
  obtain ⟨e⟩ := nonempty_cut_iso adj σ hσ hspan
  obtain ⟨a, ha⟩ := hspan (e.inv ≫ h ▷ b ≫ (λ_ b).hom)
  obtain ⟨c, hc⟩ := exists_smul_sum_of_comp hr hline hfix hmul huniq hG
    (γ ≫ e.hom) (e.inv ≫ h ▷ b ≫ (λ_ b).hom) fun g => by rw [ha, Linear.smul_comp, hfix]
  exact ⟨c, by simpa using hc⟩

end FusionFieldTheory.Handles
