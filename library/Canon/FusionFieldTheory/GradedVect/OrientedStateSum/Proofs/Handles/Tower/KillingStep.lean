/-
A 2-handle on a circle with a holonomy kills the surface.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.CutLabels
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.CutPasting
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.SlabPairs
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.SlabSpan
import Canon.Lemmas.FusionFieldTheory.FullFaithfulAdditive

/-!
# The killing step

The two ends of a slab are circles labelled by pairs of labels, and a 2-handle on the first circle
leaves at its end the cut of that label along the selected one. If no cell goes from the selected
label to the label of the colour on that circle, as for a colour with a holonomy other than one,
then none goes from one end of the slab to the other, also as read through an equivalence.  So the step
takes the vector of any surface coloured in this way to zero, whatever the outer parts and the
second circle.

## Main results

* `FusionFieldTheory.Handles.Tower.hom_eq_zero_of_cut`: the cells between the ends are zero.
* `FusionFieldTheory.Handles.Tower.comp_step_eq_zero_of_cut`: **the killing step.**
-/

open CategoryTheory TensorCat TensorCat.FinBimodCat
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.Handles.Tower

open TensorCat.FinTensorCat (vect)

variable {k : Type} [Field k] {Q₂ : FinBimodCat k (vect k) (vect k)}

/-- **The killing step.** A step into a slab with no cell from its first end to its cut end takes
the vector of the surface to zero. -/
theorem comp_step_eq_zero_of_cut {p : regular (vect k) ⟶ Q₂} {q : Q₂ ⟶ regular (vect k)}
    {b₁ b₂ : Q₂ ⟶ regular (vect k)} {d d' : Q₂ ⟶ Q₂} (hcut : ∀ ψ : b₁ ⟶ d' ≫ b₂, ψ = 0)
    (η : d ⟶ d') {S S' : regular (vect k) ⟶ regular (vect k)} (e : S ≅ p ≫ d ≫ q)
    (e' : S' ≅ p ≫ d' ≫ q) (u : S ⟶ S') (hu : u ≫ e'.hom = e.hom ≫ p ◁ η ▷ q)
    {gp : 𝟙 (regular (vect k)) ⟶ p ≫ b₁} {gq : b₂ ⟶ q} {γ : b₁ ⟶ d ≫ b₂}
    {v : 𝟙 (regular (vect k)) ⟶ S} (hv : v ≫ e.hom = slabVector gp gq γ) : v ≫ u = 0 := by
  refine (cancel_mono e'.hom).1 ?_
  rw [Category.assoc, comp_step η e e' u hu hv, hcut (γ ≫ η ▷ b₂), Limits.zero_comp]
  simpa using slabVector_smul_sum gp gq (0 : k) fun _ : Fin 1 => (0 : b₁ ⟶ d' ≫ b₂)

variable {Q : FinBimodCat k (vect k) (vect k)} [IsSemisimple Q.carrier] (c : Composite Q Q Q₂)
  (W : (Q ⟶ regular (vect k)) × (Q ⟶ regular (vect k)) ⥤ (Q₂ ⟶ regular (vect k)))
  (hW : ∀ (x y : Q ⟶ regular (vect k)) (F : Q₂ ⟶ regular (vect k)),
    c.IsInduced (Composite.leftUnit (regular (vect k))) x y F → Nonempty (W.obj (x, y) ≅ F))
  {s : regular (vect k) ⟶ Q} {t : Q ⟶ regular (vect k)} (adj : Bicategory.Adjunction s t)

include hW adj in
/-- **The cells between the ends.** Where nothing comes from the selected label to a label, every
cell from a pair to the pair with the cut of that label at the first circle is zero, also when
both are read through an equivalence. -/
theorem hom_eq_zero_of_cut {x x' y y' : Q ⟶ regular (vect k)} (hzero : ∀ a : t ⟶ x', a = 0)
    (Φ : (Q₂ ⟶ regular (vect k)) ⥤ (Q₂ ⟶ regular (vect k))) [Φ.IsEquivalence]
    {b b' : Q₂ ⟶ regular (vect k)} (i₁ : b ≅ Φ.obj (W.obj (x, y)))
    (i₂ : b' ≅ Φ.obj (W.obj ((t ≫ s) ≫ x', y'))) (ψ : b ⟶ b') : ψ = 0 := by
  have := fun b : Q₂ ⟶ regular (vect k) => hasBinaryBiproduct_self b
  have : Φ.Additive := Φ.additive_of_full_of_faithful
  have hP : ∀ z : Q ⟶ regular (vect k), ∃ Pz : Q₂ ⟶ Q,
      c.IsInduced (Composite.leftUnit Q) z (𝟙 Q) Pz := fun z =>
    c.isRelativeDeligneProduct.exists_isInducedFunctor Q.isFiniteAbelian.abelian
      c.isBimoduleBalanced (Composite.leftUnit Q).isBimoduleBalanced Q₂.leftAction_bilinear.1
      Q₂.rightAction_bilinear.1 Q.leftAction_bilinear.1 Q.rightAction_bilinear.1 z (𝟙 Q)
  choose P hP using hP
  obtain ⟨j₁⟩ := nonempty_pairObj_iso W P c hP hW x y
  obtain ⟨j₂⟩ := nonempty_pairObj_iso W P c hP hW ((t ≫ s) ≫ x') y'
  obtain ⟨φ, hφ⟩ := Φ.map_surjective (i₁.inv ≫ ψ ≫ i₂.hom)
  have hφ₀ : φ = 0 := by
    rw [← cancel_epi j₁.inv, ← cancel_mono j₂.hom, Limits.comp_zero, Limits.zero_comp]
    exact slabHom_eq_zero P c hP (Or.inl fun φ => cut_hom_eq_zero adj hzero φ) _
  rw [hφ₀, Φ.map_zero] at hφ
  rw [← cancel_epi i₁.inv, ← cancel_mono i₂.hom, Limits.comp_zero, Limits.zero_comp,
    Category.assoc, ← hφ]

end FusionFieldTheory.Handles.Tower
