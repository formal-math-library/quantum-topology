/-
Maps out of the bounding 3-manifolds of composites and of tensor products.
-/
import Canon.Bordism.SignatureBicategory
import Canon.Lemmas.Bordism.Oriented.TwoClassCalculus
import Canon.Lemmas.BordismPresentation.Signature.Model.MappingCylinderMap

/-!
# Extensions over bounding 3-manifolds

A diffeomorphism `ψ` between the surfaces of two 1-morphisms *extends over the bounding
3-manifolds* when continuous maps in both directions extend it and its inverse and are the
identity on the bounding surfaces of the ends.  The bounding 3-manifold of a composite is the
union of those of the factors along the bounding surface of the middle object, and that of a
disjoint union is the union of the two, so maps of the parts which agree there are one map.

## Main definitions

* `BordismPresentation.Signature.ExtendsOverBounding ψ`.

## Main results

* `exists_boundingMap_of_isGluing`, `exists_boundingMap_of_isDisjointUnion`.
* `ExtendsOverBounding.isGood`: the mapping cylinder of such a `ψ` is good at both ends.
-/

open scoped Manifold ContDiff
open Set Function Topology BordismB BordismB.CSig

noncomputable section

namespace BordismPresentation.Signature

variable {A B C : Obj} {f g : Hom A B}

/-- The map `ψ` of surfaces and an inverse of it extend to continuous maps of the bounding
3-manifolds which are the identity on the bounding surfaces of the ends. -/
def ExtendsOverBounding (ψ : f.bordism.carrier → g.bordism.carrier) : Prop :=
  (∃ Φ : f.bounding.carrier → g.bounding.carrier, Continuous Φ ∧
    (∀ p, Φ (f.boundaryIncl (f.inclIn p)) = g.boundaryIncl (g.inclIn p)) ∧
    (∀ p, Φ (f.boundaryIncl (f.inclBordism p)) = g.boundaryIncl (g.inclBordism (ψ p))) ∧
    ∀ p, Φ (f.boundaryIncl (f.inclOut p)) = g.boundaryIncl (g.inclOut p)) ∧
  ∃ Φ : g.bounding.carrier → f.bounding.carrier, Continuous Φ ∧
    (∀ p, Φ (g.boundaryIncl (g.inclIn p)) = f.boundaryIncl (f.inclIn p)) ∧
    (∀ p, Φ (g.boundaryIncl (g.inclBordism (ψ p))) = f.boundaryIncl (f.inclBordism p)) ∧
    ∀ p, Φ (g.boundaryIncl (g.inclOut p)) = f.boundaryIncl (f.inclOut p)

/-- The inverse of an extendable diffeomorphism is extendable. -/
theorem ExtendsOverBounding.symm {P : CollarDiffeo f.bordism g.bordism}
    (h : ExtendsOverBounding (f := f) (g := g) P) :
    ExtendsOverBounding (f := g) (g := f) P.symm := by
  obtain ⟨⟨Φ, hΦ, hi, hs, ho⟩, Φ', hΦ', hi', hs', ho'⟩ := h
  refine ⟨⟨Φ', hΦ', hi', fun q => ?_, ho'⟩, Φ, hΦ, hi, fun q => ?_, ho⟩
  · have e := hs' (P.symm q)
    rwa [show P (P.symm q) = q from P.toDiffeomorph.apply_symm_apply q] at e
  · rw [hs, show P (P.symm q) = q from P.toDiffeomorph.apply_symm_apply q]

/-- **The mapping cylinder of an extendable diffeomorphism is good at both ends.** -/
theorem ExtendsOverBounding.isGood {ψ : f.bordism.carrier → g.bordism.carrier}
    (h : ExtendsOverBounding (f := f) (g := g) ψ) {x : TwoHom f g}
    (hψ : (TwoBordism.Class.mk x.bordism).IsMappingCylinder ψ) :
    IsTargetGood x ∧ IsSourceGood x := by
  obtain ⟨⟨Φ, hΦ, hi, hs, ho⟩, Φ', hΦ', hi', hs', ho'⟩ := h
  exact ⟨x.isTargetGood_of_isMappingCylinder hψ hΦ hi hs ho,
    x.isSourceGood_of_isMappingCylinder hψ hΦ' hi' hs' ho'⟩

/-- Maps of the bounding 3-manifolds of two factors which agree on the bounding surface of the
middle object are one map of that of the composite. -/
theorem exists_boundingMap_of_isGluing {f : Hom A B} {g : Hom B C} {h : Hom A C}
    {a₁ : f.bordism.carrier → h.bordism.carrier} {a₂ : g.bordism.carrier → h.bordism.carrier}
    {k₁ : f.bounding.carrier → h.bounding.carrier} {k₂ : g.bounding.carrier → h.bounding.carrier}
    (hh : f.IsGluing g h a₁ a₂ k₁ k₂) {T : Type*} [TopologicalSpace T]
    {u : f.bounding.carrier → T} {v : g.bounding.carrier → T} (hu : Continuous u)
    (hv : Continuous v)
    (huv : ∀ p, u (f.boundaryIncl (f.inclOut p)) = v (g.boundaryIncl (g.inclIn p))) :
    ∃ w : h.bounding.carrier → T, Continuous w ∧ (∀ p, w (k₁ p) = u p) ∧
      ∀ p, w (k₂ p) = v p := by
  obtain ⟨⟨c₁, c₂⟩, ⟨i₁, i₂⟩, ⟨hcov, heq⟩, -⟩ := hh.2.1
  obtain ⟨w, hw, w₁, w₂⟩ := exists_continuous_of_images (c₁.isClosedEmbedding i₁)
    (c₂.isClosedEmbedding i₂) continuous_id (fun x => hcov.ge (mem_univ x)) hu hv
    fun a b hab => by
      obtain ⟨y, rfl, rfl⟩ := (heq a b).1 hab
      exact huv y
  exact ⟨w, hw, fun p => w₁ _ p rfl, fun p => w₂ _ p rfl⟩

/-- Maps of the bounding 3-manifolds of two summands are one map of that of the disjoint
union. -/
theorem exists_boundingMap_of_isDisjointUnion {A' B' A'' B'' : Obj} {f : Hom A B}
    {g : Hom A' B'} {h : Hom A'' B''} {s₁ : A.bounding.carrier → A''.bounding.carrier}
    {s₂ : A'.bounding.carrier → A''.bounding.carrier}
    {t₁ : B.bounding.carrier → B''.bounding.carrier}
    {t₂ : B'.bounding.carrier → B''.bounding.carrier}
    {j₁ : f.bordism.carrier → h.bordism.carrier} {j₂ : g.bordism.carrier → h.bordism.carrier}
    {k₁ : f.bounding.carrier → h.bounding.carrier} {k₂ : g.bounding.carrier → h.bounding.carrier}
    (hh : f.IsDisjointUnion g h s₁ s₂ t₁ t₂ j₁ j₂ k₁ k₂) {T : Type*} [TopologicalSpace T]
    {u : f.bounding.carrier → T} {v : g.bounding.carrier → T} (hu : Continuous u)
    (hv : Continuous v) :
    ∃ w : h.bounding.carrier → T, Continuous w ∧ (∀ p, w (k₁ p) = u p) ∧
      ∀ p, w (k₂ p) = v p := by
  obtain ⟨⟨i₁, i₂⟩, hc, ⟨l₁, -⟩, l₂, -⟩ := hh.2.2.1
  obtain ⟨w, hw, w₁, w₂⟩ := exists_continuous_of_images
    (l₁.contMDiff.continuous.isClosedEmbedding i₁)
    (l₂.contMDiff.continuous.isClosedEmbedding i₂) continuous_id
    (fun x => hc.sup_eq_top.ge (mem_univ x)) hu hv
    fun a b hab => (Set.disjoint_left.1 hc.disjoint ⟨a, rfl⟩ ⟨b, hab.symm⟩).elim
  exact ⟨w, hw, fun p => w₁ _ p rfl, fun p => w₂ _ p rfl⟩

end BordismPresentation.Signature

end
