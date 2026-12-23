/-
The Leibniz rule for the differential of a tensor product of functionals.
-/
import Canon.Lemmas.Algebra.Homology.TensorElements
import Canon.FieldTheoryResults.BVBFV.CoboundaryOperator

/-!
# The differential of a tensor product on products of functionals

An operator is the differential of the tensor product of two complexes of functionals if it obeys
the graded Leibniz rule on products of homogeneous functionals.

## Main results

* `FieldTheoryResults.BVBFV.isTensorProductDifferential_iff`: the operators with the Leibniz rule are the
  differentials of tensor products.
* `FieldTheoryResults.BVBFV.isTensorProductDifferential_of`: an operator with the Leibniz rule is one.
* `FieldTheoryResults.BVBFV.IsTensorProductDifferential.congr`: it depends on the images of products alone.
* `FieldTheoryResults.BVBFV.IsTensorProductDifferential.isFormalImage_mul`: the Leibniz rule.

This file contains lemmas and auxiliary definitions only.
-/

open BVBFV CategoryTheory HomologicalComplex MonoidalCategory
open scoped TensorProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

variable {G : GradedSpace.{0}}
  {H H₁ H₂ : Submodule (LaurentSeries ℂ) (List G.Point → LaurentSeries ℂ)}
  {T T' : (List G.Point → StateRing) → List G.Point → StateRing}
  {T₁ : H₁ →ₗ[LaurentSeries ℂ] H₁} {T₂ : H₂ →ₗ[LaurentSeries ℂ] H₂}
  (hs₁ : T₁ ∘ₗ T₁ = 0) (hs₂ : T₂ ∘ₗ T₂ = 0)
  (hd₁ : ∀ (m : ℤ) (f : H₁), HasDegree m (f : List G.Point → LaurentSeries ℂ) →
    HasDegree (m + 1) (T₁ f : List G.Point → LaurentSeries ℂ))
  (hd₂ : ∀ (m : ℤ) (g : H₂), HasDegree m (g : List G.Point → LaurentSeries ℂ) →
    HasDegree (m + 1) (T₂ g : List G.Point → LaurentSeries ℂ))

/-- The tensor product of two complexes of functionals. -/
abbrev functionalTensor : CochainComplex (ModuleCat.{0} (LaurentSeries ℂ)) ℤ :=
  tensorObj (functionalComplex T₁ hs₁ hd₁) (functionalComplex T₂ hs₂ hd₂)

/-- The product of homogeneous functionals on the summands of the tensor product. -/
abbrev productHom (p q : ℤ) :
    (functionalComplex T₁ hs₁ hd₁).X p ⊗ (functionalComplex T₂ hs₂ hd₂).X q ⟶
      ModuleCat.of (LaurentSeries ℂ) (List G.Point → LaurentSeries ℂ) :=
  ModuleCat.ofHom (productMap H₁ H₂ p q)

/-- The product of an element of the tensor product. -/
abbrev tensorFunctional (m : ℤ) : (functionalTensor hs₁ hs₂ hd₁ hd₂).X m ⟶
    ModuleCat.of (LaurentSeries ℂ) (List G.Point → LaurentSeries ℂ) :=
  CochainComplex.tensorDesc (productHom hs₁ hs₂ hd₁ hd₂) m

/-- The differential of a complex of functionals. -/
theorem functionalComplex_d (m : ℤ) :
    (functionalComplex T₁ hs₁ hd₁).d m (m + 1) = ModuleCat.ofHom (T₁.restrict (hd₁ m)) :=
  (dif_pos rfl).trans (Category.comp_id _)

/-- **The product of the differential of a tensor** `f ⊗ g`. -/
theorem tensorFunctional_d (p q m : ℤ) (h : p + q = m) (f : homogeneousPart H₁ p)
    (g : homogeneousPart H₂ q) :
    (tensorFunctional hs₁ hs₂ hd₁ hd₂ (m + 1)).hom
      (((functionalTensor hs₁ hs₂ hd₁ hd₂).d m (m + 1)).hom ((ιTensorObj
        (functionalComplex T₁ hs₁ hd₁) (functionalComplex T₂ hs₂ hd₂) p q m h).hom (f ⊗ₜ g))) =
      mul (T₁ f.1).1 g.1.1 + ((p.negOnePow : ℤˣ) : ℤ) • mul f.1.1 (T₂ g.1).1 := by
  refine (CochainComplex.tensorDesc_d (productHom hs₁ hs₂ hd₁ hd₂) p q m h f g).trans ?_
  rw [functionalComplex_d, functionalComplex_d]
  rfl

/-- The products of elements of the tensor product lie in every space that contains products. -/
theorem tensorFunctional_mem (hm : ∀ f ∈ H₁, ∀ g ∈ H₂, mul f g ∈ H) {m : ℤ}
    (x : (functionalTensor hs₁ hs₂ hd₁ hd₂).X m) :
    (tensorFunctional hs₁ hs₂ hd₁ hd₂ m).hom x ∈ H := by
  have h : tensorFunctional hs₁ hs₂ hd₁ hd₂ m ≫ ModuleCat.ofHom H.mkQ = 0 :=
    mapBifunctor.hom_ext fun p q hpq => ModuleCat.hom_ext (TensorProduct.ext' fun f g =>
      (congrArg H.mkQ (CochainComplex.tensorDesc_ι (productHom hs₁ hs₂ hd₁ hd₂) p q m hpq
        (f ⊗ₜ g))).trans ((Submodule.Quotient.mk_eq_zero H).2 (hm _ f.1.2 _ g.1.2)))
  exact (Submodule.Quotient.mk_eq_zero H).1 (congrArg (fun φ => ModuleCat.Hom.hom φ x) h)

/-- Operators with the same images of products are differentials of the same tensor products. -/
theorem IsTensorProductDifferential.congr (h : IsTensorProductDifferential T T₁ T₂)
    (hm : ∀ f ∈ H₁, ∀ g ∈ H₂, mul f g ∈ H)
    (hT : ∀ F ∈ H, ∀ F', IsFormalImage T F F' → IsFormalImage T' F F') :
    IsTensorProductDifferential T' T₁ T₂ := by
  obtain ⟨hs₁, hs₂, hd₁, hd₂, h⟩ := h
  exact ⟨hs₁, hs₂, hd₁, hd₂, fun m x =>
    hT _ (tensorFunctional_mem hs₁ hs₂ hd₁ hd₂ hm x) _ (h m x)⟩

/-- **The Leibniz rule** for the differential of a tensor product. -/
theorem IsTensorProductDifferential.isFormalImage_mul (h : IsTensorProductDifferential T T₁ T₂)
    {p q : ℤ} {f : H₁} {g : H₂} (hf : HasDegree p (f : List G.Point → LaurentSeries ℂ))
    (hg : HasDegree q (g : List G.Point → LaurentSeries ℂ)) :
    IsFormalImage T (mul f g) (mul (T₁ f : List G.Point → LaurentSeries ℂ) g +
      ((p.negOnePow : ℤˣ) : ℤ) • mul f (T₂ g : List G.Point → LaurentSeries ℂ)) := by
  obtain ⟨hs₁, hs₂, hd₁, hd₂, h⟩ := h
  have h0 := h (p + q) ((ιTensorObj (functionalComplex T₁ hs₁ hd₁) (functionalComplex T₂ hs₂ hd₂)
    p q _ rfl).hom ((⟨f, hf⟩ : homogeneousPart H₁ p) ⊗ₜ (⟨g, hg⟩ : homogeneousPart H₂ q)))
  have e : (tensorFunctional hs₁ hs₂ hd₁ hd₂ (p + q)).hom ((ιTensorObj
      (functionalComplex T₁ hs₁ hd₁) (functionalComplex T₂ hs₂ hd₂) p q _ rfl).hom
        ((⟨f, hf⟩ : homogeneousPart H₁ p) ⊗ₜ (⟨g, hg⟩ : homogeneousPart H₂ q))) = mul f.1 g.1 :=
    CochainComplex.tensorDesc_ι (productHom hs₁ hs₂ hd₁ hd₂) p q _ rfl _
  rw [← tensorFunctional_d hs₁ hs₂ hd₁ hd₂ p q _ rfl ⟨f, hf⟩ ⟨g, hg⟩, ← e]
  exact h0

/-- **The operators with the Leibniz rule are the differentials of tensor products**: let `T` act as
the linear map `L` on a space that contains the products. It is the differential of the tensor
product of `(H₁, T₁)` and `(H₂, T₂)` exactly if `T₁` and `T₂` are differentials of degree one and
`L (f g) = (T₁ f) g + (-1)^|f| f (T₂ g)` for all homogeneous `f` and `g`. -/
theorem isTensorProductDifferential_iff {L : H →ₗ[LaurentSeries ℂ] H}
    (hL : ∀ F : H, IsFormalImage T F (L F)) (hm : ∀ f ∈ H₁, ∀ g ∈ H₂, mul f g ∈ H) :
    IsTensorProductDifferential T T₁ T₂ ↔ T₁ ∘ₗ T₁ = 0 ∧ T₂ ∘ₗ T₂ = 0 ∧
      (∀ (m : ℤ) (f : H₁), HasDegree m (f : List G.Point → LaurentSeries ℂ) →
        HasDegree (m + 1) (T₁ f : List G.Point → LaurentSeries ℂ)) ∧
      (∀ (m : ℤ) (g : H₂), HasDegree m (g : List G.Point → LaurentSeries ℂ) →
        HasDegree (m + 1) (T₂ g : List G.Point → LaurentSeries ℂ)) ∧
      ∀ (p q : ℤ) (f : H₁) (g : H₂), HasDegree p (f : List G.Point → LaurentSeries ℂ) →
        HasDegree q (g : List G.Point → LaurentSeries ℂ) →
          (L ⟨mul f g, hm _ f.2 _ g.2⟩ : List G.Point → LaurentSeries ℂ) =
            mul (T₁ f : List G.Point → LaurentSeries ℂ) g +
              ((p.negOnePow : ℤˣ) : ℤ) • mul f (T₂ g : List G.Point → LaurentSeries ℂ) := by
  refine ⟨fun h => ?_, fun ⟨hs₁, hs₂, hd₁, hd₂, h⟩ => ⟨hs₁, hs₂, hd₁, hd₂, fun m x => ?_⟩⟩
  · obtain ⟨hs₁, hs₂, hd₁, hd₂, -⟩ := id h
    refine ⟨hs₁, hs₂, hd₁, hd₂, fun p q f g hf hg => funext fun l => HahnSeries.ext (funext
      fun e => ?_)⟩
    exact (hL ⟨mul f g, hm _ f.2 _ g.2⟩ l e).2.trans (h.isFormalImage_mul hf hg l e).2.symm
  · have hx := fun y => tensorFunctional_mem hs₁ hs₂ hd₁ hd₂ hm (m := m) y
    have e : ModuleCat.ofHom (H.subtype ∘ₗ L ∘ₗ
        (tensorFunctional hs₁ hs₂ hd₁ hd₂ m).hom.codRestrict H hx) =
        (functionalTensor hs₁ hs₂ hd₁ hd₂).d m (m + 1) ≫
          tensorFunctional hs₁ hs₂ hd₁ hd₂ (m + 1) := by
      refine mapBifunctor.hom_ext fun p q hpq =>
        ModuleCat.hom_ext (TensorProduct.ext' fun f g => ?_)
      refine Eq.trans ?_ (tensorFunctional_d hs₁ hs₂ hd₁ hd₂ p q m hpq f g).symm
      refine Eq.trans (congrArg (fun F => (L F).1) (Subtype.ext ?_)) (h p q f.1 g.1 f.2 g.2)
      exact CochainComplex.tensorDesc_ι (productHom hs₁ hs₂ hd₁ hd₂) p q m hpq (f ⊗ₜ g)
    have h0 := hL ⟨_, hx x⟩
    rw [show (L ⟨_, hx x⟩).1 = _ from congrArg (fun φ => ModuleCat.Hom.hom φ x) e] at h0
    exact h0

include hs₁ hs₂ hd₁ hd₂ in
/-- **An operator with the Leibniz rule is the differential of a tensor product**, if it acts on a
space that contains the products as a linear map. -/
theorem isTensorProductDifferential_of {L : H →ₗ[LaurentSeries ℂ] H}
    (hL : ∀ F : H, IsFormalImage T F (L F)) (hm : ∀ f ∈ H₁, ∀ g ∈ H₂, mul f g ∈ H)
    (h : ∀ (p : ℤ) (f : H₁) (g : H₂), HasDegree p (f : List G.Point → LaurentSeries ℂ) →
      (L ⟨mul f g, hm _ f.2 _ g.2⟩ : List G.Point → LaurentSeries ℂ) =
        mul (T₁ f : List G.Point → LaurentSeries ℂ) g +
          ((p.negOnePow : ℤˣ) : ℤ) • mul f (T₂ g : List G.Point → LaurentSeries ℂ)) :
    IsTensorProductDifferential T T₁ T₂ :=
  (isTensorProductDifferential_iff hL hm).2 ⟨hs₁, hs₂, hd₁, hd₂, fun p _ f g hf _ => h p f g hf⟩

end FieldTheoryResults.BVBFV

end
