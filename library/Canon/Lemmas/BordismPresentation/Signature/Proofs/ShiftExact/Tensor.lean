/-
Exactness of the tensor product of 2-cells of a componentwise-signature bordism bicategory.
-/
import Canon.Lemmas.BordismPresentation.Signature.ShiftSplit
import Canon.Lemmas.BordismPresentation.Signature.ShiftedUnion

/-!
# Exactness of tensor products

In a componentwise-signature bordism bicategory where every shift is realised and signatures
determine the classes, a cell over the class of a tensor product is a tensor product of cells
over the classes of the factors; over a tame class in one way only; the factors of a tame tensor
product are tame.  These are the tensor fields of `IsShiftExact`.

## Main results

* `BordismPresentation.Signature.tensor_split_of_weights`.
* `BordismPresentation.Signature.tensor_unique_of_weights`.
* `BordismPresentation.Signature.tame_of_tensor`.
-/

open scoped Manifold ContDiff
open Set Function TopologicalSpace CategoryTheory Bicategory
open BordismB BordismB.CSig

noncomputable section

namespace BordismPresentation.Signature

variable {B : Bordism.ComponentwiseSignatureBordismBicategory} {a b a' b' : B.toSymMonBicat.carrier}
  {f g : a ⟶ b} {f' g' : a' ⟶ b'}

/-- Cells over the class of a tensor product split. -/
theorem exists_tensor_eq
    (hdet : WeightsDetermine (B.obj (B.toSymMonBicat.monoidal.tensorObj a a'))
      (B.obj (B.toSymMonBicat.monoidal.tensorObj b b')))
    (hall : HasAllShifts (B.obj a) (B.obj b)) (hall' : HasAllShifts (B.obj a') (B.obj b'))
    (α : f ⟶ g) (β : f' ⟶ g')
    (γ : B.toSymMonBicat.monoidal.tensorHom f f' ⟶ B.toSymMonBicat.monoidal.tensorHom g g')
    (h : (B.hom₂ (tensorMap₂ B.toSymMonBicat.monoidal.tensor α β)).bordismClass =
      (B.hom₂ γ).bordismClass) :
    ∃ α' β', (B.hom₂ α).bordismClass = (B.hom₂ α').bordismClass ∧
      (B.hom₂ β).bordismClass = (B.hom₂ β').bordismClass ∧
      tensorMap₂ B.toSymMonBicat.monoidal.tensor α' β' = γ := by
  obtain ⟨x, y, z, hx, hy, hz, j₁, j₂, i₁, i₂, hu⟩ := B.isTensorUnion.2 α β
  obtain ⟨w, hw⟩ := Quot.exists_rep (B.hom₂ γ)
  obtain ⟨ψ, hψ⟩ := TwoBordism.Class.mk_eq_mk_iff.1
    ((congrArg TwoClass.bordismClass hz).trans (h.trans (congrArg TwoClass.bordismClass hw).symm))
  obtain ⟨r, hr⟩ := exists_shiftsBy z w ψ hψ
  obtain ⟨-, -, hj, -⟩ := id hu
  obtain ⟨s, t, hst⟩ := exists_mapDomain_add_eq
    hj.2.2.1.1.contMDiff.continuous hj.2.2.2.1.contMDiff.continuous hj.2.1.sup_eq_top r
  obtain ⟨x', ψ₁, hs⟩ := hall x s
  obtain ⟨y', ψ₂, ht⟩ := hall' y t
  refine ⟨B.hom₂.symm (TwoClass.mk x'), B.hom₂.symm (TwoClass.mk y'), ?_, ?_, ?_⟩
  · rw [Equiv.apply_symm_apply]
    exact (congrArg TwoClass.bordismClass hx).symm.trans
      (TwoBordism.Class.mk_eq_mk_iff.2 ⟨ψ₁, hs.1⟩)
  · rw [Equiv.apply_symm_apply]
    exact (congrArg TwoClass.bordismClass hy).symm.trans
      (TwoBordism.Class.mk_eq_mk_iff.2 ⟨ψ₂, ht.1⟩)
  obtain ⟨x'', y'', z', hx'', hy'', hz', j₁', j₂', i₁', i₂', hu'⟩ :=
    B.isTensorUnion.2 (B.hom₂.symm (TwoClass.mk x')) (B.hom₂.symm (TwoClass.mk y'))
  obtain ⟨ρ₁, hρ₁⟩ :=
    (isRelated_of_mk_eq_mk (hx''.trans (B.hom₂.apply_symm_apply _)).symm).exists_shiftsBy
  obtain ⟨ρ₂, hρ₂⟩ :=
    (isRelated_of_mk_eq_mk (hy''.trans (B.hom₂.apply_symm_apply _)).symm).exists_shiftsBy
  obtain ⟨Φ, r', hΦ, hr'⟩ := exists_shiftsBy_union hu hu' (hs.trans hρ₁) (ht.trans hρ₂)
  refine B.hom₂.injective (hz'.symm.trans ((hΦ.mk_eq_mk hdet hr fun V hV => ?_).trans hw))
  rw [hr' V hV, ← hst]
  simp only [pushComponents, Finsupp.mapDomain_zero, add_zero]
  rw [componentSum_add]
  exact (congrArg₂ (· + ·) (componentSum_pushComponents _ (isClopen_trace z hV) s)
    (componentSum_pushComponents _ (isClopen_trace z hV) t)).symm

/-- Tensor products over one tame class have equal factors. -/
theorem eq_of_tensor_eq (hdet : WeightsDetermine (B.obj a) (B.obj b))
    (hdet' : WeightsDetermine (B.obj a') (B.obj b')) (α α' : f ⟶ g) (β β' : f' ⟶ g')
    (htame : ∃ X, TwoBordism.Class.mk X =
      (B.hom₂ (tensorMap₂ B.toSymMonBicat.monoidal.tensor α β)).bordismClass ∧ IsTame X)
    (hα : (B.hom₂ α).bordismClass = (B.hom₂ α').bordismClass)
    (hβ : (B.hom₂ β).bordismClass = (B.hom₂ β').bordismClass)
    (h : tensorMap₂ B.toSymMonBicat.monoidal.tensor α β =
      tensorMap₂ B.toSymMonBicat.monoidal.tensor α' β') : α = α' ∧ β = β' := by
  obtain ⟨x, y, z, hx, hy, hz, j₁, j₂, i₁, i₂, hu⟩ := B.isTensorUnion.2 α β
  obtain ⟨x', y', z', hx', hy', hz', j₁', j₂', i₁', i₂', hu'⟩ := B.isTensorUnion.2 α' β'
  obtain ⟨ψ₁, hψ₁⟩ := TwoBordism.Class.mk_eq_mk_iff.1 ((congrArg TwoClass.bordismClass hx).trans
    (hα.trans (congrArg TwoClass.bordismClass hx').symm))
  obtain ⟨ψ₂, hψ₂⟩ := TwoBordism.Class.mk_eq_mk_iff.1 ((congrArg TwoClass.bordismClass hy).trans
    (hβ.trans (congrArg TwoClass.bordismClass hy').symm))
  obtain ⟨s, hs⟩ := exists_shiftsBy x x' ψ₁ hψ₁
  obtain ⟨t, ht⟩ := exists_shiftsBy y y' ψ₂ hψ₂
  obtain ⟨Φ, r, hΦ, hr⟩ := exists_shiftsBy_union hu hu' hs ht
  obtain ⟨φ, hφ⟩ :=
    (isRelated_of_mk_eq_mk (hz.trans ((congrArg B.hom₂ h).trans hz'.symm))).exists_shiftsBy
  obtain ⟨X, hX, hXt⟩ := htame
  have hzt : IsTame z.bordism := hXt.of_equiv
    (TwoBordism.Class.mk_eq_mk_iff.1 (hX.trans (congrArg TwoClass.bordismClass hz).symm))
  have hzero : ∀ U : Opens z.bounding.carrier, IsClosed (U : Set z.bounding.carrier) →
      componentSum s (j₁ ⁻¹' boundingTrace z U) + componentSum t (j₂ ⁻¹' boundingTrace z U) = 0 :=
          by
    intro U hU
    obtain ⟨U', hU', hUU'⟩ := exists_part_of_trace hΦ.1 U hU
    have hUU'' : ∀ p, p ∈ boundingTrace z U ↔ φ p ∈ boundingTrace z' U' := fun p => by
      refine (hUU' p).trans (mem_iff_of_mem_connectedComponent
        (U := ⟨boundingTrace z' U', (isClopen_trace z' hU').2⟩) (isClopen_trace z' hU').1 ?_)
      refine hzt.mem_connectedComponent φ.toHomeomorph Φ.toHomeomorph (fun q hq => ?_) p
      rcases hq with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · exact (hφ.1.apply_endPoints.1 q).trans (hΦ.1.apply_endPoints.1 q).symm
      · exact (hφ.1.apply_endPoints.2 q).trans (hΦ.1.apply_endPoints.2 q).symm
    obtain ⟨n, hn⟩ :=
      z.bounding.exists_isSignature_restrictOpens finrank_closedModel U hU
    have := z'.bounding.isSignature_restrictOpens_unique U' hU'
      ((hΦ.2 U U' hU hU' hUU' n).1 hn) ((hφ.2 U U' hU hU' hUU'' n).1 hn)
    rw [componentSum_zero, hr U hU] at this
    omega
  constructor
  · refine B.hom₂.injective (hx.symm.trans
      ((IsRelated.mk_eq_mk hdet (hs.isRelated fun U hU => ?_)).trans hx'))
    obtain ⟨V, hV, e₁, e₂⟩ := exists_trace_summand hu U hU ⊥ (by simp)
    have := hzero V hV
    rw [e₁, e₂] at this
    simpa [boundingTrace, componentSum] using this
  · refine B.hom₂.injective (hy.symm.trans
      ((IsRelated.mk_eq_mk hdet' (ht.isRelated fun U hU => ?_)).trans hy'))
    obtain ⟨V, hV, e₁, e₂⟩ := exists_trace_summand hu ⊥ (by simp) U hU
    have := hzero V hV
    rw [e₁, e₂] at this
    simpa [boundingTrace, componentSum] using this

section Model

variable {P : SymmetricMonoidalPresentation.{0}} {ψ : P.Model B.toSymMonBicat}

/-- The field `tensor_split` of exactness. -/
theorem tensor_split_of_weights (hdet : ∀ A A' : Obj, WeightsDetermine A A')
    (hall : ∀ A A' : Obj, HasAllShifts A A') ⦃a b a' b' : FreeMonoidalCategory P.gen₀⦄
    ⦃f g : BinarySentence P.gen₁ a b⦄ ⦃f' g' : BinarySentence P.gen₁ a' b'⦄
    (α : ψ.sentence f ⟶ ψ.sentence g) (β : ψ.sentence f' ⟶ ψ.sentence g')
    (γ : ψ.sentence (f.tensor f') ⟶ ψ.sentence (g.tensor g'))
    (h : @SameClass _ B ψ _ _ (f.tensor f') (g.tensor g')
      (tensorMap₂ B.toSymMonBicat.monoidal.tensor α β) γ) :
    ∃ α' β', SameClass ψ α α' ∧ SameClass ψ β β' ∧
      tensorMap₂ B.toSymMonBicat.monoidal.tensor α' β' = γ :=
  exists_tensor_eq (hdet _ _) (hall _ _) (hall _ _) α β γ h

/-- The field `tensor_unique` of exactness. -/
theorem tensor_unique_of_weights (hdet : ∀ A A' : Obj, WeightsDetermine A A')
    ⦃a b a' b' : FreeMonoidalCategory P.gen₀⦄
    ⦃f g : BinarySentence P.gen₁ a b⦄ ⦃f' g' : BinarySentence P.gen₁ a' b'⦄
    (α α' : ψ.sentence f ⟶ ψ.sentence g) (β β' : ψ.sentence f' ⟶ ψ.sentence g')
    (htame : @TameClass _ B ψ _ _ (f.tensor f') (g.tensor g')
      (tensorMap₂ B.toSymMonBicat.monoidal.tensor α β))
    (hα : SameClass ψ α α') (hβ : SameClass ψ β β')
    (h : tensorMap₂ B.toSymMonBicat.monoidal.tensor α β =
      tensorMap₂ B.toSymMonBicat.monoidal.tensor α' β') : α = α' ∧ β = β' :=
  eq_of_tensor_eq (hdet _ _) (hdet _ _) α α' β β' htame hα hβ h

/-- The field `tame_of_tensor` of exactness. -/
theorem tame_of_tensor ⦃a b a' b' : FreeMonoidalCategory P.gen₀⦄
    ⦃f g : BinarySentence P.gen₁ a b⦄ ⦃f' g' : BinarySentence P.gen₁ a' b'⦄
    (α : ψ.sentence f ⟶ ψ.sentence g) (β : ψ.sentence f' ⟶ ψ.sentence g')
    (htame : @TameClass _ B ψ _ _ (f.tensor f') (g.tensor g')
      (tensorMap₂ B.toSymMonBicat.monoidal.tensor α β)) :
    TameClass ψ α ∧ TameClass ψ β := by
  obtain ⟨x, y, z, hx, hy, hz, j₁, j₂, i₁, i₂, hu⟩ := B.isTensorUnion.2 α β
  obtain ⟨X, hX, hXt⟩ := htame
  have h := IsTame.of_isDisjointUnion hu (hXt.of_equiv
    (TwoBordism.Class.mk_eq_mk_iff.1 (hX.trans (congrArg TwoClass.bordismClass hz).symm)))
  exact ⟨⟨x.bordism, congrArg TwoClass.bordismClass hx, h.1⟩,
    ⟨y.bordism, congrArg TwoClass.bordismClass hy, h.2⟩⟩

end Model

end BordismPresentation.Signature

end
