import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.AdjointInTwoVariables
import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.EvaluationTransfer
import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.ReflectivePresentation
import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.RightAdjointRestriction
import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.ValuesFullEmbedding
import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.ValuesLocal
import Canon.Lemmas.InfinityCat.LocalObjects.Presentable

/-!
# The tensor product is `RFun(Cᵒᵖ, D)`

Present `C` and `D` as local parts of presheaves on `J` and `J'`.  The local presheaves `T` on
`J ⊗ J'` receive the universal map of two variables, whose adjoint in two variables gives a
functor `T ⟶ RFun(Cᵒᵖ, D)`.  Followed by the presheaves of values, which embed `RFun(Cᵒᵖ, D)`
fully and have local values, it is the inclusion of `T`; so it is an equivalence, and evaluation
of `RFun(Cᵒᵖ, D)` is universal.

See more: Lurie, *Higher algebra*, Proposition 4.8.1.17.

## Main results

* `InfinityCat.hasUniversalEvaluation`
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

noncomputable section

namespace InfinityCat

/-- **Presentable quasicategories have universal evaluations.** -/
theorem hasUniversalEvaluation : HasUniversalEvaluation.{w} := by
  intro C D _ _ hC hD
  obtain ⟨J, _, hJ, _, i, yC, S, LC, ιC, hyC, hS, h, hLC, -, hi, hSl⟩ :=
    hC.exists_reflectivePresentation
  obtain ⟨J', _, hJ', _, i', yD, S', LD, ιD, hyD, hS', h', hLD, hιD, hi', hS'l⟩ :=
    hD.exists_reflectivePresentation
  have : Quasicategory (J ⊗ J') := quasicategory_tensor
  have hJJ : ∀ n, Small.{w} ((J ⊗ J').obj n) := small_obj_tensor hJ hJ'
  obtain ⟨_, y₂, hy₂, hgen₂, hext₂⟩ := exists_free_presheaves_yoneda (J ⊗ J')
  have hP := isPresentable_presheaves_small (J ⊗ J') hJJ
  choose Φ hΦ using fun d : J' _⦋0⦌ =>
    h.extends_ _ (fun K hK => hP.hasColimitsOfShape hK) (lift (𝟙 J) (SSet.const d) ≫ y₂)
  choose Ψ hΨ using fun c : J _⦋0⦌ =>
    h'.extends_ _ (fun K hK => hP.hasColimitsOfShape hK) (lift (SSet.const c) (𝟙 J') ≫ y₂)
  -- the local objects of the images of the two sets
  let W : Set ((presheaves.{w} (J ⊗ J')) _⦋1⦌) :=
    Set.range (fun p : J' _⦋0⦌ × S => (Φ p.1).app _ p.2.1) ∪
      Set.range fun p : J _⦋0⦌ × S' => (Ψ p.1).app _ p.2.1
  have hW : Small.{w} W := by
    have := hJ (op ⦋0⦌)
    have := hJ' (op ⦋0⦌)
    infer_instance
  have hWiff : ∀ e, e ∈ W ↔ (∃ d s, s ∈ S ∧ (Φ d).app _ s = e) ∨
      ∃ c s, s ∈ S' ∧ (Ψ c).app _ s = e := fun e =>
    ⟨Or.imp (fun ⟨⟨d, s, hs⟩, he⟩ => ⟨d, s, hs, he⟩) fun ⟨⟨c, s, hs⟩, he⟩ => ⟨c, s, hs, he⟩,
      Or.imp (fun ⟨d, s, hs, he⟩ => ⟨⟨d, s, hs⟩, he⟩) fun ⟨c, s, hs, he⟩ => ⟨⟨c, s, hs⟩, he⟩⟩
  have : Quasicategory (localSubcategory W : SSet.{w + 1}) := quasicategory_fullSubcomplex _
  obtain ⟨L₂, hL₂⟩ := exists_isLeftAdjoint_localSubcategory_of_isPresentable hP W
  have hT : IsPresentable.{w} (localSubcategory W : SSet.{w + 1}) :=
    (hP.exists_isPresentable_localSubcategory W).choose_spec
  obtain ⟨b, hb, hkb, hU⟩ := exists_universal_of_presented (fun K hK => hT.hasColimitsOfShape hK)
    h h' (isPresentedBy_localSubcategory hP hgen₂ hext₂ hL₂) Φ hΦ Ψ hΨ hWiff
  -- the adjoint in two variables, as a functor to the functors with left adjoints
  obtain ⟨Θ, φ, hφ, hu, hΘ⟩ := exists_adjointInTwoVariables hC hD hT b hb
  let Θhat : (localSubcategory W : SSet.{w + 1}) ⟶ (rightAdjointFunctors C.op D : SSet.{w + 1}) :=
    Subcomplex.lift (MonoidalClosed.curry Θ) (range_le_fullSubcomplex _ fun t => by
      change ∃ L : D ⟶ C.op, IsLeftAdjoint L ((homVertexEquiv C.op D).symm _)
      rw [homVertexEquiv_symm_eq_homOfVertex, homOfVertex_app_eq_lift_comp_uncurry,
        MonoidalClosed.uncurry_curry]
      exact hΘ t)
  -- both quasicategories as parts of the presheaves on the product
  have hι : Θhat ≫ (rightAdjointFunctors C.op D).ι = MonoidalClosed.curry Θ :=
    Subcomplex.lift_ι _ _
  have ha : IsFullEmbedding (localSubcategory W).ι :=
    (isFullEmbedding_of_lift (Q := {Z | IsLocalObject W Z})
      (fun _ _ hab ha => ha.of_vertexIso hab) (r := 𝟙 (localSubcategory W : SSet.{w + 1}))
      (Category.id_comp (localSubcategory W).ι)
      (isEquivalence_of_isIso (𝟙 (localSubcategory W : SSet.{w + 1})))).1
  refine exists_universalEvaluation_of_isEquivalence hT hb hU hφ hu hι
    (ha.isEquivalence_of_le (isFullEmbedding_valuesPresheaf
      (isFullEmbedding_rightAdjointFunctors_pre hD h.generating) hιD)
      (natEquiv_valuesPresheaf hyD hLD hi' hy₂ hL₂ hkb hφ hu hι) ?_)
  rintro v ⟨x, hx⟩
  exact ⟨⟨_, (vertex_mem_fullSubcomplex_iff _).2 (isLocalObject_valuesPresheaf hyC hLC hi hSl
    hyD hLD hS'l hy₂ Φ hΦ Ψ hΨ (fun e he => (hWiff e).1 he) x)⟩, hx⟩

end InfinityCat
