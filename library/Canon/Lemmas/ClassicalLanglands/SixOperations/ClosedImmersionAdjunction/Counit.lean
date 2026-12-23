import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.Adjunction

/-!
# The counit of the adjoint of a closed direct image

Let `f : X ⟶ Y` be a closed embedding and `T` a bimodule on `X` whose tensor products are
annihilated by equations of `X`. On a module `M` without stalks off the image, the counit
`f_*(T ⊗ Hom(T, f⁻¹M)) ⟶ M` is invertible as soon as the evaluation
`T ⊗ Hom(T, f⁻¹M) ⟶ f⁻¹M` is: Kashiwara's equivalence on the level of modules.

## Main results

* `ClassicalLanglands.RelativeBimodule.isIso_embeddingAdjunction_counit`
* `ClassicalLanglands.RelativeBimodule.essImage_embeddingImage`
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace Opposite SheafOfModules Limits

namespace ClassicalLanglands.RelativeBimodule

/-- Let an adjunction be made from another one and bijections `Hom(J F N, M) ≃ Hom(F N, I M)`. Then
its counit corresponds to that of the other one. -/
theorem apply_counit_mkOfHomEquiv {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) {J : D ⥤ E} {I : E ⥤ D}
    (e : ∀ N M, ((F ⋙ J).obj N ⟶ M) ≃ (F.obj N ⟶ I.obj M)) (h₁) (h₂) (M : E) :
    e _ _ ((Adjunction.mkOfHomEquiv (F := F ⋙ J) (G := I ⋙ G)
      ⟨fun N M => (e N M).trans (adj.homEquiv N (I.obj M)), h₁, h₂⟩).counit.app M) =
        adj.counit.app (I.obj M) := by
  rw [← Adjunction.homEquiv_symm_id, Adjunction.mkOfHomEquiv_homEquiv]
  exact ((e _ _).apply_symm_apply _).trans (adj.homEquiv_symm_id _)

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {R' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  (T : RelativeBimodule (𝟙 X) (inverseImageRing f R.obj).obj R'.obj)
  (hf : Topology.IsClosedEmbedding f)
  (hT : ∀ N : SheafOfModules.{u} R', IsAnnihilated (T.sheafTensorOnSheaves.obj N))
  {M : SheafOfModules.{u} R}

/-- The counit corresponds to the evaluation. -/
theorem pushforwardRestrict_embeddingAdjunction_counit :
    pushforwardRestrict hf ((T.embeddingAdjunction hf hT).counit.app M) =
      T.sheafTensorAdjunction.counit.app ((inverseImageModules f R).obj M) :=
  apply_counit_mkOfHomEquiv (J := inverseImagePushforward f R) (I := inverseImageModules f R)
    T.sheafTensorAdjunction (fun N M => (hT N).homEquiv M hf) _ _ M

variable (hM : ∀ y, y ∉ Set.range f → IsZero ((stalkAb R y).obj M))
  [IsIso (T.sheafTensorAdjunction.counit.app ((inverseImageModules f R).obj M))]

include hM in
/-- **Kashiwara's counit on a closed subspace.** -/
theorem isIso_embeddingAdjunction_counit :
    IsIso ((T.embeddingAdjunction hf hT).counit.app M) := by
  refine SheafOfModules.isIso_of_stalkAb _ fun y => ?_
  by_cases hy : y ∈ Set.range f
  swap
  · exact ⟨0, (isZero_stalkAb_pushforward _ hf.isClosed_range hy).eq_of_src _ _,
      (hM y hy).eq_of_src _ _⟩
  obtain ⟨x, rfl⟩ := hy
  rw [ConcreteCategory.isIso_iff_bijective]
  let φ := (T.embeddingAdjunction hf hT).counit.app M
  let ε := T.sheafTensorAdjunction.counit.app ((inverseImageModules f R).obj M)
  have hε : Function.Bijective ((stalkAb (inverseImageRing f R.obj) x).map ε) :=
    (ConcreteCategory.isIso_iff_bijective _).1 inferInstance
  have key : (inverseImageStalkMap f M x : _ → _) ∘ (stalkAb R (f x)).map φ =
      (stalkAb (inverseImageRing f R.obj) x).map ε ∘ pushforwardStalk f
        (T.sheafTensorOnSheaves.obj ((T.embeddingRestriction).obj M)) x := funext fun t =>
    (stalkAb_map_pushforwardRestrict hf φ x t).symm.trans (congrArg
      (fun g => (stalkAb (inverseImageRing f R.obj) x).map g (pushforwardStalk f _ x t))
      (T.pushforwardRestrict_embeddingAdjunction_counit hf hT))
  exact ((bijective_inverseImageStalkMap f M x).of_comp_iff' _).1
    (key ▸ hε.comp (bijective_pushforwardStalk _ hf.isInducing x))

include hf hT hM in
/-- A module without stalks off the image on which evaluation is invertible is a direct image. -/
theorem essImage_embeddingImage : T.embeddingImage.essImage M :=
  have := T.isIso_embeddingAdjunction_counit hf hT hM
  ⟨_, ⟨asIso ((T.embeddingAdjunction hf hT).counit.app M)⟩⟩

end ClassicalLanglands.RelativeBimodule

end
