import Canon.CobordismLow.DimensionTwo.Proofs.Generation.Extension

/-!
# Gluing a composite cell to a given one

If restriction along a map `q : P ⟶ X'` is a weak equivalence over chosen components, so is
restriction along its cobase change by a monomorphism.  A diagram obtained from `X'` by joining the
image of `q` to data in `X` by a cylinder therefore extends over the components of maps out of
`X`: this attaches a cell together with a witness for its composite.

## Main results

* `CobordismLow.Local.isWeakEquivalence_restrictOver_comp`: composition.
* `CobordismLow.Local.isWeakEquivalence_restrictOver_of_isPushout`: cobase change.
* `CobordismLow.Local.ExtendsOver.of_cylinder`: the cell with its witness.
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra HigherCat
open SSet.modelCategoryQuillen
open Canon (mapSpace componentsSubcomplex componentsLift)

namespace CobordismLow.Local

variable {N : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N} {X X' Y R P : Diagram N}

/-- Components over a composite are components over components. -/
theorem classesOver_comp (α : X ⟶ X') (β : X' ⟶ Y) (T : Set (SSet.π₀ (mapSpace X (model C)))) :
    classesOver (α ≫ β) T = classesOver β (classesOver α T) := by
  ext c
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
  rw [mk_mem_classesOver, mk_mem_classesOver, mk_mem_classesOver, Canon.mapSpace.precomp_comp,
    NatTrans.comp_app_apply]

/-- Restriction over components along a composite is a weak equivalence when both are. -/
theorem isWeakEquivalence_restrictOver_comp (α : X ⟶ X') (β : X' ⟶ Y)
    {T : Set (SSet.π₀ (mapSpace X (model C)))}
    (hα : Canon.IsWeakEquivalence (restrictOver α T))
    (hβ : Canon.IsWeakEquivalence (restrictOver β (classesOver α T))) :
    Canon.IsWeakEquivalence (restrictOver (α ≫ β) T) := by
  have key : ∀ (S : Set (SSet.π₀ (mapSpace Y (model C))))
      (_ : S = classesOver β (classesOver α T))
      (a : (componentsSubcomplex _ S : SSet.{0}) ⟶ (componentsSubcomplex _ T : SSet.{0})),
      a ≫ (componentsSubcomplex _ T).ι =
          (componentsSubcomplex _ S).ι ≫ mapSpace.precomp (α ≫ β) (model C) →
        Canon.IsWeakEquivalence a := by
    rintro S rfl a ha
    have e : a = restrictOver β (classesOver α T) ≫ restrictOver α T := by
      refine (cancel_mono (componentsSubcomplex _ T).ι).1 (ha.trans ?_)
      simp only [Category.assoc, restrictOver_ι, restrictOver_ι_assoc,
        Canon.mapSpace.precomp_comp]
    exact e ▸ hβ.comp hα
  exact key _ (classesOver_comp α β T) _ (restrictOver_ι _ _)

/-- A weak equivalence over components stays one after cobase change along a monomorphism. -/
theorem isWeakEquivalence_restrictOver_of_isPushout (hC : IsTarget C) {q : P ⟶ X'} {j : P ⟶ R}
    {c : X' ⟶ Y} {d : R ⟶ Y} (sq : IsPushout q j c d) [Mono j]
    {T : Set (SSet.π₀ (mapSpace P (model C)))} {T' : Set (SSet.π₀ (mapSpace R (model C)))}
    (hT : T' ⊆ classesOver j T) (h : Canon.IsWeakEquivalence (restrictOver q T)) :
    Canon.IsWeakEquivalence (restrictOver d T') := by
  have := kanComplex_mapSpace_model hC X'
  have := kanComplex_mapSpace_model hC P
  have := kanComplex_mapSpace_model hC R
  have := fibration_precomp_model j hC
  have : Fibration (componentsSubcomplex _ T).ι := Canon.fibration_componentsSubcomplex_ι _ T
  have : Fibration (componentsSubcomplex _ T').ι := Canon.fibration_componentsSubcomplex_ι _ T'
  have : SSet.KanComplex (componentsSubcomplex _ T : SSet.{0}) :=
    isFibrant_of_fibration (componentsSubcomplex _ T).ι
  have : Fibration (componentsSubcomplex _ (classesOver q T)).ι :=
    Canon.fibration_componentsSubcomplex_ι _ _
  have : SSet.KanComplex (componentsSubcomplex _ (classesOver q T) : SSet.{0}) :=
    isFibrant_of_fibration (componentsSubcomplex _ (classesOver q T)).ι
  let g : (componentsSubcomplex _ T' : SSet.{0}) ⟶ (componentsSubcomplex _ T : SSet.{0}) :=
    componentsLift T ((componentsSubcomplex _ T').ι ≫ mapSpace.precomp j (model C)) fun y ↦
      mk_mem_classesOver.1 (hT (Canon.π₀_mk_mem_of_componentsSubcomplex _ y))
  have hg : g ≫ (componentsSubcomplex _ T).ι =
      (componentsSubcomplex _ T').ι ≫ mapSpace.precomp j (model C) :=
    Canon.componentsLift_ι _ _ _
  have : Fibration g := Canon.fibration_of_comp_mono
    (i := (componentsSubcomplex _ T).ι) (by rw [hg]; infer_instance)
  have pb := Canon.mapSpace.isPullback_precomp sq (model C)
  let c' : (componentsSubcomplex _ (classesOver d T') : SSet.{0}) ⟶
      (componentsSubcomplex _ (classesOver q T) : SSet.{0}) :=
    componentsLift _ ((componentsSubcomplex _ _).ι ≫ mapSpace.precomp c (model C)) fun y ↦
      mk_mem_classesOver.2 (by
        rw [← NatTrans.comp_app_apply, Category.assoc, pb.w, ← Category.assoc,
          NatTrans.comp_app_apply]
        exact mk_mem_classesOver.1 (hT (mk_mem_classesOver.1
          (Canon.π₀_mk_mem_of_componentsSubcomplex (classesOver d T') y))))
  refine Canon.IsWeakEquivalence.of_isPullback h (p := g) (c := c') ?_
  have hc' : c' ≫ (componentsSubcomplex _ _).ι =
      (componentsSubcomplex _ _).ι ≫ mapSpace.precomp c (model C) := Canon.componentsLift_ι _ _ _
  have w : ∀ s : PullbackCone g (restrictOver q T),
      (s.snd ≫ (componentsSubcomplex _ (classesOver q T)).ι) ≫ mapSpace.precomp q (model C) =
        (s.fst ≫ (componentsSubcomplex _ T').ι) ≫ mapSpace.precomp j (model C) := fun s ↦ by
    rw [Category.assoc, Category.assoc, ← restrictOver_ι, ← hg, ← Category.assoc,
      ← Category.assoc, s.condition]
  have hl : ∀ (s : PullbackCone g (restrictOver q T)) y,
      SSet.π₀.mk ((pb.lift _ _ (w s)).app (op ⦋0⦌) y) ∈ classesOver d T' := fun s y ↦
    mk_mem_classesOver.2 (by
      rw [← NatTrans.comp_app_apply, pb.lift_snd, NatTrans.comp_app_apply]
      exact Canon.π₀_mk_mem_of_componentsSubcomplex T' _)
  refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ componentsLift _ _ (hl s))
    (fun s ↦ ?_) (fun s ↦ ?_) fun s m h₁ h₂ ↦ ?_⟩⟩
  · refine (cancel_mono (componentsSubcomplex _ T).ι).1 ?_
    rw [Category.assoc, Category.assoc, hg, restrictOver_ι, reassoc_of% hc',
      restrictOver_ι_assoc, pb.w]
  · refine (cancel_mono (componentsSubcomplex _ T').ι).1 ?_
    rw [Category.assoc, restrictOver_ι, Canon.componentsLift_ι_assoc, pb.lift_snd]
  · refine (cancel_mono (componentsSubcomplex _ (classesOver q T)).ι).1 ?_
    rw [Category.assoc, hc', Canon.componentsLift_ι_assoc, pb.lift_fst]
  · refine (cancel_mono (componentsSubcomplex _ (classesOver d T')).ι).1 ?_
    rw [Canon.componentsLift_ι]
    refine pb.hom_ext ?_ ?_
    · rw [pb.lift_fst, ← h₂, Category.assoc, Category.assoc, hc']
    · rw [pb.lift_snd, ← h₁, Category.assoc, Category.assoc, restrictOver_ι]

/-- A cell together with a witness for its composite: `R` joins the free composite cell to data in
`X` and is local over `X`, and the composite of the cell is `q`. -/
theorem ExtendsOver.of_cylinder (hC : IsTarget C) {k : X ⟶ R} [Mono k] (hk : IsLocal k)
    {q : P ⟶ X'} {j : P ⟶ R} {c : X' ⟶ Y} {d : R ⟶ Y} (sq : IsPushout q j c d) [Mono j]
    [Mono (k ≫ d)] {T : Set (SSet.π₀ (mapSpace P (model C)))}
    {T₀ : Set (SSet.π₀ (mapSpace X (model C)))} (hT : classesOver k T₀ ⊆ classesOver j T)
    (h : Canon.IsWeakEquivalence (restrictOver q T)) : ExtendsOver C T₀ (k ≫ d) :=
  (extendsOver_iff hC _ _).2 (isWeakEquivalence_restrictOver_comp k d
    ((extendsOver_iff hC k T₀).1 (ExtendsOver.of_isLocal hC hk))
    (isWeakEquivalence_restrictOver_of_isPushout hC sq hT h))

end CobordismLow.Local
