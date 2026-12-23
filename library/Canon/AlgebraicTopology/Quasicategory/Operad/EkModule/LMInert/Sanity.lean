import Canon.AlgebraicTopology.Quasicategory.Operad.EkModule.LMInert

universe u

open CategoryTheory Limits Simplicial Opposite

noncomputable section

namespace SSet.LMCocartesianSanity

open SSet.LMCocartesian

/-- The map `(a, m) → m` of `LM⊗` that drops the algebra colour lies over an inert map of `Fin∗`
(`0 ↦ ∗`, `1 ↦ 1`).
See more: Lurie, Higher Algebra, Notation 4.2.1.6, pdf p. 506.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem inert_inertM : FinPointed.inert ((LM.toAss ⋙ Ass.toFinPointed).map LM.inertM) := by
  change ∀ j, ∃! i, LM.inertM.toAss.toFinPointed.hom.toFun i = some j
  simp only [ExistsUnique]
  decide

/-- The map `(a, m) → a` of `LM⊗` that drops the module colour lies over an inert map of `Fin∗`
(`0 ↦ 1`, `1 ↦ ∗`).
See more: Lurie, Higher Algebra, Notation 4.2.1.6, pdf p. 506.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem inert_inertA : FinPointed.inert ((LM.toAss ⋙ Ass.toFinPointed).map (LM.inertA 0)) := by
  change ∀ j, ∃! i, (LM.inertA 0).toAss.toFinPointed.hom.toFun i = some j
  simp only [ExistsUnique]
  decide

/-- The map `(a, m) → m` that drops the algebra colour is strongly coCartesian over `Fin∗`, in
Mathlib's sense.
See more: No printed source; Mathlib form `CategoryTheory.Functor.IsStronglyCocartesian`, tied by
`isStronglyCocartesian_iff`.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem isStronglyCocartesian_inertM :
    (LM.toAss ⋙ Ass.toFinPointed).IsStronglyCocartesian
      ((LM.toAss ⋙ Ass.toFinPointed).map LM.inertM) LM.inertM :=
  isStronglyCocartesian_of_inert _ inert_inertM

/-- Through Mathlib's own instance, the map `(a, m) → m` is then coCartesian over `Fin∗` in
Mathlib's weaker sense `CategoryTheory.Functor.IsCocartesian`: the notion used is Mathlib's own,
with its API.
See more: No printed source; Mathlib form `CategoryTheory.Functor.IsStronglyCocartesian`, tied by
`isStronglyCocartesian_iff`.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem isCocartesian_inertM :
    (LM.toAss ⋙ Ass.toFinPointed).IsCocartesian
      ((LM.toAss ⋙ Ass.toFinPointed).map LM.inertM) LM.inertM := by
  have := isStronglyCocartesian_inertM
  infer_instance

/-- The edge `(a, m) → m` of `N(LM⊗)` is coCartesian over `N(Fin∗)`.
See more: Lurie, Higher Algebra, Definition 4.2.1.7, pdf p. 506.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem isCocartesianEdge_inertM : IsCocartesianEdge lmProj.{0} (lmEdge LM.inertM) :=
  isCocartesianEdge_lmEdge _ inert_inertM

/-- The edge `(a, m) → a` of `N(LM⊗)` is inert in the ∞-operad `LM⊗`: over an inert map of `Fin∗`
and coCartesian.
See more: Lurie, Higher Algebra, Definition 4.2.1.7, pdf p. 506.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem isInertOver_inertA : IsInertOver lmProj.{0} (lmEdge (LM.inertA 0)) :=
  (isInertOver_lmProj_iff _).2 inert_inertA

/-- The edge `(a, m) → m` of `N(LM⊗)` is inert, through the general form for any edge.
See more: Lurie, Higher Algebra, Definition 4.2.1.7, pdf p. 506.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem isInertOver_inertM : IsInertOver lmProj.{0} (lmEdge LM.inertM) :=
  ⟨inert_inertM, isCocartesianEdge_lmProj _ inert_inertM⟩

/-- Non-example: the active edge `(a, m) → m` of `N(LM⊗)` is not inert, by the criterion: both
points go to the one output. Fails if inertness were read from the end objects alone: the inert
edge that drops the algebra colour has the same ends `(a, m)` and `m`.
See more: Lurie, Higher Algebra, Definition 4.2.1.7, pdf p. 506.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem not_isInertOver_act : ¬ IsInertOver lmProj.{0} (lmEdge (LM.act 1)) := by
  rw [isInertOver_lmProj_iff]
  change ¬ ∀ j, ∃! i, (LM.act 1).toAss.toFinPointed.hom.toFun i = some j
  simp only [ExistsUnique]
  decide

/-- Non-example for `IsStronglyCocartesian`: the multiplication `(a, a) → a` of `LM⊗` of ordering
`0 < 1` is not strongly coCartesian over `Fin∗`: the multiplication of ordering `1 < 0` has the
same map of `Fin∗`, but is not the first followed by an endomorphism of `a` over the identity.
Fails if the notion asked only for a factorisation in `Fin∗`, or if every map of `LM⊗` counted.
See more: No printed source; Mathlib form `CategoryTheory.Functor.IsStronglyCocartesian`, tied by
`isStronglyCocartesian_iff`.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem not_isStronglyCocartesian_mul :
    ¬ (LM.toAss ⋙ Ass.toFinPointed).IsStronglyCocartesian
      ((LM.toAss ⋙ Ass.toFinPointed).map
        (Ass.toLM.map (Ass.ofOrdering ([0, 1] : List (Fin 2)) (by decide))))
      (Ass.toLM.map (Ass.ofOrdering ([0, 1] : List (Fin 2)) (by decide))) := by
  intro h
  have hP : (LM.toAss ⋙ Ass.toFinPointed).map
      (Ass.toLM.map (Ass.ofOrdering ([0, 1] : List (Fin 2)) (by decide))) ≫ 𝟙 _ =
      (LM.toAss ⋙ Ass.toFinPointed).map
        (Ass.toLM.map (Ass.ofOrdering ([1, 0] : List (Fin 2)) (by decide))) := by
    rw [Category.comp_id]
    change FinPointed.ofPartial _ = FinPointed.ofPartial _
    congr 1
    funext i
    fin_cases i <;> decide
  obtain ⟨k, ⟨hc, hk⟩, -⟩ := (isStronglyCocartesian_iff _ _).1 h _ _ hP
  have hk' : k.toAss.toFinPointed = 𝟙 _ := hk
  have hs : ∀ (a : Fin 1) (j : Fin 1), k.toAss.toFinPointed.hom.toFun (some a) = some j ↔
      a = (fun _ => 0) j := fun a j => by
    rw [Subsingleton.elim a 0, Subsingleton.elim j 0, hk']
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  have hf := congrArg (fun φ : Ass.toLM.obj (2 : ℕ) ⟶ Ass.toLM.obj (1 : ℕ) =>
    Ass.Hom.fibre (LM.Hom.toAss φ) (0 : Fin 1)) hc
  change (Ass.Hom.fibre (m := 1) (n := 1) k.toAss (0 : Fin 1)).flatMap
    (fun _ => ([0, 1] : List (Fin 2))) = ([1, 0] : List (Fin 2)) at hf
  rw [fibre_eq_singleton (m := 1) (n := 1) k.toAss (fun _ => 0) hs] at hf
  exact absurd hf (by decide)

/-- The vertex values of the helper `jOf`: a vertex of `Δ[2]` off `0` and off `b`.
See more: No printed source; plumbing for `isCocartesianEdge_nerveMap`.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem jOf_values : jOf (n := 0) 0 = 1 ∧ jOf (n := 0) 1 = 2 ∧ jOf (n := 0) 2 = 1 := by
  decide

/-- The edge of `Assoc²` (at `E₁⊗ = Assoc⊗`, `e = 𝟙`) over the edge `d : [2] → [1]` of `N(Δ)ᵒᵖ`
of the outer face `δ₂ : [1] → [2]` is inert in `Assoc²` (`Cut(δ₂) : ⟨2⟩ → ⟨1⟩`, `1 ↦ 1`,
`2 ↦ ∗`). Fails if `Cut` sent the face to an active map.
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem isInertVia_outer_face (d : deltaOpNerve.{0} _⦋1⦌)
    (hd : d = ULift.up (ComposableArrows.mk₁ (SimplexCategory.δ (2 : Fin 3)).op)) :
    IsInertVia (assocSqToLM (𝟙 assNerve.{0})) lmProj
      (yonedaEquiv (pullback.lift (yonedaEquiv.symm d) (yonedaEquiv.symm d ≫ cutNerve)
        (Category.comp_id _).symm)) := by
  rw [isInertVia_assocSqToLM_iff, ← yonedaEquiv_comp, assocSqToLM, pullback.lift_fst_assoc,
    yonedaEquiv_comp, Equiv.apply_symm_apply, hd]
  change ∀ j, ∃! i, (Ass.toFinPointed.map (LM.toAss.map (Ass.toLM.map
    (SimplexCategory.cutFunctor.map (SimplexCategory.δ (2 : Fin 3)).op)))).hom.toFun i = some j
  simp only [ExistsUnique]
  decide

/-- Non-example: the edge of `Assoc²` over the inner face `δ₁` is not inert (`Cut(δ₁)` sends both
points to `1`). Fails if every edge of `Assoc²` counted as inert.
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem not_isInertVia_inner_face (d : deltaOpNerve.{0} _⦋1⦌)
    (hd : d = ULift.up (ComposableArrows.mk₁ (SimplexCategory.δ (1 : Fin 3)).op)) :
    ¬ IsInertVia (assocSqToLM (𝟙 assNerve.{0})) lmProj
      (yonedaEquiv (pullback.lift (yonedaEquiv.symm d) (yonedaEquiv.symm d ≫ cutNerve)
        (Category.comp_id _).symm)) := by
  rw [isInertVia_assocSqToLM_iff, ← yonedaEquiv_comp, assocSqToLM, pullback.lift_fst_assoc,
    yonedaEquiv_comp, Equiv.apply_symm_apply, hd]
  change ¬ ∀ j, ∃! i, (Ass.toFinPointed.map (LM.toAss.map (Ass.toLM.map
    (SimplexCategory.cutFunctor.map (SimplexCategory.δ (1 : Fin 3)).op)))).hom.toFun i = some j
  simp only [ExistsUnique]
  decide

end SSet.LMCocartesianSanity
