import Canon.AlgebraicTopology.Quasicategory.Operad.EkModule.RightCut

noncomputable section

namespace SSet.RightCutSanity

open CategoryTheory Limits MonoidalCategory Simplicial Opposite
open SSet.LMCocartesian SSet.RMCocartesian

/-- `rev` reverses the fibre order: the action `(a, a, m) → m` of ordering `0 < 1 < 2` goes to
the map of `RM⊗` of ordering `2 < 1 < 0`. Fails if `rev` kept the orders.
See more: Lurie, Higher Algebra, proof of Theorem 4.3.2.7, pdf p. 545.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem revRM_act_fibre :
    ((LM.revRM.map (LM.act 2)).toAss.fibre (0 : Fin 1)).map Fin.val = [2, 1, 0] := by
  decide

/-- `rev` keeps objects: `LCut([1]) = (a, m)` is sent to the object `(a, m)` of `RM⊗`.
See more: Lurie, Higher Algebra, proof of Theorem 4.3.2.7, pdf p. 545.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem revRM_obj_tuple : (LM.revRM.obj (LM.tuple 1)).col (0 : Fin 2) = .a ∧
    (LM.revRM.obj (LM.tuple 1)).col (1 : Fin 2) = .m := by
  decide

/-- `rev⁻¹` reverses the fibre order of a map of `RM⊗`: the multiplication of `Assoc⊗ ⊆ RM⊗` of
ordering `0 < 1` goes to the map of `LM⊗` of ordering `1 < 0`.
See more: Lurie, Higher Algebra, proof of Theorem 4.3.2.7, pdf p. 545.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem revLM_mul_fibre : ((RM.revLM.map (Ass.toRM.map (X := (2 : ℕ)) (Y := (1 : ℕ))
    (Ass.ofOrdering (m := 2) [0, 1] (by decide)))).toAss.fibre (0 : Fin 1)).map Fin.val =
      [1, 0] := by
  decide

/-- `rev⁻¹ ∘ rev` on the action `(a, m) → m` gives it back (the two reversals cancel).
See more: Lurie, Higher Algebra, proof of Theorem 4.3.2.7, pdf p. 545.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem revLM_revRM_act : RM.revLM.map (LM.revRM.map (LM.act 1)) = LM.act 1 :=
  RM.revLM_map_revRM_map _

/-- The nerve of `rev` on the edge `(a, m) → m` of ordering `0 < 1`: the edge of `N(RM⊗)` of
ordering `1 < 0`.
See more: Lurie, Higher Algebra, proof of Theorem 4.3.2.7, pdf p. 545.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem lmRevRM_act : ((lmRevRM.{0}.app (op ⦋1⦌) (lmEdge (LM.act 1))).down.hom.toAss.fibre
    (0 : Fin 1)).map Fin.val = [1, 0] := by
  decide

/-- The nerve of `rev⁻¹` on the edge `rev(act)`: the ordering `0 < 1` again.
See more: Lurie, Higher Algebra, proof of Theorem 4.3.2.7, pdf p. 545.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem rmRevLM_act : ((rmRevLM.{0}.app (op ⦋1⦌) (ULift.up (ComposableArrows.mk₁
    (LM.revRM.map (LM.act 1))))).down.hom.toAss.fibre (0 : Fin 1)).map Fin.val = [0, 1] := by
  decide

/-- `r` on the edge `rev(act)` of `N(RM⊗)` keeps the reversed ordering `1 < 0` in `Assoc⊗`. Fails
if `r` were read as `rev⁻¹` followed by `LM⊗ → Assoc⊗`.
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem rmToAss_act : (Ass.Hom.fibre (EkModule.rmToAss.{0}.app (op ⦋1⦌)
    (ULift.up (ComposableArrows.mk₁ (LM.revRM.map (LM.act 1))))).down.hom (0 : Fin 1)).map
      Fin.val = [1, 0] := by
  decide

/-- The isomorphism `N(LM⊗) ≅ N(RM⊗)` carries the inert edge `(a, m) → m` to an inert edge of
`RM⊗`.
See more: Lurie, Higher Algebra, proof of Theorem 4.3.2.7, pdf p. 545.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem lmNerveIsoRM_inertM :
    IsInertOver rmProj.{0} (lmNerveIsoRM.{0}.hom.app (op ⦋1⦌) (lmEdge LM.inertM)) := by
  rw [isInertOver_rmProj_iff]
  change ∀ j, ∃! i, LM.inertM.toAss.toFinPointed.hom.toFun i = some j
  simp only [ExistsUnique]
  decide

/-- The edge `(δᵢᵒᵖ, 𝟙 0)` of `N(Δᵒᵖ × [1])`, `δᵢ : [0] → [1]`.
See more: Lurie, Higher Algebra, proof of Theorem 4.3.2.7, pdf p. 545.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
abbrev arrowFace (i : Fin 2) : deltaOpArrowNerve.{0} _⦋1⦌ :=
  ComposableArrows.mk₁ (AsSmall.up.map (X := ((op ⦋1⦌, (0 : Fin 2)) : SimplexCategoryᵒᵖ × Fin 2))
    (Y := (op ⦋0⦌, (0 : Fin 2)))
    (((SimplexCategory.δ (n := 0) i).op, 𝟙 (0 : Fin 2)) :
      ((op ⦋1⦌, (0 : Fin 2)) : SimplexCategoryᵒᵖ × Fin 2) ⟶ (op ⦋0⦌, 0)))

/-- `rev × id` carries the edge at the face `δ₀ : [0] → [1]` to the edge at `δ₁`. Fails if
`rev × id` were the identity.
See more: Lurie, Higher Algebra, proof of Theorem 4.3.2.7, pdf p. 545.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem deltaOpArrowRev_face :
    (AsSmall.down.map (deltaOpArrowRev.{0}.app (op ⦋1⦌) (arrowFace 0)).hom).1 =
      (SimplexCategory.δ (n := 0) 1).op := by
  change (SimplexCategory.rev.map (SimplexCategory.δ (n := 0) 0)).op = _
  rw [SimplexCategory.rev_map_δ]
  rfl

/-- The map `⟨2⟩ → ⟨1⟩` of `Fin∗` under `γ'` at the edge `arrowFace i`.
See more: Lurie, Higher Algebra, proof of Theorem 4.3.2.7, pdf p. 545.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
abbrev gammaRFin (i : Fin 2) : Option (Fin 2) → Option (Fin 1) :=
  fun a => (rmProj.{0}.app _ (rcutGammaNerve.{0}.app _ (arrowFace i))).down.hom.hom.toFun a

/-- `γ'` at the edge `(δ₀ᵒᵖ, 𝟙 0)` of `N(Δᵒᵖ × [1])` is not inert in `RM⊗` (the action), and at
`(δ₁ᵒᵖ, 𝟙 0)` it is inert; the left-module `γ` does the opposite.
See more: Lurie, Higher Algebra, proof of Theorem 4.3.2.7, pdf p. 545.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem rcutGammaNerve_faces : ¬ IsInertOver rmProj.{0} (rcutGammaNerve.{0}.app _ (arrowFace 0)) ∧
    IsInertOver rmProj.{0} (rcutGammaNerve.{0}.app _ (arrowFace 1)) := by
  rw [isInertOver_rmProj_iff, isInertOver_rmProj_iff]
  change (¬ ∀ j : Fin 1, ∃! i : Option (Fin 2), gammaRFin 0 i = some j) ∧
    ∀ j : Fin 1, ∃! i : Option (Fin 2), gammaRFin 1 i = some j
  simp only [ExistsUnique]
  decide

/-- The edge `(δᵢᵒᵖ, 0 → 0)` of `N(Δ)ᵒᵖ × Δ¹`, `δᵢ : [0] → [1]`: a face at the end `{0}`.
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
abbrev faceAtZero (i : Fin 2) : (deltaOpNerve.{0} ⊗ Δ[1]) _⦋1⦌ :=
  (ULift.up (ComposableArrows.mk₁ (SimplexCategory.δ (n := 0) i).op), stdSimplex.edge 1 0 0 le_rfl)

/-- The edge `(δᵢᵒᵖ, 1 → 1)` of `N(Δ)ᵒᵖ × Δ¹`, `δᵢ : [1] → [2]`: a face at the end `{1}`.
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
abbrev faceAtOne (i : Fin 3) : (deltaOpNerve.{0} ⊗ Δ[1]) _⦋1⦌ :=
  (ULift.up (ComposableArrows.mk₁ (SimplexCategory.δ (n := 1) i).op), stdSimplex.edge 1 1 1 le_rfl)

/-- The map `⟨2⟩ → ⟨1⟩` of `Fin∗` under `m` at the face `faceAtZero i`.
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
abbrev mFinAtZero (i : Fin 2) : Option (Fin 2) → Option (Fin 1) :=
  fun a => (rmProj.{0}.app _ (rmSqMap.{0}.app _ (faceAtZero i))).down.hom.hom.toFun a

/-- The map `⟨2⟩ → ⟨1⟩` of `Fin∗` under the left-module `γ` at the face `faceAtZero i`.
See more: Lurie, Higher Algebra, Remark 4.2.2.8, pdf p. 515.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
abbrev gammaFinAtZero (i : Fin 2) : Option (Fin 2) → Option (Fin 1) :=
  fun a => (lmProj.{0}.app _ ((deltaOpProdToArrow ≫ lcutGammaNerve.{0}).app _
    (faceAtZero i))).down.hom.hom.toFun a

/-- The map `⟨2⟩ → ⟨1⟩` of `Fin∗` under `r ∘ m` at the face `faceAtOne i`.
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
abbrev rmFinAtOne (i : Fin 3) : Option (Fin 2) → Option (Fin 1) :=
  fun a => (assProj.{0}.app _ ((rmSqMap.{0} ≫ EkModule.rmToAss).app _
    (faceAtOne i))).down.hom.hom.toFun a

/-- The map `⟨2⟩ → ⟨1⟩` of `Fin∗` under `Cut(δᵢᵒᵖ)`, `δᵢ : [1] → [2]`.
See more: Lurie, Higher Algebra, Construction 4.1.2.9, pdf p. 462.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
abbrev cutFin (i : Fin 3) : Option (Fin 2) → Option (Fin 1) :=
  fun a => (assProj.{0}.app _ (cutNerve.{0}.app (op ⦋1⦌) (ULift.up (ComposableArrows.mk₁
    (SimplexCategory.δ (n := 1) i).op)))).down.hom.hom.toFun a

/-- `m` at the vertex `([0], 0)` is `RCut([0]) = (m)`: one point, of the module colour.
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem rmSqMap_initial : ((rmSqMap.{0}.app (op ⦋0⦌) lmSqInitialVertex).down.obj 0).n = 1 ∧
    ((rmSqMap.{0}.app (op ⦋0⦌) lmSqInitialVertex).down.obj 0).col (0 : Fin 1) = .m := by
  decide

/-- `m` at the face `δ₁ : [0] → [1]` (at the end `{0}`) is an inert edge of `RM⊗`: the algebra
point goes to the base point. Fails for the left-module `γ` (no `rev × id`), where `δ₁` gives the
action.
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem rmSqMap_face_one_inert : IsInertOver rmProj.{0} (rmSqMap.{0}.app _ (faceAtZero 1)) := by
  rw [isInertOver_rmProj_iff]
  change ∀ j : Fin 1, ∃! i : Option (Fin 2), mFinAtZero 1 i = some j
  simp only [ExistsUnique]
  decide

/-- `m` at the face `δ₀ : [0] → [1]` (at the end `{0}`) is not inert in `RM⊗`: both points go to
the one output (the action). Fails for the left-module `γ`, where `δ₀` gives an inert edge.
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem rmSqMap_face_zero_not_inert :
    ¬ IsInertOver rmProj.{0} (rmSqMap.{0}.app _ (faceAtZero 0)) := by
  rw [isInertOver_rmProj_iff]
  change ¬ ∀ j : Fin 1, ∃! i : Option (Fin 2), mFinAtZero 0 i = some j
  simp only [ExistsUnique]
  decide

/-- The left-module reading, for contrast: `γ` (no reversal) at the face `δ₀` is inert in `LM⊗`.
See more: Lurie, Higher Algebra, Remark 4.2.2.8, pdf p. 515.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem lcutGamma_face_zero_inert : IsInertOver lmProj.{0}
    ((deltaOpProdToArrow ≫ lcutGammaNerve.{0}).app _ (faceAtZero 0)) := by
  rw [isInertOver_lmProj_iff]
  change ∀ j : Fin 1, ∃! i : Option (Fin 2), gammaFinAtZero 0 i = some j
  simp only [ExistsUnique]
  decide

/-- At the end `{1}`, `r ∘ m` on the face `δ₀ : [1] → [2]` is not `Cut(δ₀)`: its map
`⟨2⟩ → ⟨1⟩` keeps the point `1` of `⟨2⟩`, `Cut(δ₀)` keeps `2`. Fails if the end `{1}` of `m`
were `Cut` itself.
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem rmSqMap_end_one_ne_cut : rmFinAtOne 0 (some 0) ≠ cutFin 0 (some 0) := by
  decide

/-- At the end `{1}`, `r ∘ m` is `Cut` up to the relabelling `i ↦ n + 1 - i` of `⟨n⟩`: on each of
the three faces `δᵢ : [1] → [2]`, the map of `r ∘ m` after reversing `⟨2⟩` is the map of `Cut(δᵢ)`.
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem rmSqMap_end_one_relabel :
    ∀ i : Fin 3, ∀ a : Option (Fin 2), rmFinAtOne i (a.map Fin.rev) = cutFin i a := by
  decide

/-- The map `⟨2⟩ → ⟨1⟩` of `Fin∗` under `σ ∘ Cut ∘ rev` at `δᵢᵒᵖ`, `δᵢ : [1] → [2]`.
See more: Lurie, Higher Algebra, proof of Theorem 4.3.2.7, pdf p. 545.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
abbrev revCutFin (i : Fin 3) : Option (Fin 2) → Option (Fin 1) :=
  fun a => (assProj.{0}.app _ ((deltaOpRev.{0} ≫ cutNerve ≫ assReverse).app (op ⦋1⦌)
    (ULift.up (ComposableArrows.mk₁ (SimplexCategory.δ (n := 1) i).op)))).down.hom.hom.toFun a

/-- The map `rev((a, m) → m)` of `RM⊗` lies over an inert map of `Fin∗`.
See more: Lurie, Higher Algebra, Variant 4.2.1.36, pdf p. 512.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem inert_revInertM :
    FinPointed.inert ((RM.toAss ⋙ Ass.toFinPointed).map (LM.revRM.map LM.inertM)) := by
  change ∀ j, ∃! i, LM.inertM.toAss.toFinPointed.hom.toFun i = some j
  simp only [ExistsUnique]
  decide

/-- `rev((a, m) → m)` is strongly coCartesian over `Fin∗` in `RM⊗`.
See more: Lurie, Higher Algebra, Variant 4.2.1.36, pdf p. 512.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem isStronglyCocartesian_revInertM :
    (RM.toAss ⋙ Ass.toFinPointed).IsStronglyCocartesian
      ((RM.toAss ⋙ Ass.toFinPointed).map (LM.revRM.map LM.inertM)) (LM.revRM.map LM.inertM) :=
  RMCocartesian.isStronglyCocartesian_of_inert _ inert_revInertM

/-- The edge `rev((a, m) → m)` of `N(RM⊗)` is `rmProj`-coCartesian.
See more: Lurie, Higher Algebra, Variant 4.2.1.36, pdf p. 512.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem isCocartesianEdge_revInertM :
    IsCocartesianEdge rmProj.{0} (ULift.up (ComposableArrows.mk₁ (LM.revRM.map LM.inertM))) :=
  isCocartesianEdge_rmEdge _ inert_revInertM

/-- The edge of `m` at the face `δ₁` is `rmProj`-coCartesian.
See more: Lurie, Higher Algebra, Variant 4.2.1.36, pdf p. 512.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem isCocartesianEdge_rmSqMap_face_one :
    IsCocartesianEdge rmProj.{0} (rmSqMap.{0}.app _ (faceAtZero 1)) :=
  isCocartesianEdge_rmProj _ rmSqMap_face_one_inert.1

/-- Non-example: the multiplication `(a, a) → a` of `Assoc⊗ ⊆ RM⊗` is not inert in `RM⊗`.
See more: Lurie, Higher Algebra, Variant 4.2.1.36, pdf p. 512.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem not_isInertOver_mul : ¬ IsInertOver rmProj.{0} (ULift.up (ComposableArrows.mk₁
    (Ass.toRM.map (X := (2 : ℕ)) (Y := (1 : ℕ))
      (Ass.ofOrdering (m := 2) [0, 1] (by decide))))) := by
  intro h
  have h' := (isInertOver_rmProj_iff _).1 h
  change ∀ j, ∃! i, (Ass.ofOrdering (m := 2) [0, 1] (by decide)).toFinPointed.hom.toFun i =
    some j at h'
  revert h'
  simp only [ExistsUnique]
  decide

/-- `rev` on `N(Δ)ᵒᵖ` carries the edge `δ₀ᵒᵖ` (`δ₀ : [1] → [2]`) to `δ₂ᵒᵖ`. Fails if `rev` were the
identity.
See more: Lurie, Higher Algebra, proof of Theorem 4.3.2.7, pdf p. 545.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem deltaOpRev_face : (deltaOpRev.{0}.app (op ⦋1⦌)
    (ULift.up (ComposableArrows.mk₁ (SimplexCategory.δ (n := 1) 0).op))).down.hom =
      (SimplexCategory.δ (n := 1) 2).op := by
  have h : SimplexCategory.rev.map (SimplexCategory.δ (n := 1) 0) = SimplexCategory.δ 2 :=
    SimplexCategory.rev_map_δ _
  change (SimplexCategory.rev.map (SimplexCategory.δ (n := 1) 0)).op = _
  rw [h]

/-- The end `{1}` of `r ∘ m`, applied at the face `δ₀ᵒᵖ` (`δ₀ : [1] → [2]`): it is `σ(Cut(δ₂ᵒᵖ))`,
whose map of `Fin∗` keeps the point `1` of `⟨2⟩` (where `Cut(δ₀ᵒᵖ)` keeps `2`).
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem rmSqMap_end_one_face :
    (CartesianMonoidalCategory.lift (𝟙 deltaOpNerve.{0}) (const (stdSimplex.obj₀Equiv.symm 1)) ≫
      rmSqMap.{0} ≫ EkModule.rmToAss).app (op ⦋1⦌)
        (ULift.up (ComposableArrows.mk₁ (SimplexCategory.δ (n := 1) 0).op)) =
      (deltaOpRev.{0} ≫ cutNerve ≫ assReverse).app (op ⦋1⦌)
        (ULift.up (ComposableArrows.mk₁ (SimplexCategory.δ (n := 1) 0).op)) ∧
    revCutFin 0 (some 0) = some 0 ∧ cutFin 0 (some 0) = none :=
  ⟨congrArg (fun f => f.app (op ⦋1⦌)
    (ULift.up (ComposableArrows.mk₁ (SimplexCategory.δ (n := 1) 0).op))) rmSqMap_end_one,
    by decide, by decide⟩

/-- The section `N(Δ)ᵒᵖ × Δ¹ → X` of `X = (N(Δ)ᵒᵖ × Δ¹) ×_{RM⊗} (RM⊗ ×_{Assoc⊗} Assoc⊗)`: a
simplex `s` goes to `(s, (m s, r (m s)))`.
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
abbrev sectionX :
    deltaOpNerve.{0} ⊗ Δ[1] ⟶ pullback rmSqMap.{0} (pullback.fst EkModule.rmToAss (𝟙 assNerve)) :=
  pullback.lift (𝟙 _)
    (pullback.lift rmSqMap (rmSqMap ≫ EkModule.rmToAss) (Category.comp_id _).symm)
    (by rw [Category.id_comp, pullback.lift_fst])

/-- The section is a section of `X → N(Δ)ᵒᵖ × Δ¹`.
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem sectionX_fst : sectionX ≫ pullback.fst _ _ = 𝟙 _ := pullback.lift_fst _ _ _

/-- The vertex `x ∈ X` over `([0], 0)`, at `E = Assoc⊗`, `e = 𝟙`.
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
abbrev vertexX :
    {x : (pullback rmSqMap.{0} (pullback.fst EkModule.rmToAss (𝟙 assNerve.{0}))) _⦋0⦌ //
      (pullback.fst rmSqMap (pullback.fst EkModule.rmToAss (𝟙 assNerve.{0}))).app _ x =
        lmSqInitialVertex} :=
  ⟨sectionX.app _ lmSqInitialVertex,
    congrArg (fun f => f.app (op ⦋0⦌) lmSqInitialVertex) sectionX_fst⟩

/-- The vertex of `LM² = X_{x/}` at `x` itself (the constant cone).
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
abbrev coneVertex : (lmSqTied (𝟙 assNerve.{0}) vertexX) _⦋0⦌ := ⟨const vertexX.1, comp_const _ _⟩

/-- The vertex of `LM²` at `x` lies over `([0], 0)`.
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem proj_coneVertex :
    (lmSq.proj rmSqMap EkModule.rmToAss (𝟙 assNerve.{0}) vertexX).app _ coneVertex =
      lmSqInitialVertex := by
  have hy : ∀ {X : SSet.{0}} (v : X _⦋0⦌), yonedaEquiv (const (X := Δ[0]) v) = v := by
    intro X v
    change X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op v = v
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from by ext i; fin_cases i; rfl]
    simp
  change (pullback.fst rmSqMap (pullback.fst EkModule.rmToAss (𝟙 assNerve.{0}))).app _
    (yonedaEquiv (const (X := Δ[0]) vertexX.1)) = _
  rw [hy]
  exact vertexX.2

/-- The square of `X` at `E = Assoc⊗`, `e = 𝟙`, at the closed vertex `x`.
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem toE_comp_vertexX : lmSqTied.toE (𝟙 assNerve.{0}) vertexX ≫ 𝟙 _ =
    lmSq.proj rmSqMap EkModule.rmToAss (𝟙 assNerve.{0}) vertexX ≫ rmSqMap ≫ EkModule.rmToAss :=
  lmSqTied.toE_comp _ _

/-- `LM² → E₁⊗` (here `Assoc⊗`) sends the vertex at `x` to `r(RCut([0])) = ⟨1⟩`.
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem toE_coneVertex :
    @id ℕ (((lmSqTied.toE (𝟙 assNerve.{0}) vertexX).app _ coneVertex).down.obj 0) = 1 := by
  have h : (lmSqTied.toE (𝟙 assNerve.{0}) vertexX).app _ coneVertex =
      EkModule.rmToAss.app _ (rmSqMap.app _ lmSqInitialVertex) := by
    have := congrArg (fun f => f.app (op ⦋0⦌) coneVertex) toE_comp_vertexX
    refine this.trans ?_
    change EkModule.rmToAss.app _ (rmSqMap.app _
      ((lmSq.proj rmSqMap EkModule.rmToAss (𝟙 assNerve.{0}) vertexX).app _ coneVertex)) = _
    rw [proj_coneVertex]
  rw [h]
  decide

/-- `φ : LM² → LM⊗` sends the vertex at `x` to `rev⁻¹(RCut([0])) = (m)`, one point of the module
colour.
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem lmSqToLM_coneVertex : (lmSqToLM (𝟙 assNerve.{0}) vertexX).app _ coneVertex =
      rmRevLM.app _ (rmSqMap.app _ lmSqInitialVertex) ∧
    ((rmRevLM.{0}.app _ (rmSqMap.app _ lmSqInitialVertex)).down.obj 0).col (0 : Fin 1) = .m := by
  refine ⟨?_, by decide⟩
  change rmRevLM.app _ (rmSqMap.app _
    ((lmSq.proj rmSqMap EkModule.rmToAss (𝟙 assNerve.{0}) vertexX).app _ coneVertex)) = _
  rw [proj_coneVertex]

end SSet.RightCutSanity
