import Canon.AlgebraicTopology.Quasicategory.Operad.EkModule.Relabel

namespace SSet.RelabelSanity

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SimplexCategory

/-- The relabelling of `⟨3⟩` sends `1, 2, 3` to `3, 2, 1`, and keeps the base point. Fails for the
identity and for a cyclic shift.
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem revRelabel_three :
    (Ass.revRelabel 3).toFinPointed.hom.toFun (some 0) = some 2 ∧
    (Ass.revRelabel 3).toFinPointed.hom.toFun (some 1) = some 1 ∧
    (Ass.revRelabel 3).toFinPointed.hom.toFun (some 2) = some 0 ∧
    (Ass.revRelabel 3).toFinPointed.hom.toFun none = none := by
  decide

/-- Each fibre of the relabelling of `⟨3⟩` is one point: over `1` lies `3`.
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem revRelabel_three_fibre : (Ass.revRelabel 3).fibre 0 = [2] ∧
    (Ass.revRelabel 3).fibre 1 = [1] := by
  decide

/-- Non-example: the relabelling of `⟨2⟩` is not the identity of `Assoc⊗`.
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem revRelabel_two_ne_id :
    (Ass.revRelabel 2 : (show Assoc from (2 : ℕ)) ⟶ (show Assoc from (2 : ℕ))) ≠
      𝟙 (show Assoc from (2 : ℕ)) := by
  intro h
  have h' := congrArg (fun f : (show Assoc from (2 : ℕ)) ⟶ (show Assoc from (2 : ℕ)) =>
    Ass.Hom.fibre (m := 2) (n := 2) f 0) h
  revert h'
  decide

/-- The inverse of the relabelling isomorphism is the relabelling: on `⟨3⟩` it sends `1` to `3`.
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem revRelabelIso_inv_three :
    (Ass.Hom.toFinPointed (m := 3) (n := 3) (Ass.revRelabelIso 3).inv).hom.toFun (some 0) =
      some 2 := by
  decide

/-- The component of `σ ∘ Cut ∘ rev ≅ Cut` at `[2]` on `Fin∗`, as a map `⟨2⟩ → ⟨2⟩`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
abbrev etaTwo : Option (Fin 2) → Option (Fin 2) :=
  fun a => (Ass.Hom.toFinPointed (m := 2) (n := 2) (cutRevIso.hom.app (op ⦋2⦌))).hom.toFun a

/-- The map `⟨2⟩ → ⟨1⟩` of `Fin∗` under `σ(Cut(rev δᵢᵒᵖ))`, `δᵢ : [1] → [2]`.

See more: Lurie, Higher Algebra, proof of Theorem 4.3.2.7, pdf p. 545.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
abbrev revCutFace (i : Fin 3) : Option (Fin 2) → Option (Fin 1) :=
  fun a => (Ass.Hom.toFinPointed (m := 2) (n := 1)
    ((SimplexCategory.rev.op ⋙ cutFunctor ⋙ Ass.reverse).map
      (SimplexCategory.δ (n := 1) i).op)).hom.toFun a

/-- The map `⟨2⟩ → ⟨1⟩` of `Fin∗` under `Cut(δᵢᵒᵖ)`, `δᵢ : [1] → [2]`.

See more: Lurie, Higher Algebra, Construction 4.1.2.9, pdf p. 462.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
abbrev cutFace (i : Fin 3) : Option (Fin 2) → Option (Fin 1) :=
  fun a => (Ass.Hom.toFinPointed (m := 2) (n := 1)
    (cutFunctor.map (SimplexCategory.δ (n := 1) i).op)).hom.toFun a

/-- The component at `[2]` is the relabelling `1 ↦ 2`, `2 ↦ 1` of `⟨2⟩`.
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem etaTwo_values :
    etaTwo (some 0) = some 1 ∧ etaTwo (some 1) = some 0 ∧ etaTwo none = none := by
  decide

/-- The naturality square at `[2]`, on `Fin∗`, on each of the three faces `δᵢ : [1] → [2]`:
`σ(Cut(rev δᵢᵒᵖ)) = Cut(δᵢᵒᵖ) ∘ η₂` (the component at `[1]` is the identity of `⟨1⟩`).
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem square_faces_fin : ∀ i : Fin 3, ∀ a : Option (Fin 2),
    revCutFace i a = cutFace i (etaTwo a) := by
  decide

/-- Non-example: without the relabelling the square fails on the face `δ₀`: `σ(Cut(rev δ₀ᵒᵖ))`
keeps the point `1` of `⟨2⟩`, `Cut(δ₀ᵒᵖ)` keeps `2`.
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem square_face_zero_needs_eta : revCutFace 0 (some 0) ≠ cutFace 0 (some 0) := by
  decide

/-- On the inner face `δ₁ : [1] → [2]` (the multiplication `⟨2⟩ → ⟨1⟩`), the two composites of the
square have the fibre `2, 1` over the one point of `⟨1⟩`: on the left `σ` reverses
`Cut(δ₁ᵒᵖ)`'s order `1, 2`; on the right the relabelling of `⟨2⟩` carries that order to `2, 1`.
The order tells: without `σ` the left side would read `1, 2`.
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem square_face_one_fibre :
    Ass.Hom.fibre (m := 2) (n := 1) ((SimplexCategory.rev.op ⋙ cutFunctor ⋙ Ass.reverse).map
      (SimplexCategory.δ (n := 1) 1).op ≫ cutRevIso.hom.app (op ⦋1⦌)) 0 = [1, 0] ∧
    Ass.Hom.fibre (m := 2) (n := 1) (cutRevIso.hom.app (op ⦋2⦌) ≫
      cutFunctor.map (SimplexCategory.δ (n := 1) 1).op) 0 = [1, 0] ∧
    Ass.Hom.fibre (m := 2) (n := 1) (cutFunctor.map (SimplexCategory.δ (n := 1) 1).op) 0 =
      [0, 1] := by
  decide

/-- The naturality of `cutRevIso`, applied at the face `δ₁ᵒᵖ : [2] → [1]` of `Δᵒᵖ`.
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem cutRev_naturality_face_one :
    (SimplexCategory.rev.op ⋙ cutFunctor ⋙ Ass.reverse).map (SimplexCategory.δ (n := 1) 1).op ≫
        (Ass.revRelabelIso 1).hom =
      (Ass.revRelabelIso 2).hom ≫ cutFunctor.map (SimplexCategory.δ (n := 1) 1).op :=
  cutRev_naturality _

/-- The section `N(Δ)ᵒᵖ × Δ¹ → X` of `X = (N(Δ)ᵒᵖ × Δ¹) ×_{RM⊗} (RM⊗ ×_{Assoc⊗} Assoc⊗)`: a simplex
`s` goes to `(s, (m s, r (m s)))`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
noncomputable abbrev sectionX :
    deltaOpNerve.{0} ⊗ Δ[1] ⟶ pullback rmSqMap.{0} (pullback.fst EkModule.rmToAss (𝟙 assNerve)) :=
  pullback.lift (𝟙 _)
    (pullback.lift rmSqMap (rmSqMap ≫ EkModule.rmToAss) (Category.comp_id _).symm)
    (by rw [Category.id_comp, pullback.lift_fst])

/-- The section `N(Δ)ᵒᵖ → X ×_{Δ¹} {1}`, `τ ↦ sectionX (τ, 1)`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
noncomputable abbrev endSection : deltaOpNerve.{0} ⟶
    pullback (lift (𝟙 deltaOpNerve.{0}) (const (stdSimplex.obj₀Equiv.symm 1)))
      (pullback.fst rmSqMap.{0} (pullback.fst EkModule.rmToAss (𝟙 assNerve))) :=
  pullback.lift (𝟙 _) (lift (𝟙 deltaOpNerve.{0}) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ sectionX)
    (by rw [Category.assoc, pullback.lift_fst, Category.comp_id, Category.id_comp])

/-- The edge `δ₀ᵒᵖ : [2] → [1]` of `N(Δ)ᵒᵖ` (`δ₀ : [1] → [2]`).

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
abbrev faceZero : deltaOpNerve.{0} _⦋1⦌ :=
  ULift.up (ComposableArrows.mk₁ (SimplexCategory.δ (n := 1) 0).op)

/-- The map `⟨2⟩ → ⟨1⟩` of `Fin∗` of `σ(Cut(rev δ₀ᵒᵖ))`, the point of `E = Assoc⊗` over `δ₀ᵒᵖ` at
the end `{1}`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
abbrev endValue : Option (Fin 2) → Option (Fin 1) :=
  fun a => (assProj.{0}.app _ ((deltaOpRev.{0} ≫ cutNerve ≫ assReverse).app (op ⦋1⦌)
    faceZero)).down.hom.hom.toFun a

/-- `X ×_{Δ¹} {1} ≅ Assoc²` moves the base by `rev`: the point of `X` over `(δ₀ᵒᵖ, 1)` goes to a
point of `Assoc²` over `δ₂ᵒᵖ`. Fails if the isomorphism kept the base (`rev` read as the identity).
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem xEndOneIso_face_fst :
    endSection ≫ (xEndOneIso (𝟙 assNerve.{0})).hom ≫ pullback.fst _ _ = deltaOpRev ∧
    (deltaOpRev.{0}.app (op ⦋1⦌) faceZero).down.hom = (SimplexCategory.δ (n := 1) 2).op := by
  refine ⟨by rw [xEndOneIso_hom_fst, pullback.lift_fst_assoc, Category.id_comp], ?_⟩
  have h2 : SimplexCategory.rev.map (SimplexCategory.δ (n := 1) 0) = SimplexCategory.δ 2 :=
    SimplexCategory.rev_map_δ _
  change (SimplexCategory.rev.map (SimplexCategory.δ (n := 1) 0)).op = _
  rw [h2]

/-- `X ×_{Δ¹} {1} ≅ Assoc²` keeps the point of `E = Assoc⊗`: over `(δ₀ᵒᵖ, 1)` it is
`σ(Cut(δ₂ᵒᵖ))`, whose map `⟨2⟩ → ⟨1⟩` keeps the point `1`; and `Assoc²` is formed with `e ≫ σ`:
`Cut(δ₂ᵒᵖ)` keeps `1` too, while `Cut(δ₀ᵒᵖ)` (the base not moved) keeps `2`.
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem xEndOneIso_face_snd :
    endSection ≫ (xEndOneIso (𝟙 assNerve.{0})).hom ≫ pullback.snd _ _ =
      deltaOpRev ≫ cutNerve ≫ assReverse ∧
    endValue (some 0) = some 0 ∧ cutFace 2 (some 0) = some 0 ∧ cutFace 0 (some 0) = none := by
  refine ⟨?_, by decide, by decide, by decide⟩
  rw [xEndOneIso_hom_snd, pullback.lift_snd_assoc, Category.assoc, pullback.lift_snd_assoc,
    pullback.lift_snd]
  exact rmSqMap_end_one

/-- The point `(τ, σ(Cut(rev τ)))` of the fibre product over `σ ∘ Cut ∘ rev`, at `E = Assoc⊗`,
`e = 𝟙`.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
noncomputable abbrev revEndSection : deltaOpNerve.{0} ⟶
    pullback (deltaOpRev.{0} ≫ cutNerve ≫ assReverse) (𝟙 assNerve.{0}) :=
  pullback.lift (𝟙 _) (deltaOpRev ≫ cutNerve ≫ assReverse)
    (by rw [Category.id_comp, Category.comp_id])

/-- `endOneRevIso` at `E = Assoc⊗`, `e = 𝟙`: `(τ, σ(Cut(rev τ)))` goes to `(rev τ, σ(Cut(rev τ)))`,
a point of `Assoc²` formed with `σ`; at `τ = δ₀ᵒᵖ` the base becomes `δ₂ᵒᵖ`.
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem endOneRevIso_section :
    revEndSection ≫ (endOneRevIso (𝟙 assNerve.{0})).hom ≫ pullback.fst _ _ = deltaOpRev ∧
    revEndSection ≫ (endOneRevIso (𝟙 assNerve.{0})).hom ≫ pullback.snd _ _ =
      deltaOpRev ≫ cutNerve ≫ assReverse :=
  ⟨by rw [endOneRevIso_hom_fst, pullback.lift_fst_assoc, Category.id_comp],
    by rw [endOneRevIso_hom_snd, pullback.lift_snd]⟩

/-- The map `(a, m) → m` of `LM⊗` lies over an inert map of `Fin∗`.
See more: Lurie, Higher Algebra, Definition 4.2.1.7, pdf p. 506.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem inert_inertM : FinPointed.inert ((LM.toAss ⋙ Ass.toFinPointed).map LM.inertM) := by
  change ∀ j, ∃! i, LM.inertM.toAss.toFinPointed.hom.toFun i = some j
  simp only [ExistsUnique]
  decide

/-- At universe `1`, not `0`: the edge `(a, m) → m` of `N(LM⊗)` is `lmProj`-coCartesian.
See more: Lurie, Higher Algebra, Definition 4.2.1.7, pdf p. 506.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem isCocartesianEdge_inertM_one :
    IsCocartesianEdge lmProj.{1} (ULift.up (ComposableArrows.mk₁ LM.inertM)) :=
  LMCocartesian.isCocartesianEdge_lmEdge_univ LM.inertM inert_inertM

/-- At universe `1`: the edge `(a, m) → m` of `N(LM⊗)` is inert in `LM⊗`.
See more: Lurie, Higher Algebra, Definition 4.2.1.7, pdf p. 506.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem isInertOver_inertM_one :
    IsInertOver lmProj.{1} (ULift.up (ComposableArrows.mk₁ LM.inertM)) :=
  (LMCocartesian.isInertOver_lmProj_iff_univ _).2 inert_inertM

/-- At universe `1`: the edge `rev((a, m) → m)` of `N(RM⊗)` is `rmProj`-coCartesian.
See more: Lurie, Higher Algebra, Variant 4.2.1.36, pdf p. 512.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem isCocartesianEdge_revInertM_one :
    IsCocartesianEdge rmProj.{1} (ULift.up (ComposableArrows.mk₁ (LM.revRM.map LM.inertM))) :=
  RMCocartesian.isCocartesianEdge_rmEdge_univ _ inert_inertM

/-- Non-example at universe `1`: the multiplication `(a, a) → a` of `Assoc⊗ ⊆ RM⊗` is not inert in
`RM⊗` (its map of `Fin∗` sends both points to one).
See more: Lurie, Higher Algebra, Variant 4.2.1.36, pdf p. 512.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem not_isInertOver_mul_one : ¬ IsInertOver rmProj.{1} (ULift.up (ComposableArrows.mk₁
    (Ass.toRM.map (X := (2 : ℕ)) (Y := (1 : ℕ))
      (Ass.ofOrdering (m := 2) [0, 1] (by decide))))) := by
  intro h
  have h' := (RMCocartesian.isInertOver_rmProj_iff_univ _).1 h
  change ∀ j, ∃! i, (Ass.ofOrdering (m := 2) [0, 1] (by decide)).toFinPointed.hom.toFun i =
    some j at h'
  revert h'
  simp only [ExistsUnique]
  decide

end SSet.RelabelSanity
