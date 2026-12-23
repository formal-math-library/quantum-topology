/-
Local equivalence of decorated cobordisms.
-/
import Canon.DGGPR.Proofs.Local.GluedFamily
import Canon.Lemmas.DGGPR.LawsHold

/-!
# Local equivalence of decorated cobordisms

Two decorated cobordisms are locally equivalent when they are joined by diffeomorphisms and by
changes inside a cube between closed expressions with one evaluation.  The relation is kept by
gluing and by disjoint union, and it is used to remove and insert small unknots coloured by the
unit.

## Main definitions

* `DefectTQFT.LocallyEquivalent θ M M'`: the relation.

## Main results

* `DefectTQFT.LocallyEquivalent.gluing_left`, `DefectTQFT.LocallyEquivalent.gluing_right`.
* `DefectTQFT.LocallyEquivalent.union`.
* `DefectTQFT.LocallyEquivalent.value_eq`: an invariant that does not see such changes.
-/

open CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning

noncomputable section

universe w v u

namespace DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C]

/-- One step: a diffeomorphism, or two members of a cube family of closed expressions with one
evaluation. -/
def LocalStep (θ : 𝟭 C ≅ 𝟭 C) {S T : DecoratedSurface C} (M M' : DecoratedCobordism S T) : Prop :=
  M.IsDiffeomorphic M' ∨
    ∃ E : Fin 2 → RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit,
      RibbonDiagramB.eval θ (E 0) = RibbonDiagramB.eval θ (E 1) ∧ IsCubeFamily ![M, M'] E

/-- Decorated cobordisms joined by finitely many local steps and their inverses. -/
def LocallyEquivalent (θ : 𝟭 C ≅ 𝟭 C) {S T : DecoratedSurface C}
    (M M' : DecoratedCobordism S T) : Prop :=
  Relation.EqvGen (LocalStep θ) M M'

variable {θ : 𝟭 C ≅ 𝟭 C} {R S T S' T' : DecoratedSurface C}

/-- Diffeomorphic cobordisms are locally equivalent. -/
theorem LocallyEquivalent.of_isDiffeomorphic {M M' : DecoratedCobordism S T}
    (h : M.IsDiffeomorphic M') : LocallyEquivalent θ M M' :=
  .rel _ _ (.inl h)

/-- Every cobordism is locally equivalent to itself. -/
theorem LocallyEquivalent.refl (M : DecoratedCobordism S T) : LocallyEquivalent θ M M :=
  Relation.EqvGen.refl M

/-- Local equivalence is symmetric. -/
theorem LocallyEquivalent.symm {M M' : DecoratedCobordism S T} (h : LocallyEquivalent θ M M') :
    LocallyEquivalent θ M' M :=
  Relation.EqvGen.symm _ _ h

/-- Local equivalence is transitive. -/
theorem LocallyEquivalent.trans {M M' M'' : DecoratedCobordism S T}
    (h : LocallyEquivalent θ M M') (h' : LocallyEquivalent θ M' M'') :
    LocallyEquivalent θ M M'' :=
  Relation.EqvGen.trans _ _ _ h h'

/-- Gluing locally equivalent cobordisms with one cobordism after them gives locally equivalent
cobordisms. -/
theorem LocallyEquivalent.gluing_left {M M' : DecoratedCobordism R S}
    (h : LocallyEquivalent θ M M') {N : DecoratedCobordism S T} {X X' : DecoratedCobordism R T}
    (hX : M.IsGluing N X) (hX' : M'.IsGluing N X') : LocallyEquivalent θ X X' := by
  induction h generalizing X X' with
  | rel M M' hs =>
    rcases hs with hd | ⟨E, hE, hF⟩
    · exact .of_isDiffeomorphic ((cobordismLaws C).gluing_congr _ _ _ _ _ _ hd
        (DecoratedCobordism.isDiffeomorphic_refl _) hX hX')
    · refine .rel _ _ (.inr ⟨E, hE, hF.glued_left (N := N) fun i => ?_⟩)
      fin_cases i
      exacts [hX, hX']
  | refl M =>
    exact .of_isDiffeomorphic ((cobordismLaws C).gluing_congr _ _ _ _ _ _
      (DecoratedCobordism.isDiffeomorphic_refl _) (DecoratedCobordism.isDiffeomorphic_refl _) hX hX')
  | symm M M' _ ih => exact (ih hX' hX).symm
  | trans M M' M'' _ _ ih ih' =>
    obtain ⟨Y, hY⟩ := DecoratedCobordism.exists_isGluing M' N
    exact (ih hX hY).trans (ih' hY hX')

/-- Gluing one cobordism with locally equivalent ones after it gives locally equivalent
cobordisms. -/
theorem LocallyEquivalent.gluing_right {N N' : DecoratedCobordism S T}
    (h : LocallyEquivalent θ N N') {M : DecoratedCobordism R S} {X X' : DecoratedCobordism R T}
    (hX : M.IsGluing N X) (hX' : M.IsGluing N' X') : LocallyEquivalent θ X X' := by
  induction h generalizing X X' with
  | rel N N' hs =>
    rcases hs with hd | ⟨E, hE, hF⟩
    · exact .of_isDiffeomorphic ((cobordismLaws C).gluing_congr _ _ _ _ _ _
        (DecoratedCobordism.isDiffeomorphic_refl _) hd hX hX')
    · refine .rel _ _ (.inr ⟨E, hE, hF.glued_right (M := M) fun i => ?_⟩)
      fin_cases i
      exacts [hX, hX']
  | refl N =>
    exact .of_isDiffeomorphic ((cobordismLaws C).gluing_congr _ _ _ _ _ _
      (DecoratedCobordism.isDiffeomorphic_refl _) (DecoratedCobordism.isDiffeomorphic_refl _) hX hX')
  | symm N N' _ ih => exact (ih hX' hX).symm
  | trans N N' N'' _ _ ih ih' =>
    obtain ⟨Y, hY⟩ := DecoratedCobordism.exists_isGluing M N'
    exact (ih hX hY).trans (ih' hY hX')

/-- Disjoint unions with one cobordism on the right keep local equivalence. -/
theorem LocallyEquivalent.union_left {M M' : DecoratedCobordism S T}
    (h : LocallyEquivalent θ M M') {N : DecoratedCobordism S' T'}
    {U U' : DecoratedCobordism (S.sum S') (T.sum T')} (hU : M.IsDisjointUnion N U)
    (hU' : M'.IsDisjointUnion N U') : LocallyEquivalent θ U U' := by
  induction h generalizing U U' with
  | rel M M' hs =>
    rcases hs with hd | ⟨E, hE, hF⟩
    · exact .of_isDiffeomorphic ((cobordismLaws C).union_congr _ _ _ _ _ _ hd
        (DecoratedCobordism.isDiffeomorphic_refl _) hU hU')
    · refine .rel _ _ (.inr ⟨E, hE, hF.union_left (N := N) fun i => ?_⟩)
      fin_cases i
      exacts [hU, hU']
  | refl M =>
    exact .of_isDiffeomorphic ((cobordismLaws C).union_congr _ _ _ _ _ _
      (DecoratedCobordism.isDiffeomorphic_refl _) (DecoratedCobordism.isDiffeomorphic_refl _) hU hU')
  | symm M M' _ ih => exact (ih hU' hU).symm
  | trans M M' M'' _ _ ih ih' =>
    obtain ⟨Y, -, hY⟩ := DecoratedCobordism.exists_isDisjointUnion M' N
    exact (ih hU hY).trans (ih' hY hU')

/-- Disjoint unions with one cobordism on the left keep local equivalence. -/
theorem LocallyEquivalent.union_right {N N' : DecoratedCobordism S' T'}
    (h : LocallyEquivalent θ N N') {M : DecoratedCobordism S T}
    {U U' : DecoratedCobordism (S.sum S') (T.sum T')} (hU : M.IsDisjointUnion N U)
    (hU' : M.IsDisjointUnion N' U') : LocallyEquivalent θ U U' := by
  induction h generalizing U U' with
  | rel N N' hs =>
    rcases hs with hd | ⟨E, hE, hF⟩
    · exact .of_isDiffeomorphic ((cobordismLaws C).union_congr _ _ _ _ _ _
        (DecoratedCobordism.isDiffeomorphic_refl _) hd hU hU')
    · refine .rel _ _ (.inr ⟨E, hE, hF.union_right (N := M) fun i => ?_⟩)
      fin_cases i
      exacts [hU, hU']
  | refl N =>
    exact .of_isDiffeomorphic ((cobordismLaws C).union_congr _ _ _ _ _ _
      (DecoratedCobordism.isDiffeomorphic_refl _) (DecoratedCobordism.isDiffeomorphic_refl _) hU hU')
  | symm N N' _ ih => exact (ih hU' hU).symm
  | trans N N' N'' _ _ ih ih' =>
    obtain ⟨Y, -, hY⟩ := DecoratedCobordism.exists_isDisjointUnion M N'
    exact (ih hU hY).trans (ih' hY hU')

/-- Disjoint unions of locally equivalent cobordisms are locally equivalent. -/
theorem LocallyEquivalent.union {M M' : DecoratedCobordism S T}
    (hM : LocallyEquivalent θ M M') {N N' : DecoratedCobordism S' T'}
    (hN : LocallyEquivalent θ N N') {U U' : DecoratedCobordism (S.sum S') (T.sum T')}
    (hU : M.IsDisjointUnion N U) (hU' : M'.IsDisjointUnion N' U') :
    LocallyEquivalent θ U U' := by
  obtain ⟨Y, -, hY⟩ := DecoratedCobordism.exists_isDisjointUnion M' N
  exact (hM.union_left hU hY).trans (hN.union_right hY hU')

/-- Composites of locally equivalent cobordisms are locally equivalent. -/
theorem LocallyEquivalent.gluing {M M' : DecoratedCobordism R S}
    (hM : LocallyEquivalent θ M M') {N N' : DecoratedCobordism S T}
    (hN : LocallyEquivalent θ N N') {X X' : DecoratedCobordism R T}
    (hX : M.IsGluing N X) (hX' : M'.IsGluing N' X') : LocallyEquivalent θ X X' := by
  obtain ⟨Y, hY⟩ := DecoratedCobordism.exists_isGluing M' N
  exact (hM.gluing_left hX hY).trans (hN.gluing_right hY hX')

/-- A function that sees neither diffeomorphisms nor changes in a cube between expressions with
one evaluation is constant on local equivalence classes. -/
theorem LocallyEquivalent.value_eq {α : Sort w} {Z : DecoratedCobordism S T → α}
    (hcongr : ∀ X X', DecoratedCobordism.IsDiffeomorphic X X' → Z X = Z X')
    (hcube : ∀ (E : Fin 2 → RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
      (V : Fin 2 → DecoratedCobordism S T),
        RibbonDiagramB.eval θ (E 0) = RibbonDiagramB.eval θ (E 1) → IsCubeFamily V E →
          Z (V 0) = Z (V 1))
    {M M' : DecoratedCobordism S T} (h : LocallyEquivalent θ M M') : Z M = Z M' := by
  induction h with
  | rel M M' hs =>
    rcases hs with hd | ⟨E, hE, hF⟩
    · exact hcongr _ _ hd
    · exact hcube E ![M, M'] hE hF
  | refl M => rfl
  | symm M M' _ ih => exact ih.symm
  | trans M M' M'' _ _ ih ih' => exact ih.trans ih'

end DefectTQFT

end
