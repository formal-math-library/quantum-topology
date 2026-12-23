import Canon.AlgebraicTopology.Quasicategory.Operad.ModuleCategory.Associative
import Canon.AlgebraicTopology.Quasicategory.Operad.ModuleCategory.Associative.Witnesses.BoolFalseModule
import Canon.Lemmas.AlgebraicTopology.AssocNullSection
import Canon.Lemmas.SSet.FunctorComplexVertex

/-!
# Tests for the modules over an associative algebra

* `exists_module_iff`, `toPremodules_injective`: a module over `A` is a functor on semi-inert
  arrows out of `⟨1⟩` whose restriction to the null arrows is `A` at the target.
* `exists_regular_iff`: an algebra, as a functor of the target, is a module over itself and over
  no other algebra.
* `exists_semiInertArrow`, `not_mem_semiInertArrows`: every arrow out of `⟨1⟩` is semi-inert, but a
  multiplication is not.
* `exists_module_not_regular_bool`: in the monoidal category of truth values there is a module
  over the algebra `⊤` other than the regular one.
* `exists_regular_not_module_integers`: in `Bℤ` there are algebras `A` and `B` such that the
  regular module of `A` is no module over `B`.
* `assocModulesIso`: the fibre of the forgetful map is the fibre of restriction to null arrows.
-/

namespace SSet.AssocModulesSanity

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite
open AssocSemiInert

variable {C : SSet.{u}}

/-- The map of an algebra on null arrows is its value at the target. -/
theorem homOfVertex_toNullArrows (q : C ⟶ assNerve.{u})
    (A : (assocAlgebras q : SSet.{u}) _⦋0⦌) :
    homOfVertex ((assocAlgebrasToNullArrows q).app _ A) =
      (operadSemiInertArrowsToOne.null assProj (assVertex.{u} 1)).ι ≫
        operadSemiInertArrowsToOne.target assProj (assVertex.{u} 1) ≫
          relativeFunctorSpace.toHom A.1 := by
  refine (homOfVertex_pre_app_vertex _ _).trans ?_
  exact Category.assoc _ _ _

/-- A functor keeping inert edges comes from a module over `A` exactly when its restriction to the
null arrows is `A` at the target. -/
theorem exists_module_iff (q : C ⟶ assNerve.{u}) (A : (assocAlgebras q : SSet.{u}) _⦋0⦌)
    (F : (operadPremodules assProj (assVertex.{u} 1) q : SSet.{u}) _⦋0⦌) :
    (∃ M : (assocModules q A) _⦋0⦌, (assocModules.toPremodules q A).app _ M = F) ↔
      (operadSemiInertArrowsToOne.null assProj (assVertex.{u} 1)).ι ≫
          relativeFunctorSpace.toHom F.1 =
        (operadSemiInertArrowsToOne.null assProj (assVertex.{u} 1)).ι ≫
          operadSemiInertArrowsToOne.target assProj (assVertex.{u} 1) ≫
            relativeFunctorSpace.toHom A.1 := by
  constructor
  · rintro ⟨M, rfl⟩
    have hA : (assocModulePairs.forget q).app _ ((pullback.fst _ _ : assocModules q A ⟶ _).app _ M) =
        A := by
      refine (ArrowVertex.pullback_vertex_condition M).trans ?_
      exact ArrowVertex.const_app _ _
    refine (homOfVertex_pre_app_vertex _ _).symm.trans ?_
    refine (congrArg homOfVertex (ArrowVertex.pullback_vertex_condition
      ((pullback.fst _ _ : assocModules q A ⟶ _).app _ M))).trans ?_
    rw [← homOfVertex_toNullArrows q A]
    exact congrArg (fun B => homOfVertex ((assocAlgebrasToNullArrows q).app _ B)) hA
  · intro h
    have e : ((operadPremodules assProj (assVertex.{u} 1) q).ι ≫ pullback.fst _ _ ≫
        (pre (operadSemiInertArrowsToOne.null assProj (assVertex.{u} 1)).ι).app C).app _ F =
        (assocAlgebrasToNullArrows q).app _ A := by
      rw [← diagramVertex_homOfVertex_eq ((assocAlgebrasToNullArrows q).app _ A),
        ← diagramVertex_homOfVertex_eq (((operadPremodules assProj (assVertex.{u} 1) q).ι ≫
          pullback.fst _ _ ≫ (pre _).app C).app _ F), homOfVertex_toNullArrows, ← h]
      exact congrArg diagramVertex (homOfVertex_pre_app_vertex _ _)
    refine ⟨ArrowVertex.pullbackMk (ArrowVertex.pullbackMk F A e) (stdSimplex.obj₀Equiv.symm 0)
      ((ArrowVertex.snd_pullbackMk F A e).trans (ArrowVertex.const_app _ _).symm), ?_⟩
    refine (congrArg ((assocModulePairs.toPremodules q).app _)
      (ArrowVertex.fst_pullbackMk _ _ _)).trans ?_
    exact ArrowVertex.fst_pullbackMk _ _ _

/-- A module over `A` is determined by its functor. -/
theorem toPremodules_injective (q : C ⟶ assNerve.{u})
    (A : (assocAlgebras q : SSet.{u}) _⦋0⦌) {M N : (assocModules q A) _⦋0⦌}
    (h : (assocModules.toPremodules q A).app _ M = (assocModules.toPremodules q A).app _ N) :
    M = N := by
  refine ArrowVertex.pullback_vertex_ext (ArrowVertex.pullback_vertex_ext h ?_)
    (yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _))
  exact (ArrowVertex.pullback_vertex_condition M).trans
    ((ArrowVertex.const_app _ _).trans ((ArrowVertex.const_app _ _).symm.trans
      (ArrowVertex.pullback_vertex_condition N).symm))

/-- The value of `A` at the target is a module over `B` exactly when `B` has the values of `A`:
every algebra is a module over itself, and the null arrows see the whole algebra. -/
theorem exists_regular_iff (q : C ⟶ assNerve.{u})
    (A B : (assocAlgebras q : SSet.{u}) _⦋0⦌) :
    (∃ M : (assocModules q B) _⦋0⦌,
      relativeFunctorSpace.toHom ((assocModules.toPremodules q B).app _ M).1 =
        operadSemiInertArrowsToOne.target assProj (assVertex.{u} 1) ≫
          relativeFunctorSpace.toHom A.1) ↔
      relativeFunctorSpace.toHom A.1 = relativeFunctorSpace.toHom B.1 := by
  constructor
  · rintro ⟨M, hM⟩
    refine eq_of_null_comp_eq ?_
    rw [← hM]
    exact (exists_module_iff q B _).1 ⟨M, rfl⟩
  · intro h
    obtain ⟨M, hM⟩ := (exists_module_iff q B (regularPremodule q A)).2 (by
      rw [toHom_regularPremodule, h])
    exact ⟨M, by rw [hM, toHom_regularPremodule]⟩

/-- The semi-inert arrows out of `⟨1⟩` are all arrows of the associative operad out of `⟨1⟩`. -/
theorem exists_semiInertArrow (e : assNerve.{u} _⦋1⦌) (he : assNerve.{u}.δ 1 e = assVertex 1) :
    ∃ s : (operadSemiInertArrowsToOne assProj (assVertex.{u} 1)) _⦋0⦌,
      edgeOfArrowVertex ((semiInertArrowCategory assProj.{u}).ι.app _
        ((pullback.fst _ _ : operadSemiInertArrowsToOne assProj (assVertex.{u} 1) ⟶ _).app _ s)) =
          e := by
  have hv : ArrowVertex.ofEdge e ∈ (semiInertArrowCategory assProj.{u}).obj (op ⦋0⦌) := by
    refine mem_semiInertArrows_of_one ?_
    rw [ArrowVertex.edgeOfArrowVertex_ofEdge]
    exact congrArg (fun v : assNerve.{u} _⦋0⦌ => v.down.obj 0) he
  refine ⟨ArrowVertex.pullbackMk ⟨_, hv⟩ (stdSimplex.obj₀Equiv.symm 0) ?_, ?_⟩
  · refine Eq.trans ?_ (ArrowVertex.const_app _ _).symm
    refine (ArrowVertex.evalAt_zero_app (ArrowVertex.ofEdge e)).trans ?_
    rw [ArrowVertex.edgeOfArrowVertex_ofEdge, he]
  · refine (congrArg (fun v => edgeOfArrowVertex ((semiInertArrowCategory assProj.{u}).ι.app _ v))
      (ArrowVertex.fst_pullbackMk _ _ _)).trans ?_
    exact ArrowVertex.edgeOfArrowVertex_ofEdge e

/-- An arrow of the associative operad that sends two letters to one, such as the multiplication
`⟨2⟩ ⟶ ⟨1⟩`, is not semi-inert. -/
theorem not_mem_semiInertArrows {m n : Assoc} (f : m ⟶ n) {i i' : Fin (m : ℕ)} {j : Fin (n : ℕ)}
    (hi : f.toFinPointed.hom.toFun (some i) = some j)
    (hi' : f.toFinPointed.hom.toFun (some i') = some j) (h : i ≠ i') :
    ArrowVertex.ofEdge (X := assNerve.{u}) (ULift.up (ComposableArrows.mk₁ f)) ∉
      (semiInertArrowCategory assProj.{u}).obj (op ⦋0⦌) := fun hm => by
  have hs : IsSemiInertArrow assProj.{u} (ULift.up (ComposableArrows.mk₁ f)) :=
    (congrArg (IsSemiInertArrow assProj.{u}) (ArrowVertex.edgeOfArrowVertex_ofEdge _)).mp
      ((vertex_mem_fullSubcomplex_iff_pred _ _).1 hm)
  exact h (Option.some_injective _ (hs.1 j _ _ hi hi'))

section Examples

open HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.Associative

/-- The monoidal category of truth values under conjunction has a module over its algebra `⊤`
that is not `⊤` as a module over itself. -/
theorem exists_module_not_regular_bool :
    IsMonoidalInfinityCategory BoolAss.qA ∧
      ∃ M : (assocModules BoolAss.qA BoolAss.trueAlg) _⦋0⦌,
        relativeFunctorSpace.toHom
            ((assocModules.toPremodules BoolAss.qA BoolAss.trueAlg).app _ M).1 ≠
          operadSemiInertArrowsToOne.target assProj (assVertex.{0} 1) ≫
            relativeFunctorSpace.toHom BoolAss.trueAlg.1 := by
  refine ⟨BoolAss.isMonoidal_qA, ?_⟩
  have hT : relativeFunctorSpace.toHom BoolAss.trueAlg.1 = BoolAss.secMap :=
    BoolAss.toHom_trueVertex
  obtain ⟨M, hM⟩ := (exists_module_iff BoolAss.qA BoolAss.trueAlg BoolFalseModule.premodule).2 (by
    rw [BoolFalseModule.toHom_premodule, hT]
    exact BoolFalseModule.null_comp_toFun)
  exact ⟨M, by
    rw [hM, hT, BoolFalseModule.toHom_premodule]
    exact BoolFalseModule.toFun_ne_regular⟩

/-- In the one-object monoidal category `Bℤ` not every algebra is a module over every other: there
are algebras `A`, `B` with the regular module of `A` no module over `B`. -/
theorem exists_regular_not_module_integers :
    ∃ A B : (assocAlgebras AssociativeSanity.IntegerTranslations.proj : SSet.{0}) _⦋0⦌,
      ¬ ∃ M : (assocModules AssociativeSanity.IntegerTranslations.proj B) _⦋0⦌,
        relativeFunctorSpace.toHom
            ((assocModules.toPremodules AssociativeSanity.IntegerTranslations.proj B).app _ M).1 =
          operadSemiInertArrowsToOne.target assProj (assVertex.{0} 1) ≫
            relativeFunctorSpace.toHom A.1 := by
  obtain ⟨A, hA, -⟩ := AssociativeSanity.IntegerTranslations.exists_assocAlgebras_monoid 0
  obtain ⟨B, hB, -⟩ := AssociativeSanity.IntegerTranslations.exists_assocAlgebras_monoid 1
  refine ⟨A, B, fun h => ?_⟩
  have e := (exists_regular_iff _ A B).1 h
  have em : assocAlgebraMul A = assocAlgebraMul B := by
    unfold assocAlgebraMul assocAlgebraOperation
    rw [e]
  have e' : (⟨_, (assocAlgebraMul A : ComposableArrows _ 1).hom.label⟩ : Σ n, Fin n → ℤ) =
      ⟨_, (assocAlgebraMul B : ComposableArrows _ 1).hom.label⟩ :=
    congrArg (fun X : ComposableArrows AssociativeSanity.IntegerTranslations.Op 1 =>
      (⟨_, X.hom.label⟩ : Σ n, Fin n → ℤ)) em
  rw [hA, hB] at e'
  have hn : (show ℕ from (assocAlgebraMul B : ComposableArrows
      AssociativeSanity.IntegerTranslations.Op 1).right.base) = 1 :=
    congrArg (fun x : assNerve.{0} _⦋1⦌ => (x.down.obj 1 : ℕ)) (assocAlgebraMul_over _ B)
  have key : ∀ p p' : Σ n, Fin n → ℤ, p = p' → p'.1 = 1 → (∀ i, p.2 i = 0) →
      (∀ i, p'.2 i = 1) → False := by
    rintro ⟨n, f⟩ _ rfl hn₁ h0 h1
    exact one_ne_zero ((h1 ⟨0, lt_of_lt_of_eq Nat.one_pos hn₁.symm⟩).symm.trans (h0 _))
  exact key _ _ e' hn (fun _ => rfl) (fun _ => rfl)

end Examples

/-- Some monoidal ∞-category has a module other than an algebra over itself. -/
theorem exists_module_not_regular :
    ∃ (C : SSet.{0}) (q : C ⟶ assNerve.{0}), IsMonoidalInfinityCategory q ∧
      ∃ (A : (assocAlgebras q : SSet.{0}) _⦋0⦌) (M : (assocModules q A) _⦋0⦌),
        relativeFunctorSpace.toHom ((assocModules.toPremodules q A).app _ M).1 ≠
          operadSemiInertArrowsToOne.target assProj (assVertex.{0} 1) ≫
            relativeFunctorSpace.toHom A.1 := by
  obtain ⟨hq, M, hM⟩ := exists_module_not_regular_bool
  exact ⟨_, _, hq, _, M, hM⟩

/-- An algebra need not be a module over another algebra of the same category. -/
theorem exists_regular_not_module :
    ∃ (C : SSet.{0}) (q : C ⟶ assNerve.{0}) (A B : (assocAlgebras q : SSet.{0}) _⦋0⦌),
      ¬ ∃ M : (assocModules q B) _⦋0⦌,
        relativeFunctorSpace.toHom ((assocModules.toPremodules q B).app _ M).1 =
          operadSemiInertArrowsToOne.target assProj (assVertex.{0} 1) ≫
            relativeFunctorSpace.toHom A.1 :=
  ⟨_, _, exists_regular_not_module_integers⟩

/-- The modules over `A` are the fibre, along restriction to null arrows, over the value of `A` at
the targets. -/
def assocModulesIso (q : C ⟶ assNerve.{u}) (A : (assocAlgebras q : SSet.{u}) _⦋0⦌) :
    assocModules q A ≅
      operadModules assProj (assVertex.{u} 1) q (relativeFunctorSpace.toHom A.1) :=
  pullbackLeftPullbackSndIso _ _ _ ≪≫ pullback.congrHom rfl (by
    rw [const_comp]
    refine congrArg const ?_
    refine (diagramVertex_homOfVertex_eq _).symm.trans ?_
    rw [homOfVertex_toNullArrows]
    rfl)

end

end SSet.AssocModulesSanity
