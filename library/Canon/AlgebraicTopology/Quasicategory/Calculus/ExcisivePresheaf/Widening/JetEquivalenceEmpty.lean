import Canon.AlgebraicTopology.Quasicategory.Calculus.ExcisivePresheaf

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite

namespace SSet.ExcisivePresheafWidening.JetEquivalence

/-- The simplicial set with no simplices, as the empty subcomplex of `Δ[0]`. -/
abbrev emptySSet : SSet.{u} := ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})

/-- `emptySSet` has no simplices. -/
theorem emptySSet_false {m : SimplexCategoryᵒᵖ} (x : (emptySSet.{u}).obj m) : False := by
  simpa using x.2

/-- A product of final simplicial sets is final. -/
noncomputable def isTerminalTensor {A B : SSet.{u}} (hA : IsTerminal A) (hB : IsTerminal B) :
    IsTerminal (A ⊗ B) :=
  IsTerminal.ofUniqueHom (fun Y ↦ lift (hA.from Y) (hB.from Y))
    fun _ _ ↦ CartesianMonoidalCategory.hom_ext _ _ (hA.hom_ext _ _) (hB.hom_ext _ _)

/-- A pullback of final simplicial sets is final. -/
noncomputable def isTerminalPullback {A B Z : SSet.{u}} (f : A ⟶ Z) (g : B ⟶ Z)
    (hA : IsTerminal A) (hB : IsTerminal B) (hZ : IsTerminal Z) : IsTerminal (pullback f g) :=
  IsTerminal.ofUniqueHom (fun Y ↦ pullback.lift (hA.from Y) (hB.from Y) (hZ.hom_ext _ _))
    fun _ _ ↦ pullback.hom_ext (hA.hom_ext _ _) (hB.hom_ext _ _)

/-- An iterated exponential `(X^L)^K` of a final `X` is final. -/
noncomputable def isTerminalIhom {X : SSet.{u}} (hX : IsTerminal X) (K L : SSet.{u}) :
    IsTerminal ((ihom K).obj ((ihom L).obj X)) :=
  (hX.isTerminalObj (ihom L)).isTerminalObj (ihom K)

/-- The mapping spaces of a final simplicial set are final. -/
noncomputable def isTerminalHomSpace {X : SSet.{u}} (hX : IsTerminal X) (x y : X _⦋0⦌) :
    IsTerminal (homSpace X x y) := by
  unfold homSpace
  exact isTerminalPullback _ _ (hX.isTerminalObj (ihom Δ[1])) stdSimplex.isTerminalObj₀
    (isTerminalTensor hX hX)

/-- The map from a final simplicial set to the point is a trivial fibration. -/
theorem trivialFibrations_toUnit {Y : SSet.{u}} (hY : IsTerminal Y) :
    trivialFibrations (toUnit Y) := by
  have : IsIso (toUnit Y) := ⟨⟨hY.from _, hY.hom_ext _ _, isTerminalTensorUnit.hom_ext _ _⟩⟩
  exact MorphismProperty.rlp_of_isIso _ _

/-- In a final simplicial set every vertex is initial. -/
theorem isHomInitial_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) (v : X _⦋0⦌) :
    IsHomInitial X v :=
  fun w ↦ trivialFibrations_toUnit (isTerminalHomSpace hX v w)

/-- A final simplicial set has at most one simplex in each degree. -/
theorem subsingleton_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) (m : SimplexCategory) :
    Subsingleton (X.obj (op m)) :=
  ⟨fun _ _ ↦ yonedaEquiv.symm.injective (hX.hom_ext _ _)⟩

/-- The cocone space of a diagram in a final simplicial set is final. -/
noncomputable def isTerminalCoconeSpace {K X : SSet.{u}} (hX : IsTerminal X) (p : K ⟶ X) :
    IsTerminal (coconeSpace p) :=
  isTerminalPullback _ _ (isTerminalIhom hX K Δ[1]) hX
    (isTerminalTensor (isTerminalIhom hX K Δ[0]) (isTerminalIhom hX K Δ[0]))

/-- A subcomplex of a final simplicial set containing every simplex is final. -/
noncomputable def isTerminalToSSet {X : SSet.{u}} (hX : IsTerminal X) (A : X.Subcomplex)
    (hA : ∀ m σ, σ ∈ A.obj m) : IsTerminal (A : SSet.{u}) :=
  IsTerminal.ofUniqueHom (fun Y ↦ Subcomplex.lift (hX.from Y) fun m _ _ ↦ hA m _)
    fun _ _ ↦ by rw [← cancel_mono A.ι]; exact hX.hom_ext _ _

/-- In a final simplicial set every cocone under a vertex is a reflection into a class that
holds of every vertex. -/
theorem isReflection_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) (S : X _⦋0⦌ → Prop)
    (hS : ∀ v, S v) {x : X _⦋0⦌} (c : (coconeSpace (yonedaEquiv.symm x)) _⦋0⦌) :
    IsReflection S c := by
  have hA : ∀ m σ, σ ∈ (fullSubcomplex (coconeSpace (yonedaEquiv.symm x))
      fun d ↦ S (coconeApex d)).obj m := fun _ _ _ ↦ hS _
  exact ⟨hA _ c,
    isHomInitial_of_isTerminal (isTerminalToSSet (isTerminalCoconeSpace hX _) _ hA) _⟩

/-- In a final simplicial set every edge is an equivalence. -/
theorem isEquivalenceEdge_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) (s : X _⦋1⦌) :
    IsEquivalenceEdge s := by
  suffices h : ∀ (x y : X _⦋0⦌) (e : Edge x y),
      IsIso (Truncated.HomotopyCategory.homMk e.toTruncated) from h _ _ (Edge.mk' s)
  intro x y e
  obtain rfl : y = x := (subsingleton_of_isTerminal hX ⦋0⦌).elim _ _
  obtain rfl : e = Edge.id y := Edge.ext ((subsingleton_of_isTerminal hX ⦋1⦌).elim _ _)
  rw [Edge.toTruncated_id]
  erw [Truncated.HomotopyCategory.homMk_id]
  infer_instance

/-- `Fun(emptySSet, D)` is final. -/
noncomputable def isTerminalFun (D : SSet.{u}) : IsTerminal ((ihom emptySSet.{u}).obj D) :=
  IsTerminal.ofUniqueHom (fun W ↦ curry (fst emptySSet.{u} W ≫ Subcomplex.isInitialBot.to D))
    fun _ _ ↦ uncurry_injective (by ext n ⟨k, _⟩; exact (emptySSet_false k).elim)

/-- Every functor out of `emptySSet` is `n`-excisive. -/
theorem isNExcisive_emptySSet (n : ℕ) {D : SSet.{u}} (F : emptySSet.{u} ⟶ D) :
    IsNExcisive n F :=
  fun q _ ↦ (emptySSet_false (q.app (op ⦋0⦌) (nerveEquiv.symm ⟨∅⟩))).elim

/-- The excluded instance, the dropped assumption: `emptySSet` has no finite colimits (the empty
diagram has no colimit cocone). -/
theorem not_hasFiniteColimits_emptySSet : ¬ HasFiniteColimits emptySSet.{u} := by
  intro h
  obtain ⟨c, -⟩ := h emptySSet.{u} (𝟙 _)
  exact emptySSet_false (coconeApex c)

/-- The excluded instance, the other dropped assumption on `C`: `emptySSet` has no final
vertex. -/
theorem not_exists_isHomTerminal_emptySSet :
    ¬ ∃ x : emptySSet.{u} _⦋0⦌, IsHomTerminal emptySSet x :=
  fun ⟨x, _⟩ ↦ emptySSet_false x

/-- The dropped assumption on `D`, at `D = emptySSet`: it is not differentiable (it has no
finite limits: the empty diagram has no colimit cocone in `emptySSet.op`). -/
theorem not_isDifferentiable_emptySSet : ¬ IsDifferentiable emptySSet.{u} := by
  rintro ⟨-, h, -⟩
  obtain ⟨c, -⟩ := h emptySSet.{u} (Subcomplex.isInitialBot.to _)
  exact emptySSet_false (emptySSet.{u}.opObjEquiv (coconeApex c))

/-- The declaration at the excluded instance: every edge of `Fun(emptySSet, D)` is a jet
equivalence, though `emptySSet` has no finite colimits and no final vertex. -/
theorem isJetEquivalence_emptySSet (D : SSet.{u}) (α : ((ihom emptySSet.{u}).obj D) _⦋1⦌) :
    IsJetEquivalence α := by
  intro n
  let hE : IsTerminal ((ihom emptySSet.{u}).obj D) := isTerminalFun D
  have hs := subsingleton_of_isTerminal hE
  exact ⟨yonedaEquiv ((isTerminalCoconeSpace hE _).from Δ[0]),
    yonedaEquiv ((isTerminalCoconeSpace hE _).from Δ[0]), yonedaEquiv (hE.from Δ[2]),
    yonedaEquiv (hE.from Δ[2]),
    isReflection_of_isTerminal hE _ (fun _ ↦ isNExcisive_emptySSet _ _) _,
    isReflection_of_isTerminal hE _ (fun _ ↦ isNExcisive_emptySSet _ _) _,
    (hs ⦋1⦌).elim _ _, (hs ⦋1⦌).elim _ _, (hs ⦋1⦌).elim _ _, (hs ⦋1⦌).elim _ _,
    isEquivalenceEdge_of_isTerminal hE _⟩

/-- At `C = D = emptySSet` (neither has finite colimits, `C` has no final vertex, `D` is not
differentiable) every edge of `Fun(C, D)` is a jet equivalence. -/
theorem isJetEquivalence_emptySSet_emptySSet
    (α : ((ihom emptySSet.{u}).obj emptySSet.{u}) _⦋1⦌) : IsJetEquivalence α :=
  isJetEquivalence_emptySSet _ α

end SSet.ExcisivePresheafWidening.JetEquivalence
