import Canon.AlgebraicTopology.Quasicategory.Calculus.ExcisivePresheaf.Predifferential
import Canon.AlgebraicTopology.Quasicategory.Presentable.Basic

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite

namespace SSet.ExcisivePresheafWidening.Predifferential

/-- The simplicial set with no simplices, as the empty subcomplex of `Δ[0]`. -/
abbrev emptySSet : SSet.{u} := ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})

/-- `emptySSet` has no simplices. -/
theorem emptySSet_false {m : SimplexCategoryᵒᵖ} (x : (emptySSet.{u}).obj m) : False := by
  simpa using x.2

/-- The family `s ↦ emptySSet` over `S = ℕ`. -/
abbrev emptyFamily : ULift.{u} ℕ → SSet.{u} := fun _ ↦ emptySSet.{u}

/-- `∏ C_s` has no simplices. -/
theorem prod_false {m : SimplexCategoryᵒᵖ} (x : (∏ᶜ emptyFamily.{u}).obj m) : False :=
  emptySSet_false ((Pi.π emptyFamily.{u} ⟨0⟩).app _ x)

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

/-- `Fun(∏ C_s, D)` is final. -/
noncomputable def isTerminalFun (D : SSet.{u}) :
    IsTerminal ((ihom (∏ᶜ emptyFamily.{u})).obj D) :=
  IsTerminal.ofUniqueHom
    (fun W ↦ curry (fst (∏ᶜ emptyFamily.{u}) W ≫ Pi.π emptyFamily.{u} ⟨0⟩ ≫
      Subcomplex.isInitialBot.to D))
    fun _ _ ↦ uncurry_injective (by ext n ⟨k, _⟩; exact (prod_false k).elim)

/-- The excluded instance, the dropped assumption: the index set `S = ℕ` is not finite. -/
theorem not_finite_index : ¬ Finite (ULift.{u} ℕ) := by
  intro h
  have : Finite ℕ := Finite.of_equiv _ Equiv.ulift
  exact not_finite ℕ

/-- The excluded instance, another dropped assumption: the `C_s` have no finite colimits (the
empty diagram has no colimit cocone). -/
theorem not_hasFiniteColimits_emptySSet : ¬ HasFiniteColimits emptySSet.{u} := by
  intro h
  obtain ⟨c, -⟩ := h emptySSet.{u} (𝟙 _)
  exact emptySSet_false (coconeApex c)

/-- The declaration at the excluded instance: over `S = ℕ`, every `f : ∏ C_s ⟶ Sp(D)` with every
cocone `c` under every `F` is a predifferential. -/
theorem isPredifferential_infinite (D : SSet.{u}) (F : ((ihom (∏ᶜ emptyFamily.{u})).obj D) _⦋0⦌)
    (f : ∏ᶜ emptyFamily.{u} ⟶ (spectrumObjects D : SSet.{u}))
    (c : (coconeSpace (yonedaEquiv.symm F)) _⦋0⦌) : IsPredifferential emptyFamily.{u} f c :=
  ⟨(subsingleton_of_isTerminal (isTerminalFun D) ⦋0⦌).elim _ _,
    isReflection_of_isTerminal (isTerminalFun D) _
      (fun _ ↦ ⟨fun x _ ↦ (prod_false x).elim, fun _ x ↦ (prod_false x).elim⟩) _,
    fun x _ ↦ (prod_false x).elim, fun _ x ↦ (prod_false x).elim⟩

/-- The previous row is not vacuous: over `S = ℕ` every `F` has a predifferential. -/
theorem exists_isPredifferential_infinite (D : SSet.{u})
    (F : ((ihom (∏ᶜ emptyFamily.{u})).obj D) _⦋0⦌) :
    ∃ (f : ∏ᶜ emptyFamily.{u} ⟶ (spectrumObjects D : SSet.{u}))
      (c : (coconeSpace (yonedaEquiv.symm F)) _⦋0⦌), IsPredifferential emptyFamily.{u} f c :=
  ⟨Pi.π emptyFamily.{u} ⟨0⟩ ≫ Subcomplex.isInitialBot.to _,
    yonedaEquiv ((isTerminalCoconeSpace (isTerminalFun D) _).from Δ[0]),
    isPredifferential_infinite D F _ _⟩

end SSet.ExcisivePresheafWidening.Predifferential
