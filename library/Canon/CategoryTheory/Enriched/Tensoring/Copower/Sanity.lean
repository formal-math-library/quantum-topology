import Canon.CategoryTheory.Enriched.Tensoring.Copower

universe u

namespace SSet.CopowerSanity

open CategoryTheory Simplicial Limits MonoidalCategory MonoidalClosed

/-- The value of `spaceTensor` is the apex of a colimit cocone of the constant diagram. -/
theorem isColimitCocone_spaceTensor : ∀ (K C : SSet.{u}) [K.KanComplex] [C.Quasicategory]
    (t : C _⦋0⦌) (h : ∃ c : (coconeSpace (SSet.const t : K.op ⟶ C)) _⦋0⦌, IsColimitCocone c),
    ∃ c : (coconeSpace (SSet.const t : K.op ⟶ C)) _⦋0⦌,
      IsColimitCocone c ∧ coconeApex c = spaceTensor K t h := by
  intro K C _ _ t h
  exact ⟨h.choose, h.choose_spec, rfl⟩

/-- A pullback of terminal simplicial sets over a terminal one is terminal. -/
noncomputable def isTerminalPullback {A B Z : SSet.{u}} (f : A ⟶ Z) (g : B ⟶ Z)
    (hA : IsTerminal A) (hB : IsTerminal B) (hZ : IsTerminal Z) : IsTerminal (pullback f g) :=
  IsTerminal.ofUniqueHom (fun W => pullback.lift (hA.from W) (hB.from W) (hZ.hom_ext _ _))
    (fun _ _ => pullback.hom_ext (hA.hom_ext _ _) (hB.hom_ext _ _))

/-- An exponential of a terminal simplicial set is terminal. -/
noncomputable def isTerminalIhom (K : SSet.{u}) {X : SSet.{u}} (hX : IsTerminal X) :
    IsTerminal ((ihom K).obj X) :=
  IsTerminal.isTerminalObj (ihom K) X hX

/-- A product of terminal simplicial sets is terminal. -/
noncomputable def isTerminalProd {X Y : SSet.{u}} (hX : IsTerminal X) (hY : IsTerminal Y) :
    IsTerminal (X ⊗ Y) :=
  IsTerminal.ofUniqueHom (fun W => CartesianMonoidalCategory.lift (hX.from W) (hY.from W))
    (fun _ _ => CartesianMonoidalCategory.hom_ext _ _ (hX.hom_ext _ _) (hY.hom_ext _ _))

/-- The mapping spaces of a terminal simplicial set are terminal. -/
noncomputable def isTerminalHomSpace {Q : SSet.{u}} (hQ : IsTerminal Q) (v w : Q _⦋0⦌) :
    IsTerminal (SSet.homSpace Q v w) :=
  isTerminalPullback _ _ (isTerminalIhom Δ[1] hQ) SSet.stdSimplex.isTerminalObj₀
    (isTerminalProd hQ hQ)

/-- Every vertex of a terminal simplicial set is initial. -/
theorem isHomInitial_of_isTerminal {Q : SSet.{u}} (hQ : IsTerminal Q) (v : Q _⦋0⦌) :
    SSet.IsHomInitial Q v := fun w => by
  have : IsIso (CartesianMonoidalCategory.toUnit (SSet.homSpace Q v w)) :=
    isIso_of_isTerminal (isTerminalHomSpace hQ v w)
      CartesianMonoidalCategory.isTerminalTensorUnit _
  exact fun _ _ _ _ => inferInstance

/-- The cocone space of a diagram in a terminal simplicial set is terminal. -/
noncomputable def isTerminalCoconeSpace {K X : SSet.{u}} (p : K ⟶ X) (hX : IsTerminal X) :
    IsTerminal (SSet.coconeSpace p) :=
  isTerminalPullback _ _ (isTerminalIhom K (isTerminalIhom Δ[1] hX)) hX
    (isTerminalProd (isTerminalIhom K (isTerminalIhom Δ[0] hX))
      (isTerminalIhom K (isTerminalIhom Δ[0] hX)))

/-- Every diagram in a terminal simplicial set has a colimit cocone. -/
theorem exists_isColimitCocone_of_isTerminal {K X : SSet.{u}} (p : K ⟶ X)
    (hX : IsTerminal X) : ∃ c : (SSet.coconeSpace p) _⦋0⦌, SSet.IsColimitCocone c :=
  ⟨SSet.yonedaEquiv ((isTerminalCoconeSpace p hX).from Δ[0]),
    isHomInitial_of_isTerminal (isTerminalCoconeSpace p hX) _⟩

open SSet.modelCategoryQuillen HomotopicalAlgebra in
/-- A terminal simplicial set is a Kan complex. -/
theorem kanComplex_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) : X.KanComplex := by
  have : IsIso (terminal.from X) := isIso_of_isTerminal hX terminalIsTerminal _
  infer_instance

/-- The point `Δ⁰` is a Kan complex and a quasi-category, the constant diagram at its vertex over
`Δ⁰ᵒᵖ` has a colimit cocone, and the tensor of the vertex by the point is the vertex. -/
theorem spaceTensor_stdSimplex_zero :
    ∃ (_ : (Δ[0] : SSet.{0}).KanComplex) (_ : (Δ[0] : SSet.{0}).Quasicategory)
      (h : ∃ c : (coconeSpace (SSet.const (stdSimplex.obj₀Equiv.symm 0 : Δ[0] _⦋0⦌) :
        (Δ[0] : SSet.{0}).op ⟶ Δ[0])) _⦋0⦌, IsColimitCocone c),
      spaceTensor Δ[0] (stdSimplex.obj₀Equiv.symm 0 : Δ[0] _⦋0⦌) h =
        stdSimplex.obj₀Equiv.symm 0 := by
  have hK : (Δ[0] : SSet.{0}).KanComplex := kanComplex_of_isTerminal stdSimplex.isTerminalObj₀
  refine ⟨hK, inferInstance,
    exists_isColimitCocone_of_isTerminal _ stdSimplex.isTerminalObj₀, ?_⟩
  exact stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)

end SSet.CopowerSanity
