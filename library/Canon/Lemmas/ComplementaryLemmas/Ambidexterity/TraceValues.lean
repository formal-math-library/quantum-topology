import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.Trace
import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.AdjunctionPairing
import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.IntegralSum

/-!
# Values of trace forms

Let `q` be a Beck–Chevalley fibration with base-change data and `f : x ⟶ y` a weakly ambidextrous
edge of the base.  The trace form of `f` exhibits `f_! f^*` as its own dual exactly if `ν_f` is the
counit of an adjunction `f^* ⊣ f_!`.  If `f` is `0`-truncated, disjoint sections of `f` are
orthonormal for the trace form.

## Main definitions

* `ComplementaryLemmas.sectionPairing`: the pairing of two sections.
* `ComplementaryLemmas.traceAtSection`: the value of the trace at a basepoint at another one.

## Main results

* `ComplementaryLemmas.exists_adjunction_nu_iff`: the trace form and duality.
* `ComplementaryLemmas.sectionPairing_self`, `ComplementaryLemmas.sectionPairing_eq_zero`: values at sections.
* `ComplementaryLemmas.traceAtSection_self`, `ComplementaryLemmas.traceAtSection_eq_zero`: the same for the trace
  at a basepoint.
* `ComplementaryLemmas.unit_comp_traceAt`: the trace at a basepoint and the unit of `f_! ⊣ f^*`.
-/

universe u

open CategoryTheory Bicategory Simplicial SSet

namespace ComplementaryLemmas

/-- The 2-morphisms of the homotopy 2-category of quasicategories. -/
local instance homCategoryQCatTraceValues (a b : QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

variable {C X : SSet.{u}} {q : C ⟶ X} [InnerFibration q] (D : BaseChangeData q) {x y : X _⦋0⦌}
  {f : SSet.Edge x y}

/-- `ν_f` is the counit of an adjunction `f^* ⊣ f_!` exactly if the trace form of `f` exhibits
`f_! f^*` as its own dual. -/
theorem exists_adjunction_nu_iff (hf : D.IsWeaklyAmbidextrous f) :
    (∃ A : Bicategory.Adjunction (D.adj f).pull (D.adj f).push, A.counit = D.nu f hf) ↔
      ∃ E : Bicategory.Adjunction (D.relTensor f) (D.relTensor f), E.counit = D.traceForm f hf := by
  constructor
  · rintro ⟨A, hA⟩
    exact ⟨A.comp (D.adj f).adj, (comp_counit_eq_pairing (D.adj f).adj A).trans
      (congrArg (adjunctionPairing (D.adj f).adj) hA)⟩
  · rintro ⟨E, hE⟩
    exact exists_adjunction_of_pairing (D.adj f).adj E hE

/-- The component `id ≅ [*] ⟶ [X/Y]` of a section. -/
theorem section_component {i : SSet.Edge y x} (σ : SSet.Edge.CompStruct i f (.id y)) :
    (D.relTensorIdIso y).inv ≫ D.relTensorMap σ = (sectionIso D σ).inv ≫
      (D.adj f).pull ◁ summandIncl (D.adj f).adj (sectionIso D σ) :=
  section_eq_summandIncl (D.adj f).adj (D.adj i).adj (D.adj (.id y)).adj (D.comp σ) (D.pullId y)

/-- The counit `[X/Y] ⟶ id` is the identity at every section. -/
theorem evalAt_counit {i : SSet.Edge y x} (σ : SSet.Edge.CompStruct i f (.id y)) :
    D.evalAt (D.adj f).adj.counit σ = 𝟙 _ := by
  refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_
  exact section_comp_counit (D.adj f).adj (D.adj i).adj (D.adj (.id y)).adj (D.comp σ) (D.pullId y)

/-- The pairing `⟨i, j⟩ : c ≅ [*] [*] c ⟶ [X/Y] [X/Y] c ⟶ c` of two sections of `f` under the trace
form of `f`, at an object `c` of `C_y`. -/
noncomputable def sectionPairing (hf : D.IsWeaklyAmbidextrous f) {i j : SSet.Edge y x}
    (σ : SSet.Edge.CompStruct i f (.id y)) (τ : SSet.Edge.CompStruct j f (.id y)) {T : QCat.{u}}
    (c : T ⟶ fiberQCat q y) : c ⟶ c :=
  (ρ_ c).inv ≫ c ◁ ((λ_ _).inv ≫ ((D.relTensorIdIso y).inv ≫ D.relTensorMap σ) ▷ 𝟙 _ ≫
    _ ◁ ((D.relTensorIdIso y).inv ≫ D.relTensorMap τ) ≫ D.traceForm f hf) ≫ (ρ_ c).hom

/-- **A section of a `0`-truncated `f` has length one for the trace form.** -/
theorem sectionPairing_self [Quasicategory X] (hf : D.IsWeaklyAmbidextrous f)
    (h₀ : Nonempty (D.kernelPair (D.kernelPair f).diag).diag.InvStruct) {i : SSet.Edge y x}
    (σ : SSet.Edge.CompStruct i f (.id y)) {T : QCat.{u}} (c : T ⟶ fiberQCat q y) :
    sectionPairing D hf σ σ c = 𝟙 c := by
  rw [sectionPairing, section_component]
  exact pairing_component_self (D.adj f).adj (unit_comp_nu D f h₀ hf) (sectionIso D σ) c

/-- **Disjoint sections are orthogonal for the trace form.** -/
theorem sectionPairing_eq_zero (hf : D.IsWeaklyAmbidextrous f) {i j : SSet.Edge y x}
    (σ : SSet.Edge.CompStruct i f (.id y)) (τ : SSet.Edge.CompStruct j f (.id y)) {o : X _⦋0⦌}
    {a b : SSet.Edge o y} {h : SSet.Edge o x} {τ₁ : SSet.Edge.CompStruct b j h}
    {τ₂ : SSet.Edge.CompStruct a i h} (hp : IsPullbackSquare τ₁ τ₂) {T : QCat.{u}}
    [Preadditive (T ⟶ fiberQCat q y)] (ho : ∀ e e' : T ⟶ fiberQCat q o, Subsingleton (e ⟶ e'))
    (c : T ⟶ fiberQCat q y) : sectionPairing D hf σ τ c = 0 := by
  let : @Preadditive (@Quiver.Hom QCat.{u} Bicategory.toCategoryStruct.toQuiver T (fiberQCat q y))
    (Bicategory.homCategory T (fiberQCat q y)) := ‹Preadditive (T ⟶ fiberQCat q y)›
  rw [sectionPairing, section_component, section_component]
  exact pairing_components_eq_zero (D.adj f).adj (D.nu f hf) (D.adj i).adj (sectionIso D σ)
    (sectionIso D τ) (isZero_of_disjoint D hp ho _)

section Basepoint

variable {D : BaseChange q} {e e' : SSet.Edge y x}

/-- The trace at `e` followed by `id ≅ [*] ⟶ [X]` is the unit of `f_! ⊣ f^*` followed by the trace
at `e`. -/
theorem unit_comp_traceAt (τ : SSet.Edge.CompStruct e f (.id y)) (he : D.IsAmbidextrous e) :
    (D.adj f).pull ◁ ((λ_ _).inv ≫ (D.adj f).adj.unit ▷ (D.adj f).push ≫ (α_ _ _ _).hom) ≫
      (α_ _ _ _).inv ≫ ((D.adj f).pull ≫ (D.adj f).push) ◁ D.traceAt τ he ≫ (ρ_ _).hom =
    D.traceAt τ he ≫ (D.relTensorIdIso y).inv ≫ D.relTensorMap τ :=
  unit_comp_section (D.adj f).adj (D.mu e he) (D.relTensorCompIso τ) (D.relTensorIdIso y)
    ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).symm.trans (evalAt_counit D.toBaseChangeData τ))

/-- The value `c ≅ [*] c ⟶ [X] c ⟶ c` of the trace at the basepoint `e` at another basepoint `e'`,
at an object `c` of `C_y`. -/
noncomputable def traceAtSection (τ : SSet.Edge.CompStruct e f (.id y)) (he : D.IsAmbidextrous e)
    (τ' : SSet.Edge.CompStruct e' f (.id y)) {T : QCat.{u}} (c : T ⟶ fiberQCat q y) : c ⟶ c :=
  (ρ_ c).inv ≫ c ◁ D.evalAt (D.traceAt τ he) τ' ≫ (ρ_ c).hom

/-- **The trace at a monomorphism `e` is the identity at `e`.** -/
theorem traceAtSection_self (τ : SSet.Edge.CompStruct e f (.id y)) (he : D.IsAmbidextrous e)
    (h₀ : Nonempty (D.kernelPair e).diag.InvStruct) {T : QCat.{u}} (c : T ⟶ fiberQCat q y) :
    traceAtSection τ he τ c = 𝟙 c := by
  have := D.quasicategory
  exact section_comp_inverse (counit_comp_unitAux D.toBaseChangeData _ e h₀
    (Option.some_get _).symm) (D.relTensorCompIso τ) (D.relTensorIdIso y) c

/-- **The trace at `e` is zero at the basepoints disjoint from `e`.** -/
theorem traceAtSection_eq_zero (τ : SSet.Edge.CompStruct e f (.id y)) (he : D.IsAmbidextrous e)
    (τ' : SSet.Edge.CompStruct e' f (.id y)) {o : X _⦋0⦌} {a b : SSet.Edge o y} {h : SSet.Edge o x}
    {τ₁ : SSet.Edge.CompStruct b e h} {τ₂ : SSet.Edge.CompStruct a e' h}
    (hp : IsPullbackSquare τ₁ τ₂) {T : QCat.{u}} [Preadditive (T ⟶ fiberQCat q y)]
    (ho : ∀ w w' : T ⟶ fiberQCat q o, Subsingleton (w ⟶ w')) (c : T ⟶ fiberQCat q y) :
    traceAtSection τ he τ' c = 0 := by
  let : @Preadditive (@Quiver.Hom QCat.{u} Bicategory.toCategoryStruct.toQuiver T (fiberQCat q y))
    (Bicategory.homCategory T (fiberQCat q y)) := ‹Preadditive (T ⟶ fiberQCat q y)›
  have k : D.evalAt (D.traceAt τ he) τ' = ((D.relTensorIdIso y).inv ≫ D.relTensorMap τ') ≫
    D.traceAt τ he := (Category.assoc _ _ _).symm
  rw [traceAtSection, k, section_component]
  exact component_comp_eq_zero (D.adj f).adj (D.comp τ) (D.pullId y) (D.mu e he) (D.pushComp τ) _
    (D.adj e').adj (sectionIso _ τ') (isZero_of_disjoint D.toBaseChangeData hp ho _)

end Basepoint

end ComplementaryLemmas
