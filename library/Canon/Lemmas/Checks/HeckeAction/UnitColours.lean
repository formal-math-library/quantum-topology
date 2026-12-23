import Canon.LanglandsStatement.LanglandsFunctor
import Canon.Lemmas.Checks.HeckeAction.ConstantFamily
import Canon.Lemmas.Checks.HeckeAction.UnitsAct

/-!
# The units of a module as colours

In the family of a module over the operad of Hecke actions, the units of the monoidal
infinity-category act by pullback along the projection.

## Main definitions

* `LanglandsStatement.ConstantAction.IsUnitColour q`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

noncomputable section

namespace LanglandsStatement.ConstantAction

open HeckeActionOperad

variable {V M : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} {s : M ⟶ NMarked.{u + 1} Unit} {r : M ⟶ V}

/-- The colours given by units: one colour with `n + 1` labels and a unit object. -/
def IsUnitColour (q : V ⟶ NFin.{u + 1}) (n : ℕ) (v : (colours q) _⦋0⦌) : Prop :=
  (coloursBase q).app _ v = nerveEquiv.symm (heckeObject.{u + 1} n).points ∧
    IsUnitVertex q ((pullback.fst q colourPositions).app _ v)

/-- An associated functor transports the objects of a diagram. -/
theorem isTransportAlong_of_isAssociatedFunctor {A D : SSet.{u + 1}}
    {p : A ⟶ nerve HeckeActionOperad.{u + 1}} (hp : IsCoCartesianFibration p)
    {a b : (nerve HeckeActionOperad.{u + 1}) _⦋0⦌} {f : Edge a b} (i : D ⟶ fibre p a)
    {F : (fibre p a : SSet.{u + 1}) ⟶ fibre p b} (hF : IsAssociatedFunctor p f F) :
    IsTransportAlong p (i ≫ (fibre p a).ι) f.edge (i ≫ F) := by
  obtain ⟨h, ⟨h₁, h₂⟩, h₃, h₄⟩ := hF
  refine ⟨i ▷ Δ[1] ≫ h, ?_, fun x => ?_, ?_, ?_⟩
  · rw [Category.assoc, h₁, whiskerRight_snd_assoc]
  · rw [lift_whiskerRight_assoc, const_comp]
    exact (isCoCartesianEdge_iff_isLocallyCoCartesianEdge hp _).1 (h₂ _)
  · rw [ι₀_comp_assoc, h₃]
  · rw [ι₁_comp_assoc, h₄, Category.assoc]

/-- The colours of a diagram of objects are read in the module. -/
theorem comp_toColours (h : r ≫ q = s ≫ NMarked.collapse) {D : SSet.{u + 1}}
    {P : (objects s).Subcomplex} {N : M.Subcomplex} (i : D ⟶ P)
    (e : (P : SSet.{u + 1}) ⟶ N) (he : e ≫ N.ι = P.ι ≫ pullback.fst s actingPositions) :
    (i ≫ e) ≫ N.ι ≫ r = (i ≫ P.ι ≫ toColours h) ≫ pullback.fst q colourPositions := by
  rw [Category.assoc, reassoc_of% he, Category.assoc, Category.assoc, toColours, pullback.lift_fst]

/-- **Units act by pullback along the projection.** -/
theorem isUnitalAt_isUnitColour (H : IsCommutativeModule q s r) :
    IsUnitalAt (objectsBase s) (toColours H.comp_eq) (IsUnitColour q) := by
  rintro n v ⟨hv, hu⟩
  have hs := H.isCoCartesianFibration
  have sq := IsPullback.of_hasPullback s actingPositions.{u}
  have hp := isCoCartesianFibration_objects hs
  let act : MarkedFin.of.{u + 1} (ι := Unit) 1 ⟶ MarkedFin.of 0 := fun _ => MarkedPos.marked ()
  obtain ⟨A, hA⟩ : ∃ A : (fibre s (NMarked.pt 1) : SSet.{u + 1}) ⟶ fibre s (NMarked.pt 0),
    IsAssociatedFunctor s (nerve.edgeMk act) A :=
    IsAssociatedFunctor.exists_of_isCoCartesianFibration hs _
  obtain ⟨B, hB⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hs
    (NMarked.forgetEdge.{u + 1} Unit 1)
  obtain ⟨e, e', he, he', hA'⟩ := exists_isAssociatedFunctor_of_isPullback_named sq
    (nerve.edgeMk (heckeMap.{u + 1} n)) (nerve.edgeMk act) (ComposableArrows.ext₀ rfl)
    (ComposableArrows.ext₀ rfl) (nerveMap_app_mk₁ _ _) hA
  obtain ⟨e₁, e₁', he₁, he₁', hB'⟩ := exists_isAssociatedFunctor_of_isPullback_named sq
    (nerve.edgeMk (projectionMap.{u + 1} n)) (NMarked.forgetEdge Unit 1) (ComposableArrows.ext₀ rfl)
    (ComposableArrows.ext₀ rfl) (nerveMap_app_mk₁ _ _) hB
  obtain rfl : e = e₁ := Iso.ext ((cancel_mono (fibre s _).ι).1 (he.trans he₁.symm))
  obtain rfl : e' = e₁' := Iso.ext ((cancel_mono (fibre s _).ι).1 (he'.trans he₁'.symm))
  let D := fibre ((fibre (objectsBase s)
    (nerveEquiv.symm (heckeObject.{u + 1} n))).ι ≫ toColours H.comp_eq) v
  refine ⟨D.ι ≫ e.hom ≫ A ≫ e'.inv, D.ι ≫ e.hom ≫ B ≫ e'.inv,
    isTransportAlong_of_isAssociatedFunctor hp D.ι hA',
    isTransportAlong_of_isAssociatedFunctor hp D.ι hB', ?_⟩
  have hmem : (pullback.fst q colourPositions).app _ v ∈ (underlying q).obj (op ⦋0⦌) :=
    (vertex_mem_fibre_iff _ _ _).2 ((ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.condition (f := q) (g := colourPositions.{u})) (op ⦋0⦌)) v).trans
        ((congrArg (colourPositions.app _) hv).trans (ComposableArrows.ext₀ rfl)))
  have hi : (D.ι ≫ e.hom) ≫ fibreMapOver NMarked.collapse r H.comp_eq (NMarked.pt 1) =
      SSet.const (⟨_, hmem⟩ : (underlying q : SSet.{u + 1}) _⦋0⦌) := by
    refine (cancel_mono (fibre q (NFin.pt 1)).ι).1 ?_
    refine (Category.assoc _ _ _).trans ((congrArg ((D.ι ≫ e.hom) ≫ ·)
      (fibreMapOver_ι _ _ _ _)).trans ?_)
    refine (comp_toColours H.comp_eq D.ι e.hom he).trans
      ((congrArg (· ≫ pullback.fst q colourPositions) (fibre_ι_comp _ v)).trans ?_)
    exact (SSet.const_comp _ _).trans (SSet.const_comp
      (⟨_, hmem⟩ : (underlying q : SSet.{u + 1}) _⦋0⦌) (underlying q).ι).symm
  have key := (H.areNaturallyEquivalent_act_unit (D.ι ≫ e.hom) hu hi hA hB).comp_right e'.inv
  have h₂ : ∀ C : (fibre s (NMarked.pt 1) : SSet.{u + 1}) ⟶ fibre s (NMarked.pt 0),
      ((D.ι ≫ e.hom) ≫ C) ≫ e'.inv = D.ι ≫ e.hom ≫ C ≫ e'.inv := fun C =>
    (Category.assoc _ _ _).trans (Category.assoc _ _ _)
  exact h₂ A ▸ h₂ B ▸ key

/-- The map out of a simplicial set without simplices. -/
def ofIsEmpty {K X : SSet.{u}} (h : ∀ Δ, IsEmpty (K.obj Δ)) : K ⟶ X where
  app Δ := ↾fun x => (h Δ).elim x
  naturality Δ _ _ := by
    ext x
    exact (h Δ).elim x

/-- Colours with the wrong number of labels act by pullback, as there are no objects with them. -/
theorem isUnitalAt_of_forall_ne {A R : SSet.{u + 1}} {q : A ⟶ nerve HeckeActionOperad.{u + 1}}
    {qR : R ⟶ nerve FactorisationOperad.{u + 1}} {c : A ⟶ R}
    (h : c ≫ qR = q ≫ nerveMap algebraPart) {U : ℕ → R _⦋0⦌ → Prop}
    (hU : ∀ (n : ℕ) (v : R _⦋0⦌), U n v →
      qR.app _ v ≠ nerveEquiv.symm (heckeObject.{u + 1} n).points) : IsUnitalAt q c U := by
  intro n v hv
  let D : SSet.{u + 1} :=
    fibre ((fibre q (ComposableArrows.mk₀ (heckeObject.{u + 1} n))).ι ≫ c) v
  have key : ∀ Δ, IsEmpty (D.obj Δ) := fun Δ => ⟨fun y => by
    let x := D.map (SimplexCategory.const ⦋0⦌ Δ.unop 0).op y
    refine hU n v hv ?_
    have h₁ : c.app _ x.1.1 = v := (vertex_mem_fibre_iff _ _ _).1 x.2
    have h₂ : q.app _ x.1.1 = ComposableArrows.mk₀ (heckeObject n) :=
      (vertex_mem_fibre_iff _ _ _).1 x.1.2
    rw [← h₁]
    exact (congrArg (fun φ => φ.app (op ⦋0⦌) x.1.1) h).trans
      ((congrArg ((nerveMap algebraPart).app (op ⦋0⦌)) h₂).trans (ComposableArrows.ext₀ rfl))⟩
  have key' : ∀ Δ, IsEmpty ((D ⊗ Δ[1]).obj Δ) := fun Δ => ⟨fun y => (key Δ).elim y.1⟩
  let F : D ⟶ fibre q (ComposableArrows.mk₀ (moduleObject (n + 1))) := ofIsEmpty key
  have hF : ∀ f, IsTransportAlong q ((fibre ((fibre q
      (ComposableArrows.mk₀ (heckeObject.{u + 1} n))).ι ≫ c) v).ι ≫
        (fibre q (ComposableArrows.mk₀ (heckeObject n))).ι) f F :=
    fun f => ⟨ofIsEmpty key', hom_ext_of_forall_isEmpty key' _ _, fun x => (key _).elim x,
      hom_ext_of_forall_isEmpty key _ _, hom_ext_of_forall_isEmpty key _ _⟩
  exact ⟨F, F, hF _, hF _, areNaturallyEquivalent_refl _⟩

end LanglandsStatement.ConstantAction

end
