import Canon.InfinityCat.CommutativeModule
import Canon.LanglandsStatement.HeckeActionOperad.ModuleObject
import Canon.Lemmas.Checks.HeckeAction.Labels
import Canon.Lemmas.Checks.HeckeAction.Section

/-!
# Hecke actions on sets

Sets on which no colour acts are a Hecke action only if an element over a tuple is a tuple of
scalars and an element over the module.

## Main result

* `LanglandsStatement.ConstantAction.exists_scalars`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

noncomputable section

namespace LanglandsStatement.ConstantAction

open HeckeActionOperad

/-- The points of an infinity-category up to equivalence. -/
def pointClasses (Y : SSet.{u}) [Quasicategory Y] : Setoid (Δ[0] ⟶ Y) where
  r := AreNaturallyEquivalent
  iseqv := ⟨areNaturallyEquivalent_refl, AreNaturallyEquivalent.symm, AreNaturallyEquivalent.trans⟩

/-- A tuple of objects of a symmetric monoidal infinity-category is known by its members. -/
theorem exists_members {C : SSet.{u}} {qC : C ⟶ NFin.{u}} (hC : IsSymmetricMonoidal qC)
    [Quasicategory (fibre qC (NFin.pt 1) : SSet.{u})] {k : ℕ} {v : NFin.{u} _⦋0⦌}
    (hv : v = NFin.pt k) :
    ∃ e : (Δ[0] ⟶ fibre qC v) → Fin k → Quotient (pointClasses (fibre qC (NFin.pt 1) : SSet.{u})),
      (∀ a b, e a = e b ↔ AreNaturallyEquivalent a b) ∧ Function.Surjective e := by
  subst hv
  obtain ⟨G, hG, -, -, r, -, h₂⟩ := hC.segal k
  refine ⟨fun a i => ⟦a ≫ G i⟧, fun a b => ⟨fun h => ?_, fun h => ?_⟩, fun σ => ?_⟩
  · exact hC.areNaturallyEquivalent_of_rho hG fun i => Quotient.exact (congrFun h i)
  · exact funext fun i => Quotient.sound (h.comp_right (G i))
  · refine ⟨Pi.lift (fun i => (σ i).out) ≫ r, funext fun i => ?_⟩
    have := (h₂.comp_left (Pi.lift fun i => (σ i).out)).comp_right (Pi.π _ i)
    exact Eq.trans (Quotient.sound (by simpa using this : AreNaturallyEquivalent _ _))
      (Quotient.out_eq (σ i))

/-- Points with equivalent components in a product are equivalent. -/
theorem areNaturallyEquivalent_of_comp {X P C M W : SSet.{u}} [Quasicategory X] {a : X ⟶ P}
    {b : X ⟶ C} {F : X ⟶ M} (hE : IsEquivalence (lift a (lift b F))) {x x' : W ⟶ X}
    (ha : AreNaturallyEquivalent (x ≫ a) (x' ≫ a)) (hb : AreNaturallyEquivalent (x ≫ b) (x' ≫ b))
    (hF : AreNaturallyEquivalent (x ≫ F) (x' ≫ F)) : AreNaturallyEquivalent x x' := by
  obtain ⟨-, -, r, h, -⟩ := hE
  have hL : AreNaturallyEquivalent (x ≫ lift a (lift b F)) (x' ≫ lift a (lift b F)) := by
    simpa using ha.prod_lift (hb.prod_lift hF)
  have key : ∀ x : W ⟶ X, AreNaturallyEquivalent x ((x ≫ lift a (lift b F)) ≫ r) := fun x => by
    have := h.comp_left x
    rwa [Category.comp_id, ← Category.assoc] at this
  exact (key x).trans ((hL.comp_right r).trans (key x').symm)

/-- There is a point with given components in a product. -/
theorem exists_comp {X P C M W : SSet.{u}} {a : X ⟶ P} {b : X ⟶ C} {F : X ⟶ M}
    (hE : IsEquivalence (lift a (lift b F))) (p : W ⟶ P) (t : W ⟶ C) (y : W ⟶ M) :
    ∃ x : W ⟶ X, AreNaturallyEquivalent (x ≫ b) t ∧ AreNaturallyEquivalent (x ≫ F) y := by
  obtain ⟨-, -, r, -, h⟩ := hE
  let w : W ⟶ P ⊗ C ⊗ M := lift p (lift t y)
  exact ⟨w ≫ r, by simpa [w] using (h.comp_left w).comp_right (snd P (C ⊗ M) ≫ fst C M),
    by simpa [w] using (h.comp_left w).comp_right (snd P (C ⊗ M) ≫ snd C M)⟩

/-- An element over a tuple is a tuple of scalars and an element over the module. -/
theorem exists_scalars (E : HeckeActionOperad.{u} ⥤ Type u) {C : SSet.{u}} {qC : C ⟶ NFin.{u}}
    (hC : IsSymmetricMonoidal qC) [Quasicategory (fibre qC (NFin.pt 1) : SSet.{u})]
    {sc : nerve E.Elements ⟶ C}
    (h : sc ≫ qC = nerveMap (CategoryOfElements.π E) ≫ nerveMap scalarPart)
    {X : HeckeActionOperad.{u}} {n : ℕ} (f : X ⟶ moduleObject n) {P : SSet.{u}} (p : P _⦋0⦌)
    (hP : ∀ {W : SSet.{u}} (f g : W ⟶ P), f = g)
    {a : (fibre (nerveMap (CategoryOfElements.π E)) (nerveEquiv.symm X) : SSet.{u}) ⟶ P}
    {F : (fibre (nerveMap (CategoryOfElements.π E)) (nerveEquiv.symm X) : SSet.{u}) ⟶
      fibre (nerveMap (CategoryOfElements.π E)) (nerveEquiv.symm (moduleObject n))}
    (hF : IsAssociatedFunctor (nerveMap (CategoryOfElements.π E)) (nerve.edgeMk f) F)
    (hE : IsEquivalence (lift a (lift (fibreMapOver (nerveMap scalarPart) sc h _) F))) :
    ∃ e : E.obj X → Fin X.scalars.card →
        Quotient (pointClasses (fibre qC (NFin.pt 1) : SSet.{u})),
      Function.Bijective fun x => (e x, E.map f x) := by
  obtain ⟨m, hm, hm'⟩ := exists_members hC
    (v := (nerveMap scalarPart).app _ (nerveEquiv.symm X)) (k := X.scalars.card)
    (ComposableArrows.ext₀ rfl)
  let S := fibreMapOver (nerveMap scalarPart) sc h (nerveEquiv.symm X)
  let pt {Y : HeckeActionOperad.{u}} (y : E.obj Y) :
      Δ[0] ⟶ fibre (nerveMap (CategoryOfElements.π E)) (nerveEquiv.symm Y) :=
    SSet.yonedaEquiv.symm ((fibreElementsEquiv E Y (op ⦋0⦌)).symm y)
  have hpt : ∀ {Y : HeckeActionOperad.{u}} (z : Δ[0] ⟶ fibre (nerveMap (CategoryOfElements.π E))
      (nerveEquiv.symm Y)), ∃ y, z = pt y := fun {Y} z =>
    ⟨fibreElementsEquiv E Y (op ⦋0⦌) (SSet.yonedaEquiv z),
      SSet.yonedaEquiv.eq_symm_apply.2 (Equiv.symm_apply_apply _ _).symm⟩
  have eq : ∀ {Y : HeckeActionOperad.{u}} {y y' : E.obj Y}, AreNaturallyEquivalent (pt y) (pt y') →
      y = y' := fun {Y y y'} H =>
    (fibreElementsEquiv E Y (op ⦋0⦌)).symm.injective (SSet.yonedaEquiv.symm.injective
      (SSet.yonedaEquiv.injective (H.app_eq (δ_one_eq_δ_zero_fibre_nerveMap_π E Y) _)))
  have val : ∀ x : E.obj X, pt x ≫ F = pt (E.map f x) := fun x => by
    rw [hF.eq_fibreElementsMap E]
    exact (SSet.yonedaEquiv_symm_comp _ _).trans
      (congrArg SSet.yonedaEquiv.symm (fibreElementsMap_app_symm E f (op ⦋0⦌) x))
  have := (isCoCartesianFibration_nerveMap_π E).1
  have := quasicategory_fibre (nerveMap (CategoryOfElements.π E)) (nerveEquiv.symm X)
  have := quasicategory_fibre (nerveMap (CategoryOfElements.π E)) (nerveEquiv.symm (moduleObject n))
  refine ⟨fun x => m (pt x ≫ S), fun x x' hx => eq ?_, fun ⟨σ, y⟩ => ?_⟩
  · obtain ⟨hS, hf⟩ := Prod.mk.inj hx
    exact areNaturallyEquivalent_of_comp hE (hP (pt x ≫ a) _ ▸ areNaturallyEquivalent_refl _)
      ((hm _ _).1 hS) (by rw [val, val, hf]; exact areNaturallyEquivalent_refl _)
  · obtain ⟨t, rfl⟩ := hm' σ
    obtain ⟨z, hS, hF'⟩ := exists_comp hE (const p) t (pt y)
    obtain ⟨x, rfl⟩ := hpt z
    exact ⟨x, Prod.ext ((hm _ _).2 hS) (eq (val x ▸ hF'))⟩

/-- The scalars are forgotten. -/
def forgetScalars (n : ℕ) : (⟨⟨FinPtd.of 0, Fin.elim0⟩, MarkedFin.of n, 0⟩ :
    HeckeActionOperad.{u}) ⟶ moduleObject 0 where
  points := 𝟙 (⟨FinPtd.of 0, Fin.elim0⟩ : FactorisationOperad.{u})
  scalars := fun _ => MarkedPos.base
  act := fun a : Fin 0 => Fin.elim0 a
  index_of_act := fun a : Fin 0 => Fin.elim0 a
  cluster_of_act := fun a : Fin 0 => Fin.elim0 a
  label := id
  before _ _ := False
  acting_of_before _ _ h := h.elim
  before_irrefl _ h := h
  before_trans _ _ _ h := h.elim
  before_total := fun a : Fin 0 => Fin.elim0 a

end LanglandsStatement.ConstantAction

end
