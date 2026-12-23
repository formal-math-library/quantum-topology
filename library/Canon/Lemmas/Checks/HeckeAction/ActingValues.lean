import Canon.LanglandsStatement.HeckeActionOperad.HeckeMap
import Canon.Lemmas.InfinityCat.CommutativeModuleRestriction
import Canon.Lemmas.InfinityCat.OrderedMonoidModule
import Canon.Lemmas.InfinityCat.TransportCalculus
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues

/-!
# Operations that act

What acts on a module cannot be read off from its value, so tuples decompose only along operations
in which nothing acts.

## Main definitions

* `LanglandsStatement.ConstantAction.actScalar` and `LanglandsStatement.ConstantAction.actColour`

## Main results

* `LanglandsStatement.ConstantAction.not_isEquivalence_lift_of_acting`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

noncomputable section

namespace LanglandsStatement.ConstantAction

open HeckeActionOperad OrderedMonoidModule

/-- One scalar acts on the module without labels. -/
def actScalar : (⟨⟨FinPtd.of 0, Fin.elim0⟩, MarkedFin.of 1, 0⟩ : HeckeActionOperad.{u}) ⟶
    moduleObject 0 where
  points := 𝟙 (⟨FinPtd.of 0, Fin.elim0⟩ : FactorisationOperad.{u})
  scalars := fun _ => MarkedPos.marked ()
  act := fun a : Fin 0 => Fin.elim0 a
  index_of_act := fun a : Fin 0 => Fin.elim0 a
  cluster_of_act := fun a : Fin 0 => Fin.elim0 a
  label := id
  before _ _ := False
  acting_of_before _ _ h := h.elim
  before_irrefl _ h := h
  before_trans _ _ _ h := h.elim
  before_total := fun a : Fin 0 => Fin.elim0 a

/-- One colour acts on the module with one label, at this label. -/
def actColour : (⟨(heckeObject 0).points, MarkedFin.of 0, 1⟩ : HeckeActionOperad.{u}) ⟶
    moduleObject 1 where
  points := forgetColour 0
  scalars := fun i => Fin.elim0 i
  act _ := some fun i => i
  index_of_act _ _ := rfl
  cluster_of_act _ _ _ _ := trivial
  label := id
  before _ _ := False
  acting_of_before _ _ h := h.elim
  before_irrefl _ h := h
  before_trans _ _ _ h := h.elim
  before_total a a' _ _ h := absurd (Subsingleton.elim (α := Fin 1) a a') h

/-- The operation in which one point acts on the marked one. -/
abbrev actPoint : MarkedFin.of.{u} (ι := Unit) 1 ⟶ MarkedFin.of 0 :=
  fun _ => MarkedPos.marked ()

/-- A point that goes to the marked one acts by multiplication. -/
theorem map_actPoint (G : Type u) [CommMonoid G] [PartialOrder G] [MulLeftMono G] (a : Fin 2 → G) :
    (actionFunctor G).map actPoint a = fun _ : Fin 1 => a 0 * a 1 := by
  funext k
  obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  have h : ∀ i : Fin (1 + 1), MarkedPos.keepMap (fun _ : Fin 1 => (MarkedPos.marked () :
      MarkedPos Unit 0)) i = some (0 : Fin 1) := fun i => by
    induction i using Fin.lastCases with
    | last => exact Fin.lastCases_last (motive := fun _ => Option (Fin 1))
    | cast i => exact Fin.lastCases_castSucc (motive := fun _ => Option (Fin 1)) i
  change ∏ i : Fin 2 with MarkedPos.keepMap (fun _ : Fin 1 => (MarkedPos.marked () :
    MarkedPos Unit 0)) i = some (0 : Fin 1), a i = _
  rw [Finset.filter_true_of_mem fun i _ => h i]
  exact Fin.prod_univ_two _

/-- An equivalence to a product over one factor: if a point is the only one with its value, all
points with one value are equivalent. -/
theorem areNaturallyEquivalent_of_isEquivalence_lift {X P C M W : SSet.{u}} [Quasicategory X]
    (_ : Quasicategory P) (_ : Quasicategory C) {a : X ⟶ P} {b : X ⟶ C} {F : X ⟶ M}
    (hE : IsEquivalence (lift a (lift b F))) {x x' y : W ⟶ X}
    (hF : AreNaturallyEquivalent (x ≫ F) (x' ≫ F))
    (hy : ∀ z : W ⟶ X, AreNaturallyEquivalent (z ≫ F) (y ≫ F) → AreNaturallyEquivalent z y) :
    AreNaturallyEquivalent x x' := by
  obtain ⟨-, -, r, h₁, h₂⟩ := hE
  have key : ∀ x : W ⟶ X, AreNaturallyEquivalent (x ≫ a) (y ≫ a) ∧
      AreNaturallyEquivalent (x ≫ b) (y ≫ b) := fun x => by
    let t : W ⟶ P ⊗ C ⊗ M := lift (x ≫ a) (lift (x ≫ b) (y ≫ F))
    have hM : AreNaturallyEquivalent ((t ≫ r) ≫ F) (y ≫ F) := by
      simpa [t] using (h₂.comp_left t).comp_right (snd P (C ⊗ M) ≫ snd C M)
    have hC : AreNaturallyEquivalent ((t ≫ r) ≫ b) (x ≫ b) := by
      simpa [t] using (h₂.comp_left t).comp_right (snd P (C ⊗ M) ≫ fst C M)
    have hP : AreNaturallyEquivalent ((t ≫ r) ≫ a) (x ≫ a) := by
      simpa [t] using (h₂.comp_left t).comp_right (fst P (C ⊗ M))
    exact ⟨hP.symm.trans ((hy _ hM).comp_right a), hC.symm.trans ((hy _ hM).comp_right b)⟩
  have hE : AreNaturallyEquivalent (x ≫ lift a (lift b F)) (x' ≫ lift a (lift b F)) := by
    simpa using ((key x).1.trans (key x').1.symm).prod_lift
      (((key x).2.trans (key x').2.symm).prod_lift hF)
  have h : ∀ x : W ⟶ X, AreNaturallyEquivalent x (x ≫ lift a (lift b F) ≫ r) := fun x => by
    simpa using h₁.comp_left x
  have h' := hE.comp_right r
  rw [Category.assoc, Category.assoc] at h'
  exact (h x).trans (h'.trans (h x').symm)

variable [MulLeftMono PUnit.{u + 1}]

/-- The families of truth values under conjunction, over a base whose operations act. -/
abbrev truthBase {B : SSet.{u}} (Φ : B ⟶ NMarked.{u} Unit) :
    pullback (toBase (WithZero PUnit.{u + 1})) Φ ⟶ B :=
  pullback.snd _ Φ

/-- An operation in which something acts forgets what no functors to infinity-categories make up
for. -/
theorem not_isEquivalence_lift_of_acting {B : SSet.{u}} (Φ : B ⟶ NMarked.{u} Unit) {v w : B _⦋0⦌}
    (f : Edge v w) (hv : Φ.app _ v = NMarked.pt 1) (hw : Φ.app _ w = NMarked.pt 0)
    (hf : Φ.app _ f.edge = ComposableArrows.mk₁ actPoint) {P C : SSet.{u}} (hP : Quasicategory P)
    (hC : Quasicategory C) {a : (fibre (truthBase Φ) v : SSet.{u}) ⟶ P}
    {b : (fibre (truthBase Φ) v : SSet.{u}) ⟶ C}
    {F : (fibre (truthBase Φ) v : SSet.{u}) ⟶ fibre (truthBase Φ) w}
    (hF : IsAssociatedFunctor (truthBase Φ) f F) : ¬ IsEquivalence (lift a (lift b F)) := by
  intro hE
  let G := WithZero PUnit.{u + 1}
  let A := actionFunctor G
  obtain ⟨e, e', -, -, hF'⟩ := exists_isAssociatedFunctor_of_isPullback_named
    (IsPullback.of_hasPullback (toBase G) Φ) f (nerve.edgeMk actPoint) hv hw hf
    (OrderedElements.isAssociatedFunctor_pushMap A actPoint)
  have hs : IsCoCartesianFibration (truthBase Φ) :=
    (OrderedElements.isCoCartesianFibration_nerveMap_π A).of_isPullback
      (IsPullback.of_hasPullback (toBase G) Φ)
  have := hs.1
  have := quasicategory_fibre (truthBase Φ) v
  have := quasicategory_fibre (truthBase Φ) w
  let i := e ≪≫ (OrderedElements.fibreIso A (MarkedFin.of 1)).symm
  let j := e' ≪≫ (OrderedElements.fibreIso A (MarkedFin.of 0)).symm
  let push := nerveMap (OrderedElements.pushFunctor A actPoint)
  have hFP : AreNaturallyEquivalent F (i.hom ≫ push ≫ j.inv) := by
    refine hF.areNaturallyEquivalent hs rfl (Eq.mp (congrArg (IsAssociatedFunctor _ _) ?_) hF')
    exact (congrArg (e.hom ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Category.assoc _ _ _)))).trans (Category.assoc _ _ _).symm
  let pt {n : ℕ} (g : Fin (n + 1) → G) :
      Δ[0] ⟶ nerve (OrderedElements.Fibre A (MarkedFin.of.{u} n)) :=
    SSet.yonedaEquiv.symm (nerveEquiv.symm ⟨g⟩)
  have hpt : ∀ {n : ℕ} {g g' : Fin (n + 1) → G}, pt g = pt g' → g = g' := fun h =>
    congrArg OrderedElements.Fibre.val
      (nerveEquiv.symm.injective (SSet.yonedaEquiv.symm.injective h))
  have thin : ∀ {n : ℕ} {f g : Δ[0] ⟶ nerve (OrderedElements.Fibre A (MarkedFin.of.{u} n))},
      AreNaturallyEquivalent f g → f = g := fun h => eq_of_areNaturallyEquivalent_nerve
    (fun _ _ i => OrderedElements.Fibre.ext (le_antisymm i.hom.down i.inv.down)) h
  have hpush : ∀ g : Fin 2 → G, pt g ≫ push = pt fun _ : Fin 1 => g 0 * g 1 := fun g =>
    (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg SSet.yonedaEquiv.symm
      (ComposableArrows.ext₀ (congrArg OrderedElements.Fibre.mk (map_actPoint G g))))
  have value : ∀ z : Δ[0] ⟶ fibre (truthBase Φ) v,
      AreNaturallyEquivalent (z ≫ F) ((z ≫ i.hom) ≫ push ≫ j.inv) := fun z => by
    rw [Category.assoc]
    exact hFP.comp_left z
  have hg : ∀ g : Fin 2 → G, AreNaturallyEquivalent ((pt g ≫ i.inv) ≫ F)
      (pt (fun _ : Fin 1 => g 0 * g 1) ≫ j.inv) := fun g => by
    have h := value (pt g ≫ i.inv)
    have hi : (pt g ≫ i.inv) ≫ i.hom = pt g := by
      rw [Category.assoc, i.inv_hom_id, Category.comp_id]
    rwa [hi, ← Category.assoc (pt g) push, hpush] at h
  have hone : ∀ x : G, x ≠ 0 → x = 1 := fun x hx => by
    obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
    rfl
  have hx := areNaturallyEquivalent_of_isEquivalence_lift hP hC hE
    (x := pt ![0, 0] ≫ i.inv) (x' := pt ![0, 1] ≫ i.inv) (y := pt ![1, 1] ≫ i.inv) ?_ ?_
  · have h := thin (hx.comp_right i.hom)
    rw [Category.assoc, Category.assoc, i.inv_hom_id, Category.comp_id, Category.comp_id] at h
    exact zero_ne_one (congrFun (hpt h) 1)
  · have h := hg ![0, 0]
    have h' := hg ![0, 1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul] at h h'
    exact h.trans h'.symm
  · intro z hz
    have h := ((value z).symm.trans (hz.trans (hg ![1, 1]))).comp_right j.hom
    simp only [Category.assoc, j.inv_hom_id, Category.comp_id, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one] at h
    obtain ⟨g, hz'⟩ : ∃ g, z ≫ i.hom = pt g := ⟨(nerveEquiv (SSet.yonedaEquiv (z ≫ i.hom))).val,
      SSet.yonedaEquiv.eq_symm_apply.2 (nerveEquiv.eq_symm_apply.2 rfl)⟩
    replace h := thin h
    rw [← Category.assoc, hz', hpush] at h
    have h₁ : g 0 * g 1 = 1 := congrFun (hpt h) 0
    obtain rfl : g = ![1, 1] := funext fun k => match k with
      | 0 => hone _ fun h₀ => zero_ne_one ((zero_mul (g 1)).symm.trans (h₀ ▸ h₁))
      | 1 => hone _ fun h₀ => zero_ne_one ((mul_zero (g 0)).symm.trans (h₀ ▸ h₁))
    rw [← hz', Category.assoc, i.hom_inv_id, Category.comp_id]
    exact areNaturallyEquivalent_refl _

end LanglandsStatement.ConstantAction

end
