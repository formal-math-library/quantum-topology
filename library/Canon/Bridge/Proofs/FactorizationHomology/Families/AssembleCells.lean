/-
The cells of assembled data at families with the property.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.AssembleTaut

/-!
# Cells of assembled data

Where the chosen values are those of the given data, the morphisms, the cells of paths and the
comparisons of assembled data are those of the data.

* `FamPseudoOn.step_hom_heq`, `classCell_heq`, `compCell_heq`.
-/

open CategoryTheory InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge.FamPseudoOn

open PrTensor PrTensor.PrOp.Fam OperadicNerve

universe w

variable {k : Type w} [CommRing k] {C : Type (w + 2)} [Category.{w + 1} C]
  [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {U : C ⥤ Type (w + 1)}
  {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {Q : FamClass U hC} {P : C → Prop} {V : FamPseudoOn k Q P} {Large : C → Prop}
  (hL : ∀ {M N : C}, (M ⟶ N) → Large M → Large N)
  {D D' D'' : Q.In P} (hD : ∀ i, ¬ Large (D.1.fam.2 i)) (hD' : ∀ i, ¬ Large (D'.1.fam.2 i))
  (hD'' : ∀ i, ¬ Large (D''.1.fam.2 i)) {i j l : PickIndex V Large}
  (hi : i = tautIndex (V := V) hD) (hj : j = tautIndex (V := V) hD')
  (hl : l = tautIndex (V := V) hD'')

include hi hj in
/-- The morphisms of values at the given data. -/
theorem step_hom_heq {f : i.1 ⟶ j.1} {f' : D.1 ⟶ D'.1} (hf : HEq f f') :
    HEq (step hL f).hom ((V.val D D').obj ⟨f'⟩) := by
  subst hi hj
  obtain rfl := eq_of_heq hf
  exact heq_of_eq (step_hom_taut hL hD hD' f)

include hi hj in
/-- The cells of classes of paths at the given data. -/
theorem classCell_heq {f g : i.1 ⟶ j.1} {f' g' : D.1 ⟶ D'.1} (c : Path.Homotopic.Quotient f g)
    (c' : Path.Homotopic.Quotient f' g') (hf : HEq f f') (hg : HEq g g') (hc : HEq c c') :
    HEq (cellOf ((extensionData hL).classMap c) (index_hom_eq_of_class hL c))
      ((V.val D D').map (X := ⟨f'⟩) (Y := ⟨g'⟩) c') := by
  subst hi hj
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  obtain rfl := eq_of_heq hc
  refine (conj_eqToHom_iff_heq _ _ (step_hom_taut hL hD hD' f)
    (step_hom_taut hL hD hD' g)).1 (cell_ext fun x => ?_)
  induction c using Quotient.ind with | _ γ =>
  refine (NatTrans.congr_app (pathMap_out hL hD (tautIndex (V := V) hD') γ) x).trans ?_
  rw [cellApp_comp, cellApp_comp, cellApp_eqToHom, cellApp_eqToHom]
  exact congrArg₂ (· ≫ ·) (eqToHom_app _ x) (congrArg (_ ≫ ·) (eqToHom_app _ x))

include hi hj hl in
/-- The comparisons of composites at the given data. -/
theorem compCell_heq {f : i.1 ⟶ j.1} {g : j.1 ⟶ l.1} {f' : D.1 ⟶ D'.1} {g' : D'.1 ⟶ D''.1}
    (hf : HEq f f') (hg : HEq g g')
    (h : PrOp.Fam.Hom.index (step hL (f ≫ g)).hom =
      PrOp.Fam.Hom.index ((step hL f).hom ≫ (step hL g).hom)) :
    HEq (cellOf (f := (step hL (f ≫ g)).hom) (g := (step hL f).hom ≫ (step hL g).hom)
      ((extensionData hL).mapComp f g (f ≫ g) rfl) h) (V.comp f' g') := by
  subst hi hj hl
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  refine (conj_eqToHom_iff_heq _ _ (step_hom_taut hL hD hD'' (f ≫ g))
    (congrArg₂ (· ≫ ·) (step_hom_taut hL hD hD' f) (step_hom_taut hL hD' hD'' g))).1
      (cell_ext fun x => ?_)
  refine (NatTrans.congr_app
    (mapComp_out hL hD hD' (tautIndex (V := V) hD'') f g (f ≫ g) rfl) x).trans ?_
  rw [cellApp_comp, cellApp_comp, cellApp_eqToHom, cellApp_eqToHom]
  exact congrArg₂ (· ≫ ·) (eqToHom_app _ x)
    (congrArg₂ (· ≫ ·) (Category.id_comp _) (eqToHom_app _ x))

end FactorizationHomology.Bridge.FamPseudoOn

end
