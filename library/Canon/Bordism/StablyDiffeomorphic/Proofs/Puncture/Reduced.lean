/-
The algebra of a restriction of a once-extended theory has no nilpotents.
-/
import Canon.Bordism.StablyDiffeomorphic.Proofs.PositiveAlgebra
import Canon.Bordism.StablyDiffeomorphic.Proofs.Puncture.Action
import Canon.HandleCalculus.ExtendedRestriction

/-!
# Reduced algebras of restrictions of once-extended theories

Let a theory be the restriction of a once-extended theory `E`, and let the closed manifold `Y` be
cut into `f : ∅ → b` and `g : b → ∅`.  Suppose that the pair of pants of `Y` is, as a 2-cell,
a puncture of `f` whiskered with `g` and a puncture of `g` whiskered with `f`.  Then multiplication
by an element is an endomorphism of `E f` whiskered with `E g`, and also one of `E g` whiskered
with `E f`.  So it commutes with all whiskered endomorphisms of `E f`, and when these have
generalised inverses an element of square zero vanishes.

## Main results

* `BordismB.TQFT.HandleCalculus.product_eq_zero_of_isRestrictionOf`: an element of square zero acts
  by zero.
-/

universe w v u x

open CategoryTheory Functor.LaxMonoidal HandleCalculus.PseudofunctorAction
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace BordismB

namespace TQFT

open HandleCalculus.RoundAlgebra
open CategoryTheory.Bicategory (SymMonBicat SymmetricMonoidalHomomorphism)
open scoped MonoidalCategory

namespace HandleCalculus

variable {k : Type x} [Field k] {C : SymMonBicat.{w, v, u}}

/-- A closed surface, as an object of the bordism bicategory. -/
abbrev surface (M : ClosedOrientedManifold 2) : (BordismBicat 2).carrier :=
  M

/-- A bordism between closed surfaces, as a 1-cell of the bordism bicategory. -/
abbrev cell {M N : ClosedOrientedManifold 2} (f : BordismB M N) :
    surface M ⟶ surface N :=
  f

/-- A vector of the value of `Φ` at an endomorphism of the unit is the image of a 2-cell out of
the identity, when `Φ` is full. -/
theorem exists_cell_eq (Φ : EndMonoidal C.monoidal.tensorUnit.unit ⥤ ModuleCat.{x} k) [Φ.Monoidal]
    [Φ.Full] (r : EndMonoidal C.monoidal.tensorUnit.unit) (a : Φ.obj r) :
    ∃ w : 𝟙_ (EndMonoidal C.monoidal.tensorUnit.unit) ⟶ r, (Φ.map w).hom ((ε Φ).hom 1) = a :=
  ⟨Φ.preimage (Functor.OplaxMonoidal.η Φ ≫ ModuleCat.ofHom (LinearMap.toSpanSingleton k _ a)), by
    rw [Φ.map_preimage, ← ModuleCat.comp_apply, Functor.Monoidal.ε_η_assoc]
    exact one_smul k a⟩

/-- A left unit inserted before an endomorphism of the unit, in vectors. -/
theorem map_unit_whiskerRight (Φ : EndMonoidal C.monoidal.tensorUnit.unit ⥤ ModuleCat.{x} k)
    [Φ.Monoidal] {r t : EndMonoidal C.monoidal.tensorUnit.unit}
    (w : 𝟙_ (EndMonoidal C.monoidal.tensorUnit.unit) ⟶ r) (z : Φ.obj t) :
    (Φ.map ((λ_ t).inv ≫ w ▷ t)).hom z = (μ Φ r t).hom ((Φ.map w).hom ((ε Φ).hom 1) ⊗ₜ[k] z) := by
  rw [Φ.map_comp, ← left_unitality_inv]
  exact (congrArg (fun m => m.hom ((ε Φ).hom 1 ⊗ₜ[k] z)) (μ_natural_left Φ w t)).symm

/-- A right unit inserted after an endomorphism of the unit, in vectors. -/
theorem map_whiskerLeft_unit (Φ : EndMonoidal C.monoidal.tensorUnit.unit ⥤ ModuleCat.{x} k)
    [Φ.Monoidal] {r t : EndMonoidal C.monoidal.tensorUnit.unit}
    (w : 𝟙_ (EndMonoidal C.monoidal.tensorUnit.unit) ⟶ r) (z : Φ.obj t) :
    (Φ.map ((ρ_ t).inv ≫ t ◁ w)).hom z = (μ Φ t r).hom (z ⊗ₜ[k] (Φ.map w).hom ((ε Φ).hom 1)) := by
  rw [Φ.map_comp, ← right_unitality_inv]
  exact (congrArg (fun m => m.hom (z ⊗ₜ[k] (ε Φ).hom 1)) (μ_natural_right Φ t w)).symm

/-- Endomorphisms corresponding under an isomorphism inherit being the square followed by
something. -/
theorem eq_sq_comp_of_iso {D : Type*} [Category D] {X X' : D} (T : X ≅ X') {A S : X ⟶ X}
    {Λ : X' ⟶ X'} (h : A ≫ T.hom = T.hom ≫ Λ) (hA : A = A ≫ A ≫ S) :
    Λ = Λ ≫ Λ ≫ (T.inv ≫ S ≫ T.hom) := by
  have hΛ : Λ = T.inv ≫ A ≫ T.hom := by rw [h, Iso.inv_hom_id_assoc]
  conv_lhs => rw [hΛ, hA]
  rw [hΛ]
  simp

/-- A linear map which is its square followed by something kills what its square kills. -/
theorem map_eq_zero_of_eq_sq {D : Type*} [Category D] (G : D ⥤ ModuleCat.{x} k) {X : D}
    {Λ S : X ⟶ X} (h : Λ = Λ ≫ Λ ≫ S) (z : G.obj X)
    (hz : (G.map Λ).hom ((G.map Λ).hom z) = 0) : (G.map Λ).hom z = 0 := by
  rw [h, G.map_comp, G.map_comp]
  simp [hz]

/-- **An element of square zero acts by zero.**  Here `f` and `g` cut `Y`, the pair of pants `P`
is a puncture `Q` of `f` whiskered with `g` and a puncture `Q'` of `g` whiskered with `f`, and
the endomorphisms of the value of `f` have generalised inverses. -/
theorem product_eq_zero_of_isRestrictionOf {Z : TQFT 3 (ModuleCat.{x} k)}
    {E : SymmetricMonoidalHomomorphism (BordismBicat 2) C}
    {Φ : EndMonoidal C.monoidal.tensorUnit.unit ⥤ ModuleCat.{x} k} [Φ.Monoidal] [Φ.Full]
    [Φ.Faithful] (hZ : HandleCalculus.IsRestrictionOf Z E Φ) {Y : ClosedOrientedManifold 3}
    (P : BordismB (Y.sum Y) Y) {b : ClosedOrientedManifold 2}
    {y : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2)}
    {f : BordismB (ClosedOrientedManifold.empty 2) b}
    {g : BordismB b (ClosedOrientedManifold.empty 2)}
    (Q : cell y ≫ cell f ⟶ cell f) (Q' : cell g ≫ cell y ⟶ cell g)
    (eY : Y.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ y.carrier)
    (heY : Y.orientation.Preserves y.orientation eY)
    (e₀ : Y.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ (glue f g).carrier)
    (he₀ : Y.orientation.Preserves (glue f g).orientation e₀)
    (hQ : ∃ (V : TwoBordism (glue y (glue f g)) (glue f g))
      (e : (Y.sum Y).carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ (glue y (glue f g)).carrier),
      (Y.sum Y).orientation.Preserves (glue y (glue f g)).orientation e ∧
      (∀ q, e (Sum.inl q) = glueL y (glue f g) (eY q)) ∧
      (∀ q, e (Sum.inr q) = glueR y (glue f g) (e₀ q)) ∧
      (Bicategory.associator (cell y) (cell f) (cell g)).inv ≫ Bicategory.whiskerRight Q (cell g) =
        TwoBordism.Class.mk V ∧ HandleCalculus.IsCellOfBordism P V e e₀)
    (hQ' : ∃ (V : TwoBordism (glue (glue f g) y) (glue f g))
      (e : (Y.sum Y).carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ (glue (glue f g) y).carrier),
      (Y.sum Y).orientation.Preserves (glue (glue f g) y).orientation e ∧
      (∀ q, e (Sum.inl q) = glueL (glue f g) y (e₀ q)) ∧
      (∀ q, e (Sum.inr q) = glueR (glue f g) y (eY q)) ∧
      (Bicategory.associator (cell f) (cell g) (cell y)).hom ≫ Bicategory.whiskerLeft (cell f) Q' =
        TwoBordism.Class.mk V ∧ HandleCalculus.IsCellOfBordism P V e e₀)
    (hreg : ∀ R : E.ι.hom ≫ E.toPseudofunctor.map (cell f) ⟶
      E.ι.hom ≫ E.toPseudofunctor.map (cell f),
      ∃ S, R ≫ S ≫ R = R)
    (hcomm : ∀ c d, product Z (Hom.mk P : Y ⊗ Y ⟶ Y) c d =
      product Z (Hom.mk P : Y ⊗ Y ⟶ Y) d c) {a : Z.obj Y}
    (ha : ∀ c, product Z (Hom.mk P : Y ⊗ Y ⟶ Y) a
      (product Z (Hom.mk P : Y ⊗ Y ⟶ Y) a c) = 0) (c : Z.obj Y) :
    product Z (Hom.mk P : Y ⊗ Y ⟶ Y) a c = 0 := by
  obtain ⟨α, hmap, -, hμ⟩ := hZ
  obtain ⟨V, e, he, hel, her, hV, hcell⟩ := hQ
  obtain ⟨V', e', he', hel', her', hV', hcell'⟩ := hQ'
  let r := OnceExtendedTFT.restriction E
  let F := E.toPseudofunctor
  obtain ⟨w₀, hw₀⟩ := exists_cell_eq Φ (r.obj y) ((α Y y eY heY).inv.hom a)
  let Qc : @Quiver.Hom (EndMonoidal (BordismBicat 2).monoidal.tensorUnit.unit) _
      (MonoidalCategoryStruct.tensorObj (C := EndMonoidal (BordismBicat 2).monoidal.tensorUnit.unit)
        y (glue f g))
      (glue f g) :=
    (Bicategory.associator (cell y) (cell f) (cell g)).inv ≫ Bicategory.whiskerRight Q (cell g)
  let Qc' : @Quiver.Hom (EndMonoidal (BordismBicat 2).monoidal.tensorUnit.unit) _
      (MonoidalCategoryStruct.tensorObj (C := EndMonoidal (BordismBicat 2).monoidal.tensorUnit.unit)
        (glue f g) y)
      (glue f g) :=
    (Bicategory.associator (cell f) (cell g) (cell y)).hom ≫ Bicategory.whiskerLeft (cell f) Q'
  let Λ : r.obj (glue f g) ⟶ r.obj (glue f g) :=
    ((λ_ (r.obj (glue f g))).inv ≫ w₀ ▷ r.obj (glue f g)) ≫ μ r y (glue f g) ≫ r.map Qc
  let Λ' : r.obj (glue f g) ⟶ r.obj (glue f g) :=
    ((ρ_ (r.obj (glue f g))).inv ≫ r.obj (glue f g) ◁ w₀) ≫ μ r (glue f g) y ≫ r.map Qc'
  set β := α Y (glue f g) e₀ he₀
  have hΛ : ∀ z, β.hom.hom ((Φ.map Λ).hom z) =
      product Z (Hom.mk P : Y ⊗ Y ⟶ Y) a (β.hom.hom z) := fun z => by
    let t := (μ (r ⋙ Φ) y (glue f g)).hom ((α Y y eY heY).inv.hom a ⊗ₜ[k] z)
    have h1 : β.hom.hom (((r ⋙ Φ).map Qc).hom t) =
        (Z.map (Hom.mk P : Y ⊗ Y ⟶ Y)).hom ((α (Y.sum Y) (glue y (glue f g)) e he).hom.hom t) :=
      (congrArg (fun m => β.hom.hom (((r ⋙ Φ).map m).hom t)) hV).trans
        (congrArg (fun m => m.hom t) (hmap _ _ _ _ e e₀ he he₀ P V hcell))
    have h2 := congrArg (fun m => m.hom ((α Y y eY heY).inv.hom a ⊗ₜ[k] z))
      (hμ Y Y y (glue f g) eY e₀ heY he₀ e he hel her)
    have h3 : (Φ.map Λ).hom z =
        ((r ⋙ Φ).map Qc).hom ((μ (r ⋙ Φ) y (glue f g)).hom ((α Y y eY heY).inv.hom a ⊗ₜ[k] z)) := by
      rw [← hw₀]
      simp only [Λ]
      rw [Φ.map_comp]
      refine (congrArg (Φ.map (μ r _ _ ≫ r.map Qc)).hom (map_unit_whiskerRight Φ w₀ z)).trans ?_
      rw [Φ.map_comp]
      rfl
    refine (congrArg β.hom.hom h3).trans (h1.trans ((congrArg (Z.map _).hom h2).trans ?_))
    show (Z.map (Hom.mk P : Y ⊗ Y ⟶ Y)).hom ((μ Z.toFunctor Y Y).hom (_ ⊗ₜ[k] _)) = _
    rw [show (α Y y eY heY).hom.hom ((α Y y eY heY).inv.hom a) = a from
      congrArg (fun m => m.hom a) (α Y y eY heY).inv_hom_id]
    rfl
  have hΛ' : ∀ z, β.hom.hom ((Φ.map Λ').hom z) =
      product Z (Hom.mk P : Y ⊗ Y ⟶ Y) a (β.hom.hom z) := fun z => by
    let t := (μ (r ⋙ Φ) (glue f g) y).hom (z ⊗ₜ[k] (α Y y eY heY).inv.hom a)
    have h1 : β.hom.hom (((r ⋙ Φ).map Qc').hom t) =
        (Z.map (Hom.mk P : Y ⊗ Y ⟶ Y)).hom ((α (Y.sum Y) (glue (glue f g) y) e' he').hom.hom t) :=
      (congrArg (fun m => β.hom.hom (((r ⋙ Φ).map m).hom t)) hV').trans
        (congrArg (fun m => m.hom t) (hmap _ _ _ _ e' e₀ he' he₀ P V' hcell'))
    have h2 := congrArg (fun m => m.hom (z ⊗ₜ[k] (α Y y eY heY).inv.hom a))
      (hμ Y Y (glue f g) y e₀ eY he₀ heY e' he' hel' her')
    have h3 : (Φ.map Λ').hom z =
        ((r ⋙ Φ).map Qc').hom
          ((μ (r ⋙ Φ) (glue f g) y).hom (z ⊗ₜ[k] (α Y y eY heY).inv.hom a)) := by
      rw [← hw₀]
      simp only [Λ']
      rw [Φ.map_comp]
      refine (congrArg (Φ.map (μ r _ _ ≫ r.map Qc')).hom (map_whiskerLeft_unit Φ w₀ z)).trans ?_
      rw [Φ.map_comp]
      rfl
    rw [hcomm]
    refine (congrArg β.hom.hom h3).trans (h1.trans ((congrArg (Z.map _).hom h2).trans ?_))
    show (Z.map (Hom.mk P : Y ⊗ Y ⟶ Y)).hom ((μ Z.toFunctor Y Y).hom (_ ⊗ₜ[k] _)) = _
    rw [show (α Y y eY heY).hom.hom ((α Y y eY heY).inv.hom a) = a from
      congrArg (fun m => m.hom a) (α Y y eY heY).inv_hom_id]
    rfl
  have hinj : Function.Injective β.hom.hom := (β.toLinearEquiv).injective
  have heq : Λ = Λ' := Φ.map_injective (ModuleCat.hom_ext (LinearMap.ext fun z =>
    hinj ((hΛ z).trans (hΛ' z).symm)))
  have hl : Bicategory.whiskerRight (leftAct F E.ι w₀ Q) _ ≫
      (throughIso F E.ι (cell f) (cell g)).hom =
      (throughIso F E.ι (cell f) (cell g)).hom ≫ Λ :=
    leftAct_whiskerRight F E.ι w₀ Q (cell g)
  have hr : Bicategory.whiskerLeft _ (rightAct F E.ι w₀ Q') ≫
      (throughIso F E.ι (cell f) (cell g)).hom =
      (throughIso F E.ι (cell f) (cell g)).hom ≫ Λ' :=
    whiskerLeft_rightAct F E.ι w₀ Q' (cell f)
  obtain ⟨S, hS⟩ := hreg (leftAct F E.ι w₀ Q)
  have hzz := whiskerRight_eq_sq_comp (g := F.map (cell g) ≫ E.ι.inv)
    ((cancel_mono (throughIso F E.ι (cell f) (cell g)).hom).1
      ((hl.trans (heq ▸ rfl)).trans hr.symm)) hS
  have hΛΛ := eq_sq_comp_of_iso (throughIso F E.ι (cell f) (cell g)) hl hzz
  have h0 : ∀ z, (Φ.map Λ).hom z = 0 := fun z =>
    map_eq_zero_of_eq_sq Φ hΛΛ z (hinj (((hΛ _).trans
      ((congrArg (product Z (Hom.mk P : Y ⊗ Y ⟶ Y) a) (hΛ z)).trans (ha _))).trans
        (map_zero β.hom.hom).symm))
  have h := ((congrArg β.hom.hom (h0 (β.inv.hom c))).trans (map_zero _)).symm.trans
    (hΛ (β.inv.hom c))
  exact ((congrArg (product Z (Hom.mk P : Y ⊗ Y ⟶ Y) a)
    (congrArg (fun m => m.hom c) β.inv_hom_id)).symm.trans h.symm)

end HandleCalculus

end TQFT

end BordismB
