/-
The standard readings of the values of the data on half planes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.PlanesBraid
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.StandardProjections

/-!
# The algebra read on planes

The values at the standard morphisms of planes, with the tensor product, the unit and the
selections, satisfy the laws of a balanced braided algebra: the paths of associativity and units
give the associator and the unitors, the half turn gives the braiding and the full turn the twist.

## Main definitions

* `FactorizationHomology.Bridge.HalfPlane.ValComparison.standardReadings`: these readings with
  their laws, over any commutative ring.

## Main results

* `ValComparison.cell_eq_of_app`, `cell_eq_of_composites`: equations of moved readings as
  equations of identifications.
-/

universe w

open CategoryTheory MonoidalCategory InfinityCat InfinityCat.OperadicNerve Canon

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam

variable {k : Type w} [CommRing k] {A : Pr.{w, w, w+1} k} {m n : ℕ}

/-- The components of a moved isomorphism are those of the isomorphism at moved tuples. -/
theorem heq_cellApp_castCell {c : Fin m → Pr.{w, w, w+1} k} {d : Fin n → Pr.{w, w, w+1} k}
    (hc : c = fun _ => A) (hd : d = fun _ => A) {R R' : PrOp.Fam.of c ⟶ PrOp.Fam.of d}
    (a : R ⟶ R') (x : (planesPower A m).total) (j : Fin n) :
    HEq (cellApp (castCell hc hd a) x j) (cellApp a ((castFun hc).obj x) j) := by
  subst hc hd
  rfl

namespace HalfPlane

open Disk2Op

variable [MonoidalCategory A.carrier] [BraidedCategory A.carrier] [BalancedBraided A.carrier]
  {σ : DiscCocone k A.carrier A.carrier orientation} {ψ : σ.oneDisc whole ≅ 𝟭 A.carrier}

namespace ValComparison

variable (V : ValComparison σ ψ)

/-- An equation of moved readings is an equation of identifications. -/
theorem cell_eq_of_app {φ φ' : planes.{w + 1} m ⟶ planes.{w + 1} 1} (γ : Path φ φ')
    {S S' : planesPower A m ⟶ planesPower A 1}
    (a : (V.planesPseudo.val m 1).obj ⟨φ⟩ ⟶ S) (a' : (V.planesPseudo.val m 1).obj ⟨φ'⟩ ⟶ S')
    (C : S ⟶ S') {L L' : (Fin m → A.carrier) ⥤ (Fin 1 → A.carrier)}
    (r : (Val σ m 1).obj ⟨planesMor φ⟩ ≅ L) (r' : (Val σ m 1).obj ⟨planesMor φ'⟩ ≅ L')
    (ha : ∀ x : Fin m → A.carrier, (PrOp.Fam.Hom.functor S).obj x 0 = L.obj x 0 ∧
      HEq (cellApp a x 0) (r.hom.app x 0))
    (ha' : ∀ x : Fin m → A.carrier, (PrOp.Fam.Hom.functor S').obj x 0 = L'.obj x 0 ∧
      HEq (cellApp a' x 0) (r'.hom.app x 0))
    (e : ∀ x : Fin m → A.carrier, ∃ u : L.obj x 0 ⟶ L'.obj x 0, HEq (cellApp C x 0) u ∧
      (moveRead (planesPath γ) r').hom.app x 0 = r.hom.app x 0 ≫ u) :
    (V.planesPseudo.val m 1).map (X := ⟨φ⟩) (Y := ⟨φ'⟩) (Path.Homotopic.Quotient.mk γ) ≫ a' =
      a ≫ C := by
  refine cell_ext fun x => funext fun j => ?_
  obtain rfl := Subsingleton.elim (α := Fin 1) j 0
  obtain ⟨u, hu, he⟩ := e x
  rw [moveRead_app] at he
  refine eq_of_heq ((heq_comp_of_heq rfl rfl (ha' x).1 HEq.rfl (ha' x).2).trans ?_)
  exact (heq_of_eq he).trans
    (heq_comp_of_heq rfl (ha x).1.symm (ha' x).1.symm (ha x).2.symm hu.symm)

/-- An identification followed by a cast has the same components. -/
theorem cellApp_eq_cast {φ : planes.{w + 1} m ⟶ planes.{w + 1} 1}
    {R S : planesPower A m ⟶ planesPower A 1} {a : (V.planesPseudo.val m 1).obj ⟨φ⟩ ⟶ R}
    {L : (Fin m → A.carrier) ⥤ (Fin 1 → A.carrier)} {r : (Val σ m 1).obj ⟨planesMor φ⟩ ≅ L}
    (h : R = S) (ha : ∀ x : Fin m → A.carrier, (PrOp.Fam.Hom.functor R).obj x 0 = L.obj x 0 ∧
      HEq (cellApp a x 0) (r.hom.app x 0)) (x : Fin m → A.carrier) :
    (PrOp.Fam.Hom.functor S).obj x 0 = L.obj x 0 ∧
      HEq (cellApp (a ≫ eqToHom h) x 0) (r.hom.app x 0) := by
  subst h
  rw [eqToHom_refl, Category.comp_id]
  exact ha x

/-- An equation of moved readings is an equation of the identification and one at a composite. -/
theorem cell_eq_of_composite {r : ℕ} {φ : planes.{w + 1} m ⟶ planes.{w + 1} 1}
    {φ₂ : planes.{w + 1} m ⟶ planes.{w + 1} r} {χ₂ : planes.{w + 1} r ⟶ planes.{w + 1} 1}
    (γ : Path φ (φ₂ ≫ χ₂)) {S S' : planesPower A m ⟶ planesPower A 1}
    {a : (V.planesPseudo.val m 1).obj ⟨φ⟩ ⟶ S}
    {R₂ : planesPower A m ⟶ planesPower A r} {S₂ : planesPower A r ⟶ planesPower A 1}
    {c₂ : (V.planesPseudo.val m r).obj ⟨φ₂⟩ ⟶ R₂}
    {d₂ : (V.planesPseudo.val r 1).obj ⟨χ₂⟩ ⟶ S₂}
    {L : (Fin m → A.carrier) ⥤ (Fin 1 → A.carrier)}
    {L₂ : (Fin m → A.carrier) ⥤ (Fin r → A.carrier)}
    {M₂ : (Fin r → A.carrier) ⥤ (Fin 1 → A.carrier)}
    {a₀ : (Val σ m 1).obj ⟨planesMor φ⟩ ≅ L}
    {a₂ : (Val σ m r).obj ⟨planesMor φ₂⟩ ≅ L₂} {b₂ : (Val σ r 1).obj ⟨planesMor χ₂⟩ ≅ M₂}
    {hL₂ : L₂ = PrOp.Fam.Hom.functor R₂} {hM₂ : M₂ = PrOp.Fam.Hom.functor S₂}
    (hc₂ : ∃ hi, c₂ = V.cellOf hi a₂ hL₂) (hd₂ : ∃ hi, d₂ = V.cellOf hi b₂ hM₂)
    (ha : ∀ x : Fin m → A.carrier, (PrOp.Fam.Hom.functor S).obj x 0 = L.obj x 0 ∧
      HEq (cellApp a x 0) (a₀.hom.app x 0))
    (h' : R₂ ≫ S₂ = S') (C : S ⟶ S')
    (e : ∀ x : Fin m → A.carrier, ∃ u : L.obj x 0 ⟶ (L₂ ⋙ M₂).obj x 0,
      HEq (cellApp C x 0) u ∧
      (moveRead (planesPath γ) (V.planesComp a₂ b₂ (rfl : φ₂ ≫ χ₂ = _))).hom.app x 0 =
        a₀.hom.app x 0 ≫ u) :
    (V.planesPseudo.val m 1).map (X := ⟨φ⟩) (Y := ⟨φ₂ ≫ χ₂⟩)
        (Path.Homotopic.Quotient.mk γ) ≫ V.planesPseudo.composite c₂ d₂ ≫ eqToHom h' = a ≫ C := by
  obtain ⟨_, rfl⟩ := hc₂
  obtain ⟨_, rfl⟩ := hd₂
  exact V.cell_eq_of_app γ a _ C a₀ (V.planesComp a₂ b₂ rfl) ha
    (V.cellApp_eq_cast h' fun x => V.cellApp_composite _ _ a₂ b₂ hL₂ hM₂ x 0) e

/-- An equation of moved readings is an equation of identifications at composites. -/
theorem cell_eq_of_composites {r r' : ℕ} {φ₁ : planes.{w + 1} m ⟶ planes.{w + 1} r}
    {χ₁ : planes.{w + 1} r ⟶ planes.{w + 1} 1} {φ₂ : planes.{w + 1} m ⟶ planes.{w + 1} r'}
    {χ₂ : planes.{w + 1} r' ⟶ planes.{w + 1} 1} (γ : Path (φ₁ ≫ χ₁) (φ₂ ≫ χ₂))
    {R₁ : planesPower A m ⟶ planesPower A r} {S₁ : planesPower A r ⟶ planesPower A 1}
    {R₂ : planesPower A m ⟶ planesPower A r'} {S₂ : planesPower A r' ⟶ planesPower A 1}
    {c₁ : (V.planesPseudo.val m r).obj ⟨φ₁⟩ ⟶ R₁} {d₁ : (V.planesPseudo.val r 1).obj ⟨χ₁⟩ ⟶ S₁}
    {c₂ : (V.planesPseudo.val m r').obj ⟨φ₂⟩ ⟶ R₂}
    {d₂ : (V.planesPseudo.val r' 1).obj ⟨χ₂⟩ ⟶ S₂}
    {L₁ : (Fin m → A.carrier) ⥤ (Fin r → A.carrier)}
    {M₁ : (Fin r → A.carrier) ⥤ (Fin 1 → A.carrier)}
    {L₂ : (Fin m → A.carrier) ⥤ (Fin r' → A.carrier)}
    {M₂ : (Fin r' → A.carrier) ⥤ (Fin 1 → A.carrier)}
    {a₁ : (Val σ m r).obj ⟨planesMor φ₁⟩ ≅ L₁} {b₁ : (Val σ r 1).obj ⟨planesMor χ₁⟩ ≅ M₁}
    {a₂ : (Val σ m r').obj ⟨planesMor φ₂⟩ ≅ L₂} {b₂ : (Val σ r' 1).obj ⟨planesMor χ₂⟩ ≅ M₂}
    {hL₁ : L₁ = PrOp.Fam.Hom.functor R₁} {hM₁ : M₁ = PrOp.Fam.Hom.functor S₁}
    {hL₂ : L₂ = PrOp.Fam.Hom.functor R₂} {hM₂ : M₂ = PrOp.Fam.Hom.functor S₂}
    (hc₁ : ∃ hi, c₁ = V.cellOf hi a₁ hL₁) (hd₁ : ∃ hi, d₁ = V.cellOf hi b₁ hM₁)
    (hc₂ : ∃ hi, c₂ = V.cellOf hi a₂ hL₂) (hd₂ : ∃ hi, d₂ = V.cellOf hi b₂ hM₂)
    {S S' : planesPower A m ⟶ planesPower A 1} (h : R₁ ≫ S₁ = S) (h' : R₂ ≫ S₂ = S')
    (C : S ⟶ S')
    (e : ∀ x : Fin m → A.carrier, ∃ u : (L₁ ⋙ M₁).obj x 0 ⟶ (L₂ ⋙ M₂).obj x 0,
      HEq (cellApp C x 0) u ∧
      (moveRead (planesPath γ) (V.planesComp a₂ b₂ (rfl : φ₂ ≫ χ₂ = _))).hom.app x 0 =
        (V.planesComp a₁ b₁ (rfl : φ₁ ≫ χ₁ = _)).hom.app x 0 ≫ u) :
    (V.planesPseudo.val m 1).map (X := ⟨φ₁ ≫ χ₁⟩) (Y := ⟨φ₂ ≫ χ₂⟩)
        (Path.Homotopic.Quotient.mk γ) ≫ V.planesPseudo.composite c₂ d₂ ≫ eqToHom h' =
      (V.planesPseudo.composite c₁ d₁ ≫ eqToHom h) ≫ C := by
  obtain ⟨_, rfl⟩ := hc₁
  obtain ⟨_, rfl⟩ := hd₁
  exact V.cell_eq_of_composite γ hc₂ hd₂
    (V.cellApp_eq_cast h fun x => V.cellApp_composite _ _ a₁ b₁ hL₁ hM₁ x 0) h' C e

variable (hA : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier)))
  {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}

/-- The straight path of associativity gives the associator. -/
theorem assoc_cell :
    (V.planesPseudo.val 3 1).map (X := ⟨mulLeftMap.toHom ≫ mulMap.toHom⟩)
      (Y := ⟨mulRightMap.toHom ≫ mulMap.toHom⟩) (Path.Homotopic.Quotient.mk planesAssocPath) ≫
      V.planesPseudo.composite (V.mulRightCell hA) (V.mulCell hA) ≫
        eqToHom (castPower_comp ..).symm =
    (V.planesPseudo.composite (V.mulLeftCell hA) (V.mulCell hA) ≫
      eqToHom (castPower_comp ..).symm) ≫
      castCell planesThree_cats rfl (associatorCell A hA) :=
  V.cell_eq_of_composites (a₁ := mulLeftRead σ ψ) (b₁ := mulRead σ ψ)
    (a₂ := V.mulRightRead) (b₂ := mulRead σ ψ) _
    (hL₁ := functor_tensorLeft hA) (hM₁ := functor_tensorHom hA)
    (hL₂ := functor_tensorRight hA) (hM₂ := functor_tensorHom hA)
    ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩ _ _ _ fun x =>
      ⟨(α_ (x 0) (x 1) (x 2)).hom ≫ eqToHom (assocRight_label x),
        (heq_cellApp_castCell _ _ _ x 0).trans (comp_eqToHom_heq _ _).symm, V.assoc_planes x⟩

/-- The straight path to the unit on the left gives the inverse left unitor. -/
theorem leftUnit_cell :
    (V.planesPseudo.val 1 1).map (X := ⟨𝟙 _⟩)
      (Y := ⟨unitLeftMap.toHom ≫ mulMap.toHom⟩) (Path.Homotopic.Quotient.mk planesLeftUnitPath) ≫
      V.planesPseudo.composite V.unitLeftCell (V.mulCell hA) ≫
        eqToHom (castPower_comp ..).symm =
    (V.planesPseudo.unit 1 ≫ eqToHom (castPower_id rfl).symm) ≫
      castCell rfl rfl (Groupoid.inv (leftUnitorCell A hA)) :=
  V.cell_eq_of_composite (a₀ := castRead (planesMor_id.{w + 1} 1) (idAt σ ψ 1))
    (a₂ := unitLeftRead σ ψ) (b₂ := mulRead σ ψ) _
    (hL₂ := functor_unitLeft) (hM₂ := functor_tensorHom hA) ⟨_, rfl⟩ ⟨_, rfl⟩
    (V.cellApp_eq_cast _ fun x => ⟨rfl, V.cellApp_unit x 0⟩) _ _ fun x =>
      ⟨(λ_ (x 0)).inv, (heq_cellApp_castCell _ _ _ x 0).trans HEq.rfl, V.unit_left_planes x⟩

/-- The straight path to the unit on the right gives the inverse right unitor. -/
theorem rightUnit_cell :
    (V.planesPseudo.val 1 1).map (X := ⟨𝟙 _⟩)
      (Y := ⟨unitRightMap.toHom ≫ mulMap.toHom⟩)
      (Path.Homotopic.Quotient.mk planesRightUnitPath) ≫
      V.planesPseudo.composite V.unitRightCell (V.mulCell hA) ≫
        eqToHom (castPower_comp ..).symm =
    (V.planesPseudo.unit 1 ≫ eqToHom (castPower_id rfl).symm) ≫
      castCell rfl rfl (Groupoid.inv (rightUnitorCell A hA)) :=
  V.cell_eq_of_composite (a₀ := castRead (planesMor_id.{w + 1} 1) (idAt σ ψ 1))
    (a₂ := V.unitRightRead) (b₂ := mulRead σ ψ) _
    (hL₂ := functor_unitRight) (hM₂ := functor_tensorHom hA) ⟨_, rfl⟩ ⟨_, rfl⟩
    (V.cellApp_eq_cast _ fun x => ⟨rfl, V.cellApp_unit x 0⟩) _ _ fun x =>
      ⟨(ρ_ (x 0)).inv ≫ eqToHom (unitRight_label x),
        (heq_cellApp_castCell _ _ _ x 0).trans (comp_eqToHom_heq _ _).symm, V.unit_right_planes x⟩

/-- The half turn gives the braiding. -/
theorem braid_cell :
    (V.planesPseudo.val 2 1).map (X := ⟨mulMap.toHom⟩)
      (Y := ⟨swapMap.toHom ≫ mulMap.toHom⟩) (Path.Homotopic.Quotient.mk planesHalfTurnPath) ≫
      V.planesPseudo.composite V.swapCell (V.mulCell hA) ≫ eqToHom (castPower_comp ..).symm =
    V.mulCell hA ≫ castCell planesTwo_cats rfl (braidingCell A hA) :=
  V.cell_eq_of_composite (a₀ := mulRead σ ψ) (a := V.mulCell hA)
    (a₂ := castRead planesMor_swapMap (relabelAtMor σ ψ (swapFirst 0))) (b₂ := mulRead σ ψ) _
    (hL₂ := functor_swap) (hM₂ := functor_tensorHom hA) ⟨_, rfl⟩ ⟨_, rfl⟩
    (fun x => (V.cellApp_cellOf _ (mulRead σ ψ) (functor_tensorHom hA) x 0).imp Eq.symm id) _ _
    fun x => ⟨(β_ (x 0) (x 1)).hom ≫ eqToHom (braidRight_label x),
      (heq_cellApp_castCell _ _ _ x 0).trans (comp_eqToHom_heq _ _).symm,
      V.braid_planes planesMor_swapMap x⟩

variable (θ) in
/-- The full turn gives the twist. -/
theorem twist_cell (hθ : ∀ X : A.carrier, θ.app X = BalancedBraided.twist X) :
    (V.planesPseudo.val 1 1).map (X := ⟨𝟙 _⟩) (Y := ⟨𝟙 _⟩)
      (Path.Homotopic.Quotient.mk planesFullTurnPath) ≫
      V.planesPseudo.unit 1 ≫ eqToHom (castPower_id rfl).symm =
    (V.planesPseudo.unit 1 ≫ eqToHom (castPower_id rfl).symm) ≫
      castCell rfl rfl (twistCell A θ) :=
  V.cell_eq_of_app planesFullTurnPath _ _ _
    (castRead (planesMor_id.{w + 1} 1) (idAt σ ψ 1))
    (castRead (planesMor_id.{w + 1} 1) (idAt σ ψ 1))
    (V.cellApp_eq_cast _ fun x => ⟨rfl, V.cellApp_unit x 0⟩)
    (V.cellApp_eq_cast _ fun x => ⟨rfl, V.cellApp_unit x 0⟩) fun x =>
      ⟨(BalancedBraided.twist (x 0)).hom, (heq_cellApp_castCell _ _ _ x 0).trans
        (heq_of_eq (congrArg Iso.hom (hθ (x 0)))), twist_planes x⟩

/-- The values at the standard morphisms of planes are the tensor product, the unit and the
selections, with the laws of the balanced braided category. -/
def standardReadings (hθ : ∀ X : A.carrier, θ.app X = BalancedBraided.twist X) :
    V.planesPseudo.StandardReadings hA θ V.planesPick where
  mul := V.mulCell hA
  unit := V.emptyCell
  first := V.firstCell
  last := V.lastCell
  drop := V.dropCell'
  mulLeft := V.mulLeftCell hA
  mulRight := V.mulRightCell hA
  unitLeft := V.unitLeftCell
  unitRight := V.unitRightCell
  swap := V.swapCell
  first_zero := V.first_zero
  first_one := V.first_one
  last_zero := V.last_zero
  last_one := V.last_one
  mulLeft_zero := V.mulLeft_zero hA
  mulLeft_one := V.mulLeft_one hA
  mulRight_zero := V.mulRight_zero hA
  mulRight_one := V.mulRight_one hA
  unitLeft_zero := V.unitLeft_zero
  unitLeft_one := V.unitLeft_one
  unitRight_zero := V.unitRight_zero
  unitRight_one := V.unitRight_one
  swap_zero := V.swap_comp 0 1 rfl
  swap_one := V.swap_comp 1 0 rfl
  assoc := V.assoc_cell hA
  leftUnit := V.leftUnit_cell hA
  rightUnit := V.rightUnit_cell hA
  braid := V.braid_cell hA
  twist := V.twist_cell θ hθ

end ValComparison

end HalfPlane

end FactorizationHomology.Bridge

end
