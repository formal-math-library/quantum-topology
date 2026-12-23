/-
Readings of loops of planes moved through equalities of morphisms.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.CentreValue

/-!
# Loops read through equalities

The data on marked planes are the data on planes at morphisms that only equal the attachment and
the identity, so equations at loops of those are moved through the equalities.

* `loop_read_cast`: a loop at a morphism with a reading.
* `acts_cast`: a loop at the identity.
-/

open CategoryTheory InfinityCat InfinityCat.OperadicNerve MonoidalCategory
open Canon FactorizationHomology.Disk2Op

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam

universe w

variable {k : Type w} [CommRing k] {B : Pr.{w, w, w+1} k} [MonoidalCategory B.carrier]
  [BraidedCategory B.carrier] [BalancedBraided B.carrier]
  {σ : DiscCocone k B.carrier B.carrier HalfPlane.orientation}
  {ψ : σ.oneDisc HalfPlane.whole ≅ 𝟭 B.carrier}

/-- A loop read through an equality of morphisms. -/
theorem loop_read_cast (V : HalfPlane.ValComparison σ ψ) {m n : ℕ}
    {φ φ' : planes.{w + 1} m ⟶ planes.{w + 1} n} (e : φ = φ') (P : Path φ φ) (P' : Path φ' φ')
    (hP : ∀ t, P t = P' t) {L : (Fin m → B.carrier) ⥤ (Fin n → B.carrier)}
    (a : (HalfPlane.Val σ m n).obj ⟨HalfPlane.planesMor φ'⟩ ≅ L) (x : Fin m → B.carrier)
    (j : Fin n) (z : L.obj x j ⟶ L.obj x j)
    (h : cellApp ((V.planesPseudo.val m n).map (X := ⟨φ'⟩) (Y := ⟨φ'⟩)
        (Path.Homotopic.Quotient.mk P')) x j ≫ a.hom.app x j = a.hom.app x j ≫ z) :
    cellApp ((V.planesPseudo.val m n).map (X := ⟨φ⟩) (Y := ⟨φ⟩)
        (Path.Homotopic.Quotient.mk P)) x j ≫
          (HalfPlane.castRead (congrArg HalfPlane.planesMor e) a).hom.app x j =
      (HalfPlane.castRead (congrArg HalfPlane.planesMor e) a).hom.app x j ≫ z := by
  subst e
  obtain rfl : P = P' := Path.ext (funext hP)
  rw [HalfPlane.castRead_rfl]
  exact h

omit [MonoidalCategory B.carrier] [BraidedCategory B.carrier] [BalancedBraided B.carrier] in
/-- An equation at an identity, read through an equality of morphisms. -/
theorem acts_cast {U : PlanesPseudo B} {n : ℕ}
    {u : planes.{w + 1} n ⟶ planes.{w + 1} n} (hu : u = 𝟙 _) (P : Path u u)
    (δ : Path (𝟙 (planes.{w + 1} n)) (𝟙 _)) (hP : ∀ t, P t = δ t)
    {τ : ∀ x : (planesPower B n).total, x ⟶ x} (hδ : U.Acts δ τ)
    (x : (planesPower B n).total) :
    cellApp ((U.val n n).map (X := ⟨u⟩) (Y := ⟨u⟩) (Path.Homotopic.Quotient.mk P)) x ≫
        cellApp (eqToHom (congrArg (fun u => (U.val n n).obj ⟨u⟩) hu) ≫ U.unit n) x =
      cellApp (eqToHom (congrArg (fun u => (U.val n n).obj ⟨u⟩) hu) ≫ U.unit n) x ≫ τ x := by
  subst hu
  obtain rfl : P = δ := Path.ext (funext hP)
  rw [eqToHom_refl, Category.id_comp]
  exact hδ x

end FactorizationHomology.Bridge

end
