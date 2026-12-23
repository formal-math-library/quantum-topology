import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.PathSquare
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Planar.CurveHomotopy

/-!
# Paths of deletions at a point

Deleting visits which go to the base point gives, at every point, a path from the cell of the
curve to that of the smaller one. Restrictions and pushes carry this path to that of the
restricted deletion, exactly.

## Main definitions and results

* `Canon.Planar.homotopyAt`: the path of a homotopy at a point.
* `Canon.Planar.deletesPath`, with `Canon.Planar.map_deletesPath`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe u

noncomputable section

namespace Canon.Planar

section Homotopy

variable {K L : SSet.{u}} {f g : K ⟶ L}

/-- The path of a homotopy at a point. -/
def homotopyAt (H : SSet.Homotopy f g) (x : K _⦋0⦌) : Δ[1] ⟶ L :=
  lift (SSet.const x) (𝟙 _) ≫ H.h

/-- It starts at the value of the first map. -/
theorem homotopyAt_zero (H : SSet.Homotopy f g) (x : K _⦋0⦌) :
    HigherCat.intervalVertex 0 ≫ homotopyAt H x = SSet.const (f.app (op ⦋0⦌) x) := by
  have e : HigherCat.intervalVertex 0 ≫ lift (SSet.const x) (𝟙 _) =
      SSet.const x ≫ (SSet.ι₀ : K ⟶ K ⊗ Δ[1]) := by
    refine SSet.yonedaEquiv.injective (Prod.ext ?_ ?_)
    · rfl
    · rfl
  rw [homotopyAt, reassoc_of% e, SSet.Homotopy.h₀, SSet.const_comp]

/-- It ends at the value of the second map. -/
theorem homotopyAt_one (H : SSet.Homotopy f g) (x : K _⦋0⦌) :
    HigherCat.intervalVertex 1 ≫ homotopyAt H x = SSet.const (g.app (op ⦋0⦌) x) := by
  have e : HigherCat.intervalVertex 1 ≫ lift (SSet.const x) (𝟙 _) =
      SSet.const x ≫ (SSet.ι₁ : K ⟶ K ⊗ Δ[1]) := by
    refine SSet.yonedaEquiv.injective (Prod.ext ?_ ?_)
    · rfl
    · rfl
  rw [homotopyAt, reassoc_of% e, SSet.Homotopy.h₁, SSet.const_comp]

end Homotopy

variable {S : SymmetricMonoidalQuasicategory.{u}} {m : ℕ} {p p' : SegalGamma}
  {v v' v'' : MultiSimplex (m + 1)} {A : SimplexCategory} {C D : Curve p p' A}
  (hC : C.IsValid) (hD : D.IsValid) (r : v' ⟶ v) (y : Fin m) (a : v' y.castSucc ⟶ A)
  (hgood : HasGoodEnRelativeTensorProducts (S.underlyingEn m))
  (hv : ∀ i : Fin m, (v' i.castSucc).len ≤ 1) (P : Curve.Deletes D C)
  (x : ((S.moritaGamma m).obj (p, op v)) _⦋0⦌)

/-- The path of a deletion at a point. -/
def deletesPath : Δ[1] ⟶ (S.moritaGamma m).obj (p', op v') :=
  homotopyAt (deletesHomotopy hC hD r y a hgood hv P) x

/-- It starts at the cell of the curve. -/
theorem deletesPath_zero : HigherCat.intervalVertex 0 ≫ deletesPath hC hD r y a hgood hv P x =
    SSet.const (curveVertex C hC r y a hgood hv x) :=
  homotopyAt_zero _ _

/-- It ends at the cell of the smaller curve. -/
theorem deletesPath_one : HigherCat.intervalVertex 1 ≫ deletesPath hC hD r y a hgood hv P x =
    SSet.const (curveVertex D hD r y a hgood hv x) :=
  homotopyAt_one _ _

variable {p'' : SegalGamma} {B : SimplexCategory} {g : B ⟶ A} {ψ : p' ⟶ p''}
  {C' D' : Curve p p'' B} {P' : Curve.Deletes D' C'} (hC' : C'.IsValid) (hD' : D'.IsValid)
  (RC : Curve.Restricts C' C g (𝟙 p) ψ) (RD : Curve.Restricts D' D g (𝟙 p) ψ)
  (hkeep : ∀ t, RC.under (P'.keep t) = P.keep (RD.under t))
  (h : v'' ⟶ v') (a' : v'' y.castSucc ⟶ B) (sq : a' ≫ g = h y.castSucc ≫ a)
  (hv'' : ∀ i : Fin m, (v'' i.castSucc).len ≤ 1)

include RC RD hkeep sq in
/-- **Restrictions and pushes carry the path of a deletion to that of the restricted deletion.** -/
theorem map_deletesPath :
    deletesPath hC hD r y a hgood hv P x ≫
        (S.moritaGamma m).map (Prod.mkHom ψ h.op : (p', op v') ⟶ (p'', op v'')) =
      deletesPath hC' hD' (h ≫ r) y a' hgood hv'' P' x := by
  have e := deletesHomotopy_natural hC hD hC' hD' RC RD hkeep r y a h a' (𝟙 v) sq
    rfl hgood hv hv''
  rw [show (Prod.mkHom (𝟙 p) (𝟙 v).op : (p, op v) ⟶ (p, op v)) = 𝟙 _ from rfl,
    CategoryTheory.Functor.map_id, MonoidalCategory.id_whiskerRight, Category.id_comp] at e
  have er : h ≫ r ≫ 𝟙 v = h ≫ r := congrArg (h ≫ ·) (Category.comp_id r)
  rw [deletesPath, deletesPath, homotopyAt, homotopyAt, Category.assoc, e]
  exact er ▸ rfl

end Canon.Planar
