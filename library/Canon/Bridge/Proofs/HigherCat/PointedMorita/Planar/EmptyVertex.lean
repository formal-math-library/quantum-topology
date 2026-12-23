import Canon.Bridge.Proofs.HigherCat.PointedMorita.Planar.SnakeFaces

/-!
# The far ends of caps and the near ends of cups

The cell of the cap restricted to its target and the cell of the cup restricted to its source are
images of the cell of the empty curve at `⟨0⟩`, so lie over no entries.

## Main results

* `Canon.Planar.map_curveVertex_restricts`
* `Canon.Planar.map_curveVertex_capTarget`, `Canon.Planar.map_curveVertex_cupSource`
-/

open CategoryTheory Opposite Simplicial

universe u

noncomputable section

namespace Canon.Planar

variable {S : SymmetricMonoidalQuasicategory.{u}} {m : ℕ} {v v' v'' : MultiSimplex (m + 1)}
  (hgood : HasGoodEnRelativeTensorProducts (S.underlyingEn m))
  {p p' p'' : SegalGamma} {A B : SimplexCategory}

/-- A restricted and pushed cell of a curve at binary indices is that of the restricted curve. -/
theorem map_curveVertex_restricts {C : Curve p p' A} (hC : C.IsValid) {D : Curve p p'' B}
    (hD : D.IsValid) {g : B ⟶ A} {ψ : p' ⟶ p''} (R : Curve.Restricts D C g (𝟙 p) ψ) (r : v' ⟶ v)
    (y : Fin m) (a : v' y.castSucc ⟶ A) (h : v'' ⟶ v') (a' : v'' y.castSucc ⟶ B)
    (sq : a' ≫ g = h y.castSucc ≫ a) (hv' : ∀ i : Fin m, (v' i.castSucc).len ≤ 1)
    (hv : ∀ i : Fin m, (v'' i.castSucc).len ≤ 1) (x : ((S.moritaGamma m).obj (p, op v)) _⦋0⦌) :
    ((S.moritaGamma m).map (Prod.mkHom ψ h.op : (p', op v') ⟶ (p'', op v''))).app _
        (curveVertex C hC r y a hgood hv' x) = curveVertex D hD (h ≫ r) y a' hgood hv x := by
  have e : ((S.moritaGamma m).map (Prod.mkHom (𝟙 p) (𝟙 v).op : (p, op v) ⟶ (p, op v))).app _ x =
      x := by
    rw [show (Prod.mkHom (𝟙 p) (𝟙 v).op : (p, op v) ⟶ (p, op v)) = 𝟙 _ from rfl,
      CategoryTheory.Functor.map_id]
    rfl
  have hx : ∀ z, z = x → (curveFamily C hC r y a z).IsRelativeTensorComposite := fun z _ ↦
    isRelativeTensorComposite_curveFamily C hC r y a z hv'
  have := map_curveCell_eq_curveVertex hgood hC hD R (𝟙 v) r y a h a' sq rfl x (hx _ e) hv
  simp only [e, Category.comp_id] at this
  exact this

/-- A push of the empty curve is empty. -/
def Curve.Restricts.emptyPush (ψ : p' ⟶ p'') :
    Restricts (Curve.empty p p'' A) (Curve.empty p p' A) (𝟙 A) (𝟙 p) ψ where
  under t := t.elim0
  vertex_eq t := t.elim0
  up_eq t := t.elim0
  tag_eq t := t.elim0
  order t := t.elim0
  cover s := s.elim0

variable (φ : p ⟶ p') (r : v' ⟶ v) (y : Fin m) (a : v' y.castSucc ⟶ ⦋1⦌) (h : v'' ⟶ v')
  (a' : v'' y.castSucc ⟶ ⦋0⦌) (hv' : ∀ i : Fin m, (v' i.castSucc).len ≤ 1)
  (hv : ∀ i : Fin m, (v'' i.castSucc).len ≤ 1) (x : ((S.moritaGamma m).obj (p, op v)) _⦋0⦌)
  (ψ : SegalGamma.mk 0 ⟶ p')

/-- The target of a cap is pushed from no entries. -/
theorem map_curveVertex_capTarget
    (sq : a' ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = h y.castSucc ≫ a) :
    ((S.moritaGamma m).map (Prod.mkHom (𝟙 p') h.op : (p', op v') ⟶ (p', op v''))).app _
        (curveVertex (Curve.cap φ) (Curve.isValid_cap φ) r y a hgood hv' x) =
      ((S.moritaGamma m).map
          (Prod.mkHom ψ (𝟙 v'').op : (SegalGamma.mk 0, op v'') ⟶ (p', op v''))).app _
        (curveVertex (Curve.empty p (SegalGamma.mk 0) ⦋0⦌) (Curve.isValid_empty _) (h ≫ r) y a'
          hgood hv x) :=
  (map_curveVertex_restricts hgood (Curve.isValid_cap φ) (Curve.isValid_empty _)
    (Curve.Restricts.capTarget φ) r y a h a' sq hv' hv x).trans
    (map_curveVertex_push hgood (Curve.isValid_empty _) (Curve.isValid_empty _)
      (Curve.Restricts.emptyPush ψ) (h ≫ r) y a' hv x).symm

/-- The source of a cup is pushed from no entries. -/
theorem map_curveVertex_cupSource
    (sq : a' ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = h y.castSucc ≫ a) :
    ((S.moritaGamma m).map (Prod.mkHom (𝟙 p') h.op : (p', op v') ⟶ (p', op v''))).app _
        (curveVertex (Curve.cup φ) (Curve.isValid_cup φ) r y a hgood hv' x) =
      ((S.moritaGamma m).map
          (Prod.mkHom ψ (𝟙 v'').op : (SegalGamma.mk 0, op v'') ⟶ (p', op v''))).app _
        (curveVertex (Curve.empty p (SegalGamma.mk 0) ⦋0⦌) (Curve.isValid_empty _) (h ≫ r) y a'
          hgood hv x) :=
  (map_curveVertex_restricts hgood (Curve.isValid_cup φ) (Curve.isValid_empty _)
    (Curve.Restricts.cupSource φ) r y a h a' sq hv' hv x).trans
    (map_curveVertex_push hgood (Curve.isValid_empty _) (Curve.isValid_empty _)
      (Curve.Restricts.emptyPush ψ) (h ≫ r) y a' hv x).symm

end Canon.Planar
