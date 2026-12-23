import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.Cells
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Transfer.DualsHcomp
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Transfer.DualsShapes

/-!
# Points and cells of curves in the plane of duals

With good relative tensor products the plane of duals of the Morita diagram is pinned. A curve
over a vertex gives a point of it, a curve over an arrow a cell between the points of its two
ends, and deleting strands tagged by the base point gives points in the same component.

## Main definitions and results

* `HigherCat.Bridge.isPinned_moritaPlane`
* `HigherCat.Bridge.planePoint`, `HigherCat.Bridge.planeHom`
* `HigherCat.Bridge.π₀_planePoint_of_deletes`
-/

universe u

open CategoryTheory Simplicial Opposite Limits

namespace HigherCat.Bridge

variable (S : Canon.SymmetricMonoidalQuasicategory.{u}) {n : ℕ} (hn : 1 ≤ n)
  (hgood : Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn n))

include hn hgood in
/-- The plane of duals of a good Morita diagram is pinned. -/
theorem isPinned_moritaPlane : IsPinned (moritaPlane S n) :=
  isPinned_deloopingPlane _ (isNUpleSegal_moritaGamma S hn hgood) fun p k => by
    have hs := (isWeakEquivalence_iff _).1 ((S.segalSpace_moritaGamma
      (S.hasStableFamilies_gridDiagram_of_good hn hgood)
      ((S.underlyingEn n).isNUpleSegalSpace_moritaUple hgood)).2 p k)
    have e : (fun β : Fin p =>
        ((ofGammaSpace (S.moritaGamma n)).map (SegalGamma.segalMorphism p β)).app k) =
        fun β : Fin p => ((S.moritaGamma n).levelMap (Canon.SegalGamma.proj p β)).app k :=
      funext fun β => congrArg (fun t => ((S.moritaGamma n).levels.map t).app k)
        (toCanonGamma_map_segalMorphism p β)
    rw [e]
    exact hs

variable {S} {a a' : ℕ} (f : ZeroAlgebra S n)

/-- The point of a curve over a vertex. -/
noncomputable def planePoint (C : PlaneCurve a ⦋0⦌) (hC : C.IsValid) :
    levelPoint (moritaPlane S n) a :=
  planeVertex hn hgood C hC f (isComposite_planeFamily hn C hC f (Nat.zero_le _))

/-- The point of a curve over an arrow. -/
noncomputable def planeEdge (C : PlaneCurve a ⦋1⦌) (hC : C.IsValid) :
    (((moritaPlane S n) _⦋a⦌) _⦋1⦌) _⦋0⦌ :=
  planeVertex hn hgood C hC f (isComposite_planeFamily hn C hC f le_rfl)

variable {f}

/-- Operators carry the point of a curve to that of a restricted curve. -/
theorem levelMap_planePoint {C : PlaneCurve a ⦋0⦌} (hC : C.IsValid) {D : PlaneCurve a' ⦋0⦌}
    (hD : D.IsValid) (θ : ⦋a'⦌ ⟶ ⦋a⦌)
    (R : Canon.Planar.Curve.Restricts D C (𝟙 _) (𝟙 _) (Canon.SegalGamma.ofSimplexHom θ)) :
    levelMap θ (planePoint hn hgood f C hC) = planePoint hn hgood f D hD := by
  have h := map_planeVertex hn hgood (f := f) (hC := hC) (hD := hD) θ (𝟙 ⦋0⦌) R
    (h := isComposite_planeFamily hn C hC f (Nat.zero_le _))
    (h' := isComposite_planeFamily hn D hD f (Nat.zero_le _))
  rw [op_id, CategoryTheory.Functor.map_id] at h
  exact h

/-- The ends of the point of a curve over an arrow are those of the restricted curves. -/
theorem planeEdge_end {C : PlaneCurve a ⦋1⦌} (hC : C.IsValid) {D : PlaneCurve a ⦋0⦌}
    (hD : D.IsValid) (g : ⦋0⦌ ⟶ ⦋1⦌)
    (R : Canon.Planar.Curve.Restricts D C g (𝟙 _) (Canon.SegalGamma.ofSimplexHom (𝟙 ⦋a⦌))) :
    ((((moritaPlane S n) _⦋a⦌).map g.op).app (op ⦋0⦌)) (planeEdge hn hgood f C hC) =
      planePoint hn hgood f D hD := by
  have h := map_planeVertex hn hgood (f := f) (hC := hC) (hD := hD) (𝟙 ⦋a⦌) g R
    (h := isComposite_planeFamily hn C hC f le_rfl)
    (h' := isComposite_planeFamily hn D hD f (Nat.zero_le _))
  rw [op_id, CategoryTheory.Functor.map_id] at h
  exact h

/-- Operators of the first direction carry the point of a curve over an arrow to that of a
restricted curve. -/
theorem map_planeEdge {C : PlaneCurve a ⦋1⦌} (hC : C.IsValid) {D : PlaneCurve a' ⦋1⦌}
    (hD : D.IsValid) (θ : ⦋a'⦌ ⟶ ⦋a⦌)
    (R : Canon.Planar.Curve.Restricts D C (𝟙 _) (𝟙 _) (Canon.SegalGamma.ofSimplexHom θ)) :
    ((((moritaPlane S n).map θ.op).app (op ⦋1⦌)).app (op ⦋0⦌)) (planeEdge hn hgood f C hC) =
      planeEdge hn hgood f D hD := by
  have h := map_planeVertex hn hgood (f := f) (hC := hC) (hD := hD) θ (𝟙 ⦋1⦌) R
    (h := isComposite_planeFamily hn C hC f le_rfl)
    (h' := isComposite_planeFamily hn D hD f le_rfl)
  rw [op_id, CategoryTheory.Functor.map_id] at h
  exact h

/-- The point of a curve that restricts a curve over a vertex along the degeneracy is
degenerate. -/
theorem σ_planePoint {C : PlaneCurve a ⦋0⦌} (hC : C.IsValid) {D : PlaneCurve a ⦋1⦌}
    (hD : D.IsValid)
    (R : Canon.Planar.Curve.Restricts D C (SimplexCategory.σ 0) (𝟙 _)
      (Canon.SegalGamma.ofSimplexHom (𝟙 ⦋a⦌))) :
    (((moritaPlane S n) _⦋a⦌).σ 0).app (op ⦋0⦌) (planePoint hn hgood f C hC) =
      planeEdge hn hgood f D hD := by
  have h := map_planeVertex hn hgood (f := f) (hC := hC) (hD := hD) (𝟙 ⦋a⦌)
    (SimplexCategory.σ 0) R
    (h := isComposite_planeFamily hn C hC f (Nat.zero_le _))
    (h' := isComposite_planeFamily hn D hD f le_rfl)
  rw [op_id, CategoryTheory.Functor.map_id] at h
  exact h

/-- Deleting strands tagged by the base point keeps the component of a point. -/
theorem π₀_planePoint_of_deletes {C D : PlaneCurve a ⦋0⦌} (hC : C.IsValid) (hD : D.IsValid)
    (P : Canon.Planar.Curve.Deletes D C) :
    SSet.π₀.mk (planePoint hn hgood f C hC) = SSet.π₀.mk (planePoint hn hgood f D hD) :=
  Canon.Planar.π₀_mk_curveCell_of_deletes hD hC P _ _ _ hgood f
    (isComposite_planeFamily hn C hC f (Nat.zero_le _))
    (isComposite_planeFamily hn D hD f (Nat.zero_le _))

/-- Deleting strands tagged by the base point keeps the component of a point over an arrow. -/
theorem π₀_planeEdge_of_deletes {C D : PlaneCurve a ⦋1⦌} (hC : C.IsValid) (hD : D.IsValid)
    (P : Canon.Planar.Curve.Deletes D C) :
    SSet.π₀.mk (planeEdge hn hgood f C hC) = SSet.π₀.mk (planeEdge hn hgood f D hD) :=
  Canon.Planar.π₀_mk_curveCell_of_deletes hD hC P _ _ _ hgood f
    (isComposite_planeFamily hn C hC f le_rfl) (isComposite_planeFamily hn D hD f le_rfl)

/-- The cell of a curve over an arrow, between named ends. -/
noncomputable def planeHom {C : PlaneCurve a ⦋1⦌} (hC : C.IsValid)
    {x y : levelPoint (moritaPlane S n) a}
    (hx : edgeSource ((moritaPlane S n) _⦋a⦌) (planeEdge hn hgood f C hC) = x)
    (hy : edgeTarget ((moritaPlane S n) _⦋a⦌) (planeEdge hn hgood f C hC) = y) :
    (isPinned_moritaPlane S hn hgood).Cell x y :=
  HoPoint.edgeHom (planeEdge hn hgood f C hC) hx hy

/-- An operator carries the cell of a curve to the cell of the pushed curve. -/
theorem face_planeHom {C : PlaneCurve a ⦋1⦌} {hC : C.IsValid}
    {x y : levelPoint (moritaPlane S n) a}
    {hx : edgeSource ((moritaPlane S n) _⦋a⦌) (planeEdge hn hgood f C hC) = x}
    {hy : edgeTarget ((moritaPlane S n) _⦋a⦌) (planeEdge hn hgood f C hC) = y}
    (θ : ⦋a'⦌ ⟶ ⦋a⦌) {C' : PlaneCurve a' ⦋1⦌} (hC' : C'.IsValid)
    (R : Canon.Planar.Curve.Restricts C' C (𝟙 _) (𝟙 _) (Canon.SegalGamma.ofSimplexHom θ))
    {x' y' : levelPoint (moritaPlane S n) a'} (e₀ : levelMap θ x = x') (e₁ : levelMap θ y = y')
    (hx' : edgeSource ((moritaPlane S n) _⦋a'⦌) (planeEdge hn hgood f C' hC') = x')
    (hy' : edgeTarget ((moritaPlane S n) _⦋a'⦌) (planeEdge hn hgood f C' hC') = y') :
    (isPinned_moritaPlane S hn hgood).face θ e₀ e₁ (planeHom hn hgood hC hx hy) =
      planeHom hn hgood hC' hx' hy' :=
  (isPinned_moritaPlane S hn hgood).face_edgeHom θ e₀ e₁ _ _ _ (map_planeEdge hn hgood hC hC' θ R)
    _ _

/-- A curve over an arrow that deletes to a degenerate one gives an invertible cell. -/
theorem isIso_planeHom_of_deletes {C D : PlaneCurve a ⦋1⦌} {hC : C.IsValid} (hD : D.IsValid)
    (P : Canon.Planar.Curve.Deletes D C) {D₀ : PlaneCurve a ⦋0⦌} (h₀ : D₀.IsValid)
    (R : Canon.Planar.Curve.Restricts D D₀ (SimplexCategory.σ 0) (𝟙 _)
      (Canon.SegalGamma.ofSimplexHom (𝟙 ⦋a⦌)))
    {x y : levelPoint (moritaPlane S n) a}
    {hx : edgeSource ((moritaPlane S n) _⦋a⦌) (planeEdge hn hgood f C hC) = x}
    {hy : edgeTarget ((moritaPlane S n) _⦋a⦌) (planeEdge hn hgood f C hC) = y} :
    IsIso (planeHom hn hgood hC hx hy) :=
  (isPinned_moritaPlane S hn hgood).isIso_edgeHom_of_π₀_eq _ _ _ (planePoint hn hgood f D₀ h₀)
    ((π₀_planeEdge_of_deletes hn hgood hC hD P).trans
      (congrArg SSet.π₀.mk (σ_planePoint hn hgood h₀ hD R).symm))

/-- The cells of the two halves of a composite curve compose to that of its long side. -/
theorem planeHom_comp (T : PlaneCurve a ⦋2⦌) (hT : T.IsValid)
    (h : (planeFamily hn T hT f).IsRelativeTensorComposite) {C₂ C₀ C₁ : PlaneCurve a ⦋1⦌}
    {h₂ : C₂.IsValid} {h₀ : C₀.IsValid} (h₁ : C₁.IsValid)
    (R₂ : Canon.Planar.Curve.Restricts C₂ T (SimplexCategory.δ 2) (𝟙 _)
      (Canon.SegalGamma.ofSimplexHom (𝟙 ⦋a⦌)))
    (R₀ : Canon.Planar.Curve.Restricts C₀ T (SimplexCategory.δ 0) (𝟙 _)
      (Canon.SegalGamma.ofSimplexHom (𝟙 ⦋a⦌)))
    (R₁ : Canon.Planar.Curve.Restricts C₁ T (SimplexCategory.δ 1) (𝟙 _)
      (Canon.SegalGamma.ofSimplexHom (𝟙 ⦋a⦌)))
    {x y z : levelPoint (moritaPlane S n) a}
    {hx : edgeSource ((moritaPlane S n) _⦋a⦌) (planeEdge hn hgood f C₂ h₂) = x}
    {hy : edgeTarget ((moritaPlane S n) _⦋a⦌) (planeEdge hn hgood f C₂ h₂) = y}
    {hy' : edgeSource ((moritaPlane S n) _⦋a⦌) (planeEdge hn hgood f C₀ h₀) = y}
    {hz : edgeTarget ((moritaPlane S n) _⦋a⦌) (planeEdge hn hgood f C₀ h₀) = z} :
    ∃ (hx' : edgeSource ((moritaPlane S n) _⦋a⦌) (planeEdge hn hgood f C₁ h₁) = x)
      (hz' : edgeTarget ((moritaPlane S n) _⦋a⦌) (planeEdge hn hgood f C₁ h₁) = z),
      planeHom hn hgood h₂ hx hy ≫ planeHom hn hgood h₀ hy' hz =
        planeHom hn hgood h₁ hx' hz' := by
  let Z := (moritaPlane S n) _⦋a⦌
  let t := planeVertex hn hgood T hT f h
  have side : ∀ {C : PlaneCurve a ⦋1⦌} (hC : C.IsValid) (g : ⦋1⦌ ⟶ ⦋2⦌),
      Canon.Planar.Curve.Restricts C T g (𝟙 _) (Canon.SegalGamma.ofSimplexHom (𝟙 ⦋a⦌)) →
      (Z.map g.op).app (op ⦋0⦌) t = planeEdge hn hgood f C hC := fun {C} hC g R => by
    have h' := map_planeVertex hn hgood (f := f) (hC := hT) (hD := hC) (𝟙 ⦋a⦌) g R (h := h)
      (h' := isComposite_planeFamily hn C hC f le_rfl)
    rw [op_id, CategoryTheory.Functor.map_id] at h'
    exact h'
  have ends : ∀ (j : Fin 3) (q : Fin 2),
      (Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ q).op).app (op ⦋0⦌)
          ((Z.map (SimplexCategory.δ j).op).app (op ⦋0⦌) t) =
        (Z.map (SimplexCategory.const ⦋0⦌ ⦋2⦌
          ((SimplexCategory.δ j).toOrderHom q)).op).app (op ⦋0⦌) t := fun j q => by
    rw [← NatTrans.comp_app_apply, ← Functor.map_comp, ← op_comp, SimplexCategory.const_comp]
  have hx' : edgeSource Z (planeEdge hn hgood f C₁ h₁) = x := by
    rw [← hx, ← side h₁ _ R₁, ← side h₂ _ R₂]
    exact (ends 1 0).trans (ends 2 0).symm
  have hz' : edgeTarget Z (planeEdge hn hgood f C₁ h₁) = z := by
    rw [← hz, ← side h₁ _ R₁, ← side h₀ _ R₀]
    exact (ends 1 1).trans (ends 0 1).symm
  exact ⟨hx', hz', HoPoint.edgeHom_comp t (side h₂ _ R₂) (side h₀ _ R₀) (side h₁ _ R₁)
    _ _ _ _ _ _⟩

end HigherCat.Bridge
