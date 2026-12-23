/-
The loops of the anomaly realise the functions of the circle.
-/
import Canon.Lemmas.BordismPresentation.Signature.Proofs.AnomalyLoop
import Canon.Lemmas.BordismPresentation.Signature.Shift.Loops
import Canon.Lemmas.BordismPresentation.Signature.ShiftExact.Realises

/-!
# The anomaly realises the shifts of the circle

In a comparison of models of the braided presentation, where the anomaly on the cylinder shifts
the connected circle by a unit, every integer function of the components of the circle is the
shift of the image of a loop of the anomaly: the anomaly of the inverse twist shifts by the
opposite, and shifts add.

## Main results

* `BordismPresentation.Signature.exists_anomalyLoop_isSeamShift`.
-/

open scoped CategoryTheory.Prod
open CategoryTheory Bicategory Set TopologicalSpace

noncomputable section

universe w v u₁ u

namespace BordismPresentation.Signature

open BordismB BordismB.CSig BordismB.TwoBordism Planar RibbonGen₁ RibbonGen₂

variable {B : Bordism.ComponentwiseSignatureBordismBicategory}
  {N : SymMonBicat.{w, v, u₁}} {φ : braidedPresentation.{u}.Model N}
  {ψ : braidedPresentation.{u}.Model B.toSymMonBicat}

/-- The anomaly of the inverse twist shifts by the opposite. -/
theorem isSeamShift_inverseAnomalyCylinder (hdet : ∀ A A', WeightsDetermine A A')
    (hloc : ∀ A A', GluingLocality A A') (hall : ∀ A A', HasAllShifts A A')
    {s : ConnectedComponents (B.hom (𝟙 (ψ.obj ⟨⟩))).bordism.carrier →₀ ℤ}
    (hξ : IsSeamShift (B.hom₂ (ψ.paragraph anomalyCylinder)) s) :
    IsSeamShift (B.hom₂ (ψ.paragraph inverseAnomalyCylinder)) (-s) := by
  obtain ⟨κ, hκ⟩ := exists_seamShiftCell hall (𝟙 (ψ.obj ⟨⟩)) (-s)
  have h := hξ.comp hdet hloc hall hκ
  have hone : ψ.paragraph anomalyCylinder ≫ κ = 𝟙 _ :=
    IsSeamShift.unique hdet hloc hall
      ((congrArg (IsSeamShift _) (add_neg_cancel s)).mp h) (isSeamShift_id _)
  have hinv : ψ.paragraph inverseAnomalyCylinder ≫ ψ.paragraph anomalyCylinder = 𝟙 _ := by
    obtain ⟨h₁, h₂⟩ := paragraph_anomalyCylinder ψ
    rw [h₁, h₂]
    exact (bubble_twistInv_comp_bubble_twist (isModular_braidedData ψ)).1
  have he : κ = ψ.paragraph inverseAnomalyCylinder := by
    exact ((congrArg (· ≫ κ) hinv).trans (Category.id_comp κ)).symm.trans
      ((Category.assoc _ _ _).trans ((congrArg (ψ.paragraph inverseAnomalyCylinder ≫ ·) hone).trans
        (Category.comp_id _)))
  exact he ▸ hκ

/-- **The loops of the anomaly realise every function of the circle**, where the anomaly on the
cylinder shifts it by a unit. -/
theorem exists_anomalyLoop_isSeamShift (hdet : ∀ A A', WeightsDetermine A A')
    (hloc : ∀ A A', GluingLocality A A') (hall : ∀ A A', HasAllShifts A A')
    (π : ModelComparison φ ψ) (hφ : IsParagraphFull φ)
    [PreconnectedSpace (B.obj (ψ.obj ⟨⟩)).manifold.carrier]
    {c : ConnectedComponents (B.obj (ψ.obj ⟨⟩)).manifold.carrier} {n : ℤ} (hn : IsUnit n)
    (hξ : IsSeamShift (B.hom₂ (ψ.paragraph anomalyCylinder))
      (pushComponents (continuous_inPoint (B.hom (𝟙 (ψ.obj ⟨⟩)))) (Finsupp.single c n))) :
    ∀ (x : braidedPresentation.{u}.gen₀)
      (u : ConnectedComponents (B.obj (ψ.obj x)).manifold.carrier →₀ ℤ),
      ∃ l ∈ anomalyLoops φ x, IsSeamShift
        (B.hom₂ (π.map (f := .word (.sym (.id (.of x)))) (g := .word (.sym (.id (.of x)))) l))
        (pushComponents (continuous_inPoint (B.hom (𝟙 (ψ.obj x)))) u) := by
  rintro ⟨⟩ u
  have hξ' := isSeamShift_inverseAnomalyCylinder hdet hloc hall hξ
  have key : ∀ k : ℤ, ∃ l ∈ anomalyLoops φ ⟨⟩, IsSeamShift
      (B.hom₂ (π.map (f := one A) (g := one A) l))
      (pushComponents (continuous_inPoint (B.hom (𝟙 (ψ.obj ⟨⟩)))) (Finsupp.single c (k * n))) := by
    have step : ∀ (p : Paragraph RibbonGen₂.{u} (one A) (one A)) (k m : ℤ),
        φ.paragraph p ∈ anomalyLoops φ ⟨⟩ →
        IsSeamShift (B.hom₂ (ψ.paragraph p))
          (pushComponents (continuous_inPoint (B.hom (𝟙 (ψ.obj ⟨⟩)))) (Finsupp.single c m)) →
        (∃ l ∈ anomalyLoops φ ⟨⟩, IsSeamShift (B.hom₂ (π.map (f := one A) (g := one A) l))
          (pushComponents (continuous_inPoint (B.hom (𝟙 (ψ.obj ⟨⟩)))) (Finsupp.single c k))) →
        ∃ l ∈ anomalyLoops φ ⟨⟩, IsSeamShift (B.hom₂ (π.map (f := one A) (g := one A) l))
          (pushComponents (continuous_inPoint (B.hom (𝟙 (ψ.obj ⟨⟩))))
            (Finsupp.single c (k + m))) := by
      rintro p k m hp hpm ⟨l, hl, hlk⟩
      refine ⟨_, (isLoopFamily_anomalyLoops φ).comp_mem ⟨⟩ l hl _ hp, ?_⟩
      refine (congrArg (fun κ => IsSeamShift (B.hom₂ κ) _) ((π.map_comp hφ (f := one A)
        (g := one A) (h := one A) l (φ.paragraph p)).trans
          (congrArg (π.map (f := one A) (g := one A) l ≫ ·) (π.map_paragraph p)))).mpr ?_
      exact (congrArg (IsSeamShift _) ((congrArg (pushComponents _)
        (Finsupp.single_add c k m)).trans
        (pushComponents_add _ _ _))).mpr (hlk.comp hdet hloc hall hpm)
    intro k
    induction k using Int.induction_on with
    | zero =>
      refine ⟨𝟙 _, (isLoopFamily_anomalyLoops φ).id_mem ⟨⟩, ?_⟩
      refine (congrArg (fun κ => IsSeamShift (B.hom₂ κ) _) (π.map_id (one A))).mpr ?_
      rw [zero_mul, Finsupp.single_zero]
      exact (congrArg (IsSeamShift _) (pushComponents_zero _)).mpr (isSeamShift_id _)
    | succ i ih =>
      rw [add_mul, one_mul]
      exact step anomalyCylinder _ _ (anomalyCylinder_mem φ).1 hξ ih
    | pred i ih =>
      rw [sub_mul, one_mul, sub_eq_add_neg]
      refine step inverseAnomalyCylinder _ _ (anomalyCylinder_mem φ).2 ?_ ih
      exact (congrArg (IsSeamShift _) ((congrArg (pushComponents _) (Finsupp.single_neg c n)).trans
        (map_neg (Finsupp.mapDomain.addMonoidHom
          (continuous_inPoint (B.hom (𝟙 (ψ.obj ⟨⟩)))).connectedComponentsMap) _))).mpr hξ'
  obtain ⟨l, hl, hlu⟩ := key (u c * n)
  refine ⟨l, hl, ?_⟩
  have hu : u = Finsupp.single c (u c * n * n) := by
    rw [mul_assoc, Int.isUnit_mul_self hn, mul_one]
    refine Finsupp.ext fun d => ?_
    obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe d
    have hqp := ConnectedComponents.coe_eq_coe'.2
      (PreconnectedSpace.connectedComponent_eq_univ p ▸ mem_univ q : q ∈ connectedComponent p)
    rw [hqp, Finsupp.single_eq_same]
  rw [hu]
  exact hlu

end BordismPresentation.Signature

end
