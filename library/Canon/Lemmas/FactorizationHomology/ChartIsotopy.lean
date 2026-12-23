/-
Charts of an oriented surface with the same centre are isotopic.
-/
import Canon.Lemmas.FactorizationHomology.PlaneJacobian
import Canon.Lemmas.FactorizationHomology.PlaneMap
import Canon.Lemmas.FactorizationHomology.PlaneShrink
import Canon.Lemmas.FactorizationHomology.SurfaceFactor
import Canon.Lemmas.Surface.PlaneIsotopy

/-!
# Charts with the same centre

An oriented embedding `f` of the plane in itself that fixes the origin is joined to the identity
through such embeddings: the maps `x ↦ t⁻¹ • f (t • x)` lead to the differential of `f` at the
origin, and this is joined to the identity through linear maps of positive determinant.  So two
charts of a surface with the same centre are joined through charts with that centre.

* `FactorizationHomology.Surface.joinedIn_id_of_map_origin`: embeddings of the plane in itself.
* `FactorizationHomology.Surface.joinedIn_of_map_origin_eq`: charts of a surface.
-/

universe u

open scoped Manifold ContDiff Topology
open CategoryTheory

noncomputable section

namespace FactorizationHomology.Surface

/-- An oriented embedding of the plane in itself is, in the coordinates of `ℝ²`, a smooth
injective map with positive Jacobian determinant. -/
theorem exists_eq_planeHom (f : Surface.plane.{u} false ⟶ Surface.plane.{u} false) :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (hF : ContDiff ℝ ∞ F)
      (hinj : Function.Injective F) (hdet : _), f = planeHom F hF hinj hdet := by
  let g : ModelDisk.{u} (Orthant ∅) → ModelDisk.{u} (Orthant ∅) := Hom.toContinuousMap f
  have hg : IsLocalDiffeomorph (orthantCorners ∅) (orthantCorners ∅) ∞ g :=
    (Hom.isEmbedding f).2
  let F := fun x => ModelDisk.toPlane (g (ModelDisk.ofPlane.{u} x))
  have hF : ContDiff ℝ ∞ F := contMDiff_iff_contDiff.1 ((ModelDisk.contMDiff_toPlane ∞).comp
    (hg.contMDiff.comp (ModelDisk.contMDiff_ofPlane ∞)))
  have hgF : g = ModelDisk.planeMap F := rfl
  refine ⟨F, hF, fun x y h => ?_, fun p => ?_, Subtype.ext (ContinuousMap.ext fun x => rfl)⟩
  · exact congrArg ModelDisk.toPlane (Hom.injective f (congrArg ModelDisk.ofPlane h))
  · have h : 0 < (mfderiv (orthantCorners ∅) (orthantCorners ∅) g (ModelDisk.ofPlane p)).det :=
      det_mfderiv_pos false f (ModelDisk.ofPlane p)
    rw [hgF, ModelDisk.mfderiv_planeMap (hF.of_le (by simp))] at h
    exact h

/-- A continuous family of smooth injective maps of `ℝ²` that fix the origin and have positive
Jacobian determinants joins its members through embeddings that fix the origin. -/
private theorem joinedIn_planeHom
    {G : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hG : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 2) => G q.1 q.2)
    (hdet : ∀ t p, 0 < LinearMap.det
      (fderiv ℝ (G t) p : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)))
    (hinj : ∀ t, Function.Injective (G t)) (h0 : ∀ t, G t 0 = 0)
    {F₀ F₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (e₀ : G 0 = F₀) (e₁ : G 1 = F₁)
    (h₀ h₀' h₀'' h₁ h₁' h₁'') :
    JoinedIn {g | Hom.toContinuousMap g (ModelDisk.ofPlane.{u} 0) = ModelDisk.ofPlane 0}
      (planeHom F₀ h₀ h₀' h₀'') (planeHom F₁ h₁ h₁' h₁'') := by
  subst e₀ e₁
  have hc := continuous_planeHom.{u} G
    (fun t => hG.comp (contDiff_const.prodMk contDiff_id)) hinj hdet hG.continuous
  exact ⟨⟨⟨_, hc.comp continuous_subtype_val⟩, rfl, rfl⟩,
    fun t => congrArg ModelDisk.ofPlane (h0 t)⟩

/-- An oriented embedding of the plane in itself that fixes the origin is joined to the identity
through such embeddings. -/
theorem joinedIn_id_of_map_origin {f : Surface.plane.{u} false ⟶ Surface.plane.{u} false}
    (h : Hom.toContinuousMap f (ModelDisk.ofPlane 0) = ModelDisk.ofPlane 0) :
    JoinedIn {g | Hom.toContinuousMap g (ModelDisk.ofPlane.{u} 0) = ModelDisk.ofPlane 0}
      f (𝟙 _) := by
  obtain ⟨F, hF, hinj, hdet, rfl⟩ := exists_eq_planeHom f
  have h0 : F 0 = 0 := congrArg ModelDisk.toPlane h
  obtain ⟨A, hA, hAs, hA0, hA1⟩ := Surface.Plane.exists_linear_family (fderiv ℝ F 0) (hdet 0)
  have hAi (t : ℝ) := (ModelDisk.bijective_of_det_ne_zero _ (hA t).ne').injective
  have hAd (t : ℝ) (p) : 0 < LinearMap.det (fderiv ℝ (A t) p :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
    rw [ContinuousLinearMap.fderiv]
    exact hA t
  let R : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun t x => Hadamard.meanFDeriv F (t • x) x
  have hR0 : R 0 = A 0 := funext fun x => by
    simp only [R, zero_smul, Hadamard.meanFDeriv_zero, hA0]
  have hRt {t : ℝ} (ht : t ≠ 0) : R t = fun x => t⁻¹ • F (t • x) :=
    funext (Hadamard.meanFDeriv_smul_apply hF h0 ht)
  have hRi (t : ℝ) : Function.Injective (R t) := by
    obtain rfl | ht := eq_or_ne t 0
    · exact hR0 ▸ hAi 0
    · exact hRt ht ▸ ((smul_right_injective _ (inv_ne_zero ht)).comp hinj).comp
        (smul_right_injective _ ht)
  have hRd (t : ℝ) (x) : fderiv ℝ (R t) x = fderiv ℝ F (t • x) := by
    obtain rfl | ht := eq_or_ne t 0
    · rw [hR0, zero_smul, ContinuousLinearMap.fderiv, hA0]
    · have hd := (((hF.differentiable (by simp) (t • x)).hasFDerivAt).comp x
        ((hasFDerivAt_id x).const_smul t)).const_smul t⁻¹
      rw [hRt ht]
      refine hd.fderiv.trans (ContinuousLinearMap.ext fun v => ?_)
      simp [smul_smul, inv_mul_cancel₀ ht]
  have h₁ := joinedIn_planeHom.{u} (Hadamard.contDiff_meanFDeriv_smul_apply hF)
    (fun t p => (hRd t p).symm ▸ hdet _) hRi (fun t => map_zero _) hR0
    ((hRt one_ne_zero).trans (by simp)) (A 0).contDiff (hAi 0) (hAd 0) hF hinj hdet
  have h₂ := joinedIn_planeHom.{u} hAs hAd hAi (fun t => map_zero _) rfl (congrArg _ hA1)
    (A 0).contDiff (hAi 0) (hAd 0) contDiff_id Function.injective_id PlaneMap.det_fderiv_id_pos
  exact h₁.symm.trans h₂

/-- An embedding of the plane in itself that fixes the origin, followed by a chart, is joined to
that chart through charts with the same centre. -/
private theorem joinedIn_comp {S : Surface.{u} false} (e : Surface.plane.{u} false ⟶ S)
    {f : Surface.plane.{u} false ⟶ Surface.plane.{u} false}
    (h : Hom.toContinuousMap f (ModelDisk.ofPlane 0) = ModelDisk.ofPlane 0) :
    JoinedIn {g | Hom.toContinuousMap g (ModelDisk.ofPlane.{u} 0) =
      Hom.toContinuousMap e (ModelDisk.ofPlane 0)} (f ≫ e) e := by
  have := (joinedIn_id_of_map_origin h).map (f := (· ≫ e))
    ((Surface.continuous_comp false _ _ S).comp (continuous_id.prodMk continuous_const))
  rw [Category.id_comp] at this
  refine this.mono ?_
  rintro _ ⟨g, hg, rfl⟩
  exact congrArg (Hom.toContinuousMap e) hg

/-- Charts of a surface with the same centre are joined through charts with that centre. -/
theorem joinedIn_of_map_origin_eq {S : Surface.{u} false} {e e' : Surface.plane.{u} false ⟶ S}
    (h : Hom.toContinuousMap e (ModelDisk.ofPlane 0) =
      Hom.toContinuousMap e' (ModelDisk.ofPlane 0)) :
    JoinedIn {g | Hom.toContinuousMap g (ModelDisk.ofPlane.{u} 0) =
      Hom.toContinuousMap e (ModelDisk.ofPlane 0)} e e' := by
  obtain ⟨j, hj, hr⟩ := exists_hom_plane_map_origin
    ((Hom.isOpenEmbedding e).isOpen_range.preimage (Hom.toContinuousMap e').continuous)
    (x := ModelDisk.ofPlane 0) ⟨_, h⟩
  obtain ⟨f, hf⟩ := exists_comp_eq_of_range_subset e (j ≫ e') (by
    rintro _ ⟨x, rfl⟩
    exact hr ⟨x, rfl⟩)
  have hf0 : Hom.toContinuousMap f (ModelDisk.ofPlane 0) = ModelDisk.ofPlane 0 :=
    Hom.injective e ((congrArg (fun g => Hom.toContinuousMap g (ModelDisk.ofPlane 0)) hf).trans
      ((congrArg (Hom.toContinuousMap e') hj).trans h.symm))
  have h₁ := joinedIn_comp e hf0
  have h₂ := joinedIn_comp e' hj
  rw [hf] at h₁
  rw [← h] at h₂
  exact h₁.symm.trans h₂

end FactorizationHomology.Surface
