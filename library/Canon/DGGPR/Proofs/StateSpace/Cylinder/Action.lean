/-
The projective action of mapping classes through mapping cylinders.
-/
import Canon.Lemmas.DGGPR.Operations.Gluing
import Canon.DGGPR.Proofs.StateSpace.Cylinder.Basic
import Canon.DGGPR.Proofs.StateSpace.Cylinder.Weight
import Canon.Surface.DehnTwist
import Canon.Surface.Wajnryb.Proofs.TwistTransport
import Mathlib.GroupTheory.Subgroup.Center

/-!
# Mapping classes act projectively through mapping cylinders

A symmetric monoidal functor on admissible decorated cobordisms gives each surface without marked
points a projective action of its mapping class group: the class of a diffeomorphism acts by the
image of its mapping cylinders.  We read it, inversely transposed, on a space identified with the
dual of the state space.  A diffeomorphism between two surfaces carries the action of the one to
that of the other, so the images of Dehn twists may be computed on one model.

## Main definitions

* `DGGPR.conjDual φ e`: the inverse transpose of `e` read through `φ`.
* `DGGPR.IsCylinderAction map S φ ρ`: `ρ` is the action through mapping cylinders.

## Main results

* `DGGPR.IsAdmissibleTQFT.exists_isCylinderAction`: the action exists.
* `DGGPR.IsAdmissibleTQFT.exists_isCylinderAction_transport`: it goes along diffeomorphisms.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory BordismB Set

noncomputable section

universe v u

namespace DGGPR

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {obj : DecoratedSurface C → FGModuleCat.{v} k}
  {map : ∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T),
    M.IsAdmissible → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {u : 𝟙_ (FGModuleCat.{v} k) ≅ obj DecoratedSurface.empty}
  {W : Type v} [AddCommGroup W] [Module k W]

/-- The inverse transpose of an automorphism, read through an identification of the dual. -/
def conjDual {A : FGModuleCat.{v} k} (φ : Module.Dual k A ≃ₗ[k] W) (e : A ≅ A) : W ≃ₗ[k] W :=
  φ.symm.trans ((FGModuleCat.isoToLinearEquiv e).symm.dualMap.trans φ)

/-- The inverse transpose of a composite is the composite of the inverse transposes. -/
theorem conjDual_trans {A : FGModuleCat.{v} k} (φ : Module.Dual k A ≃ₗ[k] W) (e₁ e₂ : A ≅ A) :
    conjDual φ (e₁ ≪≫ e₂) = conjDual φ e₂ * conjDual φ e₁ := by
  refine LinearEquiv.ext fun w => ?_
  change φ _ = φ ((FGModuleCat.isoToLinearEquiv e₂).symm.dualMap
    (φ.symm (φ ((FGModuleCat.isoToLinearEquiv e₁).symm.dualMap (φ.symm w)))))
  rw [φ.symm_apply_apply]
  rfl

/-- Automorphisms that differ by a scalar have one class modulo the centre. -/
theorem mk_eq_mk_of_forall_smul {a b : W ≃ₗ[k] W} (c : k) (h : ∀ w, b w = c • a w) :
    (QuotientGroup.mk a : (W ≃ₗ[k] W) ⧸ Subgroup.center (W ≃ₗ[k] W)) = QuotientGroup.mk b := by
  refine QuotientGroup.eq.2 (Subgroup.mem_center_iff.2 fun g => LinearEquiv.ext fun w => ?_)
  change g (a.symm (b w)) = a.symm (b (g w))
  simp [h]

/-- Proportional automorphisms have one class of inverse transposes. -/
theorem mk_conjDual_eq_of_smul {A : FGModuleCat.{v} k} (φ : Module.Dual k A ≃ₗ[k] W)
    {e e' : A ≅ A} {c : k} (hc : c ≠ 0) (h : e'.hom = c • e.hom) :
    (QuotientGroup.mk (conjDual φ e) : (W ≃ₗ[k] W) ⧸ Subgroup.center (W ≃ₗ[k] W)) =
      QuotientGroup.mk (conjDual φ e') := by
  refine mk_eq_mk_of_forall_smul c⁻¹ fun w => ?_
  change φ _ = c⁻¹ • φ _
  rw [← map_smul]
  refine congrArg φ (LinearMap.ext fun x => ?_)
  change φ.symm w ((FGModuleCat.isoToLinearEquiv e').symm x) =
    c⁻¹ • φ.symm w ((FGModuleCat.isoToLinearEquiv e).symm x)
  rw [← map_smul]
  refine congrArg (φ.symm w) ((LinearEquiv.symm_apply_eq _).2 ?_)
  have h' : ∀ y, FGModuleCat.isoToLinearEquiv e' y =
      c • FGModuleCat.isoToLinearEquiv e y := fun y =>
    congrArg (fun F : A ⟶ A => F.hom.hom y) h
  rw [h', map_smul, LinearEquiv.apply_symm_apply, smul_smul, mul_inv_cancel₀ hc, one_smul]

variable (map) in
/-- `ρ` is the action of the mapping classes through their mapping cylinders: the class of a
diffeomorphism is the inverse transpose of the image of each of its admissible cylinders, up to
scalars. -/
def IsCylinderAction (S : DecoratedSurface C) (φ : Module.Dual k (obj S) ≃ₗ[k] W)
    (ρ : Surface.Mod S.surface.orientation (∅ : Set S.surface.carrier) →*
      (W ≃ₗ[k] W) ⧸ Subgroup.center (W ≃ₗ[k] W)) : Prop :=
  ∀ (f : Diffeomorph (𝓡 2) (𝓡 2) S.surface.carrier S.surface.carrier ∞)
    (hf : f.toHomeomorph ∈ Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier))
    (M : DecoratedCobordism S S) (h : M.IsAdmissible), M.IsMappingCylinder f →
      ∃ e : obj S ≅ obj S, e.hom = map M h ∧
        ρ (QuotientGroup.mk ⟨f.toHomeomorph, hf⟩) = QuotientGroup.mk (conjDual φ e)

section Cylinders

variable {S T U : DecoratedSurface C}

/-- **Mapping cylinders compose up to a scalar.** -/
theorem IsAdmissibleTQFT.exists_smul_cylinder_trans (htq : IsAdmissibleTQFT obj map μ u)
    {f : Diffeomorph (𝓡 2) (𝓡 2) S.surface.carrier T.surface.carrier ∞}
    (hf : S.surface.orientation.Preserves T.surface.orientation f)
    (hfm : MarkedPoint.map f '' S.marks = T.marks)
    {g : Diffeomorph (𝓡 2) (𝓡 2) T.surface.carrier U.surface.carrier ∞}
    (hg : T.surface.orientation.Preserves U.surface.orientation g)
    (hgm : MarkedPoint.map g '' T.marks = U.marks)
    {A : DecoratedCobordism S T} (hA : A.IsMappingCylinder f)
    {B : DecoratedCobordism T U} (hB : B.IsMappingCylinder g)
    {Y : DecoratedCobordism S U} (hY : Y.IsMappingCylinder (f.trans g)) :
    ∃ c : k, c ≠ 0 ∧
      map Y hY.isAdmissible = c • (map A hA.isAdmissible ≫ map B hB.isAdmissible) := by
  obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isGluing A B
  have hXa := hX.isAdmissible hA.isAdmissible hB.isAdmissible
  rw [← htq.map_comp A B X hA.isAdmissible hB.isAdmissible hXa hX]
  refine htq.exists_map_eq_smul X Y hXa hY.isAdmissible ?_
  have hw : Y.weight = 0 := by
    obtain ⟨_, _, _, hw⟩ := hY
    exact hw
  rw [hw]
  exact (DecoratedCobordism.IsMappingCylinder.of_isGluing hf hfm hA hg hgm hB hX).isDiffeomorphic hY

/-- The image of a mapping cylinder is an isomorphism. -/
theorem IsAdmissibleTQFT.exists_iso_cylinder (htq : IsAdmissibleTQFT obj map μ u)
    (hS : S.marks = ∅) (hT : T.marks = ∅)
    {f : Diffeomorph (𝓡 2) (𝓡 2) S.surface.carrier T.surface.carrier ∞}
    (hf : S.surface.orientation.Preserves T.surface.orientation f)
    {A : DecoratedCobordism S T} (hA : A.IsMappingCylinder f) :
    ∃ e : obj S ≅ obj T, e.hom = map A hA.isAdmissible := by
  have hf' := BordismB.preserves_symm f hf
  obtain ⟨B, -, hB⟩ :=
    DecoratedCobordism.exists_isMappingCylinder_of_marks_eq_empty hT hS f.symm hf'
  obtain ⟨I, -, hI⟩ := DecoratedCobordism.exists_isMappingCylinder_of_marks_eq_empty hS hS
    (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) S.surface.orientation.preserves_diffeomorph_refl
  obtain ⟨J, -, hJ⟩ := DecoratedCobordism.exists_isMappingCylinder_of_marks_eq_empty hT hT
    (Diffeomorph.refl (𝓡 2) T.surface.carrier ∞) T.surface.orientation.preserves_diffeomorph_refl
  obtain ⟨c, -, hc⟩ := htq.exists_smul_cylinder_trans hf (MarkedPoint.image_map_of_eq_empty _ hS hT)
    hf' (MarkedPoint.image_map_of_eq_empty _ hT hS) hA hB
    (Y := I) (f.self_trans_symm.symm ▸ hI)
  obtain ⟨d, -, hd⟩ := htq.exists_smul_cylinder_trans hf'
    (MarkedPoint.image_map_of_eq_empty _ hT hS)
    hf (MarkedPoint.image_map_of_eq_empty _ hS hT) hB hA
    (Y := J) (f.symm_trans_self.symm ▸ hJ)
  rw [htq.map_id S I _ hI] at hc
  rw [htq.map_id T J _ hJ] at hd
  refine ⟨⟨map A hA.isAdmissible, c • map B hB.isAdmissible, ?_, ?_⟩, rfl⟩
  · rw [Linear.comp_smul, hc]
  · have hL : (d • map B hB.isAdmissible) ≫ map A hA.isAdmissible = 𝟙 (obj T) := by
      rw [Linear.smul_comp, hd]
    have hR : map A hA.isAdmissible ≫ (c • map B hB.isAdmissible) = 𝟙 (obj S) := by
      rw [Linear.comp_smul, hc]
    have heq : d • map B hB.isAdmissible = c • map B hB.isAdmissible := by
      rw [← Category.comp_id (d • map B hB.isAdmissible), ← hR, ← Category.assoc, hL,
        Category.id_comp]
    rw [← heq, hL]

end Cylinders

section Action

variable {S T : DecoratedSurface C}

/-- A member of the group of diffeomorphisms of a surface, as a diffeomorphism. -/
def surfaceDiffeo (f : Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier)) :
    Diffeomorph (𝓡 2) (𝓡 2) S.surface.carrier S.surface.carrier ∞ where
  toEquiv := (f : S.surface.carrier ≃ₜ S.surface.carrier).toEquiv
  contMDiff_toFun := Surface.contMDiff_of_mem_diffeoGroup f.2
  contMDiff_invFun := Surface.contMDiff_symm_of_mem_diffeoGroup f.2

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A member of the group of diffeomorphisms of a surface preserves the orientation. -/
theorem preserves_surfaceDiffeo
    (f : Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier)) :
    S.surface.orientation.Preserves S.surface.orientation (surfaceDiffeo f) :=
  f.2.1.1.2.2

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A product is the composite, the right factor acting first. -/
theorem surfaceDiffeo_mul
    (f g : Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier)) :
    surfaceDiffeo (f * g) = (surfaceDiffeo g).trans (surfaceDiffeo f) :=
  Diffeomorph.ext fun _ => rfl

/-- A mapping cylinder of a diffeomorphism is one of every isotopic diffeomorphism. -/
theorem isMappingCylinder_of_isotopic (hS : S.marks = ∅)
    {f g : Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier)}
    (h : Surface.SmoothIsotopicThrough (𝓡 2)
      (Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier))
      (f : S.surface.carrier ≃ₜ S.surface.carrier) g)
    {M : DecoratedCobordism S S} (hM : M.IsMappingCylinder (surfaceDiffeo f)) :
    M.IsMappingCylinder (surfaceDiffeo g) := by
  obtain ⟨F, hF, hs, h0, h1⟩ := h
  let H : ℝ → Diffeomorph (𝓡 2) (𝓡 2) S.surface.carrier S.surface.carrier ∞ :=
    fun t => surfaceDiffeo (⟨F t, hF t⟩ * f⁻¹)
  have hH0 : ∀ x, H 0 x = x := fun x => by
    change F 0 ((f : S.surface.carrier ≃ₜ S.surface.carrier).symm x) = x
    rw [h0, Homeomorph.apply_symm_apply]
  have hH1 : (surfaceDiffeo f).trans (H 1) = surfaceDiffeo g := Diffeomorph.ext fun x => by
    change F 1 ((f : S.surface.carrier ≃ₜ S.surface.carrier).symm
      ((f : S.surface.carrier ≃ₜ S.surface.carrier) x)) = _
    rw [h1, Homeomorph.symm_apply_apply]
    rfl
  exact hH1 ▸ hM.trans_isotopy hS H (hs.comp (contMDiff_fst.prodMk
    ((Surface.contMDiff_symm_of_mem_diffeoGroup f.2).comp contMDiff_snd))) hH0

/-- **Mapping classes act projectively through mapping cylinders.** -/
theorem IsAdmissibleTQFT.exists_isCylinderAction (htq : IsAdmissibleTQFT obj map μ u)
    (hS : S.marks = ∅) (φ : Module.Dual k (obj S) ≃ₗ[k] W) :
    ∃ ρ, IsCylinderAction map S φ ρ := by
  have hcyl : ∀ f : Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier),
      ∃ (M : DecoratedCobordism S S) (h : M.IsMappingCylinder (surfaceDiffeo f))
        (e : obj S ≅ obj S), e.hom = map M h.isAdmissible := fun f => by
    obtain ⟨M, -, hM⟩ := DecoratedCobordism.exists_isMappingCylinder_of_marks_eq_empty hS hS
      (surfaceDiffeo f) (preserves_surfaceDiffeo f)
    obtain ⟨e, he⟩ := htq.exists_iso_cylinder hS hS (preserves_surfaceDiffeo f) hM
    exact ⟨M, hM, e, he⟩
  choose M hM e he using hcyl
  let ρ₀ := fun f => (QuotientGroup.mk (conjDual φ (e f)) :
    (W ≃ₗ[k] W) ⧸ Subgroup.center (W ≃ₗ[k] W))
  have hmul : ∀ f g, ρ₀ (f * g) = ρ₀ f * ρ₀ g := fun f g => by
    obtain ⟨c, hc0, hc⟩ := htq.exists_smul_cylinder_trans (preserves_surfaceDiffeo g)
      (MarkedPoint.image_map_of_eq_empty _ hS hS) (preserves_surfaceDiffeo f)
      (MarkedPoint.image_map_of_eq_empty _ hS hS) (hM g) (hM f) (surfaceDiffeo_mul f g ▸ hM (f * g))
    rw [← he, ← he, ← he] at hc
    calc ρ₀ (f * g) = QuotientGroup.mk (conjDual φ (e g ≪≫ e f)) :=
          (mk_conjDual_eq_of_smul φ hc0 hc).symm
      _ = ρ₀ f * ρ₀ g := by rw [conjDual_trans]; rfl
  have hiso : ∀ f g : Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier),
      Surface.SmoothIsotopicThrough (𝓡 2)
      (Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier))
      (f : S.surface.carrier ≃ₜ S.surface.carrier) g → ρ₀ f = ρ₀ g := fun f g hfg => by
    have h := htq.map_congr _ _ (hM f).isAdmissible (hM g).isAdmissible
      ((isMappingCylinder_of_isotopic hS hfg (hM f)).isDiffeomorphic (hM g))
    rw [← he, ← he] at h
    exact congrArg (fun e => QuotientGroup.mk (conjDual φ e)) (Iso.ext h)
  let R : Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier) →*
      (W ≃ₗ[k] W) ⧸ Subgroup.center (W ≃ₗ[k] W) := MonoidHom.mk' ρ₀ hmul
  refine ⟨QuotientGroup.lift (Surface.smoothIsotopicToOne _ _) R fun f hf =>
    (hiso f 1 hf).trans R.map_one, fun f hf M' h hM' => ?_⟩
  have hd : surfaceDiffeo (S := S) ⟨f.toHomeomorph, hf⟩ = f := Diffeomorph.ext fun _ => rfl
  exact ⟨e ⟨f.toHomeomorph, hf⟩, (he _).trans
    (htq.map_congr _ _ _ h ((hd ▸ hM ⟨f.toHomeomorph, hf⟩).isDiffeomorphic hM')), rfl⟩

/-- **The action goes along diffeomorphisms.** If `D` is an orientation-preserving diffeomorphism
from `S` to `T`, an action on `S` gives one on `T` with the same images of the Dehn twists about
corresponding curves. -/
theorem IsAdmissibleTQFT.exists_isCylinderAction_transport (htq : IsAdmissibleTQFT obj map μ u)
    (hS : S.marks = ∅) (hT : T.marks = ∅)
    (D : Diffeomorph (𝓡 2) (𝓡 2) S.surface.carrier T.surface.carrier ∞)
    (hD : S.surface.orientation.Preserves T.surface.orientation D)
    {φ : Module.Dual k (obj S) ≃ₗ[k] W}
    {ρ : Surface.Mod S.surface.orientation (∅ : Set S.surface.carrier) →*
      (W ≃ₗ[k] W) ⧸ Subgroup.center (W ≃ₗ[k] W)} (hρ : IsCylinderAction map S φ ρ) :
    ∃ φ' ρ', IsCylinderAction map T φ' ρ' ∧
      ∀ (γ : Set S.surface.carrier) (A : (W ≃ₗ[k] W) ⧸ Subgroup.center (W ≃ₗ[k] W)),
        (∃ s, Surface.IsDehnTwist S.surface.orientation ∅ γ s) →
        (∀ s, Surface.IsDehnTwist S.surface.orientation ∅ γ s → ρ s = A) →
        (∃ s, Surface.IsDehnTwist T.surface.orientation ∅ (D '' γ) s) ∧
          ∀ s, Surface.IsDehnTwist T.surface.orientation ∅ (D '' γ) s → ρ' s = A := by
  obtain ⟨MD, -, hMD⟩ := DecoratedCobordism.exists_isMappingCylinder_of_marks_eq_empty hS hT D hD
  obtain ⟨d, hd⟩ := htq.exists_iso_cylinder hS hT hD hMD
  obtain ⟨ρ', hρ'⟩ :=
    htq.exists_isCylinderAction hT ((FGModuleCat.isoToLinearEquiv d).dualMap.trans φ)
  refine ⟨_, ρ', hρ', fun γ A hex hA => ⟨?_, fun s hs => ?_⟩⟩
  · obtain ⟨s, hs⟩ := hex
    obtain ⟨f, f', -, -, hf'⟩ := Surface.exists_isDehnTwist_image D hD hs
    exact ⟨_, hf'⟩
  · obtain ⟨g, f, rfl, hfg, htw⟩ :=
      Surface.exists_isDehnTwist_image D.symm (BordismB.preserves_symm D hD) hs
    rw [image_image] at htw
    simp only [Diffeomorph.symm_apply_apply, image_id'] at htw
    rw [← hA _ htw]
    obtain ⟨Mg, -, hMg⟩ := DecoratedCobordism.exists_isMappingCylinder_of_marks_eq_empty hT hT
      (surfaceDiffeo g) (preserves_surfaceDiffeo g)
    obtain ⟨Mf, -, hMf⟩ := DecoratedCobordism.exists_isMappingCylinder_of_marks_eq_empty hS hS
      (surfaceDiffeo f) (preserves_surfaceDiffeo f)
    obtain ⟨eg, heg, hρg⟩ := hρ' (surfaceDiffeo g) g.2 Mg hMg.isAdmissible hMg
    obtain ⟨ef, hef, hρf⟩ := hρ (surfaceDiffeo f) f.2 Mf hMf.isAdmissible hMf
    have hsq : (surfaceDiffeo f).trans D = D.trans (surfaceDiffeo g) := Diffeomorph.ext fun x => by
      change D ((f : S.surface.carrier ≃ₜ S.surface.carrier) x) = _
      rw [hfg]
      exact D.apply_symm_apply _
    obtain ⟨Y, -, hY⟩ := DecoratedCobordism.exists_isMappingCylinder_of_marks_eq_empty hS hT
      (D.trans (surfaceDiffeo g)) (hD.diffeomorph_trans (preserves_surfaceDiffeo g))
    obtain ⟨a, ha0, ha⟩ :=
      htq.exists_smul_cylinder_trans hD (MarkedPoint.image_map_of_eq_empty _ hS hT)
        (preserves_surfaceDiffeo g) (MarkedPoint.image_map_of_eq_empty _ hT hT) hMD hMg hY
    obtain ⟨b, hb0, hb⟩ :=
      htq.exists_smul_cylinder_trans (preserves_surfaceDiffeo f)
        (MarkedPoint.image_map_of_eq_empty _ hS hS) hD
        (MarkedPoint.image_map_of_eq_empty _ hS hT) hMf hMD (hsq ▸ hY)
    dsimp only at heg hef
    rw [← hd, ← heg] at ha
    rw [← hd, ← hef, ha] at hb
    have hc : ef.hom = (b⁻¹ * a) • (d ≪≫ eg ≪≫ d.symm).hom := by
      have h1 := congrArg (fun F => b⁻¹ • (F ≫ d.inv)) hb
      simp only [Linear.smul_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id, smul_smul,
        inv_mul_cancel₀ hb0, one_smul] at h1
      exact h1.symm
    change ρ' (QuotientGroup.mk g) = ρ (QuotientGroup.mk f)
    refine hρg.trans (Eq.trans ?_ hρf.symm)
    rw [← mk_conjDual_eq_of_smul φ (mul_ne_zero (inv_ne_zero hb0) ha0) hc]
    rfl

end Action

end DGGPR

end
