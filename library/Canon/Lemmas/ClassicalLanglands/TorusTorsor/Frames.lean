import Canon.Lemmas.ClassicalLanglands.TorusTorsor.OpenGlue
import Canon.Lemmas.ClassicalLanglands.TorusTorsor.Translation
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

/-!
# Torsors with equal transition functions are isomorphic

Two torsors on a scheme over `B` with local sections on the same open cover, whose transition
functions agree, are isomorphic by a unique equivariant isomorphism matching the sections.

## Main results

* `AlgebraicGeometry.exists_hom_of_frames`: the equivariant morphism.
* `AlgebraicGeometry.exists_iso_of_frames`: it is an isomorphism.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace
open scoped MonObj

noncomputable section

namespace AlgebraicGeometry

variable {B : Scheme.{u}} {G X P P' : Over B} [GrpObj G] [RightActObj G P] [RightActObj G P']
  {π : P ⟶ X} {π' : P' ⟶ X}
  {I : Type*} {U : I → X.left.Opens}
  (hP : IsPullback (RightActObj.act (M := G) (X := P)) (fst P G) π π)
  {σ : ∀ i, openOver (U i) ⟶ P} {σ' : ∀ i, openOver (U i) ⟶ P'}

/-- The compatibility of two families of frames: their transition functions agree. -/
def FramesAgree (σ : ∀ i, openOver (U i) ⟶ P) (σ' : ∀ i, openOver (U i) ⟶ P') : Prop :=
  ∀ (i j) (Z : Over B) (a : Z ⟶ openOver (U i)) (b : Z ⟶ openOver (U j)),
    a ≫ openι (U i) = b ≫ openι (U j) → ∀ g : Z ⟶ G,
      lift (a ≫ σ i) g ≫ RightActObj.act = b ≫ σ j →
        lift (a ≫ σ' i) g ≫ RightActObj.act = b ≫ σ' j

include hP in
/-- Frames with agreeing transition functions define a unique equivariant morphism over the
base matching them. -/
theorem exists_hom_of_frames (hU : IsOpenCover U) (hσ : ∀ i, σ i ≫ π = openι (U i))
    (hσ' : ∀ i, σ' i ≫ π' = openι (U i))
    (hπ' : RightActObj.act (M := G) (X := P') ≫ π' = fst P' G ≫ π')
    (h : FramesAgree (G := G) σ σ') :
    ∃ f : P ⟶ P', f ≫ π' = π ∧
      RightActObj.act ≫ f = lift (fst P G ≫ f) (snd P G) ≫ RightActObj.act ∧
      ∀ i, σ i ≫ f = σ' i := by
  classical
  -- translate a point of `P` over `U i` to `P'`
  choose t ht htu using fun (i) (Z : Over B) (p : Z ⟶ P) (a : Z ⟶ openOver (U i))
      (e : a ≫ openι (U i) = p ≫ π) ↦
    RightActObj.existsUnique_translation hP (a ≫ σ i) p (by rw [Category.assoc, hσ, e])
  dsimp only at ht htu
  let v (i) (Z : Over B) (p : Z ⟶ P) (a : Z ⟶ openOver (U i))
      (e : a ≫ openι (U i) = p ≫ π) : Z ⟶ P' :=
    lift (a ≫ σ' i) (t i Z p a e) ≫ RightActObj.act
  have hv : ∀ (i j Z) (p : Z ⟶ P) (a : Z ⟶ openOver (U i)) (b : Z ⟶ openOver (U j))
      (ea : a ≫ openι (U i) = p ≫ π) (eb : b ≫ openι (U j) = p ≫ π),
      v i Z p a ea = v j Z p b eb := by
    intro i j Z p a b ea eb
    obtain ⟨c, hc, -⟩ := RightActObj.existsUnique_translation hP (a ≫ σ i) (b ≫ σ j)
      (by rw [Category.assoc, hσ, Category.assoc, hσ, ea, eb])
    have hc' := h i j Z a b (ea.trans eb.symm) c hc
    have ht' : t i Z p a ea = c * t j Z p b eb := by
      refine (htu i Z p a ea _ ?_).symm
      rw [RightActObj.act_mul, hc, ht]
    simp only [v, ht', RightActObj.act_mul, hc']
  have hnat : ∀ (i) (Z Z' : Over B) (q : Z' ⟶ Z) (p : Z ⟶ P) (a : Z ⟶ openOver (U i))
      (e : a ≫ openι (U i) = p ≫ π),
      q ≫ v i Z p a e = v i Z' (q ≫ p) (q ≫ a) (by rw [Category.assoc, e, Category.assoc]) := by
    intro i Z Z' q p a e
    have : t i Z' (q ≫ p) (q ≫ a) (by rw [Category.assoc, e, Category.assoc]) = q ≫ t i Z p a e :=
      (htu i _ _ _ _ _ (by rw [Category.assoc, ← comp_lift_assoc, ht])).symm
    simp only [v, comp_lift_assoc, this, Category.assoc]
  let W : I → P.left.Opens := fun i ↦ π.left ⁻¹ᵁ U i
  have hW : IsOpenCover W := hU.comap π.left.base.hom
  choose r hr hru using fun i ↦ openOver_lift (U i) (openι (W i) ≫ π) (by
    rintro _ ⟨z, rfl⟩
    exact z.2)
  dsimp only at hr
  obtain ⟨f, hf, -⟩ := existsUnique_openOver_glue hW
    (fun i ↦ v i _ (openι (W i)) (r i) (hr i)) (fun i j Z a b e ↦ by
      rw [hnat, hnat]
      simp only [e]
      exact hv i j Z _ _ _ _ _)
  have key : ∀ (i Z) (p : Z ⟶ P) (a : Z ⟶ openOver (U i)) (e : a ≫ openι (U i) = p ≫ π),
      p ≫ f = v i Z p a e := by
    intro i Z p a e
    obtain ⟨q, hq, -⟩ := openOver_lift (W i) p (by
      rintro _ ⟨z, rfl⟩
      change π.left (p.left z) ∈ U i
      have e' : π.left (p.left z) = (U i).ι (a.left z) :=
        congrArg (fun g : Z ⟶ X ↦ g.left z) e.symm
      exact e' ▸ (a.left z).2)
    have ha : q ≫ r i = a := openι_cancel (by rw [Category.assoc, hr, reassoc_of% hq, e])
    subst hq ha
    rw [Category.assoc, hf, hnat]
  have hfπ : f ≫ π' = π := openOver_hom_ext hW fun i ↦ by
    rw [← Category.assoc, hf]
    simp only [v, Category.assoc, hπ', lift_fst_assoc, hσ']
    exact hr i
  refine ⟨f, hfπ, ?_, fun i ↦ ?_⟩
  · have hcov : IsOpenCover fun i ↦ (fst P G).left ⁻¹ᵁ W i := hW.comap (fst P G).left.base.hom
    refine openOver_hom_ext hcov fun i ↦ ?_
    obtain ⟨a, ha, -⟩ := openOver_lift (U i) (openι ((fst P G).left ⁻¹ᵁ W i) ≫ fst P G ≫ π) (by
      rintro _ ⟨z, rfl⟩
      exact z.2)
    let j := openι ((fst P G).left ⁻¹ᵁ W i)
    have e₁ : a ≫ openι (U i) = (j ≫ fst P G) ≫ π := by rw [ha, Category.assoc]
    have e₂ : a ≫ openι (U i) = (j ≫ RightActObj.act) ≫ π := by
      rw [ha, Category.assoc, hP.w]
    change j ≫ _ ≫ f = j ≫ _ ≫ _
    rw [← Category.assoc, key i _ _ a e₂, comp_lift_assoc, ← Category.assoc, key i _ _ a e₁]
    have : t i _ (j ≫ RightActObj.act) a e₂ =
        t i _ (j ≫ fst P G) a e₁ * (j ≫ snd P G) := by
      refine (htu i _ _ _ _ _ ?_).symm
      rw [RightActObj.act_mul, ht]
      rw [← comp_lift_assoc, lift_fst_snd, Category.id_comp]
    simp only [v, this, RightActObj.act_mul]
  · have e : 𝟙 (openOver (U i)) ≫ openι (U i) = σ i ≫ π := by rw [Category.id_comp, hσ]
    rw [key i _ (σ i) (𝟙 _) e]
    have : t i _ (σ i) (𝟙 _) e = 1 :=
      (htu i _ _ _ _ _ (by rw [RightActObj.act_one, Category.id_comp])).symm
    simp only [v, this, RightActObj.act_one, Category.id_comp]

include hP in
/-- Two equivariant morphisms that agree on a frame near each point of the base are equal. -/
theorem hom_ext_of_frames (hU : IsOpenCover U) (hσ : ∀ i, σ i ≫ π = openι (U i)) {f f' : P ⟶ P'}
    (hf : RightActObj.act ≫ f = lift (fst P G ≫ f) (snd P G) ≫ RightActObj.act)
    (hf' : RightActObj.act ≫ f' = lift (fst P G ≫ f') (snd P G) ≫ RightActObj.act)
    (h : ∀ i, σ i ≫ f = σ i ≫ f') : f = f' := by
  have hW : IsOpenCover fun i ↦ π.left ⁻¹ᵁ U i := hU.comap π.left.base.hom
  refine openOver_hom_ext hW fun i ↦ ?_
  obtain ⟨a, ha, -⟩ := openOver_lift (U i) (openι (π.left ⁻¹ᵁ U i) ≫ π) (by
    rintro _ ⟨z, rfl⟩
    exact z.2)
  obtain ⟨g, hg, -⟩ := RightActObj.existsUnique_translation hP (a ≫ σ i) (openι (π.left ⁻¹ᵁ U i))
    (by rw [Category.assoc, hσ, ha])
  rw [← hg, Category.assoc, Category.assoc, hf, hf', comp_lift_assoc, comp_lift_assoc]
  simp [h]

include hP in
/-- **Torsors with equal transition functions are isomorphic**, equivariantly over the base and
matching the frames. -/
theorem exists_iso_of_frames
    (hP' : IsPullback (RightActObj.act (M := G) (X := P')) (fst P' G) π' π')
    (hU : IsOpenCover U) (hσ : ∀ i, σ i ≫ π = openι (U i))
    (hσ' : ∀ i, σ' i ≫ π' = openι (U i)) (h : FramesAgree (G := G) σ σ') :
    ∃ e : P ≅ P', e.hom ≫ π' = π ∧
      RightActObj.act ≫ e.hom = lift (fst P G ≫ e.hom) (snd P G) ≫ RightActObj.act ∧
      ∀ i, σ i ≫ e.hom = σ' i := by
  have h' : FramesAgree (G := G) σ' σ := fun i j Z a b e g hg ↦ by
    obtain ⟨g', hg', -⟩ := RightActObj.existsUnique_translation hP (a ≫ σ i) (b ≫ σ j)
      (by rw [Category.assoc, hσ, Category.assoc, hσ, e])
    have := (RightActObj.existsUnique_translation hP' (a ≫ σ' i) (b ≫ σ' j)
      (by rw [Category.assoc, hσ', Category.assoc, hσ', e])).unique hg (h i j Z a b e g' hg')
    rwa [this]
  obtain ⟨f, hfπ, hf, hfσ⟩ := exists_hom_of_frames hP hU hσ hσ' hP'.w h
  obtain ⟨f', hf'π, hf', hf'σ⟩ := exists_hom_of_frames hP' hU hσ' hσ hP.w h'
  refine ⟨⟨f, f', hom_ext_of_frames hP hU hσ ?_ ?_ ?_, hom_ext_of_frames hP' hU hσ' ?_ ?_ ?_⟩,
    hfπ, hf, hfσ⟩
  · rw [reassoc_of% hf, hf', comp_lift_assoc]
    simp
  · simp
  · intro i
    rw [reassoc_of% hfσ i, hf'σ, Category.comp_id]
  · rw [reassoc_of% hf', hf, comp_lift_assoc]
    simp
  · simp
  · intro i
    rw [reassoc_of% hf'σ i, hfσ, Category.comp_id]

end AlgebraicGeometry
