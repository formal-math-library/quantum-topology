import Canon.AlgebraicTopology.Quasicategory.Calculus.Excisive
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct

universe u

namespace SSet.ExcisiveWidening.Derivative

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  SimplicialCategory Opposite

theorem curry_eHomWhiskerRight {A A' W B : SSet.{u}} (f : A' ⟶ A) (k : A ⊗ W ⟶ B) :
    curry k ≫ eHomWhiskerRight SSet f B = curry (f ▷ W ≫ k) := by
  ext n x
  apply Functor.functorHom_ext
  intro m g
  ext y
  rfl

theorem toEHomStdSimplexZero_eq (B : SSet.{u}) :
    B.toEHomStdSimplexZero = curry (snd _ _) := by
  ext n x
  rfl

theorem evVertex_cond_apex {K X W : SSet.{u}} (ℓ : W ⟶ (ihom K).obj (sHom Δ[1] X)) (α : W ⟶ X)
    (i : Fin 2)
    (h : ℓ ≫ (ihom K).map (X.evVertex i) = α ≫ curry (snd K X ≫ X.toEHomStdSimplexZero)) :
    (const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ W) ≫
      uncurry (uncurry ℓ) = snd Δ[0] (K ⊗ W) ≫ snd K W ≫ α := by
  apply curry_injective
  rw [← curry_eHomWhiskerRight, curry_uncurry]
  change uncurry ℓ ≫ X.evVertex i = _
  rw [← uncurry_natural_right, h, uncurry_natural_left, uncurry_curry, whiskerLeft_snd_assoc,
    toEHomStdSimplexZero_eq]
  refine (Category.assoc _ _ _).symm.trans ((curry_natural_left _ _).symm.trans (congrArg curry ?_))
  exact (whiskerLeft_snd _ _).trans (Category.assoc _ _ _).symm

theorem evVertex_cond_diagram {K X W : SSet.{u}} (ℓ : W ⟶ (ihom K).obj (sHom Δ[1] X)) (α : W ⟶ X)
    (p : K ⟶ X) (i : Fin 2)
    (h : ℓ ≫ (ihom K).map (X.evVertex i) =
      α ≫ const (diagramVertex (p ≫ X.toEHomStdSimplexZero))) :
    (const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ W) ≫
      uncurry (uncurry ℓ) = snd Δ[0] (K ⊗ W) ≫ fst K W ≫ p := by
  apply curry_injective
  rw [← curry_eHomWhiskerRight, curry_uncurry]
  change uncurry ℓ ≫ X.evVertex i = _
  have hc : (const (diagramVertex (p ≫ X.toEHomStdSimplexZero)) : W ⟶ (ihom K).obj _) =
      curry (fst K W ≫ p ≫ X.toEHomStdSimplexZero) := by
    rw [show (const (diagramVertex (p ≫ X.toEHomStdSimplexZero)) : W ⟶ (ihom K).obj _) =
        stdSimplex.isTerminalObj₀.from W ≫ const (diagramVertex (p ≫ X.toEHomStdSimplexZero))
        from (comp_const _ _).symm, ← yonedaEquiv_symm_zero, diagramVertex,
      Equiv.symm_apply_apply, ← curry_natural_left, whiskerLeft_fst_assoc]
  rw [comp_const] at h
  rw [← uncurry_natural_right, h, hc, uncurry_curry, toEHomStdSimplexZero_eq]
  refine (Category.assoc _ _ _).symm.trans ((curry_natural_left _ _).symm.trans (congrArg curry ?_))
  exact (whiskerLeft_snd _ _).trans (Category.assoc _ _ _).symm

lemma const_app_zero {X Y : SSet.{u}} (y : Y _⦋0⦌) (x : X _⦋0⦌) :
    (const y : X ⟶ Y).app (op ⦋0⦌) x = y := by
  have key : ∀ f : ⦋0⦌ ⟶ ⦋0⦌, Y.map f.op y = y := fun f ↦ by
    rw [Subsingleton.elim f (𝟙 _)]; simp only [op_id, CategoryTheory.Functor.map_id, id_apply]
  exact key _

theorem le_of_stdSimplex_one_tensor {Z : SSet.{u}} {P : Type u} [PartialOrder P]
    (M : Δ[1] ⊗ Z ⟶ nerve P) (z : Z _⦋0⦌) :
    (M.app _ (stdSimplex.obj₀Equiv.symm 0, z)).obj 0 ≤
      (M.app _ (stdSimplex.obj₀Equiv.symm 1, z)).obj 0 := by
  let e : ((Δ[1] : SSet.{u}) ⊗ Z) _⦋1⦌ :=
    (stdSimplex.objMk OrderHom.id, Z.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z)
  have key (j : Fin 2) :
      (M.app _ e).obj j = (M.app _ (stdSimplex.obj₀Equiv.symm j, z)).obj 0 := by
    have he : ((Δ[1] : SSet.{u}) ⊗ Z).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op e =
        (stdSimplex.obj₀Equiv.symm j, z) := by
      refine Prod.ext (stdSimplex.ext _ _ fun k ↦ by fin_cases k; rfl) ?_
      change Z.map _ (Z.map _ z) = z
      rw [← Functor.map_comp_apply, Subsingleton.elim (_ ≫ _) (𝟙 _),
        Functor.map_id_apply]
    rw [← he, NatTrans.naturality_apply]
    rfl
  rw [← key 0, ← key 1]
  exact leOfHom ((M.app _ e).map (homOfLE (by decide)))

theorem le_coconeApex {K : SSet.{u}} {P : Type u} [PartialOrder P] {p : K ⟶ nerve P}
    (c : (coconeSpace p) _⦋0⦌) (k : K _⦋0⦌) : (p.app _ k).obj 0 ≤ (coconeApex c).obj 0 := by
  let x : (Δ[0] : SSet.{u}) ⟶ coconeSpace p := yonedaEquiv.symm c
  have hcond := x ≫= pullback.condition
  have h0 := evVertex_cond_diagram (x ≫ pullback.fst _ _) (x ≫ pullback.snd _ _) p 0
    (by simpa only [Category.assoc, lift_fst] using congrArg (· ≫ fst _ _) hcond)
  have h1 := evVertex_cond_apex (x ≫ pullback.fst _ _) (x ≫ pullback.snd _ _) 1
    (by simpa only [Category.assoc, lift_snd] using congrArg (· ≫ snd _ _) hcond)
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := yonedaEquiv (𝟙 _)
  let M := uncurry (uncurry (x ≫ pullback.fst _ _))
  have e (i : Fin 2) : ((const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷
      (K ⊗ Δ[0])).app _ (pt, (k, pt)) = (stdSimplex.obj₀Equiv.symm i, (k, pt)) :=
    Prod.ext (const_app_zero (X := (Δ[0] : SSet.{u})) (Y := Δ[1]) _ pt) rfl
  have e0 : M.app _ (stdSimplex.obj₀Equiv.symm 0, (k, pt)) = p.app _ k :=
    (congrArg (fun y ↦ M.app _ y) (e 0).symm).trans
      (congrArg (fun f ↦ f.app _ (pt, (k, pt))) h0)
  have hpt : x.app _ pt = c :=
    (yonedaEquiv_comp _ _).symm.trans (by rw [Category.id_comp]; exact Equiv.apply_symm_apply _ _)
  have e1 : M.app _ (stdSimplex.obj₀Equiv.symm 1, (k, pt)) = coconeApex c :=
    ((congrArg (fun y ↦ M.app _ y) (e 1).symm).trans
      (congrArg (fun f ↦ f.app _ (pt, (k, pt))) h1)).trans
      (congrArg (fun y ↦ (pullback.snd _ _ : coconeSpace p ⟶ _).app _ y) hpt)
  have hle := le_of_stdSimplex_one_tensor M (k, pt)
  rwa [e0, e1] at hle

theorem fullSubcomplex_quasicategory (X : SSet.{u}) [Quasicategory X] (S : X _⦋0⦌ → Prop) :
    Quasicategory (fullSubcomplex X S : SSet.{u}) where
  hornFilling' n i σ₀ h0 hn := by
    obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling' (σ₀ ≫ Subcomplex.ι _) h0 hn
    refine ⟨Subcomplex.lift σ ?_, ?_⟩
    · rintro m _ ⟨x, rfl⟩ f
      rw [← NatTrans.naturality_apply]
      set y := (Δ[n + 2]).map f.op x
      have hy : y = (horn.const n i (stdSimplex.obj₀Equiv y) (op ⦋0⦌)).1 := by
        apply stdSimplex.obj₀Equiv.injective
        rfl
      have hc := (σ₀.app _ (horn.const n i (stdSimplex.obj₀Equiv y) (op ⦋0⦌))).2 (𝟙 _)
      set c := horn.const n i (stdSimplex.obj₀Equiv y) (op ⦋0⦌)
      have hσ' : (σ₀ ≫ Subcomplex.ι _).app _ c = (Λ[n + 2, i].ι ≫ σ).app _ c := by rw [hσ]
      simp only [op_id, Functor.map_id_apply] at hc
      rw [hy]
      convert hc using 1
      exact hσ'.symm
    · rw [← cancel_mono (Subcomplex.ι _), Category.assoc]
      exact hσ

instance quasicategory_spectrumObjects (C : SSet.{u}) [Quasicategory C] :
    Quasicategory (spectrumObjects C : SSet.{u}) :=
  fullSubcomplex_quasicategory _ _

lemma preservesCartesianSquares_id (C : SSet.{u}) : PreservesCartesianSquares (𝟙 C) :=
  fun _ h ↦ by rwa [Category.comp_id]

lemma leftExactDerivative_id (C : SSet.{u}) :
    leftExactDerivative (𝟙 C) (fun _ h ↦ h) (preservesCartesianSquares_id C) = 𝟙 _ := by
  rw [← cancel_mono (spectrumObjects C).ι, Category.id_comp]
  change (spectrumObjects C).ι ≫ (ihom _).map (𝟙 C) = _
  rw [CategoryTheory.Functor.map_id, Category.comp_id]

noncomputable def derivativeIdNat : ColimitPreservingDerivative (𝟙 (nerve ℕ)) where
  right := 𝟙 _
  adj := Bicategory.Adjunction.id _
  right_preservesTerminalVertices := fun _ h ↦ h
  right_preservesCartesianSquares := preservesCartesianSquares_id _
  derivative := 𝟙 _
  derivativeAdj := by
    rw [leftExactDerivative_id]
    exact Bicategory.Adjunction.id _

theorem not_cocomplete_nerveNat :
    ¬ ∀ (K : SSet.{0}) (p : K ⟶ nerve ℕ), ∃ c : (coconeSpace p) _⦋0⦌, IsColimitCocone c := by
  intro h
  obtain ⟨c, -⟩ := h (nerve ℕ) (𝟙 _)
  have hle := le_coconeApex c (nerveEquiv.symm ((coconeApex c).obj 0 + 1))
  change (coconeApex c).obj 0 + 1 ≤ (coconeApex c).obj 0 at hle
  omega

end SSet.ExcisiveWidening.Derivative
