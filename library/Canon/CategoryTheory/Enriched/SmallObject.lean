import Canon.CategoryTheory.Enriched.LiftingProperties
import Canon.CategoryTheory.Enriched.Limits.Weighted
import Mathlib.CategoryTheory.Functor.KanExtension.Basic
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Monad.Basic

universe w u u₁ u₃ v₁ v₂ u₂

open CategoryTheory Category Limits MonoidalCategory

namespace CategoryTheory.Functor

variable {C : Type u₂} [Category.{v₂} C] {D : Type u₁} [Category.{v₁} D]
  (F : C ⥤ D) (T : D ⥤ D) (α : F ⟶ F ⋙ T) [T.IsLeftKanExtension α]

/-- The counit `Lan_F F ⟶ 𝟭` of the density comonad, induced by `𝟙 F`.
Original citation: Riehl, Categorical Homotopy Theory, §12.5.
See more: Garner, Understanding the small object argument, arXiv:0712.0724, Proposition 4.6, proof
(citing [Dub70, §II.1]); Riehl, Algebraic model structures, arXiv:0910.2733.
Catalogue: ht-def-density-comonad. -/
noncomputable def densityCounit : T ⟶ 𝟭 D :=
  T.descOfIsLeftKanExtension α (𝟭 D) F.rightUnitor.inv

/-- The comultiplication `Lan_F F ⟶ Lan_F F ∘ Lan_F F`, induced by `α ≫ α T`.
Original citation: Riehl, Categorical Homotopy Theory, §12.5.
See more: Garner, Understanding the small object argument, arXiv:0712.0724, Proposition 4.6, proof
(citing [Dub70, §II.1]); Riehl, Algebraic model structures, arXiv:0910.2733.
Catalogue: ht-def-density-comonad. -/
noncomputable def densityComult : T ⟶ T ⋙ T :=
  T.descOfIsLeftKanExtension α (T ⋙ T) (α ≫ whiskerRight α T ≫ (F.associator T T).hom)

/-- The density comonad on a left Kan extension `(T, α)` of `F : C ⥤ D` along itself.
Original citation: Riehl, Categorical Homotopy Theory, §12.5.
See more: Garner, Understanding the small object argument, arXiv:0712.0724, Proposition 4.6, proof
(citing [Dub70, §II.1]); Riehl, Algebraic model structures, arXiv:0910.2733.
Catalogue: ht-def-density-comonad. -/
noncomputable def densityComonad : Comonad D where
  toFunctor := T
  ε := densityCounit F T α
  δ := densityComult F T α
  coassoc X := by
    have h : densityComult F T α ≫ whiskerRight (densityComult F T α) T =
        densityComult F T α ≫ whiskerLeft T (densityComult F T α) :=
      T.hom_ext_of_isLeftKanExtension α _ _ (by
        ext Y
        have h1 : α.app Y ≫ (densityComult F T α).app (F.obj Y) = α.app Y ≫ T.map (α.app Y) := by
          simp only [comp_obj, densityComult, descOfIsLeftKanExtension_fac_app,
            NatTrans.comp_app, whiskerRight_app, associator_hom_app, comp_id]
        have h2 := (densityComult F T α).naturality (α.app Y)
        dsimp at h2
        simp only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app]
        rw [reassoc_of% h1, reassoc_of% h1, ← T.map_comp, h1, T.map_comp, h2, reassoc_of% h1])
    exact NatTrans.congr_app h X
  left_counit X := by
    have h : densityComult F T α ≫ whiskerLeft T (densityCounit F T α) = 𝟙 T :=
      T.hom_ext_of_isLeftKanExtension α _ _ (by
        ext Y
        have h1 : α.app Y ≫ (densityCounit F T α).app (F.obj Y) = 𝟙 _ := by
          simp only [id_obj, comp_obj, densityCounit, descOfIsLeftKanExtension_fac_app,
            rightUnitor_inv_app]
        have h2 := (densityCounit F T α).naturality (α.app Y)
        dsimp at h2
        simp only [densityComult, NatTrans.comp_app, whiskerLeft_app,
          whiskerRight_app, descOfIsLeftKanExtension_fac_app_assoc, associator_hom_app,
          comp_id, assoc, NatTrans.id_app]
        rw [h2, reassoc_of% h1]
        exact (comp_id _).symm)
    exact NatTrans.congr_app h X
  right_counit X := by
    have h : densityComult F T α ≫ whiskerRight (densityCounit F T α) T = 𝟙 T :=
      T.hom_ext_of_isLeftKanExtension α _ _ (by
        ext Y
        simp only [densityComult, densityCounit, NatTrans.comp_app, whiskerLeft_app,
          whiskerRight_app, descOfIsLeftKanExtension_fac_app_assoc, associator_hom_app,
          comp_id, assoc, NatTrans.id_app]
        rw [← T.map_comp, descOfIsLeftKanExtension_fac_app]
        simp only [comp_obj, id_obj, rightUnitor_inv_app, map_id, comp_id])
    exact NatTrans.congr_app h X

end CategoryTheory.Functor

namespace CategoryTheory.Enriched

variable (V : Type u) [Category.{w} V] [MonoidalCategory V] {K : Type u₁} [Category.{v₁} K]
  [EnrichedOrdinaryCategory V K]
  (ht : ∀ (v : V) (m : K), ∃ (t : K) (e : v ⟶ (m ⟶[V] t)), IsTensor v m t e)

namespace SmallObject

variable [HasPullbacks V] {ι : Type u₃} (J : ι → Arrow K) [HasColimitsOfShape (Discrete ι) K]

/-- The enriched step-zero left factor `L0 f = ∐_{j ∈ J} Sq(j, f) ⊙ j`, as an ordinary functor
`K² ⥤ K²`: a map `φ : f ⟶ g` acts by `Sq(j, φ) ⊙ j` on each summand.
Original citation: Riehl, Categorical Homotopy Theory, §13.2.
See more: Blumberg, Riehl, Homotopical resolutions associated to deformable adjunctions,
arXiv:1208.2844, Sections 3 and 6; Bourke, Garner, Algebraic weak factorisation systems I,
arXiv:1412.6559, Section 8.
Catalogue: ht-con-the-v-functor-l0-enriched-step-zero-left-factor. -/
noncomputable def stepZero : Arrow K ⥤ Arrow K where
  obj f := Arrow.mk (Limits.Sigma.map fun i ↦
    copowerMap V ht (𝟙 (eHomSq V (J i).hom f.hom).pt) (J i).hom)
  map {f g} φ := Arrow.homMk
    (Limits.Sigma.map fun i ↦ copowerMap V ht (Functor.PullbackObjObj.mapArrowRight
      (eHomSq V (J i).hom f.hom) (eHomSq V (J i).hom g.hom) φ).right (𝟙 (J i).left))
    (Limits.Sigma.map fun i ↦ copowerMap V ht (Functor.PullbackObjObj.mapArrowRight
      (eHomSq V (J i).hom f.hom) (eHomSq V (J i).hom g.hom) φ).right (𝟙 (J i).right))
    (Limits.Sigma.hom_ext _ _ fun i ↦ by
      simp only [Arrow.mk_hom, Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_map,
        copowerMap_comp_assoc, id_comp, comp_id])
  map_id f := Arrow.hom_ext _ _
    (Limits.Sigma.hom_ext _ _ fun i ↦ by
      simp only [Arrow.homMk_left, Functor.PullbackObjObj.mapArrowRight_id, Arrow.id_right,
        Arrow.mk_right, copowerMap_id, Limits.Sigma.ι_map, Arrow.id_left, Arrow.mk_left, id_comp,
        comp_id])
    (Limits.Sigma.hom_ext _ _ fun i ↦ by
      simp only [Arrow.homMk_right, Functor.PullbackObjObj.mapArrowRight_id, Arrow.id_right,
        copowerMap_id, Limits.Sigma.ι_map, Arrow.mk_right, id_comp, comp_id])
  map_comp {f g h} φ ψ := Arrow.hom_ext _ _
    (Limits.Sigma.hom_ext _ _ fun i ↦ by
      simp only [Arrow.homMk_left, Arrow.comp_left, Limits.Sigma.ι_map, Limits.Sigma.ι_map_assoc,
        copowerMap_comp_assoc, comp_id]
      rw [← Arrow.comp_right, Functor.PullbackObjObj.mapArrowRight_comp])
    (Limits.Sigma.hom_ext _ _ fun i ↦ by
      simp only [Arrow.homMk_right, Arrow.comp_right, Limits.Sigma.ι_map,
        Limits.Sigma.ι_map_assoc, copowerMap_comp_assoc, comp_id]
      rw [← Arrow.comp_right, Functor.PullbackObjObj.mapArrowRight_comp])

/-- The counit `L0 ⟶ 𝟭`, the generic lifting problem: on the `j`-th summand of `L0 f` the maps
adjunct to the projections `Sq(j, f) ⟶ K(j₀, f₀)` and `Sq(j, f) ⟶ K(j₁, f₁)`.
Original citation: Riehl, Categorical Homotopy Theory, §13.2.
See more: Blumberg, Riehl, Homotopical resolutions associated to deformable adjunctions,
arXiv:1208.2844, Sections 3 and 6; Bourke, Garner, Algebraic weak factorisation systems I,
arXiv:1412.6559, Section 8.
Catalogue: ht-con-the-v-functor-l0-enriched-step-zero-left-factor. -/
noncomputable def stepZeroCounit : stepZero V ht J ⟶ 𝟭 (Arrow K) where
  app f := Arrow.homMk
    (Limits.Sigma.desc fun i ↦ copowerDesc V ht (eHomSq V (J i).hom f.hom).fst)
    (Limits.Sigma.desc fun i ↦ copowerDesc V ht (eHomSq V (J i).hom f.hom).snd)
    (Limits.Sigma.hom_ext _ _ fun i ↦ by
      simp only [stepZero, Arrow.mk_hom, Functor.id_obj, Limits.Sigma.ι_map_assoc,
        Limits.Sigma.ι_desc, Limits.Sigma.ι_desc_assoc]
      show copowerDesc V ht (eHomSq V (J i).hom f.hom).fst ≫ f.hom =
        copowerMap V ht (𝟙 _) (J i).hom ≫ copowerDesc V ht (eHomSq V (J i).hom f.hom).snd
      refine (copowerDesc_comp V ht _ _).trans
        (Eq.trans ?_ (copowerMap_comp_copowerDesc V ht _ _ _).symm)
      exact congrArg (copowerDesc V ht)
        ((eHomSq V (J i).hom f.hom).isPullback.w.trans (id_comp _).symm))
  naturality {f g} φ := Arrow.hom_ext _ _
    (Limits.Sigma.hom_ext _ _ fun i ↦ by
      simp only [stepZero, Functor.id_obj, Functor.id_map, Arrow.comp_left, Arrow.homMk_left,
        Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_desc, Limits.Sigma.ι_desc_assoc]
      refine (copowerMap_comp_copowerDesc V ht _ _ _).trans
        (Eq.trans (congrArg (copowerDesc V ht) ?_) (copowerDesc_comp V ht _ _).symm)
      rw [eHomWhiskerRight_id]
      exact (congrArg (_ ≫ ·) (comp_id _)).trans (IsPullback.lift_fst _ _ _ _))
    (Limits.Sigma.hom_ext _ _ fun i ↦ by
      simp only [stepZero, Functor.id_obj, Functor.id_map, Arrow.comp_right, Arrow.homMk_right,
        Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_desc, Limits.Sigma.ι_desc_assoc]
      refine (copowerMap_comp_copowerDesc V ht _ _ _).trans
        (Eq.trans (congrArg (copowerDesc V ht) ?_) (copowerDesc_comp V ht _ _).symm)
      rw [eHomWhiskerRight_id]
      exact (congrArg (_ ≫ ·) (comp_id _)).trans (IsPullback.lift_snd _ _ _ _))

variable [HasPushouts K]

/-- The middle object `E f` of the step-one factorization: the pushout (13.2.2) of
`∐ Sq(j, f) ⊙ j₁ ⟵ ∐ Sq(j, f) ⊙ j₀ ⟶ f₀`.
Original citation: Riehl, Categorical Homotopy Theory, §13.2.
See more: Blumberg, Riehl, Homotopical resolutions associated to deformable adjunctions,
arXiv:1208.2844, Sections 3 and 6; Bourke, Garner, Algebraic weak factorisation systems I,
arXiv:1412.6559, Section 8.
Catalogue: ht-con-enriched-algebraic-weak-factorization-system-c-f-from-the-st. -/
noncomputable def stepOneObj (f : Arrow K) : K :=
  pushout ((stepZero V ht J).obj f).hom ((stepZeroCounit V ht J).app f).left

/-- The step-one left factor `L f : f₀ ⟶ E f`, the pushout of `L0 f`.
Original citation: Riehl, Categorical Homotopy Theory, §13.2.
See more: Blumberg, Riehl, Homotopical resolutions associated to deformable adjunctions,
arXiv:1208.2844, Sections 3 and 6; Bourke, Garner, Algebraic weak factorisation systems I,
arXiv:1412.6559, Section 8.
Catalogue: ht-con-enriched-algebraic-weak-factorization-system-c-f-from-the-st. -/
noncomputable def stepOneLeft (f : Arrow K) : Arrow K :=
  Arrow.mk (pushout.inr ((stepZero V ht J).obj f).hom ((stepZeroCounit V ht J).app f).left)

/-- The step-one right factor `R f : E f ⟶ f₁`, induced by the counit `L0 f ⟶ f`.
Original citation: Riehl, Categorical Homotopy Theory, §13.2.
See more: Blumberg, Riehl, Homotopical resolutions associated to deformable adjunctions,
arXiv:1208.2844, Sections 3 and 6; Bourke, Garner, Algebraic weak factorisation systems I,
arXiv:1412.6559, Section 8.
Catalogue: ht-con-enriched-algebraic-weak-factorization-system-c-f-from-the-st. -/
noncomputable def stepOneRight (f : Arrow K) : Arrow K :=
  Arrow.mk (pushout.desc ((stepZeroCounit V ht J).app f).right f.hom
    ((stepZeroCounit V ht J).app f).w.symm)

/-- The action `E φ : E f ⟶ E g` of the step-one factorization on a map `φ : f ⟶ g` of `K²`,
induced on the pushout (13.2.2) by `L0 φ` and `φ₀`.
Original citation: Riehl, Categorical Homotopy Theory, §13.2.
See more: Blumberg, Riehl, Homotopical resolutions associated to deformable adjunctions,
arXiv:1208.2844, Sections 3 and 6; Bourke, Garner, Algebraic weak factorisation systems I,
arXiv:1412.6559, Section 8.
Catalogue: ht-con-enriched-algebraic-weak-factorization-system-c-f-from-the-st. -/
noncomputable def stepOneMap {f g : Arrow K} (φ : f ⟶ g) :
    stepOneObj V ht J f ⟶ stepOneObj V ht J g :=
  pushout.map _ _ _ _ ((stepZero V ht J).map φ).right φ.left ((stepZero V ht J).map φ).left
    ((stepZero V ht J).map φ).w.symm
    (congrArg CommaMorphism.left ((stepZeroCounit V ht J).naturality φ)).symm

/-- An algebra for the pointed endofunctor `R` on `f`: a retraction `s : E f ⟶ f₀` of `L f`
with `s ≫ f = R f`, i.e. a map `R f ⟶ f` of `K²` restricting to `𝟙` along the unit `f ⟶ R f`.
Original citation: Riehl, Categorical Homotopy Theory, §13.2.
See more: Blumberg, Riehl, Homotopical resolutions associated to deformable adjunctions,
arXiv:1208.2844, Sections 3 and 6; Bourke, Garner, Algebraic weak factorisation systems I,
arXiv:1412.6559, Section 8.
Catalogue: ht-con-enriched-algebraic-weak-factorization-system-c-f-from-the-st. -/
structure StepOneAlgebra (f : Arrow K) where
  /-- The structure map. -/
  s : stepOneObj V ht J f ⟶ f.left
  /-- `s` retracts `L f`. -/
  unit : (stepOneLeft V ht J f).hom ≫ s = 𝟙 f.left
  /-- `s` is a map over `f₁`. -/
  over : s ≫ f.hom = (stepOneRight V ht J f).hom

/-- The `n`-th right factor `R_n f` of Quillen's sequential argument: `R_0 f = f`,
`R_{n+1} f = R (R_n f)`.
Original citation: Riehl, Categorical Homotopy Theory, §13.2.
See more: Blumberg, Riehl, Homotopical resolutions associated to deformable adjunctions,
arXiv:1208.2844, Sections 3 and 6; Bourke, Garner, Algebraic weak factorisation systems I,
arXiv:1412.6559, Section 8.
Catalogue: ht-con-enriched-quillen-small-object-argument-factorization-l-omega. -/
noncomputable def quillenStage (f : Arrow K) : ℕ → Σ X : K, X ⟶ f.right
  | 0 => ⟨f.left, f.hom⟩
  | n + 1 => ⟨stepOneObj V ht J (Arrow.mk (quillenStage f n).2),
      (stepOneRight V ht J (Arrow.mk (quillenStage f n).2)).hom⟩

/-- The sequence `f₀ ⟶ E f ⟶ E (R f) ⟶ ⋯` of the maps `L (R_n f)`.
Original citation: Riehl, Categorical Homotopy Theory, §13.2.
See more: Blumberg, Riehl, Homotopical resolutions associated to deformable adjunctions,
arXiv:1208.2844, Sections 3 and 6; Bourke, Garner, Algebraic weak factorisation systems I,
arXiv:1412.6559, Section 8.
Catalogue: ht-con-enriched-quillen-small-object-argument-factorization-l-omega. -/
noncomputable def quillenDiagram (f : Arrow K) : ℕ ⥤ K :=
  Functor.ofSequence (X := fun n ↦ (quillenStage V ht J f n).1)
    fun n ↦ (stepOneLeft V ht J (Arrow.mk (quillenStage V ht J f n).2)).hom

variable [HasColimitsOfShape ℕ K]

/-- Quillen's left factor `L_ω f : f₀ ⟶ colim_n dom (R_n f)`, the countable composite.
Original citation: Riehl, Categorical Homotopy Theory, §13.2.
See more: Blumberg, Riehl, Homotopical resolutions associated to deformable adjunctions,
arXiv:1208.2844, Sections 3 and 6; Bourke, Garner, Algebraic weak factorisation systems I,
arXiv:1412.6559, Section 8.
Catalogue: ht-con-enriched-quillen-small-object-argument-factorization-l-omega. -/
noncomputable def quillenLeft (f : Arrow K) : Arrow K :=
  Arrow.mk (colimit.ι (quillenDiagram V ht J f) 0)

/-- Quillen's right factor `R_ω f : colim_n dom (R_n f) ⟶ f₁`, induced by the `R_n f`.
Original citation: Riehl, Categorical Homotopy Theory, §13.2.
See more: Blumberg, Riehl, Homotopical resolutions associated to deformable adjunctions,
arXiv:1208.2844, Sections 3 and 6; Bourke, Garner, Algebraic weak factorisation systems I,
arXiv:1412.6559, Section 8.
Catalogue: ht-con-enriched-quillen-small-object-argument-factorization-l-omega. -/
noncomputable def quillenRight (f : Arrow K) : Arrow K :=
  Arrow.mk (colimit.desc (quillenDiagram V ht J f)
    { pt := f.right
      ι := NatTrans.ofSequence (fun n ↦ (quillenStage V ht J f n).2) fun n ↦ by
        have hs : ∀ g : Arrow K, (stepOneLeft V ht J g).hom ≫ (stepOneRight V ht J g).hom = g.hom :=
          fun g ↦ pushout.inr_desc (f := ((stepZero V ht J).obj g).hom)
            (g := ((stepZeroCounit V ht J).app g).left) _ _ _
        exact (congrArg (· ≫ (quillenStage V ht J f (n + 1)).2)
          (Functor.ofSequence_map_homOfLE_succ (X := fun n ↦ (quillenStage V ht J f n).1)
            (fun n ↦ (stepOneLeft V ht J (Arrow.mk (quillenStage V ht J f n).2)).hom) n)).trans
          ((hs _).trans (comp_id _).symm) })

/-- Garner's algebraic factorization `(C, F)` for `J`: a `V`-functorial factorization
`f = p_f ∘ i_f` into a map of `⧄_V(J^{⧄_V})` and a map of `J^{⧄_V}`, with an ordinary comonad
`C f = i_f` (comultiplication `(𝟙, δ f)`) and an ordinary monad `F f = p_f` (multiplication
`(μ f, 𝟙)`) satisfying the distributive law, and a natural comparison `λ f : E f ⟶ Z f` under
`f₀` and over `f₁` from the step-one factorization, restriction along which is an isomorphism
`F`-Alg ≅ `R`-Alg over `K²` (bijective on structures, preserving and reflecting maps). Only
`Z`, `i`, `p` are `V`-enriched;
Original citation: Riehl, Categorical Homotopy Theory, §13.2.
See more: Blumberg, Riehl, Homotopical resolutions associated to deformable adjunctions,
arXiv:1208.2844, Sections 3 and 6; Bourke, Garner, Algebraic weak factorisation systems I,
arXiv:1412.6559, Section 8.
Catalogue: ht-con-enriched-algebraic-weak-factorization-system-c-f-from-the-st. -/
structure AlgebraicFactorization extends MorphismProperty.EnrichedFunctorialFactorizationData V
    (((MorphismProperty.ofHoms fun i ↦ (J i).hom).enrichedRlp V).enrichedLlp V)
    ((MorphismProperty.ofHoms fun i ↦ (J i).hom).enrichedRlp V) where
  /-- The middle component of the comultiplication `C f ⟶ C (C f)`. -/
  δ (f : Arrow K) : Z.obj f ⟶ Z.obj (Arrow.mk (i.app f))
  /-- `(𝟙, δ f)` is a map `C f ⟶ C (C f)`. -/
  i_δ (f : Arrow K) : i.app f ≫ δ f = i.app (Arrow.mk (i.app f))
  /-- Counit law `ε_C ∘ δ = 𝟙`. -/
  δ_p (f : Arrow K) : δ f ≫ p.app (Arrow.mk (i.app f)) = 𝟙 _
  /-- Counit law `C ε ∘ δ = 𝟙`. -/
  δ_Zε (f : Arrow K) : δ f ≫ Z.map (Arrow.homMk (𝟙 f.left) (p.app f)
    ((id_comp _).trans (NatTrans.congr_app fac f).symm)) = 𝟙 _
  /-- Coassociativity. -/
  δ_δ (f : Arrow K) : δ f ≫ δ (Arrow.mk (i.app f)) = δ f ≫
    Z.map (Arrow.homMk (g := Arrow.mk (i.app (Arrow.mk (i.app f)))) (𝟙 f.left) (δ f)
      ((id_comp _).trans (i_δ f).symm))
  /-- Naturality of `δ`. -/
  δ_natural {f g : Arrow K} (φ : f ⟶ g) :
    δ f ≫ Z.map (Arrow.homMk (f := Arrow.mk (i.app f)) (g := Arrow.mk (i.app g)) φ.left
      (Z.map φ) (i.naturality φ)) = Z.map φ ≫ δ g
  /-- The middle component of the multiplication `F (F f) ⟶ F f`. -/
  μ (f : Arrow K) : Z.obj (Arrow.mk (p.app f)) ⟶ Z.obj f
  /-- `(μ f, 𝟙)` is a map `F (F f) ⟶ F f`. -/
  μ_p (f : Arrow K) : μ f ≫ p.app f = p.app (Arrow.mk (p.app f))
  /-- Unit law `μ ∘ η_F = 𝟙`. -/
  i_μ (f : Arrow K) : i.app (Arrow.mk (p.app f)) ≫ μ f = 𝟙 _
  /-- Unit law `μ ∘ F η = 𝟙`. -/
  Zη_μ (f : Arrow K) : Z.map (Arrow.homMk (g := Arrow.mk (p.app f)) (i.app f) (𝟙 f.right)
    ((NatTrans.congr_app fac f).trans (comp_id _).symm)) ≫ μ f = 𝟙 _
  /-- Associativity. -/
  μ_μ (f : Arrow K) : μ (Arrow.mk (p.app f)) ≫ μ f =
    Z.map (Arrow.homMk (f := Arrow.mk (p.app (Arrow.mk (p.app f)))) (g := Arrow.mk (p.app f))
      (μ f) (𝟙 f.right) ((μ_p f).trans (comp_id _).symm)) ≫ μ f
  /-- Naturality of `μ`. -/
  μ_natural {f g : Arrow K} (φ : f ⟶ g) :
    Z.map (Arrow.homMk (f := Arrow.mk (p.app f)) (g := Arrow.mk (p.app g)) (Z.map φ) φ.right
      (p.naturality φ)) ≫ μ g = μ f ≫ Z.map φ
  /-- The distributive law `δ ∘ μ = μ_C ∘ Z(δ, μ) ∘ δ_F` (Garner's form). -/
  distrib (f : Arrow K) : μ f ≫ δ f = δ (Arrow.mk (p.app f)) ≫
    Z.map (Arrow.homMk (f := Arrow.mk (i.app (Arrow.mk (p.app f))))
      (g := Arrow.mk (p.app (Arrow.mk (i.app f)))) (δ f) (μ f) ((δ_p f).trans (i_μ f).symm)) ≫
    μ (Arrow.mk (i.app f))
  /-- The comparison `λ f : E f ⟶ Z f` from the step-one factorization. -/
  comparison (f : Arrow K) : stepOneObj V ht J f ⟶ Z.obj f
  /-- `λ f` is a map under `f₀`: `L f ≫ λ f = i_f`. -/
  stepOneLeft_comp_comparison (f : Arrow K) : (stepOneLeft V ht J f).hom ≫ comparison f = i.app f
  /-- `λ f` is a map over `f₁`: `λ f ≫ p_f = R f`. -/
  comparison_comp_p (f : Arrow K) : comparison f ≫ p.app f = (stepOneRight V ht J f).hom
  /-- `F` is free on `R`: `F`-algebra structures on `f` correspond to `R`-algebra structures. -/
  algebraEquiv (f : Arrow K) : {s : Z.obj f ⟶ f.left // i.app f ≫ s = 𝟙 _ ∧
    ∃ h : s ≫ f.hom = p.app f, μ f ≫ s = Z.map (Arrow.homMk (f := Arrow.mk (p.app f)) (g := f)
      s (𝟙 _) (h.trans (comp_id _).symm)) ≫ s} ≃ StepOneAlgebra V ht J f
  /-- `λ` is natural: a map `R ⟶ F` of pointed endofunctors, `E φ ≫ λ g = λ f ≫ Z φ`. -/
  comparison_natural {f g : Arrow K} (φ : f ⟶ g) :
    stepOneMap V ht J φ ≫ comparison g = comparison f ≫ Z.map φ
  /-- The correspondence is restriction along the comparison: `s ↦ λ f ≫ s`. -/
  algebraEquiv_s (f : Arrow K) (s) : (algebraEquiv f s).s = comparison f ≫ s.1
  /-- The correspondence preserves and reflects algebra morphisms: `φ : f ⟶ g` is a map of
  `F`-algebras `s ⟶ t` iff it is a map of the corresponding `R`-algebras, so that
  `F`-Alg ≅ `R`-Alg over `K²`. -/
  algebraEquiv_hom_iff {f g : Arrow K} (φ : f ⟶ g) (s t) :
    s.1 ≫ φ.left = Z.map φ ≫ t.1 ↔
      (algebraEquiv f s).s ≫ φ.left = stepOneMap V ht J φ ≫ (algebraEquiv g t).s

end SmallObject

end CategoryTheory.Enriched
