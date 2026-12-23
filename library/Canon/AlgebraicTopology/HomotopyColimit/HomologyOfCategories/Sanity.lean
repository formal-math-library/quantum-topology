import Canon.AlgebraicTopology.HomotopyColimit.HomologyOfCategories
import Canon.AlgebraicTopology.SimplicialObject.Bar
import Canon.CategoryTheory.Abelian.ProjectiveClass
import Canon.CategoryTheory.Functor.FreeDiagram
import Canon.Topology.Homotopy.HomotopyGroup.Sanity
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

universe u v w

open CategoryTheory Limits Opposite Simplicial

namespace CategoryTheory.Functor

variable {I : Type u} [SmallCategory I] {A : Type w} [Category.{v} A]

/-- Over the empty category every homology group `H_p(I; D)` is zero.
Catalogue: ht-def-homology-of-a-small-category. -/
theorem isZero_categoryHomology_of_isEmpty [Abelian A] [HasCoproducts.{u} A] [IsEmpty I]
    (D : I ⥤ A) (p : ℕ) : IsZero (categoryHomology D p) :=
  ShortComplex.isZero_homology_of_isZero_X₂ _
    ((IsZero.iff_id_eq_zero _).2 (Sigma.hom_ext _ _ fun σ => isEmptyElim (σ.obj 0).unop))

/-- Over the empty category every cohomology group `H^p(I; D)` is zero.
Catalogue: ht-def-cohomology-of-a-small-category. -/
theorem isZero_categoryCohomology_of_isEmpty [Abelian A] [HasProducts.{u} A] [IsEmpty I]
    (D : I ⥤ A) (p : ℕ) : IsZero (categoryCohomology D p) :=
  ShortComplex.isZero_homology_of_isZero_X₂ _
    ((IsZero.iff_id_eq_zero _).2 (Pi.hom_ext _ _ fun σ => isEmptyElim (σ.obj 0)))

/-- The canonical map `∐_i D(i) ⟶ colim D` coequalizes the faces `d₀, d₁` of the simplicial
replacement: `d₀` keeps the summand of `i₁` and `d₁` moves it along `D(i₁ → i₀)` (the half of
`H_0(I; D) ≅ colim D` that sees the face maps).
Catalogue: ht-def-homology-of-a-small-category. -/
theorem simplicialReplacement_δ_comp_desc [HasCoproducts.{u} A] (D : I ⥤ A) [HasColimit D] :
    D.simplicialReplacement.δ 0 ≫
        (Limits.Sigma.desc fun τ => colimit.ι D (τ.obj 0).unop :
          D.simplicialReplacement _⦋0⦌ ⟶ colimit D) =
      D.simplicialReplacement.δ 1 ≫
        (Limits.Sigma.desc fun τ => colimit.ι D (τ.obj 0).unop :
          D.simplicialReplacement _⦋0⦌ ⟶ colimit D) := by
  refine Sigma.hom_ext _ _ fun σ => ?_
  refine Eq.trans (b := colimit.ι D (σ.obj (Fin.last 1)).unop) ?_ (Eq.symm ?_)
  all_goals
    exact (Sigma.ι_comp_map'_assoc _ _ _ _).trans
      ((congrArg (_ ≫ ·) (Sigma.ι_desc (fun τ : ComposableArrows Iᵒᵖ 0 =>
        colimit.ι D (τ.obj 0).unop) _)).trans (colimit.w D _))

/-- The canonical map `lim D ⟶ ∏_i D(i)` equalizes the cofaces `d⁰, d¹` of the cosimplicial
replacement (the half of `H^0(I; D) ≅ lim D` that sees the coface maps).
Catalogue: ht-def-cohomology-of-a-small-category. -/
theorem lift_comp_cosimplicialReplacement_δ [HasProducts.{u} A] (D : I ⥤ A) [HasLimit D] :
    (Pi.lift fun τ => limit.π D (τ.obj 0) : limit D ⟶ D.cosimplicialReplacement.obj ⦋0⦌) ≫
        D.cosimplicialReplacement.δ 0 =
      (Pi.lift fun τ => limit.π D (τ.obj 0) : limit D ⟶ D.cosimplicialReplacement.obj ⦋0⦌) ≫
        D.cosimplicialReplacement.δ 1 := by
  refine Pi.hom_ext _ _ fun σ => ?_
  dsimp only [CosimplicialObject.δ, cosimplicialReplacement]
  simp only [Category.assoc, Pi.map'_comp_π, Pi.lift_π_assoc]
  exact (limit.w D _).trans (limit.w D _).symm

/-- `H_0(I; D) ≅ colim D`: the canonical map `∐_i D(i) ⟶ colim D` is a cokernel of the
differential `d₁ = δ₀ − δ₁` of the chain complex computing `H_*(I; D)`, and `H_0` is that
cokernel.
See more: Dugger, *A primer on homotopy colimits*, §17.1, unnumbered.
Catalogue: ht-def-homology-of-a-small-category. -/
noncomputable def categoryHomologyZeroIso [Abelian A] [HasCoproducts.{u} A] (D : I ⥤ A)
    [HasColimit D] : categoryHomology D 0 ≅ colimit D := by
  let K := (AlgebraicTopology.alternatingFaceMapComplex A).obj D.simplicialReplacement
  let F := fun τ : ComposableArrows Iᵒᵖ 0 => D.obj (τ.obj (Fin.last 0)).unop
  have hd : K.d 1 0 = D.simplicialReplacement.δ 0 - D.simplicialReplacement.δ 1 := by
    simp only [K, AlgebraicTopology.alternatingFaceMapComplex_obj_d,
      AlgebraicTopology.AlternatingFaceMapComplex.objD, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Fin.val_zero, Fin.val_succ, Fin.succ_zero_eq_one, zero_add, add_zero, pow_zero, pow_one,
      one_smul, neg_smul, sub_eq_add_neg]
  have key {T : A} (g : K.X 0 ⟶ T) (τ : ComposableArrows Iᵒᵖ 0) :
      Sigma.ι F τ ≫ g = Sigma.ι F (ComposableArrows.mk₀ (τ.obj 0)) ≫ g := by
    rw [ComposableArrows.ext₀ (F := τ) (G := ComposableArrows.mk₀ (τ.obj 0)) rfl]
    rfl
  have nat {T : A} (g : K.X 0 ⟶ T) (hg : K.d 1 0 ≫ g = 0) {i j : I} (f : i ⟶ j) :
      D.map f ≫ Sigma.ι F (ComposableArrows.mk₀ (op j)) ≫ g =
        Sigma.ι F (ComposableArrows.mk₀ (op i)) ≫ g := by
    rw [hd, Preadditive.sub_comp, sub_eq_zero] at hg
    have e₀ : Sigma.ι _ (ComposableArrows.mk₁ f.op) ≫ D.simplicialReplacement.δ 0 ≫ g =
        Sigma.ι F (ComposableArrows.mk₀ (op i)) ≫ g := by
      refine (Sigma.ι_comp_map'_assoc _ _ _ _).trans ?_
      refine (congrArg (_ ≫ ·) (key g _)).trans ?_
      refine (congrArg (· ≫ _) ((congrArg (fun x => D.map (Quiver.Hom.unop x))
        ((congrArg (ComposableArrows.mk₁ f.op).map (Subsingleton.elim _ _)).trans
          ((ComposableArrows.mk₁ f.op).map_id _))).trans (D.map_id _))).trans ?_
      exact Category.id_comp _
    have e₁ : Sigma.ι _ (ComposableArrows.mk₁ f.op) ≫ D.simplicialReplacement.δ 1 ≫ g =
        D.map f ≫ Sigma.ι F (ComposableArrows.mk₀ (op j)) ≫ g :=
      (Sigma.ι_comp_map'_assoc _ _ _ _).trans (congrArg (_ ≫ ·) (key g _))
    exact e₁.symm.trans ((congrArg (Sigma.ι _ (ComposableArrows.mk₁ f.op) ≫ ·) hg).symm.trans e₀)
  let c : K.X 0 ⟶ colimit D := Limits.Sigma.desc fun τ => colimit.ι D (τ.obj 0).unop
  have hc : K.d 1 0 ≫ c = 0 := by
    rw [hd, Preadditive.sub_comp, simplicialReplacement_δ_comp_desc, sub_self]
  let desc {T : A} (g : K.X 0 ⟶ T) (hg : K.d 1 0 ≫ g = 0) : colimit D ⟶ T :=
    colimit.desc D
      { pt := T
        ι := { app := fun i => Sigma.ι F (ComposableArrows.mk₀ (op i)) ≫ g
               naturality := fun _ _ f => (nat g hg f).trans (Category.comp_id _).symm } }
  exact K.isoHomologyι₀ ≪≫
    (K.opcyclesIsCokernel 1 0 (ChainComplex.prev ℕ 0)).coconePointUniqueUpToIso
    (CokernelCofork.IsColimit.ofπ c hc desc
      (fun g hg => Sigma.hom_ext _ _ fun τ => by
        refine ((Sigma.ι_desc_assoc _ _ _).trans ?_).trans (key g τ).symm
        exact colimit.ι_desc _ _)
      (fun g hg m hm => colimit.hom_ext fun i => by
        refine ((Sigma.ι_desc_assoc _ (ComposableArrows.mk₀ (op i)) m).symm.trans
          (congrArg (_ ≫ ·) hm)).trans ?_
        dsimp only [desc]
        rw [colimit.ι_desc]
        rfl))

/-- `H^0(I; D) ≅ lim D`: the canonical map `lim D ⟶ ∏_i D(i)` is a kernel of the differential
`d⁰ = δ⁰ − δ¹` of the cochain complex computing `H^*(I; D)`, and `H^0` is that kernel.
See more: Dugger, *A primer on homotopy colimits*, §17.1, unnumbered.
Catalogue: ht-def-cohomology-of-a-small-category. -/
noncomputable def categoryCohomologyZeroIso [Abelian A] [HasProducts.{u} A] (D : I ⥤ A)
    [HasLimit D] : categoryCohomology D 0 ≅ limit D := by
  let K := (AlgebraicTopology.alternatingCofaceMapComplex A).obj D.cosimplicialReplacement
  let F := fun τ : ComposableArrows I 0 => D.obj (τ.obj (Fin.last 0))
  have hd : K.d 0 1 = D.cosimplicialReplacement.δ 0 - D.cosimplicialReplacement.δ 1 := by
    refine (CochainComplex.of_d (V := A) _ _ 0).trans ?_
    simp only [AlgebraicTopology.AlternatingCofaceMapComplex.objD, Fin.sum_univ_succ,
      Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.succ_zero_eq_one, zero_add, add_zero,
      pow_zero, pow_one, one_smul, neg_smul]
    exact (sub_eq_add_neg _ _).symm
  have key {T : A} (g : T ⟶ K.X 0) (τ : ComposableArrows I 0) :
      g ≫ Pi.π F τ = g ≫ Pi.π F (ComposableArrows.mk₀ (τ.obj 0)) := by
    rw [ComposableArrows.ext₀ (F := τ) (G := ComposableArrows.mk₀ (τ.obj 0)) rfl]
    rfl
  have nat {T : A} (g : T ⟶ K.X 0) (hg : g ≫ K.d 0 1 = 0) {i j : I} (f : i ⟶ j) :
      (g ≫ Pi.π F (ComposableArrows.mk₀ i)) ≫ D.map f = g ≫ Pi.π F (ComposableArrows.mk₀ j) := by
    replace hg := sub_eq_zero.1
      ((Preadditive.comp_sub g _ _).symm.trans ((congrArg (g ≫ ·) hd).symm.trans hg))
    have e₀ : (g ≫ D.cosimplicialReplacement.δ 0) ≫ Pi.π _ (ComposableArrows.mk₁ f) =
        g ≫ Pi.π F (ComposableArrows.mk₀ j) := by
      refine (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) (Pi.map'_comp_π _ _ _)).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (key g _)).trans ?_)
      refine (congrArg ((g ≫ Pi.π F (ComposableArrows.mk₀ j)) ≫ ·) ((congrArg D.map
        ((congrArg (ComposableArrows.mk₁ f).map (Subsingleton.elim _ _)).trans
          ((ComposableArrows.mk₁ f).map_id _))).trans (D.map_id _))).trans ?_
      exact Category.comp_id _
    have e₁ : (g ≫ D.cosimplicialReplacement.δ 1) ≫ Pi.π _ (ComposableArrows.mk₁ f) =
        (g ≫ Pi.π F (ComposableArrows.mk₀ i)) ≫ D.map f :=
      (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) (Pi.map'_comp_π _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (key g _))))
    exact e₁.symm.trans ((congrArg (· ≫ Pi.π _ (ComposableArrows.mk₁ f)) hg).symm.trans e₀)
  let l : limit D ⟶ K.X 0 := Pi.lift fun τ => limit.π D (τ.obj 0)
  have hl : l ≫ K.d 0 1 = 0 := (congrArg (l ≫ ·) hd).trans ((Preadditive.comp_sub _ _ _).trans
    (sub_eq_zero.2 (lift_comp_cosimplicialReplacement_δ D)))
  let lift {T : A} (g : T ⟶ K.X 0) (hg : g ≫ K.d 0 1 = 0) : T ⟶ limit D :=
    limit.lift D
      { pt := T
        π := { app := fun i => g ≫ Pi.π F (ComposableArrows.mk₀ i)
               naturality := fun _ _ f => (Category.id_comp _).trans (nat g hg f).symm } }
  exact K.isoHomologyπ₀.symm ≪≫
    (K.cyclesIsKernel 0 1 (CochainComplex.next ℕ 0)).conePointUniqueUpToIso
    (KernelFork.IsLimit.ofι l hl lift
      (fun g hg => Pi.hom_ext _ _ fun τ => by
        refine ((Category.assoc _ _ _).trans ((congrArg (lift g hg ≫ ·) (Pi.lift_π _ τ)).trans
          ?_)).trans (key g τ).symm
        exact limit.lift_π _ _)
      (fun g hg m hm => limit.hom_ext fun i => by
        refine (((congrArg (m ≫ ·) (Pi.lift_π _ (ComposableArrows.mk₀ i))).symm.trans
          (Category.assoc _ _ _).symm).trans (congrArg (· ≫ _) hm)).trans ?_
        dsimp only [lift]
        rw [limit.lift_π]
        rfl))

/-- The free diagram `F_i(a)` of `freeDiagrams` is Mathlib's `evaluationLeftAdjoint A i` applied
to `a`, on morphisms (hence the levels of the bar resolution are `P`-projectives in the sense of
`standardRelativeProjectives`).
Catalogue: ht-con-bar-resolution-of-a-diagram-by-free-diagrams-computing-h-i-d. -/
theorem freeDiagrams_obj_obj_map [HasCoproducts.{u} A] (i : I) (a : A) {t t' : I} (g : t ⟶ t') :
    ((freeDiagrams.obj (op i)).obj a).map g = ((evaluationLeftAdjoint A i).obj a).map g :=
  Sigma.hom_ext _ _ fun h => by
    simp only [freeDiagrams, comp_obj, whiskeringLeft_obj_obj, flip_obj_obj, yoneda_obj_obj,
      sigmaConst_obj_obj, comp_map, flip_obj_map, yoneda_map_app, sigmaConst_obj_map,
      TypeCat.hom_ofHom, TypeCat.Fun.coe_mk, Sigma.ι_comp_map', Category.id_comp,
      evaluationLeftAdjoint, colimit.ι_desc, Cofan.mk_pt, Cofan.mk_ι_app]

/-- The augmentation `∐_{i₀} F_{i₀}(D i₀) ⟶ D` of the bar resolution is an objectwise split
epimorphism (a `P`-epimorphism of the standard projective class), split at `t` by the copy of
`D t` indexed by `𝟙 t` in the summand of `t`.
Catalogue: ht-con-bar-resolution-of-a-diagram-by-free-diagrams-computing-h-i-d. -/
theorem objectwiseSplitEpi_barAugmentation [HasCoproducts.{u} A] (D : I ⥤ A) :
    objectwiseSplitEpi I A (barAugmentation D) := fun t =>
  IsSplitEpi.mk' ⟨Sigma.ι (fun _ : t ⟶ t => D.obj t) (𝟙 t) ≫
    (Sigma.ι (fun σ : ComposableArrows Iᵒᵖ 0 =>
      (uncurry.obj (freeDiagrams ⋙ (whiskeringLeft I A (I ⥤ A)).obj D)).obj
        (σ.obj 0, (σ.obj (Fin.last 0)).unop)) (ComposableArrows.mk₀ (op t))).app t, by
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (Sigma.ι (fun _ : t ⟶ t => D.obj t) (𝟙 t) ≫ ·)
      (NatTrans.congr_app (Sigma.ι_desc _ (ComposableArrows.mk₀ (op t))) t)).trans ?_
    exact (Sigma.ι_desc _ _).trans (D.map_id t)⟩

/-- The augmentation of `barResolution` is `barAugmentation`.
Catalogue: ht-con-bar-resolution-of-a-diagram-by-free-diagrams-computing-h-i-d. -/
theorem barResolution_hom_app_zero [HasCoproducts.{u} A] (D : I ⥤ A) :
    (barResolution D).hom.app (op ⦋0⦌) = barAugmentation D :=
  SimplicialObject.augment_hom_zero _ _ _ _

/-- `F_i(a)` of `freeDiagrams` is Mathlib's `evaluationLeftAdjoint A i` applied to `a`, the free
diagram of Canon's adjunction `freeDiagramAdjunction` (componentwise the identity).
See more: Dugger, *A primer on homotopy colimits*, §17.5, unnumbered.
Catalogue: ht-con-bar-resolution-of-a-diagram-by-free-diagrams-computing-h-i-d. -/
noncomputable def freeDiagramsObjObjIso [HasCoproducts.{u} A] (i : I) (a : A) :
    (freeDiagrams.obj (op i)).obj a ≅ (evaluationLeftAdjoint A i).obj a :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun g =>
    (Category.comp_id _).trans ((freeDiagrams_obj_obj_map i a g).trans (Category.id_comp _).symm)

/-- A chain `i₀ ← i₁ ← ⋯ ← iₙ₊₁` is a chain `i₁ ← ⋯ ← iₙ₊₁` together with an arrow `i₁ → i₀`
into a new first vertex (Mathlib's `ComposableArrows.precomp`).
See more: Dugger, *A primer on homotopy colimits*, §17.5, unnumbered.
Catalogue: ht-con-bar-resolution-of-a-diagram-by-free-diagrams-computing-h-i-d. -/
def composableArrowsSuccEquiv (n : ℕ) :
    (Σ j : I, Σ σ : ComposableArrows Iᵒᵖ n, (σ.obj 0).unop ⟶ j) ≃
      ComposableArrows Iᵒᵖ (n + 1) where
  toFun p := p.2.1.precomp p.2.2.op
  invFun τ := ⟨(τ.obj 0).unop, τ.δ₀, (τ.map' 0 1).unop⟩
  left_inv _ := rfl
  right_inv τ := by
    obtain ⟨F₀, X₀, f₀, rfl⟩ := τ.precomp_surjective
    rfl

/-- Level `0` of the agreement with the comonadic bar resolution of `F ⊣ U`:
`∐_{i₀} F_{i₀}(D i₀) ≅ FU D`.
See more: Dugger, *A primer on homotopy colimits*, §17.5, unnumbered.
Catalogue: ht-con-bar-resolution-of-a-diagram-by-free-diagrams-computing-h-i-d. -/
noncomputable def barResolutionIsoZero [HasCoproducts.{u} A] (D : I ⥤ A) :
    (barResolution D).left _⦋0⦌ ≅ (freeDiagramAdjunction I A).toComonad.barObj D 1 :=
  Sigma.whiskerEquiv (g := fun j : I => (evaluationLeftAdjoint A j).obj (D.obj j))
    { toFun := fun σ => (σ.obj 0).unop
      invFun := fun j => ComposableArrows.mk₀ (op j)
      left_inv := fun σ => ComposableArrows.ext₀ (F := ComposableArrows.mk₀ _) (G := σ) rfl
      right_inv := fun _ => rfl }
    fun _ => (freeDiagramsObjObjIso _ _).symm

/-- The inductive step of the agreement with the comonadic bar resolution of `F ⊣ U`:
`∐_{i₀ ← ⋯ ← iₙ₊₁} F_{i₀}(D iₙ₊₁) ≅ FU(∐_{i₀ ← ⋯ ← iₙ} F_{i₀}(D iₙ))`, by regrouping the
coproduct over the new first vertex `i₀` and the arrow `i₁ → i₀`.
See more: Dugger, *A primer on homotopy colimits*, §17.5, unnumbered.
Catalogue: ht-con-bar-resolution-of-a-diagram-by-free-diagrams-computing-h-i-d. -/
noncomputable def barResolutionIsoSucc [HasCoproducts.{u} A] (D : I ⥤ A) (n : ℕ) :
    (barResolution D).left _⦋n + 1⦌ ≅
      (freeDiagramAdjunction I A).toComonad.obj ((barResolution D).left _⦋n⦌) :=
  (Sigma.whiskerEquiv (composableArrowsSuccEquiv n)
      (f := fun p => (evaluationLeftAdjoint A p.1).obj (D.obj (p.2.1.obj (Fin.last n)).unop))
      (fun _ => freeDiagramsObjObjIso _ _)).symm ≪≫
    (sigmaSigmaIso (fun j : I => Σ σ : ComposableArrows Iᵒᵖ n, (σ.obj 0).unop ⟶ j)
      (fun j p => (evaluationLeftAdjoint A j).obj (D.obj (p.1.obj (Fin.last n)).unop))).symm ≪≫
    Sigma.mapIso fun j =>
      letI := (evaluationAdjunctionRight A j).leftAdjoint_preservesColimits
      (PreservesCoproduct.iso (evaluationLeftAdjoint A j)
        (fun p : Σ σ : ComposableArrows Iᵒᵖ n, (σ.obj 0).unop ⟶ j =>
          D.obj (p.1.obj (Fin.last n)).unop)).symm ≪≫
      (evaluationLeftAdjoint A j).mapIso
        ((sigmaSigmaIso (fun σ : ComposableArrows Iᵒᵖ n => (σ.obj 0).unop ⟶ j)
          (fun σ _ => D.obj (σ.obj (Fin.last n)).unop)).symm ≪≫
        (sigmaObjIso (fun σ : ComposableArrows Iᵒᵖ n => (uncurry.obj (freeDiagrams ⋙
          (whiskeringLeft I A (I ⥤ A)).obj D)).obj (σ.obj 0, (σ.obj (Fin.last n)).unop)) j).symm)

/-- The level isomorphisms `Bₙ ≅ (FU)ⁿ⁺¹ D` between `barResolution D` and Canon's comonadic bar
resolution `(freeDiagramAdjunction I A).BarResolution D` (the `iso` field of that carrier).
See more: Dugger, *A primer on homotopy colimits*, §17.5, unnumbered.
Catalogue: ht-con-bar-resolution-of-a-diagram-by-free-diagrams-computing-h-i-d. -/
noncomputable def barResolutionIso [HasCoproducts.{u} A] (D : I ⥤ A) (n : ℕ) :
    (barResolution D).left _⦋n⦌ ≅ (freeDiagramAdjunction I A).toComonad.barObj D (n + 1) :=
  match n with
  | 0 => barResolutionIsoZero D
  | n + 1 => barResolutionIsoSucc D n ≪≫
      (freeDiagramAdjunction I A).toComonad.mapIso (barResolutionIso D n)

/-- Under `barResolutionIso D 0`, the augmentation of `barResolution D` is the counit
`ε_D : FU D ⟶ D` of `F ⊣ U`, the augmentation `barFace D 0 0` of the comonadic bar resolution
(the `hom_eq` field of `(freeDiagramAdjunction I A).BarResolution D`, with `isoRight` the
identity of `D`).
Catalogue: ht-con-bar-resolution-of-a-diagram-by-free-diagrams-computing-h-i-d. -/
theorem barResolution_hom_app_zero_eq_barFace [HasCoproducts.{u} A] (D : I ⥤ A) :
    (barResolution D).hom.app (op ⦋0⦌) =
      (barResolutionIso D 0).hom ≫ (freeDiagramAdjunction I A).toComonad.barFace D 0 0 := by
  have h₂ (j : I) : Sigma.ι (fun j : I => (evaluationLeftAdjoint A j).obj (D.obj j)) j ≫
      (freeDiagramAdjunction I A).counit.app D = (evaluationAdjunctionRight A j).counit.app D := by
    change Sigma.ι _ j ≫ Limits.Sigma.desc (fun i =>
      ((evaluationAdjunctionRight A i).homEquiv _ _).symm (𝟙 (D.obj i))) = _
    rw [Sigma.ι_desc, Adjunction.homEquiv_counit]
    simp only [evaluation_obj_obj, map_id, Category.id_comp]
  refine (SimplicialObject.augment_hom_zero _ _ _ _).trans (Sigma.hom_ext _ _ fun σ => ?_)
  have h₁ : Sigma.ι _ σ ≫ (barResolutionIso D 0).hom = (freeDiagramsObjObjIso _ _).hom ≫
      Sigma.ι (fun j : I => (evaluationLeftAdjoint A j).obj (D.obj j)) (σ.obj 0).unop :=
    Sigma.ι_comp_map' _ _ _
  refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₁)).symm
  change _ = (_ ≫ _) ≫ (freeDiagramAdjunction I A).counit.app D
  have h₃ : ((freeDiagramsObjObjIso (σ.obj 0).unop (D.obj (σ.obj 0).unop)).hom ≫
      Sigma.ι (fun j : I => (evaluationLeftAdjoint A j).obj (D.obj j)) (σ.obj 0).unop) ≫
        (freeDiagramAdjunction I A).counit.app D =
      (freeDiagramsObjObjIso _ _).hom ≫
        (evaluationAdjunctionRight A (σ.obj 0).unop).counit.app D :=
    (Category.assoc _ _ _).trans (congrArg ((freeDiagramsObjObjIso _ _).hom ≫ ·) (h₂ _))
  refine Eq.trans ?_ h₃.symm
  ext t
  refine Sigma.hom_ext _ _ fun h => ?_
  simp only [Nat.reduceAdd, Fin.isValue, Fin.reduceLast, flip_obj_obj, yoneda_obj_obj,
    uncurry_obj_obj, comp_obj, whiskeringLeft_obj_obj, barAugmentation, colimit.ι_desc,
    Cofan.mk_pt, Cofan.mk_ι_app, op_unop, evaluation_obj_obj, id_obj, NatTrans.comp_app,
    evaluationAdjunctionRight_counit_app_app]
  exact ((congrArg (Sigma.ι _ h ≫ ·) (Category.id_comp _)).trans (Sigma.ι_desc _ _)).symm

/-- Degenerate case: for a diagram `D` that is objectwise zero (e.g. constant at a zero object),
every level `∐_{i₀ ← ⋯ ← iₙ} F_{i₀}(D iₙ)` of the bar resolution is zero.
Catalogue: ht-con-bar-resolution-of-a-diagram-by-free-diagrams-computing-h-i-d. -/
theorem isZero_barResolution_left [HasZeroMorphisms A] [HasCoproducts.{u} A] (D : I ⥤ A)
    (hD : ∀ i, IsZero (D.obj i)) (n : ℕ) : IsZero ((barResolution D).left _⦋n⦌) := by
  refine (IsZero.iff_id_eq_zero _).2 (Sigma.hom_ext _ _ fun σ => ?_)
  refine IsZero.eq_of_src (Functor.isZero _ fun t => ?_) _ _
  exact (IsZero.iff_id_eq_zero _).2 (Sigma.hom_ext _ _ fun _ => (hD _).eq_of_src _ _)

/-- `E_q(D)` agrees, through `h.iso q`, with the diagram `i ↦ E_q(D i, ∅)` of relative homology
groups: the components `E_q(D i) ≅ E_q(D i, ∅)` commute with the structure maps (so `E_q(D)` is
built covariantly from the absolute functor `H`).
Catalogue: ht-con-diagrams-of-homology-cohomology-groups-attached-to-a-diagram. -/
theorem homologyDiagram_map_comp_iso_hom_app {E : Type*} [Category* E] [HasZeroMorphisms E]
    {ι : Type*} {c : ComplexShape ι} (D : I ⥤ TopCat.{w}) (h : TopPair.HomologyPretheory.{w} E c)
    (q : ι) {i j : I} (f : i ⟶ j) :
    (D.homologyDiagram h q).map f ≫ (h.iso q).hom.app (D.obj j) =
      (h.iso q).hom.app (D.obj i) ≫ (h.Hₚ q).map (TopPair.incl.map (D.map f)) :=
  (h.iso q).hom.naturality (D.map f)

/-- `E_q` of the constant diagram at `X` is the constant diagram at `E_q(X)`: every structure
map is the identity.
Catalogue: ht-con-diagrams-of-homology-cohomology-groups-attached-to-a-diagram. -/
theorem homologyDiagram_const_map {E : Type*} [Category* E] [HasZeroMorphisms E] {ι : Type*}
    {c : ComplexShape ι} (X : TopCat.{w}) (h : TopPair.HomologyPretheory.{w} E c) (q : ι)
    {i j : I} (f : i ⟶ j) :
    (((Functor.const I).obj X).homologyDiagram h q).map f = 𝟙 ((h.H q).obj X) :=
  (h.H q).map_id X

/-- `E^q` of the constant diagram at `X` is the constant diagram at `E^q(X)`: every structure
map is the identity.
Catalogue: ht-con-diagrams-of-homology-cohomology-groups-attached-to-a-diagram. -/
theorem cohomologyDiagram_const_map {E : Type*} [Category* E] (X : TopCat.{w})
    (F : TopCat.{w}ᵒᵖ ⥤ E) {i j : Iᵒᵖ} (f : i ⟶ j) :
    (((Functor.const I).obj X).cohomologyDiagram F).map f = 𝟙 (F.obj (op X)) :=
  F.map_id (op X)

/-- `E^q(D)` is natural in the cohomology functor: a natural transformation `α : F ⟶ F'` has
components `F(D i) ⟶ F'(D i)` commuting with the contravariant structure maps of `E^q(D)`.
Catalogue: ht-con-diagrams-of-homology-cohomology-groups-attached-to-a-diagram. -/
theorem cohomologyDiagram_map_comp_app {E : Type*} [Category* E] (D : I ⥤ TopCat.{w})
    {F F' : TopCat.{w}ᵒᵖ ⥤ E} (α : F ⟶ F') {i j : I} (f : i ⟶ j) :
    (D.cohomologyDiagram F).map f.op ≫ α.app (op (D.obj i)) =
      α.app (op (D.obj j)) ≫ (D.cohomologyDiagram F').map f.op :=
  α.naturality (D.map f).op

end CategoryTheory.Functor

namespace PointedTopCat.HomotopyGroupFunctor

/-- `H^p(π_q X)` vanishes when every space `X^k` is a point.
Catalogue: ht-con-cohomology-groups-h-p-q-x-of-a-cosimplicial-pointed-space. -/
theorem isZero_homotopyCohomology_of_subsingleton {n : ℕ} (π : HomotopyGroupFunctor.{u} n)
    (X : CosimplicialObject PointedTopCat.{u}) [∀ k, Subsingleton (X.obj k).right] (p : ℕ) :
    IsZero (X.homotopyCohomology π p) :=
  ShortComplex.isZero_homology_of_isZero_X₂ _ (isZero_obj_of_subsingleton π (X.obj ⦋p⦌))

/-- `H^0(π_q X)` is the kernel of `δ⁰ − δ¹ : π_q(X⁰) ⟶ π_q(X¹)`, through the canonical map
`H^0(π_q X) ⟶ π_q(X⁰)`.
See more: Dugger, *A primer on homotopy colimits*, §18.10, unnumbered.
Catalogue: ht-con-cohomology-groups-h-p-q-x-of-a-cosimplicial-pointed-space. -/
noncomputable def isLimitHomotopyCohomologyZero {n : ℕ} (π : HomotopyGroupFunctor.{u} n)
    (X : CosimplicialObject PointedTopCat.{u}) :
    IsLimit (KernelFork.ofι (f := π.functor.map (X.δ 0) - π.functor.map (X.δ 1))
      ((((AlgebraicTopology.alternatingCofaceMapComplex _).obj
          (((CosimplicialObject.whiskering _ _).obj π.functor).obj X)).isoHomologyπ₀).inv ≫
        HomologicalComplex.iCycles _ 0 : X.homotopyCohomology π 0 ⟶ π.functor.obj (X.obj ⦋0⦌))
      (by
        refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans comp_zero)
        refine (congrArg (_ ≫ ·) ?_).trans (HomologicalComplex.iCycles_d _ 0 1)
        symm
        refine (CochainComplex.of_d (V := AddCommGrpCat.{u}) _ _ 0).trans ?_
        simp only [AlgebraicTopology.AlternatingCofaceMapComplex.objD, Fin.sum_univ_succ,
          Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.succ_zero_eq_one, zero_add,
          add_zero, pow_zero, pow_one, one_smul, neg_smul]
        exact (sub_eq_add_neg _ _).symm)) := by
  let K := (AlgebraicTopology.alternatingCofaceMapComplex _).obj
    (((CosimplicialObject.whiskering _ _).obj π.functor).obj X)
  have hd : K.d 0 1 = π.functor.map (X.δ 0) - π.functor.map (X.δ 1) := by
    refine (CochainComplex.of_d (V := AddCommGrpCat.{u}) _ _ 0).trans ?_
    simp only [AlgebraicTopology.AlternatingCofaceMapComplex.objD, Fin.sum_univ_succ,
      Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.succ_zero_eq_one, zero_add, add_zero,
      pow_zero, pow_one, one_smul, neg_smul]
    exact (sub_eq_add_neg _ _).symm
  let hK := K.cyclesIsKernel 0 1 (CochainComplex.next ℕ 0)
  exact KernelFork.IsLimit.ofι _ _
    (fun g hg => hK.lift (KernelFork.ofι g ((congrArg (g ≫ ·) hd).trans hg)) ≫
      K.isoHomologyπ₀.hom)
    (fun g hg => (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (K.isoHomologyπ₀.hom_inv_id_assoc _)).trans (Fork.IsLimit.lift_ι hK)))
    (fun g hg m hm => (Iso.comp_inv_eq _).1 (Fork.IsLimit.hom_ext hK
      (((Category.assoc _ _ _).trans hm).trans (Fork.IsLimit.lift_ι (t := KernelFork.ofι g
        ((congrArg (g ≫ ·) hd).trans hg)) hK).symm)))

end PointedTopCat.HomotopyGroupFunctor
