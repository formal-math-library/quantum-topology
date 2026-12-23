import Canon.DerivedGeometry.DeRhamHomotopy
import Canon.Lemmas.DerivedGeometry.IndProper.BaseChange
import Canon.Lemmas.DerivedGeometry.IndProper.FibreProductSquares

/-!
# Base change for left adjoints of pullback of D-modules

Reading points at reduced quotients commutes with fibre products by paths, and carries the paths
of the fibre product to those of the de Rham prestacks.  So base change for left adjoints of
pullback of quasi-coherent sheaves gives it for D-modules.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, II.4, 2.

## Main results

* `DerivedGeometry.Prestack.exists_deRhamFibreProductIso`: the comparison of the fibre products.
* `DerivedGeometry.Prestack.IsLeftAdjointableAt.satisfiesLeftBaseChange_deRham`: base change.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {X U V : Prestack k}

/-- The point over the reduced quotient of a point of a de Rham prestack. -/
abbrev deRhamValue (Y : Prestack k) : (deRham Y).points ⟶ Y.points :=
  (DerivedGeometry.fibreProduct Y.proj (animatedAlgebras.reducedPoints k)).ι ≫
    CartesianMonoidalCategory.fst _ _

/-- The square of values of a de Rham prestack is a pullback. -/
theorem isPullback_deRhamValue (Y : Prestack k) :
    IsPullback (deRhamValue Y) (deRham Y).proj Y.proj (animatedAlgebras.reducedPoints k) :=
  isPullback_fibreProduct _ _

/-- A map of de Rham prestacks acts on values as the map. -/
theorem deRhamMap_deRhamValue (φ : X ⟶ V) :
    Hom.points (deRhamMap φ) ≫ deRhamValue V = deRhamValue X ≫ Hom.points φ :=
  by
    change Subcomplex.lift _ (range_deRhamMap_le φ) ≫
      (DerivedGeometry.fibreProduct V.proj (animatedAlgebras.reducedPoints k)).ι ≫
        CartesianMonoidalCategory.fst _ _ = _
    rw [Subcomplex.lift_ι_assoc, Category.assoc, whiskerRight_fst]
    exact (Category.assoc _ _ _).symm

/-- A homotopy on de Rham prestacks acts on values as the homotopy. -/
theorem deRhamHomotopy_deRhamValue (h : X.points ⊗ Δ[1] ⟶ V.points)
    (hh : h ≫ V.proj = CartesianMonoidalCategory.fst _ _ ≫ X.proj) :
    deRhamHomotopy h hh ≫ deRhamValue V = (deRhamValue X ▷ Δ[1]) ≫ h :=
  by
    change deRhamHomotopy h hh ≫
      (DerivedGeometry.fibreProduct V.proj (animatedAlgebras.reducedPoints k)).ι ≫
        CartesianMonoidalCategory.fst _ _ = _
    refine (Subcomplex.lift_ι_assoc _ (range_fibreProductHomotopy_le _ hh)
      (CartesianMonoidalCategory.fst _ _)).trans ?_
    exact CartesianMonoidalCategory.lift_fst _ _

/-- **De Rham prestacks commute with fibre products by paths**, and the paths correspond. -/
theorem exists_deRhamFibreProductIso (f : X ⟶ V) (g : U ⟶ V) :
    ∃ c : deRham (fibreProduct f g) ⟶ fibreProduct (deRhamMap f) (deRhamMap g), IsIso c ∧
      c ≫ fibreProduct.fst (deRhamMap f) (deRhamMap g) = deRhamMap (fibreProduct.fst f g) ∧
      c ≫ fibreProduct.snd (deRhamMap f) (deRhamMap g) = deRhamMap (fibreProduct.snd f g) ∧
      deRhamHomotopy (X := fibreProduct f g) (InfinityCat.pathFibreProduct.homotopy f.hom g.hom)
          (fibreProduct.homotopy_proj f g) =
        (Hom.points c ▷ Δ[1]) ≫
          InfinityCat.pathFibreProduct.homotopy (deRhamMap f).hom (deRhamMap g).hom := by
  let F := fibreProduct f g
  let G := fibreProduct (deRhamMap f) (deRhamMap g)
  let H := InfinityCat.pathFibreProduct.homotopy f.hom g.hom
  let H' := InfinityCat.pathFibreProduct.homotopy (deRhamMap f).hom (deRhamMap g).hom
  let r := animatedAlgebras.reducedPoints k
  have hH := fibreProduct.homotopy_proj f g
  have hH' := fibreProduct.homotopy_proj (deRhamMap f) (deRhamMap g)
  -- the forward map
  let γ : (deRham F).points ⟶ SSet.VerticalPath (deRham V).obj.hom :=
    SSet.VerticalPath.curry _ (deRhamHomotopy (X := F) H hH) (deRhamHomotopy_proj (X := F) H hH)
  have hend : ∀ (e : ∀ {Z : SSet.{u + 1}}, Z ⟶ Z ⊗ Δ[1]) (_ : ∀ {Z}, e ≫
      CartesianMonoidalCategory.fst Z Δ[1] = 𝟙 Z) (φ : F ⟶ V), e ≫ H = Hom.points φ →
      (∀ {Z Z' : SSet.{u + 1}} (a : Z ⟶ Z'), e ≫ a ▷ Δ[1] = a ≫ e) →
      e ≫ deRhamHomotopy (X := F) H hH = Hom.points (deRhamMap φ) := fun e he φ hφ hn => by
    refine (isPullback_deRhamValue V).hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans
        ((congrArg (e ≫ ·) (deRhamHomotopy_deRhamValue (X := F) H hH)).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ H) (hn (deRhamValue F))).trans ?_)
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hφ).trans ?_)
      exact (deRhamMap_deRhamValue φ).symm
    · refine (Category.assoc _ _ _).trans
        ((congrArg (e ≫ ·) (deRhamHomotopy_proj (X := F) H hH)).trans ?_)
      rw [← Category.assoc, he, Category.id_comp]
      exact (Hom.points_proj _).symm
  obtain ⟨φ, hφ₁, hφ₂, hφ₃⟩ := fibreProduct.exists_liftLeft (deRhamMap f) (deRhamMap g)
    (deRhamMap (fibreProduct.fst f g)).hom.left (deRhamMap (fibreProduct.snd f g)).hom.left γ
    ((Over.w (deRhamMap (fibreProduct.fst f g)).hom).trans
      (Over.w (deRhamMap (fibreProduct.snd f g)).hom).symm)
    (by
      refine (SSet.VerticalPath.comp_source _ _).trans
        ((congrArg (SSet.ι₀ ≫ ·) (SSet.VerticalPath.whiskerRight_curry_ev _ _ _)).trans ?_)
      refine (hend SSet.ι₀ (ι₀_fst _) (fibreProduct.fst f g ≫ f)
        (InfinityCat.pathFibreProduct.ι₀_homotopy f.hom g.hom) (fun a => ι₀_comp a)).trans ?_
      refine (isPullback_deRhamValue V).hom_ext ?_ ?_
      · change Hom.points (deRhamMap (fibreProduct.fst f g ≫ f)) ≫ _ =
          (Hom.points (deRhamMap (fibreProduct.fst f g)) ≫ Hom.points (deRhamMap f)) ≫ _
        rw [Category.assoc, deRhamMap_deRhamValue, deRhamMap_deRhamValue,
          ← Category.assoc, deRhamMap_deRhamValue, Category.assoc]
        rfl
      · change Hom.points (deRhamMap (fibreProduct.fst f g ≫ f)) ≫ _ =
          (Hom.points (deRhamMap (fibreProduct.fst f g)) ≫ Hom.points (deRhamMap f)) ≫ _
        rw [Category.assoc, Hom.points_proj, Hom.points_proj, Hom.points_proj])
    (by
      refine (SSet.VerticalPath.comp_target _ _).trans
        ((congrArg (SSet.ι₁ ≫ ·) (SSet.VerticalPath.whiskerRight_curry_ev _ _ _)).trans ?_)
      refine (hend SSet.ι₁ (ι₁_fst _) (fibreProduct.snd f g ≫ g)
        (InfinityCat.pathFibreProduct.ι₁_homotopy f.hom g.hom) (fun a => ι₁_comp a)).trans ?_
      refine (isPullback_deRhamValue V).hom_ext ?_ ?_
      · change Hom.points (deRhamMap (fibreProduct.snd f g ≫ g)) ≫ _ =
          (Hom.points (deRhamMap (fibreProduct.snd f g)) ≫ Hom.points (deRhamMap g)) ≫ _
        rw [Category.assoc, deRhamMap_deRhamValue, deRhamMap_deRhamValue,
          ← Category.assoc, deRhamMap_deRhamValue, Category.assoc]
        rfl
      · change Hom.points (deRhamMap (fibreProduct.snd f g ≫ g)) ≫ _ =
          (Hom.points (deRhamMap (fibreProduct.snd f g)) ≫ Hom.points (deRhamMap g)) ≫ _
        rw [Category.assoc, Hom.points_proj, Hom.points_proj, Hom.points_proj])
  -- the inverse
  have hG₁ : ((fibreProduct.fst (deRhamMap f) (deRhamMap g)).hom.left ≫ deRhamValue X) ≫ X.proj =
      G.proj ≫ r := by
    rw [Category.assoc, (isPullback_deRhamValue X).w, ← Category.assoc]
    exact congrArg (· ≫ r) (Over.w (fibreProduct.fst (deRhamMap f) (deRhamMap g)).hom)
  have hG₂ : ((fibreProduct.snd (deRhamMap f) (deRhamMap g)).hom.left ≫ deRhamValue U) ≫ U.proj =
      G.proj ≫ r := by
    rw [Category.assoc, (isPullback_deRhamValue U).w, ← Category.assoc]
    exact congrArg (· ≫ r) (Over.w (fibreProduct.snd (deRhamMap f) (deRhamMap g)).hom)
  have hG₃ : (H' ≫ deRhamValue V) ≫ V.proj =
      CartesianMonoidalCategory.fst _ _ ≫ G.proj ≫ r := by
    rw [Category.assoc, (isPullback_deRhamValue V).w, reassoc_of% hH']
    rfl
  obtain ⟨ψ, hψ₁, hψ₂, hψ₃⟩ := fibreProduct.exists_liftLeft f g
    ((fibreProduct.fst (deRhamMap f) (deRhamMap g)).hom.left ≫ deRhamValue X)
    ((fibreProduct.snd (deRhamMap f) (deRhamMap g)).hom.left ≫ deRhamValue U)
    (SSet.VerticalPath.curry _ (H' ≫ deRhamValue V) hG₃) (hG₁.trans hG₂.symm)
    (by
      refine (SSet.VerticalPath.comp_source _ _).trans
        ((congrArg (SSet.ι₀ ≫ ·) (SSet.VerticalPath.whiskerRight_curry_ev _ _ _)).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ deRhamValue V)
        (InfinityCat.pathFibreProduct.ι₀_homotopy (deRhamMap f).hom (deRhamMap g).hom)).trans ?_)
      refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      exact congrArg (_ ≫ ·) (deRhamMap_deRhamValue f))
    (by
      refine (SSet.VerticalPath.comp_target _ _).trans
        ((congrArg (SSet.ι₁ ≫ ·) (SSet.VerticalPath.whiskerRight_curry_ev _ _ _)).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ deRhamValue V)
        (InfinityCat.pathFibreProduct.ι₁_homotopy (deRhamMap f).hom (deRhamMap g).hom)).trans ?_)
      refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      exact congrArg (_ ≫ ·) (deRhamMap_deRhamValue g))
  have hψw : ψ ≫ F.proj = G.proj ≫ r := by
    rw [show F.proj = (fibreProduct.fst f g).hom.left ≫ X.proj from
      (Over.w (fibreProduct.fst f g).hom).symm, ← Category.assoc, hψ₁]
    exact hG₁
  let inv : G.points ⟶ (deRham F).points := (isPullback_deRhamValue F).lift ψ G.proj hψw
  have hinv₁ : inv ≫ deRhamValue F = ψ := (isPullback_deRhamValue F).lift_fst _ _ _
  have hinv₂ : inv ≫ (deRham F).proj = G.proj := (isPullback_deRhamValue F).lift_snd _ _ _
  have hφw : φ ≫ G.proj = (deRham F).proj := by
    rw [show G.proj = (fibreProduct.fst (deRhamMap f) (deRhamMap g)).hom.left ≫ (deRham X).proj
      from (Over.w (fibreProduct.fst (deRhamMap f) (deRhamMap g)).hom).symm, ← Category.assoc, hφ₁]
    exact Over.w (deRhamMap (fibreProduct.fst f g)).hom
  let c : deRham F ⟶ G := ObjectProperty.homMk (Over.homMk φ hφw)
  let d : G ⟶ deRham F := ObjectProperty.homMk (Over.homMk inv hinv₂)
  have hφH : (φ ▷ Δ[1]) ≫ H' = deRhamHomotopy (X := F) H hH := by
    refine (comp_whiskerRight_assoc _ _ _ _).symm.trans ?_
    exact (congrArg (fun z => (z ▷ Δ[1]) ≫ SSet.VerticalPath.ev _) hφ₃).trans
      (SSet.VerticalPath.whiskerRight_curry_ev _ _ _)
  have hψH : (ψ ▷ Δ[1]) ≫ H = H' ≫ deRhamValue V := by
    refine (comp_whiskerRight_assoc _ _ _ _).symm.trans ?_
    exact (congrArg (fun z => (z ▷ Δ[1]) ≫ SSet.VerticalPath.ev _) hψ₃).trans
      (SSet.VerticalPath.whiskerRight_curry_ev _ _ _)
  have hψφ : φ ≫ ψ = deRhamValue F := by
    refine fibreProduct.hom_ext_left ?_ ?_ (SSet.VerticalPath.hom_ext _ ?_)
    · rw [Category.assoc, hψ₁, ← Category.assoc, hφ₁]
      exact deRhamMap_deRhamValue (fibreProduct.fst f g)
    · rw [Category.assoc, hψ₂, ← Category.assoc, hφ₂]
      exact deRhamMap_deRhamValue (fibreProduct.snd f g)
    · simp only [comp_whiskerRight, Category.assoc]
      change (φ ▷ Δ[1]) ≫ (ψ ▷ Δ[1]) ≫ H = (deRhamValue F ▷ Δ[1]) ≫ H
      refine (congrArg ((φ ▷ Δ[1]) ≫ ·) hψH).trans ?_
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ deRhamValue V) hφH).trans ?_)
      exact deRhamHomotopy_deRhamValue (X := F) H hH
  have hcd : c ≫ d = 𝟙 _ := by
    refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
    refine (isPullback_deRhamValue F).hom_ext ?_ ?_
    · change (φ ≫ inv) ≫ _ = 𝟙 _ ≫ _
      rw [Category.assoc, hinv₁, hψφ, Category.id_comp]
    · change (φ ≫ inv) ≫ _ = 𝟙 _ ≫ _
      rw [Category.assoc, hinv₂, hφw, Category.id_comp]
  have hdc : d ≫ c = 𝟙 _ := by
    refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
    change inv ≫ φ = 𝟙 _
    refine fibreProduct.hom_ext_left ?_ ?_ (SSet.VerticalPath.hom_ext _ ?_)
    · rw [Category.assoc, hφ₁, Category.id_comp]
      refine (isPullback_deRhamValue X).hom_ext ?_ ?_
      · refine ((Category.assoc _ _ _).trans
          (congrArg (inv ≫ ·) (deRhamMap_deRhamValue (fibreProduct.fst f g)))).trans ?_
        rw [← Category.assoc, hinv₁]
        exact hψ₁
      · refine ((Category.assoc _ _ _).trans
          (congrArg (inv ≫ ·) (Hom.points_proj _))).trans ?_
        rw [hinv₂]
        exact (Over.w (fibreProduct.fst (deRhamMap f) (deRhamMap g)).hom).symm
    · rw [Category.assoc, hφ₂, Category.id_comp]
      refine (isPullback_deRhamValue U).hom_ext ?_ ?_
      · refine ((Category.assoc _ _ _).trans
          (congrArg (inv ≫ ·) (deRhamMap_deRhamValue (fibreProduct.snd f g)))).trans ?_
        rw [← Category.assoc, hinv₁]
        exact hψ₂
      · refine ((Category.assoc _ _ _).trans
          (congrArg (inv ≫ ·) (Hom.points_proj _))).trans ?_
        rw [hinv₂]
        exact (Over.w (fibreProduct.snd (deRhamMap f) (deRhamMap g)).hom).symm
    · simp only [comp_whiskerRight, Category.assoc, Category.id_comp]
      change (inv ▷ Δ[1]) ≫ (φ ▷ Δ[1]) ≫ H' = H'
      rw [hφH]
      refine (isPullback_deRhamValue V).hom_ext ?_ ?_
      · refine (Category.assoc _ _ _).trans
          ((congrArg ((inv ▷ Δ[1]) ≫ ·) (deRhamHomotopy_deRhamValue (X := F) H hH)).trans ?_)
        refine (comp_whiskerRight_assoc _ _ _ _).symm.trans ?_
        exact (congrArg (fun z => (z ▷ Δ[1]) ≫ H) hinv₁).trans hψH
      · refine (Category.assoc _ _ _).trans
          ((congrArg ((inv ▷ Δ[1]) ≫ ·) (deRhamHomotopy_proj (X := F) H hH)).trans ?_)
        refine (whiskerRight_fst_assoc _ _ _).trans ?_
        exact (congrArg (_ ≫ ·) hinv₂).trans hH'.symm
  exact ⟨c, ⟨d, hcd, hdc⟩, ObjectProperty.hom_ext _ (Over.OverMorphism.ext hφ₁),
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext hφ₂), hφH.symm⟩

variable [Algebra ℚ k] [InnerFibration (moduleFamilyProj k)]
  [SSet.Quasicategory (moduleFamily k)]

/-- **Base change for D-modules**: left adjoints of pullback of D-modules along `f` and along its
base change along `g` satisfy base change for the transformation of the paths. -/
theorem IsLeftAdjointableAt.satisfiesLeftBaseChange_deRham [Quasicategory (DGAlgebra k)]
    (hm : InfinityCat.IsCoCartesianFamily (moduleFamilyProj k))
    (hQ : ∀ W : Prestack k, Quasicategory (QCoh W : SSet.{u + 1})) {f : X ⟶ V}
    (hf : IsLeftAdjointableAt (deRhamMap f) (𝟙 (deRham V))) (g : U ⟶ V)
    {L : (⟨_, hQ (deRham X)⟩ : QCat.{u + 1}) ⟶ ⟨_, hQ (deRham V)⟩}
    (adj : InfinityCat.Adjunction L (ObjectProperty.homMk (underlyingPullback (deRhamMap f))))
    {L' : (⟨_, hQ (deRham (fibreProduct f g))⟩ : QCat.{u + 1}) ⟶ ⟨_, hQ (deRham U)⟩}
    (adj' : InfinityCat.Adjunction L'
      (ObjectProperty.homMk (underlyingPullback (deRhamMap (fibreProduct.snd f g))))) :
    InfinityCat.SatisfiesLeftBaseChange adj adj'
      (ObjectProperty.homMk (underlyingPullback (deRhamMap (fibreProduct.fst f g))))
      (ObjectProperty.homMk (underlyingPullback (deRhamMap g)))
      (fibreProduct.dmodTransformation f g) := by
  obtain ⟨c, hc, hc₁, hc₂, hcH⟩ := exists_deRhamFibreProductIso f g
  exact hf.satisfiesLeftBaseChange_of_eq hm hQ (deRhamMap g) c hc₁.symm hc₂.symm
    (pullbackHomotopy_precomp c _ (fibreProduct.homotopy_proj (deRhamMap f) (deRhamMap g)) _ hcH)
    adj adj'

end DerivedGeometry.Prestack
