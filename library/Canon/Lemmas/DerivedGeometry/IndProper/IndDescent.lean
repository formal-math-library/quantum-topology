import Canon.DerivedGeometry.LocallyAlmostFiniteType
import Canon.Lemmas.DerivedGeometry.IndProper.AdjointableSquares
import Canon.Lemmas.DerivedGeometry.IndProper.ColimitDeRham
import Canon.Lemmas.DerivedGeometry.IndProper.DeRhamBaseChange
import Canon.Lemmas.DerivedGeometry.IndProper.DiscretePoints
import Canon.Lemmas.DerivedGeometry.IndProper.IndSchemeStages

/-!
# De Rham maps of ind-proper maps are universally left adjointable

Let `f : Y ⟶ Z` be a map of prestacks locally almost of finite type that is ind-proper on reduced
algebras.  Up to a path, a point of `Z_dR` over an affine prestack comes from a point of `Z` over
a reduced algebra of finite type `R`.  There the base change of `f` is, in de Rham prestacks, the
map of an ind-scheme ind-proper over `Spec R`.  So `f_dR` is universally left adjointable as soon
as the de Rham maps of proper maps to such affine schemes are.

## Main results

* `DerivedGeometry.Prestack.exists_reducedFiniteType_point`: points of de Rham prestacks.
* `DerivedGeometry.Prestack.IsIndProperOnReduced.isUniversallyLeftAdjointable_deRhamMap`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet AlgebraicGeometry InfinityCat MonoidalCategory

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- A map of prestacks carries discrete edges to discrete edges. -/
theorem HasDiscreteEdge.map {Y Z : Prestack k} (φ : Y ⟶ Z) {A B : CommAlgCat.{u} k} {f : A ⟶ B}
    {x z : Y.points _⦋0⦌} (h : HasDiscreteEdge Y f x z) :
    HasDiscreteEdge Z f ((Hom.points φ).app _ x) ((Hom.points φ).app _ z) := by
  obtain ⟨e, h₁, h₀, hp⟩ := h
  refine ⟨(Hom.points φ).app _ e, ?_, ?_, ?_⟩
  · rw [← SSet.δ_naturality_apply, h₁]
  · rw [← SSet.δ_naturality_apply, h₀]
  · rw [← NatTrans.comp_app_apply, Hom.points_proj, hp]

/-- Two points with a vertical edge between them are joined by a vertical path. -/
theorem exists_verticalPath_of_edge {E B : SSet.{u}} {p : E ⟶ B} (e : E _⦋1⦌) {b : B _⦋0⦌}
    (he : p.app _ e = B.σ 0 b) :
    ∃ γ : (SSet.VerticalPath p) _⦋0⦌, (SSet.VerticalPath.source p).app _ γ = E.δ 1 e ∧
      (SSet.VerticalPath.target p).app _ γ = E.δ 0 e := by
  let Φ : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ E :=
    CartesianMonoidalCategory.snd _ _ ≫ SSet.yonedaEquiv.symm e
  have hΦ : Φ ≫ p = CartesianMonoidalCategory.fst _ _ ≫ SSet.const b := by
    rw [Category.assoc, show SSet.yonedaEquiv.symm e ≫ p = SSet.const b from
      SSet.yonedaEquiv.injective (by
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, he]
        exact congrArg (fun φ => B.map φ b) (Quiver.Hom.unop_inj
          (SimplexCategory.isTerminalZero.hom_ext _ _))), SSet.comp_const, SSet.comp_const]
  refine ⟨SSet.yonedaEquiv (SSet.VerticalPath.curry p Φ hΦ), ?_, ?_⟩
  · rw [← SSet.yonedaEquiv_comp, SSet.VerticalPath.comp_source,
      SSet.VerticalPath.whiskerRight_curry_ev, InfinityCat.ι₀_snd_yonedaEquiv_symm,
      SSet.yonedaEquiv_const]
  · rw [← SSet.yonedaEquiv_comp, SSet.VerticalPath.comp_target,
      SSet.VerticalPath.whiskerRight_curry_ev, InfinityCat.ι₁_snd_yonedaEquiv_symm,
      SSet.yonedaEquiv_const]

/-- **A point of a de Rham prestack over an affine one comes, up to a path, from a point over a
reduced algebra of finite type.** -/
theorem exists_reducedFiniteType_point {Z : Prestack k}
    (hZ : PreservesFilteredColimitsOfTruncated 0 Z) {A : (animatedAlgebras k) _⦋0⦌}
    (t : Spec A ⟶ deRham Z) :
    ∃ (R : (reducedFiniteType k).FullSubcategory)
      (s : Spec ((reducedFiniteTypeAlgebras k).app (op ⦋0⦌) (ComposableArrows.mk₀ R)) ⟶ Z)
      (t₀ : Spec A ⟶ deRham (Spec ((reducedFiniteTypeAlgebras k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ R))))
      (ι : Spec A ⟶ pathReplacement (t₀ ≫ deRhamMap s)),
      ι ≫ pathReplacement.proj (t₀ ≫ deRhamMap s) = t ∧
        ι ≫ fibreProduct.snd (𝟙 _) (t₀ ≫ deRhamMap s) = 𝟙 _ := by
  have := animatedAlgebras.quasicategory k
  have hb := HomInitial.isStronglyInitial_identity A
  have sq : ∀ (Y : Prestack k) n, IsPullback ((deRhamValue Y).app n) ((deRham Y).proj.app n)
      (Y.proj.app n) ((animatedAlgebras.reducedPoints k).app n) := fun Y n =>
    (isPullback_deRhamValue Y).map ((CategoryTheory.evaluation _ _).obj n)
  simp only [Types.isPullback_iff] at sq
  obtain ⟨p, hp⟩ : ∃ p, (Hom.points t).app (op ⦋0⦌) (Spec.identityPoint A) = p := ⟨_, rfl⟩
  have hpA : (deRham Z).proj.app _ p = A := by
    rw [← hp, ← NatTrans.comp_app_apply, Hom.points_proj]
    exact Spec.proj_identityPoint A
  let B : CommAlgCat.{u} k :=
    (CommAlgCat.nilradicalReduction k).obj (nerveEquiv ((animatedAlgebras.piZero k).app _ A))
  have : IsReduced B := ReducedPoints.isReduced_quotient_nilradical
  have hB : (animatedAlgebras.reducedPoints k).app _ A = ReducedPoints.discreteAlgebra B :=
    congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  obtain ⟨z, hz⟩ : ∃ z, (deRhamValue Z).app (op ⦋0⦌) p = z := ⟨_, rfl⟩
  have hzB : Z.proj.app _ z = ReducedPoints.discreteAlgebra B := by
    rw [← hz, ← ConcreteCategory.comp_apply, (sq Z (op ⦋0⦌)).1, ConcreteCategory.comp_apply, hpA,
      hB]
  obtain ⟨S, hS, z₀, hz₀, hedge⟩ := exists_subalgebra_point hZ hzB
  let R : (reducedFiniteType k).FullSubcategory :=
    ⟨CommAlgCat.of k S, (Subalgebra.fg_iff_finiteType _).mp hS,
      isReduced_of_injective S.val Subtype.val_injective⟩
  obtain ⟨R', hR'⟩ : ∃ a, (reducedFiniteTypeAlgebras k).app (op ⦋0⦌) (ComposableArrows.mk₀ R) = a :=
    ⟨_, rfl⟩
  have hR : R' = ReducedPoints.discreteAlgebra (CommAlgCat.of k S) := hR'.symm.trans
    (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
  suffices ∃ (s : Spec R' ⟶ Z) (t₀ : Spec A ⟶ deRham (Spec R'))
      (ι : Spec A ⟶ pathReplacement (t₀ ≫ deRhamMap s)),
      ι ≫ pathReplacement.proj (t₀ ≫ deRhamMap s) = t ∧
        ι ≫ fibreProduct.snd (𝟙 _) (t₀ ≫ deRhamMap s) = 𝟙 _ by
    refine ⟨R, ?_⟩
    rw [hR']
    exact this
  obtain ⟨σ, hσ, hσz⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial Z.property
    (Spec R').proj (HomInitial.isStronglyInitial_identity R') z₀
    (hz₀.trans (hR.symm.trans (Spec.proj_identityPoint R').symm))
  let s : Spec R' ⟶ Z := ObjectProperty.homMk (Over.homMk σ hσ)
  obtain ⟨w, hw, hwB⟩ := exists_discreteEdge (Y := Spec R')
    (CommAlgCat.ofHom S.val : CommAlgCat.of k S ⟶ B) ((Spec.proj_identityPoint R').trans hR)
  obtain ⟨p₀, hp₀, hp₀A⟩ := (sq (Spec R') (op ⦋0⦌)).2.2 w A (hwB.trans hB.symm)
  obtain ⟨τ, hτ, hτp⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial
    (deRham (Spec R')).property (Spec A).proj hb p₀
    (hp₀A.trans (Spec.proj_identityPoint A).symm)
  let t₀ : Spec A ⟶ deRham (Spec R') := ObjectProperty.homMk (Over.homMk τ hτ)
  refine ⟨s, t₀, ?_⟩
  obtain ⟨e, he₁, he₀, hep⟩ : HasDiscreteEdge Z (𝟙 B) z ((Hom.points s).app _ w) :=
    exists_discreteEdge_of_comp (Category.comp_id _) hedge (by
      have hw' := hw.map s
      rwa [show (Hom.points s).app _ (Spec.identityPoint R') = z₀ from hσz] at hw')
  have hσe : (animatedAlgebras.reducedPoints k).app _ ((animatedAlgebras k).σ 0 A) =
      Z.proj.app _ e := by
    rw [SSet.σ_naturality_apply, hB, hep, ← SSet.σ_naturality_apply]
    exact congrArg _ (ComposableArrows.ext₁ rfl rfl (by simp; rfl))
  obtain ⟨E, hE, hEA⟩ := (sq Z (op ⦋1⦌)).2.2 e _ hσe.symm
  obtain ⟨p', hp'⟩ :
      ∃ p', (Hom.points (t₀ ≫ deRhamMap s)).app (op ⦋0⦌) (Spec.identityPoint A) = p' := ⟨_, rfl⟩
  have hp'A : (deRham Z).proj.app _ p' = A := by
    rw [← hp', ← NatTrans.comp_app_apply, Hom.points_proj]
    exact Spec.proj_identityPoint A
  have hp'z : (deRhamValue Z).app _ p' = (Hom.points s).app _ w := by
    rw [← hp', show Hom.points (t₀ ≫ deRhamMap s) = τ ≫ Hom.points (deRhamMap s) from rfl,
      NatTrans.comp_app_apply, show τ.app _ (Spec.identityPoint A) = p₀ from hτp,
      ← NatTrans.comp_app_apply, deRhamMap_deRhamValue, NatTrans.comp_app_apply, hp₀]
  have hE₁ : (deRham Z).points.δ 1 E = p := (sq Z (op ⦋0⦌)).2.1 _ _
    ⟨by rw [SSet.δ_naturality_apply, hE, he₁, hz],
      (by
        rw [SSet.δ_naturality_apply, hEA, hpA]
        exact (animatedAlgebras k).δ_comp_σ_succ_apply (0 : Fin 1) A)⟩
  have hE₀ : (deRham Z).points.δ 0 E = p' := (sq Z (op ⦋0⦌)).2.1 _ _
    ⟨by rw [SSet.δ_naturality_apply, hE, he₀, hp'z],
      (by
        rw [SSet.δ_naturality_apply, hEA, hp'A]
        exact (animatedAlgebras k).δ_comp_σ_self_apply (0 : Fin 1) A)⟩
  obtain ⟨γ₀, hγs, hγt⟩ := exists_verticalPath_of_edge E hEA
  let b₀ : (Spec A).points ⟶ Limits.pullback (deRham Z).proj (deRham Z).proj :=
    Limits.pullback.lift (Hom.points t) (Hom.points (t₀ ≫ deRhamMap s))
      ((Hom.points_proj t).trans (Hom.points_proj _).symm)
  have hγ₀ : (SSet.VerticalPath.ends (deRham Z).proj).app (op ⦋0⦌) γ₀ =
      b₀.app (op ⦋0⦌) (Spec.identityPoint A) := by
    have hsq : IsPullback ((Limits.pullback.fst (deRham Z).proj (deRham Z).proj).app (op ⦋0⦌))
        ((Limits.pullback.snd (deRham Z).proj (deRham Z).proj).app (op ⦋0⦌))
        ((deRham Z).proj.app (op ⦋0⦌)) ((deRham Z).proj.app (op ⦋0⦌)) :=
      (IsPullback.of_hasPullback _ _).map ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌))
    refine ((Types.isPullback_iff _ _ _ _).1 hsq).2.1 _ _ ⟨?_, ?_⟩
    · rw [← NatTrans.comp_app_apply, SSet.VerticalPath.ends_fst, hγs, hE₁,
        ← NatTrans.comp_app_apply, Limits.pullback.lift_fst, hp]
    · rw [← NatTrans.comp_app_apply, SSet.VerticalPath.ends_snd, hγt, hE₀,
        ← NatTrans.comp_app_apply, Limits.pullback.lift_snd, hp']
  obtain ⟨γ, hγ, -⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial
    (deRham Z).property.leftFibrations_ends b₀ hb γ₀ hγ₀
  obtain ⟨φ, h₁, h₂, -⟩ := fibreProduct.exists_liftLeft (𝟙 (deRham Z)) (t₀ ≫ deRhamMap s)
    (Hom.points t) (𝟙 _) γ
    ((Hom.points_proj t).trans (Category.id_comp _).symm)
    (by
      rw [← SSet.VerticalPath.ends_fst, ← Category.assoc]
      exact ((congrArg (· ≫ Limits.pullback.fst _ _) hγ).trans
        (Limits.pullback.lift_fst _ _ _)).trans
        (Category.comp_id _).symm)
    (by
      rw [← SSet.VerticalPath.ends_snd, ← Category.assoc]
      exact ((congrArg (· ≫ Limits.pullback.snd _ _) hγ).trans
        (Limits.pullback.lift_snd _ _ _)).trans
        (Category.id_comp _).symm)
  refine ⟨ObjectProperty.homMk (Over.homMk φ ?_), ObjectProperty.hom_ext _
    (Over.OverMorphism.ext h₁), ObjectProperty.hom_ext _ (Over.OverMorphism.ext h₂)⟩
  rw [← Over.w (fibreProduct.snd (𝟙 (deRham Z)) (t₀ ≫ deRhamMap s)).hom, reassoc_of% h₂]

variable [Algebra ℚ k] [InnerFibration (moduleFamilyProj k)]
  [SSet.Quasicategory (moduleFamily k)]
  [∀ T : Prestack k, HasShift (qcohHo.obj (op T)) ℤ]
  [∀ T : Prestack k, Preadditive (qcohHo.obj (op T))]
  [∀ T : Prestack k, HasZeroObject (qcohHo.obj (op T))]
  [∀ (T : Prestack k) (n : ℤ), (shiftFunctor (qcohHo.obj (op T)) n).Additive]
  [∀ T : Prestack k, Pretriangulated (qcohHo.obj (op T))]
  [∀ T : Prestack k, CategoryTheory.IsTriangulated (qcohHo.obj (op T))]
  [∀ T : Prestack k, HasCoproducts.{u} (qcohHo.obj (op T))]
  [∀ {S T : Prestack k} (φ : S ⟶ T), (sheafPullback φ).CommShift ℤ]
  [∀ {S T : Prestack k} (φ : S ⟶ T), (sheafPullback φ).IsTriangulated]
  [∀ {S T : Prestack k} (φ : S ⟶ T) (I : Type u),
    PreservesColimitsOfShape (Discrete I) (sheafPullback φ)]
  [SSet.Quasicategory (DGAlgebra k)] [IsNoetherianRing k]

/-- **The de Rham map of a map ind-proper on reduced algebras is universally left adjointable**,
when those of proper maps to reduced affine schemes of finite type are. -/
theorem IsIndProperOnReduced.isUniversallyLeftAdjointable_deRhamMap
    (hm : InfinityCat.IsCoCartesianFamily (moduleFamilyProj k))
    (hpt : ∀ (X' V' : Prestack k) (φ : X' ⟶ V'), IsUniversallyLeftAdjointable φ →
      ∀ (U' : Prestack k) (g : U' ⟶ V'), IsLeftAdjointableAt φ g)
    (hproper : ∀ (R : (reducedFiniteType k).FullSubcategory)
      (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k)))
      (q : X ⟶ (algSpec (CommRingCat.of k)).obj (op R.obj)), IsProper q.left →
        IsUniversallyLeftAdjointable
          ((functorDeRham k).map ((Scheme.schemePoints (CommRingCat.of k)).map q)))
    {Y Z : Prestack k} {f : Y ⟶ Z} (hf : IsIndProperOnReduced f)
    (hY : IsLocallyAlmostOfFiniteType Y) (hZ : IsLocallyAlmostOfFiniteType Z) :
    IsUniversallyLeftAdjointable (deRhamMap f) := by
  rw [isUniversallyLeftAdjointable_iff_forall]
  intro A t
  obtain ⟨R, s, t₀, ι, hι₀, hι₁⟩ := exists_reducedFiniteType_point (hZ.2 0) t
  refine HasKeptUniversalArrows.of_path ?_ ι hι₀ hι₁
  obtain ⟨c, hc, -, hc₂, -⟩ := exists_deRhamFibreProductIso f s
  have : IsIso (Hom.points c) :=
    inferInstanceAs (IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map c))
  refine HasKeptUniversalArrows.of_snd ((hasKeptUniversalArrows_comp_iff
    (isPointwiseEquivalence_of_rlp (MorphismProperty.of_isIso _ (Hom.points c))) _ t₀).1 ?_)
  rw [hc₂]
  obtain ⟨J, _, _, D, q, hD, hq, e₀, e, he₀, -, he, hsq⟩ := hf R s
  have := fun a => ReducedPoints.locallyOfFinitePresentation_of_isProper (q.app a) (hq a)
  obtain ⟨Ψ₀, Ψ, hΨ₀, hΨ, w⟩ :=
    exists_deRham_colimit (hY.2 0) (hZ.2 0) f s D q hq he₀ he hsq
  exact isUniversallyLeftAdjointable_iff_forall.1 ((isUniversallyLeftAdjointable_functorDeRham_desc
    D hm hpt hproper hD q hq).of_square hΨ hΨ₀ w) A t₀

end DerivedGeometry.Prestack

end
