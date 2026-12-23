import Canon.DerivedGeometry.DeRham.Sanity
import Canon.DerivedGeometry.DeRhamHomotopy
import Canon.DerivedGeometry.PrestackFibreProduct.Sanity
import Canon.Lemmas.DerivedGeometry.DG.BaseChangeEdgeEnds
import Canon.Lemmas.DerivedGeometry.TwistedDModules

/-!
# Tests of homotopies of maps of de Rham prestacks

The homotopy on de Rham prestacks joins the maps of de Rham prestacks of the two ends, so it is not
constant when these differ.  It depends on the given homotopy at reduced quotients alone, and for a
transformation of prestacks in groupoids it is the homotopy of the transformation.

The transformation of D-modules to a fibre product runs between the two composite pullbacks and is
invertible.  It comes from the transformation for quasi-coherent sheaves on the fibre product of the
de Rham prestacks, and along the map of a square that commutes up to a path it is the transformation
of the path.  For two points that are joined by a path its ends differ.  Along the automorphism `-1`
of the identity of the classifying prestack of the signs it is negation of a D-module that is free
of rank one.
-/

namespace DerivedGeometry.Prestack.DeRhamHomotopySanity

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory SSet Opposite

variable {k : Type u} [CommRing k] {X Y : Prestack k} (f g : X ⟶ Y)
  (h : X.points ⊗ Δ[1] ⟶ Y.points) (hh : h ≫ Y.proj = fst _ _ ≫ X.proj)

/-- The homotopy starts at the map of de Rham prestacks of the first end. -/
theorem ι₀_deRhamHomotopy (h₀ : ι₀ ≫ h = Hom.points f) :
    ι₀ ≫ deRhamHomotopy h hh = Hom.points (deRhamMap f) :=
  end_fibreProductHomotopy (animatedAlgebras.reducedPoints k) hh ι₀ (by intros; simp) h₀
    (range_deRhamMap_le f)

/-- The homotopy ends at the map of de Rham prestacks of the second end. -/
theorem ι₁_deRhamHomotopy (h₁ : ι₁ ≫ h = Hom.points g) :
    ι₁ ≫ deRhamHomotopy h hh = Hom.points (deRhamMap g) :=
  end_fibreProductHomotopy (animatedAlgebras.reducedPoints k) hh ι₁ (by intros; simp) h₁
    (range_deRhamMap_le g)

/-- The point over the reduced quotient of a point of the de Rham prestack. -/
noncomputable abbrev pointOverReduced (W : Prestack k) : (deRham W).points ⟶ W.points :=
  (DerivedGeometry.fibreProduct W.proj (animatedAlgebras.reducedPoints k)).ι ≫ fst _ _

/-- At an algebra it is the homotopy at the point over the reduced quotient. -/
theorem deRhamHomotopy_point :
    deRhamHomotopy h hh ≫ pointOverReduced Y = pointOverReduced X ▷ Δ[1] ≫ h :=
  (Subcomplex.lift_ι_assoc _ _ _).trans (lift_fst _ _)

/-- Restricted along a map, the homotopy on de Rham prestacks is that of the restricted homotopy. -/
theorem deRhamHomotopy_precomp {T : Prestack k} (φ : T ⟶ X) {G : T.points ⊗ Δ[1] ⟶ Y.points}
    (hG : G ≫ Y.proj = fst _ _ ≫ T.proj) (e : G = Hom.points φ ▷ Δ[1] ≫ h) :
    deRhamHomotopy G hG = Hom.points (deRhamMap φ) ▷ Δ[1] ≫ deRhamHomotopy h hh := by
  subst e
  rfl

/-- Two homotopies give the same homotopy on de Rham prestacks exactly when they agree at the points
over reduced quotients. -/
theorem deRhamHomotopy_eq_iff {h' : X.points ⊗ Δ[1] ⟶ Y.points}
    (hh' : h' ≫ Y.proj = fst _ _ ≫ X.proj) :
    deRhamHomotopy h hh = deRhamHomotopy h' hh' ↔
      ∀ d (x : X.points.obj d) (t : (Δ[1] : SSet.{u + 1}).obj d),
        (∃ A, X.proj.app d x = (animatedAlgebras.reducedPoints k).app d A) →
          h.app d (x, t) = h'.app d (x, t) := by
  refine ⟨fun e d x t ⟨A, hA⟩ => ?_, fun e => ?_⟩
  · exact congrArg (fun m : (deRham X).points ⊗ Δ[1] ⟶ (deRham Y).points =>
      (m.app d (⟨(x, A), hA⟩, t)).1.1) e
  · ext d ⟨⟨⟨x, A⟩, hA⟩, t⟩
    exact Subtype.ext (Prod.ext (e d x t ⟨A, hA⟩) rfl)

/-- **Agreement with prestacks in groupoids**: if over discrete algebras the homotopy is that of a
transformation `α`, then the homotopy on de Rham prestacks is that of `α`. -/
theorem exists_deRhamHomotopy_comp_iso {X' Y' : ClassicalPrestack k}
    {p : X'.points ⟶ X.points} {q : Y'.points ⟶ Y.points}
    (hp : IsPullback p X'.pointsProjection X.proj (animatedAlgebras.ofAlgebraFunctor k))
    (hq : IsPullback q Y'.pointsProjection Y.proj (animatedAlgebras.ofAlgebraFunctor k))
    {F G : X'.toBasedCategory ⥤ᵇ Y'.toBasedCategory} (α : F ⟶ G)
    (hα : p ▷ Δ[1] ≫ h = InfinityCat.nerveHomotopy α.toNatTrans ≫ q) :
    ∃ (e : deRham X ≅ X'.deRham) (e' : deRham Y ≅ Y'.deRham),
      deRhamHomotopy h hh ≫ Hom.points e'.hom =
        Hom.points e.hom ▷ Δ[1] ≫ ClassicalPrestack.deRhamHomotopy α := by
  have key {A A' B P P' Q Q' : SSet.{u + 1}} (e : A ⟶ A') (i : A' ⟶ P) (p : P ⟶ P')
      {H : P' ⊗ Δ[1] ⟶ Q'} {N : P ⊗ Δ[1] ⟶ Q} {K : A' ⊗ Δ[1] ⟶ B} {j : B ⟶ Q} {q : Q ⟶ Q'}
      (hN : p ▷ Δ[1] ≫ H = N ≫ q) (hK : K ≫ j = i ▷ Δ[1] ≫ N) :
      (e ≫ i ≫ p) ▷ Δ[1] ≫ H = (e ▷ Δ[1] ≫ K) ≫ j ≫ q := by
    simp only [comp_whiskerRight, Category.assoc, hN, reassoc_of% hK]
  have hX := isPullback_fibreProduct X.proj (animatedAlgebras.reducedPoints k)
  have hX' := (isPullback_fibreProduct X'.pointsProjection
    (animatedAlgebras.reducedPiZero k)).paste_horiz hp
  have hY := isPullback_fibreProduct Y.proj (animatedAlgebras.reducedPoints k)
  have hY' := (isPullback_fibreProduct Y'.pointsProjection
    (animatedAlgebras.reducedPiZero k)).paste_horiz hq
  refine ⟨ObjectProperty.isoMk _ (Over.isoMk (hX.isoIsPullback _ _ hX')
    (hX.isoIsPullback_hom_snd _ _ hX')), ObjectProperty.isoMk _ (Over.isoMk
    (hY.isoIsPullback _ _ hY') (hY.isoIsPullback_hom_snd _ _ hY')), hY'.hom_ext ?_ ?_⟩
  · refine (Category.assoc _ _ _).trans ((congrArg (deRhamHomotopy h hh ≫ ·)
      (hY.isoIsPullback_hom_fst _ _ hY')).trans ((deRhamHomotopy_point h hh).trans ?_))
    refine (congrArg (· ▷ Δ[1] ≫ h) (hX.isoIsPullback_hom_fst _ _ hX').symm).trans ?_
    exact key _ _ _ hα ((Subcomplex.lift_ι_assoc _ _ _).trans (lift_fst _ _))
  · refine (Category.assoc _ _ _).trans ((congrArg (deRhamHomotopy h hh ≫ ·)
      (hY.isoIsPullback_hom_snd _ _ hY')).trans ((deRhamHomotopy_proj h hh).trans ?_))
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (ClassicalPrestack.deRhamHomotopy_proj α))).symm
    refine Eq.trans ?_ (whiskerRight_fst_assoc _ _ _).symm
    exact congrArg (fst _ _ ≫ ·) (hX.isoIsPullback_hom_snd _ _ hX').symm

/-- The points of a prestack in groupoids are those of the prestack over discrete algebras. -/
def IsRestriction {X : Prestack k} {X' : ClassicalPrestack k} (p : X'.points ⟶ X.points) : Prop :=
  IsPullback p X'.pointsProjection X.proj (animatedAlgebras.ofAlgebraFunctor k)

/-- Over discrete algebras the homotopy is that of the transformation. -/
def ExtendsTransformation (h : X.points ⊗ Δ[1] ⟶ Y.points) {X' Y' : ClassicalPrestack k}
    (p : X'.points ⟶ X.points) (q : Y'.points ⟶ Y.points)
    {F G : X'.toBasedCategory ⥤ᵇ Y'.toBasedCategory} (α : F ⟶ G) : Prop :=
  p ▷ Δ[1] ≫ h = InfinityCat.nerveHomotopy α.toNatTrans ≫ q

/-- So the homotopy on de Rham prestacks of one that extends a transformation `α` of prestacks in
groupoids is that of `α`. -/
theorem deRhamHomotopy_of_extends {X' Y' : ClassicalPrestack k}
    {p : X'.points ⟶ X.points} {q : Y'.points ⟶ Y.points} (hp : IsRestriction p)
    (hq : IsRestriction q) {F G : X'.toBasedCategory ⥤ᵇ Y'.toBasedCategory} (α : F ⟶ G)
    (hα : ExtendsTransformation h p q α) :
    ∃ (e : deRham X ≅ X'.deRham) (e' : deRham Y ≅ Y'.deRham),
      deRhamHomotopy h hh ≫ Hom.points e'.hom =
        Hom.points e.hom ▷ Δ[1] ≫ ClassicalPrestack.deRhamHomotopy α :=
  exists_deRhamHomotopy_comp_iso h hh hp hq α hα

variable {U V : Prestack k} (a : X ⟶ V) (b : U ⟶ V) [Algebra ℚ k]

/-- The transformation starts at pullback along `f` and then along the first projection. -/
theorem ι₀_dmodTransformation :
    ι₀ ≫ fibreProduct.dmodTransformation a b =
      underlyingPullback (deRhamMap a) ≫ underlyingPullback (deRhamMap (fibreProduct.fst a b)) := by
  rw [(QCohSanity.underlyingPullback_comp _ _).1, ← DeRhamSanity.deRhamMap_comp,
    ← cancel_mono (QCoh (deRham (fibreProduct a b))).ι,
    underlyingPullback, Subcomplex.lift_ι, fibreProduct.dmodTransformation]
  exact (congrArg (· ≫ (QCoh (deRham (fibreProduct a b))).ι)
    (PullbackHomotopySanity.ι₀_pullbackHomotopy (deRhamMap (fibreProduct.fst a b ≫ a)) _ _
      (ι₀_deRhamHomotopy (X := fibreProduct a b) _ _ _
        (PrestackFibreProductSanity.ι₀_homotopy a b)))).trans
    (InfinityCat.underlyingMap_ι _ _)

/-- The transformation ends at pullback along `g` and then along the second projection. -/
theorem ι₁_dmodTransformation :
    ι₁ ≫ fibreProduct.dmodTransformation a b =
      underlyingPullback (deRhamMap b) ≫ underlyingPullback (deRhamMap (fibreProduct.snd a b)) := by
  rw [(QCohSanity.underlyingPullback_comp _ _).1, ← DeRhamSanity.deRhamMap_comp,
    ← cancel_mono (QCoh (deRham (fibreProduct a b))).ι,
    underlyingPullback, Subcomplex.lift_ι, fibreProduct.dmodTransformation]
  exact (congrArg (· ≫ (QCoh (deRham (fibreProduct a b))).ι)
    (PullbackHomotopySanity.ι₁_pullbackHomotopy (deRhamMap (fibreProduct.snd a b ≫ b)) _ _
      (ι₁_deRhamHomotopy (X := fibreProduct a b) _ _ _
        (PrestackFibreProductSanity.ι₁_homotopy a b)))).trans
    (InfinityCat.underlyingMap_ι _ _)

/-- The transformation is invertible: the square of pullbacks of D-modules commutes. -/
theorem isInvertibleTransformation_dmodTransformation :
    InfinityCat.IsInvertibleTransformation (fibreProduct.dmodTransformation a b) :=
  PullbackHomotopySanity.isInvertibleTransformation_pullbackHomotopy _ _

/-- A square that commutes up to a path comes from a map to the fibre product, along which the
transformation is that of the path. -/
theorem exists_hom_dmodTransformation {T : Prestack k} (x : T ⟶ X) (y : T ⟶ U)
    (G : T.points ⊗ Δ[1] ⟶ V.points) (hG : G ≫ V.proj = fst _ _ ≫ T.proj)
    (h₀ : ι₀ ≫ G = Hom.points (x ≫ a)) (h₁ : ι₁ ≫ G = Hom.points (y ≫ b)) :
    ∃ φ : T ⟶ fibreProduct a b, φ ≫ fibreProduct.fst a b = x ∧ φ ≫ fibreProduct.snd a b = y ∧
      fibreProduct.dmodTransformation a b ≫ underlyingPullback (deRhamMap φ) =
        pullbackHomotopy (deRhamHomotopy G hG) (deRhamHomotopy_proj G hG) := by
  obtain ⟨φ, ⟨hx, hy, hφ⟩, -⟩ :=
    PrestackFibreProductSanity.existsUnique_hom a b x y G hG h₀ h₁
  exact ⟨φ, hx, hy, (pullbackHomotopy_precomp (deRhamMap φ) _ (deRhamHomotopy_proj _ _)
    (deRhamHomotopy_proj G hG) (deRhamHomotopy_precomp _ _ φ hG hφ.symm)).symm⟩

/-- **Along a map to the fibre product the transformation is that of the path under it**: it depends
on no choice. -/
theorem dmodTransformation_precomp {T : Prestack k} (φ : T ⟶ fibreProduct a b)
    (G : T.points ⊗ Δ[1] ⟶ V.points) (hG : G ≫ V.proj = fst _ _ ≫ T.proj)
    (e : G = Hom.points φ ▷ Δ[1] ≫ InfinityCat.pathFibreProduct.homotopy a.hom b.hom) :
    fibreProduct.dmodTransformation a b ≫ underlyingPullback (deRhamMap φ) =
      pullbackHomotopy (deRhamHomotopy G hG) (deRhamHomotopy_proj G hG) :=
  (pullbackHomotopy_precomp (deRhamMap φ) _ (deRhamHomotopy_proj _ _) (deRhamHomotopy_proj G hG)
    (deRhamHomotopy_precomp _ _ φ hG e)).symm

/-- The transformation is that of quasi-coherent sheaves on the fibre product of the de Rham
prestacks, restricted along the map from the de Rham prestack of the fibre product. -/
theorem exists_dmodTransformation_eq_pullbackTransformation :
    ∃ φ : deRham (fibreProduct a b) ⟶ fibreProduct (deRhamMap a) (deRhamMap b),
      φ ≫ fibreProduct.fst _ _ = deRhamMap (fibreProduct.fst a b) ∧
      φ ≫ fibreProduct.snd _ _ = deRhamMap (fibreProduct.snd a b) ∧
      fibreProduct.dmodTransformation a b =
        fibreProduct.pullbackTransformation (deRhamMap a) (deRhamMap b) ≫ underlyingPullback φ := by
  obtain ⟨φ, ⟨h₁, h₂, hφ⟩, -⟩ := PrestackFibreProductSanity.existsUnique_hom
    (deRhamMap a) (deRhamMap b) (deRhamMap (fibreProduct.fst a b))
    (deRhamMap (fibreProduct.snd a b))
    (deRhamHomotopy (X := fibreProduct a b) _ (fibreProduct.homotopy_proj a b))
    (deRhamHomotopy_proj _ _)
    ((ι₀_deRhamHomotopy (X := fibreProduct a b) _ _ _
      (PrestackFibreProductSanity.ι₀_homotopy a b)).trans
        (congrArg Hom.points (DeRhamSanity.deRhamMap_comp _ _)))
    ((ι₁_deRhamHomotopy (X := fibreProduct a b) _ _ _
      (PrestackFibreProductSanity.ι₁_homotopy a b)).trans
        (congrArg Hom.points (DeRhamSanity.deRhamMap_comp _ _)))
  exact ⟨φ, h₁, h₂, pullbackHomotopy_precomp φ _ (fibreProduct.homotopy_proj _ _)
    (deRhamHomotopy_proj _ _) hφ.symm⟩

section Signs

open NegatedSheavesSanity PullbackHomotopySanity RanContractible

/-- A map of the points of a prestack to the classifying prestack of the signs twists the structure
sheaf of the prestack. -/
theorem exists_signSheaf (W : Prestack k) (m : W.points ⟶ nerve (signPrestack k).obj) :
    ∃ F : (QCoh W : SSet.{u + 1}) _⦋0⦌, sectionMap W F =
      lift ((dgPoints W).ι ≫ fst _ _ ≫ m) (dgPoints.algebra W) ≫
        NegatedSheavesSanity.twistMap (SemifreeModule.unit (groundAlgebra k).obj) := by
  let s : (dgPoints W : SSet.{u + 1}) ⟶ moduleFamily k :=
    lift ((dgPoints W).ι ≫ fst _ _ ≫ m) (dgPoints.algebra W) ≫
      NegatedSheavesSanity.twistMap (SemifreeModule.unit (groundAlgebra k).obj)
  have halg : s ≫ moduleFamilyToAlgebra k = dgPoints.algebra W :=
    (Category.assoc _ _ _).trans
      ((congrArg _ (NegatedSheavesSanity.twistMap_algebra _)).trans (lift_snd _ _))
  have hfin : s ≫ moduleFamilyToNFin k = SSet.const (InfinityCat.NFin.pt.{u + 1} 1) :=
    (Category.assoc _ _ _).trans ((congrArg _ (twistMap_toNFin _)).trans (SSet.comp_const _ _))
  let x : (QCohTensor W : SSet.{u + 1}) _⦋0⦌ :=
    ⟨(InfinityCat.homVertexEquiv _ _ s, InfinityCat.NFin.pt.{u + 1} 1),
      (QCohSanity.vertex_mem_iff _ _ _).2 ⟨halg, hfin, fun e => isCoCartesianEdge_twistMap _ _⟩⟩
  exact ⟨⟨x, (QCohSanity.mem_QCoh_iff _ x).2 rfl⟩,
    (InfinityCat.homVertexEquiv _ _).symm_apply_apply _⟩


variable (k)

/-- The point of the classifying prestack of the signs under a point of its de Rham prestack. -/
noncomputable abbrev signPoint :
    (deRham (classifyingSigns k)).points ⟶ nerve (signPrestack k).obj :=
  pointOverReduced _ ≫ Subfunctor.ι _ ≫ fst _ _

omit [Algebra ℚ k] in
/-- The path of a dg point along the automorphism `-1` has sign `-1`. -/
theorem placeSign_path (x : (dgPoints (deRham (classifyingSigns k)) : SSet.{u + 1}) _⦋0⦌) :
    placeSign (k := k) (show ComposableArrows (signPrestack k).obj 1 from
      ((dgPoints _).ι ≫ fst _ _ ≫ signPoint k).app _
        (path (deRhamHomotopy _ (ClassicalPrestack.deRhamHomotopy_proj (signAutomorphism k)))
          (deRhamHomotopy_proj _ _) x))
        ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ = -1 := by
  let a : ComposableArrows (signPrestack k).obj 0 :=
    ((dgPoints _).ι ≫ fst _ _ ≫ signPoint k).app _ x
  have key : (show ComposableArrows (signPrestack k).obj 1 from
      ((dgPoints _).ι ≫ fst _ _ ≫ signPoint k).app _
        (path (deRhamHomotopy _ (ClassicalPrestack.deRhamHomotopy_proj (signAutomorphism k)))
          (deRhamHomotopy_proj _ _) x)) =
      yonedaEquiv (lift (SSet.const a) (𝟙 Δ[1]) ≫
        InfinityCat.nerveHomotopy (signAutomorphism k).toNatTrans) := by
    rfl
  rw [key, (nerveEquiv.symm_apply_apply a).symm, InfinityCat.component_nerveHomotopy]
  exact (dif_pos (Fin.zero_le (1 : Fin 2))).trans rfl

/-- Example: the automorphism `-1` of the identity of the classifying prestack of the signs is a
map to the fibre product of two copies of it, with both projections the identity.  Along this map
the transformation negates a D-module that is free of rank one, the twisted structure sheaf. -/
theorem exists_negatesFree_dmodTransformation :
    ∃ φ : classifyingSigns k ⟶ fibreProduct (𝟙 _) (𝟙 _),
      φ ≫ fibreProduct.fst _ _ = 𝟙 _ ∧ φ ≫ fibreProduct.snd _ _ = 𝟙 _ ∧
        NegatesFree (fibreProduct.dmodTransformation (𝟙 _) (𝟙 _) ≫
          underlyingPullback (deRhamMap φ) ≫ (QCoh _).ι) := by
  obtain ⟨h₀, h₁⟩ := ends_signAutomorphism k
  obtain ⟨φ, ha, hb, hφ⟩ := exists_hom_dmodTransformation (𝟙 (classifyingSigns k)) (𝟙 _)
    (𝟙 _) (𝟙 _) _ (ClassicalPrestack.deRhamHomotopy_proj (signAutomorphism k)) h₀ h₁
  obtain ⟨F, hF⟩ := exists_signSheaf (deRham (classifyingSigns k)) (signPoint k)
  refine ⟨φ, ha, hb, F, fun x R hx => ?_⟩
  have hr : ((sectionMap _ F).app _ x).obj ⟨⟨0⟩⟩ =
      coefficientTuple (SemifreeModule.unit (groundAlgebra k).obj) R := by
    rw [hF]
    exact congrArg (fun T : (DGAlgebra k) _⦋0⦌ =>
      coefficientTuple (SemifreeModule.unit (groundAlgebra k).obj) (T.obj ⟨⟨0⟩⟩)) hx
  refine ⟨hr, ?_⟩
  rw [← Category.assoc, hφ, component_pullbackHomotopy]
  let T := coefficientTuple (SemifreeModule.unit (groundAlgebra k).obj) R
  have hv : (sectionMap _ F).app _ x = tupleVertex T :=
    (tupleVertex_tupleOf _).symm.trans (congrArg tupleVertex hr)
  have halg : (moduleFamilyToAlgebra k).app _ (tupleVertex T) = algebraVertex R := by
    rw [← hv, ← NatTrans.comp_app_apply, hF, Category.assoc, NegatedSheavesSanity.twistMap_algebra,
      lift_snd, hx]
  have he : (sectionMap _ F).app _ (path (deRhamHomotopy _
      (ClassicalPrestack.deRhamHomotopy_proj (signAutomorphism k))) (deRhamHomotopy_proj _ _) x) =
        T.negEdge := by
    have hR : (dgPoints.algebra (deRham (classifyingSigns k))).app _
        (path (deRhamHomotopy _ (ClassicalPrestack.deRhamHomotopy_proj (signAutomorphism k)))
          (deRhamHomotopy_proj _ _) x) = (DGAlgebra k).σ 0 (algebraVertex R) := by
      refine (yonedaEquiv_comp _ _).symm.trans ?_
      rw [Category.assoc, dgPointsHomotopy_algebra, lift_fst_assoc, SSet.const_comp, hx]
      exact InfinityCat.yonedaEquiv_const_edge _
    rw [hF]
    exact (congrArg (fun S => (NegatedSheavesSanity.twistMap
      (SemifreeModule.unit (groundAlgebra k).obj)).app (op ⦋1⦌) (_, S)) hR).trans
        (twistMap_eq_negEdge _ R _ (placeSign_path k x))
  exact he.symm ▸ hv.symm ▸ halg ▸ isNegationEdge_negEdge T

end Signs

section TwoPoints

open TwistedSheaf TwistedDModules

/-- Example: for two points that are joined by a path, the homotopy of de Rham prestacks joins two
different maps. -/
theorem ι₀_ne_ι₁_deRhamHomotopy :
    ι₀ ≫ deRhamHomotopy pathHomotopy pathHomotopy_proj ≠
      ι₁ ≫ deRhamHomotopy pathHomotopy pathHomotopy_proj := by
  rw [ι₀_deRhamHomotopy _ _ _ ι₀_pathHomotopy, ι₁_deRhamHomotopy _ _ _ ι₁_pathHomotopy]
  exact fun e => dmodPullback_atBit_ne
    (congrArg underlyingPullback (ObjectProperty.hom_ext _ (Over.OverMorphism.ext e)))

/-- Example: to the fibre product of two points that are joined by a path, D-modules have two
different composite pullbacks, which the transformation joins. -/
theorem ι₀_dmodTransformation_ne :
    ι₀ ≫ fibreProduct.dmodTransformation (atBit true) (atBit false) ≠
      ι₁ ≫ fibreProduct.dmodTransformation (atBit true) (atBit false) := by
  rw [ι₀_dmodTransformation, ι₁_dmodTransformation]
  exact dmodPullback_fst_ne_snd

end TwoPoints

end DerivedGeometry.Prestack.DeRhamHomotopySanity
