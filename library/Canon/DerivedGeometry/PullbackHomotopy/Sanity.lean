import Canon.DerivedGeometry.NegatedSheaves.Sanity
import Canon.DerivedGeometry.PullbackHomotopy
import Canon.DerivedGeometry.QCohFunctor
import Canon.Lemmas.DerivedGeometry.QCohTwistedSheaf
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.KanInvertible
import Canon.Lemmas.InfinityCat.SupSquare
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# Tests of pullback along homotopies

The transformation of a homotopy starts and ends at the pullbacks along the two ends, lies over
pointed finite sets, and is the identity transformation for a constant homotopy.  It is invertible,
a triangle of homotopies gives a triangle of transformations, and it is compatible with maps into
the source and out of the target.

Between two homotopic maps from a point to a doubled point it joins two different pullbacks.  The
automorphism `-1` of the identity of the classifying prestack of the signs acts on the twisted
structure sheaf by negation, so a homotopy from a map to itself may act nontrivially.
-/

namespace DerivedGeometry.Prestack.PullbackHomotopySanity

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

universe u

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X Y : Prestack k} (f g : X ⟶ Y)
  (h : X.points ⊗ Δ[1] ⟶ Y.points) (hh : h ≫ Y.proj = fst _ _ ≫ X.proj)

omit [Algebra ℚ k] in
/-- At a parameter, the homotopy on dg points is the map on dg points of that end. -/
theorem lift_const_dgPointsHomotopy (v : (Δ[1] : SSet.{u + 1}) _⦋0⦌)
    (h₀ : lift (𝟙 _) (SSet.const v) ≫ h = Hom.points f) :
    lift (𝟙 _) (SSet.const v) ≫ dgPointsHomotopy h hh = dgPointsMap f := by
  rw [← cancel_mono (dgPoints Y).ι, Category.assoc, dgPointsHomotopy, dgPointsMap,
    Subcomplex.lift_ι, Subcomplex.lift_ι]
  apply CartesianMonoidalCategory.hom_ext
  · simp [← h₀]
    simp only [← Category.assoc, comp_lift, Category.comp_id, SSet.comp_const]
  · simp

/-- At a parameter, the transformation is the pullback along that end. -/
theorem lift_const_pullbackHomotopyTensor (v : (Δ[1] : SSet.{u + 1}) _⦋0⦌)
    (h₀ : lift (𝟙 _) (SSet.const v) ≫ h = Hom.points f) :
    lift (𝟙 _) (SSet.const v) ≫ pullbackHomotopyTensor h hh = pullback f := by
  rw [← cancel_mono (QCohTensor X).ι, Category.assoc, pullbackHomotopyTensor,
    Subcomplex.lift_ι, pullback, InfinityCat.coCartesianSectionsRestrict]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, pullbackHomotopyFamily, ← MonoidalClosed.curry_natural_left]
    refine Eq.trans ?_ (show ((QCohTensor Y).ι ≫ fst _ _) ≫
      (MonoidalClosed.pre (dgPointsMap f)).app (moduleFamily k) = _ from rfl)
    conv_rhs => rw [← MonoidalClosed.curry_uncurry ((QCohTensor Y).ι ≫ fst _ _)]
    rw [MonoidalClosed.curry_pre_app]
    refine congrArg MonoidalClosed.curry ?_
    rw [← lift_const_dgPointsHomotopy f h hh v h₀, ← Category.assoc]
    congr 1
  · rw [Category.assoc, lift_snd, lift_fst_assoc, Category.id_comp]
    exact (pullback_proj f).symm

/-- The transformation starts at the pullback along the first end of the homotopy. -/
theorem ι₀_pullbackHomotopyTensor (h₀ : ι₀ ≫ h = Hom.points f) :
    ι₀ ≫ pullbackHomotopyTensor h hh = pullback f :=
  lift_const_pullbackHomotopyTensor f h hh _ h₀

/-- The transformation ends at the pullback along the second end of the homotopy. -/
theorem ι₁_pullbackHomotopyTensor (h₁ : ι₁ ≫ h = Hom.points g) :
    ι₁ ≫ pullbackHomotopyTensor h hh = pullback g :=
  lift_const_pullbackHomotopyTensor g h hh _ h₁

/-- The transformation of sheaves starts at the pullback along the first end. -/
theorem ι₀_pullbackHomotopy (h₀ : ι₀ ≫ h = Hom.points f) :
    ι₀ ≫ pullbackHomotopy h hh = InfinityCat.underlyingMap (pullback f) (pullback_proj f) := by
  rw [← cancel_mono (QCoh X).ι, InfinityCat.underlyingMap_ι, Category.assoc, pullbackHomotopy,
    Subcomplex.lift_ι, ← ι₀_pullbackHomotopyTensor f h hh h₀]
  rfl

/-- The transformation of sheaves ends at the pullback along the second end. -/
theorem ι₁_pullbackHomotopy (h₁ : ι₁ ≫ h = Hom.points g) :
    ι₁ ≫ pullbackHomotopy h hh = InfinityCat.underlyingMap (pullback g) (pullback_proj g) := by
  rw [← cancel_mono (QCoh X).ι, InfinityCat.underlyingMap_ι, Category.assoc, pullbackHomotopy,
    Subcomplex.lift_ι, ← ι₁_pullbackHomotopyTensor g h hh h₁]
  rfl

/-- The map of modules that a transformation of sheaves on `X` has at an object and a dg point. -/
noncomputable def component {A : SSet.{u + 1}} (T : A ⊗ Δ[1] ⟶ (QCohTensor X : SSet.{u + 1}))
    (s : A _⦋0⦌) (x : (dgPoints X : SSet.{u + 1}) _⦋0⦌) : (moduleFamily k) _⦋1⦌ :=
  (InfinityCat.coCartesianSectionsEval (moduleFamilyProj k)
    (dgPoints.algebra X ▷ InfinityCat.NFin.{u + 1}) x).app _
      (yonedaEquiv (lift (SSet.const s) (𝟙 Δ[1]) ≫ T))

omit [Algebra ℚ k] in
/-- The path of the images of a dg point along a homotopy. -/
noncomputable def path (x : (dgPoints X : SSet.{u + 1}) _⦋0⦌) : (dgPoints Y : SSet.{u + 1}) _⦋1⦌ :=
  yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ dgPointsHomotopy h hh)

/-- At a tuple of sheaves and a dg point of `X`, the transformation is the map that the sheaves
have along the path of the images of the point. -/
theorem component_pullbackHomotopyTensor (s : (QCohTensor Y : SSet.{u + 1}) _⦋0⦌)
    (x : (dgPoints X : SSet.{u + 1}) _⦋0⦌) :
    component (pullbackHomotopyTensor h hh) s x =
      ((InfinityCat.homVertexEquiv _ _).symm s.1.1).app _ (path h hh x) := by
  have hι : pullbackHomotopyTensor h hh ≫ (QCohTensor X).ι ≫ fst _ _ =
      pullbackHomotopyFamily h hh :=
    (Subcomplex.lift_ι_assoc _ _ _).trans (lift_fst _ _)
  have hs : (InfinityCat.homVertexEquiv _ _).symm s.1.1 = lift (𝟙 _) (SSet.const s) ≫
      MonoidalClosed.uncurry ((QCohTensor Y).ι ≫ fst _ _) :=
    InfinityCat.homVertexEquiv_symm_app_eq_lift_comp_uncurry ((QCohTensor Y).ι ≫ fst _ _) s
  refine (yonedaEquiv_comp _ _).symm.trans (Eq.trans ?_ (yonedaEquiv_comp _ _))
  refine congrArg yonedaEquiv ?_
  calc (lift (SSet.const s) (𝟙 Δ[1]) ≫ pullbackHomotopyTensor h hh) ≫
        InfinityCat.coCartesianSectionsEval (moduleFamilyProj k)
          (dgPoints.algebra X ▷ InfinityCat.NFin.{u + 1}) x
      = lift (SSet.const x) (lift (SSet.const s) (𝟙 Δ[1])) ≫
          MonoidalClosed.uncurry (pullbackHomotopyTensor h hh ≫ (QCohTensor X).ι ≫ fst _ _) := by
        rw [MonoidalClosed.uncurry_natural_left, InfinityCat.coCartesianSectionsEval]
        simp only [← Category.assoc, lift_whiskerLeft]
        rfl
    _ = lift (lift (SSet.const x) (𝟙 Δ[1]) ≫ dgPointsHomotopy h hh) (SSet.const s) ≫
          MonoidalClosed.uncurry ((QCohTensor Y).ι ≫ fst _ _) := by
        rw [hι, pullbackHomotopyFamily, MonoidalClosed.uncurry_curry, ← Category.assoc]
        congr 1
    _ = _ := by
        rw [hs, ← Category.assoc, comp_lift, Category.comp_id, SSet.comp_const]

/-- At a sheaf and a dg point of `X`, the transformation is the map that the sheaf has along the
path of the images of the point. -/
theorem component_pullbackHomotopy (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
    (x : (dgPoints X : SSet.{u + 1}) _⦋0⦌) :
    component (pullbackHomotopy h hh ≫ (QCoh X).ι) F x =
      (sectionMap Y F).app _ (path h hh x) := by
  have key : lift (SSet.const F) (𝟙 Δ[1]) ≫ pullbackHomotopy h hh ≫ (QCoh X).ι =
      lift (SSet.const F.1) (𝟙 Δ[1]) ≫ pullbackHomotopyTensor h hh := by
    rw [pullbackHomotopy, Subcomplex.lift_ι, lift_whiskerRight_assoc, SSet.const_comp]
    rfl
  exact (congrArg (fun t => (InfinityCat.coCartesianSectionsEval (moduleFamilyProj k)
    (dgPoints.algebra X ▷ InfinityCat.NFin.{u + 1}) x).app _ (yonedaEquiv t)) key).trans
      (component_pullbackHomotopyTensor h hh F.1 x)

/-- A constant homotopy gives the constant transformation of the pullback. -/
theorem pullbackHomotopyTensor_fst (hf : (fst X.points Δ[1] ≫ Hom.points f) ≫ Y.proj =
    fst _ _ ≫ X.proj := (Category.assoc _ _ _).trans (congrArg _ (Hom.points_proj f))) :
    pullbackHomotopyTensor (fst _ _ ≫ Hom.points f) hf = fst _ _ ≫ pullback f := by
  have hpts : dgPointsHomotopy (fst _ _ ≫ Hom.points f) hf = fst _ _ ≫ dgPointsMap f := by
    rw [← cancel_mono (dgPoints Y).ι, Category.assoc, dgPointsHomotopy, dgPointsMap,
      Subcomplex.lift_ι, Subcomplex.lift_ι]
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [← cancel_mono (QCohTensor X).ι, Category.assoc, pullbackHomotopyTensor,
    Subcomplex.lift_ι, pullback, InfinityCat.coCartesianSectionsRestrict]
  apply CartesianMonoidalCategory.hom_ext
  · rw [lift_fst, pullbackHomotopyFamily, hpts, Category.assoc]
    refine Eq.trans ?_ (show (fst _ _ ≫ (QCohTensor Y).ι ≫ fst _ _) ≫
      (MonoidalClosed.pre (dgPointsMap f)).app (moduleFamily k) = _ from rfl)
    conv_rhs => rw [← MonoidalClosed.curry_uncurry ((QCohTensor Y).ι ≫ fst _ _),
      ← MonoidalClosed.curry_natural_left, MonoidalClosed.curry_pre_app]
    refine congrArg MonoidalClosed.curry ?_
    simp only [← Category.assoc]
    congr 1
  · rw [lift_snd, Category.assoc]
    exact congrArg (fst _ _ ≫ ·) (pullback_proj f).symm

/-- Example: a homotopy of two maps from the point whose transformation joins two different
pullbacks of sheaves. -/
theorem exists_pullbackHomotopy_ends_ne :
    ∃ (Z : Prestack ℚ) (H : (point ℚ).points ⊗ Δ[1] ⟶ Z.points)
      (hH : H ≫ Z.proj = fst _ _ ≫ (point ℚ).proj),
      ι₀ ≫ pullbackHomotopy H hH ≠ ι₁ ≫ pullbackHomotopy H hH := by
  obtain ⟨Z, f, g, H, hH, h₀, h₁, hne⟩ := exists_homotopy_pullback_ne
  refine ⟨Z, H, hH, fun e => hne ?_⟩
  rw [ι₀_pullbackHomotopy f H hH h₀, ι₁_pullbackHomotopy g H hH h₁] at e
  rw [← cancel_mono (QCoh (point ℚ)).ι]
  simpa [underlyingPullback, InfinityCat.underlyingMap_ι] using congrArg (· ≫ (QCoh (point ℚ)).ι) e

/-- The transformation is the action on sheaves of the homotopy, read as an edge of the space of
maps of prestacks. -/
theorem pullbackHomotopyTensor_eq_pullbackAction (σ : (SimplicialCategory.sHom X Y) _⦋1⦌)
    (hσ : σ.1 = InfinityCat.TwoCells.funSimplex h) :
    pullbackHomotopyTensor h hh =
      (QCohTensor Y : SSet.{u + 1}) ◁ yonedaEquiv.symm σ ≫ pullbackAction X Y := by
  obtain ⟨σ, hσ'⟩ := σ
  dsimp only at hσ
  subst hσ
  ext d z
  refine Subtype.ext (Prod.ext ?_ rfl)
  apply Functor.HomObj.ext
  funext m g
  ext y
  change ((z.1.1.1).app m (g ≫ 𝟙 m)) _ = ((z.1.1.1).app m g) _
  rw [Category.comp_id]
  refine congrArg _ (Subtype.ext (Prod.ext ?_ ?_))
  · change h.app m (y.1.1, (Δ[1] : SSet.{u + 1}).map g z.2) = h.app m (y.1.1, _)
    refine congrArg (fun t => h.app m (y.1.1, t)) ?_
    rfl
  · rfl

/-- Restricted along a map to `X`, the transformation is that of the restricted homotopy. -/
theorem pullbackHomotopyTensor_precomp {W : Prestack k} (t : W ⟶ X) :
    pullbackHomotopyTensor h hh ≫ pullback t =
      pullbackHomotopyTensor (Hom.points t ▷ Δ[1] ≫ h)
        (by rw [Category.assoc, hh, whiskerRight_fst_assoc, Hom.points_proj]) := by
  ext d z
  refine Subtype.ext (Prod.ext ?_ rfl)
  apply Functor.HomObj.ext
  funext m φ
  ext y
  rfl

/-- On sheaves pulled back from a third prestack, the transformation is that of the homotopy
followed by the map to it. -/
theorem pullbackHomotopyTensor_postcomp {Z : Prestack k} (t : Y ⟶ Z) :
    pullback t ▷ Δ[1] ≫ pullbackHomotopyTensor h hh =
      pullbackHomotopyTensor (h ≫ Hom.points t) (by rw [Category.assoc, Hom.points_proj, hh]) := by
  ext d z
  refine Subtype.ext (Prod.ext ?_ rfl)
  apply Functor.HomObj.ext
  funext m φ
  ext y
  rfl

/-- A triangle of homotopies gives a triangle of transformations: the transformation of a
composite homotopy is a composite of the transformations. -/
theorem exists_triangle (H : X.points ⊗ Δ[2] ⟶ Y.points) (hH : H ≫ Y.proj = fst _ _ ≫ X.proj) :
    ∃ T : (QCohTensor Y : SSet.{u + 1}) ⊗ Δ[2] ⟶ QCohTensor X, ∀ i : Fin 3,
      (QCohTensor Y : SSet.{u + 1}) ◁ stdSimplex.δ i ≫ T =
        pullbackHomotopyTensor (X.points ◁ stdSimplex.δ i ≫ H)
          (by rw [Category.assoc, hH, whiskerLeft_fst_assoc]) := by
  let σ : (SimplicialCategory.sHom X Y) _⦋2⦌ :=
    ⟨InfinityCat.TwoCells.funSimplex H, fun m φ => by
      ext x
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hH m)
        ((x, stdSimplex.objEquiv.symm φ.unop) : (X.points ⊗ Δ[2]).obj m)⟩
  refine ⟨(QCohTensor Y : SSet.{u + 1}) ◁ yonedaEquiv.symm σ ≫ pullbackAction X Y, fun i => ?_⟩
  rw [pullbackHomotopyTensor_eq_pullbackAction _ _ ((SimplicialCategory.sHom X Y).δ i σ)
    (InfinityCat.TwoCells.δ_funSimplex i H), ← stdSimplex.δ_comp_yonedaEquiv_symm,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]

section Invertible

omit [Algebra ℚ k] in
include hh in
/-- A homotopy of maps of prestacks is an edge of the space of maps. -/
theorem exists_edge : ∃ σ : (SimplicialCategory.sHom X Y) _⦋1⦌,
    σ.1 = InfinityCat.TwoCells.funSimplex h :=
  ⟨⟨_, fun m φ => by
    ext x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hh m)
      ((x, stdSimplex.objEquiv.symm φ.unop) : (X.points ⊗ Δ[1]).obj m)⟩, rfl⟩

/-- The transformation is invertible: homotopic maps have equivalent pullbacks. -/
theorem isInvertibleTransformation_pullbackHomotopyTensor :
    InfinityCat.IsInvertibleTransformation (pullbackHomotopyTensor h hh) := by
  have : KanComplex (SimplicialCategory.sHom X Y) :=
    SSet.kanComplex_overSHom X.obj Y.obj Y.property
  obtain ⟨σ, hσ⟩ := exists_edge h hh
  intro s
  refine InfinityCat.isInvertibleEdge_of_edge_eq ?_
    ((InfinityCat.isInvertibleEdge_of_kanComplex (Edge.mk' σ)).map
      (lift (SSet.const s) (𝟙 _) ≫ pullbackAction X Y))
  rw [pullbackHomotopyTensor_eq_pullbackAction h hh σ hσ, lift_whiskerLeft_assoc, Category.id_comp]
  change (lift (SSet.const s) (𝟙 _) ≫ pullbackAction X Y).app _ σ = _
  conv_lhs => rw [← yonedaEquiv.apply_symm_apply σ]
  rw [← yonedaEquiv_comp, ← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id]
  rfl

/-- The transformation of quasi-coherent sheaves is invertible. -/
theorem isInvertibleTransformation_pullbackHomotopy :
    InfinityCat.IsInvertibleTransformation (pullbackHomotopy h hh) := by
  have : KanComplex (SimplicialCategory.sHom X Y) :=
    SSet.kanComplex_overSHom X.obj Y.obj Y.property
  obtain ⟨σ, hσ⟩ := exists_edge h hh
  intro s
  refine InfinityCat.isInvertibleEdge_of_edge_eq ?_
    ((InfinityCat.isInvertibleEdge_of_kanComplex (Edge.mk' σ)).map
      (lift (SSet.const s) (𝟙 _) ≫ Subcomplex.lift _ (range_pullbackAction_le X Y)))
  refine Eq.trans ?_ (b := yonedaEquiv (lift (SSet.const s) (yonedaEquiv.symm σ) ≫
    Subcomplex.lift _ (range_pullbackAction_le X Y))) ?_
  · change (lift (SSet.const s) (𝟙 _) ≫ Subcomplex.lift _ (range_pullbackAction_le X Y)).app _ σ = _
    conv_lhs => rw [← yonedaEquiv.apply_symm_apply σ]
    rw [← yonedaEquiv_comp, ← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id]
  · refine congrArg yonedaEquiv ?_
    rw [← cancel_mono (QCoh X).ι, Category.assoc, Category.assoc, Subcomplex.lift_ι,
      pullbackHomotopy, Subcomplex.lift_ι, pullbackHomotopyTensor_eq_pullbackAction h hh σ hσ]
    simp only [lift_whiskerRight_assoc, lift_whiskerLeft_assoc, Category.id_comp]

end Invertible

section SignLoop

open NegatedSheavesSanity

omit [Algebra ℚ k] in
/-- The path of a dg point along a homotopy that starts at the identity starts at the point. -/
theorem δ_one_path (h : X.points ⊗ Δ[1] ⟶ X.points) (hh : h ≫ X.proj = fst _ _ ≫ X.proj)
    (h₀ : ι₀ ≫ h = Hom.points (𝟙 X)) (x : (dgPoints X : SSet.{u + 1}) _⦋0⦌) :
    (dgPoints X : SSet.{u + 1}).δ 1 (path h hh x) = x := by
  rw [path, InfinityCat.δ_one_yonedaEquiv]
  refine Subtype.ext (Prod.ext ?_ ?_)
  · refine Eq.trans ?_ (congrArg (fun t : X.points ⟶ X.points => t.app (op ⦋0⦌) x.1.1) h₀)
    refine congrArg (h.app (op ⦋0⦌)) (Prod.ext ?_ ?_)
    · exact congrArg (fun t : (dgPoints X : SSet.{u + 1}) _⦋0⦌ => t.1.1)
        (InfinityCat.const_app_zero x
          (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u + 1}) _⦋0⦌))
    · simp; rfl
  · change ((SSet.const x : Δ[1] ⟶ (dgPoints X : SSet.{u + 1})).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0)).1.2 = x.1.2
    rw [InfinityCat.const_app_zero]

variable (k)

omit [Algebra ℚ k] in
/-- The classifying prestack of the signs, on animated algebras. -/
noncomputable abbrev classifyingSigns : Prestack k := (signPrestack k).deRham

omit [Algebra ℚ k] in
/-- The sign `-1` as an automorphism of the identity of the classifying prestack of the signs. -/
def signAutomorphism : BasedFunctor.id (signPrestack k).toBasedCategory ⟶
    BasedFunctor.id (signPrestack k).toBasedCategory where
  toNatTrans :=
    { app := fun a => ⟨𝟙 _, ⟨-1⟩, rfl⟩
      naturality := fun a b f => by
        refine ActedFunctor.QuotientPoint.Hom.ext ?_ ?_
        · exact (Category.comp_id _).trans (Category.id_comp _).symm
        · exact mul_comm (⟨-1⟩ : ULift.{u} ℤˣ) f.elem }
  isHomLift' a := by
    refine IsHomLift.of_fac _ _ _ rfl rfl ?_
    simp
    rfl

omit [Algebra ℚ k] in
/-- Both ends of the homotopy of the automorphism are the identity. -/
theorem ends_signAutomorphism :
    ι₀ ≫ ClassicalPrestack.deRhamHomotopy (signAutomorphism k) =
        Hom.points (𝟙 (classifyingSigns k)) ∧
      ι₁ ≫ ClassicalPrestack.deRhamHomotopy (signAutomorphism k) =
        Hom.points (𝟙 (classifyingSigns k)) :=
  ⟨(ClassicalPrestack.ι₀_deRhamHomotopy _).trans rfl,
    (ClassicalPrestack.ι₁_deRhamHomotopy _).trans rfl⟩

omit [Algebra ℚ k] in
/-- The path of a dg point along the automorphism is a loop of sign `-1`. -/
theorem isSignLoop_path (x : (dgPoints (classifyingSigns k) : SSet.{u + 1}) _⦋0⦌)
    (R : {A : CommDGAlgCat.{u} k // IsSemifree A})
    (hx : (dgPoints.algebra (classifyingSigns k)).app _ x = algebraVertex R) :
    IsSignLoop (path (ClassicalPrestack.deRhamHomotopy (signAutomorphism k))
      (ClassicalPrestack.deRhamHomotopy_proj _) x) := by
  unfold path
  refine ⟨?_, R, ?_⟩
  · let a : ComposableArrows (signPrestack k).obj 0 := x.1.1.1.1
    have key : (show ComposableArrows (signPrestack k).obj 1 from
        (yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫
          dgPointsHomotopy (ClassicalPrestack.deRhamHomotopy (signAutomorphism k))
            (ClassicalPrestack.deRhamHomotopy_proj _))).1.1.1.1) =
        yonedaEquiv (lift (SSet.const a) (𝟙 Δ[1]) ≫
          InfinityCat.nerveHomotopy (signAutomorphism k).toNatTrans) := by
      rfl
    rw [key, (nerveEquiv.symm_apply_apply a).symm, InfinityCat.component_nerveHomotopy]
    exact (dif_pos (Fin.zero_le (1 : Fin 2))).trans rfl
  · refine (yonedaEquiv_comp _ _).symm.trans ?_
    rw [Category.assoc, dgPointsHomotopy_algebra, lift_fst_assoc, SSet.const_comp, hx]
    exact InfinityCat.yonedaEquiv_const_edge _

variable {k} in
/-- A transformation of sheaves on `X` negates a sheaf that is free of rank one: at every dg point
the sheaf is the algebra as a module over itself and the transformation is homotopic to `-1`. -/
def NegatesFree {X : Prestack k}
    (T : (QCoh X : SSet.{u + 1}) ⊗ Δ[1] ⟶ (QCohTensor X : SSet.{u + 1})) : Prop :=
  ∃ F, ∀ x R, (dgPoints.algebra X).app _ x = algebraVertex R →
    ((sectionMap X F).app _ x).obj ⟨⟨0⟩⟩ =
        RanContractible.coefficientTuple (SemifreeModule.unit (groundAlgebra k).obj) R ∧
      IsNegationEdge (algebraVertex R) ((sectionMap X F).app _ x) (component T F x)

/-- Example: the automorphism `-1` of the identity of the classifying prestack of the signs
negates a sheaf that is free of rank one, the twisted structure sheaf. -/
theorem negatesFree_pullbackHomotopy :
    NegatesFree (pullbackHomotopy (ClassicalPrestack.deRhamHomotopy (signAutomorphism k))
      (ClassicalPrestack.deRhamHomotopy_proj _) ≫ (QCoh _).ι) := by
  obtain ⟨F, hF, hrank⟩ := exists_negated_free_of_rank_one (k := k)
  refine ⟨F, fun x R hx => ⟨hrank x R hx, ?_⟩⟩
  have h := (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 hF _ (isSignLoop_path k x R hx)
  have hx₀ := δ_one_path (ClassicalPrestack.deRhamHomotopy (signAutomorphism k))
    (ClassicalPrestack.deRhamHomotopy_proj _) (ends_signAutomorphism k).1 x
  rw [component_pullbackHomotopy]
  unfold IsNegatedBy at h
  dsimp only at h
  refine hx ▸ ?_
  exact Eq.subst (motive := fun y => IsNegationEdge ((dgPoints.algebra _).app _ y)
    ((sectionMap _ F).app _ y) _) hx₀ h

/-- Example: so does the symmetric monoidal transformation. -/
theorem negatesFree_pullbackHomotopyTensor :
    NegatesFree ((QCoh _).ι ▷ Δ[1] ≫
      pullbackHomotopyTensor (ClassicalPrestack.deRhamHomotopy (signAutomorphism k))
        (ClassicalPrestack.deRhamHomotopy_proj _)) := by
  have h := negatesFree_pullbackHomotopy k
  rwa [pullbackHomotopy, Subcomplex.lift_ι] at h

end SignLoop

end DerivedGeometry.Prestack.PullbackHomotopySanity
