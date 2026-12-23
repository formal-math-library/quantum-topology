import Canon.AlgebraicTopology.TQFT.Local.PointEvaluation
import Canon.AlgebraicTopology.TQFT.Local.Sanity
import Canon.Geometry.Manifold.Bordism.Local.Embedded.Sanity
import Canon.Lemmas.SimplicialPresheaf.PointIdentification

/-!
# Tests of the evaluation at the point

The powering and the internal hom on `Cart × Γ` are right adjoints, of the tensoring and of the Day
convolution, and the identity for the units.  The evaluation is natural, its last map is an
isomorphism, and a theory given by a map out of the bordisms has the value of the map at the
canonical family of points: in dimension zero every set of points of `U` is the value of a theory.
-/

noncomputable section

namespace StructuredManifoldSite.PointEvaluationSanity

open CategoryTheory Limits MonoidalCategory Opposite Simplicial Set SmoothMultisimplicialPresheaf
open scoped Manifold ContDiff

attribute [local instance] Enriched.FunctorCategory.enrichedOrdinaryCategory

open SimplicialPresheaf StructuredManifoldSite

variable {J : Type} [SmallCategory J]

/-- Two simplices of a space of maps are equal when all their restrictions evaluate alike. -/
theorem mappingSpace_ext {A X : J ⥤ SSet.{0}} {n : SimplexCategoryᵒᵖ}
    {σ σ' : (mappingSpace A X).obj n}
    (h : ∀ (m : SimplexCategoryᵒᵖ) (f : n ⟶ m) (j : J),
      mappingSpaceEval A X ((mappingSpace A X).map f σ) j =
        mappingSpaceEval A X ((mappingSpace A X).map f σ') j) : σ = σ' := by
  have key : ∀ j, (Enriched.FunctorCategory.enrichedHomπ SSet.{0} A X j).app n σ =
      (Enriched.FunctorCategory.enrichedHomπ SSet.{0} A X j).app n σ' := fun j => by
    refine Functor.HomObj.ext (funext fun m => funext fun f => ?_)
    have hev : ∀ τ : (mappingSpace A X).obj n,
        mappingSpaceEval A X ((mappingSpace A X).map f τ) j =
          ((Enriched.FunctorCategory.enrichedHomπ SSet.{0} A X j).app n τ).app m f := fun τ => by
      unfold mappingSpaceEval
      rw [NatTrans.naturality_apply]
      exact congrArg _ (Category.comp_id f)
    rw [← hev, ← hev]
    exact h m f j
  obtain ⟨⟨m⟩, rfl⟩ : ∃ q, n = q := ⟨n, rfl⟩
  apply (SSet.yonedaEquiv (X := mappingSpace A X) (n := m)).symm.injective
  refine end_.hom_ext fun j => ?_
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact key j

variable (d : ℕ) (U : CartesianSpace)

/-- The identification restricts a simplex to `⟨1⟩`. -/
theorem pointIdentification_eval (Y : CartesianSpaceᵒᵖ × FinPointed ⥤ SSet.{0})
    (y : CartesianSpaceᵒᵖ × FinPointed) {n : SimplexCategoryᵒᵖ}
    (σ : (((cartGammaInternalHom (discreteCorepr ((op U, FinPointed.of 1) :
      CartesianSpaceᵒᵖ × FinPointed))).obj Y).obj y).obj n)
    (W : CartesianSpaceᵒᵖ) (g : y.1 ⟶ W) (f : op U ⟶ W) :
    mappingSpaceEval _ _ (((pointIdentification U Y).app y).app n σ) W (g, f) =
      (Y.map ((sliceUnit y.2).app W)).app n
        (mappingSpaceEval _ _ σ (W, FinPointed.of 1)
          ((Prod.mkHom f (𝟙 _) : (op U, FinPointed.of 1) ⟶ (W, FinPointed.of 1)), g)) :=
  by
  erw [mappingSpaceEval_mappingSpacePullback]
  rfl

/-- The comparison of cores restricts a simplex to `0`. -/
theorem coreComparison_eval (C : SmoothMultisimplicialPresheaf (Fin d))
    (y : CartesianSpaceᵒᵖ × FinPointed) {n : SimplexCategoryᵒᵖ}
    (σ : ((zeroSlice d ⋙ ((internalHom (Fin d)).obj (op (discreteCorepr (((op U, FinPointed.of 1),
      op fun _ => ⦋0⦌) : SmoothMultisimplicialIndex (Fin d))))).obj C).obj y).obj n)
    (z : CartesianSpaceᵒᵖ × FinPointed) (f : (op U, FinPointed.of 1) ⟶ z) (g : y.1 ⟶ z.1) :
    mappingSpaceEval _ _ (((coreComparison U C).app y).app n σ) z (f, g) =
      mappingSpaceEval _ _ σ ((zeroSlice d).obj z) ((zeroSlice d).map f,
        Prod.mkHom (Prod.mkHom g (FinPointed.ofPartial fun a => a.elim0)) (𝟙 _)) :=
  by
  erw [mappingSpaceEval_mappingSpacePullback]
  rfl

/-- The first map precomposes with the canonical family of points. -/
theorem pointRestriction_eval (C : SmoothMultisimplicialPresheaf (Fin d))
    (y : CartesianSpaceᵒᵖ × FinPointed) {n : SimplexCategoryᵒᵖ}
    (σ : ((zeroSlice d ⋙ ((internalHom (Fin d)).obj
      (op ((cartEmbedding.embeddedBordisms d).obj (euclideanFamily d U)))).obj C).obj y).obj n)
    (z : SmoothMultisimplicialIndex (Fin d))
    (f : ((op U, FinPointed.of 1), op fun _ => ⦋0⦌) ⟶ z)
    (g : ((y.1, FinPointed.of 0), op fun _ => ⦋0⦌) ⟶ z) :
    mappingSpaceEval _ _ (((pointRestriction d U C).app y).app n σ) z (f, g) =
      mappingSpaceEval _ _ σ z (((canonicalPointMap d U).app z).app n f, g) := by
  dsimp only [pointRestriction, internalHom, Functor.whiskerLeft_app, Functor.curry_obj_map_app,
    Functor.comp_map]
  erw [mappingSpaceEval_uncurry_map]
  dsimp
  simp
  rfl

/-- The value of evaluation at a pair of maps: apply the simplex to the point moved along the map
to `U`, with the parameter, and identify `⟨1⟩ ∧ ⟨ℓ⟩` with `⟨ℓ⟩`. -/
theorem evaluation_apply (C : SmoothMultisimplicialPresheaf (Fin d))
    (hC : globularFibrations d (terminal.from C)) (y : CartesianSpaceᵒᵖ × FinPointed)
    {n : SimplexCategoryᵒᵖ}
    (σ : ((zeroSlice d ⋙ ((internalHom (Fin d)).obj
      (op ((cartEmbedding.embeddedBordisms d).obj (euclideanFamily d U)))).obj C).obj y).obj n)
    (W : CartesianSpaceᵒᵖ) (g : y.1 ⟶ W) (f : op U ⟶ W) :
    mappingSpaceEval _ _ (((bordismPointEvaluation d U C hC).app y).app n σ) W (g, f) =
      (C.map ((zeroSlice d).map ((sliceUnit y.2).app W))).app n
        (mappingSpaceEval _ _ σ ((W, FinPointed.of 1), op fun _ => ⦋0⦌)
          (((canonicalPointMap d U).app ((W, FinPointed.of 1), op fun _ => ⦋0⦌)).app n
              (Prod.mkHom (Prod.mkHom f (𝟙 _)) (𝟙 _)),
            Prod.mkHom (Prod.mkHom g (FinPointed.ofPartial fun a => a.elim0)) (𝟙 _))) := by
  exact (pointIdentification_eval U _ y _ W g f).trans
    (congrArg _ ((coreComparison_eval d U C y _ (W, FinPointed.of 1) _ g).trans
      (pointRestriction_eval d U C y σ _ _ _)))

/-- The powering acts on a map of targets by composition, at the same `Γ`-degree. -/
theorem cartPowering_map_eval (X : CartesianSpaceᵒᵖ ⥤ SSet.{0})
    {Y Y' : CartesianSpaceᵒᵖ × FinPointed ⥤ SSet.{0}} (c : Y ⟶ Y')
    (y : CartesianSpaceᵒᵖ × FinPointed) {n : SimplexCategoryᵒᵖ}
    (σ : (((cartPowering X).obj Y).obj y).obj n) (W : CartesianSpaceᵒᵖ) :
    mappingSpaceEval (discreteCorepr y.1 ⊗ X) (Prod.sectL _ y.2 ⋙ Y')
        ((((cartPowering X).map c).app y).app n σ) W =
      mappingSpaceEval (discreteCorepr y.1 ⊗ X) (Prod.sectL _ y.2 ⋙ Y) σ W ≫
        (c.app (W, y.2)).app n := by
  refine (mappingSpaceEval_uncurry_map
    (p := (op (discreteCorepr y.1 ⊗ X), Prod.sectL _ y.2 ⋙ Y))
    (q := (op (discreteCorepr y.1 ⊗ X), Prod.sectL _ y.2 ⋙ Y'))
    (Prod.mkHom (((discreteCoreprFunctor CartesianSpaceᵒᵖ).map (𝟙 y.1).op ▷ X).op)
      (CategoryStruct.comp (Functor.whiskerLeft (Prod.sectL _ y.2) c)
        { app := fun W => Y'.map (𝟙 (W, y.2))
          naturality := fun W W' g => by
            erw [Y'.map_id, Y'.map_id, Category.comp_id] }))
    σ W).trans ?_
  simp [discreteCoreprFunctor]
  erw [Y'.map_id]
  rfl

/-- The internal hom acts on a map of targets by composition. -/
theorem internalHom_map_eval (X : SmoothMultisimplicialPresheaf (Fin d))
    {C C' : SmoothMultisimplicialPresheaf (Fin d)} (c : C ⟶ C')
    (y : SmoothMultisimplicialIndex (Fin d)) {n : SimplexCategoryᵒᵖ}
    (σ : ((((internalHom (Fin d)).obj (op X)).obj C).obj y).obj n)
    (z : SmoothMultisimplicialIndex (Fin d)) :
    mappingSpaceEval _ _ (((((internalHom (Fin d)).obj (op X)).map c).app y).app n σ) z =
      mappingSpaceEval _ _ σ z ≫
        (c.app ((SmoothMultisimplicialIndex.smashAction (Fin d)).obj (y, z))).app n := by
  dsimp only [internalHom, Functor.curry_obj_obj_map, Functor.curry_obj_map_app, Functor.comp_map]
  erw [mappingSpaceEval_uncurry_map]
  dsimp
  simp
  rfl

/-- The evaluation is natural in the target. -/
theorem evaluation_naturality {C C' : SmoothMultisimplicialPresheaf (Fin d)} (c : C ⟶ C')
    (hC : globularFibrations d (terminal.from C)) (hC' : globularFibrations d (terminal.from C')) :
    Functor.whiskerLeft (zeroSlice d) (((internalHom (Fin d)).obj
        (op ((cartEmbedding.embeddedBordisms d).obj (euclideanFamily d U)))).map c) ≫
      bordismPointEvaluation d U C' hC' =
    bordismPointEvaluation d U C hC ≫
      (cartPowering (discreteCorepr (op U))).map (Functor.whiskerLeft (zeroSlice d) c) := by
  refine NatTrans.ext (funext fun y => NatTrans.ext (funext fun n =>
    ConcreteCategory.hom_ext _ _ fun σ => mappingSpace_ext fun m f W => ?_))
  erw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
  refine ConcreteCategory.hom_ext _ _ fun gf => ?_
  obtain ⟨g, h⟩ := gf
  dsimp only [NatTrans.comp_app]
  change mappingSpaceEval _ _ (((bordismPointEvaluation d U C' hC').app y).app m _) W (g, h) = _
  refine (evaluation_apply d U C' hC' y _ W g h).trans ?_
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (cartPowering_map_eval (discreteCorepr (op U))
    (Functor.whiskerLeft (zeroSlice d) c) y (n := m)
    (((bordismPointEvaluation d U C hC).app y).app m _) W) _).symm
  refine (congrArg _ (ConcreteCategory.congr_hom
    (internalHom_map_eval d _ c ((zeroSlice d).obj y) _ ((W, FinPointed.of 1), op fun _ => ⦋0⦌))
    _)).trans ?_
  refine Eq.trans ?_ (congrArg (ConcreteCategory.hom
    (((Functor.whiskerLeft (zeroSlice d) c).app (W, y.2)).app m))
      (evaluation_apply d U C hC y _ W g h)).symm
  exact (ConcreteCategory.congr_hom
    (NatTrans.congr_app (c.naturality ((zeroSlice d).map ((sliceUnit y.2).app W))) m) _).symm

/-- Restriction to `⟨1⟩` identifies the simplices out of `j(U, ⟨1⟩)` with those of the powering by
`U`, so the last map of the evaluation loses nothing. -/
theorem pointIdentification_bijective (Y : CartesianSpaceᵒᵖ × FinPointed ⥤ SSet.{0})
    (y : CartesianSpaceᵒᵖ × FinPointed) (n : SimplexCategoryᵒᵖ) :
    Function.Bijective (((pointIdentification U Y).app y).app n) := by
  have := isIso_pointIdentification U Y
  exact (isIso_iff_bijective _).1 inferInstance

/-- The powering by `X` is right adjoint to the tensoring `(X ⊗ Z)(V, ⟨ℓ⟩) = X(V) × Z(V, ⟨ℓ⟩)`. -/
theorem nonempty_tensorLeft_adj_cartPowering (X : CartesianSpaceᵒᵖ ⥤ SSet.{0}) :
    Nonempty (tensorLeft (CategoryTheory.Prod.fst CartesianSpaceᵒᵖ FinPointed ⋙ X) ⊣
      cartPowering X) :=
  ⟨cartPoweringAdjunction X⟩

/-- The powering by a presheaf without simplices is a point. -/
theorem nonempty_isTerminal_cartPowering (X : CartesianSpaceᵒᵖ ⥤ SSet.{0})
    (hX : ∀ W n, IsEmpty ((X.obj W).obj n)) (Y : CartesianSpaceᵒᵖ × FinPointed ⥤ SSet.{0}) :
    Nonempty (IsTerminal ((cartPowering X).obj Y)) := by
  refine ⟨IsTerminal.ofUniqueHom (fun Z => (cartPoweringAdjunction X).homEquiv Z Y
    { app := fun z =>
        { app := fun n => ↾fun p => ((hX z.1 n).false p.1).elim
          naturality := fun _ n _ => by
            ext p
            exact ((hX z.1 _).false p.1).elim }
      naturality := fun z _ _ => by
        ext n p
        exact ((hX z.1 n).false p.1).elim }) fun Z m => ?_⟩
  refine ((cartPoweringAdjunction X).homEquiv Z Y).symm.injective ?_
  ext z n p
  exact ((hX z.1 n).false p.1).elim

/-- The powering by the point is the identity. -/
theorem nonempty_cartPowering_unit_iso :
    Nonempty (cartPowering (𝟙_ (CartesianSpaceᵒᵖ ⥤ SSet.{0})) ≅ 𝟭 _) :=
  ⟨cartPoweringUnitIso⟩

/-- The internal hom is right adjoint to the Day convolution with `X`, the left Kan extension of
`X(V, ⟨m⟩) × Z(V, ⟨ℓ⟩)` along `(V, ⟨m⟩, ⟨ℓ⟩) ↦ (V, ⟨m⟩ ∧ ⟨ℓ⟩)`. -/
theorem nonempty_adj_cartGammaInternalHom (X : CartesianSpaceᵒᵖ × FinPointed ⥤ SSet.{0}) :
    Nonempty (((Functor.whiskeringLeft _ _ SSet.{0}).obj
        ((CategoryTheory.Prod.fst _ _).prod (𝟭 FinPointed)) ⋙
      tensorLeft (CategoryTheory.Prod.fst _ _ ⋙ X)) ⋙ cartSmash.lan ⊣ cartGammaInternalHom X) :=
  ⟨cartGammaInternalHomAdjunction X⟩

/-- The internal hom out of the unit `j(ℝ⁰, ⟨1⟩)` of the Day convolution is the identity. -/
theorem nonempty_cartGammaInternalHom_unit_iso (Y : CartesianSpaceᵒᵖ × FinPointed ⥤ SSet.{0}) :
    Nonempty ((cartGammaInternalHom (discreteCorepr
      ((op (ExtendedSimplex.cartesianSpace 0), FinPointed.of 1) :
        CartesianSpaceᵒᵖ × FinPointed))).obj Y ≅ Y) := by
  let P := ExtendedSimplex.cartesianSpace 0
  have hP : ∀ (V : CartesianSpaceᵒᵖ), Unique (op P ⟶ V) := fun V =>
    { default := Quiver.Hom.op (show V.unop ⟶ P from ⟨fun _ => ⟨0, trivial⟩, contMDiff_const⟩)
      uniq := fun _ => Quiver.Hom.unop_inj (ContMDiffMap.ext fun _ =>
        Subtype.ext (Subsingleton.elim _ _)) }
  have := isIso_pointIdentification P Y
  let e : tensorLeft (CategoryTheory.Prod.fst CartesianSpaceᵒᵖ FinPointed ⋙ discreteCorepr (op P)) ≅
      𝟭 (CartesianSpaceᵒᵖ × FinPointed ⥤ SSet.{0}) := NatIso.ofComponents fun Z =>
    { hom := CartesianMonoidalCategory.snd _ Z
      inv := CartesianMonoidalCategory.lift
        { app := fun z =>
            { app := fun _ => ↾fun _ => (hP z.1).default
              naturality := fun _ _ _ => rfl }
          naturality := fun _ z _ => by
            ext n p
            exact (hP z.1).uniq _ |>.symm } (𝟙 Z)
      hom_inv_id := by
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · ext z n p
          exact ((hP z.1).uniq _).trans ((hP z.1).uniq _).symm
        · simp
      inv_hom_id := by simp }
  exact ⟨asIso (pointIdentification P Y) ≪≫
    (((cartPoweringAdjunction (discreteCorepr (op P))).ofNatIsoLeft e).rightAdjointUniq
      Adjunction.id).app Y⟩

/-- At the point the internal hom on `Cart × Γ` is the internal-hom `Γ`-space. -/
def cartGammaInternalHomPoint (X Y : CartesianSpaceᵒᵖ × FinPointed ⥤ SSet.{0}) (k : FinPointed) :
    ((cartGammaInternalHom X).obj Y).obj (op (ExtendedSimplex.cartesianSpace 0), k) ≅
      ((GammaObject.cartInternalHom X).obj Y).obj k :=
  let P : CartesianSpaceᵒᵖ × FinPointed ⥤ SSet.{0} := CategoryTheory.Prod.fst _ _ ⋙
    discreteCorepr (op (ExtendedSimplex.cartesianSpace 0))
  let c : X ⟶ P :=
    { app := fun z =>
        { app := fun _ => ↾fun _ =>
            Quiver.Hom.op (show z.1.unop ⟶ ExtendedSimplex.cartesianSpace 0 from
              ⟨fun _ => ⟨0, trivial⟩, contMDiff_const⟩)
          naturality := fun _ _ _ => rfl }
      naturality := fun _ _ _ => by
        ext p x
        exact Quiver.Hom.unop_inj (ContMDiffMap.ext fun _ =>
          Subtype.ext (Subsingleton.elim _ _)) }
  let e : X ≅ X ⊗ P :=
    { hom := CartesianMonoidalCategory.lift (𝟙 X) c
      inv := CartesianMonoidalCategory.fst X P
      hom_inv_id := CartesianMonoidalCategory.lift_fst _ _
      inv_hom_id := CartesianMonoidalCategory.hom_ext _ _ (by simp) (by
        ext z p x
        exact Quiver.Hom.unop_inj (ContMDiffMap.ext fun _ =>
          Subtype.ext (Subsingleton.elim _ _))) }
  { hom := eHomWhiskerRight SSet.{0} e.hom _
    inv := eHomWhiskerRight SSet.{0} e.inv _
    hom_inv_id := by
      refine (eHomWhiskerRight_comp SSet.{0} _ _ _).symm.trans ?_
      rw [e.inv_hom_id]
      exact eHomWhiskerRight_id SSet.{0} _ _
    inv_hom_id := by
      refine (eHomWhiskerRight_comp SSet.{0} _ _ _).symm.trans ?_
      rw [e.hom_inv_id]
      exact eHomWhiskerRight_id SSet.{0} _ _ }

open Manifold StructuredSite

/-- By Yoneda the map sends the identity to the canonical family of points. -/
theorem canonicalPointMap_id (n : SimplexCategoryᵒᵖ) :
    ((canonicalPointMap d U).app ((op U, FinPointed.of 1), op fun _ => ⦋0⦌)).app n (𝟙 _) =
      canonicalPoint d U := by
  change ConcreteCategory.hom ((cartEmbedding.bordismIndex d ⋙
    (embeddedBordismPresheaf ofMan d).obj (euclideanFamily d U)).map
      (𝟙 ((op U, FinPointed.of 1), op fun _ => ⦋0⦌))) (EmbeddedBordism.mk (canonicalPointRep d U)) = _
  rw [CategoryTheory.Functor.map_id]
  rfl

/-- In direction `k` the negative half space is below, the positive one above. -/
theorem halfSpaces (k : Fin d) (u : U.toManifold) :
    fibreSection d U u (EuclideanSpace.single k (-1)) ∈
        ((canonicalPointRep d U).bordism.bordism.grid.tuple k 0).lt ∧
      fibreSection d U u (EuclideanSpace.single k 1) ∈
        ((canonicalPointRep d U).bordism.bordism.grid.tuple k 0).gt := by
  refine ⟨show fibreCoord d U _ k < 0 from ?_, show 0 < fibreCoord d U _ k from ?_⟩ <;>
    simp [fibreCoord_fibreSection]

/-- The other coordinate axes lie on the cut. -/
theorem hyperplane {k l : Fin d} (h : l ≠ k) (u : U.toManifold) (t : ℝ) :
    fibreSection d U u (EuclideanSpace.single l t) ∈
        ((canonicalPointRep d U).bordism.bordism.grid.tuple k 0).eq := by
  change fibreCoord d U _ k = 0
  simp [fibreCoord_fibreSection, h.symm]

/-- The core is the zero section, all of it labelled `1`. -/
theorem mem_core_iff (x : (euclideanProduct d U).Tot) :
    x ∈ (canonicalPointRep d U).bordism.bordism.core ↔ fibreCoord d U x = 0 := by
  refine ⟨fun h => fibreCoord_eq_zero d U h.1, fun h => ⟨mem_iInter.2 fun k => ?_,
    Option.some_ne_none _⟩⟩
  exact ⟨Or.inr (congrArg (fun y : EuclideanSpace ℝ (Fin d) => y k) h),
    Or.inr (congrArg (fun y : EuclideanSpace ℝ (Fin d) => y k) h)⟩

/-- Every representative of the canonical point has the zero section as the image of its core. -/
theorem coreImage_eq_zeroSection
    (a : EmbeddedBordism.Rep (euclideanFamily d U) (cartEmbedding.toStCart.obj U) 1 fun _ => ⦋0⦌)
    (h : EmbeddedBordism.mk a = canonicalPoint d U) :
    EmbeddedBordismSanity.coreImage a = {x | fibreCoord d U x = 0} := by
  refine (EmbeddedBordismSanity.coreImage_eq h).trans ?_
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (mem_core_iff d U y).1 hy
  · exact fun hx => ⟨x, (mem_core_iff d U x).2 hx, map_id_apply (S := ofMan.toStructuredSite) x⟩

/-- Everything is labelled `1`, the first element of `⟨1⟩`, not the base point. -/
theorem partition_eq (x : (euclideanProduct d U).Tot) :
    (canonicalPointRep d U).bordism.bordism.partition x = some 0 :=
  rfl

/-- The family has a point over every point of `U`. -/
theorem exists_mem_core (u : U.toManifold) :
    ∃ x ∈ (canonicalPointRep d U).bordism.bordism.core, (euclideanProduct d U).redProj x = u :=
  ⟨fibreSection d U u 0, (mem_core_iff d U _).2 (fibreCoord_fibreSection d U u 0),
    snd_fibreSection d U u 0⟩

/-! ### The values of theories -/

open SmallSmoothManifoldCat.Sanity EmbeddedBordism EmbeddedBordismSanity DiscretePresheaf
open SmoothDCategoryGlobularSanity

variable {p : ofMan.FEmb 0} {V : CartesianSpace} {l : ℕ} {m : Multisimplex 0}

/-- The map of bases of an embedded bordism. -/
def baseMap : EmbeddedBordism p (cartEmbedding.toStCart.obj V) l m → V.carrier →
    (toFamily p.obj).Bas :=
  Quot.lift (fun a w => ofMan.reduction.map a.hom.base (V.toManifoldDiffeo.symm w))
    fun a b ⟨c, φ, ψ, e⟩ => by
      have key : ∀ (r : Rep p (cartEmbedding.toStCart.obj V) l m) (χ : c ⟶ r.bordism),
          (χ.map ≫ r.hom).base = r.hom.base := fun r χ => by
        rw [FEmb.comp_base, χ.base_eq]
        exact Category.id_comp _
      rw [← key a φ, ← key b ψ, e]

/-- The theory in dimension zero that records the labels of the points lying over `T`. -/
def labelTheory (T : Set (toFamily p.obj).Bas) :
    (cartEmbedding.embeddedBordisms 0).obj p ⟶ subsetFunctionsSmooth (Fin 0) :=
  Functor.whiskerRight (G := embeddedSets p) (H := CategoryTheory.Prod.fst _ _ ⋙ subsetFunctions)
    { app := fun x => ↾fun (e : EmbeddedBordism p (cartEmbedding.toStCart.obj x.1.1.unop) x.1.2
          x.2.unop) w => ({i | i ∈ labelsClass e w ∧ baseMap e w ∈ T} : Set (Fin x.1.2))
      naturality := fun x y φ => ConcreteCategory.hom_ext _ _ fun e => by
        induction e using Quot.ind with | _ a => ?_
        refine funext fun w => Set.ext fun j => ?_
        have hl := congrFun (labels_transform φ.1.1.unop φ.1.2 φ.2.unop a) w
        have hb : baseMap (EmbeddedBordism.mk (a.transform (cartEmbedding.toStCart.map φ.1.1.unop)
            φ.1.2 φ.2.unop)) w = baseMap (EmbeddedBordism.mk a) (φ.1.1.unop w) :=
          congrArg (fun v => ofMan.reduction.map a.hom.base (x.1.1.unop.toManifoldDiffeo.symm
            (φ.1.1.unop v))) (y.1.1.unop.toManifoldDiffeo.apply_symm_apply w)
        refine (and_congr (Set.ext_iff.1 hl j) (iff_of_eq (congrArg (· ∈ T) hb))).trans ⟨?_, ?_⟩
        · rintro ⟨⟨i, hi, hj⟩, hT⟩
          exact ⟨i, ⟨hi, hT⟩, hj⟩
        · rintro ⟨i, ⟨hi, hT⟩, hj⟩
          exact ⟨⟨i, hi, hj⟩, hT⟩ }
    (Functor.const SimplexCategoryᵒᵖ)

/-- `⟨m⟩ → ⟨m⟩ ∧ ⟨1⟩`. -/
def toSmashOne (l : FinPointed) : l ⟶ FinPointed.smash.obj (l, FinPointed.of 1) :=
  FinPointed.ofPartial fun i => some (finProdFinEquiv (i, (0 : Fin 1)))

/-- The maps `⟨m⟩ → ⟨m⟩ ∧ ⟨1⟩` are natural. -/
theorem toSmashOne_naturality {l l' : FinPointed} (f : l ⟶ l') :
    f ≫ toSmashOne l' =
      toSmashOne l ≫ FinPointed.smash.map (Prod.mkHom f (𝟙 (FinPointed.of 1))) := by
  refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => ?_))
  rcases o with _ | i
  · exact congrArg (toSmashOne l').hom.toFun f.hom.map_point
  · change Option.bind (f.hom.toFun (some i)) _ = Option.bind (f.hom.toFun
      (some (finProdFinEquiv.symm (finProdFinEquiv (i, (0 : Fin 1)))).1)) fun a =>
        some (finProdFinEquiv (a, (finProdFinEquiv.symm (finProdFinEquiv (i, (0 : Fin 1)))).2))
    rw [Equiv.symm_apply_apply]
    rfl

variable {d : ℕ}

/-- `C(z) → C(z ∧ ⟨1⟩)`. -/
def smashOneShift (C : SmoothMultisimplicialPresheaf (Fin d)) (V : CartesianSpaceᵒᵖ) :
    C ⟶ Prod.sectR ((zeroSlice d).obj (V, FinPointed.of 1)) _ ⋙
      SmoothMultisimplicialIndex.smashAction (Fin d) ⋙ C where
  app z := C.map (Prod.mkHom (Prod.mkHom (𝟙 z.1.1) (toSmashOne z.1.2)) (𝟙 z.2))
  naturality z z' u := by
    refine (C.map_comp _ _).symm.trans ((congrArg C.map ?_).trans (C.map_comp _ _))
    exact Prod.hom_ext (Prod.hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      (toSmashOne_naturality u.1.2)) ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- A map out of a presheaf `B` as a vertex of the internal hom at `(V, ⟨1⟩, 0)`. -/
def theoryVertex {B C : SmoothMultisimplicialPresheaf (Fin d)} (τ : B ⟶ C)
    (V : CartesianSpaceᵒᵖ) :
    ((((internalHom (Fin d)).obj (op B)).obj C).obj ((zeroSlice d).obj (V, FinPointed.of 1))).obj
      (op ⦋0⦌) :=
  MappingSanity.mappingSpaceVertexEquiv _ _
    (CartesianMonoidalCategory.fst B _ ≫ τ ≫ smashOneShift C V)

/-- A vertex of a space of maps evaluates to the map. -/
theorem mappingSpaceEval_vertex {J : Type} [SmallCategory J] {A X : J ⥤ SSet.{0}} (τ : A ⟶ X)
    (j : J) : mappingSpaceEval A X (MappingSanity.mappingSpaceVertexEquiv A X τ) j =
      (τ.app j).app (op ⦋0⦌) := by
  unfold mappingSpaceEval
  rw [MappingSanity.enrichedHomπ_mappingSpaceVertexEquiv]
  rfl

/-- The value of the vertex of a map. -/
theorem theoryVertex_eval {B C : SmoothMultisimplicialPresheaf (Fin d)} (τ : B ⟶ C)
    (V : CartesianSpaceᵒᵖ) (w : SmoothMultisimplicialIndex (Fin d)) (b : (B.obj w).obj (op ⦋0⦌))
    (g : ((V, FinPointed.of 0), op fun _ => ⦋0⦌) ⟶ w) :
    mappingSpaceEval _ _ (theoryVertex τ V) w (b, g) =
      (C.map (Prod.mkHom (Prod.mkHom (𝟙 w.1.1) (toSmashOne w.1.2)) (𝟙 w.2))).app (op ⦋0⦌)
        ((τ.app w).app (op ⦋0⦌) b) := by
  unfold theoryVertex
  erw [mappingSpaceEval_vertex]
  rfl

/-- The evaluation of a theory given by a map out of the bordisms: the value of the map at the
canonical family of points. -/
theorem evaluation_theoryVertex (U : CartesianSpace) (C : SmoothMultisimplicialPresheaf (Fin d))
    (hC : globularFibrations d (terminal.from C))
    (τ : (cartEmbedding.embeddedBordisms d).obj (euclideanFamily d U) ⟶ C)
    (V W : CartesianSpaceᵒᵖ) (g : V ⟶ W) (f : op U ⟶ W) :
    mappingSpaceEval (discreteCorepr V ⊗ discreteCorepr (op U))
        (Prod.sectL _ (FinPointed.of 1) ⋙ zeroSlice d ⋙ C)
        (((bordismPointEvaluation d U C hC).app (V, FinPointed.of 1)).app (op ⦋0⦌)
          (theoryVertex τ V)) W (g, f) =
      (C.map ((Prod.mkHom (Prod.mkHom f (𝟙 _)) (𝟙 _) :
          ((op U, FinPointed.of 1), op fun _ => ⦋0⦌) ⟶
            (((W, FinPointed.of 1), op fun _ => ⦋0⦌) : SmoothMultisimplicialIndex (Fin d))))).app
        (op ⦋0⦌) ((τ.app ((op U, FinPointed.of 1), op fun _ => ⦋0⦌)).app (op ⦋0⦌)
          (canonicalPoint d U)) := by
  let z : SmoothMultisimplicialIndex (Fin d) := ((op U, FinPointed.of 1), op fun _ => ⦋0⦌)
  let w : SmoothMultisimplicialIndex (Fin d) := ((W, FinPointed.of 1), op fun _ => ⦋0⦌)
  let u : z ⟶ w := Prod.mkHom (Prod.mkHom f (𝟙 _)) (𝟙 _)
  refine (evaluation_apply d U C hC (V, FinPointed.of 1) (theoryVertex τ V) W g f).trans
    ((congrArg _ (theoryVertex_eval τ V w _ _)).trans ?_)
  have hτ := ConcreteCategory.congr_hom (NatTrans.congr_app (τ.naturality u) (op ⦋0⦌))
    (canonicalPoint d U)
  refine Eq.trans ?_ hτ
  refine ((C ⋙ (evaluation _ _).obj (op ⦋0⦌)).map_comp_apply (Prod.mkHom (Prod.mkHom (𝟙 W)
    (toSmashOne (FinPointed.of 1))) (𝟙 _) : w ⟶ _) ((zeroSlice d).map
      ((sliceUnit (FinPointed.of 1)).app W)) _).symm.trans ?_
  have h : (Prod.mkHom (Prod.mkHom (𝟙 W) (toSmashOne (FinPointed.of 1))) (𝟙 _) : w ⟶ _) ≫
      (zeroSlice d).map ((sliceUnit (FinPointed.of 1)).app W) = 𝟙 w := by
    refine Prod.hom_ext (Prod.hom_ext (Category.comp_id (𝟙 W)) ?_) (Category.comp_id _)
    refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => ?_))
    rcases o with _ | i
    · rfl
    · exact congrArg some (Subsingleton.elim (α := Fin 1) _ _)
  refine (congrArg (fun k => (C ⋙ (evaluation _ _).obj (op ⦋0⦌)).map k _) h).trans
    (((C ⋙ (evaluation _ _).obj (op ⦋0⦌)).map_id_apply w _).trans ?_)
  rfl

/-- In dimension zero every set `T` of points of `U` is the value at the point of a theory with
values in the subset-valued functions: the theory of the labels of the points that lie over `T`. -/
theorem exists_evaluation_eq_indicator (U : CartesianSpace) (T : Set U.carrier)
    (V : CartesianSpaceᵒᵖ) :
    ∃ σ, ∀ (W : CartesianSpaceᵒᵖ) (g : V ⟶ W) (f : op U ⟶ W),
      mappingSpaceEval (discreteCorepr V ⊗ discreteCorepr (op U))
          (Prod.sectL _ (FinPointed.of 1) ⋙ zeroSlice 0 ⋙ subsetFunctionsSmooth (Fin 0))
          (((bordismPointEvaluation 0 U _
            (globularFibrations_terminal_from_subsetFunctionsSmooth 0)).app
              (V, FinPointed.of 1)).app (op ⦋0⦌) σ) W (g, f) =
        fun w => ({_i | f.unop w ∈ T} : Set (Fin 1)) := by
  refine ⟨theoryVertex (labelTheory (U.toManifoldDiffeo ⁻¹' T)) V, fun W g f => ?_⟩
  refine (evaluation_theoryVertex U _ _ (labelTheory (U.toManifoldDiffeo ⁻¹' T)) V W g f).trans ?_
  refine funext fun w => Set.ext fun i => ⟨?_, fun h => ?_⟩
  · rintro ⟨j, ⟨-, hT⟩, -⟩
    have hT' : U.toManifoldDiffeo (U.toManifoldDiffeo.symm (f.unop w)) ∈ T := hT
    rwa [Diffeomorph.apply_symm_apply] at hT'
  · refine ⟨i, ⟨⟨fibreSection 0 U (U.toManifoldDiffeo.symm (f.unop w)) 0, ?_, ?_⟩, ?_⟩, rfl⟩
    · exact (congrArg U.toManifoldDiffeo (snd_fibreSection 0 U _ 0)).trans
        (U.toManifoldDiffeo.apply_symm_apply _)
    · exact congrArg some (Subsingleton.elim (α := Fin 1) _ _)
    · change U.toManifoldDiffeo (U.toManifoldDiffeo.symm (f.unop w)) ∈ T
      rw [Diffeomorph.apply_symm_apply]
      exact h

end StructuredManifoldSite.PointEvaluationSanity

end
