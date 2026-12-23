/-
The evaluation of field theories on bordisms with an (X, E)-structure on the shape of the
presheaf of structures, and the span from that shape to the frames.
-/
import Canon.Bordism.Higher.FramedAction
import Canon.Bordism.Higher.LinearAction
import Canon.Bordism.Higher.StructurePresheaf
import Canon.Bordism.Higher.Postcompose
import Canon.HigherCat.DerivedShape
import Canon.HigherCat.Equivariant
import Canon.HigherCat.InvertibleTheories
import Canon.HigherCat.MonoidalFunAction
import Canon.Lemmas.CobordismGeneral.GeneralLinear.PointSpace
import Canon.Lemmas.CobordismGeneral.GeneralLinear.StructureScaling
import Canon.Lemmas.CobordismGeneral.GeneralLinear.Basic
import Canon.Lemmas.HigherCat.EquivariantPairing
import Canon.Lemmas.FurtherTheory.ChainPointHomotopy
import Canon.Lemmas.FurtherTheory.TangentialMap
import Canon.Lemmas.HigherCat.HomotopyColimitInvariance
import Canon.Topology.OrthonormalFrameBundle

/-!
# Field theories as equivariant maps out of the shape of the structures

Let `S` be the presheaf of `(X, E)`-structures on the trivial families `ℝ^n × U → U` over
cartesian spaces and `LB∫ S` its left derived shape. A simplex of `LB∫ S` contains a chain
`U_k → ⋯ → U₀` of cartesian spaces and a simplex `σ` of structures over `U₀`. A choice of a
singular simplex `u` in `U₀` for each chain, natural in the simplicial operators, evaluates `σ`
to a family of structures on a point: over the parameter `s` the map to `X` and the isomorphism
of `σ s` at `(0, u s)`. A framed bordism gets an `(X, E)`-structure from each of them, so every
field theory on bordisms with an `(X, E)`-structure restricts to a family of framed field
theories parametrised by `LB∫ S`, equivariantly for the general linear group and naturally in
`(X, E)`. This is the comparison map of the cobordism hypothesis for the general linear group.

The choice of `u` is harmless: any two choices are homotopic over the chains, cartesian spaces
being contractible, and so give homotopic comparison maps. On the constant chains at the point the
choice does not enter, and there the map is the restriction along the frames: this is seen on the
span from the frames of `E` to `LB∫ S` whose apex is the product of the frames with the universal
space.

## Main definitions

* `HigherBord.PBordStrGamma.evalShape n E C`: the comparison map.
* `HigherBord.frameShapeSpan n E`: the span between the frames and the shape.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Bundle

namespace CartesianSpace

/-- A singular simplex in the first space of each chain of cartesian spaces, chosen compatibly
with the simplicial operators and the maps of the chains. Every other such choice is homotopic
to it. -/
noncomputable def chainPoint {k : SimplexCategoryᵒᵖ} (c : (nerve CartesianSpaceᵒᵖ).obj k) :
    C(HigherBord.ExtSimplex k.unop.len, ((c : ComposableArrows _ _).obj 0).unop.carrier) :=
  exists_chainPoint_forall_homotopic.choose k.unop.len c

/-- The chosen simplices commute with the simplicial operators and the maps of the chain. -/
theorem chainMap_chainPoint_map {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k')
    (c : (nerve CartesianSpaceᵒᵖ).obj k) (s : HigherBord.ExtSimplex k'.unop.len) :
    chainMap (c : ComposableArrows _ _) (Fin.zero_le (θ.unop.toOrderHom 0))
        (chainPoint ((nerve CartesianSpaceᵒᵖ).map θ c) s) =
      chainPoint c (HigherCat.extSimplexMap θ.unop s) :=
  exists_chainPoint_forall_homotopic.choose_spec.1 k.unop.len k'.unop.len θ.unop c s

end CartesianSpace

namespace FurtherTheory

open HigherBord HigherCat

variable {n : ℕ}

/-- The space of field theories on the bordisms `A`, as a functor of the target: a map of targets
acts by composition. -/
def theorySpace (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    (SegalGamma ⥤ NUpleSimplicialSpace.{0} n) ⥤ SSet.{0} where
  obj C := (symmMonoidalFun A C).core
  map f := symmMonoidalFun.postcomp A f
  map_id C := by
    ext k T
    exact Subtype.ext (funext fun l => funext fun σ => Category.comp_id _)
  map_comp f g := by
    ext k T
    exact Subtype.ext (funext fun l => funext fun σ => (Category.assoc _ _ _).symm)

end FurtherTheory

namespace HigherBord

open HigherCat CobordismGeneral TangentialType

variable {n : ℕ} {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]

/-- The family of maps from the trivial bundle with fibre `ℝ^n` over a point to `E` given by a
family of structures `Φ` on `ℝ^n × U → U` and a family `u` of points of `U`: over the parameter
`s` the isomorphism of `Φ s` at `(0, u s)`. -/
noncomputable def structureTotal {l : ℕ} {U : Type} [TopologicalSpace U]
    (Φ : ExtSimplex l → FamilyStructure n E U) (u : ExtSimplex l → U)
    (p : ExtSimplex l × TotalSpace (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))) :
    TotalSpace (EuclideanSpace ℝ (Fin n)) E :=
  (Φ p.1).toContinuousMap ((0, u p.1), p.2.snd)

/-- Continuous families of structures and of points give a continuous family of fibrewise linear
isomorphisms. -/
theorem isFibrewiseIso_structureTotal {l : ℕ} {U : Type} [TopologicalSpace U]
    [LocallyCompactSpace U] [∀ x, TopologicalSpace (E x)] [FiberBundle (EuclideanSpace ℝ (Fin n)) E]
    (Φ : C(ExtSimplex l, FamilyStructure n E U)) (u : C(ExtSimplex l, U)) :
    IsFibrewiseIso (structureTotal Φ u) := by
  have hΦ : Continuous fun p : ExtSimplex l × TotalSpace (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) => (Φ p.1).toContinuousMap :=
    (continuous_induced_dom.comp Φ.continuous).comp continuous_fst
  have hu : Continuous fun p : ExtSimplex l × TotalSpace (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) =>
      (((0, u p.1), p.2.snd) :
        (EuclideanSpace ℝ (Fin n) × U) × EuclideanSpace ℝ (Fin n)) :=
    (continuous_const.prodMk (u.continuous.comp continuous_fst)).prodMk
      ((continuous_snd.comp (Bundle.Trivial.isInducing_toProd PUnit.{1}
        (EuclideanSpace ℝ (Fin n))).continuous).comp continuous_snd)
  refine ⟨continuous_eval.comp (hΦ.prodMk hu), fun s _ => (Φ s).base (0, u s),
    fun s _ => (Φ s).triv (0, u s), ?_, fun _ => rfl⟩
  have h0 : Continuous fun s : ExtSimplex l => (Φ s).toContinuousMap ((0, u s), 0) :=
    continuous_eval.comp ((continuous_induced_dom.comp Φ.continuous).prodMk
      ((continuous_const.prodMk u.continuous).prodMk continuous_const))
  exact ((FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin n)) E).comp h0).comp continuous_fst

variable [∀ x, TopologicalSpace (E x)] [FiberBundle (EuclideanSpace ℝ (Fin n)) E]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

variable (n E) in
/-- The family of maps of bundles of a simplex of the shape of the structures: the simplex of
structures of its first space, evaluated at the origin and the chosen simplex of that space. -/
noncomputable def shapeTotal {k : SimplexCategoryᵒᵖ}
    (z : ((borelHomotopyColimit CartesianSpaceᵒᵖ _).obj (structurePresheaf n E)).X.obj k)
    (p : ExtSimplex k.unop.len × TotalSpace (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))) :
    TotalSpace (EuclideanSpace ℝ (Fin n)) E :=
  ((show C(ExtSimplex k.unop.len, FamilyStructure n E _) from
      ((z.1 : ComposableArrows _ _).obj 0).2) p.1).toContinuousMap
    ((0, CartesianSpace.chainPoint ((z.1 : ComposableArrows _ _) ⋙ CategoryOfElements.π _) p.1),
      p.2.snd)

omit [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E] in
/-- The family of maps of a simplex of the shape is a continuous family of fibrewise linear
isomorphisms. -/
theorem isFibrewiseIso_shapeTotal {k : SimplexCategoryᵒᵖ}
    (z : ((borelHomotopyColimit CartesianSpaceᵒᵖ
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj
          (structurePresheaf n E)).X.obj k) :
    IsFibrewiseIso (shapeTotal n E z) :=
  isFibrewiseIso_structureTotal _ _

omit [∀ x, TopologicalSpace (E x)] [FiberBundle (EuclideanSpace ℝ (Fin n)) E]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E] in
/-- The families of maps commute with the simplicial operators. -/
theorem shapeTotal_map {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k')
    (z : ((borelHomotopyColimit CartesianSpaceᵒᵖ
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj
          (structurePresheaf n E)).X.obj k) :
    shapeTotal n E (((borelHomotopyColimit CartesianSpaceᵒᵖ
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj
          (structurePresheaf n E)).X.map θ z) =
      fun p => shapeTotal n E z (extSimplexMap θ.unop p.1, p.2) := by
  funext p
  obtain ⟨z, e⟩ := z
  let d : Fin (k.unop.len + 1) ⥤ _ := z
  let h : (0 : Fin (k.unop.len + 1)) ⟶ θ.unop.toOrderHom 0 := homOfLE (Fin.zero_le _)
  have hσ := (d.map h).2
  unfold shapeTotal
  have hp := CartesianSpace.chainMap_chainPoint_map θ
    ((z : ComposableArrows _ _) ⋙ CategoryOfElements.π _) p.1
  with_unfolding_all
    exact (congrArg (fun x : C(ExtSimplex k.unop.len, FamilyStructure n E _) =>
      (x (extSimplexMap θ.unop p.1)).toContinuousMap ((0, _), p.2.snd)) hσ.symm).trans
      (congrArg (fun y => FamilyStructure.toContinuousMap _ ((0, y), p.2.snd)) hp)

omit [∀ x, TopologicalSpace (E x)] [FiberBundle (EuclideanSpace ℝ (Fin n)) E]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E] in
/-- Translating a simplex of the shape and the framings by the same simplex of the general
linear group does not change the family of maps. -/
theorem shapeTotal_smulApp_reframeTotal {k : SimplexCategoryᵒᵖ}
    (γ : C(ExtSimplex k.unop.len, Matrix.GeneralLinearGroup (Fin n) ℝ))
    (z : ((borelHomotopyColimit CartesianSpaceᵒᵖ
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj
          (structurePresheaf n E)).X.obj k) :
    (fun q => shapeTotal n E
      (smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))
        _ γ z) (q.1, reframeTotal γ q)) = shapeTotal n E z := by
  funext q
  obtain ⟨z, e⟩ := z
  unfold shapeTotal
  refine Eq.trans (b := FamilyStructure.toContinuousMap _
    ((generalLinearEquiv (γ q.1)⁻¹ 0, _),
      generalLinearEquiv (γ q.1)⁻¹ (generalLinearEquiv (γ q.1) q.2.snd))) rfl ?_
  refine congrArg₂ (fun a b => FamilyStructure.toContinuousMap _ ((a, _), b)) (map_zero _) ?_
  exact (generalLinearEquiv_mul _ _ _).symm.trans
    ((congrArg (fun g => generalLinearEquiv g q.2.snd) (inv_mul_cancel _)).trans
      (generalLinearEquiv_one _))

/-- Giving framed bordisms the structures of a simplex of the shape commutes with the spatial
simplicial operators. -/
theorem postcomp_shapeTotal_map {m : SegalGamma} {K : (Fin n → SimplexCategory)ᵒᵖ}
    {L L' : SimplexCategoryᵒᵖ} (θ : L ⟶ L') (x : (((PBordFrGamma n n).obj m).obj K).obj L)
    (z : ((borelHomotopyColimit CartesianSpaceᵒᵖ
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj
          (structurePresheaf n E)).X.obj L) :
    StableStrTuple.postcomp (shapeTotal n E
        (((borelHomotopyColimit CartesianSpaceᵒᵖ _).obj (structurePresheaf n E)).X.map θ z))
        (isFibrewiseIso_shapeTotal _) (((PBordFrGamma n n).obj m |>.obj K).map θ x) =
      (((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).obj m).obj K).map θ
        (StableStrTuple.postcomp (shapeTotal n E z) (isFibrewiseIso_shapeTotal z) x) := by
  refine Eq.trans ?_ (StableStrTuple.postcomp_spatial (isFibrewiseIso_shapeTotal z)
    θ.unop.toOrderHom x).symm
  exact StableStrTuple.postcomp_congr (shapeTotal_map θ z) (isFibrewiseIso_shapeTotal _)
    ((isFibrewiseIso_shapeTotal z).comp_left (extSimplexMap θ.unop).continuous) _

variable (n E) in
/-- The pairing of framed bordisms with the shape of the structures into the bordisms with an
`(X, E)`-structure. -/
noncomputable def PBordFrGamma.shapePairing (m : SegalGamma)
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    ((PBordFrGamma n n).obj m).obj K ⊗
        ((borelHomotopyColimit CartesianSpaceᵒᵖ _).obj (structurePresheaf n E)).X ⟶
      ((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).obj m).obj K where
  app L := ↾fun p =>
    StableStrTuple.postcomp (shapeTotal n E p.2) (isFibrewiseIso_shapeTotal p.2) p.1
  naturality _ _ θ := by ext p; exact postcomp_shapeTotal_map θ p.1 p.2

/-- The pairing commutes with the simplicial structure maps. -/
theorem PBordFrGamma.shapePairing_map (m : SegalGamma) {K K' : (Fin n → SimplexCategory)ᵒᵖ}
    (g : K ⟶ K') :
    ((PBordFrGamma n n).obj m).map g ▷ _ ≫ PBordFrGamma.shapePairing n E m K' =
      PBordFrGamma.shapePairing n E m K ≫
        ((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).obj m).map g := by
  ext L p
  exact (StableStrTuple.postcomp_reindex (isFibrewiseIso_shapeTotal p.2)
    (fun i => (g.unop i).toOrderHom) p.1).symm

/-- The pairing commutes with the maps induced by pointed maps. -/
theorem PBordFrGamma.shapePairing_app {m m' : SegalGamma} (f : m ⟶ m')
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    ((PBordFrGamma n n).map f).app K ▷ _ ≫ PBordFrGamma.shapePairing n E m' K =
      PBordFrGamma.shapePairing n E m K ≫
        ((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).map f).app K := by
  ext L p
  exact (StableStrTuple.postcomp_gamma (isFibrewiseIso_shapeTotal p.2) f.hom.toFun p.1).symm

/-- The pairing does not change when the general linear group acts on the framed bordisms and on
the shape. -/
theorem PBordFrGamma.shapePairing_smulApp (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ)
    (c : SimplexCategoryᵒᵖ)
    (g : (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.GeneralLinearGroup (Fin n) ℝ)).obj c)
    (x : (((PBordFrGamma n n).obj m).obj K).obj c)
    (s : ((borelHomotopyColimit CartesianSpaceᵒᵖ
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj
          (structurePresheaf n E)).X.obj c) :
    (PBordFrGamma.shapePairing n E m K).app c (smulApp _ _ g x, smulApp _ _ g s) =
      (PBordFrGamma.shapePairing n E m K).app c (x, s) :=
  (StableStrTuple.postcomp_postcomp (isFibrewiseIso_reframeTotal g)
    (isFibrewiseIso_shapeTotal _) x).trans
    (StableStrTuple.postcomp_congr (shapeTotal_smulApp_reframeTotal g s)
      ((isFibrewiseIso_reframeTotal g).comp (isFibrewiseIso_shapeTotal _))
      (isFibrewiseIso_shapeTotal s) x)

/-- The restriction of field theories along the structures of the shape is equivariant. -/
theorem range_curry_shapePairing_le (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    Subfunctor.range (MonoidalClosed.curry ((β_ _ _).hom ≫
      symmMonoidalFun.pair (PBordFrGamma.shapePairing n E)
        (fun m _ _ g => PBordFrGamma.shapePairing_map m g)
        (fun _ _ f K => PBordFrGamma.shapePairing_app f K) C)) ≤
      equivariantHom (ContinuousMap.yonedaPresheaf extSimplexTop
        (Matrix.GeneralLinearGroup (Fin n) ℝ)) _ (symmMonoidalFun (PBordFrGamma n n) C).core := by
  rintro k _ ⟨T, rfl⟩ c b g z
  exact symmMonoidalFun.pair_smulApp
    (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))
    (PBordFrGamma.shapePairing n E)
    (fun m _ _ g => PBordFrGamma.shapePairing_map m g)
    (fun _ _ f K => PBordFrGamma.shapePairing_app f K)
    (fun m K c g x s => PBordFrGamma.shapePairing_smulApp m K c g x s) C c _ g z

/-- The restriction of field theories along the structures of the shape is natural in the type of
structure: restricting first along a map of bundles amounts to following the structures with it. -/
theorem curry_shapePairing_naturality {ξ η : TangentialType n} (φ : ξ ⟶ η)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    (symmMonoidalFun.precomp ((bordisms n).map φ) C).app _ ≫
        MonoidalClosed.curry ((β_ _ _).hom ≫
          symmMonoidalFun.pair (PBordFrGamma.shapePairing n ξ.bundle.E)
            (fun m _ _ g => PBordFrGamma.shapePairing_map m g)
            (fun _ _ f K => PBordFrGamma.shapePairing_app f K) C) =
      MonoidalClosed.curry ((β_ _ _).hom ≫
          symmMonoidalFun.pair (PBordFrGamma.shapePairing n η.bundle.E)
            (fun m _ _ g => PBordFrGamma.shapePairing_map m g)
            (fun _ _ f K => PBordFrGamma.shapePairing_app f K) C) ≫
        (MonoidalClosed.pre
          ((borelHomotopyColimit CartesianSpaceᵒᵖ _).map ((structures n).map φ)).hom).app _ := by
  ext k T
  refine Functor.HomObj.ext (funext fun c => funext fun b => ?_)
  ext z
  exact (congrArg (fun w => (symmMonoidalFun.pair (PBordFrGamma.shapePairing n ξ.bundle.E)
      (fun m _ _ g => PBordFrGamma.shapePairing_map m g)
      (fun _ _ f K => PBordFrGamma.shapePairing_app f K) C).app c (w, z))
    (NatTrans.naturality_apply
      ((symmMonoidalFun.precomp ((bordisms n).map φ) C).app _) b T).symm).trans
    (symmMonoidalFun.pair_precomp (PBordFrGamma.shapePairing n ξ.bundle.E) _ _
      (PBordFrGamma.shapePairing n η.bundle.E)
      (fun m _ _ g => PBordFrGamma.shapePairing_map m g)
      (fun _ _ f K => PBordFrGamma.shapePairing_app f K) ((bordisms n).map φ)
      ((borelHomotopyColimit CartesianSpaceᵒᵖ _).map ((structures n).map φ)).hom
      (fun _ _ _ x r => StableStrTuple.postcomp_postcomp (isFibrewiseIso_shapeTotal r)
        (isFibrewiseIso φ _) x) C _ z)

variable (n E) in
/-- The comparison map of the cobordism hypothesis for the general linear group, from the space
of field theories on bordisms with an `(X, E)`-structure to the space of maps, equivariant for
the general linear group, from the left derived shape `LB∫ S` of the presheaf `S` of
`(X, E)`-structures to the space of framed field theories. It is natural in the structures: it is
the component at `(X, E)` of a natural transformation on the category of spaces with a vector bundle
of rank `n` and maps of bundles that are isomorphisms on the fibres.

A simplex of `LB∫ S` consists of a chain `U_k → ⋯ → U₀` of cartesian spaces, a simplex `σ` of
structures on `ℝ^n × U₀ → U₀` and a simplex of the universal space, which is not used. A field
theory `T` goes to the map that assigns to it the family of framed field theories `M ↦ T (M, σ)`:
over the parameter `s` the framed bordism is sent to the image of `(0, u s)` under `σ s` and its
framing is followed by the isomorphism of `σ s` at `(0, u s)`, where `u` is the singular simplex in
`U₀` of a family chosen for all chains naturally in the simplicial operators; another family gives a
homotopic map. A simplex of theories gives the same formula parameter by parameter. On the frames of
`E` this is Lurie's restriction to the points with a structure.

See more: grady-pavlov-geometric-cobordism-hypothesis p.31
See more: lurie-classification-tft-cobordism-hypothesis p.46
Convention: the map of Prop. 4.1.28 only, made strict; that it is an equivalence is a statement. Homotopy fixed points: equivariant maps, LB∫(S) being free; restrict to structured trivial families, read at chosen chain points (other choices give homotopic maps); C: any Γ-object. -/
noncomputable def PBordStrGamma.evalShape (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C).core ⟶
      ((equivariantHom
          (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))
          ((borelHomotopyColimit CartesianSpaceᵒᵖ _).obj (structurePresheaf n E)).X
          (symmMonoidalFun (PBordFrGamma n n) C).core : SSet.Subcomplex _) : SSet.{0}) :=
  SSet.Subcomplex.lift
    (NatTrans.app
      (F := ({ obj ξ := (symmMonoidalFun ((bordisms n).obj ξ.unop) C).core
               map φ := (symmMonoidalFun.precomp ((bordisms n).map φ.unop) C).app _ } :
        (TangentialType n)ᵒᵖ ⥤ SSet))
      (G := (structures n ⋙ borelHomotopyColimit CartesianSpaceᵒᵖ _ ⋙ Mod.forget _).op ⋙
        (@MonoidalClosed.internalHom SSet _ _ FunctorToTypes.monoidalClosed).flip.obj
          (symmMonoidalFun (PBordFrGamma n n) C).core)
      { app ξ := (MonoidalClosed.curry ((β_ _ _).hom ≫
          symmMonoidalFun.pair (PBordFrGamma.shapePairing n ξ.unop.bundle.E)
            (fun m _ _ g => PBordFrGamma.shapePairing_map m g)
            (fun _ _ f K => PBordFrGamma.shapePairing_app f K) C) :)
        naturality _ _ φ := curry_shapePairing_naturality φ.unop C } (op ⟨X, ⟨E⟩⟩))
    (range_curry_shapePairing_le C)

section Frames

variable {n : ℕ} {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

variable (n E) in
/-- The span of simplicial sets with an action of the orthogonal group between the bundle of
orthonormal frames of `E` and the left derived shape of the presheaf of `(X, E)`-structures.
Its apex is the product of the frames with the universal space of the general linear group, on
which the orthogonal group acts through the inclusion. Its first leg is the projection to the
frames. Its second leg sends a simplex of frames `β` and a simplex `e` of the universal space to
the constant chain at the cartesian space `ℝ^0` with the structures on `ℝ^n → ℝ^0` that are
constant with value the isometries of `β`, paired with `e`.

See more: grady-pavlov-geometric-cobordism-hypothesis p.31
Convention: spaces enter by singular simplices on extended simplices and the shape is the bar construction made free; that both legs are weak equivalences, as Remark 4.1.29 asserts, is part of the statement and not of the definition. -/
noncomputable def frameShapeSpan :
    Σ Z : Mod SSet.{0}
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)),
      (Z ⟶ ⟨ContinuousMap.yonedaPresheaf extSimplexTop
          (Bundle.orthonormalFrameBundle n E).TotalSpace⟩) ×
        (Z ⟶ (Mod.comap (orthogonalToGL n)).obj
          ((borelHomotopyColimit CartesianSpaceᵒᵖ
            (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj
                (structurePresheaf n E))) :=
  letI O := ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)
  letI G := ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ)
  letI P := ContinuousMap.yonedaPresheaf extSimplexTop
    (Bundle.orthonormalFrameBundle n E).TotalSpace
  letI : ModObj O (homotopyFixedPoints.universalSpace G) :=
    Mod.scalarRestriction (orthogonalToGL n) (homotopyFixedPoints.universalSpace G)
  letI : ModObj O (P ⊗ homotopyFixedPoints.universalSpace G) :=
    tensorModObj O P (homotopyFixedPoints.universalSpace G)
  ⟨{ X := P ⊗ homotopyFixedPoints.universalSpace G },
    Mod.Hom.mk' (fst P (homotopyFixedPoints.universalSpace G)) (by
      ext c x
      rfl),
    Mod.Hom.mk' (lift (fst P (homotopyFixedPoints.universalSpace G) ≫
        extSing.map (frameStructureMap (n := n) (E := E) (wholeSpace 0).carrier) ≫
          ofObj (structurePresheaf n E ⋙ Mod.forget G) (op (wholeSpace 0)))
      (snd P (homotopyFixedPoints.universalSpace G))) (by
      ext c x
      refine Prod.ext ?_ rfl
      exact (congrArg ((ofObj (structurePresheaf n E ⋙ Mod.forget G) (op (wholeSpace 0))).app c)
        (isSemilinear_frameStructureMap (n := n) (E := E) (wholeSpace 0).carrier c x.1 x.2.1)).trans
        (ofObj_smulApp (structurePresheaf n E) (op (wholeSpace 0)) _ _))⟩

end Frames

end HigherBord
