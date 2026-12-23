import Canon.DerivedGeometry.IntegralTransforms
import Canon.DerivedGeometry.SimplicialMonoidalPullback.Sanity
import Canon.DerivedGeometry.SimplicialPerfectStack
import Canon.InfinityCat.Adjunction.Sanity
import Canon.InfinityCat.InducedModuleMap.Sanity
import Canon.InfinityCat.IntegralTransform.Sanity
import Canon.Lemmas.DerivedGeometry.IndProper.FibreProductMaps
import Canon.Lemmas.DerivedGeometry.QCohTwistedSheaf
import Canon.Lemmas.DerivedGeometry.SimplicialModules.EmptySheaves
import Canon.Lemmas.FurtherTheory.DerivedGeometry.PerfectQC.InitialPoint
import Canon.Lemmas.FurtherTheory.IntegralKernel.ModuleVertices
import Canon.Lemmas.FurtherTheory.IntegralKernel.PointKernels
import Canon.Lemmas.FurtherTheory.IntegralKernel.TwoPoints
import Canon.Lemmas.FurtherTheory.IntegralTransform.Formula
import Canon.Lemmas.FurtherTheory.IntegralTransform.Invariance
import Canon.Lemmas.FurtherTheory.IntegralTransform.TensorExistence
import Canon.Lemmas.FurtherTheory.ModuleAlong.ActionColimits
import Canon.Lemmas.InfinityCat.Exchange
import Canon.Lemmas.InfinityCat.LinearPrecomposition
import Canon.Lemmas.InfinityCat.LinearTransform.Families
import Canon.Lemmas.InfinityCat.LinearTransform.ModuleFibration
import Canon.Lemmas.InfinityCat.Monadicity.FinalObjects
import Canon.Lemmas.InfinityCat.MonoidalTensorIso
import Canon.Lemmas.FurtherNotions.KernelTransform
import Canon.Models.FurtherTheory.SimplicialModules.AffinePushforward

/-!
# Tests of integral kernels and their dependence on the factors and the base

The map of fibre products of a map of diagrams has the expected points and paths, is functorial and
has the changes of one factor as special cases.  Linear functors of sheaves contain identities,
compose and exclude constants and, on two points, the automorphism that exchanges them.  Pullback of
kernels is functorial and is base change of modules, and one on two points pulls back to different
sheaves at them.  Pushforwards of kernels exist between perfect stacks, are unique, compose, include
identities and exclude constants; along `Spec R ⟶ Spec k` they are in general no equivalences.
Transforms pull back, tensor with the kernel and push forward, and are unique.  One exists if the
first factor is the base, and one from a perfect stack or an affine scheme to the point, where
direct image is global sections; on the point the family constant at the identity is none.
Restriction of the action is a base change, and tells apart the two maps to two points; restricted
families of linear functors exist uniquely.
-/

namespace IntegralKernel.IntegralTransformsSanity

universe u

open CategoryTheory Simplicial Limits MonoidalCategory SSet Opposite InfinityCat
open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.Prestack.fibreProduct
open FurtherTheory.IntegralKernel (twoPoints atPoint)
open FurtherTheory.IntegralTransform (marked marked_ι underlyingFunctor underlyingFunctor_ι
  areNaturallyEquivalent_formula isIntegralTransform_iff_areNaturallyEquivalent
  exists_isIntegralTransform_id)
open FurtherTheory.ModuleAlong (fibreSource fibreSource_ι isEquivalence_fibreSource_zero
  preservesSmallColimits_of_comp)
open FurtherTheory.SimplicialModules
open FurtherTheory.QCAffine (specOf)

section Notation

variable {k : Type u} [CommRing k] {X U V : Prestack k} (f : X ⟶ V) {g : U ⟶ V}

/-- Sheaves on `W`: the infinity-category underlying the monoidal one. -/
noncomputable abbrev sheaves (W : Prestack k) : SSet.{u + 1} :=
  deltaUnderlying 1 (associativeMonoidal (qcProj W))

/-- Sheaves on `X` as a module over sheaves on `V`, which act through pullback along `f`. -/
noncomputable abbrev sheafModule : SSet.{u + 1} :=
  leftModuleOfFunctor (associativeMonoidal (qcProj X)) (qcMonoidalPullback f)

/-- The acting sheaves on `V` of an object of the module. -/
noncomputable abbrev acting : sheafModule f ⟶ associativeMonoidalTotal (qcProj V) :=
  leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj X)) (qcMonoidalPullback f)

/-- The edge of families of sheaves on `X` that an object of the module consists of. -/
noncomputable abbrev markedEdge :
    sheafModule f ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj (associativeMonoidalTotal (qcProj X)) :=
  leftModuleOfFunctor.arrow (associativeMonoidal (qcProj X)) (qcMonoidalPullback f)

/-- Objects of the module without acting sheaves are sheaves on `X`. -/
noncomputable abbrev sheaf :
    (tensoredUnderlying (associativeMonoidal (qcProj V)) (acting f) : SSet.{u + 1}) ⟶ sheaves X :=
  marked (qcMonoidalPullback_proj f)

/-- The values of a family of linear functors from sheaves on `X` to sheaves on `U`. -/
noncomputable abbrev values {K : SSet.{u + 1}} (Φ : K ⟶ (linearQC f g : SSet.{u + 1})) :
    (tensoredUnderlying (associativeMonoidal (qcProj V)) (acting f) : SSet.{u + 1}) ⊗ K ⟶
      sheaves U :=
  underlyingFunctor Φ ≫ sheaf g

end Notation

section FibreProduct

variable {k : Type u} [CommRing k] {X U V X' U' V' : Prestack k} {f : X ⟶ V} {g : U ⟶ V}
  {f' : X' ⟶ V'} {g' : U' ⟶ V'} {a : X ⟶ X'} {b : U ⟶ U'} {c : V ⟶ V'}
  (ha : a ≫ f' = f ≫ c) (hb : b ≫ g' = g ≫ c)

/-- The first point goes to its image. -/
theorem fibreProductMap_fst : fibreProductMap a b c ha hb ≫ fst f' g' = fst f g ≫ a := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  exact (pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans (Category.assoc _ _ _).symm))

/-- The second point goes to its image. -/
theorem fibreProductMap_snd : fibreProductMap a b c ha hb ≫ snd f' g' = snd f g ≫ b := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  exact (pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans (Category.assoc _ _ _).symm))

/-- The path goes to its image under the map of bases, at each moment. -/
theorem fibreProductMap_homotopy :
    (fibreProductMap a b c ha hb).hom.left ▷ Δ[1] ≫
      InfinityCat.pathFibreProduct.homotopy f'.hom g'.hom =
      InfinityCat.pathFibreProduct.homotopy f.hom g.hom ≫ c.hom.left := by
  have h : (fibreProductMap a b c ha hb).hom.left ≫ path f' g' =
      path f g ≫ VerticalPath.map c.hom.left (Over.w c.hom) := pullback.lift_snd _ _ _
  refine (comp_whiskerRight_assoc _ _ _ _).symm.trans
    ((congrArg (fun m => m ▷ Δ[1] ≫ VerticalPath.ev V'.obj.hom) h).trans ?_)
  refine (comp_whiskerRight_assoc _ _ _ _).trans ((congrArg (_ ≫ ·)
    (VerticalPath.map_ev _ _)).trans (Category.assoc _ _ _).symm)

/-- The points and the evaluated path determine the map. -/
theorem fibreProductMap_unique (φ : Prestack.fibreProduct f g ⟶ Prestack.fibreProduct f' g')
    (h₁ : φ ≫ fst f' g' = fst f g ≫ a) (h₂ : φ ≫ snd f' g' = snd f g ≫ b)
    (h₃ : φ.hom.left ▷ Δ[1] ≫ InfinityCat.pathFibreProduct.homotopy f'.hom g'.hom =
      InfinityCat.pathFibreProduct.homotopy f.hom g.hom ≫ c.hom.left) :
    φ = fibreProductMap a b c ha hb := by
  refine hom_ext (h₁.trans (fibreProductMap_fst ha hb).symm) (h₂.trans
      (fibreProductMap_snd ha hb).symm)
    (VerticalPath.hom_ext _ ?_)
  rw [comp_whiskerRight_assoc, comp_whiskerRight_assoc]
  exact h₃.trans (fibreProductMap_homotopy ha hb).symm

/-- The identity cospan map induces the identity. -/
theorem fibreProductMap_id :
    fibreProductMap (f := f) (g := g) (f' := f) (g' := g) (𝟙 X) (𝟙 U) (𝟙 V) (by simp) (by simp) =
      𝟙 _ := by
  refine (fibreProductMap_unique _ _ _ (by simp) (by simp) ?_).symm
  change 𝟙 (Prestack.fibreProduct f g).obj.left ▷ Δ[1] ≫ _ = _ ≫ 𝟙 _
  exact ((congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _)).trans
    (Category.comp_id _).symm

/-- Maps of cospans compose. -/
theorem fibreProductMap_comp {X'' U'' V'' : Prestack k} {f'' : X'' ⟶ V''} {g'' : U'' ⟶ V''}
    {a' : X' ⟶ X''} {b' : U' ⟶ U''} {c' : V' ⟶ V''} (ha' : a' ≫ f'' = f' ≫ c')
    (hb' : b' ≫ g'' = g' ≫ c') :
    fibreProductMap a b c ha hb ≫ fibreProductMap a' b' c' ha' hb' =
      fibreProductMap (f := f) (g := g) (f' := f'') (g' := g'') (a ≫ a') (b ≫ b') (c ≫ c')
        (by rw [Category.assoc, ha', reassoc_of% ha])
          (by rw [Category.assoc, hb', reassoc_of% hb]) := by
  refine fibreProductMap_unique _ _ _ ?_ ?_ ?_
  · rw [Category.assoc, fibreProductMap_fst, reassoc_of% (fibreProductMap_fst ha hb)]
  · rw [Category.assoc, fibreProductMap_snd, reassoc_of% (fibreProductMap_snd ha hb)]
  · change ((fibreProductMap a b c ha hb).hom.left ≫
      (fibreProductMap a' b' c' ha' hb').hom.left) ▷ Δ[1] ≫ _ =
      _ ≫ c.hom.left ≫ c'.hom.left
    exact ((comp_whiskerRight_assoc _ _ _ _).trans
      ((congrArg (_ ≫ ·) (fibreProductMap_homotopy ha' hb')).trans
        (Category.assoc _ _ _).symm)).trans
        ((congrArg (· ≫ c'.hom.left) (fibreProductMap_homotopy ha hb)).trans (Category.assoc _ _ _))

/-- A change of the second factor is the case of identities on the first factor and the base. -/
theorem fibreProductMap_eq_mapRight {g₁ : U' ⟶ V} (v : U' ⟶ U) (h : v ≫ g = g₁) :
    fibreProductMap (f := f) (g := g₁) (f' := f) (g' := g) (𝟙 X) v (𝟙 V) (by simp) (by simp [h]) =
      mapRight f v h := by
  refine (fibreProductMap_unique _ _ _ ((mapRight_fst v h).trans (Category.comp_id _).symm)
    (mapRight_snd v h) ?_).symm
  exact (comp_whiskerRight_assoc _ _ _ _).symm.trans ((congrArg
    (fun m => m ▷ Δ[1] ≫ VerticalPath.ev V.obj.hom) (mapRight_path (f := f) v h)).trans
      (Category.comp_id _).symm)

/-- A change of the first factor is the case of identities on the second factor and the base. -/
theorem fibreProductMap_eq_mapLeft {f₁ : X' ⟶ V} (u : X ⟶ X') (h : u ≫ f₁ = f) :
    fibreProductMap (f := f) (g := g) (f' := f₁) (g' := g) u (𝟙 U) (𝟙 V) (by simp [h]) (by simp) =
      mapLeft u h := by
  refine (fibreProductMap_unique _ _ _ (mapLeft_fst u h)
    ((mapLeft_snd u h).trans (Category.comp_id _).symm) ?_).symm
  exact (comp_whiskerRight_assoc _ _ _ _).symm.trans ((congrArg
    (fun m => m ▷ Δ[1] ≫ VerticalPath.ev V.obj.hom) (mapLeft_path (g := g) u h)).trans
      (Category.comp_id _).symm)

/-- The map to the path replacement is the case of `f` on the first factor. -/
theorem fibreProductMap_eq_toPathReplacement :
    fibreProductMap (f := f) (g := g) (f' := 𝟙 V) (g' := g) f (𝟙 U) (𝟙 V) rfl (by simp) =
      toPathReplacement f g := by
  refine (fibreProductMap_unique _ _ _ (toPathReplacement_fst f g)
    ((toPathReplacement_snd f g).trans (Category.comp_id _).symm) ?_).symm
  exact (comp_whiskerRight_assoc _ _ _ _).symm.trans ((congrArg
    (fun m => m ▷ Δ[1] ≫ VerticalPath.ev V.obj.hom) (toPathReplacement_path f g)).trans
      (Category.comp_id _).symm)

/-- Enlarging the base from the point: a strict cone keeps its points and has constant paths. -/
theorem lift_fibreProductMap {T : Prestack k} (p : T ⟶ X) (q : T ⟶ U) (h : p ≫ f = q ≫ g) :
    fibreProduct.lift p q h ≫ fibreProductMap a b c ha hb =
      fibreProduct.lift (p ≫ a) (q ≫ b)
        (by rw [Category.assoc, Category.assoc, ha, hb, reassoc_of% h]) := by
  refine hom_ext ?_ ?_ ?_
  · rw [Category.assoc, fibreProductMap_fst, lift_fst_assoc, lift_fst]
  · rw [Category.assoc, fibreProductMap_snd, lift_snd_assoc, lift_snd]
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (pullback.lift_snd _ _ _ : (fibreProductMap a b c ha hb).hom.left ≫ path f' g' = _)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (lift_path p q h)).trans ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (lift_path _ _ _).symm)
    rw [VerticalPath.refl_map, ← Category.assoc]
    refine congrArg (· ≫ _) ?_
    exact congrArg (fun m : T ⟶ V' => m.hom.left)
      (show (p ≫ f) ≫ c = (p ≫ a) ≫ f' by rw [Category.assoc, Category.assoc, ha])

/-- The two points of a two point prestack stay apart. -/
theorem fibreProductMap_twoPoints :
    let φ := fun i : Bool => fibreProductMap (f := 𝟙 (point ℚ)) (g := 𝟙 (point ℚ))
      (f' := 𝟙 TwistedSheaf.twoPoints) (g' := 𝟙 TwistedSheaf.twoPoints)
      (TwistedSheaf.atBit i) (TwistedSheaf.atBit i) (TwistedSheaf.atBit i)
      (by simp) (by simp)
    φ true ≠ φ false := fun h => by
  have e := congrArg (fun m => fibreProduct.lift (𝟙 _) (𝟙 _) rfl ≫ m ≫ fst _ _) h
  simp only [fibreProductMap_fst, lift_fst_assoc, Category.id_comp] at e
  have := congrArg (fun m : point ℚ ⟶ TwistedSheaf.twoPoints =>
    (m.hom.left.app (op ⦋0⦌) (groundPoint ℚ).1.1).2) e
  have hv : ∀ b, ((TwistedSheaf.atBit b).hom.left.app (op ⦋0⦌) (groundPoint ℚ).1.1).2 =
      TwistedSheaf.bit b :=
    fun b => SSet.const_app_vertex (Z := (point ℚ).obj.left) (TwistedSheaf.bit b) _
  have := congrArg (fun z => (nerveEquiv z).as.down) ((hv true).symm.trans (this.trans (hv false)))
  exact Bool.noConfusion (this : true = false)

end FibreProduct

/-! ### Linear functors of sheaves -/

section LinearFunctorsOfSheaves

variable {k : Type u} [CommRing k] {X U W V : Prestack k} {f : X ⟶ V} {g : U ⟶ V} {h : W ⟶ V}

/-- The linear functors lie over sheaves on the base. -/
theorem mem_linearQC_over {F : sheafModule f ⟶ sheafModule g}
    (hF : homVertexEquiv _ _ F ∈ (linearQC f g).obj (op ⦋0⦌)) : F ≫ acting g = acting f :=
  ((LinearFunctorsSanity.vertex_mem_cocontinuousLinearFunctors_iff F).1 hF).1.1

/-- Members are linear over sheaves on the base and preserve small colimits of sheaves, so they
are not merely linear. -/
theorem preservesSmallColimits_of_mem_linearQC {F : sheafModule f ⟶ sheafModule g}
    (hF : homVertexEquiv _ _ F ∈ (linearQC f g).obj (op ⦋0⦌)) :
    ∃ hl : IsLinearFunctor (associativeMonoidal (qcProj V)) (acting f) (acting g) F,
      SSet.PreservesSmallColimits.{u} hl.underlying :=
  (LinearFunctorsSanity.vertex_mem_cocontinuousLinearFunctors_iff F).1 hF

/-- The identity is a linear functor of sheaves. -/
theorem id_mem_linearQC :
    homVertexEquiv _ _ (𝟙 (sheafModule f)) ∈ (linearQC f f).obj (op ⦋0⦌) :=
  LinearFunctorsSanity.id_mem _ _

/-- Linear functors of sheaves compose. -/
theorem comp_mem_linearQC {F : sheafModule f ⟶ sheafModule g} {G : sheafModule g ⟶ sheafModule h}
    (hF : homVertexEquiv _ _ F ∈ (linearQC f g).obj (op ⦋0⦌))
    (hG : homVertexEquiv _ _ G ∈ (linearQC g h).obj (op ⦋0⦌)) :
    homVertexEquiv _ _ (F ≫ G) ∈ (linearQC f h).obj (op ⦋0⦌) :=
  (LinearFunctorsSanity.vertex_mem_cocontinuousLinearFunctors_iff _).2
    (exists_preservesSmallColimits_comp
      ((LinearFunctorsSanity.vertex_mem_cocontinuousLinearFunctors_iff F).1 hF).1
      ((LinearFunctorsSanity.vertex_mem_cocontinuousLinearFunctors_iff F).1 hF).2
      ((LinearFunctorsSanity.vertex_mem_cocontinuousLinearFunctors_iff G).1 hG))

/-- Without points there is a module vertex over every length of tuples. -/
theorem exists_module_vertex_over (Y : Prestack k) (hY : ∀ n, IsEmpty (Y.points _⦋n⦌)) (n : ℕ) :
    ∃ m, (associativeMonoidal (qcProj Y)).app _ ((acting (𝟙 Y)).app _ m) =
      NDelta.pt fun _ => ⦋n⦌ := by
  obtain ⟨a, ha⟩ := SimplicialMonoidalPullbackSanity.exists_vertex_over Y hY
    (NDelta.pt fun _ => ⦋n⦌)
  obtain ⟨m, hm⟩ := FurtherTheory.IntegralKernel.exists_module_vertex
    (isDeltaMonoidal_qc Y).isCoCartesianFibration
    (qcMonoidalPullback_proj (𝟙 Y)) a ha
  exact ⟨m, hm ▸ ha⟩

/-- **Constants are not linear.**  On some prestack the module of sheaves has objects and no
constant map is a linear functor. -/
theorem exists_const_not_mem_linearQC :
    ∃ Y : Prestack k, Nonempty ((sheafModule (𝟙 Y)) _⦋0⦌) ∧ ∀ m, homVertexEquiv
      (sheafModule (𝟙 Y)) _ (SSet.const m) ∉ (linearQC (𝟙 Y) (𝟙 Y)).obj (op ⦋0⦌) := by
  obtain ⟨Y, hY⟩ := SimplicialQCohSanity.exists_empty (k := k)
  obtain ⟨m₀, h₀⟩ := exists_module_vertex_over Y hY 0
  obtain ⟨m₁, h₁⟩ := exists_module_vertex_over Y hY 1
  refine ⟨Y, ⟨m₀⟩, fun m hm => ?_⟩
  have h := mem_linearQC_over hm
  rw [const_comp] at h
  have e₀ := congrArg (fun φ => φ.app (op ⦋0⦌) m₀) h
  have e₁ := congrArg (fun φ => φ.app (op ⦋0⦌) m₁) h
  have e := congrArg ((associativeMonoidal (qcProj Y)).app _)
    (e₀.symm.trans ((SSet.const_app_vertex _ _).trans ((SSet.const_app_vertex _ _).symm.trans e₁)))
  rw [h₀, h₁] at e
  have h01 := InfinityCat.NDeltaSanity.pt_injective e
  exact absurd (congrArg SimplexCategory.len (congrFun h01 0)) (by simp)

end LinearFunctorsOfSheaves

/-! ### Kernels -/

section Kernels

variable {k : Type u} [CommRing k] {X W W' W'' : Prestack k}

/-- Pullback of kernels is the restriction of monoidal pullback. -/
theorem kernelPullback_ι (d : W ⟶ W') :
    kernelPullback d ≫ (deltaUnderlying 1 (associativeMonoidal (qcProj W))).ι =
      (deltaUnderlying 1 (associativeMonoidal (qcProj W'))).ι ≫ qcMonoidalPullback d :=
  Subcomplex.lift_ι _ (range_le_fibre _ _ _
    (by rw [Category.assoc, qcMonoidalPullback_proj, fibre_ι_comp]))

/-- On sheaves it is their pullback. -/
theorem kernelPullback_qcPullback (d : W ⟶ W') :
    kernelPullback d ≫ (deltaUnderlying 1 (associativeMonoidal (qcProj W))).ι ≫
        pullback.fst (qcProj W) _ =
      (deltaUnderlying 1 (associativeMonoidal (qcProj W'))).ι ≫ pullback.fst (qcProj W') _ ≫
        qcPullback d := by
  rw [reassoc_of% kernelPullback_ι d, SimplicialMonoidalPullbackSanity.qcMonoidalPullback_fst]

/-- The value of a sheaf at a simplicial point: a module over the algebra of the point. -/
noncomputable abbrev valueAt (K : (sheaves W) _⦋0⦌)
    (x : (simplicialPointsOf W : SSet.{u + 1}) _⦋0⦌) : (simplicialModuleFamily k) _⦋0⦌ :=
  ((homVertexEquiv _ _).symm ((pullback.fst (qcProj W) _).app _ K.1).1.1).app _ x

/-- **Pullback is base change.**  For a map from a point `y` of `W'` to the image of a point `x` of
`W`, the value of the pullback of `K` at `x` is the base change of the value of `K` at `y` along the
map of algebras. -/
theorem kernelPullback_baseChange (d : W ⟶ W') (K : (sheaves W') _⦋0⦌)
    (x : (simplicialPointsOf W : SSet.{u + 1}) _⦋0⦌)
    {y : (simplicialPointsOf W' : SSet.{u + 1}) _⦋0⦌}
    (a : SSet.Edge y ((simplicialPointsMap d).app _ x)) :
    ∃ e : SSet.Edge (valueAt K y) (valueAt ((kernelPullback d).app _ K) x),
      IsCoCartesianEdge (simplicialModuleFamilyProj k) e.edge ∧
        (simplicialModuleFamilyProj k ≫ CartesianMonoidalCategory.fst _ _).app _ e.edge =
          (simplicialPointsOf.algebra W').app _ a.edge := by
  have h : (pullback.fst (qcProj W) _).app _ ((kernelPullback d).app _ K).1 =
      (qcPullback d).app _ ((pullback.fst (qcProj W') _).app _ K.1) :=
    congrArg (fun φ => φ.app (op ⦋0⦌) K) (kernelPullback_qcPullback d)
  obtain ⟨e, he⟩ := SimplicialQCohSanity.qcPullback_baseChange d _ x a
  exact ⟨e.ofEq rfl (congrArg (fun t : (QCTensor W : SSet.{u + 1}) _⦋0⦌ =>
    ((homVertexEquiv _ _).symm t.1.1).app _ x) h.symm), he⟩

/-- Pullback along the identity is the identity. -/
theorem kernelPullback_id : kernelPullback (𝟙 W) = 𝟙 _ := by
  rw [← cancel_mono (deltaUnderlying 1 (associativeMonoidal (qcProj W))).ι, kernelPullback_ι,
    SimplicialMonoidalPullbackSanity.qcMonoidalPullback_id, Category.comp_id, Category.id_comp]

/-- Pullback is contravariant. -/
theorem kernelPullback_comp (d : W ⟶ W') (d' : W' ⟶ W'') :
    kernelPullback (d ≫ d') = kernelPullback d' ≫ kernelPullback d := by
  rw [← cancel_mono (deltaUnderlying 1 (associativeMonoidal (qcProj W))).ι, kernelPullback_ι,
    Category.assoc, kernelPullback_ι, reassoc_of% kernelPullback_ι d',
    SimplicialMonoidalPullbackSanity.qcMonoidalPullback_comp]

/-- Pullback to a prestack without points forgets the kernel. -/
theorem kernelPullback_eq_of_isEmpty (d : W ⟶ W') (hW : ∀ n, IsEmpty (W.points _⦋n⦌))
    (a b : (sheaves W') _⦋0⦌) : (kernelPullback d).app _ a = (kernelPullback d).app _ b := by
  have := isIso_qcProj_of_isEmpty W hW
  have : IsIso (associativeMonoidal (qcProj W)) := inferInstanceAs (IsIso (pullback.snd _ _))
  refine Subtype.ext ((Equiv.ofBijective _ ((isIso_iff_bijective _).1
    (inferInstance : IsIso ((associativeMonoidal (qcProj W)).app (op ⦋0⦌))))).injective ?_)
  exact ((vertex_mem_fibre_iff _ _ _).1 ((kernelPullback d).app _ a).2).trans
    ((vertex_mem_fibre_iff _ _ _).1 ((kernelPullback d).app _ b).2).symm

/-- Each sheaf is the sheaf of a kernel. -/
theorem exists_kernel_over (S : (QC W : SSet.{u + 1}) _⦋0⦌) :
    ∃ a : (sheaves W) _⦋0⦌, (pullback.fst (qcProj W) (NDelta.cut.{u + 1} 1)).app _ a.1 = S.1 := by
  obtain ⟨a, ha₁, ha₂⟩ := exists_app_of_isPullback (IsPullback.of_hasPullback (qcProj W)
    (NDelta.cut.{u + 1} 1)) (Δ := op ⦋0⦌) S.1 (NDelta.corolla 1)
    (((vertex_mem_fibre_iff _ _ _).1 S.2).trans (NDelta.cut_corolla 1).symm)
  exact ⟨⟨a, (vertex_mem_fibre_iff _ _ _).2 ha₂⟩, ha₁⟩

/-- **Pullback separates kernels.**  Pulled back to a prestack with a point over a nonzero ring, the
structure sheaf and the zero sheaf stay apart. -/
theorem kernelPullback_separates (d : W ⟶ W') (A : CommAlgCat.{u} k) [Nontrivial A]
    (y : (simplicialPointsOf W : SSet.{u + 1}) _⦋0⦌)
    (hy : (simplicialPointsOf.algebra W).app _ y =
      nerveEquiv.symm ((CategoryTheory.Functor.const SimplexCategoryᵒᵖ).obj A)) :
    ∃ a b : (sheaves W') _⦋0⦌, (kernelPullback d).app _ a ≠ (kernelPullback d).app _ b := by
  obtain ⟨a, ha⟩ := exists_kernel_over (SimplicialModuleTuple.freeSheaf PUnit.{u + 1} W')
  obtain ⟨b, hb⟩ := exists_kernel_over (SimplicialModuleTuple.freeSheaf PEmpty.{u + 1} W')
  refine ⟨a, b, fun h => SimplicialModuleTuple.not_isUnitVertex_zeroSheaf y hy rfl ?_⟩
  have key : ∀ c, (pullback.fst (qcProj W) (NDelta.cut.{u + 1} 1)).app _
        ((kernelPullback d).app _ c).1 =
      (qcPullback d).app _ ((pullback.fst (qcProj W') _).app _ c.1) :=
    fun c => congrArg (fun φ => φ.app (op ⦋0⦌) c) (kernelPullback_qcPullback d)
  rw [← FurtherTheory.IntegralKernel.qcPullback_freeSheaf PEmpty.{u + 1} d, ← hb, ← key, ← h, key,
    ha, FurtherTheory.IntegralKernel.qcPullback_freeSheaf]
  exact SimplicialModuleTuple.isUnitVertex_freeSheaves W

/-- **Pullback knows the map.**  On two points there is a kernel that pulls back to a unit at one
point and to no unit at the other. -/
theorem exists_kernelPullback_twoPoints [Nontrivial k] :
    ∃ a : (sheaves (twoPoints k)) _⦋0⦌,
      IsUnitVertex (qcProj (point k)) ((pullback.fst (qcProj (point k)) _).app _
          ((kernelPullback (atPoint k true)).app _ a).1) ∧
        ¬ IsUnitVertex (qcProj (point k)) ((pullback.fst (qcProj (point k)) _).app _
          ((kernelPullback (atPoint k false)).app _ a).1) :=
  FurtherTheory.IntegralKernel.exists_twisted_kernel k

/-- Pullback of kernels preserves small colimits. -/
theorem preservesSmallColimits_kernelPullback (d : W ⟶ W') :
    SSet.PreservesSmallColimits.{u} (kernelPullback d) :=
  FurtherTheory.SimplicialModules.preservesSmallColimits_kernelPullback d

end Kernels

/-! ### Pushforward of kernels -/

section Pushforward

variable {k : Type u} [CommRing k] {W W' W'' : Prestack k}

/-- The sheaves on `W` are compactly generated, and the compact ones are the dualisable ones, as on a
perfect stack. -/
abbrev HasPerfectGenerators (W : Prestack k) : Prop :=
  InfinityCat.IsCompactlyGenerated.{u} (QC W : SSet.{u + 1}) ∧
    ∀ x, SSet.IsCardinalCompact.{u} Cardinal.aleph0 x ↔ IsDualisable (qcProj W) x

/-- **Direct images.**  Along a map of prestacks whose sheaves are generated like those on perfect
stacks there is a pushforward, and it preserves small colimits. -/
theorem exists_isPushforward (hW : HasPerfectGenerators W) (hW' : HasPerfectGenerators W')
    (d : W ⟶ W') : ∃ G, IsPushforward d G ∧ SSet.PreservesSmallColimits.{u} G :=
  FurtherTheory.SimplicialModules.exists_isPushforward hW hW' d

/-- The identity is pushforward along the identity. -/
theorem isPushforward_id : IsPushforward (𝟙 W) (𝟙 _) := by
  refine ⟨quasicategory_qc W, quasicategory_qc W, ?_⟩
  rw [kernelPullback_id]
  exact ⟨AdjunctionSanity.refl _⟩

/-- Pushforwards compose. -/
theorem isPushforward_comp {d : W ⟶ W'} {e : W' ⟶ W''} {G H} (hG : IsPushforward d G)
    (hH : IsPushforward e H) : IsPushforward (d ≫ e) (G ≫ H) := by
  obtain ⟨h, h', ⟨adj⟩⟩ := hG
  obtain ⟨h₁, h'', ⟨adj'⟩⟩ := hH
  refine ⟨h, h'', ?_⟩
  rw [kernelPullback_comp]
  exact AdjunctionSanity.nonempty_adjunction_comp adj' adj

/-- Along an isomorphism, pullback along the inverse is pushforward. -/
theorem isPushforward_kernelPullback_inv (e : W ≅ W') :
    IsPushforward e.hom (kernelPullback e.inv) :=
  ⟨quasicategory_qc W, quasicategory_qc W', ⟨AdjunctionSanity.ofIso
    (C := ⟨_, quasicategory_qc W'⟩) (D := ⟨_, quasicategory_qc W⟩)
    { hom := ObjectProperty.homMk (kernelPullback e.hom)
      inv := ObjectProperty.homMk (kernelPullback e.inv)
      hom_inv_id := ObjectProperty.hom_ext _ ((kernelPullback_comp _ _).symm.trans
        ((congrArg kernelPullback e.inv_hom_id).trans kernelPullback_id))
      inv_hom_id := ObjectProperty.hom_ext _ ((kernelPullback_comp _ _).symm.trans
        ((congrArg kernelPullback e.hom_inv_id).trans kernelPullback_id)) }⟩⟩

/-- Pushforward is unique up to natural equivalence. -/
theorem areNaturallyEquivalent_of_isPushforward {d : W ⟶ W'} {G G'} (hG : IsPushforward d G)
    (hG' : IsPushforward d G') : AreNaturallyEquivalent G G' := by
  obtain ⟨h, h', ⟨adj⟩⟩ := hG
  obtain ⟨h₁, h'', ⟨adj'⟩⟩ := hG'
  exact adj.areNaturallyEquivalent_right adj' (areNaturallyEquivalent_refl _)

/-- Pushforward is adjoint to pullback on the right: its value at a sheaf `y` is the value at `y`
of a right adjoint of pullback, with a counit edge into `y`. -/
theorem exists_counit_of_isPushforward {d : W ⟶ W'} {G} (hG : IsPushforward d G)
    (y : (sheaves W) _⦋0⦌) :
    IsRightAdjointValueAt (kernelPullback d) y (G.app _ y) ∧
      ∃ e, (associativeMonoidalTotal (qcProj W)).δ 0 e = y.1 ∧ IsRightAdjointValue
        (qcMonoidalPullback d) (qcMonoidalPullback_proj _) (G.app _ y).1 e := by
  obtain ⟨h, h', ⟨adj⟩⟩ := hG
  have : IsRightAdjointValueAt (kernelPullback d) y (G.app _ y) := by
    have := quasicategory_overObjects (kernelPullback d) y
    refine ⟨adj.counitObject y,
      (isStronglyFinal_iff_isHomTerminal _).1 (adj.isStronglyFinal_counitObject y), ?_⟩
    exact (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (overObjects.mk_base _ _ _ _)).trans
        (by rw [← SSet.yonedaEquiv_symm_zero, Equiv.apply_symm_apply]; rfl))
  exact ⟨this, (IntegralTransformSanity.isRightAdjointValueAt_iff _ _).1 this⟩

/-- **Pushforward is not an inverse of pullback.**  Along `Spec R ⟶ Spec k` it exists, and is no
equivalence if a nonzero scalar vanishes in `R`. -/
theorem exists_isPushforward_spec {R : CommAlgCat.{u} k}
    (hR : ¬ Function.Injective (algebraMap k R)) :
    ∃ G, IsPushforward (toPoint (specOf ((CategoryTheory.Functor.const _).obj R))) G ∧
      ¬ InfinityCat.IsEquivalence G :=
  FurtherTheory.QCAffine.exists_isPushforward_spec hR

/-- No constant functor of sheaves on the point is pushforward along the identity. -/
theorem not_isPushforward_const [Nontrivial k] (K : (sheaves (point k)) _⦋0⦌) :
    ¬ IsPushforward (𝟙 (point k)) (SSet.const K) := fun h =>
  FurtherTheory.IntegralKernel.not_areNaturallyEquivalent_id_const K
    (areNaturallyEquivalent_of_isPushforward isPushforward_id h)

end Pushforward

/-! ### Transforms -/

section Transforms

variable {k : Type u} [CommRing k] {X U V : Prestack k} {f : X ⟶ V} {g : U ⟶ V}

/-- **The formula.**  A transform sends `K` to the functor `F ↦ R (p^* F ⊗ K)`, naturally in `F` and
`K`, where `p` is the projection to `X`, the tensor product of sheaves on the fibre product is `T`,
and `R` is pushforward along the projection to the path replacement of `g`. -/
theorem areNaturallyEquivalent_of_isKernelTransform
    {Φ : sheaves (Prestack.fibreProduct f g) ⟶
      (linearQC f (pathReplacement.proj g) : SSet.{u + 1})}
    {T : sheaves (Prestack.fibreProduct f g) ⊗ sheaves (Prestack.fibreProduct f g) ⟶
      sheaves (Prestack.fibreProduct f g)}
    {R : sheaves (Prestack.fibreProduct f g) ⟶ sheaves (pathReplacement g)}
    (hΦ : IsKernelTransform f g Φ)
    (hT : IsMonoidalProduct (associativeMonoidal (qcProj (Prestack.fibreProduct f g))) T)
    (hR : IsPushforward (toPathReplacement f g) R) :
    AreNaturallyEquivalent (values f Φ)
      ((sheaf f ≫ kernelPullback (fst f g)) ▷ sheaves (Prestack.fibreProduct f g) ≫ T ≫ R) := by
  obtain ⟨_, _, ⟨adj⟩⟩ := hR
  exact areNaturallyEquivalent_formula hΦ hT (marked_ι _) (marked_ι _) adj

/-- **Uniqueness and invariance.**  Given one transform, the others are the families of linear
functors that are naturally equivalent to it. -/
theorem isKernelTransform_iff_areNaturallyEquivalent
    {Φ Φ' : sheaves (Prestack.fibreProduct f g) ⟶
      (linearQC f (pathReplacement.proj g) : SSet.{u + 1})}
    (hΦ : IsKernelTransform f g Φ) : IsKernelTransform f g Φ' ↔ AreNaturallyEquivalent Φ' Φ :=
  isIntegralTransform_iff_areNaturallyEquivalent (isDeltaMonoidal_qc V)
    (isDeltaMonoidal_qc X).isCoCartesianFibration (isDeltaMonoidal_qc _) (isDeltaMonoidal_qc _) hΦ

/-- The map `c` follows linear functors by an equivalence `S`, linear over sheaves on `V`, from
sheaves on the path replacement of `g : U ⟶ V` to sheaves on `U` that restriction to constant paths
induces. -/
def IsConstantPathMap (f : X ⟶ V) (g : U ⟶ V)
    (c : (linearQC f (pathReplacement.proj g) : SSet.{u + 1}) ⟶ linearQC f g) : Prop :=
  ∃ S : sheafModule (pathReplacement.proj g) ⟶ sheafModule g,
    IsInducedModuleMap _ _ _ _ (qcMonoidalPullback (pathReplacement.incl g)) S ∧
      InfinityCat.IsEquivalence S ∧ c ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫ (ihom _).map S

/-- **The path replacement changes nothing.**  Restriction to constant paths identifies linear
functors to sheaves on the path replacement of `g : U ⟶ V` with those to sheaves on `U`. -/
theorem exists_isConstantPathMap (f : X ⟶ V) (g : U ⟶ V) :
    ∃ c, IsConstantPathMap f g c ∧ InfinityCat.IsEquivalence c :=
  have ⟨S, c, hS, hSe, hc, hcS⟩ := FurtherNotions.KernelTransform.exists_isEquivalence_linearQC f g
  ⟨c, ⟨S, hS, hSe, hcS⟩, hc⟩

/-- **The formula on the second factor.**  Seen on `U`, a transform sends `K` to the functor
`F ↦ R (p^* F ⊗ K)`, naturally in both, where `p` is the projection of the fibre product to `X` and
`R` is pushforward along the one to `U`. -/
theorem areNaturallyEquivalent_of_isConstantPathMap
    {Φ : sheaves (Prestack.fibreProduct f g) ⟶
      (linearQC f (pathReplacement.proj g) : SSet.{u + 1})}
    {c : (linearQC f (pathReplacement.proj g) : SSet.{u + 1}) ⟶ linearQC f g}
    {T : sheaves (Prestack.fibreProduct f g) ⊗ sheaves (Prestack.fibreProduct f g) ⟶
      sheaves (Prestack.fibreProduct f g)}
    {R : sheaves (Prestack.fibreProduct f g) ⟶ sheaves U}
    (hΦ : IsKernelTransform f g Φ) (hc : IsConstantPathMap f g c)
    (hT : IsMonoidalProduct (associativeMonoidal (qcProj (Prestack.fibreProduct f g))) T)
    (hR : IsPushforward (snd f g) R) :
    AreNaturallyEquivalent (values f (Φ ≫ c))
      ((sheaf f ≫ kernelPullback (fst f g)) ▷ sheaves (Prestack.fibreProduct f g) ≫ T ≫ R) :=
  have ⟨_, hS, _, hcS⟩ := hc
  FurtherNotions.KernelTransform.areNaturallyEquivalent_of_induced hS hΦ
    ((Category.assoc _ _ _).trans (congrArg (Φ ≫ ·) hcS)) hT hR

/-- **Tensoring with a kernel.**  If the first factor is the base, the fibre product is the second
factor and direct image is along an identity.  There the transform exists for every `g : U ⟶ V` and
is `F ↦ g^* F ⊗ K`. -/
theorem exists_isKernelTransform (g : U ⟶ V) :
    ∃ Φ, IsKernelTransform (𝟙 V) g Φ ∧ ∀ T : sheaves (pathReplacement g) ⊗
        sheaves (pathReplacement g) ⟶ sheaves (pathReplacement g),
      IsMonoidalProduct (associativeMonoidal (qcProj (pathReplacement g))) T →
        AreNaturallyEquivalent (values (𝟙 V) Φ) ((sheaf (𝟙 V) ≫
          kernelPullback (pathReplacement.proj g)) ▷ sheaves (pathReplacement g) ≫ T) := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have hg : toPathReplacement (𝟙 V) g = 𝟙 _ :=
    fibreProductMap_eq_toPathReplacement.symm.trans fibreProductMap_id
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, IsKernelTransform (𝟙 V) g Φ := exists_isIntegralTransform_id
    (isDeltaMonoidal_qc V) (isDeltaMonoidal_qc V) (isDeltaMonoidal_qc _)
    (isMonoidalFunctor_qcMonoidalPullback hq (𝟙 V))
    (isMonoidalFunctor_qcMonoidalPullback hq (pathReplacement.proj g))
    (by rw [SimplicialMonoidalPullbackSanity.qcMonoidalPullback_id, Category.id_comp])
    ((congrArg qcMonoidalPullback hg).trans
      (SimplicialMonoidalPullbackSanity.qcMonoidalPullback_id _))
    (qcMonoidalPullback_proj _) fun P hP K =>
      PresentableObj.preservesSmallColimits_comp (preservesSmallColimits_kernelPullback _)
        ((preservesColimitsInEachVariable_associativeMonoidal_qc _ hP).1 K)
  exact ⟨Φ, hΦ, fun T hT =>
    areNaturallyEquivalent_of_isKernelTransform hΦ hT (R := 𝟙 _) (hg ▸ isPushforward_id)⟩

/-- Into the point there is one map. -/
theorem eq_of_toPoint {Z : Prestack k} (a b : Z ⟶ point k) : a = b :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    (((Category.comp_id _).symm.trans (Over.w a.hom)).trans
      ((Category.comp_id _).symm.trans (Over.w b.hom)).symm))

/-- Over the point the path replacement of the identity changes no fibre product. -/
theorem isIso_fst_point {X : Prestack k} (f : X ⟶ point k) :
    IsIso (fibreProduct.fst f (𝟙 (point k))) := by
  refine ⟨fibreProduct.lift (𝟙 X) f (by simp), ?_, fibreProduct.lift_fst _ _ _⟩
  refine fibreProduct.hom_ext ?_ (eq_of_toPoint _ _) (VerticalPath.hom_ext _ ?_)
  · rw [Category.assoc, fibreProduct.lift_fst, Category.comp_id, Category.id_comp]
  · refine (Category.comp_id _).symm.trans (Eq.trans ?_ (Category.comp_id _))
    change (_ ▷ Δ[1] ≫ VerticalPath.ev (point k).obj.hom) ≫ (point k).obj.hom =
      (_ ▷ Δ[1] ≫ VerticalPath.ev (point k).obj.hom) ≫ (point k).obj.hom
    rw [Category.assoc, Category.assoc, VerticalPath.ev_comp]
    simp only [CartesianMonoidalCategory.whiskerRight_fst_assoc]
    refine congrArg (CartesianMonoidalCategory.fst _ _ ≫ ·) ?_
    have hpath : fibreProduct.path f (𝟙 (point k)) ≫ VerticalPath.proj (point k).obj.hom =
        (Prestack.fibreProduct f (𝟙 (point k))).obj.hom := by
      have hc := (pullback.condition (f := InfinityCat.imagesOfPair f.hom
          (InducedCategory.Hom.hom (𝟙 (point k))))
        (g := VerticalPath.ends (point k).obj.hom)).symm =≫ (pullback.fst _ _ ≫ (point k).obj.hom)
      simp only [Category.assoc, VerticalPath.ends_fst_assoc, VerticalPath.source_comp,
        InfinityCat.imagesOfPair, pullback.lift_fst_assoc, Over.w] at hc
      exact hc
    rw [Category.assoc, Category.assoc, hpath]
    exact (Over.w _).trans (Over.w _).symm

/-- Pullback along an isomorphism keeps tensor products. -/
theorem isMonoidalProduct_of_iso {W W' : Prestack k} (e : W ≅ W') {T : sheaves W' ⊗ sheaves W' ⟶ _}
    (hT : IsMonoidalProduct (associativeMonoidal (qcProj W')) T) :
    IsMonoidalProduct (associativeMonoidal (qcProj W))
      ((kernelPullback e.inv ⊗ₘ kernelPullback e.inv) ≫ T ≫ kernelPullback e.hom) := by
  let i : associativeMonoidalTotal (qcProj W') ≅ associativeMonoidalTotal (qcProj W) :=
    { hom := qcMonoidalPullback e.hom
      inv := qcMonoidalPullback e.inv
      hom_inv_id := by
        rw [← qcMonoidalPullback_comp, e.inv_hom_id,
          SimplicialMonoidalPullbackSanity.qcMonoidalPullback_id]
      inv_hom_id := by
        rw [← qcMonoidalPullback_comp, e.hom_inv_id,
          SimplicialMonoidalPullbackSanity.qcMonoidalPullback_id] }
  have h := hT.of_iso_over i (qcMonoidalPullback_proj e.hom)
  have h₁ : (fibreIsoOfIsoOver i (qcMonoidalPullback_proj e.hom) (NDelta.corolla 1)).hom =
      kernelPullback e.inv := rfl
  have h₂ : (fibreIsoOfIsoOver i (qcMonoidalPullback_proj e.hom) (NDelta.corolla 1)).inv =
      kernelPullback e.hom := Iso.inv_ext (by
    rw [h₁, ← kernelPullback_comp, e.hom_inv_id, kernelPullback_id])
  rwa [h₁, h₂] at h

/-- Generation of the sheaves by dualisable ones is invariant under isomorphisms. -/
theorem hasPerfectGenerators_of_isIso {W W' : Prestack k} (e : W ⟶ W') [IsIso e]
    (h : HasPerfectGenerators W') : HasPerfectGenerators W := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have : IsIso (qcPullback e) := ⟨qcPullback (inv e),
    by rw [← qcPullback_comp, IsIso.inv_hom_id, SimplicialQCohSanity.qcPullback_id],
    by rw [← qcPullback_comp, IsIso.hom_inv_id, SimplicialQCohSanity.qcPullback_id]⟩
  have := (isSymmetricMonoidal_qcProj hq W).isCoCartesianFibration.1
  have := (isSymmetricMonoidal_qcProj hq W').isCoCartesianFibration.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have := quasicategory_of_innerFibration (qcProj W)
  have := quasicategory_of_innerFibration (qcProj W')
  exact (DerivedGeometry.FurtherTheory.compactlyGenerated_iff_of_isEquivalence
    (C := qcMonoidal hq W') (D := qcMonoidal hq W) (isEquivalence_of_isIso (qcPullback e))
    (qcPullback_proj e)).1 h

/-- For a prestack `X` over the point, the values of a family of functors at the kernels on `X`. -/
noncomputable abbrev valuesOn
    (Φ : sheaves (Prestack.fibreProduct (toPoint X) (𝟙 (point k))) ⟶
      (linearQC (toPoint X) (pathReplacement.proj (𝟙 (point k))) : SSet.{u + 1})) :
    (tensoredUnderlying (associativeMonoidal (qcProj (point k))) (acting (toPoint X)) :
      SSet.{u + 1}) ⊗ sheaves X ⟶ sheaves (point k) :=
  _ ◁ kernelPullback (fst _ _) ≫ values _ Φ ≫ kernelPullback (pathReplacement.incl (𝟙 (point k)))

/-- **Global sections.**  If `X` is a perfect stack, or its sheaves are generated like those on one,
then the transform from `X` to the point exists.  A kernel `K` on `X` acts by `F ↦ Γ(X, F ⊗ K)`. -/
theorem exists_isKernelTransform_toPoint (hX : HasPerfectGenerators X) :
    ∃ Φ, IsKernelTransform (toPoint X) (𝟙 (point k)) Φ ∧ ∀ (T : sheaves X ⊗ sheaves X ⟶ sheaves X)
      (Γ : sheaves X ⟶ sheaves (point k)), IsMonoidalProduct (associativeMonoidal (qcProj X)) T →
        IsPushforward (toPoint X) Γ →
          AreNaturallyEquivalent (valuesOn Φ) (sheaf (toPoint X) ▷ sheaves X ≫ T ≫ Γ) := by
  have := isIso_fst_point (toPoint X)
  have : IsIso (pathReplacement.proj (𝟙 (point k))) := isIso_fst_point (𝟙 (point k))
  have hk := FurtherTheory.compactlyGenerated_qc_point k
  obtain ⟨Φ, hΦ⟩ := FurtherTheory.SimplicialModules.exists_isKernelTransform _ _ hk
    (hasPerfectGenerators_of_isIso (pathReplacement.proj (𝟙 (point k))) hk)
    (hasPerfectGenerators_of_isIso (fst (toPoint X) (𝟙 (point k))) hX)
  refine ⟨Φ, hΦ, fun T Γ hT hΓ => ?_⟩
  let p := asIso (fst (toPoint X) (𝟙 (point k)))
  let r := asIso (pathReplacement.proj (𝟙 (point k)))
  have hp : kernelPullback p.hom ≫ kernelPullback p.inv = 𝟙 _ := by
    rw [← kernelPullback_comp, p.inv_hom_id, kernelPullback_id]
  have hr : kernelPullback r.hom ≫ kernelPullback (pathReplacement.incl (𝟙 (point k))) = 𝟙 _ := by
    rw [← kernelPullback_comp, ← kernelPullback_id]
    exact congrArg kernelPullback (eq_of_toPoint _ _)
  have hR : IsPushforward (toPathReplacement (toPoint X) (𝟙 (point k)))
      (kernelPullback p.inv ≫ Γ ≫ kernelPullback r.hom) := by
    have h := isPushforward_comp (isPushforward_kernelPullback_inv p)
      (isPushforward_comp hΓ (isPushforward_kernelPullback_inv r.symm))
    have e : p.hom ≫ toPoint X ≫ r.symm.hom = toPathReplacement (toPoint X) (𝟙 (point k)) :=
      (cancel_mono r.hom).1 (eq_of_toPoint _ _)
    exact e ▸ h
  have h := ((areNaturallyEquivalent_of_isKernelTransform hΦ (isMonoidalProduct_of_iso p hT)
    hR).comp_left (_ ◁ kernelPullback p.hom)).comp_right
      (kernelPullback (pathReplacement.incl (𝟙 (point k))))
  have e : _ ◁ kernelPullback p.hom ≫ (sheaf (toPoint X) ≫ kernelPullback p.hom) ▷ _ ≫
      (kernelPullback p.inv ⊗ₘ kernelPullback p.inv) = sheaf (toPoint X) ▷ sheaves X := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [hp]
  simp only [Category.assoc, reassoc_of% hp, hr, Category.comp_id] at h
  rw [← e]
  simp only [Category.assoc]
  exact h

/-- So the transform exists from every affine derived scheme to the point. -/
theorem exists_isKernelTransform_spec (B : SimplicialObject (CommAlgCat.{u} k)) :
    ∃ Φ, IsKernelTransform (toPoint (specOf B)) (𝟙 (point k)) Φ :=
  have ⟨Φ, hΦ, _⟩ := exists_isKernelTransform_toPoint (X := specOf B)
    (FurtherTheory.QCAffine.compactlyGenerated_qc
      (FurtherTheory.QCAffine.isEquivalence_qcEvaluation_spec B))
  ⟨Φ, hΦ⟩

/-- The family constant at the identity forgets the kernel. -/
theorem values_const_id {K : SSet.{u + 1}} :
    values f (SSet.const (X := K) ⟨_, id_mem_linearQC (f := f)⟩) =
      CartesianMonoidalCategory.fst _ _ ≫ sheaf f := by
  refine congrArg (· ≫ sheaf f) ((cancel_mono (tensoredUnderlying _ (acting f)).ι).1 ?_)
  exact (underlyingFunctor_ι _).trans ((congrArg (_ ≫ ·)
    (IntegralTransformSanity.uncurry_const_vertex _ id_mem_linearQC)).trans (by simp))

/-- If products with an object do not depend on it, then all objects are equivalent. -/
theorem exists_areNaturallyEquivalent_const {E M : SSet.{u}} {q : E ⟶ NDelta.{u} 1} {T}
    (hT : IsMonoidalProduct q T) {W : M ⟶ (deltaUnderlying 1 q : SSet.{u})}
    (hW : InfinityCat.IsEquivalence W)
    (h : AreNaturallyEquivalent (CartesianMonoidalCategory.fst _ _ ≫ W) (W ▷ _ ≫ T)) :
    ∃ x, AreNaturallyEquivalent (SSet.const x) (𝟙 (deltaUnderlying 1 q : SSet.{u})) := by
  obtain ⟨_, _, s, -, hs⟩ := hW
  obtain ⟨u, hu⟩ : ∃ u, IsMonoidalUnit q u :=
    ⟨_, (FurtherTheory.UnitValue.exists_unit hT.1).choose_spec⟩
  obtain ⟨i, hi⟩ := hs.symm.exists_edge u
  have h' := h.comp_left (CartesianMonoidalCategory.lift (SSet.const (s.app _ u)) (𝟙 _))
  rw [CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_whiskerRight_assoc,
    const_comp] at h'
  exact ⟨_, h'.trans (FoundationalLemmas.MonoidalTensor.areNaturallyEquivalent_unit_left hT
    (FoundationalLemmas.MonoidalTensor.isMonoidalUnit_of_isInvertibleEdge hu hi))⟩

/-- **Not every family is a transform.**  On the point the family that sends every kernel to the
identity is none: by the formula all kernels would be equivalent. -/
theorem not_isKernelTransform_const_id [Nontrivial k] :
    ¬ IsKernelTransform (pathReplacement.proj (𝟙 (point k))) (𝟙 (point k))
      (SSet.const ⟨_, id_mem_linearQC⟩) := fun h => by
  have hf : IsIso (pathReplacement.proj (𝟙 (point k))) := isIso_fst_point _
  have hp : IsIso (fibreProduct.fst (pathReplacement.proj (𝟙 (point k))) (𝟙 (point k))) :=
    isIso_fst_point _
  let e := asIso (fibreProduct.fst (pathReplacement.proj (𝟙 (point k))) (𝟙 (point k)))
  have he : kernelPullback e.inv ≫ kernelPullback e.hom = 𝟙 _ := by
    rw [← kernelPullback_comp, e.hom_inv_id, kernelPullback_id]
  have hi : IsIso (kernelPullback e.hom) :=
    ⟨_, by rw [← kernelPullback_comp, e.inv_hom_id, kernelPullback_id], he⟩
  have hd : fibreProduct.toPathReplacement _ _ = e.hom :=
    (cancel_mono (pathReplacement.proj (𝟙 (point k)))).1 (eq_of_toPoint _ _)
  have := quasicategory_qc (k := k)
  obtain ⟨T, hT⟩ := (isDeltaMonoidal_qc (Prestack.fibreProduct
    (pathReplacement.proj (𝟙 (point k))) (𝟙 (point k)))).exists_isMonoidalProduct
  have N := (areNaturallyEquivalent_of_isKernelTransform h hT (R := kernelPullback e.inv)
    (hd ▸ isPushforward_kernelPullback_inv e)).comp_right (kernelPullback e.hom)
  erw [values_const_id] at N
  simp only [Category.assoc, he, Category.comp_id] at N
  obtain ⟨x, hx⟩ := exists_areNaturallyEquivalent_const hT
    ((isEquivalence_fibreSource_zero (isDeltaMonoidal_qc _)
      (isDeltaMonoidal_qc _)
      (qcMonoidalPullback_proj (pathReplacement.proj (𝟙 (point k))))).comp
        (isEquivalence_of_isIso (kernelPullback e.hom))) N
  let r := asIso (e.hom ≫ pathReplacement.proj (𝟙 (point k)))
  have h := (hx.symm.comp_left (kernelPullback r.hom)).comp_right (kernelPullback r.inv)
  simp only [Category.assoc, const_comp, comp_const, Category.id_comp] at h
  rw [← kernelPullback_comp, r.inv_hom_id, kernelPullback_id] at h
  exact FurtherTheory.IntegralKernel.not_areNaturallyEquivalent_id_const _ h

end Transforms

/-! ### Restriction of the action -/

section Restriction

variable {k : Type u} [CommRing k] {X U V V' : Prestack k} (f : X ⟶ V) (w : V ⟶ V')

/-- The acting families are pulled back along `w`. -/
theorem qcRestriction_toAlgebra :
    qcRestriction f w ≫ acting f = acting (f ≫ w) ≫ qcMonoidalPullback w :=
  pullback.lift_fst _ _ _

/-- The edge that gives an object is kept. -/
theorem qcRestriction_arrow :
    qcRestriction f w ≫ markedEdge f = markedEdge (f ≫ w) :=
  (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) ((pullback.lift_snd _ _ _).trans (Category.comp_id _)))

/-- The restricted module is the base change of the module along pullback by `w`. -/
theorem isPullback_qcRestriction :
    IsPullback (qcRestriction f w) (acting (f ≫ w)) (acting f) (qcMonoidalPullback w) := by
  refine IsPullback.of_right ?_ (qcRestriction_toAlgebra f w)
    (IsPullback.of_hasPullback (qcMonoidalPullback f) (selfTensored.toOperad _)).flip
  rw [← qcMonoidalPullback_comp, show qcRestriction f w ≫ pullback.snd _ _ = pullback.snd _ _ from
    (pullback.lift_snd _ _ _).trans (Category.comp_id _)]
  exact (IsPullback.of_hasPullback (qcMonoidalPullback (f ≫ w)) (selfTensored.toOperad _)).flip

/-- Only the restriction pulls back the acting family and keeps the edge. -/
theorem qcRestriction_unique (R : sheafModule (f ≫ w) ⟶ sheafModule f)
    (h₁ : R ≫ acting f = acting (f ≫ w) ≫ qcMonoidalPullback w)
    (h₂ : R ≫ markedEdge f = markedEdge (f ≫ w)) : R = qcRestriction f w := by
  refine pullback.hom_ext (h₁.trans (qcRestriction_toAlgebra f w).symm) ?_
  rw [← cancel_mono (selfTensored _).ι]
  exact (Category.assoc _ _ _).trans
    ((h₂.trans (qcRestriction_arrow f w).symm).trans (Category.assoc _ _ _).symm)

/-- Equal maps to the base give the same acting families and edges. -/
theorem eqToHom_leftModule {f₁ f₂ : X ⟶ V} (h : f₁ = f₂) :
    eqToHom (congrArg (fun m => sheafModule m) h) ≫ acting f₂ = acting f₁ ∧
      eqToHom (congrArg (fun m => sheafModule m) h) ≫ markedEdge f₂ = markedEdge f₁ := by
  subst h
  simp

/-- Restriction along the identity changes nothing. -/
theorem qcRestriction_id : qcRestriction f (𝟙 V) = eqToHom (by rw [Category.comp_id]) := by
  refine (qcRestriction_unique f (𝟙 V) _ ?_ (eqToHom_leftModule (Category.comp_id f)).2).symm
  rw [SimplicialMonoidalPullbackSanity.qcMonoidalPullback_id]
  exact ((eqToHom_leftModule (Category.comp_id f)).1).trans (Category.comp_id _).symm

/-- Restrictions of actions compose. -/
theorem qcRestriction_comp {V'' : Prestack k} (w' : V' ⟶ V'') :
    qcRestriction f (w ≫ w') =
      eqToHom (by rw [Category.assoc]) ≫ qcRestriction (f ≫ w) w' ≫ qcRestriction f w := by
  have h := eqToHom_leftModule (Category.assoc f w w').symm
  refine (qcRestriction_unique f (w ≫ w') _ ?_ ?_).symm
  · refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (qcRestriction_toAlgebra f w)).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (qcRestriction_toAlgebra (f ≫ w) w'))))))).trans ?_
    rw [qcMonoidalPullback_comp w w']
    exact (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h.1))
  · exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (qcRestriction_arrow f w)).trans
        (qcRestriction_arrow (f ≫ w) w'))))).trans h.2

/-- **Restriction to one of two points.**  A sheaf on two points that is a unit only at the point
`true` acts on modules through either point, and after restriction to the point `b` a unit acts if
and only if `b` is `true`. -/
theorem exists_isUnitVertex_qcRestriction_iff [Nontrivial k] :
    ∃ a : (associativeMonoidalTotal (qcProj (twoPoints k)) : SSet.{u + 1}) _⦋0⦌,
      ∀ {X : Prestack k} (f : X ⟶ point k) (b : Bool),
        (∃ m, (acting (f ≫ atPoint k b)).app _ m = a) ∧
          ∀ m, (acting (f ≫ atPoint k b)).app _ m = a →
            (IsUnitVertex (qcProj (point k)) ((pullback.fst (qcProj (point k)) _).app _
              ((acting f).app _ ((qcRestriction f (atPoint k b)).app _ m))) ↔ b = true) := by
  obtain ⟨a, ha, ha'⟩ := FurtherTheory.IntegralKernel.exists_twisted_kernel k
  refine ⟨a.1, fun {X} f b => ⟨?_, fun m hm => ?_⟩⟩
  · have hd := isSymmetricMonoidal_qcProj (isCoCartesianFamily_simplicialModuleFamilyProj k) X
    exact FurtherTheory.IntegralKernel.exists_module_vertex
      (isDeltaMonoidal_associativeMonoidal (qcProj X)).isCoCartesianFibration
      (qcMonoidalPullback_proj _) a.1 ((vertex_mem_fibre_iff _ _ _).1 a.2)
  · have e := ConcreteCategory.congr_hom
      (NatTrans.congr_app (qcRestriction_toAlgebra f (atPoint k b)) (op ⦋0⦌)) m
    rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, hm] at e
    rw [e]
    cases b
    · exact iff_of_false ha' Bool.false_ne_true
    · exact iff_of_true ha rfl

/-- Restriction of scalars: a map over sheaves on `V` restricts to exactly one map over sheaves
on `V'`. -/
theorem existsUnique_restricted (g : U ⟶ V) (F : sheafModule f ⟶ sheafModule g)
    (hF : F ≫ acting g = acting f) :
    ∃! G : sheafModule (f ≫ w) ⟶ sheafModule (g ≫ w),
      G ≫ acting (g ≫ w) = acting (f ≫ w) ∧ G ≫ qcRestriction g w = qcRestriction f w ≫ F := by
  have sq := isPullback_qcRestriction g w
  have e : (qcRestriction f w ≫ F) ≫ acting g = acting (f ≫ w) ≫ qcMonoidalPullback w := by
    rw [Category.assoc, hF, qcRestriction_toAlgebra]
  exact ⟨sq.lift _ _ e, ⟨sq.lift_snd _ _ _, sq.lift_fst _ _ _⟩, fun G hG =>
    sq.hom_ext (hG.2.trans (sq.lift_fst _ _ _).symm) (hG.1.trans (sq.lift_snd _ _ _).symm)⟩

/-- Restriction keeps the marked source. -/
theorem qcRestriction_source :
    qcRestriction f w ≫ leftModuleOfFunctor.source (associativeMonoidal (qcProj X))
        (qcMonoidalPullback f) =
      leftModuleOfFunctor.source (associativeMonoidal (qcProj X)) (qcMonoidalPullback (f ≫ w)) := by
  have := congrArg (· ≫ arrowEnd _ 0) (qcRestriction_arrow f w)
  simpa only [leftModuleOfFunctor.source, selfTensored.source, leftModuleOfFunctor.arrow,
    Category.assoc] using this

/-- **Restriction of scalars.**  A functor that is linear over sheaves on `V` and preserves small
colimits restricts to one that is linear over sheaves on `V'` and preserves them. -/
theorem exists_mem_linearQC_restricted (g : U ⟶ V) {F : sheafModule f ⟶ sheafModule g}
    (hF : homVertexEquiv _ _ F ∈ (linearQC f g).obj (op ⦋0⦌)) :
    ∃ G : sheafModule (f ≫ w) ⟶ sheafModule (g ≫ w),
      homVertexEquiv _ _ G ∈ (linearQC (f ≫ w) (g ≫ w)).obj (op ⦋0⦌) ∧
        G ≫ qcRestriction g w = qcRestriction f w ≫ F := by
  obtain ⟨hl, hc⟩ := preservesSmallColimits_of_mem_linearQC hF
  obtain ⟨G, ⟨hG, hGF⟩, -⟩ := existsUnique_restricted f w g F (mem_linearQC_over hF)
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have hm := fun {Y Z : Prestack k} (e : Y ⟶ Z) => isMonoidalFunctor_qcMonoidalPullback hq e
  have hd := fun Y : Prestack k => (isDeltaMonoidal_qc Y).isCoCartesianFibration
  have hs : G ≫ leftModuleOfFunctor.source _ (qcMonoidalPullback (g ≫ w)) =
      qcRestriction f w ≫ F ≫ leftModuleOfFunctor.source _ (qcMonoidalPullback g) := by
    rw [← qcRestriction_source, reassoc_of% hGF]
  have hGl : IsLinearFunctor (associativeMonoidal (qcProj V')) (acting (f ≫ w)) (acting (g ≫ w))
      G := by
    refine ⟨hG, fun e he => ?_⟩
    obtain ⟨h₁, h₂⟩ := ((hm (f ≫ w)).isCoCartesianEdge_module_iff (hd V') (hd X) e).1 he
    refine ((hm (g ≫ w)).isCoCartesianEdge_module_iff (hd V') (hd U) _).2 ⟨?_, ?_⟩
    · rwa [← NatTrans.comp_app_apply, hG]
    · rw [← NatTrans.comp_app_apply, hs, NatTrans.comp_app_apply, NatTrans.comp_app_apply]
      refine (((hm g).isCoCartesianEdge_module_iff (hd V) (hd U) _).1 (hl.2 _ ?_)).2
      refine ((hm f).isCoCartesianEdge_module_iff (hd V) (hd X) _).2 ⟨?_, ?_⟩
      · rw [← NatTrans.comp_app_apply, qcRestriction_toAlgebra, NatTrans.comp_app_apply]
        exact (hm w).2 _ h₁
      · rwa [← NatTrans.comp_app_apply, qcRestriction_source]
  refine ⟨G, (LinearFunctorsSanity.vertex_mem_cocontinuousLinearFunctors_iff G).2 ⟨hGl, ?_⟩, hGF⟩
  have hS : qcRestriction f w ≫ acting f ≫ associativeMonoidal (qcProj V) =
      acting (f ≫ w) ≫ associativeMonoidal (qcProj V') := by
    rw [reassoc_of% qcRestriction_toAlgebra f w, qcMonoidalPullback_proj]
  let S : (tensoredUnderlying (associativeMonoidal (qcProj V')) (acting (f ≫ w)) : SSet.{u + 1}) ⟶
      tensoredUnderlying (associativeMonoidal (qcProj V)) (acting f) := fibreMap _ hS _
  have he := fun {Y Z : Prestack k} (e : Y ⟶ Z) => isEquivalence_fibreSource_zero
    (isDeltaMonoidal_qc Z) (isDeltaMonoidal_qc Y) (qcMonoidalPullback_proj e)
  have hSι : S ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫ qcRestriction f w := rfl
  have hFι : hl.underlying ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫ F := rfl
  have hGι : hGl.underlying ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫ G := rfl
  have hSs : S ≫ fibreSource (qcMonoidalPullback_proj f) 0 =
      fibreSource (qcMonoidalPullback_proj (f ≫ w)) 0 := by
    rw [← cancel_mono (Subcomplex.ι _), Category.assoc, fibreSource_ι, fibreSource_ι,
      reassoc_of% hSι, qcRestriction_source]
  have hGs : hGl.underlying ≫ fibreSource (qcMonoidalPullback_proj (g ≫ w)) 0 =
      S ≫ hl.underlying ≫ fibreSource (qcMonoidalPullback_proj g) 0 := by
    rw [← cancel_mono (Subcomplex.ι _)]
    simp only [Category.assoc, fibreSource_ι]
    rw [reassoc_of% hGι, hs, reassoc_of% hFι, reassoc_of% hSι]
  obtain ⟨_, _, -⟩ := id (he f)
  obtain ⟨_, _, -⟩ := id (he (f ≫ w))
  obtain ⟨_, _, -⟩ := id (he g)
  refine preservesSmallColimits_of_comp (he (g ≫ w)) (hGs ▸ ?_)
  exact PresentableObj.preservesSmallColimits_comp
    (preservesSmallColimits_of_comp (he f) (hSs ▸ (he (f ≫ w)).preservesSmallColimits))
    (PresentableObj.preservesSmallColimits_comp hc (he g).preservesSmallColimits)

/-- A restricted family of functors between sheaves is unique. -/
theorem restricted_linearQC_unique (g : U ⟶ V) {T : SSet.{u + 1}}
    (Φ : T ⟶ (linearQC f g : SSet.{u + 1}))
    (Ψ Ψ' : T ⟶ (linearQC (f ≫ w) (g ≫ w) : SSet.{u + 1}))
    (h : IsRestrictedFamily (qcRestriction f w) (qcRestriction g w) Φ Ψ)
    (h' : IsRestrictedFamily (qcRestriction f w) (qcRestriction g w) Φ Ψ') : Ψ = Ψ' := by
  refine (cancel_mono (linearQC (f ≫ w) (g ≫ w)).ι).1
    (((isPullback_qcRestriction g w).map (ihom _)).hom_ext ?_ ?_)
  · exact (Category.assoc _ _ _).trans ((h.trans h'.symm).trans (Category.assoc _ _ _).symm)
  · have hover : ∀ Ω : T ⟶ (linearQC (f ≫ w) (g ≫ w) : SSet.{u + 1}),
        (Ω ≫ (linearQC (f ≫ w) (g ≫ w)).ι) ≫ (ihom _).map (acting (g ≫ w)) =
          SSet.const (homVertexEquiv _ _ (acting (f ≫ w))) := fun Ω => by
      ext d t
      exact LinearFunctorsSanity.simplices_over _ (Ω.app d t).2.1 |>.trans rfl
    exact (hover Ψ).trans (hover Ψ').symm

/-- **Restricted families.**  Each family of functors that are linear over sheaves on `V` has
exactly one restriction to a family of functors linear over sheaves on `V'`. -/
theorem existsUnique_isRestrictedFamily_linearQC (g : U ⟶ V) {T : SSet.{u + 1}}
    (Φ : T ⟶ (linearQC f g : SSet.{u + 1})) :
    ∃! Ψ : T ⟶ (linearQC (f ≫ w) (g ≫ w) : SSet.{u + 1}),
      IsRestrictedFamily (qcRestriction f w) (qcRestriction g w) Φ Ψ := by
  have sq := isPullback_qcRestriction g w
  let ev := MonoidalClosed.uncurry (Φ ≫ (linearQC f g).ι)
  have hev : ev ≫ acting g = CartesianMonoidalCategory.fst _ _ ≫ acting f :=
    uncurry_sections_comp (Φ ≫ Subcomplex.homOfLE (inf_le_left.trans inf_le_left))
  obtain ⟨G, hG, hGa⟩ : ∃ G : sheafModule (f ≫ w) ⊗ T ⟶ sheafModule (g ≫ w),
      G ≫ qcRestriction g w = qcRestriction f w ▷ T ≫ ev ∧
        G ≫ acting (g ≫ w) = CartesianMonoidalCategory.fst _ _ ≫ acting (f ≫ w) :=
    ⟨sq.lift _ _ (by
      rw [Category.assoc, hev, CartesianMonoidalCategory.whiskerRight_fst_assoc,
        qcRestriction_toAlgebra, Category.assoc]), sq.lift_fst _ _ _, sq.lift_snd _ _ _⟩
  obtain ⟨Ψ, hΨ⟩ := exists_hom_linearFunctorsOn (p := associativeMonoidal (qcProj V'))
    (P := fun F => ∃ h : IsLinearFunctor (associativeMonoidal (qcProj V')) (acting (f ≫ w))
      (acting (g ≫ w)) F, SSet.PreservesSmallColimits.{u} h.underlying) G hGa fun t => by
    obtain ⟨F, hF⟩ := (homVertexEquiv _ _).surjective (Φ.app _ t).1
    obtain ⟨H, hH, hHF⟩ := exists_mem_linearQC_restricted f w g (F := F) (hF ▸ (Φ.app _ t).2)
    have e : CartesianMonoidalCategory.lift (𝟙 _) (SSet.const t) ≫ G = H := by
      refine sq.hom_ext ?_ ?_
      · have hF' : F = CartesianMonoidalCategory.lift (𝟙 _) (SSet.const t) ≫ ev :=
          ((Equiv.symm_apply_eq _).2 hF.symm).symm.trans
            (homVertexEquiv_symm_family (Φ ≫ (linearQC f g).ι) t)
        rw [Category.assoc, hG, hHF, CartesianMonoidalCategory.lift_whiskerRight_assoc,
          Category.id_comp, hF', CartesianMonoidalCategory.comp_lift_assoc, Category.comp_id,
          comp_const]
      · rw [Category.assoc, hGa, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp,
          mem_linearQC_over hH]
    rw [e]
    have h := (LinearFunctorsSanity.vertex_mem_cocontinuousLinearFunctors_iff H).1 hH
    exact ⟨h.choose, h⟩
  have h : IsRestrictedFamily (qcRestriction f w) (qcRestriction g w) Φ Ψ := by
    refine MonoidalClosed.uncurry_injective ?_
    rw [← Category.assoc, ← Category.assoc, MonoidalClosed.uncurry_natural_right,
      MonoidalClosed.uncurry_pre_app]
    exact (congrArg (· ≫ _) hΨ).trans hG
  exact ⟨Ψ, h, fun Ψ' h' => restricted_linearQC_unique f w g Φ Ψ' Ψ h' h⟩

/-- Sheaves on two points as a module over themselves. -/
noncomputable abbrev pairs (k : Type u) [CommRing k] : SSet.{u + 1} :=
  sheafModule (𝟙 (twoPoints k))

/-- **Linearity is over the sheaves on the base.**  On two points their exchange gives an
automorphism of the module of sheaves that keeps the lengths of tuples and preserves small colimits.
It is not linear: it exchanges the acting sheaves. -/
theorem exists_cocontinuous_not_mem_linearQC [Nontrivial k] :
    ∃ (F G : pairs k ⟶ pairs k)
      (h : F ≫ acting (𝟙 (twoPoints k)) ≫ associativeMonoidal (qcProj (twoPoints k)) =
        acting (𝟙 (twoPoints k)) ≫ associativeMonoidal (qcProj (twoPoints k))),
      F ≫ G = 𝟙 (pairs k) ∧ G ≫ F = 𝟙 (pairs k) ∧
        SSet.PreservesSmallColimits.{u} (fibreMap F h (NDelta.pt fun _ => ⦋0⦌)) ∧
        homVertexEquiv (pairs k) (pairs k) F ∉
          (linearQC (𝟙 (twoPoints k)) (𝟙 (twoPoints k))).obj (op ⦋0⦌) := by
  let σ := qcMonoidalPullback (FurtherTheory.IntegralKernel.swap k)
  have hσ : σ ≫ σ = 𝟙 _ := by
    rw [← qcMonoidalPullback_comp, FurtherTheory.IntegralKernel.swap_swap,
      SimplicialMonoidalPullbackSanity.qcMonoidalPullback_id]
  let t := acting (𝟙 (twoPoints k))
  let a := markedEdge (𝟙 (twoPoints k))
  obtain ⟨S, hS₁, hS₂⟩ := InducedModuleMapSanity.exists_isInducedModuleMap
    (g := qcMonoidalPullback (𝟙 (twoPoints k)))
    (g' := qcMonoidalPullback (𝟙 (twoPoints k) ≫ FurtherTheory.IntegralKernel.swap k))
    (isMonoidalFunctor_qcMonoidalPullback (isCoCartesianFamily_simplicialModuleFamilyProj k)
      (FurtherTheory.IntegralKernel.swap k))
    (by rw [qcMonoidalPullback_comp, SimplicialMonoidalPullbackSanity.qcMonoidalPullback_id,
      Category.id_comp, Category.comp_id])
  obtain ⟨F, hF₁, hF₂⟩ : ∃ F, F ≫ t = t ≫ σ ∧ F ≫ a = a ≫ (ihom (Δ[1] : SSet.{u + 1})).map σ :=
    ⟨S ≫ qcRestriction (𝟙 _) (FurtherTheory.IntegralKernel.swap k),
      by rw [Category.assoc, qcRestriction_toAlgebra, reassoc_of% hS₁],
      by rw [Category.assoc, qcRestriction_arrow, hS₂]⟩
  have hFF : F ≫ F = 𝟙 _ := by
    refine pullback.hom_ext ?_ ?_
    · change (F ≫ F) ≫ t = 𝟙 _ ≫ t
      rw [Category.assoc, hF₁, reassoc_of% hF₁, hσ, Category.comp_id, Category.id_comp]
    · rw [← cancel_mono (selfTensored _).ι]
      change (F ≫ F) ≫ a = 𝟙 _ ≫ a
      rw [Category.assoc, hF₂, reassoc_of% hF₂, ← Functor.map_comp, hσ,
        CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
  have hb : F ≫ t ≫ associativeMonoidal (qcProj (twoPoints k)) =
      t ≫ associativeMonoidal (qcProj (twoPoints k)) := by
    rw [reassoc_of% hF₁, qcMonoidalPullback_proj]
  refine ⟨F, F, hb, hFF, hFF, ?_, fun h => ?_⟩
  · have h : fibreMap F hb (NDelta.pt fun _ => ⦋0⦌) ≫ fibreMap F hb (NDelta.pt fun _ => ⦋0⦌) =
        𝟙 _ := by
      rw [← cancel_mono (Subcomplex.ι _), Category.assoc, fibreMap, Subcomplex.lift_ι,
        Subcomplex.lift_ι_assoc, Category.assoc, hFF, Category.comp_id, Category.id_comp]
    have : IsIso (fibreMap F hb (NDelta.pt fun _ => ⦋0⦌)) := ⟨_, h, h⟩
    exact fun K _ f c hc => SSet.mapsToColimit_of_isIso _ hc
  · obtain ⟨c, hc, hc'⟩ := FurtherTheory.IntegralKernel.exists_twisted_kernel k
    obtain ⟨m, hm⟩ := FurtherTheory.IntegralKernel.exists_module_vertex
      (isDeltaMonoidal_qc (twoPoints k)).isCoCartesianFibration
      (qcMonoidalPullback_proj (𝟙 (twoPoints k))) c.1 ((vertex_mem_fibre_iff _ _ _).1 c.2)
    have e := congrArg (fun φ => φ.app (op ⦋0⦌) m) ((mem_linearQC_over h).symm.trans hF₁)
    have e' : σ.app _ c.1 = c.1 := by
      rw [← hm]
      exact (NatTrans.comp_app_apply _ _ _ _).symm.trans e.symm
    refine hc' (e' ▸ ?_)
    rw [← NatTrans.comp_app_apply σ, ← qcMonoidalPullback_comp,
      FurtherTheory.IntegralKernel.atPoint_swap]
    exact hc

end Restriction

/-! ### Restricted families of functors -/

variable {M M' M'' N N' N'' T : SSet.{u}} {L : ((ihom M).obj N).Subcomplex}
  {L' : ((ihom M').obj N').Subcomplex} {RM : M' ⟶ M} {RN : N' ⟶ N} {Φ : T ⟶ (L : SSet.{u})}

/-- Along identities the notion is equality. -/
theorem isRestrictedFamily_id_iff (Φ Ψ : T ⟶ (L : SSet.{u})) :
    IsRestrictedFamily (𝟙 M) (𝟙 N) Φ Ψ ↔ Ψ = Φ := by
  rw [IsRestrictedFamily, CategoryTheory.Functor.map_id, Category.comp_id,
    MonoidalClosed.pre_id, NatTrans.id_app, Category.comp_id]
  exact cancel_mono L.ι

/-- With the identity of the target the family is the precomposed one, functor by functor. -/
theorem isRestrictedFamily_uncurry {L' : ((ihom M').obj N).Subcomplex} {Ψ : T ⟶ (L' : SSet.{u})}
    (h : IsRestrictedFamily RM (𝟙 N) Φ Ψ) :
    MonoidalClosed.uncurry (Ψ ≫ L'.ι) = RM ▷ T ≫ MonoidalClosed.uncurry (Φ ≫ L.ι) := by
  rw [IsRestrictedFamily, CategoryTheory.Functor.map_id, Category.comp_id, ← Category.assoc Φ] at h
  rw [h, MonoidalClosed.uncurry_pre_app]

/-- When the target of a restriction is cut out over a base by a pullback square, and the functors
lie over fixed maps to that base, there is at most one restricted family. -/
theorem isRestrictedFamily_unique {A A' : SSet.{u}} {r : N ⟶ A} {r' : N' ⟶ A'} {a : A' ⟶ A}
    (sq : IsPullback RN r' r a) {Ψ Ψ' : T ⟶ (L' : SSet.{u})}
    (hb : Ψ ≫ L'.ι ≫ (ihom M').map r' = Ψ' ≫ L'.ι ≫ (ihom M').map r')
    (h : IsRestrictedFamily RM RN Φ Ψ) (h' : IsRestrictedFamily RM RN Φ Ψ') : Ψ = Ψ' := by
  refine (cancel_mono L'.ι).1 ((sq.map (ihom M')).hom_ext ?_ ?_)
  · exact (Category.assoc _ _ _).trans ((h.trans h'.symm).trans (Category.assoc _ _ _).symm)
  · exact (Category.assoc _ _ _).trans (hb.trans (Category.assoc _ _ _).symm)

/-- Restrictions of families compose. -/
theorem isRestrictedFamily_comp {L'' : ((ihom M'').obj N'').Subcomplex} {Ψ : T ⟶ (L' : SSet.{u})}
    (h : IsRestrictedFamily RM RN Φ Ψ) {RM' : M'' ⟶ M'} {RN' : N'' ⟶ N'}
    {Ω : T ⟶ (L'' : SSet.{u})} (h' : IsRestrictedFamily RM' RN' Ψ Ω) :
    IsRestrictedFamily (RM' ≫ RM) (RN' ≫ RN) Φ Ω := by
  rw [IsRestrictedFamily, CategoryTheory.Functor.map_comp, MonoidalClosed.pre_map,
    NatTrans.comp_app]
  rw [reassoc_of% h', ← (MonoidalClosed.pre RM').naturality, ← reassoc_of% h]

/-- The swap of the two objects of the discrete category on two objects. -/
abbrev swapBool : nerve (Discrete (ULift.{u} Bool)) ⟶ nerve (Discrete (ULift.{u} Bool)) :=
  nerveMap (Discrete.functor fun b : ULift.{u} Bool => Discrete.mk (ULift.up (!b.down)))

/-- **Precomposition matters.**  Restricted along the swap of two objects, the identity functor is
the swap and not the identity. -/
theorem isRestrictedFamily_swap
    {Φ₁ Φ₂ : Δ[0] ⟶ ((⊤ : ((ihom (nerve (Discrete (ULift.{u} Bool)))).obj
      (nerve (Discrete (ULift.{u} Bool)))).Subcomplex) : SSet.{u})}
    (h₁ : Φ₁ ≫ Subcomplex.ι _ = SSet.const (homVertexEquiv _ _ (𝟙 _)))
    (h₂ : Φ₂ ≫ Subcomplex.ι _ = SSet.const (homVertexEquiv _ _ swapBool)) :
    IsRestrictedFamily swapBool (𝟙 _) Φ₁ Φ₂ ∧ ¬ IsRestrictedFamily swapBool (𝟙 _) Φ₁ Φ₁ := by
  have hpre : Φ₁ ≫ Subcomplex.ι _ ≫ (MonoidalClosed.pre swapBool).app _ =
      SSet.const (homVertexEquiv _ _ swapBool) := by
    rw [reassoc_of% h₁, const_comp]
    refine congrArg SSet.const ?_
    exact (congrArg (homVertexEquiv _ _) (Category.comp_id swapBool.{u}) : _)
  refine ⟨by
      rw [IsRestrictedFamily, CategoryTheory.Functor.map_id, Category.comp_id, hpre]
      exact h₂,
    fun h => ?_⟩
  rw [IsRestrictedFamily, CategoryTheory.Functor.map_id, Category.comp_id, hpre, h₁] at h
  have e := (homVertexEquiv _ _).injective ((SSet.const_app_vertex _ _).symm.trans
    ((congrArg (fun φ => φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) h).trans
      (SSet.const_app_vertex _ _)))
  have := congrArg (fun φ => (nerveEquiv (φ.app (op ⦋0⦌)
    (nerveEquiv.symm (Discrete.mk (ULift.up.{u} true))))).as.down) e
  exact Bool.noConfusion (this : true = false)

end IntegralKernel.IntegralTransformsSanity
