import Canon.CategoryTheory.Presentable.DGCategory.Vect
import Canon.DerivedGeometry.DG.Homology.Sanity
import Canon.DerivedGeometry.DG.ModuleObjects.Sanity
import Canon.InfinityCat.CoherentNerve
import Canon.Lemmas.Checks.InfinityCat.PresentableForms
import Canon.Lemmas.DerivedGeometry.StableSheaves.BaseChange
import Canon.Lemmas.DerivedGeometry.StableSheaves.ModuleStable
import Canon.Lemmas.FurtherTheory.SheafColimits.Modules
import Canon.Lemmas.InfinityCat.CatColimits.InvertingMaps
import Canon.Lemmas.InfinityCat.CoCartesianTransport
import Canon.Lemmas.InfinityCat.CoherentQuasicategory
import Canon.Lemmas.InfinityCat.Colimit
import Canon.Lemmas.InfinityCat.CoreOfFibre
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.PullbackPreimage
import Canon.Lemmas.InfinityCat.Stable.StableIso
import Canon.Lemmas.InfinityCat.TensorColimitsPullback
import Canon.Lemmas.SSet.NerveZeroVertex

/-!
# Tests of the ∞-category of modules over complexes

* the colours and the inert maps of `LM^⊗` in the presentation used here;
* the coefficients act on every module, no module is a partial order with two elements, and
  morphisms of modules preserve initial objects;
* the regular module: a stable symmetric monoidal ∞-category whose tensor product preserves small
  colimits is a module over itself; so `Vect` is an object of `DGCat^cont`, and the endomorphisms
  of the ground field in it are the scalars;
* `DGCatContOver k` is an ∞-category, whose objects are the modules over `Vect` and whose morphisms
  are the functors over `LM^⊗` that fix `Vect`, send coCartesian edges to coCartesian edges and
  preserve small colimits on the module colour.
-/

namespace SSet.DGCatContOver

universe u

open CategoryTheory MonoidalCategory Limits Simplicial Opposite SimplicialCategory InfinityCat

noncomputable section

/-! ### The base -/

/-- The module colour is not on the algebra part. -/
theorem modulePt_notMem_algebraPart : modulePt.{u} ∉ algebraPart.obj (op ⦋0⦌) := by
  intro h
  have h' := h (𝟙 _)
  simp [modulePt, basePt, LMObj.mk] at h'
  exact Set.ext_iff.1 h' (0 : Fin 1) |>.1 trivial

/-- An inert map sends its point to the point of its colour and the other points to the base
point, and the colour is the module one exactly when the point is a module point. -/
theorem rho_and_colour (a : LMObj.{u}) (i j : Fin a.down.1) :
    (leftModuleOperad.Pair.Hom.map (rho a i).hom j = if j = i then some (0 : Fin 1) else none) ∧
      ((colour a i = LMObj.mk 1 Set.univ) ↔ i ∈ a.down.2) := by
  refine ⟨rfl, fun h => ?_, fun h => ?_⟩
  · have h' : ({_j | i ∈ a.down.2} : Set (Fin 1)) = Set.univ :=
      eq_of_heq (Sigma.mk.inj_iff.1 (congrArg ULift.down h)).2
    exact (Set.ext_iff.1 h' 0).2 trivial
  · exact congrArg (LMObj.mk 1) (Set.eq_univ_of_forall fun _ => h)

/-! ### Properties of modules -/

/-- The operation of `LM^⊗` by which an algebra acts on a module: it sends an algebra point and a
module point, in this order, to the module point. -/
def actionMap : LMObj.mk.{u} 2 {1} ⟶ LMObj.mk 1 Set.univ :=
  InducedCategory.homMk (show leftModuleOperad.Pair.mk 2 {1} ⟶ .mk 1 Set.univ from
    ⟨(fun _ => some 0, fun _ => [0, 1]), fun _ => by simp, fun i j => by
      fin_cases i <;> simp [Subsingleton.elim 0 j], fun _ _ _ _ => trivial,
      fun _ _ => ⟨[0], 1, rfl, rfl, by simp⟩⟩)

section

variable {V : SymmetricMonoidalInfinityCategory.{u + 1}} (X : VectModule V)

/-- **The coefficients act on a module**: a pair of an object of `V` and an object of the module
has a product in the module, functorially. -/
theorem exists_action :
    ∃ F : (InfinityCat.fibre X.proj (basePt (LMObj.mk 2 {1})) : SSet.{u + 1}) ⟶
      InfinityCat.fibre X.proj modulePt, IsAssociatedFunctor X.proj (nerve.edgeMk actionMap) F :=
  X.isCoCartesianFibration.exists_isAssociatedFunctor _

/-- **A partial order with two elements is no module**, over whatever coefficients: it has no zero
object. -/
theorem isEmpty_iso_nerve (L : Type (u + 1)) [PartialOrder L] [Nontrivial L] :
    IsEmpty ((InfinityCat.fibre X.proj modulePt : SSet.{u + 1}) ≅ nerve L) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨z, hz⟩ := (isStableCategory_of_iso e X.isStable).exists_zero
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective z
  have h := (isZeroVertex_nerve_iff_isZero a).1 hz
  exact not_subsingleton L ⟨fun x y => le_antisymm
    (leOfHom (h.from_ x ≫ h.to_ y)) (leOfHom (h.from_ y ≫ h.to_ x))⟩

/-- **Morphisms of modules preserve initial objects.** -/
theorem isHomInitial_of_isModuleMap {Y : VectModule V} {F : X.total ⟶ Y.total}
    (hF : VectModule.IsModuleMap X Y F)
    {x : (InfinityCat.fibre X.proj modulePt : SSet.{u + 1}) _⦋0⦌}
    {y : (InfinityCat.fibre Y.proj modulePt : SSet.{u + 1}) _⦋0⦌} (h : F.app _ x.1 = y.1)
    (hx : IsHomInitial _ x) : IsHomInitial _ y := by
  obtain ⟨-, G, hG, hG'⟩ := hF
  have e : (G.app _ x).1 = F.app _ x.1 :=
    (ConcreteCategory.congr_hom (congr_app hG (op ⦋0⦌)) x :)
  obtain rfl : G.app _ x = y := Subtype.ext (e.trans h)
  have := X.isStable.quasicategory
  have (n : SimplexCategoryᵒᵖ) : IsEmpty (((⊥ : Subcomplex Δ[0]) : SSet.{u + 1}).obj n) :=
    ⟨fun z => z.2⟩
  exact ((isColimitCocone_iff_isStronglyInitial_of_isEmpty _ _).1
    (hG' (⊥ : Subcomplex Δ[0]) (fun n => inferInstance) (SSet.const x) x
      ((isColimitCocone_iff_isStronglyInitial_of_isEmpty _ _).2
        (isStronglyInitial_of_isHomInitial hx)))).isHomInitial

/-- The mapping spaces of modules are Kan complexes. -/
theorem kanComplex_mappingSpace (Y : VectModule V) :
    KanComplex (VectModule.mappingSpace X Y : SSet.{u + 1}) := by
  have := X.mono_coefficients
  have := Y.isCoCartesianFibration.1
  obtain ⟨T, π, v, hπ, h⟩ := exists_fibre_eq X.coefficients Y.proj
    (Y.coefficients_proj.trans X.coefficients_proj.symm)
  have e : VectModule.relativePart X Y = InfinityCat.fibre π v := by
    rw [← h]
    ext Δ s
    constructor
    · intro hs
      refine ⟨mem_fibre_of_app_eq (Δ.unop.const ⦋0⦌ 0) (Functor.functorHom_ext fun c a => ?_),
        mem_fibre_of_app_eq (Δ.unop.const ⦋0⦌ 0) (Functor.functorHom_ext fun c a => ?_)⟩
      · ext x
        exact hs.1 c a x
      · ext x
        exact (pre_app_app _ _ _ _).trans (hs.2 c a x)
    · rintro ⟨hs, hs'⟩
      obtain ⟨t, ht⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hs
      obtain ⟨t', ht'⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hs'
      refine ⟨fun c a x => ?_, fun c a x => (pre_app_app _ _ _ _).symm.trans ?_⟩
      · exact ConcreteCategory.congr_hom (congr_fun₂ (congrArg Functor.HomObj.app ht.symm) c a) x
      · exact ConcreteCategory.congr_hom (congr_fun₂ (congrArg Functor.HomObj.app ht'.symm) c a) x
  rw [VectModule.mappingSpace, e]
  exact kanComplex_core_inf_fibre π v _

end

/-! ### The regular module -/

/-- A stable presentable symmetric monoidal ∞-category whose tensor product preserves small
colimits in each variable, as a module over itself: the regular module. -/
def regular (V : SymmetricMonoidalInfinityCategory.{u + 1})
    (hs : IsStableCategory (underlying V.proj : SSet.{u + 1}))
    (hp : SSet.IsPresentable.{u} (underlying V.proj : SSet.{u + 1}))
    (hc : ∀ K : SSet.{u + 1}, (∀ n, Small.{u} (K.obj n)) →
      IsCompatibleWithColimitsOfShape K (𝟙 _) V.proj) : VectModule V :=
  have sq := IsPullback.of_hasPullback V.proj baseToFin
  have hq := V.isSymmetricMonoidal.isCoCartesianFibration
  have hA := exists_iso_preimage_of_isPullback sq algebraPart
    (IsPullback.of_hasPullback V.proj (algebraPart.ι ≫ baseToFin))
  { total := pullback V.proj baseToFin
    proj := pullback.snd _ _
    isCoCartesianFibration := IsCoCartesianFibration.of_isPullback sq hq
    segal a := by
      obtain ⟨F, hF, h⟩ := V.isSymmetricMonoidal.segal a.down.1
      exact exists_isAssociatedFunctor_of_isPullback_of_eq sq (fun i => nerve.edgeMk (rho a i))
        (fun i => NFin.rho a.down.1 i) (fun i => ComposableArrows.ext₁ rfl rfl (by
          change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
          erw [Category.id_comp, Category.comp_id]
          rfl))
        (ComposableArrows.ext₀ rfl) (fun i => ComposableArrows.ext₀ rfl) F hF h
    isCompatibleWithColimits K hK := .of_isPullback hq sq (hc K hK)
    isStable := by
      obtain ⟨e, -⟩ := exists_fibre_iso_of_isPullback sq (s := modulePt) (v := NFin.pt 1)
        (ComposableArrows.ext₀ rfl)
      exact isStableCategory_of_iso e.symm hs
    isPresentable := by
      obtain ⟨e, -⟩ := exists_fibre_iso_of_isPullback sq (s := modulePt) (v := NFin.pt 1)
        (ComposableArrows.ext₀ rfl)
      have := hp.1
      have := quasicategory_of_iso e.symm
      exact Checks.isPresentable_iff_sset.1 ((isEquivalence_of_isIso e.inv).isPresentable_iff.1
        (Checks.isPresentable_iff_sset.2 hp))
    coefficients := hA.choose
    coefficients_proj := hA.choose_spec.1
    mono_coefficients := hA.choose_spec.2.1
    coefficients_equivalence := by
      obtain ⟨-, -, e, he⟩ := hA.choose_spec
      have : Quasicategory base := inferInstanceAs (Quasicategory (nerve LMObj))
      have : Quasicategory (algebraPart : SSet.{u + 1}) := quasicategory_fullSubcomplex _
      have := (IsCoCartesianFibration.of_isPullback
        (IsPullback.of_hasPullback V.proj (algebraPart.ι ≫ baseToFin)) hq).1
      have : Quasicategory (pullback V.proj (algebraPart.ι ≫ baseToFin)) :=
        quasicategory_of_innerFibration (pullback.snd V.proj (algebraPart.ι ≫ baseToFin))
      exact ⟨e.hom, he, isEquivalence_of_isIso e.hom⟩ }

section

variable (k : Type u) [Field k] [CharZero k]

/-- The ∞-category `Vect` is presentable. -/
theorem isPresentable_vect : SSet.IsPresentable.{u} (underlying (vect k).proj : SSet.{u + 1}) :=
  have ⟨_, h⟩ := DerivedGeometry.exists_isPresentable_moduleCategory
    (DerivedGeometry.groundSemifree k)
  h.sset

/-- **The complexes of vector spaces are a differential graded category**, as a module over
themselves. -/
def vectModule : VectModule (vect k) :=
  regular (vect k) (DerivedGeometry.StableSheaves.isStableCategory_moduleCategory _)
    (isPresentable_vect k)
    fun K hK => FurtherTheory.SheafColimits.isCompatibleWithColimitsOfShape_modProj _ K hK

/-- The category of `vectModule k` is `Vect`. -/
theorem nonempty_iso_vectModule :
    Nonempty ((InfinityCat.fibre (vectModule k).proj modulePt : SSet.{u + 1}) ≅
      underlying (vect k).proj) :=
  (exists_fibre_iso_of_isPullback (IsPullback.of_hasPullback (vect k).proj baseToFin)
    (ComposableArrows.ext₀ rfl)).nonempty

/-- **The endomorphisms of the ground field are the scalars**, in the homotopy category of `Vect`;
so `Vect` is not the zero category. -/
theorem exists_end_equiv :
    ∃ x : hoFunctor.obj (InfinityCat.fibre (vectModule k).proj modulePt : SSet.{u + 1}),
      Nonempty (k ≃* End x) := by
  obtain ⟨e⟩ := nonempty_iso_vectModule k
  obtain ⟨f⟩ := DerivedGeometry.ModuleObjectsSanity.nonempty_end_unitObject
    ⟨DerivedGeometry.groundAlgebra k, DerivedGeometry.isSemifree_groundAlgebra k⟩
  let F := Cat.equivOfIso (hoFunctor.mapIso e.symm)
  exact ⟨F.functor.obj _, ⟨(MulEquiv.ofBijective (algebraMap k _)
    (DerivedGeometry.HomologySanity.ground_zeroHomology_bijective k)).trans
      (f.trans (F.fullyFaithfulFunctor.mulEquivEnd _))⟩⟩

/-! ### Objects and morphisms -/

/-- **The differential graded categories form an ∞-category.** -/
theorem quasicategory_dgCatContOver : Quasicategory (DGCatContOver k) :=
  have (X Y : (VectModule.modules (vect k)).Obj) : KanComplex (sHom X Y) :=
    kanComplex_mappingSpace _ _
  CoherentNerve.quasicategory_simplicialNerve

variable {k} in
/-- The maps of total spaces that belong to the mapping space: those over `LM^⊗` which fix `Vect`,
send coCartesian edges to coCartesian edges and preserve small colimits on the module colour. -/
theorem mem_mappingSpace_iff {X Y : VectModule (vect k)} (F : X.total ⟶ Y.total) :
    homEquiv' _ _ F ∈ (VectModule.mappingSpace X Y).obj (op ⦋0⦌) ↔
      F ≫ Y.proj = X.proj ∧ X.coefficients ≫ F = Y.coefficients ∧ VectModule.IsModuleMap X Y F := by
  have key : ∀ v : ⦋0⦌ ⟶ ⦋0⦌, (homEquiv' _ _).symm ((sHom X.total Y.total).map v.op
      (homEquiv' _ _ F)) = F := fun v => by
    obtain rfl : v = 𝟙 _ := Subsingleton.elim _ _
    simp
  refine ⟨fun h => ⟨?_, ?_, key (𝟙 _) ▸ h.2 (𝟙 _)⟩, fun h => ⟨⟨fun e => ?_, ?_, ?_⟩, fun v => ?_⟩⟩
  · ext c x
    exact h.1.2.1 c (c.unop.const ⦋0⦌ 0).op x
  · ext c v
    exact h.1.2.2 c (c.unop.const ⦋0⦌ 0).op v
  · obtain rfl : e = SimplexCategory.σ 0 := Subsingleton.elim _ _
    exact isInvertibleEdge_of_edge_eq (f := Edge.id _) rfl (isInvertibleEdge_id _)
  · exact fun c _ x => ConcreteCategory.congr_hom (congr_app h.1 c) x
  · exact fun c _ v => ConcreteCategory.congr_hom (congr_app h.2.1 c) v
  · exact (key v).symm ▸ h.2.2

/-- A module over `Vect` as a vertex. -/
def vertex (X : (VectModule.modules (vect k)).Obj) : (DGCatContOver k) _⦋0⦌ :=
  (CoherentNerve.ofNerve (VectModule.modules (vect k)).Obj).app _ (nerveEquiv.symm X)

/-- The objects of `DGCatContOver k` are the modules over `Vect`. -/
theorem vertex_bijective : Function.Bijective (vertex k) := by
  refine ⟨fun X Y e => nerveEquiv.symm.injective (CoherentNerve.ofNerve_app_injective _ _ e),
    fun S => ⟨S.obj ⟨⟨0⟩⟩, ?_⟩⟩
  refine (EnrichedFunctor.ext _ (fun i => ?_) fun i j => ?_).symm
  · obtain ⟨⟨i⟩⟩ := i
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    rfl
  · obtain ⟨⟨i⟩⟩ := i
    obtain ⟨⟨j⟩⟩ := j
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    refine (Category.comp_id _).trans ?_
    ext d σ
    refine (CoherentNerve.map_app_eq_constSimplex S
      (𝟙 (SimplicialThickening.mk (⟨0⟩ : ULift.{u + 1} (Fin 1)))) (fun p => ?_) d σ).trans
      (congrArg (fun f => CoherentNerve.constSimplex f d)
        ((CoherentNerve.underlying S).map_id _))
    ext t
    have h : t = ⟨0⟩ := Subsingleton.elim _ _
    subst h
    exact iff_of_true (SimplicialThickening.Path.left p) (by simp [SimplicialThickening.id_I])

/-- The module at a vertex of a simplex of `DGCatContOver k`. -/
def moduleOf {n : ℕ} (s : (DGCatContOver k) _⦋n⦌) (i : Fin (n + 1)) : VectModule (vect k) :=
  show (VectModule.modules (vect k)).Obj from EnrichedFunctor.obj s ⟨⟨i⟩⟩

/-- The map of total spaces that an edge of `DGCatContOver k` is. -/
def mapOf (s : (DGCatContOver k) _⦋1⦌) : (moduleOf k s 0).total ⟶ (moduleOf k s 1).total :=
  ((CoherentNerve.underlying s).map
    (CoherentNerve.edgePath (⟨0⟩ : ULift.{u + 1} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)))).1

/-- **The morphisms of differential graded categories**: a map of total spaces is that of an edge of
`DGCatContOver k` exactly when it lies over `LM^⊗`, fixes `Vect`, sends coCartesian edges to
coCartesian edges and preserves small colimits on the module colour. -/
theorem exists_edge_iff {X Y : VectModule (vect k)} (F : X.total ⟶ Y.total) :
    (∃ s : (DGCatContOver k) _⦋1⦌, (DGCatContOver k).δ 1 s = vertex k X ∧
      (DGCatContOver k).δ 0 s = vertex k Y ∧ HEq (mapOf k s) F) ↔
      F ≫ Y.proj = X.proj ∧ X.coefficients ≫ F = Y.coefficients ∧
        VectModule.IsModuleMap X Y F := by
  rw [← mem_mappingSpace_iff]
  constructor
  · rintro ⟨s, h1, h0, hm⟩
    have hX : moduleOf k s 0 = X := congrArg (moduleOf k · 0) h1
    have hY : moduleOf k s 1 = Y := congrArg (moduleOf k · 0) h0
    subst hX hY
    rw [← eq_of_heq hm]
    exact ((CoherentNerve.underlying s).map _).2
  · intro h
    let f : (show (VectModule.modules (vect k)).Obj from X) ⟶ Y := ⟨F, h⟩
    refine ⟨(CoherentNerve.ofNerve _).app _ (ComposableArrows.mk₁ f), ?_, ?_, ?_⟩
    · exact (SSet.δ_naturality_apply (CoherentNerve.ofNerve (VectModule.modules (vect k)).Obj)
        (n := 0) 1 (ComposableArrows.mk₁ f)).symm.trans (congrArg _ (ComposableArrows.ext₀ rfl))
    · exact (SSet.δ_naturality_apply (CoherentNerve.ofNerve (VectModule.modules (vect k)).Obj)
        (n := 0) 0 (ComposableArrows.mk₁ f)).symm.trans (congrArg _ (ComposableArrows.ext₀ rfl))
    · unfold mapOf
      have h := CoherentNerve.underlying_ofOrderFunctor_map_edgePath
        (C := (VectModule.modules (vect k)).Obj)
        (CoherentNerve.down.{u + 1} 1 ⋙ ComposableArrows.mk₁ f)
        (⟨0⟩ : ULift.{u + 1} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2))
      exact heq_of_eq (congrArg Subtype.val h)

end

end

end SSet.DGCatContOver
