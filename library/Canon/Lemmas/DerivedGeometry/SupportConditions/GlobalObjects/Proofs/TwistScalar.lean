import Canon.Lemmas.DerivedGeometry.DG.AlgebraEdges
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyLinear
import Canon.Lemmas.DerivedGeometry.DGModule.Proofs.RightActionScalars
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.Proofs.TwistLevels

/-!
# The scalars of the unit modules at the end

At the start of a homotopy from models of a diagram of rings multiplication by a cycle of a model
is multiplication by its value on the resolved ring, up to homotopy, and the edge of the homotopy
carries it to multiplication by the image cycle.  So at the end the scalars of the unit are the
multiplications by the images of the cycles of the models.

## Main results

* `DerivedGeometry.IndexedModule.hoClass_scalar_unitToResolved`: at the start.
* `DerivedGeometry.exists_algebraMap_scalars`: at the end.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat
open Limits (pullback)
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo mapHo_comp)
open InfinityCat.DerivedRectification (nerveMapOfSmallHom)
open InfinityCat.FreeSections (fibreι isFibreModel_fibreι)
open DerivedGeometry.DGModule (homClass homCycleOfHom homComp homId)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

namespace IndexedModule

variable {J : Type (u + 1)} [SmallCategory J] {r : J ⥤ CommAlgCat.{u} k}
  {F : J ⥤ SemifreeAlgebraMaps k}
  (π : F ⋙ inducedFunctor _ ⟶ r ⋙ degreeZeroAlgebras k)

omit [CharZero k] in
/-- **At the start multiplication by a cycle is multiplication by its value**, up to homotopy. -/
theorem hoClass_scalar_unitToResolved [Algebra ℚ k] (j : J)
    (a : CommDGAlgCat.zeroCycles (F.obj j).1)
    (f : (SemifreeModule.unit (F.obj j).1.obj).toDGModule ⟶
      (SemifreeModule.unit (F.obj j).1.obj).toDGModule) (hf : ∀ x, f.toLinearMap x = a.1 • x) :
    hoClass (R := F.obj j) (homClass (homCycleOfHom f)) ≫
        hoClass (homClass (homCycleOfHom (unitToResolved π j))) =
      hoClass (homClass (homCycleOfHom (unitToResolved π j))) ≫
        hoClass (homClass (homCycleOfHom (resolvedHom π (SupportConditions.pointHom
          (M := ModuleCat.of (r.obj j) (r.obj j))
          ((π.app j).hom.toAlgHom a.1 : (r.obj j : Type u)))))) := by
  let c : (r.obj j : Type u) := (π.app j).hom.toAlgHom a.1
  let M := ModuleCat.of (r.obj j) (r.obj j)
  rw [← hoClass_homComp, ← hoClass_homComp]
  refine congrArg hoClass ((SemifreeModule.homComp_bijective
    (F := SemifreeModule.unit (F.obj j).1.obj) (p := resolvedProjection π M) ?_ 0).1 ?_)
  · have h := (DGModuleOver.isAcyclicSurjection_resolutionMap
      (pairObj π ((ofModuleAt j).obj M)).toDGModuleOver).quasiIsomorphisms
    exact DGModule.isQuasiIsoMap_of_homology _ (fun n => (h n).1) fun n => (h n).2
  refine congrArg homClass (Subtype.ext (AddMonoidHom.ext fun x => ?_))
  change (resolvedProjection π M).1 ((unitToResolved π j).toLinearMap (f.toLinearMap x)) =
    (resolvedProjection π M).1 ((resolvedHom π (SupportConditions.pointHom (M := M) c)).toLinearMap
      ((unitToResolved π j).toLinearMap x))
  rw [hf, resolvedProjection_resolvedHom, LinearMap.map_smul]
  refine ((DGModuleOver.resolutionMap
    (pairObj π ((ofModuleAt j).obj M)).toDGModuleOver).map.toLinearMap.map_smul a.1 _).trans ?_
  exact mul_comm c _

end IndexedModule

/-- Classes of edges with one underlying simplex agree, their ends being identified. -/
theorem exists_homMk_congr {X : SSet.{u}} {a b a' b' : X _⦋0⦌} (e : Edge a b) (e' : Edge a' b')
    (h : e.edge = e'.edge) :
    ∃ (ha : HomotopyCategory.mk (V := (truncation 2).obj X) a = HomotopyCategory.mk a')
      (hb : HomotopyCategory.mk (V := (truncation 2).obj X) b' = HomotopyCategory.mk b),
      HomotopyCategory.homMk e.toTruncated =
        eqToHom ha ≫ HomotopyCategory.homMk e'.toTruncated ≫ eqToHom hb := by
  have ha : a = a' := by rw [← e.src_eq, h, e'.src_eq]
  have hb : b' = b := by rw [← e.tgt_eq, h, e'.tgt_eq]
  exact ⟨_, _, homMk_congr e e' ha hb h⟩

/-- Maps out of the nerve of the interval are given by their edges. -/
theorem nerve_interval_hom_ext {Y : SSet.{u}} {a b : nerve (ULift.{u} (Fin 2)) ⟶ Y}
    (h : a.app (op ⦋1⦌) (ComposableArrows.mk₁ (homOfLE (Fin.zero_le (1 : Fin 2) :
        (ULift.up.{u} (0 : Fin 2)) ≤ ULift.up 1))) =
      b.app (op ⦋1⦌) (ComposableArrows.mk₁ (homOfLE (Fin.zero_le (1 : Fin 2) :
        (ULift.up.{u} (0 : Fin 2)) ≤ ULift.up 1)))) : a = b := by
  have key : ∀ c : nerve (ULift.{u} (Fin 2)) ⟶ Y,
      SSet.yonedaEquiv ((stdSimplex.isoNerve 1).hom ≫ c) = c.app (op ⦋1⦌)
        (ComposableArrows.mk₁ (homOfLE (Fin.zero_le (1 : Fin 2) :
          (ULift.up.{u} (0 : Fin 2)) ≤ ULift.up 1))) := fun c => by
    rw [SSet.yonedaEquiv_comp]
    exact congrArg (c.app _) (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _))
  exact (cancel_epi (stdSimplex.isoNerve 1).hom).1
    (SSet.yonedaEquiv.injective (by rw [key, key, h]))

/-- The squares of the classes of two squares along identified edges. -/
theorem square_of_eqToHom {𝒳 : Type*} [Category 𝒳] {p q p' q' x y x' y' : 𝒳} {m : p ⟶ q}
    {a : p ⟶ p'} {a' : q ⟶ q'} {m' : p' ⟶ q'} {s : x ⟶ x'} {t : y ⟶ y'} {u u' : 𝒳} {l : u ⟶ u'}
    (hsq : m ≫ a' = a ≫ m') (i₁ : p = x) (i₂ : x' = q) (i₃ : q = u) (i₄ : u' = q')
    (i₅ : p = u) (i₆ : u' = p') (i₇ : p' = y) (i₈ : y' = q')
    (hm : m = eqToHom i₁ ≫ s ≫ eqToHom i₂) (ha' : a' = eqToHom i₃ ≫ l ≫ eqToHom i₄)
    (ha : a = eqToHom i₅ ≫ l ≫ eqToHom i₆) (hm' : m' = eqToHom i₇ ≫ t ≫ eqToHom i₈) :
    (eqToHom (i₅.symm.trans i₁) ≫ s ≫ eqToHom (i₂.trans i₃)) ≫ l =
      l ≫ eqToHom (i₆.trans i₇) ≫ t ≫ eqToHom (i₈.trans i₄.symm) := by
  subst hm ha' ha hm' i₁ i₂ i₄ i₆ i₇
  obtain rfl : u = p := i₅.symm
  subst i₈
  simpa using hsq

variable {J : Type (u + 1)} [SmallCategory J] {H : nerve J ⊗ Δ[1] ⟶ DGAlgebra k}
  (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (v : J × ULift.{u + 1} (Fin 2))
  (hv : (cylinderBase H).app (op ⦋0⦌) (nerveEquiv.symm v) = algebraVertex R)

/-- The modules over an algebra at a vertex of the cylinder. -/
def cylinderAlgebraFibre : moduleCategory R ⟶ cylinderFamily H :=
  pullback.lift (Subcomplex.lift (moduleCategoryIncl R)
      (range_le_fibre _ _ _ ((Category.assoc _ _ _).trans (fibre_ι_comp _ _))))
    (SSet.const (nerveEquiv.symm v)) (by
      rw [Subcomplex.lift_ι_assoc]
      refine Eq.trans ?_ ((SSet.const_comp _ _).trans (congrArg SSet.const hv)).symm
      exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (fibre_ι_comp _ _))).trans
        (SSet.comp_const _ _))

omit [CharZero k] in
/-- Its values. -/
theorem cylinderAlgebraFibre_fst :
    cylinderAlgebraFibre R v hv ≫ pullback.fst _ _ ≫
        (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1)).ι =
      moduleCategoryIncl R := by
  rw [cylinderAlgebraFibre, pullback.lift_fst_assoc, Subcomplex.lift_ι]

omit [CharZero k] in
/-- It lies over the vertex. -/
theorem cylinderAlgebraFibre_proj : cylinderAlgebraFibre R v hv ≫ cylinderProj H =
    SSet.const (nerveEquiv.symm v) :=
  pullback.lift_snd _ _ _

omit [CharZero k] in
/-- An arrow of a family over one vertex is the class of its map of modules. -/
theorem exists_map_eq_cylinderAlgebraFibre [Algebra ℚ k] {K : Type (u + 1)} [SmallCategory K]
    (φ : nerve K ⟶ cylinderFamily H) {M N : SemifreeModule R.1.obj}
    (g : M.toDGModule ⟶ N.toDGModule) {i i' : K} (θ : i ⟶ i')
    (h₁ : (φ ≫ pullback.fst _ _ ≫ (InfinityCat.fibre (moduleFamilyToNFin k)
        (NFin.pt.{u + 1} 1)).ι).app (op ⦋1⦌) (ComposableArrows.mk₁ θ) =
      SemifreePair.edge (SemifreePair.ofHom g))
    (h₂ : (φ ≫ cylinderProj H).app (op ⦋1⦌) (ComposableArrows.mk₁ θ) =
      ComposableArrows.mk₁ (𝟙 v)) :
    ∃ (h : (nerveHoFunctor φ).obj i =
        (mapHo (cylinderAlgebraFibre R v hv)).obj (SSet.hoObj (moduleObject R M)))
      (h' : (mapHo (cylinderAlgebraFibre R v hv)).obj (SSet.hoObj (moduleObject R N)) =
        (nerveHoFunctor φ).obj i'),
      (nerveHoFunctor φ).map θ = eqToHom h ≫
        (mapHo (cylinderAlgebraFibre R v hv)).map (hoClass (homClass (homCycleOfHom g))) ≫
          eqToHom h' := by
  have he : ((nerve.edgeMk θ).map φ).edge =
      ((chainMapEdge (R := R) (homCycleOfHom g)).map (cylinderAlgebraFibre R v hv)).edge := by
    refine app_ext_of_isPullback (IsPullback.of_hasPullback _ _) (Subtype.ext ?_) ?_
    · refine h₁.trans ((SemifreePair.edge_ofHom g).trans ?_)
      exact (ConcreteCategory.congr_hom
        (NatTrans.congr_app (cylinderAlgebraFibre_fst R v hv) (op ⦋1⦌))
        _).symm
    · refine h₂.trans ?_
      exact ((ConcreteCategory.congr_hom
        (NatTrans.congr_app (cylinderAlgebraFibre_proj R v hv) (op ⦋1⦌))
        _).trans (const_app_one_eq_mk₁_id v _)).symm
  obtain ⟨ha, hb, e⟩ := exists_homMk_congr _ _ he
  exact ⟨ha, hb, e.trans (congrArg (fun x => eqToHom ha ≫ x ≫ eqToHom hb)
    (Truncated.mapHomotopyCategory_homMk _ _).symm)⟩

omit [CharZero k] in
/-- An arrow over the arrow along the interval with the values of the unit family is the arrow of
the unit family. -/
theorem exists_map_eq_unitArrow {K : Type (u + 1)} [SmallCategory K]
    (φ : nerve K ⟶ cylinderFamily H) {j : J} {R₀ R₁ : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {f : R₀.1 ⟶ R₁.1} (hf : (algebraEdge f).edge =
      (cylinderBase H).app (op ⦋1⦌) (ComposableArrows.mk₁ (cylinderArrow J j)))
    {i i' : K} (θ : i ⟶ i')
    (h₁ : (φ ≫ pullback.fst _ _ ≫ (InfinityCat.fibre (moduleFamilyToNFin k)
        (NFin.pt.{u + 1} 1)).ι).app (op ⦋1⦌) (ComposableArrows.mk₁ θ) =
      SemifreePair.edge (SemifreePair.unitPairMap f))
    (h₂ : (φ ≫ cylinderProj H).app (op ⦋1⦌) (ComposableArrows.mk₁ θ) =
      ComposableArrows.mk₁ (cylinderArrow J j)) :
    ∃ (h : (nerveHoFunctor φ).obj i =
        (cylinderFunctor (unitSection_comp_moduleFamilyProj H)).obj (j, ULift.up 0))
      (h' : (cylinderFunctor (unitSection_comp_moduleFamilyProj H)).obj (j, ULift.up 1) =
        (nerveHoFunctor φ).obj i'),
      (nerveHoFunctor φ).map θ = eqToHom h ≫
        (cylinderFunctor (unitSection_comp_moduleFamilyProj H)).map (cylinderArrow J j) ≫
          eqToHom h' := by
  refine exists_homMk_congr ((nerve.edgeMk θ).map φ) ((nerve.edgeMk (cylinderArrow J j)).map
    (toCylinder (unitSection_comp_moduleFamilyProj H))) ?_
  refine app_ext_of_isPullback (IsPullback.of_hasPullback _ _) (Subtype.ext ?_) ?_
  · refine h₁.trans ((SemifreePair.edge_unitPairMap f).trans ?_)
    refine (congrArg ((unitSection k).app (op ⦋1⦌)) hf).trans ?_
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (toCylinder_fst (unitSection_comp_moduleFamilyProj H)) (op ⦋1⦌)) _).symm
  · refine h₂.trans ?_
    exact ((ConcreteCategory.congr_hom (NatTrans.congr_app
      (toCylinder_proj (unitSection_comp_moduleFamilyProj H)) (op ⦋1⦌)) _).trans
      (ComposableArrows.ext₁ (G := ComposableArrows.mk₁ (cylinderArrow J j)) rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm)).symm

omit [CharZero k] in
/-- A commutative square in a family over the cylinder gives one of classes. -/
theorem exists_square_of_pairs [Algebra ℚ k] {K : Type (u + 1)} [SmallCategory K]
    (φ : nerve K ⟶ cylinderFamily H) {j : J}
    {R₀ R₁ : {R : CommDGAlgCat.{u} k // IsSemifree R}} {f : R₀.1 ⟶ R₁.1}
    (hf : (algebraEdge f).edge =
      (cylinderBase H).app (op ⦋1⦌) (ComposableArrows.mk₁ (cylinderArrow J j)))
    (hv₀ : (cylinderBase H).app (op ⦋0⦌) (nerveEquiv.symm (j, ULift.up 0)) = algebraVertex R₀)
    (hv₁ : (cylinderBase H).app (op ⦋0⦌) (nerveEquiv.symm (j, ULift.up 1)) = algebraVertex R₁)
    (s₀ : (SemifreeModule.unit R₀.1.obj).toDGModule ⟶ (SemifreeModule.unit R₀.1.obj).toDGModule)
    (s₁ : (SemifreeModule.unit R₁.1.obj).toDGModule ⟶ (SemifreeModule.unit R₁.1.obj).toDGModule)
    {x₀₀ x₁₀ x₀₁ x₁₁ : K} (m₀ : x₀₀ ⟶ x₁₀) (n₁ : x₁₀ ⟶ x₁₁) (n₀ : x₀₀ ⟶ x₀₁)
    (m₁ : x₀₁ ⟶ x₁₁) (hsq : m₀ ≫ n₁ = n₀ ≫ m₁) :
    (φ ≫ pullback.fst _ _ ≫ (InfinityCat.fibre (moduleFamilyToNFin k)
        (NFin.pt.{u + 1} 1)).ι).app (op ⦋1⦌) (ComposableArrows.mk₁ m₀) =
      SemifreePair.edge (SemifreePair.ofHom s₀) →
    (φ ≫ cylinderProj H).app (op ⦋1⦌) (ComposableArrows.mk₁ m₀) =
      ComposableArrows.mk₁ (𝟙 ((j, ULift.up 0) : J × ULift.{u + 1} (Fin 2))) →
    (φ ≫ pullback.fst _ _ ≫ (InfinityCat.fibre (moduleFamilyToNFin k)
        (NFin.pt.{u + 1} 1)).ι).app (op ⦋1⦌) (ComposableArrows.mk₁ n₁) =
      SemifreePair.edge (SemifreePair.unitPairMap f) →
    (φ ≫ cylinderProj H).app (op ⦋1⦌) (ComposableArrows.mk₁ n₁) =
      ComposableArrows.mk₁ (cylinderArrow J j) →
    (φ ≫ pullback.fst _ _ ≫ (InfinityCat.fibre (moduleFamilyToNFin k)
        (NFin.pt.{u + 1} 1)).ι).app (op ⦋1⦌) (ComposableArrows.mk₁ n₀) =
      SemifreePair.edge (SemifreePair.unitPairMap f) →
    (φ ≫ cylinderProj H).app (op ⦋1⦌) (ComposableArrows.mk₁ n₀) =
      ComposableArrows.mk₁ (cylinderArrow J j) →
    (φ ≫ pullback.fst _ _ ≫ (InfinityCat.fibre (moduleFamilyToNFin k)
        (NFin.pt.{u + 1} 1)).ι).app (op ⦋1⦌) (ComposableArrows.mk₁ m₁) =
      SemifreePair.edge (SemifreePair.ofHom s₁) →
    (φ ≫ cylinderProj H).app (op ⦋1⦌) (ComposableArrows.mk₁ m₁) =
      ComposableArrows.mk₁ (𝟙 ((j, ULift.up 1) : J × ULift.{u + 1} (Fin 2))) →
    ∃ (h₀ : (cylinderFunctor (unitSection_comp_moduleFamilyProj H)).obj (j, ULift.up 0) =
        (mapHo (cylinderAlgebraFibre R₀ (j, ULift.up 0) hv₀)).obj
          (SSet.hoObj (moduleObject R₀ (SemifreeModule.unit R₀.1.obj))))
      (h₁ : (cylinderFunctor (unitSection_comp_moduleFamilyProj H)).obj (j, ULift.up 1) =
        (mapHo (cylinderAlgebraFibre R₁ (j, ULift.up 1) hv₁)).obj
          (SSet.hoObj (moduleObject R₁ (SemifreeModule.unit R₁.1.obj)))),
      (eqToHom h₀ ≫ (mapHo (cylinderAlgebraFibre R₀ (j, ULift.up 0) hv₀)).map
          (hoClass (homClass (homCycleOfHom s₀))) ≫ eqToHom h₀.symm) ≫
          (cylinderFunctor (unitSection_comp_moduleFamilyProj H)).map (cylinderArrow J j) =
        (cylinderFunctor (unitSection_comp_moduleFamilyProj H)).map (cylinderArrow J j) ≫
          eqToHom h₁ ≫ (mapHo (cylinderAlgebraFibre R₁ (j, ULift.up 1) hv₁)).map
            (hoClass (homClass (homCycleOfHom s₁))) ≫ eqToHom h₁.symm := by
  intro a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄
  obtain ⟨i₁, i₂, hm⟩ := exists_map_eq_cylinderAlgebraFibre R₀ (j, ULift.up 0) hv₀ φ s₀ m₀ a₁ b₁
  obtain ⟨i₃, i₄, ha'⟩ := exists_map_eq_unitArrow φ hf n₁ a₂ b₂
  obtain ⟨i₅, i₆, ha⟩ := exists_map_eq_unitArrow φ hf n₀ a₃ b₃
  obtain ⟨i₇, i₈, hm'⟩ := exists_map_eq_cylinderAlgebraFibre R₁ (j, ULift.up 1) hv₁ φ s₁ m₁ a₄ b₄
  exact ⟨i₅.symm.trans i₁, i₆.trans i₇, square_of_eqToHom
    (((nerveHoFunctor φ).map_comp _ _).symm.trans ((congrArg (nerveHoFunctor φ).map hsq).trans
      ((nerveHoFunctor φ).map_comp _ _))) i₁ i₂ i₃ i₄ i₅ i₆ i₇ i₈ hm ha' ha hm'⟩

/-- A diagram of pairs over the cylinder. -/
def pairCylinder {K : Type (u + 1)} [SmallCategory K] (P : K ⥤ SemifreePair k)
    (N : K ⥤ J × ULift.{u + 1} (Fin 2))
    (h : pairFamily P ≫ moduleFamilyToAlgebra k = nerveMap N ≫ cylinderBase H) :
    nerve K ⟶ cylinderFamily H :=
  pullback.lift (Subcomplex.lift (pairFamily P) (range_le_fibre _ _ _ (pairFamily_toNFin P)))
    (nerveMap N) (by rw [Subcomplex.lift_ι_assoc]; exact h)

omit [CharZero k] in
/-- The values of its edges. -/
theorem pairCylinder_app_one {K : Type (u + 1)} [SmallCategory K] (P : K ⥤ SemifreePair k)
    (N : K ⥤ J × ULift.{u + 1} (Fin 2))
    (h : pairFamily P ≫ moduleFamilyToAlgebra k = nerveMap N ≫ cylinderBase H) {x y : K}
    (θ : x ⟶ y) :
    (pairCylinder P N h ≫ pullback.fst _ _ ≫ (InfinityCat.fibre (moduleFamilyToNFin k)
        (NFin.pt.{u + 1} 1)).ι).app (op ⦋1⦌) (ComposableArrows.mk₁ θ) =
      SemifreePair.edge (P.map θ) := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app ?_ (op ⦋1⦌)) _).trans
    (pairFamily_app_one P θ)
  rw [pairCylinder, pullback.lift_fst_assoc, Subcomplex.lift_ι]

omit [CharZero k] in
/-- The indices of its edges. -/
theorem pairCylinder_proj_one {K : Type (u + 1)} [SmallCategory K] (P : K ⥤ SemifreePair k)
    (N : K ⥤ J × ULift.{u + 1} (Fin 2))
    (h : pairFamily P ≫ moduleFamilyToAlgebra k = nerveMap N ≫ cylinderBase H) {x y : K}
    (θ : x ⟶ y) :
    (pairCylinder P N h ≫ cylinderProj H).app (op ⦋1⦌) (ComposableArrows.mk₁ θ) =
      ComposableArrows.mk₁ (N.map θ) := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd _ _ _) (op ⦋1⦌))
    _).trans ?_
  exact ComposableArrows.ext₁ (G := ComposableArrows.mk₁ (N.map θ)) rfl rfl
    ((Category.id_comp _).trans (Category.comp_id _)).symm

omit [CharZero k] in
/-- Two copies of a diagram of pairs with maps over the algebras lie over one copy. -/
theorem uncurry_toAlgebra {X : ULift.{u + 1} (Fin 2) ⥤ SemifreePair k} (τ : X ⟶ X)
    (hτ : ∀ l, (SemifreePair.toTuples k ⋙ SemifreeTuples.toAlgebra k).map (τ.app l) = 𝟙 _) :
    Functor.uncurry.obj (CoherentNerve.down.{u + 1} 1 ⋙ ComposableArrows.mk₁ τ) ⋙
        SemifreePair.toTuples k ⋙ SemifreeTuples.toAlgebra k =
      CategoryTheory.Prod.snd _ _ ⋙ X ⋙ SemifreePair.toTuples k ⋙ SemifreeTuples.toAlgebra k := by
  let T := SemifreePair.toTuples k ⋙ SemifreeTuples.toAlgebra k
  refine CategoryTheory.Functor.hext (fun x => ?_) fun x y θ => ?_
  · obtain ⟨⟨i⟩, l⟩ := x
    fin_cases i <;> rfl
  · obtain ⟨⟨i⟩, l⟩ := x
    obtain ⟨⟨i'⟩, l'⟩ := y
    fin_cases i <;> fin_cases i'
    · refine heq_of_eq ?_
      change T.map (𝟙 _ ≫ X.map θ.2) = T.map (X.map θ.2)
      rw [Category.id_comp]
    · refine heq_of_eq ?_
      change T.map (τ.app l ≫ X.map θ.2) = T.map (X.map θ.2)
      rw [T.map_comp]
      exact (congrArg (· ≫ _) (hτ l)).trans (Category.id_comp _)
    · exact absurd (show (1 : Fin 2) ≤ 0 from
        (leOfHom θ.1 : ULift.up.{u + 1} (1 : Fin 2) ≤ ULift.up 0)) (by decide)
    · refine heq_of_eq ?_
      change T.map (𝟙 _ ≫ X.map θ.2) = T.map (X.map θ.2)
      rw [Category.id_comp]

omit [CharZero k] in
/-- The algebras along the interval at an index are those of a map of pairs over the edge. -/
theorem nerveMap_sectR_cylinderBase {j : J} {A A' : SemifreePair k} (p : A ⟶ A')
    (hp : (algebraEdge (SemifreePair.algMap p)).edge =
      (cylinderBase H).app (op ⦋1⦌) (ComposableArrows.mk₁ (cylinderArrow J j))) :
    nerveMap (CategoryTheory.Prod.sectR j (ULift.{u + 1} (Fin 2))) ≫ cylinderBase H =
      (CoherentNerve.nerveToCoherent (((CoherentNerve.down.{u + 1} 1 ⋙ ComposableArrows.mk₁ p) ⋙
        SemifreePair.toTuples k ⋙ SemifreeTuples.toAlgebra k) ⋙ algebraConstantForms k) :
          nerve (ULift.{u + 1} (Fin 2)) ⟶ DGAlgebra k) := by
  refine nerve_interval_hom_ext ?_
  refine Eq.trans ?_ (Eq.trans hp.symm ?_)
  · exact congrArg ((cylinderBase H).app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm)
  · exact congrArg (fun y => CoherentNerve.ofOrderFunctor (CoherentNerve.down.{u} 1 ⋙ y))
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

omit [CharZero k] in
/-- A square of pairs over the edge lies over the cylinder. -/
theorem pairFamily_uncurry {j : J} {A A' : SemifreePair k} (p : A ⟶ A')
    (hp : (algebraEdge (SemifreePair.algMap p)).edge =
      (cylinderBase H).app (op ⦋1⦌) (ComposableArrows.mk₁ (cylinderArrow J j)))
    (τ : CoherentNerve.down.{u + 1} 1 ⋙ ComposableArrows.mk₁ p ⟶
      CoherentNerve.down.{u + 1} 1 ⋙ ComposableArrows.mk₁ p)
    (hτ : ∀ l, (SemifreePair.toTuples k ⋙ SemifreeTuples.toAlgebra k).map (τ.app l) = 𝟙 _) :
    pairFamily (Functor.uncurry.obj (CoherentNerve.down.{u + 1} 1 ⋙ ComposableArrows.mk₁ τ)) ≫
        moduleFamilyToAlgebra k =
      nerveMap (CategoryTheory.Prod.snd _ _ ⋙
        CategoryTheory.Prod.sectR j (ULift.{u + 1} (Fin 2))) ≫ cylinderBase H := by
  rw [pairFamily_algebra, uncurry_toAlgebra τ hτ]
  exact (congrArg (fun m : nerve (ULift.{u + 1} (Fin 2)) ⟶ DGAlgebra k =>
    nerveMap (CategoryTheory.Prod.snd (ULift.{u + 1} (Fin 2)) (ULift.{u + 1} (Fin 2))) ≫ m)
      (nerveMap_sectR_cylinderBase p hp)).symm

/-- The sides of an uncurried square. -/
theorem uncurry_square_map {𝒞 : Type*} [Category 𝒞] {A A' : 𝒞} (p : A ⟶ A') (s : A ⟶ A)
    (t : A' ⟶ A') (hw : p ≫ t = s ≫ p) :
    let P := Functor.uncurry.obj (CoherentNerve.down.{u + 1} 1 ⋙ ComposableArrows.mk₁
      (Functor.whiskerLeft (CoherentNerve.down.{u + 1} 1) (ComposableArrows.homMk₁
        (F := ComposableArrows.mk₁ p) (G := ComposableArrows.mk₁ p) s t hw)))
    let l : (ULift.up.{u + 1} (0 : Fin 2)) ⟶ ULift.up 1 := homOfLE (Fin.zero_le (1 : Fin 2))
    let o := fun i l : Fin 2 => ((ULift.up i, ULift.up l) :
      ULift.{u + 1} (Fin 2) × ULift.{u + 1} (Fin 2))
    P.map (X := o 0 0) (Y := o 1 0) (l, 𝟙 _) = s ∧
      P.map (X := o 0 1) (Y := o 1 1) (l, 𝟙 _) = t ∧
      P.map (X := o 0 0) (Y := o 0 1) (𝟙 _, l) = p ∧
      P.map (X := o 1 0) (Y := o 1 1) (𝟙 _, l) = p :=
  ⟨Category.comp_id _, Category.comp_id _, Category.id_comp _, Category.id_comp _⟩

omit [CharZero k] in
/-- **The edge of a map of algebras carries multiplication by a cycle to multiplication by its
image.** -/
theorem exists_scalar_square [Algebra ℚ k] {j : J}
    {R₀ R₁ : {R : CommDGAlgCat.{u} k // IsSemifree R}} (f : R₀.1 ⟶ R₁.1)
    (hf : (algebraEdge f).edge =
      (cylinderBase H).app (op ⦋1⦌) (ComposableArrows.mk₁ (cylinderArrow J j)))
    (hv₀ : (cylinderBase H).app (op ⦋0⦌) (nerveEquiv.symm (j, ULift.up 0)) = algebraVertex R₀)
    (hv₁ : (cylinderBase H).app (op ⦋0⦌) (nerveEquiv.symm (j, ULift.up 1)) = algebraVertex R₁)
    (a : R₀.1.obj.carrier)
    (s₀ : (SemifreeModule.unit R₀.1.obj).toDGModule ⟶ (SemifreeModule.unit R₀.1.obj).toDGModule)
    (hs₀ : ∀ x, s₀.toLinearMap x = a • x)
    (s₁ : (SemifreeModule.unit R₁.1.obj).toDGModule ⟶ (SemifreeModule.unit R₁.1.obj).toDGModule)
    (hs₁ : ∀ x, s₁.toLinearMap x = f.hom.toAlgHom a • x) :
    ∃ (h₀ : (cylinderFunctor (unitSection_comp_moduleFamilyProj H)).obj (j, ULift.up 0) =
        (mapHo (cylinderAlgebraFibre R₀ (j, ULift.up 0) hv₀)).obj
          (SSet.hoObj (moduleObject R₀ (SemifreeModule.unit R₀.1.obj))))
      (h₁ : (cylinderFunctor (unitSection_comp_moduleFamilyProj H)).obj (j, ULift.up 1) =
        (mapHo (cylinderAlgebraFibre R₁ (j, ULift.up 1) hv₁)).obj
          (SSet.hoObj (moduleObject R₁ (SemifreeModule.unit R₁.1.obj)))),
      (eqToHom h₀ ≫ (mapHo (cylinderAlgebraFibre R₀ (j, ULift.up 0) hv₀)).map
          (hoClass (homClass (homCycleOfHom s₀))) ≫ eqToHom h₀.symm) ≫
          (cylinderFunctor (unitSection_comp_moduleFamilyProj H)).map (cylinderArrow J j) =
        (cylinderFunctor (unitSection_comp_moduleFamilyProj H)).map (cylinderArrow J j) ≫
          eqToHom h₁ ≫ (mapHo (cylinderAlgebraFibre R₁ (j, ULift.up 1) hv₁)).map
            (hoClass (homClass (homCycleOfHom s₁))) ≫ eqToHom h₁.symm := by
  have hw : SemifreePair.unitPairMap f ≫ SemifreePair.ofHom s₁ =
      SemifreePair.ofHom s₀ ≫ SemifreePair.unitPairMap f :=
    (DGModuleOver.hom_ext ((Category.id_comp _).trans (Category.comp_id _).symm) fun x => by
      refine Eq.trans ?_ (hs₁ _).symm
      refine (congrArg (DGModuleOver.Hom.apply (SemifreePair.unitPairMap f)) (hs₀ x)).trans ?_
      exact DGModuleOver.Hom.apply_smul (SemifreePair.unitPairMap f) a x).symm
  let τ := Functor.whiskerLeft (CoherentNerve.down.{u + 1} 1)
    (ComposableArrows.homMk₁ (F := ComposableArrows.mk₁ (SemifreePair.unitPairMap f))
      (G := ComposableArrows.mk₁ (SemifreePair.unitPairMap f))
      (SemifreePair.ofHom s₀) (SemifreePair.ofHom s₁) hw)
  obtain ⟨m₀, m₁, n₀, n₁⟩ := uncurry_square_map.{u} (SemifreePair.unitPairMap f)
    (SemifreePair.ofHom s₀) (SemifreePair.ofHom s₁) hw
  have hP := pairFamily_uncurry (H := H) (j := j) (SemifreePair.unitPairMap f) hf τ fun l => by
    obtain ⟨l⟩ := l
    fin_cases l <;> rfl
  exact exists_square_of_pairs (pairCylinder _ _ hP) hf hv₀ hv₁ s₀ s₁ _ _ _ _
    (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
    ((pairCylinder_app_one _ _ hP _).trans (congrArg SemifreePair.edge m₀))
    (pairCylinder_proj_one _ _ hP _)
    ((pairCylinder_app_one _ _ hP _).trans (congrArg SemifreePair.edge n₁))
    (pairCylinder_proj_one _ _ hP _)
    ((pairCylinder_app_one _ _ hP _).trans (congrArg SemifreePair.edge n₀))
    (pairCylinder_proj_one _ _ hP _)
    ((pairCylinder_app_one _ _ hP _).trans (congrArg SemifreePair.edge m₁))
    (pairCylinder_proj_one _ _ hP _)

/-- Endomorphisms at the end that agree after squares with one at the start agree. -/
theorem comp_eq_of_squares {𝒳 : Type*} [Category 𝒳] {x₀ x₁ z w₀ w₁ g₀ g₁ A B C : 𝒳}
    {a₁ : x₀ ⟶ x₁} {e₁ : x₁ ⟶ g₁} [IsIso e₁] {γ : g₀ ⟶ g₁} {γ₀ : g₀ ⟶ g₀} {γ₁ : g₁ ⟶ g₁}
    {w : w₀ ⟶ w₁} {Xk : z ⟶ z} {Y : A ⟶ A} {u : A ⟶ B} {Rm : B ⟶ B} {Z : C ⟶ C}
    (p₀ : x₀ = w₀) (p₁ : w₁ = g₀) (hcomp : a₁ ≫ e₁ = eqToHom p₀ ≫ w ≫ eqToHom p₁ ≫ γ)
    (kx : z = x₁) (hX : Xk ≫ eqToHom kx ≫ e₁ = eqToHom kx ≫ e₁ ≫ γ₁)
    (hnat : γ₀ ≫ γ = γ ≫ γ₁) (q₀ : w₀ = A) (q₁ : B = w₁) (hw : w = eqToHom q₀ ≫ u ≫ eqToHom q₁)
    (r₀ : g₀ = B) (r₁ : B = g₀) (hγ : γ₀ = eqToHom r₀ ≫ Rm ≫ eqToHom r₁)
    (h0 : Y ≫ u = u ≫ Rm) (h₀ : x₀ = A) (h₁ : x₁ = C)
    (hsq : (eqToHom h₀ ≫ Y ≫ eqToHom h₀.symm) ≫ a₁ =
      a₁ ≫ eqToHom h₁ ≫ Z ≫ eqToHom h₁.symm) :
    a₁ ≫ eqToHom kx.symm ≫ Xk ≫ eqToHom kx = a₁ ≫ eqToHom h₁ ≫ Z ≫ eqToHom h₁.symm := by
  subst kx p₀ p₁ q₀ q₁ h₁
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hcomp hX hw hγ hsq ⊢
  rw [← hsq, ← cancel_mono e₁, Category.assoc, hX, reassoc_of% hcomp, ← hnat, hγ, hw]
  simp only [Category.assoc]
  rw [hcomp, hw, reassoc_of% h0]

/-- Over a strongly cocartesian arrow maps of the fibre are determined. -/
theorem eq_of_comp_map_eq {𝒮 𝒳 A : Type*} [Category 𝒮] [Category 𝒳] [Category A] {π : 𝒳 ⥤ 𝒮}
    {R₀ R : 𝒮} {ι : A ⥤ 𝒳} (hι : π.IsFibreModel R ι) (θ : R₀ ⟶ R) {x y : 𝒳} (a : x ⟶ y)
    [π.IsStronglyCocartesian θ a] {z : A} (i : y = ι.obj z) {f g : z ⟶ z}
    (h : a ≫ eqToHom i ≫ ι.map f ≫ eqToHom i.symm = a ≫ eqToHom i ≫ ι.map g ≫ eqToHom i.symm) :
    f = g := by
  subst i
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
  exact hι.map_injective (@Functor.IsStronglyCocartesian.ext _ _ _ _ π _ _ _ _ θ a _ _ _ (𝟙 R)
    (ι.map f) (ι.map g) (hι.isHomLift f) (hι.isHomLift g) h)

/-- The image of a conjugate. -/
theorem conj_map_eq {A A' 𝒳 : Type*} [Category A] [Category A'] [Category 𝒳] {K : A ⥤ 𝒳}
    {W : A' ⥤ A} {O : A' ⥤ 𝒳} (hO : W ⋙ K = O) {x : A'} {z : A} (h : W.obj x = z) (f : x ⟶ x)
    {y : 𝒳} (i : y = K.obj z) :
    eqToHom i ≫ K.map (eqToHom h.symm ≫ W.map f ≫ eqToHom h) ≫ eqToHom i.symm =
      eqToHom (i.trans ((congrArg K.obj h).symm.trans (Functor.congr_obj hO x))) ≫ O.map f ≫
        eqToHom (i.trans ((congrArg K.obj h).symm.trans (Functor.congr_obj hO x))).symm := by
  subst hO h i
  simp

variable {r : J ⥤ CommAlgCat.{u} k} {F : J ⥤ SemifreeAlgebraMaps k}
  (π : F ⋙ inducedFunctor _ ⟶ r ⋙ degreeZeroAlgebras k)
  (h₀ : ι₀ ≫ H = CoherentNerve.nerveToCoherent (F ⋙ algebraConstantForms k))
  {g₁ : nerve J ⟶ DGAlgebra k} (h₁ : ι₁ ≫ H = g₁)
  {G : nerve (IndexedModule r) ⊗ Δ[1] ⟶ moduleFamily k}
  (hG : G ≫ moduleFamilyProj k =
    lift (nerveMap (IndexedModule.proj r) ▷ Δ[1] ≫ H) (SSet.const (NFin.pt.{u + 1} 1)))
  (hG₀ : ι₀ ≫ G = DGModulePair.sectionMap (IndexedModule.toPair π))
  {B : Type (u + 1)} [Category.{0} B] (e : B ⥤ J)

omit [CharZero k] in
include hG₀ in
/-- The pushed maps at the start are the resolved maps. -/
theorem exists_map_start [Algebra ℚ k] (j : J)
    (hv : (cylinderBase H).app (op ⦋0⦌) (nerveEquiv.symm (j, ULift.up 0)) = algebraVertex (F.obj j))
    {M N : ModuleCat.{u} (r.obj j)} (f : M ⟶ N) :
    let φ := CategoryTheory.Prod.sectL (IndexedModule r) (ULift.up.{u + 1} (0 : Fin 2)) ⋙
      cylinderFunctor hG
    let O := mapHo (cylinderAlgebraFibre (F.obj j) (j, ULift.up 0) hv)
    ∃ (h : φ.obj ((IndexedModule.ofModuleAt j).obj M) =
        O.obj (SSet.hoObj (moduleObject _ (IndexedModule.resolvedModule π j M))))
      (h' : O.obj (SSet.hoObj (moduleObject _ (IndexedModule.resolvedModule π j N))) =
        φ.obj ((IndexedModule.ofModuleAt j).obj N)),
      φ.map ((IndexedModule.ofModuleAt j).map f) = eqToHom h ≫ O.map (hoClass (R := F.obj j)
        (homClass (homCycleOfHom (IndexedModule.resolvedHom π f)))) ≫ eqToHom h' := by
  refine exists_map_eq_cylinderAlgebraFibre (F.obj j) (j, ULift.up 0) hv (toCylinder hG)
    (IndexedModule.resolvedHom π f) ((CategoryTheory.Prod.sectL _
      (ULift.up.{u + 1} (0 : Fin 2))).map ((IndexedModule.ofModuleAt j).map f)) ?_ ?_
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app (toCylinder_fst hG) (op ⦋1⦌)) _).trans ?_
    have he : (ι₀ (X := nerve (IndexedModule r))).app (op ⦋1⦌)
        (ComposableArrows.mk₁ ((IndexedModule.ofModuleAt j).map f)) =
        (nerveCylinderIso (IndexedModule r)).hom.app (op ⦋1⦌) (nerve.edgeMk
          ((CategoryTheory.Prod.sectL (IndexedModule r) (ULift.up.{u + 1} (0 : Fin 2))).map
            ((IndexedModule.ofModuleAt j).map f))).edge :=
      Prod.ext (ComposableArrows.ext₁ rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm)
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
    refine Eq.trans (congrArg (G.app (op ⦋1⦌)) he.symm :
      _ = (ι₀ ≫ G).app (op ⦋1⦌) (ComposableArrows.mk₁ ((IndexedModule.ofModuleAt j).map f))) ?_
    refine ((ConcreteCategory.congr_hom (NatTrans.congr_app hG₀ (op ⦋1⦌))
      (ComposableArrows.mk₁ ((IndexedModule.ofModuleAt j).map f))).trans
        (DGModulePair.sectionMap_app_one _ _)).trans ?_
    rw [← IndexedModule.resolvedMap_ofModuleAt π f]
    exact congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌))
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  · refine (ConcreteCategory.congr_hom
      (NatTrans.congr_app (toCylinder_proj hG) (op ⦋1⦌)) _).trans ?_
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

include h₀ hG₀ in
/-- **At the end the scalars of the unit are the images of the cycles of the models**: in the
modules over an algebra of the family, a scalar that corresponds to the value of a cycle of the
model is multiplication by the image of the cycle along the edge of the homotopy. -/
theorem exists_algebraMap_scalars [Algebra ℚ k]
    (e₁ : CategoryTheory.Prod.sectL J (ULift.up 1) ⋙
        cylinderFunctor (unitSection_comp_moduleFamilyProj H) ≅
      IndexedModule.ringSection r ⋙ CategoryTheory.Prod.sectL _ (ULift.up 1) ⋙ cylinderFunctor hG)
    (hcomp : ∀ j, (cylinderFunctor (unitSection_comp_moduleFamilyProj H)).map (cylinderArrow J j) ≫
        e₁.hom.app j =
      eqToHom (Functor.congr_obj (sectL_zero_cylinderFunctor_unit π h₀) j) ≫
        (nerveHoFunctor (unitPairMap₀ π h₀)).map (cylinderArrow J j) ≫
          eqToHom (Functor.congr_obj (sectL_one_unitPairMap₀ π h₀ hG hG₀) j) ≫
            (cylinderFunctor hG).map
              (cylinderArrow (IndexedModule r) ((IndexedModule.ringSection r).obj j)))
    (b : B) (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
    (hR : algebraVertex R = (nerveMapOfSmallHom.{u + 1, u + 1} e ≫ g₁).app (op ⦋0⦌)
      (nerveEquiv.symm b))
    (ω : moduleCategory R ⟶ (InfinityCat.fibre
      (levelProj (nerveMapOfSmallHom.{u + 1, u + 1} e ≫ g₁)) (nerveEquiv.symm b) : SSet.{u + 1}))
    (hω : ω ≫ (InfinityCat.fibre (levelProj (nerveMapOfSmallHom.{u + 1, u + 1} e ≫ g₁))
        (nerveEquiv.symm b)).ι ≫ familyOver.toTotal (moduleFamilyProj k)
          (nerveMapOfSmallHom.{u + 1, u + 1} e ≫ g₁) (NFin.pt.{u + 1} 1) = moduleCategoryIncl R) :
    let g := nerveMapOfSmallHom.{u + 1, u + 1} e ≫ g₁
    let O := HomotopyCategory.mk (V := (truncation 2).obj
      (InfinityCat.fibre (levelProj g) (nerveEquiv.symm b) : SSet.{u + 1})) (unitFibre g b)
    ∃ f : (F.obj (e.obj b)).1 ⟶ R.1,
      (algebraEdge (R := F.obj (e.obj b)) (S := R) f).edge = (cylinderBase H).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (cylinderArrow J (e.obj b))) ∧
      ∃ hO : (mapHo ω).obj (SSet.hoObj (unitObject R)) = O,
        ∀ (a : CommDGAlgCat.zeroCycles (F.obj (e.obj b)).1) (s : End O),
          (mapHo (toCylinderEnd (endBase_cylinderBase e h₁))).map
              ((fibreι (levelProj g) b).map s) ≫
              eqToHom (Functor.congr_obj (nerveHoFunctor_levelUnitSection h₁ e) b) ≫
                e₁.hom.app (e.obj b) =
            eqToHom (Functor.congr_obj (nerveHoFunctor_levelUnitSection h₁ e) b) ≫
              e₁.hom.app (e.obj b) ≫
                (CategoryTheory.Prod.sectL _ (ULift.up 1) ⋙ cylinderFunctor hG).map
                  ((IndexedModule.ofModuleAt (e.obj b)).map (SupportConditions.pointHom
                    (M := ModuleCat.of (r.obj (e.obj b)) (r.obj (e.obj b)))
                    ((π.app (e.obj b)).hom.toAlgHom a.1 : (r.obj (e.obj b) : Type u)))) →
          s = eqToHom hO.symm ≫ (mapHo ω).map (scalarEnd
            (CommDGAlgCat.toZeroHomology R.1 (CommDGAlgCat.zeroCyclesMap f a))
              (SSet.hoObj (unitObject R))) ≫ eqToHom hO := by
  intro g O
  have := quasicategory_dgAlgebra k
  have := quasicategory_cylinderFamily H
  let hg := endBase_cylinderBase e h₁
  let j := e.obj b
  let hU := unitSection_comp_moduleFamilyProj H
  have hv₀ := cylinderBase_zero h₀ j
  have hv₁ : (cylinderBase H).app (op ⦋0⦌) (nerveEquiv.symm
      ((j, ULift.up 1) : J × ULift.{u + 1} (Fin 2))) = algebraVertex R :=
    (app_vertex_eq_cylinderBase hg b).symm.trans hR.symm
  let E := (nerve.edgeMk (cylinderArrow J j)).map (cylinderBase H)
  obtain ⟨f, hf⟩ := exists_algebraEdge_eq (R := F.obj j) (S := R)
    (Edge.mk E.edge (E.src_eq.trans hv₀) (E.tgt_eq.trans hv₁))
  have hO : (mapHo ω).obj (SSet.hoObj (unitObject R)) = O := by
    refine congrArg HomotopyCategory.mk (Subtype.ext ?_)
    refine app_ext_of_isPullback familyOver.isPullback ?_ ?_
    · refine (ConcreteCategory.congr_hom (NatTrans.congr_app hω (op ⦋0⦌)) (unitObject R)).trans ?_
      refine Eq.trans ?_ ((ConcreteCategory.congr_hom
        (NatTrans.congr_app (levelUnitSection_toTotal g) (op ⦋0⦌)) (nerveEquiv.symm b)).trans
          (congrArg ((unitSection k).app (op ⦋0⦌)) hR.symm)).symm
      exact (CoherentNerve.eq_vertexOf_obj (C := (moduleTuples k).Obj) (unitObject R).1.1).trans
        (CoherentNerve.eq_vertexOf_obj (C := (moduleTuples k).Obj)
          ((unitSection k).app (op ⦋0⦌) (algebraVertex R))).symm
    · exact ((vertex_mem_fibre_iff _ _ _).1 (ω.app (op ⦋0⦌) (unitObject R)).2).trans
        ((vertex_mem_fibre_iff _ _ _).1 (unitFibre g b).2).symm
  refine ⟨f, hf, hO, fun a s hs => ?_⟩
  obtain ⟨s₀, hs₀, -⟩ := exists_scalarHom a (SemifreeModule.unit (F.obj j).1.obj)
  obtain ⟨s₁, hs₁, hs₁'⟩ := exists_scalarHom (CommDGAlgCat.zeroCyclesMap f a)
    (SemifreeModule.unit R.1.obj)
  obtain ⟨i₀, i₁, hsq⟩ := exists_scalar_square f hf hv₀ hv₁ a.1 s₀ hs₀ s₁ hs₁
  obtain ⟨q₀, q₁, hw⟩ := exists_map_eq_cylinderAlgebraFibre (F.obj j) (j, ULift.up 0) hv₀
    (unitPairMap₀ π h₀) (IndexedModule.unitToResolved π j) (cylinderArrow J j)
    (unitPairMap₀_cylinderArrow π h₀ j)
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (unitPairMap₀_proj π h₀) (op ⦋1⦌))
      (nerve.edgeMk (cylinderArrow J j)).edge).trans (ComposableArrows.ext₁
        (G := ComposableArrows.mk₁ (𝟙 (j, ULift.up 0))) rfl rfl
          ((Category.id_comp _).trans (Category.comp_id _)).symm))
  obtain ⟨r₀, r₁, hγ⟩ := exists_map_start π hG hG₀ j hv₀ (SupportConditions.pointHom
    (M := ModuleCat.of (r.obj j) (r.obj j)) ((π.app j).hom.toAlgHom a.1 : (r.obj j : Type u)))
  have h0 := ((mapHo (cylinderAlgebraFibre (F.obj j) (j, ULift.up 0) hv₀)).map_comp _ _).symm.trans
    ((congrArg (mapHo (cylinderAlgebraFibre (F.obj j) (j, ULift.up 0) hv₀)).map
      (IndexedModule.hoClass_scalar_unitToResolved π j a s₀ hs₀)).trans (Functor.map_comp _ _ _))
  have hnat := ((cylinderFunctor hG).map_comp _ _).symm.trans
    ((congrArg (cylinderFunctor hG).map ((cylinderTrans (IndexedModule r)).naturality
      ((IndexedModule.ofModuleAt j).map (SupportConditions.pointHom
        (M := ModuleCat.of (r.obj j) (r.obj j))
        ((π.app j).hom.toAlgHom a.1 : (r.obj j : Type u)))))).trans
          ((cylinderFunctor hG).map_comp _ _))
  have kx : (fibreι (levelProj g) b ⋙ mapHo (toCylinderEnd hg)).obj O =
      (cylinderFunctor hU).obj (j, ULift.up 1) :=
    Functor.congr_obj (nerveHoFunctor_levelUnitSection h₁ e) b
  have main := @comp_eq_of_squares _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e₁.app j).isIso_hom _ _ _ _ _ _ _ _
    _ _ _ (hcomp j) kx hs hnat q₀ q₁ hw r₀ r₁ hγ h0 i₀ i₁ hsq
  have hΩ : mapHo ω ⋙ (fibreι (levelProj g) b ⋙ mapHo (toCylinderEnd hg)) =
      mapHo (cylinderAlgebraFibre R (j, ULift.up 1) hv₁) := by
    rw [fibreι, ← mapHo_comp, ← mapHo_comp]
    refine congrArg mapHo (cylinderFamily_hom_ext ?_ ?_)
    · rw [cylinderAlgebraFibre_fst, Category.assoc, Category.assoc, toCylinderEnd_fst]
      exact hω
    · rw [cylinderAlgebraFibre_proj, Category.assoc, Category.assoc, toCylinderEnd_proj]
      refine (congrArg (ω ≫ ·) ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ endBase e) (fibre_ι_comp (levelProj g) _)).trans
          ((SSet.const_comp _ _).trans (congrArg SSet.const (endBase_app_vertex e b)))))).trans ?_
      exact SSet.comp_const _ _
  have := isStronglyCocartesian_cylinderArrow hU j (by
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    exact isCoCartesianEdge_unitSection _)
  refine eq_of_comp_map_eq (isFibreModel_toCylinderEnd hg b)
    (((𝟭 J).prod (𝟭 (ULift.{u + 1} (Fin 2)))).map (cylinderArrow J j))
    ((cylinderFunctor hU).map (cylinderArrow J j)) kx.symm (main.trans (congrArg (_ ≫ ·) ?_))
  refine Eq.trans ?_ (conj_map_eq hΩ hO _ kx.symm).symm
  exact congrArg (fun t => eqToHom _ ≫ (mapHo (cylinderAlgebraFibre R (j, ULift.up 1) hv₁)).map t ≫
    eqToHom _) hs₁'

end DerivedGeometry
