import Canon.Lemmas.DerivedGeometry.DGModule.Cells
import Canon.Lemmas.DerivedGeometry.LinearColimit.DiagramComplex

/-!
# Functoriality of the complex of a diagram in the shape

A map of shapes pushes the elements over the simplices of the source to elements over their
images. This commutes with the operators, so gives a map of the normalised complexes. For a
monomorphism it sends generators to generators.

* `DerivedGeometry.diagramComplexMap`: the map of complexes, with
  `DerivedGeometry.diagramComplexMap_id` and `DerivedGeometry.diagramComplexMap_comp`.
* `DerivedGeometry.diagramComplexMap_eq_mapBasis`: the case of a monomorphism.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialObject

noncomputable section

namespace DerivedGeometry

variable {𝔄 : Type} [Category.{u} 𝔄] {K L : SSet.{u}} (p : K ⟶ nerve 𝔄) {k : Type u}
  [Field k] (W : 𝔄 ⥤ ModuleCat.{u} k) (g : L ⟶ K)

/-- A simplex and a basis element, pushed along a map of shapes. -/
def diagramPushBasis (d : SimplexCategoryᵒᵖ) (i : DiagramBasis (g ≫ p) W d) :
    DiagramBasis p W d :=
  ⟨g.app d i.1, i.2⟩

/-- The elements pushed along a map of shapes. -/
def diagramPush (d : SimplexCategoryᵒᵖ) :
    (DiagramBasis (g ≫ p) W d →₀ k) →ₗ[k] DiagramBasis p W d →₀ k :=
  Finsupp.lmapDomain k k (diagramPushBasis p W g d)

theorem diagramPush_incl (d : SimplexCategoryᵒᵖ) (σ : L.obj d)
    (v : (firstModules (g ≫ p) W).obj (L.elementsMk d σ)) :
    diagramPush p W g d (diagramModuleIncl (g ≫ p) W (L.elementsMk d σ) v) =
      diagramModuleIncl p W (K.elementsMk d (g.app d σ)) v :=
  (Finsupp.mapDomain_comp (v := (Module.Free.chooseBasis k _).repr v)).symm

/-- Pushing commutes with the operators. -/
theorem diagramPush_map {d e : SimplexCategoryᵒᵖ} (θ : d ⟶ e)
    (a : DiagramBasis (g ≫ p) W d →₀ k) :
    diagramPush p W g e (diagramModuleMap (g ≫ p) W θ a) =
      diagramModuleMap p W θ (diagramPush p W g d a) := by
  suffices h : diagramPush p W g e ∘ₗ diagramModuleMap (g ≫ p) W θ =
      diagramModuleMap p W θ ∘ₗ diagramPush p W g d from LinearMap.congr_fun h a
  refine diagramChains_hom_ext (g ≫ p) W fun σ v => ?_
  simp only [LinearMap.comp_apply]
  refine (congrArg (diagramPush p W g e) (diagramModuleMap_incl (g ≫ p) W
    (CategoryOfElements.homMk (L.elementsMk d σ) (L.elementsMk e (L.map θ σ)) θ rfl) v)).trans ?_
  refine (diagramPush_incl p W g e _ _).trans ?_
  refine Eq.trans ?_ (congrArg (diagramModuleMap p W θ) (diagramPush_incl p W g d σ v)).symm
  exact (diagramModuleMap_incl p W (CategoryOfElements.homMk (K.elementsMk d (g.app d σ))
    (K.elementsMk e (g.app e (L.map θ σ))) θ (NatTrans.naturality_apply g θ σ).symm) v).symm

theorem diagramPush_diagramD {n : ℕ} (a : DiagramBasis (g ≫ p) W (op ⦋n + 1⦌) →₀ k) :
    diagramPush p W g (op ⦋n⦌) (diagramD (g ≫ p) W n a) =
      diagramD p W n (diagramPush p W g (op ⦋n + 1⦌) a) := by
  rw [diagramD_apply, diagramD_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, diagramPush_map]

/-- The map on nondegenerate simplices. -/
def diagramCellPush (n : ℕ) :
    (DiagramModuleCell (g ≫ p) W n →₀ k) →ₗ[k] DiagramModuleCell p W n →₀ k :=
  diagramProj p W n ∘ₗ diagramPush p W g (op ⦋n⦌) ∘ₗ diagramSect (g ≫ p) W n

theorem diagramCellPush_proj {n : ℕ} (a : DiagramBasis (g ≫ p) W (op ⦋n⦌) →₀ k) :
    diagramCellPush p W g n (diagramProj (g ≫ p) W n a) =
      diagramProj p W n (diagramPush p W g (op ⦋n⦌) a) := by
  suffices h : (diagramProj p W n ∘ₗ diagramPush p W g (op ⦋n⦌)) ∘ₗ
      (diagramSect (g ≫ p) W n ∘ₗ diagramProj (g ≫ p) W n) =
        diagramProj p W n ∘ₗ diagramPush p W g (op ⦋n⦌) from LinearMap.congr_fun h a
  refine diagramChains_hom_ext (g ≫ p) W fun σ v => ?_
  simp only [LinearMap.comp_apply]
  by_cases h : σ ∈ L.degenerate n
  · rw [diagramProj_incl_eq_zero (g ≫ p) W h v, map_zero, map_zero, map_zero]
    refine Eq.symm ((congrArg (diagramProj p W n) (diagramPush_incl p W g _ σ v)).trans ?_)
    exact diagramProj_incl_eq_zero p W (SSet.degenerate_app_apply h g) v
  · rw [diagramSect_proj_incl (g ≫ p) W h]

theorem diagramCellPush_diagramCellD {n : ℕ} (z : DiagramModuleCell (g ≫ p) W (n + 1) →₀ k) :
    diagramCellPush p W g n (diagramCellD (g ≫ p) W n z) =
      diagramCellD p W n (diagramCellPush p W g (n + 1) z) := by
  refine (diagramCellPush_proj p W g _).trans ?_
  rw [LinearMap.comp_apply, diagramPush_diagramD]
  exact (diagramCellD_proj p W _).symm

/-- The extension of a family on a multiple of a generator. -/
theorem SemifreeModule.extend_single_apply {A : DGAlgCat.{u} k} (M : SemifreeModule A)
    (N : DGModule A) (v : M.basis → N.carrier) (i : M.basis) (c : A.carrier) :
    M.extend N v (Finsupp.single i c) = c • v i :=
  Finsupp.linearCombination_single _ _ _

/-- A family of linear maps in each dimension extends to the combinations of the simplices. -/
theorem extend_diagramComplexIncl {M : SSet.{u}} (q : M ⟶ nerve 𝔄) {n : ℕ}
    (f : ∀ m, (DiagramModuleCell q W m →₀ k) →ₗ[k] DiagramModuleCell p W m →₀ k)
    (z : DiagramModuleCell q W n →₀ k) :
    (diagramComplex q W).extend (diagramComplex p W).toDGModule
        (fun i => diagramComplexIncl p W i.1 (f i.1 (Finsupp.single i.2 1)))
        (diagramComplexIncl q W n z) =
      diagramComplexIncl p W n (f n z) := by
  let E := (diagramComplex q W).extend (diagramComplex p W).toDGModule
    (fun i => diagramComplexIncl p W i.1 (f i.1 (Finsupp.single i.2 1)))
  suffices h : E.toAddMonoidHom.comp (diagramComplexIncl q W n) =
      (diagramComplexIncl p W n).comp (f n).toAddMonoidHom from DFunLike.congr_fun h z
  refine Finsupp.addHom_ext fun i c => ?_
  refine (congrArg E (Finsupp.mapDomain_single (f := diagramGenerator q W n))).trans ?_
  refine ((diagramComplex q W).extend_single_apply (diagramComplex p W).toDGModule
    _ ⟨n, i⟩ c).trans ?_
  refine Eq.trans ?_ (congrArg (fun w => diagramComplexIncl p W n (f n w))
    (Finsupp.smul_single_one i c))
  refine Eq.trans ?_ (congrArg (diagramComplexIncl p W n) ((f n).map_smul c _).symm)
  exact (Finsupp.mapDomain_smul c _).symm

/-- The map of normalised complexes of a map of shapes. -/
def diagramComplexMap :
    (diagramComplex (g ≫ p) W).toDGModule ⟶ (diagramComplex p W).toDGModule :=
  (diagramComplex (g ≫ p) W).lift
    (fun i => diagramComplexIncl p W i.1 (diagramCellPush p W g i.1 (Finsupp.single i.2 1)))
    (fun i => diagramComplexIncl_mem p W i.1 _)
    (by
      rintro ⟨n, i⟩
      cases n with
      | zero =>
        refine (d_diagramComplexIncl_zero p W _).trans (Eq.symm ?_)
        exact map_zero _
      | succ n =>
        refine (d_diagramComplexIncl p W _).trans (Eq.symm ?_)
        refine (extend_diagramComplexIncl p W (g ≫ p) (diagramCellPush p W g) _).trans ?_
        rw [diagramCellPush_diagramCellD])

theorem diagramComplexMap_incl {n : ℕ} (z : DiagramModuleCell (g ≫ p) W n →₀ k) :
    (diagramComplexMap p W g).toLinearMap (diagramComplexIncl (g ≫ p) W n z) =
      diagramComplexIncl p W n (diagramCellPush p W g n z) :=
  extend_diagramComplexIncl p W (g ≫ p) (diagramCellPush p W g) z

theorem diagramComplexMap_gen (i : DiagramGenerator (g ≫ p) W) :
    (diagramComplexMap p W g).toLinearMap ((diagramComplex (g ≫ p) W).gen i).val =
      diagramComplexIncl p W i.1 (diagramCellPush p W g i.1 (Finsupp.single i.2 1)) :=
  (diagramComplex (g ≫ p) W).lift_gen _ _ _ i

theorem diagramCellPush_comp {M : SSet.{u}} (h : M ⟶ L) {n : ℕ}
    (z : DiagramModuleCell (h ≫ g ≫ p) W n →₀ k) :
    diagramCellPush p W g n (diagramCellPush (g ≫ p) W h n z) =
      diagramCellPush p W (h ≫ g) n z := by
  refine (diagramCellPush_proj p W g _).trans ?_
  exact congrArg (diagramProj p W n) ((Finsupp.mapDomain_comp
    (v := diagramSect (h ≫ g ≫ p) W n z)).symm.trans rfl)

theorem diagramComplexMap_comp {M : SSet.{u}} (h : M ⟶ L) :
    diagramComplexMap (g ≫ p) W h ≫ diagramComplexMap p W g =
      diagramComplexMap p W (h ≫ g) := by
  refine SemifreeModule.hom_ext (M := diagramComplex (h ≫ g ≫ p) W) fun i => ?_
  refine (congrArg (diagramComplexMap p W g).toLinearMap
    (diagramComplexMap_gen (g ≫ p) W h i)).trans ?_
  refine (diagramComplexMap_incl p W g _).trans ?_
  rw [diagramCellPush_comp]
  exact (diagramComplexMap_gen p W (h ≫ g) i).symm

theorem diagramComplexMap_id : diagramComplexMap p W (𝟙 K) = 𝟙 _ := by
  refine SemifreeModule.hom_ext (M := diagramComplex p W) fun i => ?_
  refine (diagramComplexMap_gen p W (𝟙 K) i).trans ?_
  have h : diagramCellPush p W (𝟙 K) i.1 (Finsupp.single i.2 1) = Finsupp.single i.2 1 := by
    refine (congrArg (diagramProj p W i.1) ?_).trans
      (LinearMap.congr_fun (diagramProj_diagramSect p W i.1) _)
    exact Finsupp.mapDomain_id
  rw [h]
  exact Finsupp.mapDomain_single

section Mono

variable [Mono g]

/-- Under a monomorphism nondegenerate simplices stay nondegenerate. -/
def diagramGeneratorPush (i : DiagramGenerator (g ≫ p) W) : DiagramGenerator p W :=
  ⟨i.1, diagramPushBasis p W g _ i.2.1, (SSet.nonDegenerate_iff_of_mono g i.2.1.1).2 i.2.2⟩

theorem injective_diagramGeneratorPush : Function.Injective (diagramGeneratorPush p W g) := by
  rintro ⟨n, ⟨σ, b⟩, hσ⟩ ⟨m, ⟨τ, c⟩, hτ⟩ h
  obtain rfl : n = m := congrArg Sigma.fst h
  have h' := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
  obtain rfl : σ = τ :=
    ((CategoryTheory.mono_iff_injective (g.app (op ⦋n⦌))).1 inferInstance (congrArg Sigma.fst h'))
  obtain rfl : b = c := eq_of_heq (Sigma.mk.inj_iff.1 h').2
  rfl

theorem diagramComplexMap_gen_mono (i : DiagramGenerator (g ≫ p) W) :
    (diagramComplexMap p W g).toLinearMap ((diagramComplex (g ≫ p) W).gen i).val =
      ((diagramComplex p W).gen (diagramGeneratorPush p W g i)).val := by
  refine (diagramComplexMap_gen p W g i).trans ?_
  have h : diagramCellPush p W g i.1 (Finsupp.single i.2 1) =
      Finsupp.single (diagramGeneratorPush p W g i).2 (1 : k) := by
    refine (congrArg (diagramProj p W i.1) ((congrArg (diagramPush p W g _)
      Finsupp.mapDomain_single).trans Finsupp.mapDomain_single)).trans ?_
    refine Eq.trans ?_ (LinearMap.congr_fun (diagramProj_diagramSect p W i.1) _)
    refine congrArg (diagramProj p W i.1) ?_
    exact (Finsupp.mapDomain_single (f := Subtype.val)
      (a := (diagramGeneratorPush p W g i).2) (b := (1 : k))).symm
  rw [h]
  exact Finsupp.mapDomain_single

theorem diagramDifferential_push (i : DiagramGenerator (g ≫ p) W) :
    (diagramComplex p W).differential (diagramGeneratorPush p W g i) =
      Finsupp.mapDomain (diagramGeneratorPush p W g)
        ((diagramComplex (g ≫ p) W).differential i) := by
  refine ((diagramComplex p W).d_gen _).symm.trans ?_
  refine (congrArg (diagramComplex p W).toDGModule.d
    (diagramComplexMap_gen_mono p W g i).symm).trans
    (((diagramComplexMap p W g).map_d _).symm.trans ?_)
  refine (congrArg (diagramComplexMap p W g).toLinearMap
    ((diagramComplex (g ≫ p) W).d_gen i)).trans ?_
  refine ((diagramComplex (g ≫ p) W).apply_eq_extend _ _).trans ?_
  exact (congrArg (fun v => (diagramComplex (g ≫ p) W).extend (diagramComplex p W).toDGModule v
    ((diagramComplex (g ≫ p) W).differential i)) (funext (diagramComplexMap_gen_mono p W g))).trans
      (SemifreeModule.extend_gen_comp (M := diagramComplex (g ≫ p) W) (M' := diagramComplex p W)
        (diagramGeneratorPush p W g) _)

/-- Along a monomorphism the map of complexes is given by the map of generators. -/
theorem diagramComplexMap_eq_mapBasis :
    diagramComplexMap p W g = SemifreeModule.mapBasis (M := diagramComplex (g ≫ p) W)
      (M' := diagramComplex p W) (diagramGeneratorPush p W g) (fun _ => rfl)
      (diagramDifferential_push p W g) :=
  SemifreeModule.hom_ext (M := diagramComplex (g ≫ p) W) fun i =>
    (diagramComplexMap_gen_mono p W g i).trans
      (SemifreeModule.mapBasis_gen (M := diagramComplex (g ≫ p) W) (M' := diagramComplex p W)
        (diagramGeneratorPush p W g) (fun _ => rfl) (diagramDifferential_push p W g) i).symm

end Mono

end DerivedGeometry
