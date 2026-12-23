import Canon.AlgebraicTopology.Chromatic.HopkinsMiller
import Canon.Lemmas.ComplementaryLemmas.TotTower.Skeleton
import Canon.Lemmas.ComplementaryLemmas.TotTower.Convergence
import Canon.Lemmas.ComplementaryLemmas.TotTower.FirstDifferential
import Canon.Lemmas.ComplementaryLemmas.TotTower.NonzeroDifferential

open CategoryTheory Limits Opposite Simplicial MonoidalCategory
open SimplexCategory (Truncated)

namespace HopkinsMillerSanity

universe w₁ w v u u₁ v₁ u₂ v₂

section Skeleta

/-- For spaces (`T = ×`, `D = Δ^•`), `|X|_k` is `Sk_k|X|` of `realizationSkeleton`.
Catalogue: ht-con-skeletal-filtration-2. -/
theorem skeletalRealization_topCat (k : ℕ) (X : SimplicialObject TopCat.{u}) :
    SimplicialObject.skeletalRealization (curriedTensor TopCat.{u}) SimplexCategory.toTop.{u} k X =
      (SimplicialObject.realizationSkeleton k).obj X :=
  rfl

/-- For spaces, `|X|_k ⟶ |X|` is `realizationSkeletonι`.
Catalogue: ht-con-skeletal-filtration-2. -/
theorem skeletalRealizationι_topCat (k : ℕ) (X : SimplicialObject TopCat.{u}) :
    SimplicialObject.skeletalRealizationι (curriedTensor TopCat.{u}) SimplexCategory.toTop.{u} k X =
      SimplicialObject.realizationSkeletonι k X :=
  rfl

/-- For spaces, `|X|_k ⟶ |X|_{k+1}` is `realizationSkeletonMap`.
Catalogue: ht-con-skeletal-filtration-2. -/
theorem skeletalRealizationMap_topCat (k : ℕ) (X : SimplicialObject TopCat.{u}) :
    SimplicialObject.skeletalRealizationMap (curriedTensor TopCat.{u}) SimplexCategory.toTop.{u} k
      X = SimplicialObject.realizationSkeletonMap k X :=
  rfl

/-- The filtration is compatible: `|X|_k ⟶ |X|_{k+1} ⟶ |X|` is `|X|_k ⟶ |X|`.
Catalogue: ht-con-skeletal-filtration-2. -/
theorem skeletalRealizationMap_comp_ι {M : Type u₁} [Category.{v₁} M] {W : Type u₂}
    [Category.{v₂} W] (T : M ⥤ W ⥤ M) (D : SimplexCategory ⥤ W) (k : ℕ) (X : SimplicialObject M)
    [HasCoend (functorTensorProductDiagram T ((SimplicialObject.truncation k).obj X)
      (Truncated.inclusion k ⋙ D))]
    [HasCoend (functorTensorProductDiagram T ((SimplicialObject.truncation (k + 1)).obj X)
      (Truncated.inclusion (k + 1) ⋙ D))]
    [HasCoend (functorTensorProductDiagram T X D)] :
    SimplicialObject.skeletalRealizationMap T D k X ≫
        SimplicialObject.skeletalRealizationι T D (k + 1) X =
      SimplicialObject.skeletalRealizationι T D k X :=
  coend.hom_ext fun j ↦ by
    simp only [SimplicialObject.skeletalRealizationMap, SimplicialObject.skeletalRealizationι]
    erw [reassoc_of% coend.ι_desc, coend.ι_desc, coend.ι_desc]; rfl

end Skeleta

section Tot

variable {M : Type u₁} [Category.{v₁} M] {W : Type u₂} [Category.{v₂} W]

/-- The bottom of the Tot tower: `Tot⁰ Y ≅ P(D⁰, Y⁰)` (for spaces, `map(Δ⁰, Y⁰) ≅ Y⁰`).
Catalogue: ht-con-tot-tower-totalization-tower-of-a-cosimplicial-space. -/
theorem nonempty_totalizationStage_zero_iso (P : Wᵒᵖ ⥤ M ⥤ M) (D : SimplexCategory ⥤ W)
    (Y : SimplexCategory ⥤ M)
    [HasEnd (functorCotensorProductDiagram P (Truncated.inclusion 0 ⋙ D)
      (Truncated.inclusion 0 ⋙ Y))] :
    Nonempty (CosimplicialObject.totalizationStage P D 0 Y ≅
      (P.obj (op (D.obj ⦋0⦌))).obj (Y.obj ⦋0⦌)) := by
  have hj : ∀ j : Truncated 0, j = ⟨⦋0⦌, le_rfl⟩ := fun ⟨a, ha⟩ ↦ by
    congr
    exact SimplexCategory.ext (Nat.le_zero.mp ha)
  have hf : ∀ g : (⟨⦋0⦌, le_rfl⟩ : Truncated 0) ⟶ ⟨⦋0⦌, le_rfl⟩, g = 𝟙 _ := fun g ↦
    ObjectProperty.hom_ext _ (SimplexCategory.isTerminalZero.hom_ext _ _)
  set F := functorCotensorProductDiagram P (Truncated.inclusion 0 ⋙ D) (Truncated.inclusion 0 ⋙ Y)
  refine ⟨{ hom := end_.π F ⟨⦋0⦌, le_rfl⟩
            inv := end_.lift
              (fun j ↦ eqToHom (congrArg (fun i ↦ (F.obj (op i)).obj i) (hj j).symm)) ?_
            hom_inv_id := end_.hom_ext fun j ↦ ?_
            inv_hom_id := ?_ }⟩
  · intro i j g
    obtain rfl := hj i
    obtain rfl := hj j
    obtain rfl := hf g
    simp only [functorCotensorProductDiagram_obj_map, Functor.comp_obj, ObjectProperty.ι_obj,
      Functor.comp_map, ObjectProperty.ι_map, ObjectProperty.FullSubcategory.id_hom,
      CategoryTheory.Functor.map_id, op_id, NatTrans.id_app, Category.comp_id]
    erw [Category.comp_id]
  · obtain rfl := hj j
    erw [Category.assoc, end_.lift_π, eqToHom_refl, Category.comp_id, Category.id_comp]
  · erw [end_.lift_π, eqToHom_refl]

/-- The Tot tower is compatible: `Tot Y ⟶ Tot^{k+1} Y ⟶ Tot^k Y` is `Tot Y ⟶ Tot^k Y`.
Catalogue: ht-con-tot-tower-totalization-tower-of-a-cosimplicial-space. -/
theorem totalizationStageπ_comp_map (P : Wᵒᵖ ⥤ M ⥤ M) (D : SimplexCategory ⥤ W) (k : ℕ)
    (Y : CosimplicialObject M)
    [HasEnd (functorCotensorProductDiagram P (Truncated.inclusion k ⋙ D)
      (Truncated.inclusion k ⋙ Y))]
    [HasEnd (functorCotensorProductDiagram P (Truncated.inclusion (k + 1) ⋙ D)
      (Truncated.inclusion (k + 1) ⋙ Y))]
    [HasEnd (functorCotensorProductDiagram P D Y)] :
    CosimplicialObject.totalizationStageπ P D (k + 1) Y ≫
        CosimplicialObject.totalizationStageMap P D k Y =
      CosimplicialObject.totalizationStageπ P D k Y :=
  end_.hom_ext fun j ↦ by
    simp only [CosimplicialObject.totalizationStageMap, CosimplicialObject.totalizationStageπ]
    erw [Category.assoc, end_.lift_π, end_.lift_π, end_.lift_π]; rfl

end Tot

section Equalizer

/-- A path in a discrete `Fin n` is constant. -/
theorem eq_of_path_fin {n : ℕ} {a b : Fin n} (p : Path a b) : a = b := by
  have h := (isPreconnected_range p.continuous).subsingleton (Set.mem_range_self 0)
    (Set.mem_range_self 1)
  simpa using h

/-- A map of spaces preserves ⸢same path component⸣. -/
theorem mk_map_eq {A B : TopCat.{u}} (g : A ⟶ B) {x y : A}
    (h : ZerothHomotopy.mk x = ZerothHomotopy.mk y) :
    ZerothHomotopy.mk (g.hom x) = ZerothHomotopy.mk (g.hom y) :=
  Quotient.sound (Joined.map (Quotient.exact h) g.hom.continuous)

/-- The discrete cosimplicial space of vertices, `[n] ↦ {0, …, n}`. -/
def vertices : CosimplicialObject TopCat.{0} where
  obj n := TopCat.of (Fin (n.len + 1))
  map f := TopCat.ofHom ⟨f.toOrderHom, continuous_of_discreteTopology⟩
  map_id _ := TopCat.ext fun _ ↦ rfl
  map_comp _ _ := TopCat.ext fun _ ↦ rfl

/-- For a constant cosimplicial space (`d⁰ = d¹ = id`) every class lies in `E₂^{0,0}`.
Catalogue: ht-con-bousfield-kan-spectral-sequence-2. -/
theorem pi0Equalizer_const (Z : TopCat.{u}) :
    CosimplicialObject.pi0Equalizer ((Functor.const SimplexCategory).obj Z) = Set.univ :=
  Set.eq_univ_of_forall fun _ _ _ ↦ rfl

/-- For the vertices `[n] ↦ {0, …, n}`, `d⁰(0) = 1 ≠ 0 = d¹(0)` in `π₀{0, 1}`: `E₂^{0,0} = ∅`.
Catalogue: ht-con-bousfield-kan-spectral-sequence-2. -/
theorem pi0Equalizer_vertices : CosimplicialObject.pi0Equalizer vertices = ∅ := by
  ext σ
  simp only [Set.mem_empty_iff_false, iff_false]
  intro h
  rw [CosimplicialObject.pi0Equalizer, Set.mem_ofPred_eq] at h
  obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective σ
  have e := congrArg (ZerothHomotopy.lift id fun _ _ p ↦ eq_of_path_fin p) (h x rfl)
  have key : ∀ y : Fin 1, (SimplexCategory.δ (n := 0) 0).toOrderHom y ≠
      (SimplexCategory.δ (n := 0) 1).toOrderHom y := by decide
  exact key x e

end Equalizer

section Pointed

open ComplementaryLemmas
open scoped Topology

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {C : OperadOverL.{u, w} U} (T : OperadMonad.{u, v, w} C)
  {X : T.toMonad.Algebra} (B : T.CotripleResolution X) (E : T.toMonad.Algebra) (f : X ⟶ E)

/-- The underlying cosimplicial space of the pointed `Yⁿ = C-alg(Cⁿ⁺¹X, E)` is `mappingSpace`.
Catalogue: ht-con-bousfield-kan-spectral-sequence-2. -/
theorem pointedMappingSpace_forget :
    T.pointedMappingSpace B E f ⋙ Under.forget _ = T.mappingSpace B E :=
  rfl

/-- The first page: `E₁^{s,t}` is the homotopy group `π_t(Yˢ)` of `Yˢ = C-alg(Cˢ⁺¹X, E)` at the base
point that `f` defines, and for `t - s ≥ 2` the first differential is the alternating sum of the
cofaces.
Catalogue: ht-con-bousfield-kan-spectral-sequence-2. -/
theorem exists_equiv_firstPage :
    ∃ e : ∀ s n k : ℕ, n + s = k → T.BousfieldKanSpectralSequence B E f 0 s n ≃
        π_ k (pointedLevelSpace (T.pointedMappingSpace B E f) s) (pointedLevelSpace _ s).base,
      (∀ (s n k : ℕ) (h : n + 1 + s = k + 1)
        (x y z : T.BousfieldKanSpectralSequence B E f 0 s (n + 1)), z.1 = x.1 * y.1 →
          e s (n + 1) (k + 1) h z = e s (n + 1) (k + 1) h x * e s (n + 1) (k + 1) h y) ∧
      ∀ (s n : ℕ) (x : T.BousfieldKanSpectralSequence B E f 0 s (n + 2)),
        e (s + 1) (n + 1) (n + s + 2) (by omega)
          (OperadMonad.BousfieldKanSpectralSequence.differential T B E f 0 s (n + 1) x) =
            ∏ i : Fin (s + 2),
              basedHomotopyMap (coface (T.pointedMappingSpace B E f) s i) (n + s + 2)
                (e s (n + 2) (n + s + 2) (by omega) x) ^ (-1 : ℤ) ^ (i : ℕ) :=
  ⟨fun s n k h ↦ firstPageEquiv (TotFamily.ofPointed (T.pointedMappingSpace B E f) ⊤)
      (ENat.natCast_lt_top s) n k h,
    fun _ n k h _ _ _ hz ↦ firstPageEquiv_mul _ _ n k h hz,
    fun s n x ↦ firstPageEquiv_differential (T.pointedMappingSpace B E f)
      (ENat.natCast_lt_top (s + 1)) n x⟩

/-- Every page is the homology of the one before: the elements of `E_{r+2}` are the images of the
elements of `E_{r+1}` with trivial differential, and two elements have the same image if and only if
they differ by a differential, hence only if they are equal where no differential arrives. So
`E₂^{s,t} = πˢπ_t(Y)`.
Catalogue: ht-con-bousfield-kan-spectral-sequence-2. -/
theorem bousfieldKan_succ (r s n : ℕ) :
    (∀ y, y ∈ T.BousfieldKanSpectralSequence B E f (r + 1) s (n + 1) ↔
      ∃ x : T.BousfieldKanSpectralSequence B E f r s (n + 1),
        (OperadMonad.BousfieldKanSpectralSequence.differential T B E f r s n x).1 =
          Quotient.mk' GenLoop.const ∧ PointedTower.toNextPage _ r s (n + 1) x.1 = y) ∧
      (∀ a b : T.BousfieldKanSpectralSequence B E f r (s + r + 1) (n + 1),
        PointedTower.toNextPage (T.mappingSpaceTower B E f) r (s + r + 1) (n + 1) a.1 =
          PointedTower.toNextPage _ r (s + r + 1) (n + 1) b.1 ↔
        ∃ x, b.1 = a.1 *
          (OperadMonad.BousfieldKanSpectralSequence.differential T B E f r s (n + 1) x).1) ∧
      (s ≤ r → Function.Injective (PointedTower.toNextPage (T.mappingSpaceTower B E f) r s n)) :=
  ⟨PointedTower.mem_page_succ_iff _ r s n, PointedTower.toNextPage_eq_iff _ r s n,
    PointedTower.toNextPage_injective _ r s n⟩

/-- The base point `f` of `Y⁰` gives a class of `E₂^{0,0} = Ker(π₀Y⁰ ⇉ π₀Y¹)`.
Catalogue: ht-con-bousfield-kan-spectral-sequence-2. -/
theorem mk_pt_mem_pi0Equalizer :
    ZerothHomotopy.mk (X := (T.mappingSpace B E).obj ⦋0⦌)
      (PointedTopCat.pt ((T.pointedMappingSpace B E f).obj ⦋0⦌)) ∈
        (T.mappingSpace B E).pi0Equalizer := by
  intro x hx
  have w0 := ConcreteCategory.congr_hom
    (Under.w ((T.pointedMappingSpace B E f).δ (n := 0) 0)) PUnit.unit
  have w1 := ConcreteCategory.congr_hom
    (Under.w ((T.pointedMappingSpace B E f).δ (n := 0) 1)) PUnit.unit
  rw [mk_map_eq ((T.mappingSpace B E).δ (n := 0) 0) hx,
    mk_map_eq ((T.mappingSpace B E).δ (n := 0) 1) hx]
  exact congrArg ZerothHomotopy.mk (w0.trans w1.symm)

/-- The map `C-alg(X, E) → Tot Y` that sends `g : X → E` to the constant maps at
`Cᵏ⁺¹X → X → E`. -/
def toTotMappingSpace : (⟨X ⟶ E, f⟩ : PointedTop.{max u v}) ⟶
    (totCone (TotFamily.ofPointed (T.pointedMappingSpace B E f) ⊤)).pt :=
  ⟨{ toFun g := ⟨fun k ↦ .const _ (B.toAugmented.hom.app (op ⦋k.1⦌) ≫ B.isoRight.hom ≫ g),
      (TotFamily.ofPointed (T.pointedMappingSpace B E g) ⊤).2⟩
     continuous_toFun := Continuous.subtype_mk (continuous_pi fun k ↦
        ContinuousMap.continuous_const'.comp ((T.algebraHomSpace E).map
          (B.toAugmented.hom.app (op ⦋k.1⦌) ≫ B.isoRight.hom).op).hom.continuous) _ }, rfl⟩

/-- For a free `C`-algebra `X` the spectral sequence converges completely, and `πₙ(Tot Y, f)` is
`πₙ` of the space of maps of `C`-algebras `X → E` at `f`.
Catalogue: ht-con-bousfield-kan-spectral-sequence-2. -/
theorem convergesCompletely_free (V) (B : T.CotripleResolution (T.toMonad.free.obj V))
    (f : T.toMonad.free.obj V ⟶ E) (n : ℕ) :
    OperadMonad.BousfieldKanSpectralSequence.ConvergesCompletely T B E f n ∧
      Function.Bijective (basedHomotopyMap (toTotMappingSpace T B E f) n) :=
  let e := (ExtraCodegeneracy.ofBarResolution T.toMonad.adj.toComonad
    (T.toMonad.adj.left_triangle_components V) B).map (T.algebraHomSpace E)
  ⟨ExtraCodegeneracy.convergesCompletely (Y := T.mappingSpace B E) (x := f) e (fun _ _ ↦ rfl) n,
    ExtraCodegeneracy.bijective_toTot (Y := T.mappingSpace B E) (x := f) e (fun _ _ ↦ rfl) n⟩

end Pointed

section Obstruction

open ComplementaryLemmas
open scoped Topology

variable {Y : CosimplicialObject TopCat.{u}}

/-- A point of `Y⁰` as a point of `Tot⁰ Y`. -/
def totZero (x : Y.obj ⦋0⦌) : TotFamily Y (0 + 1 : ℕ) :=
  ⟨fun k ↦ (Nat.lt_one_iff.1 (Nat.cast_lt.1 k.2)).symm ▸ ContinuousMap.const _ x,
    fun _ h ↦ absurd (Nat.cast_lt.1 h) (by omega)⟩

/-- The equalizer condition on `σ` is what is needed to reach `Tot¹ Y`: there is a point of `Tot¹ Y`
over `σ`.
Catalogue: ht-con-obstruction-spectral-sequence-for-maps-c-e-e-of-operads-over. -/
theorem exists_stage_eq_one (σ : Y.pi0Equalizer) : ∃ p : Y.StagePoint σ, p.stage = 1 := by
  obtain ⟨σ, hσ⟩ := σ
  obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective σ
  obtain ⟨p⟩ : Joined ((Y.δ (n := 0) 1).hom x) ((Y.δ (n := 0) 0).hom x) :=
    Quotient.exact (hσ x rfl).symm
  let e : C(stdSimplex ℝ (Fin (0 + 1 + 1)), Y.obj ⦋0 + 1⦌) := p.toContinuousMap.comp
    ⟨fun z ↦ ⟨z 1, stdSimplex.zero_le z 1, stdSimplex.le_one z 1⟩,
      (continuous_coordinate 1).subtype_mk _⟩
  refine ⟨⟨1, (totZero x).extend e fun i w ↦ ?_, fun z ↦ ?_⟩, rfl⟩
  · have h (t : unitInterval) (y : Y.obj ⦋1⦌) (ht : p t = y)
        (e : stdSimplex.map i.succAbove w 1 = t) :
        p ⟨stdSimplex.map i.succAbove w 1, stdSimplex.zero_le _ 1, stdSimplex.le_one _ 1⟩ = y :=
      (congrArg p (Subtype.ext e)).trans ht
    fin_cases i
    · exact h 1 _ p.target ((map_succAbove_apply 0 w 0).trans
        (stdSimplex.eq_one_of_unique (X := Fin 1) w 0))
    · exact h 0 _ p.source (map_succAbove_self 1 w)
  · exact congrArg ZerothHomotopy.mk
      (DFunLike.congr_fun ((totZero x).extendMap_of_lt e Nat.zero_lt_one) z)

/-- The point of `Y⁰` under a point of `Tot¹ Y` has its class in `Ker(π₀Y⁰ ⇉ π₀Y¹)`.
Catalogue: ht-con-obstruction-spectral-sequence-for-maps-c-e-e-of-operads-over. -/
theorem mk_mem_pi0Equalizer {m : ℕ} (f : TotFamily Y (m + 1 + 1 : ℕ)) (z : stdSimplex ℝ (Fin 1)) :
    ZerothHomotopy.mk (f.1 ⟨0, Nat.cast_lt.2 (Nat.succ_pos _)⟩ z) ∈ Y.pi0Equalizer := by
  intro x hx
  rw [mk_map_eq (Y.δ (n := 0) 0) hx, mk_map_eq (Y.δ (n := 0) 1) hx]
  have h := f.2 0 (Nat.cast_lt.2 (by omega))
  have : PathConnectedSpace (stdSimplex ℝ (Fin (0 + 1 + 1))) :=
    isPathConnected_iff_pathConnectedSpace.1
      ((convex_stdSimplex ℝ _).isPathConnected ⟨_, (stdSimplex.vertex 0).2⟩)
  refine Quotient.sound ?_
  have e := (PathConnectedSpace.joined (stdSimplex.map (Fin.succAbove 0) z)
    (stdSimplex.map (Fin.succAbove 1) z)).map (f.1 ⟨0 + 1, Nat.cast_lt.2 (by omega)⟩).continuous
  rw [h 0 z, h 1 z] at e
  exact e

/-- The first page: `E₁^{s,t}` is the homotopy group `π_t(Yˢ)` at the base point that the point of
`Totᵐ Y` defines.
Catalogue: ht-con-obstruction-spectral-sequence-for-maps-c-e-e-of-operads-over. -/
theorem exists_equiv_obstructionSpectralSequence (σ : Y.pi0Equalizer) (p : Y.StagePoint σ) (s : ℕ)
    (hs : s + 0 ≤ p.stage) :
    ∃ e : ∀ n k : ℕ, n + s = k → CosimplicialObject.ObstructionSpectralSequence p 0 s n hs ≃
        π_ k (Y.obj ⦋s⦌)
          (p.point.1 ⟨s, Nat.cast_lt.2 (Nat.lt_succ_of_le hs)⟩ (stdSimplex.vertex 0)),
      ∀ (n k : ℕ) (h : n + 1 + s = k + 1)
        (x y z : CosimplicialObject.ObstructionSpectralSequence p 0 s (n + 1) hs),
        z.1 = x.1 * y.1 →
          e (n + 1) (k + 1) h z = e (n + 1) (k + 1) h x * e (n + 1) (k + 1) h y :=
  ⟨fun n k h ↦ firstPageEquiv p.point _ n k h, fun n k h _ _ _ hz ↦ firstPageEquiv_mul _ _ n k h hz⟩

/-- Every page of the obstruction spectral sequence is the homology of the one before.
Catalogue: ht-con-obstruction-spectral-sequence-for-maps-c-e-e-of-operads-over. -/
theorem obstructionSpectralSequence_succ (σ : Y.pi0Equalizer) (p : Y.StagePoint σ) (r s n : ℕ)
    (h : s + r + 1 + r ≤ p.stage) :
    (∀ y, y ∈ CosimplicialObject.ObstructionSpectralSequence p (r + 1) s (n + 1) (by omega) ↔
      ∃ x : CosimplicialObject.ObstructionSpectralSequence p r s (n + 1) (by omega),
        (CosimplicialObject.ObstructionSpectralSequence.differential p r s n h x).1 =
          Quotient.mk' GenLoop.const ∧ PointedTower.toNextPage _ r s (n + 1) x.1 = y) ∧
      ∀ a b : CosimplicialObject.ObstructionSpectralSequence p r (s + r + 1) (n + 1) h,
        PointedTower.toNextPage (totTower p.point) r (s + r + 1) (n + 1) a.1 =
          PointedTower.toNextPage _ r (s + r + 1) (n + 1) b.1 ↔
        ∃ x, b.1 = a.1 *
          (CosimplicialObject.ObstructionSpectralSequence.differential p r s (n + 1) h x).1 :=
  ⟨PointedTower.mem_page_succ_iff _ r s n, PointedTower.toNextPage_eq_iff _ r s n⟩

/-- The higher differentials of the homotopy spectral sequence of a tower need not be trivial: for
the tower `ℝ → S¹ = S¹ → point` the second differential of the class of the circle is not.
Catalogue: ht-con-obstruction-spectral-sequence-for-maps-c-e-e-of-operads-over. -/
theorem exists_differential_ne_const : ∃ (T : ℕᵒᵖ ⥤ PointedTop.{0}) (x : PointedTower.page T 1 0 1),
    (PointedTower.differential T 1 0 0 x).1 ≠ Quotient.mk' GenLoop.const :=
  ⟨_, _, PointedTower.differential_circleClass_ne_const⟩

/-- For a constant cosimplicial space `Z` the obstructions take their values in the path component
`σ`.
Catalogue: ht-con-obstruction-spectral-sequence-for-maps-c-e-e-of-operads-over. -/
theorem mk_obstruction {Z : TopCat.{u}}
    (σ : CosimplicialObject.pi0Equalizer ((Functor.const SimplexCategory).obj Z))
    (p : CosimplicialObject.StagePoint _ σ) (r : ℕ) (hr : r ≤ p.stage)
    (o) (ho : o ∈ CosimplicialObject.ObstructionSpectralSequence.obstructions p r)
    (q : SimplexBoundary (p.stage + 1)) : ZerothHomotopy.mk (X := Z) (o q) = σ.1 := by
  obtain ⟨f, hf, rfl⟩ := ho
  have h (k : ℕ) (hk : (k : ℕ∞) < (p.stage + 1 : ℕ)) (z : stdSimplex ℝ (Fin (k + 1))) :
      ZerothHomotopy.mk (X := Z) (f.1 ⟨k, hk⟩ z) = σ.1 := by
    induction k with
    | zero =>
      have h0 : ((0 : ℕ) : ℕ∞) < (p.stage + 1 - r : ℕ) := Nat.cast_lt.2 (by omega)
      exact (congrArg (ZerothHomotopy.mk (X := Z)) (DFunLike.congr_fun
        (congrFun (congrArg Subtype.val hf) ⟨0, h0⟩) z)).trans (p.mk_point z)
    | succ k ih =>
      have : PathConnectedSpace (stdSimplex ℝ (Fin (k + 1 + 1))) :=
        isPathConnected_iff_pathConnectedSpace.1
          ((convex_stdSimplex ℝ _).isPathConnected ⟨_, (stdSimplex.vertex 0).2⟩)
      let w : stdSimplex ℝ (Fin (k + 1)) := stdSimplex.vertex 0
      refine Eq.trans (Quotient.sound ?_) (ih ((Nat.cast_lt.2 k.lt_succ_self).trans hk) w)
      have e := (PathConnectedSpace.joined z (stdSimplex.map (Fin.succAbove 0) w)).map
        (f.1 ⟨k + 1, hk⟩).continuous
      rw [f.2 k hk 0 w] at e
      exact e
  obtain ⟨z, i, hi⟩ := q
  obtain ⟨w, rfl⟩ : ∃ w, stdSimplex.map i.succAbove w = z :=
    ⟨_, map_succAbove_removeCoordinate i z hi⟩
  exact (congrArg (ZerothHomotopy.mk (X := Z)) (TotFamily.obstruction_face f i w)).trans (h _ _ w)

/-- The identities of the simplices of dimension at most `m` are a point of `Totᵐ Y` for the
cosimplicial space `Y` of the `m`-skeleta of the simplices. This point does not lift to `Totᵐ⁺¹ Y`:
its obstruction, the identity of `∂Δᵐ⁺¹`, is not null-homotopic.
Catalogue: ht-con-obstruction-spectral-sequence-for-maps-c-e-e-of-operads-over. -/
theorem exists_not_nullhomotopic_obstruction (m : ℕ) :
    ∃ (σ : (simplexSkeleton (m + 1)).pi0Equalizer) (p : (simplexSkeleton (m + 1)).StagePoint σ),
      p.stage = m + 1 ∧ ∀ o ∈ CosimplicialObject.ObstructionSpectralSequence.obstructions p 0,
        ¬ o.Nullhomotopic := by
  refine ⟨⟨_, mk_mem_pi0Equalizer (skeletonPoint (m + 1)) default⟩, ⟨m + 1, skeletonPoint (m + 1),
    fun z ↦ by rw [Subsingleton.elim z default]⟩, rfl, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  obtain rfl : f = skeletonPoint (m + 1) := hf
  exact not_nullhomotopic_obstruction_skeletonPoint (m + 1)

end Obstruction

end HopkinsMillerSanity

