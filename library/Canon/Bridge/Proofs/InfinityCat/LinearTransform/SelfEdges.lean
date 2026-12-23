import Canon.Bridge.Proofs.InfinityCat.LinearTransform.LeftTensored
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.Target
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.TensorValue
import Canon.Lemmas.InfinityCat.CoCartesianHomotopy
import Canon.Lemmas.InfinityCat.FreeLinear.FillSquare
import Canon.Lemmas.InfinityCat.ModuleUnit.NerveSquare

/-!
# The coCartesian edges that generate a monoidal infinity-category over itself

An object of a monoidal infinity-category over itself is a family `(a₁, …, aₙ)` with a marked
object `a`.  For an object `c` the family `(a₁, …, aₙ, a)` marked by `c` has, coherently in the
first, a coCartesian edge to `(a₁, …, aₙ)` marked by `a ⊗ c` and, when `c` underlies an object
over `[0]`, one to that object along the last vertex (Lurie, *Higher algebra*, proof of
Proposition 4.2.4.2).

## Main definitions and results

* `InfinityCat.NDelta.lastVertexArrow`: the edges to `[0]` given by the marked last vertices.
* `InfinityCat.selfTensored.exists_action_edges`: the edges that tensor with `c`, and their end,
  a linear endofunctor.
* `InfinityCat.selfTensored.exists_top_edges`: the edges to the marked object.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

namespace DeltaN

/-- The inclusion of `[0]` at the marked last vertex of `[n + 1]`, natural in `[n]`. -/
def lastVertexIncl :
    (Functor.const (DeltaN.{u} 1)).obj (of fun _ => ⦋0⦌) ⟶ addMarked.{u} where
  app X := fun k => SimplexCategory.const ⦋0⦌ ⦋(X.shape k).len + 1⦌ (Fin.last _)
  naturality X Y f := funext fun k => by
    ext i : 3
    exact (SimplexCategory.addTop_map_apply_last (f k)).symm

end DeltaN

namespace NDelta

/-- The map that sends a vertex `[n]` of `N(Δᵒᵖ)` to the edge from `[n + 1]` to `[0]` given by
the marked last vertex. -/
noncomputable def lastVertexArrow :
    NDelta.{u} 1 ⟶ (ihom (Δ[1] : SSet.{u})).obj (NDelta.{u} 1) :=
  curry (lift (snd _ _) (fst _ _) ≫
    nerveHomotopy (NatTrans.op DeltaN.lastVertexIncl.{u} :
      DeltaN.addMarked.op ⟶ ((Functor.const _).obj (DeltaN.of fun _ => ⦋0⦌)).op))

/-- The marked last vertex starts where a marked vertex is added. -/
theorem lastVertexArrow_arrowEnd_zero :
    lastVertexArrow.{u} ≫ arrowEnd _ 0 = addMarked.{u} := by
  rw [lastVertexArrow, curry_arrowEnd]
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [comp_lift, lift_snd, lift_fst]
  exact ι₀_nerveHomotopy _

/-- The marked last vertex ends at `[0]`. -/
theorem lastVertexArrow_arrowEnd_one :
    lastVertexArrow.{u} ≫ arrowEnd _ 1 = SSet.const (pt.{u} fun _ => ⦋0⦌) := by
  rw [lastVertexArrow, curry_arrowEnd]
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [comp_lift, lift_snd, lift_fst]
  exact (ι₁_nerveHomotopy _).trans
    (nerveMap_const (op (DeltaN.of.{u} fun _ : Fin 1 => ⦋0⦌)))

/-- With a marked vertex added, the marked last vertex is the interval of the last two. -/
theorem lastVertexArrow_map_addMarked :
    lastVertexArrow.{u} ≫ (ihom (Δ[1] : SSet.{u})).map addMarked.{u} = lastIntervalArrow := by
  rw [lastVertexArrow, lastIntervalArrow, addMarked]
  refine (curry_natural_right _ _).symm.trans ?_
  refine (congrArg curry ((Category.assoc _ _ _).trans
    (congrArg (lift (snd _ _) (fst _ _) ≫ ·) (nerveHomotopy_whiskerRight _ _)))).trans ?_
  refine congrArg (fun z => curry (lift (snd _ _) (fst _ _) ≫ z)) (nerveHomotopy_congr rfl ?_ ?_)
  · exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ =>
      heq_of_eq (congrArg Quiver.Hom.op (DeltaN.addMarked.map_id _))
  · intro X
    refine heq_of_eq (congrArg Quiver.Hom.op (funext fun k => ?_))
    ext i : 3
    fin_cases i <;> rfl

end NDelta

variable {A : SSet.{u}} {p : A ⟶ NDelta.{u} 1}

namespace selfTensored

/-- The objects of `A` over itself as those of `A` tensored over `A` through the identity. -/
noncomputable abbrev toModule : (selfTensored p : SSet.{u}) ⟶ leftModuleOfFunctor p (𝟙 A) :=
  pullback.lift (toOperad p) (𝟙 _) ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The marked source through `toModule`. -/
@[reassoc]
theorem toModule_source :
    toModule ≫ leftModuleOfFunctor.source p (𝟙 A) = source p := by
  rw [leftModuleOfFunctor.source, ← Category.assoc, pullback.lift_snd, Category.id_comp]

/-- The family through `toModule`. -/
@[reassoc]
theorem toModule_toAlgebra :
    toModule ≫ leftModuleOfFunctor.toAlgebra p (𝟙 A) = toOperad p :=
  pullback.lift_fst _ _ _

/-- `toModule` is a section of the projection to the self-tensored infinity-category. -/
theorem snd_toModule :
    (pullback.snd _ _ : leftModuleOfFunctor p (𝟙 A) ⟶ _) ≫ toModule = 𝟙 _ := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, pullback.lift_fst, ← pullback.condition, Category.comp_id,
      Category.id_comp]
  · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.id_comp]

/-- An edge with coCartesian marked source is coCartesian in `A` over itself. -/
theorem isCoCartesianEdge_toModule (hp : IsCoCartesianFibration p)
    {e : (selfTensored p : SSet.{u}) _⦋1⦌} (he : IsCoCartesianEdge p ((source p).app _ e)) :
    IsCoCartesianEdge (leftModuleOfFunctor.toAlgebra p (𝟙 A) ≫ p) (toModule.app _ e) := by
  refine leftModuleOfFunctor.isCoCartesianEdge_of_components hp ?_ ?_
  · rw [← NatTrans.comp_app_apply, toModule_toAlgebra]
    exact isCoCartesianEdge_toOperad hp he
  · rwa [← NatTrans.comp_app_apply, toModule_source]

/-- **The edges that tensor the marked object with `c`.** They start at the families with the
marked object in the family and `c` marked, which have coCartesian edges to `c`; their end is a
linear endofunctor whose underlying functor tensors with `c`. -/
theorem exists_action_edges (hp : IsDeltaMonoidal 1 p)
    (c : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌) :
    ∃ (P : leftModuleOfFunctor p (𝟙 A) ⟶ leftModuleOfFunctor p (𝟙 A))
      (e : leftModuleOfFunctor p (𝟙 A) ⟶
        (ihom (Δ[1] : SSet.{u})).obj (leftModuleOfFunctor p (𝟙 A)))
      (R : leftModuleOfFunctor p (𝟙 A) ⟶ (ihom (Δ[1] : SSet.{u})).obj A)
      (hP : IsLinearFunctor p (leftModuleOfFunctor.toAlgebra p (𝟙 A))
        (leftModuleOfFunctor.toAlgebra p (𝟙 A)) P),
      e ≫ arrowEnd _ 1 = P ∧
      e ≫ (ihom (Δ[1] : SSet.{u})).map (leftModuleOfFunctor.toAlgebra p (𝟙 A)) =
        leftModuleOfFunctor.arrow p (𝟙 A) ∧
      (∀ x, IsCoCartesianEdge (leftModuleOfFunctor.toAlgebra p (𝟙 A) ≫ p)
        (ihomEdge (e.app _ x))) ∧
      R ≫ (ihom (Δ[1] : SSet.{u})).map p =
        (leftModuleOfFunctor.toAlgebra p (𝟙 A) ≫ p) ≫ NDelta.lastIntervalArrow ∧
      R ≫ arrowEnd A 0 = e ≫ arrowEnd _ 0 ≫ leftModuleOfFunctor.source p (𝟙 A) ∧
      R ≫ arrowEnd A 1 = SSet.const c.1 ∧
      (∀ x, IsCoCartesianEdge p (ihomEdge (R.app _ x))) ∧
      ∀ {T : (deltaUnderlying 1 p : SSet.{u}) ⊗ (deltaUnderlying 1 p : SSet.{u}) ⟶
          (deltaUnderlying 1 p : SSet.{u})}, IsMonoidalProduct p T →
        AreEquivalentMaps
          (hP.underlying ≫ leftModuleOfFunctor.fibreSource (f := 𝟙 A) (Category.id_comp p) 0)
          (lift (leftModuleOfFunctor.fibreSource (f := 𝟙 A) (Category.id_comp p) 0)
            (SSet.const c) ≫ T) := by
  have := quasicategory_nDelta_one.{u}
  have hc := hp.isCoCartesianFibration
  have := hc.1
  have hid : IsMonoidalFunctor p p (𝟙 A) := ⟨Category.id_comp _, fun _ he => he⟩
  let r := leftModuleOfFunctor.toAlgebra p (𝟙 A)
  obtain ⟨t, ht, hts⟩ := transformData.exists_outputs (qB := p) (f := 𝟙 A) (hB := 𝟙 A)
    (qE := p) (g := 𝟙 A) (Category.comp_id _)
  obtain ⟨T', H, -, hT'l, H₀, H₁, hH, hHi⟩ :=
    transformData.exists_linearFamily hc hc hp hid hid t ht hts
  have := (leftModuleOfFunctor.isIsofibration_toAlgebra (q := p) (f := 𝟙 A) hc hc).1
  obtain ⟨S, hS⟩ := exists_hom_of_rlp (transformData.rlp_fst (qB := p) (f := 𝟙 A) hp hid)
    (lift (𝟙 (leftModuleOfFunctor p (𝟙 A))) (SSet.const c))
  let x : leftModuleOfFunctor p (𝟙 A) ⟶ transformSquares p := S ≫ pullback.snd _ _
  let y : leftModuleOfFunctor p (𝟙 A) ⟶ (selfTensored (toBase p) : SSet.{u}) :=
    x ≫ pullback.snd _ _
  let P := S ≫ t
  have hPr : P ≫ r = r := by
    rw [Category.assoc, ht, reassoc_of% hS, lift_fst_assoc, Category.id_comp]
  have hPl : IsLinearFunctor p r r P := by
    refine ⟨hPr, fun e he => ?_⟩
    have := isCoCartesianEdge_app_end
      (hid.isCoCartesianFibration_module hc hc).1 (S ▷ Δ[1] ≫ H) e
      (by
        rw [ι₀_comp_assoc, H₀, reassoc_of% hS]
        exact (hT'l c).2 e he)
      fun k => by
        rw [lift_whiskerRight_assoc, const_comp]
        exact isCoCartesianEdge_of_isInvertibleEdge (hid.isCoCartesianFibration_module hc hc).1
          (Edge.mk' _) ((isInvertibleEdge_iff_edge _).1 (hHi (S.app _ k)))
    rwa [ι₁_comp_assoc, H₁] at this
  have hxP : x ≫ transformSquares.output p ≫ toModule = P := by
    refine pullback.hom_ext ?_ ?_
    · simp only [P, x, Category.assoc, pullback.lift_fst]
      rw [transformData.snd_output_toOperad, ← leftModuleOfFunctor.toAlgebra, ht]
      simp
    · simp only [P, x, Category.assoc, pullback.lift_snd, hts, Category.comp_id]
  have hin : x ≫ transformSquares.inputs p =
      lift (leftModuleOfFunctor.arrow p (𝟙 A)) (SSet.const c.1) := by
    simp only [x, Category.assoc]
    rw [← pullback.condition, reassoc_of% hS, lift_map, Category.id_comp, const_comp]
    simp
  refine ⟨P, y ≫ (selfTensored (toBase p)).ι ≫ (ihom (Δ[1] : SSet.{u})).map toModule,
    x ≫ pullback.fst _ _ ≫ (coCartesianArrows p).ι, hPl, ?_, ?_, fun k => ?_, ?_, ?_, ?_,
    fun k => (vertex_mem_fullSubcomplex_iff _).1
      ((x ≫ pullback.fst _ _).app _ k).2, ?_⟩
  · rw [← hxP]
    simp only [y, transformSquares.output, toOperad, Category.assoc, map_arrowEnd]
  · have := congrArg (· ≫ fst _ _) hin
    simp only [transformSquares.inputs, Category.assoc, lift_fst] at this
    simp only [y, Category.assoc, ← Functor.map_comp, toModule_toAlgebra]
    exact this
  · simp only [NatTrans.comp_app_apply]
    rw [ihomEdge_ihomMap]
    exact isCoCartesianEdge_toModule hc
      (isCoCartesianEdge_source hc (isCoCartesianEdge_vertex (y.app _ k)))
  · have := congrArg (x ≫ ·) (congrArg (· ≫ snd _ _) (pullback.condition
      (f := (coCartesianArrows p).ι ≫
        CartesianMonoidalCategory.lift (arrowEnd A 0) ((ihom (Δ[1] : SSet.{u})).map p))
      (g := CartesianMonoidalCategory.lift
        (source (toBase p) ≫ source p) (toBase (toBase p) ≫ NDelta.lastIntervalArrow))))
    simp only [Category.assoc, lift_snd] at this ⊢
    rw [this, ← reassoc_of% hPr, ← hxP]
    simp only [transformSquares.output, r, Category.assoc, toModule_toAlgebra_assoc]
    simp only [toBase, toOperad, Category.assoc]
  · have := congrArg (x ≫ ·) (congrArg (· ≫ fst _ _) (pullback.condition
      (f := (coCartesianArrows p).ι ≫
        CartesianMonoidalCategory.lift (arrowEnd A 0) ((ihom (Δ[1] : SSet.{u})).map p))
      (g := CartesianMonoidalCategory.lift
        (source (toBase p) ≫ source p) (toBase (toBase p) ≫ NDelta.lastIntervalArrow))))
    simp only [Category.assoc, lift_fst] at this
    simp only [y, Category.assoc, reassoc_of% map_arrowEnd (toModule (p := p)) (0 : Fin 2),
      toModule_source]
    exact this
  · have := congrArg (· ≫ snd _ _) hin
    simp only [transformSquares.inputs, Category.assoc, lift_snd] at this
    simpa only [Category.assoc] using this
  · intro T hT
    let X : SSet.{u} := tensoredUnderlying p r
    have hx : ((fibre (r ≫ p) (NDelta.pt fun _ => ⦋0⦌)).ι ≫ x) ≫
        transformSquares.output p ≫ toBase p = SSet.const (NDelta.pt fun _ => ⦋0⦌) := by
      refine Eq.trans ?_ (fibre_ι_comp (r ≫ p) _)
      rw [Category.assoc, ← hPr, ← hxP]
      simp only [r, Category.assoc, toModule_toAlgebra_assoc]
      rfl
    refine transformSquares.areEquivalentMaps_output hT _ hx ?_ ?_ ?_
    · rw [Category.assoc, reassoc_of% hin, lift_fst_assoc]
      exact fibreMapTo_ι _ _ _
    · rw [Category.assoc, reassoc_of% hin, lift_snd, comp_const, const_comp]
      rfl
    · refine ((Category.assoc _ _ _).trans (congrArg (hPl.underlying ≫ ·)
        (fibreMapTo_ι _ _ _))).trans ?_
      rw [IsLinearFunctor.underlying, fibreMap, ← Category.assoc (Subcomplex.lift _ _)]
      refine (congrArg (· ≫ _) (Subcomplex.lift_ι _ _)).trans ?_
      rw [← toModule_source]
      simp only [Category.assoc]
      rw [reassoc_of% hxP]

/-- **The edges to the marked object.** Objects with coCartesian edges from their marked sources
to the marked object of `z`, over `[0]`, have coCartesian edges to `z` along the last vertex. -/
theorem exists_top_edges (hp : IsCoCartesianFibration p) {X : SSet.{u}}
    (a : X ⟶ leftModuleOfFunctor p (𝟙 A)) (τ : X ⟶ NDelta.{u} 1)
    (ha : a ≫ leftModuleOfFunctor.toAlgebra p (𝟙 A) ≫ p = τ ≫ NDelta.addMarked)
    (z : (tensoredUnderlying p (leftModuleOfFunctor.toAlgebra p (𝟙 A)) : SSet.{u}) _⦋0⦌)
    (R : X ⟶ (ihom (Δ[1] : SSet.{u})).obj A)
    (hR : R ≫ (ihom (Δ[1] : SSet.{u})).map p = τ ≫ NDelta.lastIntervalArrow)
    (hR₀ : R ≫ arrowEnd A 0 = a ≫ leftModuleOfFunctor.source p (𝟙 A))
    (hR₁ : R ≫ arrowEnd A 1 = SSet.const ((leftModuleOfFunctor.source p (𝟙 A)).app _ z.1))
    (hRc : ∀ x, IsCoCartesianEdge p (ihomEdge (R.app _ x))) :
    ∃ e : X ⟶ (ihom (Δ[1] : SSet.{u})).obj (leftModuleOfFunctor p (𝟙 A)),
      e ≫ arrowEnd _ 0 = a ∧ e ≫ arrowEnd _ 1 = SSet.const z.1 ∧
      e ≫ (ihom (Δ[1] : SSet.{u})).map (leftModuleOfFunctor.toAlgebra p (𝟙 A) ≫ p) =
        τ ≫ NDelta.lastVertexArrow ∧
      ∀ x, IsCoCartesianEdge (leftModuleOfFunctor.toAlgebra p (𝟙 A) ≫ p)
        (ihomEdge (e.app _ x)) := by
  have := quasicategory_nDelta_one.{u}
  have := hp.1
  let g : Fin 2 → (X ⟶ (ihom (Δ[1] : SSet.{u})).obj A) :=
    ![a ≫ leftModuleOfFunctor.arrow p (𝟙 A),
      SSet.const ((leftModuleOfFunctor.arrow p (𝟙 A)).app _ z.1)]
  let v : Δ[1] ⊗ (Δ[1] ⊗ X) ⟶ NDelta.{u} 1 :=
    uncurry (uncurry (τ ≫ NDelta.lastVertexArrow) ≫ NDelta.markedArrow)
  have harr : ∀ {Y : SSet.{u}} (b : Y ⟶ leftModuleOfFunctor p (𝟙 A)),
      (b ≫ leftModuleOfFunctor.arrow p (𝟙 A)) ≫ (ihom (Δ[1] : SSet.{u})).map p =
        (b ≫ leftModuleOfFunctor.toAlgebra p (𝟙 A) ≫ p) ≫ NDelta.markedArrow := fun b => by
    rw [leftModuleOfFunctor.arrow, Category.assoc, Category.assoc, ι_map,
      ← leftModuleOfFunctor.snd_toBase (Category.id_comp p)]
    simp only [Category.assoc]
  have hside : ∀ i : Fin 2, g i ≫ (ihom (Δ[1] : SSet.{u})).map p =
      (τ ≫ NDelta.lastVertexArrow ≫ arrowEnd _ i) ≫ NDelta.markedArrow := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [NDelta.lastVertexArrow_arrowEnd_zero, ← ha]
      exact harr a
    · rw [NDelta.lastVertexArrow_arrowEnd_one, comp_const]
      exact (congrArg (· ≫ _) (const_comp _ _).symm).trans ((harr (SSet.const z.1)).trans
        (congrArg (· ≫ _) ((const_comp _ _).trans
          (congrArg SSet.const ((vertex_mem_fibre_iff _ _ _).1 z.2)))))
  have hend : ∀ i : Fin 2, g i ≫ arrowEnd A 0 = R ≫ arrowEnd A i := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · exact (Category.assoc _ _ _).trans hR₀.symm
    · exact (const_comp _ _).trans hR₁.symm
  obtain ⟨l, hlv, hlw, hlg, -⟩ := exists_fill_square (r := p) (⊥ : X.Subcomplex) v
    (uncurry R) (fun i => uncurry (g i))
    (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ snd _ _ ≫ Subcomplex.isInitialBot.to _)
    (by
      rw [← uncurry_natural_right, hR, ← NDelta.lastVertexArrow_map_addMarked,
        ← Category.assoc, uncurry_natural_right]
      refine Eq.trans ?_ (lift_const_uncurry _ 0).symm
      rw [Category.assoc, NDelta.markedArrow_arrowEnd_zero])
    (fun i => by
      rw [← uncurry_natural_right, hside, ← Category.assoc τ, ← lift_const_uncurry,
        Category.assoc, uncurry_natural_left])
    (fun i => (lift_const_uncurry _ 0).trans ((hend i).trans (lift_const_uncurry _ i).symm))
    (by ext d x; exact x.2.2.2.elim) (by ext d x; exact x.2.2.elim)
    (fun i => by ext d x; exact x.2.2.elim)
    (fun k => by
      rw [← ihomEdge_app]
      exact isCoCartesianEdge_vertex (((a ≫ pullback.snd _ _ : X ⟶ _)).app _ k))
  have hkend : ∀ i : Fin 2, lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 X) ≫ curry l =
      g i := fun i => by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    exact hlg i
  have hk₁ : curry l ≫ arrowEnd A 1 ≫ p = uncurry (τ ≫ NDelta.lastVertexArrow) := by
    rw [← Category.assoc, curry_arrowEnd, Category.assoc, hlv]
    refine (lift_const_uncurry _ 1).trans ?_
    rw [Category.assoc, NDelta.markedArrow_arrowEnd_one, Category.comp_id]
  have hle : Subcomplex.range (curry l) ≤ selfTensored p := by
    refine range_le _ ?_ fun y => ?_
    · rw [← curry_natural_right, hlv, curry_uncurry, hk₁]
    · obtain ⟨i, k, rfl⟩ := exists_eq_lift_const_app y
      rw [← NatTrans.comp_app_apply, hkend i]
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact isCoCartesianEdge_vertex (((a ≫ pullback.snd _ _ : X ⟶ _)).app _ k)
      · change IsCoCartesianEdge p (ihomEdge ((SSet.const (X := X)
          ((leftModuleOfFunctor.arrow p (𝟙 A)).app _ z.1)).app _ k))
        rw [InfinityCat.const_app_vertex]
        exact isCoCartesianEdge_vertex ((pullback.snd _ _ :
          leftModuleOfFunctor p (𝟙 A) ⟶ (selfTensored p : SSet.{u})).app _ z.1)
  refine ⟨curry (Subcomplex.lift (curry l) hle ≫ toModule), ?_, ?_, ?_, fun k => ?_⟩
  · rw [curry_arrowEnd, ← Category.assoc]
    have : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 X) ≫
        Subcomplex.lift (curry l) hle = a ≫ pullback.snd _ _ := by
      rw [← cancel_mono (selfTensored p).ι, Category.assoc, Subcomplex.lift_ι, hkend]
      exact (Category.assoc _ _ _).symm
    rw [this, Category.assoc, snd_toModule, Category.comp_id]
  · rw [curry_arrowEnd, ← Category.assoc]
    have : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 X) ≫
        Subcomplex.lift (curry l) hle = SSet.const z.1 ≫ pullback.snd _ _ := by
      rw [← cancel_mono (selfTensored p).ι, Category.assoc, Subcomplex.lift_ι, hkend]
      exact (const_comp _ _).symm.trans (Category.assoc _ _ _).symm
    rw [this, Category.assoc, snd_toModule, Category.comp_id]
  · rw [← curry_natural_right, Category.assoc, toModule_toAlgebra_assoc, toOperad,
      Category.assoc, Subcomplex.lift_ι_assoc, hk₁, curry_uncurry]
  · rw [ihomEdge_app, uncurry_curry, ← Category.assoc, SSet.yonedaEquiv_comp]
    refine isCoCartesianEdge_toModule hp ?_
    rw [← SSet.yonedaEquiv_comp, source, Category.assoc, Subcomplex.lift_ι_assoc,
      curry_arrowEnd]
    refine (congrArg (IsCoCartesianEdge p) ?_).mpr (hRc k)
    rw [ihomEdge_app]
    exact congrArg (fun z => SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const k) ≫ z)) hlw

end selfTensored

end InfinityCat
