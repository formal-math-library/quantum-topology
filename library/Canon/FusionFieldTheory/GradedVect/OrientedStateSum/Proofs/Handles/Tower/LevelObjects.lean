/-
The levels of a chain as products of surfaces with an interval.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.LevelProduct
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.Slices
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.SurfaceTransport
import Canon.Lemmas.Bordism.Higher.DegenerateArrow

/-!
# The objects at the levels of a chain

Near a value `c` the graph of a height `T`, cut in a band round `c`, is joined by retiming to the
product of the level `T = c` with the interval of the band, the upward direction going to the
gradient. When the level is a surface `S` in space whose positive bases, followed by the gradient,
are positive, this product is the surface `S` as an object, in the coordinates `(z, (y, x))`. So
each level of a chain of a height is joined to an oriented surface by a path of closed cells that
stays over the band.

## Main definitions

* `FusionFieldTheory.Handles.Tower.planeCoords`: the coordinates `(z, (y, x))` of a point of
  space.
* `FusionFieldTheory.Handles.Tower.vertexIndex`: the map of multi-indices of a vertex of a chain.

## Main results

* `FusionFieldTheory.Handles.Tower.isSurface_levelProduct`: the product is the surface.
* `FusionFieldTheory.Handles.Tower.exists_levelEdge`: the edge from a band of the graph.
* `FusionFieldTheory.Handles.Tower.exists_levelPath`: **the path from a level of a chain.**
-/

open Bundle Module Set Function CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace
open scoped Manifold ContDiff Gradient

noncomputable section

namespace FusionFieldTheory.Handles.Tower

/-- The coordinates `(z, (y, x))` of a point of space. -/
def planeCoords : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 1 → ℝ) × (Fin 2 → ℝ) :=
  (ContinuousLinearMap.pi fun _ => EuclideanSpace.proj 2).prod
    (ContinuousLinearMap.pi ![EuclideanSpace.proj 1, EuclideanSpace.proj 0])

/-- The vector of space with given coordinates `(z, (y, x))`. -/
def spaceCoords : (Fin 1 → ℝ) × (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ((EuclideanSpace.equiv (Fin 3) ℝ).symm : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
    (ContinuousLinearMap.pi ![(ContinuousLinearMap.proj 1).comp (ContinuousLinearMap.snd ℝ _ _),
      (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ _ _),
      (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.fst ℝ _ _)])

/-- The coordinates determine the vector. -/
theorem spaceCoords_planeCoords (v : EuclideanSpace ℝ (Fin 3)) :
    spaceCoords (planeCoords v) = v := by
  ext i
  fin_cases i <;> simp [spaceCoords, planeCoords]

/-- The point of the product over a point in the coordinates of a level. -/
theorem productPoint_planeCoords {S : Type} (Ψ : S → EuclideanSpace ℝ (Fin 3))
    (q : (Fin 0 → ℝ) × S × ℝ) :
    (productPoint (fun _ : Fin 0 → ℝ => fun x => planeCoords (Ψ x)) q).toInf =
      Total.toInf ((fun _ => Ψ q.2.1 2, ![Ψ q.2.1 1, Ψ q.2.1 0, q.2.2], ExtSimplex.vertex 0) :
        Total 1 3 0) :=
  congrArg Total.toInf (Prod.ext rfl (Prod.ext (withHeight_snd _ _) (ExtSimplex.eq_vertex_zero _)))

/-- A tangent vector in the coordinates of a level, with a height. -/
theorem extendZeroProd_planeCoords (u : EuclideanSpace ℝ (Fin 3)) (τ : ℝ) :
    extendZeroProd 1 3 (withHeight 1 (planeCoords u, τ)) =
      (extendZero 1 fun _ => u 2, ![u 1, u 0, τ]) :=
  Prod.ext rfl (withHeight_snd _ _)

section Vertex

variable {F : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {m : ℕ}

/-- The map of multi-indices of a vertex of a chain. -/
def vertexIndex (i : Fin (m + 1)) : zeroIndex 1 ⟶ (consFunctor 0).obj (⦋m⦌, zeroIndex 0) :=
  fun j => match j with
  | 0 => SimplexCategory.const ⦋0⦌ ⦋m⦌ i

/-- An object whose degenerate image is a vertex of a chain is the closed cell on that vertex. -/
theorem eq_ofCell_vertex
    {t : ((F.obj (1 : ℕ)).obj (op (loopIndex 2 ((consFunctor 0).obj (⦋m⦌, zeroIndex 0))))) _⦋0⦌}
    (h : closedCells.HasUnitFaces 2 (n := 1) F ((consFunctor 0).obj (⦋m⦌, zeroIndex 0)) t)
    {i : Fin (m + 1)} {x : (closedCells 2 (n := 1) F).Obj}
    (hx : ((closedCells 2 (n := 1) F).zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op).app
        (op ⦋0⦌) (loopedCell F ⦋m⦌ t h) = (closedCells 2 (n := 1) F).objZero x) :
    x = closedCells.ofCell 2 (n := 1) F (zeroIndex 1)
      (((F.obj (1 : ℕ)).map (loopIndexMap 2 (vertexIndex i)).op).app (op ⦋0⦌) t)
      (h.map_loopIndexMap _) := by
  have e : toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)) ≫ vertexIndex i =
      (consFunctor 0).map ((SimplexCategory.const ⦋0⦌ ⦋m⦌ i, 𝟙 (zeroIndex 0)) :
        ((⦋0⦌, zeroIndex 0) : SimplexCategory × (Fin 0 → SimplexCategory)) ⟶
          (⦋m⦌, zeroIndex 0)) := funext fun j => by
    fin_cases j
    rfl
  refine HigherBord.objZero_injective _ (hx.symm.trans ?_)
  refine Eq.trans ?_ (congrArg _ (closedCells.map_ofCell 2 (n := 1) F (vertexIndex i) t h))
  refine Eq.trans ?_ (congrArg (fun f => f.app (op ⦋0⦌) (loopedCell F ⦋m⦌ t h))
    ((closedCells 2 (n := 1) F).map_comp (vertexIndex i).op (toZero _).op))
  exact congrArg (fun φ => ((closedCells 2 (n := 1) F).map (Quiver.Hom.op φ)).app (op ⦋0⦌)
    (loopedCell F ⦋m⦌ t h)) e.symm

end Vertex

variable {X Q : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  {φ : Q → OrthonormalFrameB 3 E} {T : EuclideanSpace ℝ (Fin 3) → ℝ} {c r : ℝ}

/-- A vector with continuous coordinates in a continuous family of frames is continuous. -/
theorem continuous_repr_symm {Z : Type} [TopologicalSpace Z] {f : Z → OrthonormalFrameB 3 E}
    (hf : Continuous f) {w : Z → EuclideanSpace ℝ (Fin 3)} (hw : Continuous w) :
    Continuous fun z =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (f z).proj ((f z).basis.repr.symm (w z)) := by
  have hc := continuous_totalSpace_sum_smul (F := EuclideanSpace ℝ (Fin 3)) (E := E)
    Finset.univ (f := fun z => (f z).proj) (OrthonormalFrameB.continuous_proj.comp hf)
    (fun (i : Fin 3) _ => ((continuous_apply i).comp
      ((EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp hw)))
    (fun (i : Fin 3) _ => (OrthonormalFrameB.continuous_basis_apply i).comp hf)
  exact hc.congr fun z => congrArg (TotalSpace.mk _) ((f z).basis.sum_repr_symm (w z))

omit [TopologicalSpace X] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E] in
/-- Combinations of equal frames are equal. -/
theorem sum_smul_congr {x x' : X} {b : Fin 3 → E x} {b' : Fin 3 → E x'}
    (h : ∀ i, (⟨x, b i⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E) = ⟨x', b' i⟩)
    (c : Fin 3 → ℝ) : (⟨x, ∑ j, c j • b j⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E) =
      ⟨x', ∑ j, c j • b' j⟩ := by
  obtain rfl : x = x' := congrArg TotalSpace.proj (h 0)
  obtain rfl : b = b' := funext fun i => TotalSpace.mk_injective _ (h i)
  rfl

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {o : Manifold.Orientation (𝓡 2) S}
  {Ψ : S → EuclideanSpace ℝ (Fin 3)}

omit [IsManifold (𝓡 2) ∞ S] in
/-- The differential of the height kills the tangent vectors of a level. -/
theorem fderiv_mfderiv_level (hT : ContDiff ℝ ∞ T) (hΨ : ContMDiff (𝓡 2) (𝓡 3) ∞ Ψ)
    (hmem : ∀ x, T (Ψ x) = c) (x : S) (v : TangentSpace (𝓡 2) x) :
    fderiv ℝ T (Ψ x) (mfderiv (𝓡 2) (𝓡 3) Ψ x v) = 0 := by
  have h1 : mfderiv (𝓡 2) 𝓘(ℝ) (T ∘ Ψ) x v =
      fderiv ℝ T (Ψ x) (mfderiv (𝓡 2) (𝓡 3) Ψ x v) := by
    rw [mfderiv_comp_apply x ((hT.differentiable (by simp)) _).mdifferentiableAt
      (hΨ.mdifferentiableAt (by simp)) v, mfderiv_eq_fderiv]
    rfl
  rw [← h1, show T ∘ Ψ = fun _ => c from funext hmem, mfderiv_const]
  rfl

/-- **The tangent planes of a level are the kernels** of the differential of the height, when
positive bases followed by the gradient are positive. -/
theorem exists_mfderiv_eq (hT : ContDiff ℝ ∞ T) (hΨ : ContMDiff (𝓡 2) (𝓡 3) ∞ Ψ)
    (hΨd : ∀ x, Injective (mfderiv (𝓡 2) (𝓡 3) Ψ x)) (hmem : ∀ x, T (Ψ x) = c)
    (hor : ∀ x (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) x)),
      b.orientation = o.toFun x → 0 < (Matrix.of fun i j : Fin 3 => (![
        mfderiv (𝓡 2) (𝓡 3) Ψ x (b (Fin.cast finrank_euclideanSpace_fin.symm 0)),
        mfderiv (𝓡 2) (𝓡 3) Ψ x (b (Fin.cast finrank_euclideanSpace_fin.symm 1)),
        ∇ T (Ψ x)] : Fin 3 → EuclideanSpace ℝ (Fin 3)) i j).det)
    (x : S) (u : EuclideanSpace ℝ (Fin 3)) (hu : fderiv ℝ T (Ψ x) u = 0) :
    ∃ v, mfderiv (𝓡 2) (𝓡 3) Ψ x v = u := by
  have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) :=
    ⟨Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm 0⟩
  have : FiniteDimensional ℝ (TangentSpace (𝓡 2) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 2)))
  let D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (mfderiv (𝓡 2) (𝓡 3) Ψ x).toLinearMap
  let d : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ := (fderiv ℝ T (Ψ x)).toLinearMap
  have hne : d ≠ 0 := fun h0 => by
    have h0' : fderiv ℝ T (Ψ x) = 0 :=
      ContinuousLinearMap.ext fun v => LinearMap.congr_fun h0 v
    refine (hor x (Orientation.someBasis (o.toFun x) (Fintype.card_fin _))
      (Orientation.someBasis_orientation _ _)).ne'
        (Matrix.det_eq_zero_of_row_eq_zero 2 fun j => ?_)
    simp [gradient, h0']
  have hle : LinearMap.range D ≤ LinearMap.ker d := by
    rintro _ ⟨v, rfl⟩
    exact fderiv_mfderiv_level hT hΨ hmem x v
  have heq : LinearMap.range D = LinearMap.ker d := by
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    have hsum := Module.Dual.finrank_ker_add_one_of_ne_zero hne
    have hD : finrank ℝ (LinearMap.range D) = 2 :=
      (LinearMap.finrank_range_of_inj (hΨd x)).trans finrank_euclideanSpace_fin
    rw [finrank_euclideanSpace_fin] at hsum
    omega
  exact heq.ge hu

/-- **The product of a level is its surface.** Let `S` be a level of a height in space whose
positive bases followed by the gradient are positive, and let `e` give frames of the pair on it.
Then a vertex that is the product of the level with an interval, the upward direction going to the
gradient, is `S` as an object, in the coordinates `(z, (y, x))`. -/
theorem isSurface_levelProduct [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 3) Q]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E]
    (hT : ContDiff ℝ ∞ T) (hΨ : ContMDiff (𝓡 2) (𝓡 3) ∞ Ψ)
    (hΨi : Injective Ψ) (hΨd : ∀ x, Injective (mfderiv (𝓡 2) (𝓡 3) Ψ x))
    (hΨr : range Ψ = {q | T q = c})
    (hor : ∀ x (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) x)),
      b.orientation = o.toFun x → 0 < (Matrix.of fun i j : Fin 3 => (![
        mfderiv (𝓡 2) (𝓡 3) Ψ x (b (Fin.cast finrank_euclideanSpace_fin.symm 0)),
        mfderiv (𝓡 2) (𝓡 3) Ψ x (b (Fin.cast finrank_euclideanSpace_fin.symm 1)),
        ∇ T (Ψ x)] : Fin 3 → EuclideanSpace ℝ (Fin 3)) i j).det)
    {P : EuclideanSpace ℝ (Fin 3) → Prop} (hP : ∀ q, T q = c → P q)
    (e : C(Subtype P, OrthonormalFrameB 3 E))
    (he : ∀ q, ∃ y : PositiveFrame φ, ∀ i,
      (⟨(e q).proj, (e q).basis i⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E) = ⟨y.proj, y.vec i⟩)
    {p : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌}
    (hbtw : ∀ x, ((p.1.1 0).b 0 (ExtSimplex.vertex 0) < Ψ x 1 ∧
        Ψ x 1 < (p.1.1 0).a (Fin.last _) (ExtSimplex.vertex 0)) ∧
      (p.1.1 1).b 0 (ExtSimplex.vertex 0) < Ψ x 0 ∧
        Ψ x 0 < (p.1.1 1).a (Fin.last _) (ExtSimplex.vertex 0))
    (hG : p.1.2 0 = levelProductGraph T c p.1.1 (fun q w => w.1 + w.2 • ∇ T q) e) :
    IsSurface φ p o fun x => planeCoords (Ψ x) := by
  have hmem : ∀ x, T (Ψ x) = c := fun x => hΨr.le (mem_range_self x)
  have hgrad : Continuous fun x => ∇ T (Ψ x) :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.continuous.comp
      (hT.continuous_fderiv (by simp))).comp hΨ.continuous
  have hdT : ∀ x v, fderiv ℝ T (Ψ x) (mfderiv (𝓡 2) (𝓡 3) Ψ x v) = 0 :=
    fderiv_mfderiv_level hT hΨ hmem
  have hde : ∀ x v, mfderiv (𝓡 2) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 2 → ℝ)) (fun x => planeCoords (Ψ x)) x
      v = planeCoords (mfderiv (𝓡 2) (𝓡 3) Ψ x v) := fun x v =>
    mfderiv_continuousLinearMap_comp planeCoords (hΨ.mdifferentiableAt (by simp)) v
  have hpl : Injective planeCoords := LeftInverse.injective (g := spaceCoords)
    spaceCoords_planeCoords
  have hrange : ∀ x u, fderiv ℝ T (Ψ x) u = 0 → ∃ v, mfderiv (𝓡 2) (𝓡 3) Ψ x v = u :=
    exists_mfderiv_eq hT hΨ hΨd hmem hor
  let f : S × ℝ → OrthonormalFrameB 3 E := fun z => e ⟨Ψ z.1, hP _ (hmem z.1)⟩
  let M : S × ℝ → ((Fin 1 → ℝ) × (Fin 2 → ℝ)) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := fun z =>
    spaceCoords.comp (ContinuousLinearMap.fst ℝ _ _) +
      (ContinuousLinearMap.snd ℝ _ _).smulRight (∇ T (Ψ z.1))
  have hf : Continuous f :=
    e.continuous.comp ((hΨ.continuous.comp continuous_fst).subtype_mk _)
  have hA : Continuous fun w : (S × ℝ) × (((Fin 1 → ℝ) × (Fin 2 → ℝ)) × ℝ) =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (f w.1).proj
        ((f w.1).basis.repr.symm (M w.1 w.2)) :=
    continuous_repr_symm (hf.comp continuous_fst)
      ((spaceCoords.continuous.comp (continuous_fst.comp continuous_snd)).add
        ((continuous_snd.comp continuous_snd).smul
          (hgrad.comp (continuous_fst.comp continuous_fst))))
  have hproj : Continuous fun z => (f z).proj := OrthonormalFrameB.continuous_proj.comp hf
  have hM : ∀ x h v τ, M (x, h) (mfderiv (𝓡 2) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 2 → ℝ))
      (fun x => planeCoords (Ψ x)) x v, τ) =
        (show EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡 2) (𝓡 3) Ψ x v) + τ • ∇ T (Ψ x) :=
    fun x h v τ => by
    rw [hde]
    exact congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u + τ • ∇ T (Ψ x))
      (spaceCoords_planeCoords _)
  refine ⟨planeCoords.contMDiff.comp hΨ, hpl.comp hΨi, fun x v w h => hΨd x (hpl ?_),
    fun x => hbtw x, fun z => (f z).proj,
    fun z => (f z).basis.repr.symm.toLinearEquiv.toLinearMap.comp (M z).toLinearMap, hproj, hA,
    fun h => ⟨hproj.comp (continuous_id.prodMk continuous_const),
      hA.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd), fun x b hb => ?_⟩,
    ?_⟩
  · exact (hde x v).symm.trans (h.trans (hde x w))
  · obtain ⟨y, hy⟩ := he ⟨Ψ x, hP _ (hmem x)⟩
    obtain ⟨y', hy'⟩ := y.exists_recombine (hor x b hb)
    refine ⟨y', fun i => Eq.trans ?_ ((sum_smul_congr hy _).trans (hy' i))⟩
    refine congrArg (TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) _) ?_
    change (f (x, h)).basis.repr.symm (M (x, h) _) = _
    rw [← OrthonormalBasis.sum_repr_symm]
    refine Finset.sum_congr rfl fun j _ => congrArg (fun t : ℝ => t • _) ?_
    have hz : ∀ a b : EuclideanSpace ℝ (Fin 3), a + (0 : ℝ) • b = a := fun a b => by simp
    fin_cases i
    · exact congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w j) ((hM x h _ 0).trans (hz _ _))
    · exact congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w j) ((hM x h _ 0).trans (hz _ _))
    · show (spaceCoords 0 + (1 : ℝ) • ∇ T (Ψ x)) j = ∇ T (Ψ x) j
      simp
  · rw [hG]
    refine Set.ext fun w => ⟨?_, ?_⟩
    · rintro ⟨⟨q, hq⟩, u, t, τ, hTq, hu, hbox, rfl⟩
      obtain ⟨x, rfl⟩ := hΨr.ge hTq
      obtain ⟨v, rfl⟩ := hrange x u hu
      refine ⟨((0 : Fin 0 → ℝ), x, t), ?_, v, τ, Prod.ext (Prod.ext (productPoint_planeCoords Ψ _)
        ((congrArg (fun u => extendZeroProd 1 3 (withHeight 1 (u, τ))) (hde x v)).trans
          (extendZeroProd_planeCoords _ τ))) ?_⟩
      · have h2 := hbox 2
        exact ⟨(congrArg _ (ExtSimplex.eq_vertex_zero _)).trans_lt h2.1,
          h2.2.trans_eq (congrArg _ (ExtSimplex.eq_vertex_zero _).symm)⟩
      · exact congrArg (fun u => TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (f (x, t)).proj
          ((f (x, t)).basis.repr.symm u)) (hM x t v τ)
    · rintro ⟨⟨s, x, t⟩, ht, v, τ, rfl⟩
      refine ⟨⟨Ψ x, hP _ (hmem x)⟩, mfderiv (𝓡 2) (𝓡 3) Ψ x v, t, τ, hmem x, hdT x v, ?_,
        Prod.ext (Prod.ext (productPoint_planeCoords Ψ _)
          ((congrArg (fun u => extendZeroProd 1 3 (withHeight 1 (u, τ))) (hde x v)).trans
            (extendZeroProd_planeCoords _ τ))) ?_⟩
      · intro i
        fin_cases i
        · exact ⟨((p.1.1 0).lt 0 _).trans (hbtw x).1.1, (hbtw x).1.2.trans ((p.1.1 0).lt _ _)⟩
        · exact ⟨((p.1.1 1).lt 0 _).trans (hbtw x).2.1, (hbtw x).2.2.trans ((p.1.1 1).lt _ _)⟩
        · exact ⟨(congrArg _ (ExtSimplex.eq_vertex_zero _).symm).trans_lt ht.1,
            ht.2.trans_eq (congrArg _ (ExtSimplex.eq_vertex_zero _))⟩
      · exact congrArg (fun u => TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (f (x, t)).proj
          ((f (x, t)).basis.repr.symm u)) (hM x t v τ)

omit [TopologicalSpace S] in
/-- **A band of the graph joined to the product of its level.** Let the height be regular on the
band of radius `r` round `c`, compact and between the intervals of the first two directions, and
let `v` be the graph over this band. Then an edge over the band joins `v` to the product of the
level with the interval of `v`, the upward direction going to the gradient. -/
theorem exists_levelEdge (hT : ContDiff ℝ ∞ T) (hr : 0 < r)
    (hK : IsCompact {q | T q ∈ Icc (c - r) (c + r)})
    (hreg : ∀ q, |T q - c| ≤ r → fderiv ℝ T q ≠ 0)
    {v : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌}
    (hI : (v.1.1 2).a 0 (ExtSimplex.vertex 0) = c - r ∧
      (v.1.1 2).b (Fin.last _) (ExtSimplex.vertex 0) = c + r)
    (hbtw : ∀ q, |T q - c| ≤ r → ((v.1.1 0).b 0 (ExtSimplex.vertex 0) < q 1 ∧
        q 1 < (v.1.1 0).a (Fin.last _) (ExtSimplex.vertex 0)) ∧
      (v.1.1 1).b 0 (ExtSimplex.vertex 0) < q 0 ∧
        q 0 < (v.1.1 1).a (Fin.last _) (ExtSimplex.vertex 0))
    {P : EuclideanSpace ℝ (Fin 3) → Prop} (e : C(Subtype P, OrthonormalFrameB 3 E))
    (hP : ∀ q, |T q - c| < r → P q)
    (hv : v.1.2 0 = heightGraph T e ∩ {w | w.1.1.2 ∈ boxFamily v.1.1}) :
    ∃ σ : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋1⦌,
      (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)).δ 1 σ = v ∧ IsBetween σ ∧
      σ.1.1 = (fun k => (v.1.1 k).segment (v.1.1 k)) ∧
      (∀ f : EuclideanSpace ℝ (Fin 3) → OrthonormalFrameB 3 E, (∀ q : Subtype P, f q.1 = e q) →
        σ.1.2 0 = retimeGraph T c σ.1.1 f) ∧
      (∀ z ∈ GraphInf.support (EuclideanSpace ℝ (Fin 3)) E (σ.1.2 0), ∃ x : Total 1 3 1,
        z = x.toInf ∧ |T (heightSpace 1 x.toAmbient) - c| < r) ∧
      ((((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)).δ 0 σ).1.1 = v.1.1 ∧
      ((((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)).δ 0 σ).1.2 0 =
        levelProductGraph T c v.1.1 (fun q w => w.1 + w.2 • ∇ T q) e := by
  let B := ((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)
  have habs : ∀ q, T q ∈ Ioo (c - r) (c + r) ↔ |T q - c| < r := fun q => by
    rw [abs_lt]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have habs' : ∀ q, T q ∈ Icc (c - r) (c + r) → |T q - c| ≤ r := fun q h =>
    abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩
  have hboxI : ∀ i s, ((v.1.1 i).segment (v.1.1 i)).b 0 s = (v.1.1 i).b 0 (ExtSimplex.vertex 0) ∧
      ((v.1.1 i).segment (v.1.1 i)).a (Fin.last _) s =
        (v.1.1 i).a (Fin.last _) (ExtSimplex.vertex 0) := fun i s =>
    ⟨(segment_self_apply _ _ s).2, (segment_self_apply _ _ s).1⟩
  have hcoord : ∀ x : Total 1 3 1, x.2.1 0 = heightSpace 1 x.toAmbient 1 ∧
      x.2.1 1 = heightSpace 1 x.toAmbient 0 := fun x => by
    constructor <;> simp [heightSpace, heightProjection, Total.toAmbient]
  let e' : C({q : EuclideanSpace ℝ (Fin 3) // c - r < T q ∧ T q < c + r},
      OrthonormalFrameB 3 E) :=
    e.comp ⟨fun q => ⟨q.1, hP _ ((habs _).1 q.2)⟩, continuous_subtype_val.subtype_mk _⟩
  obtain ⟨σ, hσI, hσf, hσ0, hσ1, hσS, hG0, hG1⟩ := exists_retimedEdge (E := E) (c := c) hT
    (L := surfaceLevel) v.1.1 v.1.1 ⟨hI.1.ge, hI.1.ge⟩ ⟨hI.2.le, hI.2.le⟩
    ⟨by linarith, by linarith⟩ hK (fun x _ hx => hreg _ (habs' _ hx))
    (fun x _ hx i j h1 h2 => by
      obtain ⟨h0, h1'⟩ := hbtw _ (habs' _ hx)
      rw [(segment_self_apply _ j _).1] at h1
      rw [(segment_self_apply _ j _).2] at h2
      fin_cases i
      · replace h1 := h1.trans_eq (hcoord x).1
        replace h2 := (hcoord x).1.symm.trans_le h2
        exfalso
        fin_cases j
        · exact not_le.2 h0.1 h2
        · exact not_le.2 h0.2 h1
      · replace h1 := h1.trans_eq (hcoord x).2
        replace h2 := (hcoord x).2.symm.trans_le h2
        exfalso
        fin_cases j
        · exact not_le.2 h1'.1 h2
        · exact not_le.2 h1'.2 h1
      · obtain ⟨u, hu⟩ : ∃ u, fderiv ℝ T (heightSpace 1 x.toAmbient) u ≠ 0 := by
          by_contra h
          push Not at h
          exact hreg _ (habs' _ hx) (ContinuousLinearMap.ext h)
        refine ⟨u, hu, fun i' hi' => ?_⟩
        obtain rfl : i' = 2 := le_antisymm (Fin.le_last i') hi'
        rfl) e'
  have hδ : ∀ k : Fin 2, SimplexCategory.δ k.rev = SimplexCategory.const ⦋0⦌ ⦋1⦌ k := fun k =>
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by
      fin_cases k <;> fin_cases i <;> rfl))
  have hδ₁ : B.δ 1 σ = B.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op σ := by
    rw [← hδ 0]
    rfl
  have hδ₀ : B.δ 0 σ = B.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op σ := by
    rw [← hδ 1]
    rfl
  refine ⟨σ, ?_, ?_, hσI, fun f hf => hσf f fun q => hf ⟨q.1, hP _ ((habs _).1 q.2)⟩,
    fun z hz => ?_, ?_, ?_⟩
  · rw [hδ₁]
    refine Subtype.ext (Prod.ext hσ0 (funext fun β => ?_))
    obtain rfl : β = 0 := Subsingleton.elim (α := Fin 1) _ _
    refine hG0.trans (Eq.trans ?_ hv.symm)
    refine Set.ext fun w => ⟨?_, ?_⟩
    · rintro ⟨q, u, hq, rfl⟩
      exact ⟨⟨⟨q.1, hP _ ((habs _).1 q.2)⟩, u, rfl⟩, hq⟩
    · rintro ⟨⟨q, u, rfl⟩, hq⟩
      have h2 : (heightPoint T q.1).2 ∈ boxFamily v.1.1 := hq
      exact ⟨⟨q.1, hI.1.symm.trans_lt (h2 2).1, (h2 2).2.trans_eq hI.2⟩, u, h2, rfl⟩
  · intro y hy i hi
    obtain ⟨x, rfl, -, hx⟩ := hσS y hy
    obtain ⟨h0, h1⟩ := hbtw _ (habs' _ ⟨hx.1.le, hx.2.le⟩)
    rw [hσI, (hboxI i _).1, (hboxI i _).2]
    fin_cases i
    · exact (hcoord x).1 ▸ h0
    · exact (hcoord x).2 ▸ h1
    · exact absurd hi (by simp)
  · obtain ⟨x, rfl, -, hx⟩ := hσS z hz
    exact ⟨x, rfl, (habs _).1 hx⟩
  · rw [hδ₀]
    exact hσ1
  · rw [hδ₀]
    refine hG1.trans (Set.ext fun w => ⟨?_, ?_⟩)
    · rintro ⟨q, u, t, τ, hq, hu, hb, rfl⟩
      exact ⟨⟨q.1, hP _ ((habs _).1 q.2)⟩, u, t, τ, hq, hu, hb, rfl⟩
    · rintro ⟨q, u, t, τ, hq, hu, hb, rfl⟩
      exact ⟨⟨q.1, by linarith, by linarith⟩, u, t, τ, hq, hu, hb, rfl⟩

variable [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 3) Q]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E]

/-- **The path from a level of a chain.** At a regular value of a chain of the graph of a height
the object of the chain is joined by a path of closed cells over the band to the surface of the
level, oriented so that its positive bases followed by the gradient are positive. -/
theorem exists_levelPath (hT : ContDiff ℝ ∞ T) {m : ℕ} {ts : Fin (m + 1) → ℝ} (hts : Monotone ts)
    (hr : 0 < r) (hr1 : r ≤ 1) (i : Fin (m + 1))
    (hK : IsCompact {q | T q ∈ Icc (ts i - r) (ts i + r)})
    (hregion : ∀ q, |T q - ts i| ≤ r → |q 0| < 2 ∧ |q 1| < 2)
    (hreg : ∀ q, |T q - ts i| ≤ r → fderiv ℝ T q ≠ 0)
    {P : EuclideanSpace ℝ (Fin 3) → Prop} (e : C(Subtype P, OrthonormalFrameB 3 E))
    (hP : ∀ q, |T q - ts i| < r → P q)
    (he : ∀ q, ∃ y : PositiveFrame φ, ∀ i,
      (⟨(e q).proj, (e q).basis i⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E) = ⟨y.proj, y.vec i⟩)
    {t : (((oriented E).obj (1 : ℕ)).obj
      (op (loopIndex 2 ((consFunctor 0).obj (⦋m⦌, zeroIndex 0))))) _⦋0⦌}
    (htI : t.1.1 = chainIntervals ts hts hr) (htG : t.1.2 0 = heightGraph T e)
    (ht : closedCells.HasUnitFaces 2 (n := 1) (oriented E)
      ((consFunctor 0).obj (⦋m⦌, zeroIndex 0)) t)
    {x : (closedCells 2 (n := 1) (oriented E)).Obj}
    (hx : ((closedCells 2 (n := 1) (oriented E)).zeroSlice.map
        (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op).app (op ⦋0⦌) (loopedCell (oriented E) ⦋m⦌ t ht) =
      (closedCells 2 (n := 1) (oriented E)).objZero x)
    (hΨ : ContMDiff (𝓡 2) (𝓡 3) ∞ Ψ) (hΨi : Injective Ψ)
    (hΨd : ∀ x, Injective (mfderiv (𝓡 2) (𝓡 3) Ψ x)) (hΨr : range Ψ = {q | T q = ts i})
    (hor : ∀ x (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) x)),
      b.orientation = o.toFun x → 0 < (Matrix.of fun i j : Fin 3 => (![
        mfderiv (𝓡 2) (𝓡 3) Ψ x (b (Fin.cast finrank_euclideanSpace_fin.symm 0)),
        mfderiv (𝓡 2) (𝓡 3) Ψ x (b (Fin.cast finrank_euclideanSpace_fin.symm 1)),
        ∇ T (Ψ x)] : Fin 3 → EuclideanSpace ℝ (Fin 3)) i j).det) :
    ∃ (p : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌)
      (hp : IsSurface φ p o fun x => planeCoords (Ψ x))
      (σ : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋1⦌)
      (γ : Δ[1] ⟶ (closedCells 2 (n := 1) (oriented E)).obj (op (zeroIndex 1))),
      p.1.1 = (fun k => (chainIntervals ts hts hr k).reindex
        (loopIndexMap 2 (vertexIndex i) k).toOrderHom) ∧
      p.1.2 0 = levelProductGraph T (ts i) p.1.1 (fun q w => w.1 + w.2 • ∇ T q) e ∧
      (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)).δ 0 σ = p ∧ IsBetween σ ∧
      σ.1.1 = (fun k => (p.1.1 k).segment (p.1.1 k)) ∧
      (∀ f : EuclideanSpace ℝ (Fin 3) → OrthonormalFrameB 3 E, (∀ q : Subtype P, f q.1 = e q) →
        σ.1.2 0 = retimeGraph T (ts i) σ.1.1 f) ∧
      (∀ z ∈ GraphInf.support (EuclideanSpace ℝ (Fin 3)) E (σ.1.2 0), ∃ x : Total 1 3 1,
        z = x.toInf ∧ |T (heightSpace 1 x.toAmbient) - ts i| < r) ∧
      γ ≫ closedCells.toCell 2 (n := 1) (oriented E) (zeroIndex 1) = SSet.yonedaEquiv.symm σ ∧
      (∀ hu, γ = familyLift 2 (n := 1) (oriented E) (zeroIndex 1) (SSet.yonedaEquiv.symm σ) hu) ∧
      intervalVertex 0 ≫ γ = SSet.const x ∧
      intervalVertex 1 ≫ γ = SSet.const (surfaceObj p hp.hasUnitFaces) := by
  let v : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌ :=
    (((oriented E).obj (1 : ℕ)).map (loopIndexMap 2 (vertexIndex i)).op).app (op ⦋0⦌) t
  have hvI : v.1.1 = fun k => (chainIntervals ts hts hr k).reindex
      (loopIndexMap 2 (vertexIndex i) k).toOrderHom := by
    rw [← htI]
    rfl
  have hbtw : ∀ q, |T q - ts i| ≤ r → ((v.1.1 0).b 0 (ExtSimplex.vertex 0) < q 1 ∧
        q 1 < (v.1.1 0).a (Fin.last _) (ExtSimplex.vertex 0)) ∧
      (v.1.1 1).b 0 (ExtSimplex.vertex 0) < q 0 ∧
        q 0 < (v.1.1 1).a (Fin.last _) (ExtSimplex.vertex 0) := by
    intro q hq
    obtain ⟨hx, hy⟩ := hregion q hq
    rw [abs_lt] at hx hy
    rw [hvI]
    exact ⟨⟨show -4 + r < q 1 by linarith [hy.1], show q 1 < 4 - r by linarith [hy.2]⟩,
      show -4 + r < q 0 by linarith [hx.1], show q 0 < 4 - r by linarith [hx.2]⟩
  have hv : v.1.2 0 = heightGraph T e ∩ {w | w.1.1.2 ∈ boxFamily v.1.1} := by
    rw [← htG]
    rfl
  obtain ⟨σ, h₁, hσ, hσI, hσf, hS, hI₀, hG₀⟩ := exists_levelEdge hT hr hK hreg
    (by rw [hvI]; exact ⟨rfl, rfl⟩) hbtw e hP hv
  have hp : IsSurface φ ((((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)).δ 0 σ) o
      fun x => planeCoords (Ψ x) :=
    isSurface_levelProduct hT hΨ hΨi hΨd hΨr hor (fun q hq => hP q (by simpa [hq] using hr)) e he
      (fun s => by
        rw [hI₀]
        exact hbtw _ (by simpa [show T (Ψ s) = ts i from hΨr.le (mem_range_self s)] using hr.le))
      (by rw [hI₀]; exact hG₀)
  obtain ⟨γ, hγ, hγl, hγ₀, hγ₁⟩ := exists_closedPath_of_avoids hσ.avoidsIntervals
    (ht.map_loopIndexMap (vertexIndex i)) hp.hasUnitFaces h₁ rfl
  exact ⟨_, hp, σ, γ, hI₀.trans hvI, by rw [hI₀]; exact hG₀, rfl, hσ, by rw [hI₀]; exact hσI, hσf, hS, hγ, hγl,
    hγ₀.trans (congrArg SSet.const (eq_ofCell_vertex ht hx).symm), hγ₁⟩

end FusionFieldTheory.Handles.Tower
