import Canon.Lemmas.Bordism.HalationPointChain
import Canon.Lemmas.Manifold.ImmersionCriterion

/-!
# The integers in the line and in the plane

The integers are a smooth manifold of dimension `0` with infinitely many points, so it is not
compact. They embed in the line, and in the plane along the `x`-axis. Both embeddings are
cooriented by a constant frame, and the germ of the `x`-axis is an inclusion of the halation in the
line into the halation in the plane.
-/

open CategoryTheory Manifold Module TopologicalSpace Topology SmoothManifoldCat HalationModels
open scoped ContDiff

noncomputable section

namespace ComplementaryLemmas.IntegerPoints

/-! ### Coorientations over a manifold of dimension `0` -/

section Frame

variable {X Y : SmoothManifoldCat} (e : X.InteriorEmbedding Y)

/-- A `0`-manifold has no tangent vector but `0`, so the derivative of an embedding of it has no
image but `0`. -/
theorem range_mfderiv_eq_bot (hX : finrank ℝ X.E = 0) (x : X.M) :
    LinearMap.range (mfderiv X.I Y.I e.toFun x :
      TangentSpace X.I x →ₗ[ℝ] TangentSpace Y.I (e.toFun x)) = ⊥ := by
  have hE : Subsingleton X.E := Module.finrank_zero_iff.1 hX
  have : Subsingleton (TangentSpace X.I x) := hE
  refine LinearMap.range_eq_bot.2 (LinearMap.ext fun v => ?_)
  rw [Subsingleton.elim v 0, map_zero]
  rfl

/-- Over a `0`-manifold a frame of the model space of `Y` is a frame of every normal space of an
embedding into `Y`. -/
def normalBasis (hX : finrank ℝ X.E = 0) (b : Basis (Fin e.codim) ℝ Y.E) (x : X.M) :
    Basis (Fin e.codim) ℝ (e.normalSpace x) :=
  (show Basis (Fin e.codim) ℝ (TangentSpace Y.I (e.toFun x)) from b).map
    (Submodule.quotEquivOfEqBot _ (range_mfderiv_eq_bot e hX x)).symm

/-- Over a `0`-manifold with the discrete topology a constant frame coorients every embedding. -/
def coorientation [DiscreteTopology X.M] (hX : finrank ℝ X.E = 0)
    (b : Basis (Fin e.codim) ℝ Y.E) : e.Coorientation where
  orientation x := (normalBasis e hX b x).orientation
  exists_frame _ := ⟨Set.univ, Filter.univ_mem, fun k x => ⟨e.toFun x, b k⟩,
    fun _ => continuous_of_discreteTopology, fun _ _ => rfl,
    fun x _ => ⟨normalBasis e hX b x, fun _ => Basis.map_apply _ _ _, rfl⟩⟩

end Frame

/-! ### The integers -/

/-- The integers, a smooth manifold of dimension `0`. -/
def integers : SmoothManifoldCat :=
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 0)) ℤ := ChartedSpace.ofDiscreteTopology
  { E := EuclideanSpace ℝ (Fin 0)
    H := EuclideanSpace ℝ (Fin 0)
    I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))
    M := ℤ
    isManifold := IsManifold.of_discreteTopology _ }

/-- The integers have dimension `0`. -/
theorem finrank_integers : finrank ℝ integers.E = 0 :=
  finrank_euclideanSpace_fin

instance : DiscreteTopology integers.M :=
  inferInstanceAs (DiscreteTopology ℤ)

/-- The integers have no boundary. -/
instance : BoundarylessManifold integers.I integers.M :=
  haveI : integers.I.Boundaryless :=
    inferInstanceAs (𝓘(ℝ, EuclideanSpace ℝ (Fin 0))).Boundaryless
  inferInstance

/-- There are infinitely many integers. -/
instance : Infinite integers.M :=
  inferInstanceAs (Infinite ℤ)

/-- A topological embedding of the integers into a real vector space is a smooth embedding. -/
theorem isSmoothEmbedding_int {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {f : integers.M → V} (hf : IsEmbedding f) :
    IsSmoothEmbedding integers.I 𝓘(ℝ, V) ∞ f := by
  let : ChartedSpace (EuclideanSpace ℝ (Fin 0)) integers.M := integers.chartedSpace
  have : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) ∞ integers.M := integers.isManifold
  refine ⟨isImmersion_of_injective_mfderiv (E := EuclideanSpace ℝ (Fin 0)) (by simp)
    contMDiff_of_discreteTopology fun x => ?_, hf⟩
  have : Subsingleton (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) x) :=
    inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
  exact Function.injective_of_subsingleton _

/-- The integers in the line. -/
def inLine : integers.InteriorEmbedding line where
  toFun := fun k : ℤ => (k : ℝ)
  isSmoothEmbedding := isSmoothEmbedding_int Int.isClosedEmbedding_coe_real.isEmbedding
  range_subset_interior := by simp [ModelWithCorners.interior_eq_univ]

/-- The integers in the plane, along the `x`-axis. -/
def inPlane : integers.InteriorEmbedding plane where
  toFun := fun k : ℤ => ((k : ℝ), (0 : ℝ))
  isSmoothEmbedding := isSmoothEmbedding_int
    ((isEmbedding_prodMkLeft (0 : ℝ)).comp Int.isClosedEmbedding_coe_real.isEmbedding)
  range_subset_interior := by simp [ModelWithCorners.interior_eq_univ]

/-- The integers in the line have dimension `1`, the dimension of the line. -/
theorem dim_inLine : inLine.dim = 1 := by
  simp [InteriorEmbedding.dim]

/-- The integers in the plane have dimension `2`, the dimension of the plane. -/
theorem dim_inPlane : inPlane.dim = 2 := by
  simp [InteriorEmbedding.dim]

/-- The integers have codimension `1` in the line. -/
theorem codim_inLine : inLine.codim = 1 := by
  rw [InteriorEmbedding.codim, dim_inLine, finrank_integers]

/-- The integers have codimension `2` in the plane. -/
theorem codim_inPlane : inPlane.codim = 2 := by
  rw [InteriorEmbedding.codim, dim_inPlane, finrank_integers]

/-- The coorientation of the integers in the line by the vector `1`. -/
def lineCoorientation : inLine.Coorientation :=
  coorientation inLine finrank_integers
    ((Basis.singleton (Fin 1) ℝ).reindex (finCongr codim_inLine.symm))

/-- The coorientation of the integers in the plane by the frame `((1, 0), (0, 1))`. -/
def planeCoorientation : inPlane.Coorientation :=
  coorientation inPlane finrank_integers
    ((Basis.finTwoProd ℝ).reindex (finCongr codim_inPlane.symm))

/-- The integers have a 2-halo, the germs of the line and of the plane around them. -/
theorem exists_twoHalo : Nonempty (ProManifold.TwoHalo integers) := by
  obtain ⟨ψ, hψ, hψi⟩ := InteriorEmbedding.exists_hom_isInducedBy inLine inPlane
    inLine.interiorNbhd xAxisEmbedding.toHom fun _ => rfl
  exact ⟨.ofLt (by rw [finrank_integers]; exact two_pos) inLine.nbhd inPlane.nbhd inLine.toNbhd ψ
    ⟨line, inLine, dim_inLine, ⟨Iso.refl _⟩⟩
    ⟨plane, inPlane, dim_inPlane, ⟨eqToIso (congrArg Under.mk hψ)⟩⟩
    ⟨line, plane, inLine, inPlane, Iso.refl _, eqToIso (congrArg Under.mk hψ),
      inLine.interiorNbhd, xAxisEmbedding, by
        rw [ProManifold.refl_inv_right_comp_eqToIso_hom_right inLine.toNbhd ψ hψ]
        exact hψi⟩
    (Quot.mk _ ⟨line, inLine, Iso.refl _, lineCoorientation⟩)
    (Quot.mk _ ⟨plane, inPlane, eqToIso (congrArg Under.mk hψ), planeCoorientation⟩)⟩

end ComplementaryLemmas.IntegerPoints

end
