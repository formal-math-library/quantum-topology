import Canon.AlgebraicTopology.Spectrum.Equivariant.Diagram.Universe
import Canon.Lemmas.ComplementaryLemmas.EquivariantLSpectrum.Conjugation
import Canon.Lemmas.FoundationalLemmas.SphereLSpectrum.Suspension

/-!
# The sphere 𝕃-prespectrum

The spheres `S^V` of the indexing spaces of a `G`-universe form an `𝕃`-prespectrum: the pair `(f,
w)` acts by `v ↦ f v + w`.

## Main definitions

* `ComplementaryLemmas.sphereGL`: the sphere `𝕃`-prespectrum.
-/

open CategoryTheory CoordinateFree OnePoint Topology

noncomputable section

namespace ComplementaryLemmas

variable {G : Type} [Group G] [TopologicalSpace G]
  {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] (𝒰 : GUniverse G U)

instance (V : 𝒰.indexingSet) : FiniteDimensional ℝ V.1 := V.2.1

/-- The action of `G` on an indexing space. -/
def levelAct (V : 𝒰.indexingSet) (g : G) (v : V.1) : V.1 := ⟨𝒰.act g v, V.2.2 g v v.2⟩

/-- `G` acts continuously on an indexing space. -/
theorem continuous_levelAct (V : 𝒰.indexingSet) :
    Continuous fun q : G × V.1 => levelAct 𝒰 V q.1 q.2 := by
  refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun ⟨g, v⟩ => ?_) _
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have h₁ : ∀ᶠ q : G × V.1 in nhds (g, v), dist (𝒰.act q.1 v) (𝒰.act g v) < ε / 2 :=
    (Metric.tendsto_nhds.1 (((𝒰.continuous_act v).comp continuous_fst).tendsto (g, v))) _
      (half_pos hε)
  have h₂ : ∀ᶠ q : G × V.1 in nhds (g, v), dist q.2 v < ε / 2 :=
    (Metric.tendsto_nhds.1 (continuous_snd.tendsto (g, v))) _ (half_pos hε)
  filter_upwards [h₁, h₂] with q hq₁ hq₂
  refine (dist_triangle _ (𝒰.act q.1 v) _).trans_lt ?_
  rw [(𝒰.act q.1).dist_map]
  exact (add_lt_add hq₂ hq₁).trans_eq (add_halves ε)

/-- The sphere `𝕃`-prespectrum `V ↦ S^V`, on which `(f, w)` acts by `v ↦ f v + w`. Its
spectrification is the sphere `G`-spectrum `S_G`. -/
def sphereGL : GLPrespectrum 𝒰 where
  toPrespectrum := FoundationalLemmas.SphereLSpectrum.spherePrespectrum 𝒰.indexingSet
  act V g x := OnePoint.map (levelAct 𝒰 V g) x
  continuous_act V := OnePoint.continuous_map_uncurry_of_norm_eq _ (continuous_levelAct 𝒰 V)
    fun g v => (𝒰.act g).norm_map v
  act_one V x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe v => exact congrArg OnePoint.some (Subtype.ext (congrArg (fun e => e (v : U))
        (map_one 𝒰.act)))
  act_mul V g h x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe v => exact congrArg OnePoint.some (Subtype.ext (congrArg (fun e => e (v : U))
        (map_mul 𝒰.act g h)))
  act_base _ _ := rfl
  structureMap_act V W h g x a b hb := by
    induction x using OnePoint.rec with
    | infty =>
      exact (FoundationalLemmas.SphereLSpectrum.spherePrespectrum _).structureMap_base V W h _
    | coe v =>
      refine congrArg OnePoint.some (Subtype.ext ?_)
      change 𝒰.act g v + b = 𝒰.act g (v + a)
      rw [map_add, hb]
  isom p x := OnePoint.map p.move x
  isom_base _ := rfl
  isom_translation h a x := by
    induction x using OnePoint.rec with
    | infty =>
      exact ((FoundationalLemmas.SphereLSpectrum.spherePrespectrum _).structureMap_base _ _ h _).symm
    | coe v => rfl
  isom_comp q p x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe v =>
      refine congrArg OnePoint.some (Subtype.ext ?_)
      change q.isometry (p.isometry v) + (q.isometry p.vector + q.vector) =
        q.isometry (p.isometry v + p.vector) + q.vector
      rw [map_add, add_assoc]
  isom_conj {V W} g p x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe v =>
      refine congrArg OnePoint.some (Subtype.ext ?_)
      change 𝒰.act g (p.isometry (𝒰.act g⁻¹ (𝒰.act g v))) + 𝒰.act g p.vector =
        𝒰.act g (p.isometry v + p.vector)
      rw [map_add, map_inv]
      exact congrArg (fun y => 𝒰.act g (p.isometry y) + _) ((𝒰.act g).symm_apply_apply v)
  continuous_isom _ _ := isThomContinuous_move

end ComplementaryLemmas
