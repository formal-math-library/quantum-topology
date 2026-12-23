/-
Orientations of a manifold as orientations of its stabilised tangent bundle.
-/
import Canon.Lemmas.Bordism.Higher.OrientationStructures.UniversalBundle
import Canon.Lemmas.Manifold.Orientation.Coorientation

/-!
# Orientations of the stabilised tangent bundle

An orientation of a manifold, followed by the standard orientation of `ℝᵏ`, is an orientation of the
sum of the tangent bundle with the trivial bundle `ℝᵏ`, and every orientation of this sum arises
from exactly one orientation of the manifold.

## Main definitions and results

* `HigherBord.stableOrientation`: the orientation of the sum.
* `HigherBord.isContinuousOrientation_stableOrientation`: it is continuous.
* `HigherBord.existsUnique_stableOrientation_eq`: every continuous orientation arises once.
-/

open Bundle Module Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace HigherBord

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E₀ H) {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] (k : ℕ)

/-- The frames of the tangent bundle, stabilised by `ℝᵏ`, that are constant in the chart at `x₀`. -/
def chartFrame (x₀ x : M) :
    (E₀ × EuclideanSpace ℝ (Fin k)) ≃ₗ[ℝ] TangentSpace I x × EuclideanSpace ℝ (Fin k) :=
  open Classical in
  if h : x ∈ (trivializationAt E₀ (TangentSpace I : M → Type _) x₀).baseSet then
    ((trivializationAt E₀ (TangentSpace I : M → Type _) x₀).linearEquivAt ℝ x h).symm.prodCongr
      (LinearEquiv.refl ℝ _)
  else LinearEquiv.refl ℝ _

variable {I k} in
omit [FiniteDimensional ℝ E₀] in
/-- In the chart the frames are given by the trivialisation of the tangent bundle. -/
theorem chartFrame_eq {x₀ x : M}
    (hx : x ∈ (trivializationAt E₀ (TangentSpace I : M → Type _) x₀).baseSet) :
    chartFrame I k x₀ x =
      ((trivializationAt E₀ (TangentSpace I : M → Type _) x₀).linearEquivAt ℝ x hx).symm.prodCongr
        (LinearEquiv.refl ℝ _) :=
  dif_pos hx

omit [FiniteDimensional ℝ E₀] in
/-- The frames of a chart depend continuously on the point. -/
theorem continuousOn_chartFrame (x₀ : M) (v : E₀ × EuclideanSpace ℝ (Fin k)) :
    ContinuousOn (fun x => (⟨x, chartFrame I k x₀ x v⟩ : TotalSpace (E₀ × EuclideanSpace ℝ (Fin k))
      ((TangentSpace I : M → Type _) ×ᵇ Trivial M (EuclideanSpace ℝ (Fin k)))))
      (trivializationAt E₀ (TangentSpace I : M → Type _) x₀).baseSet := by
  refine (FiberBundle.Prod.isInducing_diag E₀ (TangentSpace I : M → Type _)
    (EuclideanSpace ℝ (Fin k)) (Trivial M (EuclideanSpace ℝ (Fin k)))).continuousOn_iff.2 ?_
  refine ContinuousOn.prodMk ?_ ?_
  · refine ((trivializationAt E₀ (TangentSpace I : M → Type _) x₀).continuousOn_symm.comp
      (continuous_id.prodMk (continuous_const (y := v.1))).continuousOn
        fun x hx => ⟨hx, mem_univ _⟩).congr fun x hx => ?_
    dsimp only
    rw [chartFrame_eq hx]
    rfl
  · refine ((Trivial.homeomorphProd M (EuclideanSpace ℝ (Fin k))).symm.continuous.comp
      (continuous_id.prodMk (continuous_const (y := v.2)))).continuousOn.congr fun x hx => ?_
    dsimp only
    rw [chartFrame_eq hx]
    rfl

variable {I}

/-- An orientation of a manifold, followed by the standard orientation of `ℝᵏ`. -/
def stableOrientation (o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E₀)))
    (x : M) : Orientation ℝ (TangentSpace I x × EuclideanSpace ℝ (Fin k))
      (Fin (finrank ℝ (TangentSpace I x × EuclideanSpace ℝ (Fin k)))) :=
  have : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E₀›
  Orientation.prod (o x) (euclideanOrientation k)

/-- The frames of a chart carry an orientation of the model space to the one of the manifold exactly
when the latter is constant in the chart. -/
theorem congr_chartFrame_eq_iff (o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E₀)))
    {x₀ x : M} (hx : x ∈ (trivializationAt E₀ (TangentSpace I : M → Type _) x₀).baseSet) :
    Orientation.congr (chartFrame I k x₀ x) (stableOrientation k o x₀) = stableOrientation k o x ↔
      ∃ A : TangentSpace I x ≃ₗ[ℝ] TangentSpace I x₀,
        (∀ v, A v = tangentCoordChange I x x₀ x v) ∧
          Orientation.map (Fin (finrank ℝ E₀)) A (o x) = o x₀ := by
  have (y : M) : FiniteDimensional ℝ (TangentSpace I y) := ‹FiniteDimensional ℝ E₀›
  let t := trivializationAt E₀ (TangentSpace I : M → Type _) x₀
  let L : TangentSpace I x ≃ₗ[ℝ] TangentSpace I x₀ := t.linearEquivAt ℝ x hx
  have hL : ∀ v, L v = tangentCoordChange I x x₀ x v := fun v =>
    (congrFun (t.coe_continuousLinearEquivAt_eq (R := ℝ) hx) v).trans
      (DFunLike.congr_fun (TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hx) v)
  have h1 : Orientation.congr (chartFrame I k x₀ x) (stableOrientation k o x₀) =
      Orientation.prod (Orientation.congr L.symm (o x₀)) (euclideanOrientation k) := by
    rw [chartFrame_eq hx]
    refine (Orientation.congr_prodCongr_prod L.symm (LinearEquiv.refl ℝ _) _ _).trans ?_
    rw [Orientation.congr_refl_apply]
  have h2 : Orientation.congr L.symm (o x₀) = o x ↔
      Orientation.map (Fin (finrank ℝ E₀)) L (o x) = o x₀ := by
    have h3 : Orientation.congr L (o x) = Orientation.map (Fin (finrank ℝ E₀)) L (o x) :=
      Orientation.congr_self (V := E₀) L (o x)
    rw [← Orientation.congr_symm, ← h3]
    exact (Equiv.symm_apply_eq _).trans eq_comm
  rw [h1]
  refine ⟨fun h => ⟨L, hL, h2.1 (Manifold.eq_of_orientation_prod_eq (E := E₀) h)⟩, ?_⟩
  rintro ⟨A, hA, hAo⟩
  obtain rfl : A = L := LinearEquiv.ext fun v => (hA v).trans (hL v).symm
  exact congrArg (fun R => Orientation.prod R (euclideanOrientation k)) (h2.2 hAo)

/-- The orientations of the stabilised tangent spaces given by an orientation of the manifold vary
continuously. -/
theorem isContinuousOrientation_stableOrientation (o : Manifold.Orientation I M) :
    IsContinuousOrientation (E₀ × EuclideanSpace ℝ (Fin k))
      (V := (TangentSpace I : M → Type _) ×ᵇ Trivial M (EuclideanSpace ℝ (Fin k)))
      (stableOrientation k o.toFun) := fun x₀ => by
  let t := trivializationAt E₀ (TangentSpace I : M → Type _) x₀
  obtain ⟨U, hUo, hU, hxU⟩ := mem_nhds_iff.1 (Filter.inter_mem (t.open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt' x₀)) (o.locally_const x₀))
  exact ⟨stableOrientation k o.toFun x₀, U, chartFrame I k x₀, hU, hxU, fun x hx =>
    (congr_chartFrame_eq_iff k o.toFun (hUo hx).1).2 (hUo hx).2, fun v =>
      (continuousOn_chartFrame I k x₀ v).mono fun x hx => (hUo hx).1⟩

/-- **Continuous orientations of the stabilised tangent bundle are orientations of the
manifold.** -/
theorem existsUnique_stableOrientation_eq {W : ∀ x : M, Orientation ℝ
      (TangentSpace I x × EuclideanSpace ℝ (Fin k))
      (Fin (finrank ℝ (TangentSpace I x × EuclideanSpace ℝ (Fin k))))}
    (hW : IsContinuousOrientation (E₀ × EuclideanSpace ℝ (Fin k))
      (V := (TangentSpace I : M → Type _) ×ᵇ Trivial M (EuclideanSpace ℝ (Fin k))) W) :
    ∃! o : Manifold.Orientation I M, stableOrientation k o.toFun = W := by
  have (y : M) : FiniteDimensional ℝ (TangentSpace I y) := ‹FiniteDimensional ℝ E₀›
  have h1 : ∀ x, ∃ R : Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E₀)),
      Orientation.prod R (euclideanOrientation k) = W x := fun x => by
    let R₀ : Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ (TangentSpace I x))) :=
      (finBasis ℝ (TangentSpace I x)).orientation
    rcases Orientation.eq_or_eq_neg (W x) (Orientation.prod R₀ (euclideanOrientation k))
      (Fintype.card_fin _) with h | h
    · exact ⟨R₀, h.symm⟩
    · exact ⟨-R₀, (Orientation.prod_neg_left _ _).trans h.symm⟩
  choose o ho using h1
  have ho' : stableOrientation k o = W := funext ho
  refine ⟨⟨o, fun x₀ => ?_⟩, ho', fun o' h => ?_⟩
  · let t := trivializationAt E₀ (TangentSpace I : M → Type _) x₀
    have hx₀ : x₀ ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
    have h1 := (hW.isClopen_setOf_congr_eq (x := fun z : t.baseSet => z.1)
      (T := fun z => chartFrame I k x₀ z.1)
      (fun v => (continuousOn_chartFrame I k x₀ v).comp_continuous continuous_subtype_val
        fun z => z.2) (stableOrientation k o x₀)).isOpen.mem_nhds
      (x := ⟨x₀, hx₀⟩) (by
        refine Eq.trans ?_ (ho x₀)
        refine (congr_chartFrame_eq_iff k o hx₀).2 ⟨LinearEquiv.refl ℝ _, fun v =>
          (tangentCoordChange_self (E := E₀) (mem_extChartAt_source (I := I) x₀)).symm, ?_⟩
        rw [Orientation.map_refl]
        rfl)
    have h2 := t.open_baseSet.isOpenEmbedding_subtypeVal.image_mem_nhds.2 h1
    filter_upwards [h2]
    rintro _ ⟨z, hz, rfl⟩
    exact (congr_chartFrame_eq_iff k o z.2).1 (hz.trans (ho z.1).symm)
  · exact Manifold.Orientation.ext fun x =>
      Manifold.eq_of_orientation_prod_eq (E := E₀) ((congrFun h x).trans (ho x).symm)

end HigherBord
