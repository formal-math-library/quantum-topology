/-
Restriction of a framing of a manifold to an open subset.
-/
import Canon.Manifold.TangentFraming
import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# Framings of open subsets

An open subset `U` of a manifold `M` is a manifold, and its tangent space at a point is the
tangent space of `M` at that point.  A framing of `M` restricts to a framing of `U`.

## Main results

* `FactorizationHomology.continuous_tangentBundle_opens_val`: the map from the tangent bundle
  of `U` to the tangent bundle of `M` is continuous.
* `FactorizationHomology.isTangentFraming_opens`: the restriction of a framing is a framing.
-/

open scoped Manifold Topology
open Bundle

namespace FactorizationHomology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The second component of a tangent vector in the trivialisation of the tangent bundle at a
point is its image under the derivative of the change of coordinates. -/
theorem trivializationAt_tangentBundle_snd (p₀ p : M) (v : TangentSpace I p) :
    (trivializationAt E (TangentSpace I) p₀ (⟨p, v⟩ : TangentBundle I M)).2 =
      tangentCoordChange I p p₀ p v :=
  rfl

/-- In the trivialisations at a point of an open subset, a tangent vector of the open subset
has the coordinates of the same tangent vector of the manifold. -/
theorem trivializationAt_opens_snd (U : TopologicalSpace.Opens M) (p₀ p : U) (v : E) :
    (trivializationAt E (TangentSpace I) p₀ (⟨p, v⟩ : TangentBundle I U)).2 =
      (trivializationAt E (TangentSpace I) (p₀ : M) (⟨(p : M), v⟩ : TangentBundle I M)).2 :=
  (trivializationAt_tangentBundle_snd (I := I) (M := U) p₀ p v).trans
    ((DFunLike.congr_fun (Manifold.tangentCoordChange_opens U p p₀) v).trans
      (trivializationAt_tangentBundle_snd (I := I) (p₀ : M) (p : M) v).symm)

/-- The map from the tangent bundle of an open subset to the tangent bundle of the manifold,
which sends a tangent vector to the same vector at the same point, is continuous. -/
theorem continuous_tangentBundle_opens_val (U : TopologicalSpace.Opens M) :
    Continuous fun x : TangentBundle I U => (⟨(x.proj : M), x.2⟩ : TangentBundle I M) := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨(continuous_subtype_val.comp
    (FiberBundle.continuous_proj E (TangentSpace I (M := U)))).continuousAt, ?_⟩
  have h := ((FiberBundle.continuousAt_totalSpace (F := E) (E := TangentSpace I (M := U))
    (fun x : TangentBundle I U => x) (x₀ := x₀)).1 continuousAt_id).2
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  obtain ⟨p, v⟩ := x
  exact trivializationAt_opens_snd (I := I) U x₀.proj p v

/-- The restriction of a framing of a manifold to an open subset is a framing of the open
subset. -/
theorem isTangentFraming_opens {n : ℕ} {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {F : (p : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I p}
    (hF : Manifold.IsTangentFraming F) (U : TopologicalSpace.Opens M) :
    Manifold.IsTangentFraming (I := I) (M := U) fun p : U => F (p : M) := by
  constructor
  · refine continuous_iff_continuousAt.2 fun q₀ => ?_
    rw [FiberBundle.continuousAt_totalSpace]
    refine ⟨continuous_fst.continuousAt, ?_⟩
    have hM : ContinuousAt (fun q : M × EuclideanSpace ℝ (Fin n) =>
        (⟨q.1, F q.1 q.2⟩ : TangentBundle I M)) ((q₀.1 : M), q₀.2) := hF.1.continuousAt
    have hM2 := ((FiberBundle.continuousAt_totalSpace _ _).1 hM).2
    have hι : ContinuousAt (fun q : U × EuclideanSpace ℝ (Fin n) => ((q.1 : M), q.2)) q₀ :=
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).continuousAt
    have h := ContinuousAt.comp (f := fun q : U × EuclideanSpace ℝ (Fin n) => ((q.1 : M), q.2))
      hM2 hι
    refine h.congr (Filter.Eventually.of_forall fun q => ?_)
    exact (trivializationAt_opens_snd (E := EuclideanSpace ℝ (Fin n)) (I := I) U q₀.1 q.1
      (F (q.1 : M) q.2)).symm
  · have h := hF.2.comp (continuous_tangentBundle_opens_val (I := I) U)
    exact ((FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin n))
      (TangentSpace I (M := U)))).prodMk (continuous_snd.comp h)

end FactorizationHomology
