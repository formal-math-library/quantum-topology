/-
Maps of principal bundles and the connections they pull back.
-/
import Canon.ChernSimons.Classical.UniversalData
import Canon.Lemmas.Gauge.BundleMapInverse
import Canon.Lemmas.Gauge.ConnectionPullback

/-!
# Maps of bundles with connections

The sets `PrincipalBundle.connectionMaps` sort the maps of principal bundles by connections: a
smooth map of total spaces that commutes with the group pulls a connection back to exactly one
connection.  A map over a diffeomorphism of the bases has an inverse in the other direction, so over
the identity these maps are the morphisms of a groupoid.

## Main results

* `PrincipalBundle.existsUnique_mem_connectionMaps`: the pulled back connection.
* `PrincipalBundle.exists_inverse_mem_connectionMaps`: inverses.
-/

open MulOpposite Manifold
open scoped Manifold ContDiff

namespace PrincipalBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {EB HB EY HY : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {IY : ModelWithCorners ℝ EY HY} {B Y : Type} [TopologicalSpace B] [ChartedSpace HB B]
  [IsManifold IB ∞ B] [TopologicalSpace Y] [ChartedSpace HY Y] [IsManifold IY ∞ Y]
  {EP HP EQ HQ : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {P : PrincipalBundle.{0} G B} [ChartedSpace HP P.E]
  [IsManifold IP ∞ P.E] {Q : PrincipalBundle.{0} G Y} [ChartedSpace HQ Q.E] [IsManifold IQ ∞ Q.E]
  {Θ : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G} {F : Q.E → P.E}

/-- **A map of principal bundles pulls a connection back to exactly one connection**, and it is a
map of the bundles with these connections. -/
theorem existsUnique_mem_connectionMaps {hP : P.IsSmooth IB I IP} (hΘ : P.IsConnection I IP hP Θ)
    (hQ : Q.IsSmooth IY I IQ) (hF : ContMDiff IQ IP ∞ F)
    (hg : ∀ (g : G) q, F (op g • q) = op g • F q) :
    ∃! A : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G,
      Q.IsConnection I IQ hQ A ∧ F ∈ connectionMaps Θ A :=
  ⟨_, ⟨isConnection_comp_mfderiv hQ hF hg hΘ, hF, hg, fun _ => rfl⟩,
    fun _ hA => (funext hA.2.2.2).symm⟩

/-- **Maps of bundles with connections over a diffeomorphism of the bases are invertible.** -/
theorem exists_inverse_mem_connectionMaps (hP : P.IsSmooth IB I IP) (hQ : Q.IsSmooth IY I IQ)
    {A : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G} (hF : F ∈ connectionMaps Θ A)
    (φ : Y ≃ₘ⟮IY, IB⟯ B) (hφ : ∀ q, P.proj (F q) = φ (Q.proj q)) :
    ∃ F' ∈ connectionMaps A Θ, (∀ q, F' (F q) = q) ∧ ∀ p, F (F' p) = p := by
  obtain ⟨χ, hχ, hχg, hχF, hFχ⟩ := hP.exists_inverse hQ hF.1 hF.2.1 φ hφ
  refine ⟨χ, ⟨hχ, hχg, fun p => ?_⟩, hχF, hFχ⟩
  rw [← hF.2.2 (χ p)]
  exact comp_mfderiv_inverse (hF.1.mdifferentiable (by simp)) (hχ.mdifferentiable (by simp)) hFχ Θ p

end PrincipalBundle
