/-
Pull-backs of connections along maps of the base.
-/
import Canon.Lemmas.ChernSimons.LinePushforward
import Canon.Lemmas.Gauge.ConnectionPullback
import Canon.Lemmas.Gauge.SmoothPullback

/-!
# Pull-backs of connections

A connection is pulled back along every smooth map into the base, and the bundle map that does it
has the universal property of the pull-back among the maps that pull back connections.

## Main results

* `PrincipalBundle.IsConnection.exists_pullback`: the pull-back exists.
* `PrincipalBundle.exists_lift_connectionMaps`: its universal property.
-/

open Bundle MulOpposite
open scoped Manifold ContDiff

namespace PrincipalBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {EB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type} [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} {B : Type} [TopologicalSpace B] [ChartedSpace HB B]
  [IsManifold IB ∞ B] {P : PrincipalBundle.{0} G B}
  {EP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type} [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} [ChartedSpace HP P.E] [IsManifold IP ∞ P.E]
  {EY : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY] {HY : Type} [TopologicalSpace HY]
  {IY : ModelWithCorners ℝ EY HY} {Y : Type} [TopologicalSpace Y] [ChartedSpace HY Y]
  [IsManifold IY ∞ Y]
  {Θ : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G}

/-- **A connection is pulled back along every smooth map into the base.** -/
theorem IsConnection.exists_pullback {hP : P.IsSmooth IB I IP} (hΘ : P.IsConnection I IP hP Θ)
    {f : Y → B} (hf : ContMDiff IY IB ∞ f) :
    ∃ (Q : PrincipalBundle.{0} G Y) (_ : ChartedSpace (ModelProd HY H) Q.E)
      (_ : IsManifold (IY.prod I) ∞ Q.E) (hQ : Q.IsSmooth IY I (IY.prod I))
      (A : ∀ q : Q.E, TangentSpace (IY.prod I) q →L[ℝ] GroupLieAlgebra I G) (F : Q.E → P.E),
      Q.IsConnection I (IY.prod I) hQ A ∧ F ∈ connectionMaps Θ A ∧
        ∀ q, P.proj (F q) = f (Q.proj q) := by
  obtain ⟨cs, im, hQ, hF⟩ := hP.exists_isSmooth_pullback (f := ⟨f, hf.continuous⟩) hf
  exact ⟨_, cs, im, hQ, _, _, isConnection_comp_mfderiv hQ hF (fun _ _ => rfl) hΘ,
    ⟨hF, fun _ _ => rfl, fun _ => rfl⟩, fun q => q.2⟩

variable {EQ : Type} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] {HQ : Type} [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {Q : PrincipalBundle.{0} G Y} [ChartedSpace HQ Q.E]
  [IsManifold IQ ∞ Q.E] {A : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G}
  {EZ : Type} [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] {HZ : Type} [TopologicalSpace HZ]
  {IZ : ModelWithCorners ℝ EZ HZ} {Z : Type} [TopologicalSpace Z] [ChartedSpace HZ Z]
  [IsManifold IZ ∞ Z] {ER : Type} [NormedAddCommGroup ER] [NormedSpace ℝ ER] {HR : Type}
  [TopologicalSpace HR] {IR : ModelWithCorners ℝ ER HR} {R : PrincipalBundle.{0} G Z}
  [ChartedSpace HR R.E] [IsManifold IR ∞ R.E]
  {C : ∀ r : R.E, TangentSpace IR r →L[ℝ] GroupLieAlgebra I G}

/-- **A map that pulls back a connection is a pull-back square.**  Every other map that pulls back
the connection factors through it as soon as its map of the bases does. -/
theorem exists_lift_connectionMaps (hP : P.IsSmooth IB I IP) (hQ : Q.IsSmooth IY I IQ)
    (hR : R.IsSmooth IZ I IR) {F : Q.E → P.E} (hF : F ∈ connectionMaps Θ A) {f : Y → B}
    (hf : ∀ q, P.proj (F q) = f (Q.proj q)) {ψ : R.E → P.E} (hψ : ψ ∈ connectionMaps Θ C)
    {b : Z → Y} (hb : ContMDiff IZ IY ∞ b) (h : ∀ r, P.proj (ψ r) = f (b (R.proj r))) :
    ∃ β ∈ connectionMaps A C, (∀ r, Q.proj (β r) = b (R.proj r)) ∧ F ∘ β = ψ := by
  obtain ⟨β, hβ, hβb, hβF⟩ := hP.exists_lift hQ hF.1 hF.2.1 hf hψ.1 (hb.comp hR.contMDiff_proj) h
  refine ⟨β, ⟨hβ, fun g r => eq_of_map_eq hF.2.1 ?_ ?_, fun r => ?_⟩, hβb, funext hβF⟩
  · rw [hβb, Q.proj_smul, hβb]
    exact congrArg b (R.proj_smul _ _)
  · rw [hF.2.1, hβF, hβF, hψ.2.1]
  · have h1 := comp_mfderiv_comp (hF.1.mdifferentiable (by simp)) (hβ.mdifferentiable (by simp)) Θ r
    rw [hF.2.2 (β r), show F ∘ β = ψ from funext hβF] at h1
    rw [← h1]
    exact hψ.2.2 r

end PrincipalBundle
