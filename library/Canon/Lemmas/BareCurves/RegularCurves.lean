/-
Curves near a clean regular curve are isomorphic to it.
-/
import Canon.Lemmas.BareCurves.CleanCurves
import Canon.Lemmas.BareCurves.NearCurveMaps
import Canon.Lemmas.BareCurves.Unique

/-!
# Curves near a regular curve

A clean curve whose linearised equation is onto, and has no solutions but tangent fields, is
isolated: all holomorphic curves that tend to it are isomorphic to it.

## Main result

* `BareCurves.eventually_isIsomorphic`
-/

open Filter Function Manifold Set SkeinCount SingularInstanton Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {i : M → X} {o : Manifold.Orientation (𝓡 3) M}
  {closes : C(Circle, OrientedFrameBundle o) → Prop} {J : EndoField E X} {s : ℤˣ}

/-- Surfaces near a regular curve with complex tangent planes are equal to it up to a
diffeomorphism. -/
theorem exists_forall_comp_eq {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] [CompactSpace S] {u : S → X}
    (hu : IsBorderedCurve J i u) (hs : HasSignFor J i closes u s) :
    ∃ 𝒰 ∈ nearTangent E u, ∀ w ∈ 𝒰, ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ w →
      (∀ p x, structureAt J (w p) (curveDeriv w p x) ∈ range (curveDeriv (E := E) w p)) →
        MapsTo w ((𝓡∂ 2).boundary S) (range i) → ∃ θ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S, w ∘ θ = u := by
  let T := {w : S → X // ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ w ∧
    (∀ p x, structureAt J (w p) (curveDeriv w p x) ∈ range (curveDeriv (E := E) w p)) ∧
      MapsTo w ((𝓡∂ 2).boundary S) (range i)}
  let l : Filter T := comap Subtype.val (nearTangent E u)
  have hJ := hu.isAlmostComplexStructure
  have h := eventually_exists_comp_eq (J' := fun _ : ℝ => J) (e₀ := 0) (l := l) (e := fun _ => 0)
    (v := fun _ => u) (w := Subtype.val) hu hs
    ⟨univ, univ_mem, fun _ _ => hJ, (hJ.contMDiff.comp contMDiff_snd).contMDiffOn⟩
    tendsto_const_nhds
    { tendsto := tendsto_const_pure.mono_right (le_iInf₂ fun q hq => (pure_le_principal _).2 hq.2.2)
      contMDiff := .of_forall fun _ => hu.contMDiff
      mem_range := .of_forall fun _ p x => ⟨turn x, hu.isHolomorphic p x⟩
      mapsTo := .of_forall fun _ => hu.mapsTo }
    { tendsto := tendsto_comap
      contMDiff := .of_forall fun w => w.2.1
      mem_range := .of_forall fun w => w.2.2.1
      mapsTo := .of_forall fun w => w.2.2.2 } (fun _ => hu.contMDiff) fun w => w.2.1
  obtain ⟨𝒰, h𝒰, h1⟩ := mem_comap.1 h
  exact ⟨𝒰, h𝒰, fun w hw h2 h3 h4 => h1 (show (⟨w, h2, h3, h4⟩ : T) ∈ Subtype.val ⁻¹' 𝒰 from hw)⟩

/-- **Curves near a clean regular curve** are isomorphic to it. -/
theorem eventually_isIsomorphic {σ : SymplecticForm 𝓘(ℝ, E) X}
    (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i))
    (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J) {u : BareMap (range i)} (hu : IsClean E u)
    (hs : HasSignFor J i closes u.toFun s) (P : Finset u.carrier) :
    ∀ᶠ q in u.exactApproach P, q.1.IsHolomorphic (fun _ => J) → q.1.IsIsomorphic u := by
  have huJ : u.IsHolomorphic fun _ => J := ⟨hu.1, fun p => by
    refine (congrArg (curveDeriv (E := E) u.toFun p) ?_).trans
      (hs.1 p (EuclideanSpace.single 1 1))
    ext k
    fin_cases k <;> simp [turn]⟩
  have hu' : IsBorderedCurve J i u.toFun :=
    { isAlmostComplexStructure := hJ
      finrank_eq := by rw [hi.2.1, finrank_euclideanSpace_fin]
      isSmoothEmbedding := FurtherNotions.MathlibLinks.isEmbeddedSubmanifold_iff.1 hi.1
      isTotallyReal := fun _ _ _ h => eq_zero_of_threefoldDeriv_eq hi hσ h
      contMDiff := hu.1
      isHolomorphic := hs.1
      injective := hu.2.2.1
      mapsTo := u.mapsTo_boundary }
  obtain ⟨𝒰, h𝒰, h1⟩ := exists_forall_comp_eq hu' hs
  let l := u.exactApproach P ⊓ 𝓟 {q | q.1.IsHolomorphic fun _ => J}
  have hl : ∀ᶠ q in l, q.1.IsHolomorphic fun _ => J := mem_inf_of_right (mem_principal_self _)
  have hC (x) : ∃ C, ∃ N ∈ 𝓝 (extChartAt 𝓘(ℝ, E) x x),
      ∀ᶠ _ in l, LipschitzOnWith C (structureInChart J x) N := by
    obtain ⟨C, N, hN, h⟩ := ((contDiffAt_structureInChart hJ
      (mem_extChartAt_source x)).of_le (m := 1) (by simp)).exists_lipschitzOnWith
    exact ⟨C, N, hN, .of_forall fun _ => h⟩
  refine eventually_inf_principal.1 (?_ : ∀ᶠ q in l, q.1.IsIsomorphic u)
  filter_upwards [exists_diffeomorph_of_approach (J' := fun _ => J) (v := id) hi hc hJ hσ huJ hu
    (.of_forall fun _ => hJ) (fun _ => tendsto_const_nhds) hC
    (tendsto_id.mono_left inf_le_left) hl h𝒰, hl] with q ⟨e, he⟩ hq
  have hd (p) (x : EuclideanSpace ℝ (Fin 2)) : curveDeriv (E := E) (q.1.toFun ∘ e) p x =
      curveDeriv q.1.toFun (e p) (mfderiv (𝓡∂ 2) (𝓡∂ 2) e p x) :=
    DFunLike.congr_fun (mfderiv_comp p (hq.1.mdifferentiableAt (by simp))
      (e.contMDiff.mdifferentiableAt (by simp))) x
  have he' (p) (x : EuclideanSpace ℝ (Fin 2)) :
      structureAt J (q.1.toFun (e p)) (curveDeriv (q.1.toFun ∘ e) p x) ∈
        range (curveDeriv (E := E) (q.1.toFun ∘ e) p) := by
    obtain ⟨y, hy⟩ := (e.mfderivToContinuousLinearEquiv (by simp) p).surjective
      (turn (mfderiv (𝓡∂ 2) (𝓡∂ 2) e p x))
    refine ⟨y, (hd p y).trans ((congrArg (curveDeriv (E := E) q.1.toFun (e p)) hy).trans ?_)⟩
    rw [hd]
    exact hq.curveDeriv_turn (hJ.comp_self _) _
  obtain ⟨θ, hθ⟩ := h1 _ he (hq.1.comp e.contMDiff) he' fun p hp =>
    q.1.mapsTo_boundary ((Set.ext_iff.1 (e.preimage_boundary (by simp)) p).2 hp)
  refine isIsomorphic_of_comp_eq hJ hq huJ hu.2.2.1 (e := (θ.trans e).symm) (funext fun y => ?_)
  rw [← hθ]
  exact congrArg q.1.toFun ((θ.trans e).apply_symm_apply y)

end BareCurves
