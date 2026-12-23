/-
Homeomorphisms of marked surfaces with boundary are isotopic to diffeomorphisms.
-/
import Canon.Lemmas.BordismPresentation.ModularFunctor.HomeomorphPreservesAt
import Canon.Lemmas.Links2.Proofs.MarkedSurface.SmoothPoints
import Canon.Surface.ToHomeoMod

/-!
# Smoothing homeomorphisms of marked surfaces with boundary

A homeomorphism of a compact surface that fixes the boundary and permutes finitely many inner
points is isotopic to a diffeomorphism, by an isotopy that does so too.  The homeomorphism is made
the identity near the boundary, then smooth at the marked points, and last everywhere else.

## Main results

* `Checks.BorderedSmoothing.exists_isotopic_isLocalDiffeomorph`.
* `Checks.BorderedSmoothing.exists_mem_diffeoGroup_isotopicThrough`: every mapping class of
  homeomorphisms has a smooth representative.
* `Checks.BorderedSmoothing.surjective_toHomeoMod`.
-/

open Set Filter Function Topology Surface
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Checks.BorderedSmoothing

open Canon (IsIsotopicToIdRel)
open Manifold (halfLineCoord halfLineMk)
open Published2.Links.SmoothPoints

variable {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [ChartedSpace (EuclideanHalfSpace 2) W] [IsManifold (𝓡∂ 2) ∞ W]

/-- **Smoothing relative to the boundary and marked points.**  A homeomorphism of a compact surface
which fixes the boundary and maps a finite set of inner points onto itself becomes a local
diffeomorphism, equal to the identity near the boundary, after an isotopy which fixes the boundary
and the finite set. -/
theorem exists_isotopic_isLocalDiffeomorph {P : Set W} (hP : P.Finite)
    (hPi : ∀ p ∈ P, (𝓡∂ 2).IsInteriorPoint p) (f : W ≃ₜ W)
    (hf : ∀ x ∈ (𝓡∂ 2).boundary W, f x = x) (hfP : f '' P = P) :
    ∃ e : W ≃ₜ W, IsIsotopicToIdRel ((𝓡∂ 2).boundary W ∪ P) e ∧
      IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ (f ∘ e) ∧
      ∀ x ∈ (𝓡∂ 2).boundary W, f ∘ e =ᶠ[𝓝 x] id := by
  let : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary W) :=
    Manifold.BoundaryChart.boundaryChartedSpace 2 W
  have : CompactSpace ((𝓡∂ 2).boundary W) := Manifold.compactSpace_boundary
  have hPb : ∀ p ∈ P, p ∉ (𝓡∂ 2).boundary W := fun p hp h =>
    ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint p).1 h (hPi p hp)
  obtain ⟨c, -, hc, hc0, hcP⟩ := exists_collar_inter_subset hP
  have hPc : ∀ p ∈ P, p ∉ range c := fun p hp h => hPb p hp (hcP p hp h)
  -- the identity near the boundary
  obtain ⟨T, hT, hTc⟩ := exists_isIsotopicToIdRel_collar_eq hc hc f fun y => by
    rw [hc0]
    exact hf y y.2
  let N : ℝ → Set W := fun r => c '' ((halfLineMk '' Icc 0 r) ×ˢ univ)
  have hN : ∀ r, IsClosed (N r) := fun r =>
    (((isCompact_Icc.image Manifold.continuous_halfLineMk).prod isCompact_univ).image
      hc.continuous).isClosed
  have hmemN : ∀ {r : ℝ} (p : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary W), halfLineCoord p.1 ≤ r →
      c p ∈ N r := fun p hp => ⟨p, ⟨⟨halfLineCoord p.1, ⟨Manifold.halfLineCoord_nonneg _, hp⟩,
        Manifold.halfLineMk_coord _⟩, trivial⟩, rfl⟩
  have hbN : ∀ x ∈ (𝓡∂ 2).boundary W, N (1 / 2) ∈ 𝓝 x := fun x hx => by
    have hx' : c (halfLineMk 0, ⟨x, hx⟩) = x := hc0 _
    rw [← hx']
    refine mem_of_superset (hc.isOpenMap.image_mem_nhds ((isOpen_lt
      (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const).mem_nhds
      (show halfLineCoord (halfLineMk 0) < 1 / 2 by simp))) ?_
    rintro _ ⟨p, hp, rfl⟩
    exact hmemN p (le_of_lt hp)
  have hNf : ∀ x ∈ N (1 / 2), f (T x) = x := by
    rintro _ ⟨p, ⟨⟨r, hr, hrp⟩, -⟩, rfl⟩
    refine hTc p ?_
    rw [← hrp, Manifold.halfLineCoord_mk_of_nonneg hr.1]
    exact hr.2
  have hT' : IsIsotopicToIdRel ((𝓡∂ 2).boundary W ∪ P) T := hT.mono fun x hx => hx.imp
    (fun h => ⟨⟨x, h⟩, hc0 _⟩) fun h => ⟨hPc x h, hPc _ (hfP.subset (mem_image_of_mem f h))⟩
  -- the marked points
  obtain ⟨e₂, he₂, h₂⟩ := exists_isotopic_forall_isLocalDiffeomorphAt (J := 𝓡∂ 2) (J' := 𝓡∂ 2) hP
    (hN (1 / 2)) (disjoint_left.2 fun p hp h => hPc p hp (image_subset_range _ _ h))
    (fun b p hp U hU => exists_isotopic_isLocalDiffeomorphAt_interior b (hPi p hp) hU) (T.trans f)
  set b : W ≃ₜ W := e₂.trans (T.trans f)
  have hbN' : ∀ x ∈ N (1 / 2), b x = x := fun x hx => by
    show f (T (e₂ x)) = x
    rw [apply_eq_of_isIsotopicToIdRel he₂ (.inr hx), hNf x hx]
  have hbb : ∀ x ∈ (𝓡∂ 2).boundary W, b =ᶠ[𝓝 x] id := fun x hx =>
    eventually_of_mem (hbN x hx) hbN'
  have he₂' : IsIsotopicToIdRel ((𝓡∂ 2).boundary W ∪ P) e₂ := he₂.mono fun x hx =>
    hx.elim (fun h => .inr (mem_of_mem_nhds (hbN x h))) .inl
  -- the rest
  have hid : ∀ x, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (id : W → W) x :=
    (Diffeomorph.refl (𝓡∂ 2) W ∞).isLocalDiffeomorph
  obtain ⟨M, V, hV, hKV, hM, hMd⟩ := exists_isotopic_isLocalDiffeomorphAt_union b
    (A := (𝓡∂ 2).boundary W ∪ P) (K := univ)
    ((ModelWithCorners.isClosed_boundary (n := ∞) (by simp)).union hP.isClosed) isClosed_univ
    (fun x _ => .inl) fun x hx =>
      hx.elim (fun h => (hid x).congr_of_eventuallyEq (hbb x h)) fun h => h₂ x h
  refine ⟨M.trans (e₂.trans T), (hM.mono hKV).trans (he₂'.trans hT'),
    fun x => hMd x (.inr trivial), fun x hx => ?_⟩
  filter_upwards [hbb x hx, hV.mem_nhds (hKV (.inl hx))] with y hy hyV
  exact (congrArg b (apply_eq_of_isIsotopicToIdRel hM hyV)).trans hy

variable {o : Manifold.Orientation (𝓡∂ 2) W} {P : Set W}

/-- **Every mapping class of homeomorphisms is smooth.**  On a compact surface with boundary and
finitely many marked points inside, every orientation-preserving homeomorphism which fixes the
boundary and permutes the marked points is isotopic, through such homeomorphisms, to a
diffeomorphism. -/
theorem exists_mem_diffeoGroup_isotopicThrough (hP : P.Finite)
    (hPi : ∀ p ∈ P, (𝓡∂ 2).IsInteriorPoint p) {f : W ≃ₜ W} (hf : f ∈ homeoGroup o P) :
    ∃ d ∈ diffeoGroup o P, Homeomorph.IsotopicThrough (homeoGroup o P) f d := by
  obtain ⟨e, he, hl, hb⟩ := exists_isotopic_isLocalDiffeomorph hP hPi f hf.2.1 hf.2.2
  obtain ⟨K, hK, hKP⟩ := he.exists_homotopy
  let F : I → W ≃ₜ W := fun t => (show Continuous fun x => K (t, x) from
    K.continuous.comp (by fun_prop)).homeoOfEquivCompactToT2 (f := .ofBijective _ (hK t))
  have hF : Continuous fun p : I × W => F p.1 p.2 := K.continuous
  have hF0 : F 0 = 1 := Homeomorph.ext K.apply_zero
  have hF1 : F 1 = e := Homeomorph.ext K.apply_one
  have hmem : ∀ t, F t ∈ homeoGroup o P := fun t =>
    have h := mem_homeoGroup_of_isotopy (o := o) hF hF0 (fun s x hx => hKP s x (.inl hx)) t
    ⟨h.1, h.2.1, by
      show F t '' P = P
      conv_rhs => rw [← image_id P]
      exact image_congr fun x hx => hKP t x (.inr hx)⟩
  have hd : f * e ∈ homeoGroup o P := mul_mem hf (hF1 ▸ hmem 1)
  let Φ : W ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ W := hl.diffeomorphOfBijective (f.bijective.comp e.bijective)
  have hΦ : Φ.toHomeomorph = f * e := Homeomorph.ext fun _ => rfl
  refine ⟨f * e, ⟨⟨⟨Φ.contMDiff, hΦ ▸ Φ.symm.contMDiff, fun x => ?_⟩, hd.2.1⟩, hd.2.2⟩,
    Homeomorph.isotopicThrough_iff.2 ⟨⟨fun p => f (K p), by fun_prop⟩, fun x => by simp,
      fun x => by simp, fun t => ⟨f * F t, mul_mem hf (hmem t), fun _ => rfl⟩⟩⟩
  by_cases hx : (𝓡∂ 2).IsInteriorPoint x
  · exact BordismPresentation.ModularFunctor.preservesAt_of_homeomorphPreserves hd.1 hx
      (Φ.mdifferentiable (by simp) x) (Φ.mfderivToContinuousLinearEquiv (by simp) x).injective
  · exact (o.preservesAt_id x).congr_of_eventuallyEq
      (hb x (((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint x).2 hx)).symm

/-- On a compact surface with boundary and finitely many marked points inside, forgetting
smoothness is a surjective homomorphism of mapping class groups. -/
theorem surjective_toHomeoMod (hP : P.Finite) (hPi : ∀ p ∈ P, (𝓡∂ 2).IsInteriorPoint p) :
    Surjective (Mod.toHomeoMod o P) := fun c => by
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective c
  obtain ⟨d, hd, h⟩ := exists_mem_diffeoGroup_isotopicThrough hP hPi f.2
  exact ⟨QuotientGroup.mk ⟨d, hd⟩, (HomeoMod.mk_eq_mk_iff (f := f)
    (g := ⟨d, diffeoGroup_le_homeoGroup P hd⟩)).2 h |>.symm⟩

end Checks.BorderedSmoothing
