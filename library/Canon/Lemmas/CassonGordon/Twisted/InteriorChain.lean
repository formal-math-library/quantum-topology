/-
A fundamental cycle restricted to the interior.
-/
import Canon.Lemmas.Duality.OrientationOfManifold
import Canon.Lemmas.Duality.OrientationSmall
import Canon.Lemmas.Duality.SmallCochains
import Canon.Lemmas.Manifold.ChartSign
import Canon.Lemmas.Manifold.LocalCyclePush
import Canon.Manifold.FundamentalCycle

/-!
# A fundamental cycle restricted to the interior

The interior of an oriented manifold with boundary is oriented on chains, and a fundamental cycle
of the manifold is, relative to the complement of any compact set of the interior, the image of a
fundamental chain of that set.

## Main results

* `Knot.CassonGordon.exists_orientation_interior_restrict`.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Module Set
open scoped Manifold

noncomputable section

namespace Knot.CassonGordon

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {W : Type} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I 1 W] [T2Space W]

/-- **The interior of an oriented manifold is oriented by the pieces of a fundamental cycle.** -/
theorem exists_orientation_interior_restrict {o : Manifold.Orientation I W} {n : ℕ}
    (hn : n ≠ 0) {z : singularChain W n} (hz : Manifold.IsFundamentalCycle o z) :
    ∃ O : singularChain ((I.boundary W)ᶜ : Set W) n → ((I.boundary W)ᶜ : Set W) → Prop,
      IsOrientation O ∧ ∀ K : Set ((I.boundary W)ᶜ : Set W), IsCompact K →
        ∃ c, IsOrientedFundamentalChain O K c ∧ HomologousRel (Subtype.val '' K)ᶜ z
          (singularChainPush n (subsetInclusion ((I.boundary W)ᶜ : Set W)) c) := by
  classical
  obtain ⟨hdim, hdz, hloc⟩ := hz
  set S : Set W := I.boundary W
  let U : TopologicalSpace.Opens W :=
    ⟨Sᶜ, (ModelWithCorners.isClosed_boundary (I := I) (n := 1) one_ne_zero).isOpen_compl⟩
  have hU : ∀ x : U, I.IsInteriorPoint x := fun x =>
    ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2
      ((ModelWithCorners.isInteriorPoint_or_isBoundaryPoint _).resolve_right x.2)
  let O : singularChain U n → U → Prop := fun c x =>
    Manifold.IsLocalCycleAt (o.restrictOpens U) c x
  have hO : IsOrientation O := Manifold.isOrientation_isLocalCycleAt _ hdim hn hU
  refine ⟨O, hO, fun K hK => ?_⟩
  let ι : C(U, W) := subsetInclusion Sᶜ
  set K' : Set W := Subtype.val '' K
  have hK' : IsClosed K' := (hK.image continuous_subtype_val).isClosed
  have hKS : K' ⊆ Sᶜ := by
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  obtain ⟨e, u, hu, zs, hzs, he⟩ := exists_boundary_eq_sub_sub_sum ({()} : Finset Unit)
    hK'.isOpen_compl (W := fun _ => Sᶜ) (fun _ _ => U.2)
    (fun x hx => mem_biUnion (Finset.mem_singleton_self ()) (hKS (not_not.1 hx))) (c := z)
    (singularChainsIn_mono (fun x hx hxK => hKS hxK hx) (n - 1) hdz)
  rw [Finset.sum_singleton] at he
  obtain ⟨d, hd⟩ := hzs ()
  change singularChainPush n ι d = zs () at hd
  rw [← hd] at he
  have hrel : HomologousRel K'ᶜ z (singularChainPush n ι d) :=
    ⟨-e, -u, Submodule.neg_mem _ hu, by rw [map_neg, he]; abel⟩
  refine ⟨d, ⟨?_, fun x hx => ?_⟩, hrel⟩
  · -- the boundary of the piece avoids the compact set
    have h : singularChainPush (n - 1) ι (singularChainBoundary U n d) ∈
        singularChainsIn W K'ᶜ (n - 1) := by
      rw [← singularChainBoundary_singularChainPush]
      have hb : singularChainBoundary W n (singularChainBoundary W (n + 1) e) = 0 :=
        singularChainBoundary_succ_singularChainBoundary n e
      rw [he, map_sub, map_sub, sub_eq_zero] at hb
      rw [← hb]
      exact Submodule.sub_mem _ (singularChainsIn_mono (fun y hy hyK => hKS hyK hy) (n - 1) hdz)
        (singularChainBoundary_mem_singularChainsIn hu)
    refine (mem_singularChainsIn_iff _).2 fun σ hσ t ht => ?_
    refine (mem_singularChainsIn_iff _).1 h (singularSimplexMap (n - 1) ι σ) ?_ t
      ⟨_, ht, rfl⟩
    rw [singularChainPush, Finsupp.lmapDomain_apply, Finsupp.mapDomain_support_of_injective
      (singularSimplexMap_injective (n - 1) Subtype.val_injective)]
    exact Finset.mem_image_of_mem _ hσ
  · -- the piece represents the orientation
    obtain ⟨c, hc⟩ := exists_isOrientedFundamentalChain hO (isCompact_singleton (x := x))
    have hxI : I.IsInteriorPoint (x : W) :=
      (ModelWithCorners.isInteriorPoint_or_isBoundaryPoint _).resolve_right x.2
    have hv : MDifferentiable I I (Subtype.val : U → W) :=
      (contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero
    have hpush : Manifold.IsLocalCycleAt o (singularChainPush n ι c) (x : W) :=
      Manifold.IsLocalCycleAt.push hdim ι (hU x) hxI
        (hv x)
        (o.restrictOpens_preserves U x) (fun y hy => Subtype.ext hy) (hc.2 x rfl)
    have hzx : Manifold.IsLocalCycleAt o (singularChainPush n ι d) (x : W) :=
      Manifold.IsLocalCycleAt.of_homologousRel (hloc x hxI)
        (hrel.mono (compl_subset_compl.2
          (singleton_subset_iff.2 (show (x : W) ∈ K' from ⟨x, hx, rfl⟩))))
    have hdiff : HomologousRel {(x : W)}ᶜ (singularChainPush n ι (c - d)) 0 := by
      rw [map_sub]
      exact HomologousRel.sub_zero (hzx.homologousRel hdim hxI hpush)
    have himg : ι '' ({x} : Set U) = {(x : W)} := image_singleton
    have hexc : HomologousRel ({x}ᶜ : Set U) (c - d) 0 :=
      homologousRel_compl_of_singularChainPush (f := ι) U.2.isOpenEmbedding_subtypeVal
        (K := {x}) (by rw [himg]; exact isClosed_singleton)
        (by rw [himg]; exact hdiff)
    exact hO.of_homologousRel (hc.2 x rfl) (HomologousRel.of_sub hexc).symm

end Knot.CassonGordon
