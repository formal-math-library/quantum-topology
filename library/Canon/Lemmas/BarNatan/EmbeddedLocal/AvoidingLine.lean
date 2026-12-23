/-
Lines to the points of a surface that avoid given curves.
-/
import Canon.Lemmas.BarNatan.EmbeddedLocal.LineGraph
import Canon.Lemmas.BarNatan.EmbeddedLocal.SeveralDots

/-!
# Lines that avoid curves

In a convex open set, each point of a surface is the end of a line that begins on a given component
of the surface and stays away from a given closed set of curves.

## Main results

* `RefinedNotions.EmbeddedLocal.hasLines`: the lines.
-/

open Set Function Filter Metric Topology Manifold FurtherNotions.AnnularCobordism MeasureTheory
open ComparisonTheorems.WehrliEmbedded
open scoped ContDiff

noncomputable section

namespace RefinedNotions.EmbeddedLocal

variable {Ω U C : Set (ℂ × ℝ)} {e : ℂ × ℝ → ℂ × ℝ}

/-- Countably many curves do not cover a piece of a surface. -/
theorem IsThin.exists_notMem (hC : IsThin C) (he : IsWindow Ω e) : ∃ z : ℂ, e (z, 0) ∉ C := by
  obtain ⟨s, hs, hγ, hCs⟩ := hC
  by_contra! h
  obtain ⟨hro, hg⟩ := contDiffOn_invFunOn_of_bijective_fderiv isOpen_univ he.contDiff.contDiffOn
    he.injective.injOn fun x _ => he.bijective_fderiv x
  rw [image_univ] at hro hg
  have hge : ∀ q, invFunOn e univ (e q) = q := fun q =>
    he.injective.injOn.leftInvOn_invFunOn (mem_univ q)
  have h0 : volume (⋃ γ ∈ s, (fun t => (invFunOn e univ (γ t)).1) '' (γ ⁻¹' range e)) = 0 :=
    (measure_biUnion_null_iff hs).2 fun γ hγs => volume_image_curve fun t ht =>
      (((hg.contDiffAt (hro.mem_nhds ht)).differentiableAt (by simp)).comp t
        ((hγ γ hγs).differentiable (by simp) t)).fst
  refine isOpen_univ.measure_ne_zero volume univ_nonempty (measure_mono_null (fun z _ => ?_) h0)
  obtain ⟨γ, hγs, t, ht⟩ := mem_iUnion₂.1 (hCs (h z))
  exact mem_biUnion hγs ⟨t, ⟨_, ht.symm⟩, by simp only [ht, hge]⟩

variable {V : Type*} [AddCommGroup V] {L : TubeTheory Ω V} {b : ℂ × ℝ}

/-- **Lines that avoid curves.**  In a convex open set, each point of a surface is the end of a line
from the component of `b` that avoids a given thin closed set. -/
theorem hasLines (hΩ : Convex ℝ Ω)
    (hb : ∀ ⦃U⦄, L.IsSurface U → (connectedComponentIn U b ∩ Ω).Nonempty) : HasLines L b := by
  intro U C r hU hr hC hCt hrC
  obtain ⟨a, hab, haΩ⟩ := hb hU
  have haU := connectedComponentIn_subset _ _ hab
  obtain ⟨e, he, rfl, heU⟩ := exists_planeWindow (L.isSurfaceAt hU a ⟨haU, haΩ⟩) haU L.isOpen haΩ
  obtain ⟨z, hz⟩ := (hCt.union (isThin_of_finite (finite_singleton r))).exists_notMem he
  have hzb : e (z, 0) ∈ connectedComponentIn U b := by
    have h1 : IsPreconnected (range fun z : ℂ => e (z, 0)) :=
      isPreconnected_range (he.contDiff.continuous.comp (by fun_prop))
    rw [connectedComponentIn_eq hab]
    exact h1.subset_connectedComponentIn ⟨0, rfl⟩ (range_subset_iff.2 fun z => (heU _).2 rfl)
      (mem_range_self z)
  obtain ⟨s, hs, hγ, hCs⟩ := hCt
  have : Countable s := hs
  obtain ⟨m, F, hF, hFU, hF1, hFm⟩ := exists_lineWindow_of_ne L.isOpen hΩ
    (L.isOpen.sdiff (L.isClosed hU)) (fun x hx hxΩ => L.isSurfaceAt hU x ⟨hx, hxΩ⟩) hC
    (fun γ : s => (hγ γ γ.2).differentiable (by simp)) (by rwa [iUnion_subtype])
    ⟨connectedComponentIn_subset _ _ hzb, he.range_subset ⟨_, rfl⟩⟩ hr (fun h => hz (Or.inl h)) hrC
    fun h => hz (Or.inr h)
  obtain ⟨R, hR⟩ := exists_thin_lineWindow m
  obtain ⟨N, hN, hFN, hNC⟩ := ((isCompact_Icc (a := -R) (b := R)).image
    (f := fun x : ℝ => F ((x : ℂ), (0 : ℝ))) (hF.contDiff.continuous.comp
      (by fun_prop))).exists_isOpen_closure_subset (hC.isOpen_compl.mem_nhdsSet.2 (by
        rintro _ ⟨x, -, rfl⟩
        exact (hF.range_subset ⟨_, rfl⟩).2))
  obtain ⟨κ, -, hw, hr, hpl, h1, hlast, -⟩ := hR hF hFU hN fun x hx => hFN ⟨x, abs_le.1 hx, rfl⟩
  refine ⟨m, F ∘ κ, ⟨⟨hw.contDiff, hw.injective, hw.bijective_fderiv,
    hw.range_subset.trans sdiff_subset⟩, hpl, ?_⟩, ?_,
    disjoint_left.2 fun x hx => hNC (closure_mono hr hx)⟩
  · rwa [comp_apply, h1, hF1]
  · rw [comp_apply, hlast, lastPoint, ← hFm]
    push_cast
    rfl

end RefinedNotions.EmbeddedLocal
