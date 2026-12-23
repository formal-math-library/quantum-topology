import Canon.CobordismSingularities.Structured.Proofs.Excision.LinkFamily
import Canon.CobordismSingularities.Structured.Proofs.Excision.LinkProjectionsOfDatum

/-!
# The points of the links of a datum as families

The points of a stratum of the link of a frame are those of the fibre over its label with the zero
vector.  Near every label they lie in finitely many coordinates near the compact points over it, so
they lie in one compact set and form a closed family.

## Main results

* `CobordismSingularities.Collar.exists_link_iff`: the points of a stratum of a link.
* `CobordismSingularities.Collar.compact_ofShape`: one compact set near every frame.
* `CobordismSingularities.Collar.isClosed_ofShape`: the closed families.
-/

open Bundle Set Filter HigherBord Canon.Bordism
open CobordismSingularities.Structured.Excision
open scoped Topology

noncomputable section

namespace CobordismSingularities.Collar

variable {n k : ℕ} (X : StructuredSingularityDatum n k) {I : Fin k}

/-- **The points of a stratum of a link** are those of the fibre over the label with the zero
vector. -/
theorem exists_link_iff {f : (ofShape X.toStructuredShape).Frame I.succ} {j : Fin ((I : ℕ) + 1)}
    {e : ℕ → ℝ} :
    (∃ r, (e, r) ∈ (ofShape X.toStructuredShape).link I f j) ↔
      (OrthonormalFrameB.proj f, (e, (0 : ℕ → ℝ))) ∈ X.toStructuredShape.linkVectors I j := by
  constructor
  · rintro ⟨r, -, -, hr⟩
    obtain ⟨b, v, -, hlink⟩ := hr 0
    refine ⟨_, hlink, Prod.ext rfl (Prod.ext rfl ?_)⟩
    simp
  · intro h
    obtain ⟨z, hz, hzq⟩ :=
      (Extend.mem_linkVectors_iff_slice (X.isLink I f) (ExtSimplex.vertex 0) _).1 h
    obtain ⟨R, hR⟩ := Structured.Excision.exists_mem_fibreLink (X.isLink I f) hz
    rw [show z.1.1.1 = e from congrArg (fun y ↦ y.1.1) hzq] at hR
    exact ⟨R, hR⟩

variable {r : ℕ} {ε : ℝ} {x₀ : (X.bundle I.succ).Base} {U : Set (X.bundle I.succ).Base}

/-- Near a label the points lie near those over it in finitely many coordinates. -/
theorem exists_nhds_points (j : Fin ((I : ℕ) + 1)) (x₀ : (X.bundle I.succ).Base) :
    ∃ (r : ℕ) (K : Set (Fin r → ℝ)), IsCompact K ∧
      (∀ e ∈ K, (x₀, (extendZero r e, (0 : ℕ → ℝ))) ∈ X.toStructuredShape.linkVectors I j) ∧
      ∀ O : Set (Fin r → ℝ), IsOpen O → K ⊆ O → ∀ᶠ x in 𝓝 x₀, ∀ e,
        (x, (e, (0 : ℕ → ℝ))) ∈ X.toStructuredShape.linkVectors I j → e ∈ extendZero r '' O := by
  obtain ⟨U, r, ε, hsupp, hF⟩ := exists_isFaceFamily X I j x₀
  refine ⟨r, _, hF.isCompact, fun e he ↦ ?_, fun O hO hK ↦ ?_⟩
  · have he' : (x₀, (extendZero r e, extendZero r (0 : Fin r → ℝ))) ∈
      X.toStructuredShape.linkVectors I j := he
    rwa [show extendZero r (0 : Fin r → ℝ) = 0 from funext fun q ↦ by simp [extendZero]] at he'
  · filter_upwards [hF.eventually_subset O hO hK, hF.isOpen.mem_nhds hF.mem] with x hx hxU e he
    obtain ⟨a, u, hau⟩ := hsupp x hxU _ he
    obtain ⟨rfl, hu⟩ := Prod.mk.inj hau
    refine ⟨a, hx ?_, rfl⟩
    show (x, (extendZero r a, extendZero r 0)) ∈ X.toStructuredShape.linkVectors I j
    rwa [show extendZero r (0 : Fin r → ℝ) = 0 from funext fun q ↦ by simp [extendZero]]

/-- The points over nearby frames lie in one compact set. -/
theorem compact_ofShape (f₀ : (ofShape X.toStructuredShape).Frame I.succ) :
    ∃ U, IsOpen U ∧ f₀ ∈ U ∧ ∃ C : Set (ℕ → ℝ), IsCompact C ∧
      ∀ f ∈ U, ∀ j, ∀ z ∈ (ofShape X.toStructuredShape).link I f j, z.1 ∈ C := by
  have hex : ∀ j, ∃ C : Set (ℕ → ℝ), IsCompact C ∧ ∀ᶠ f in 𝓝 f₀,
      ∀ z ∈ (ofShape X.toStructuredShape).link I f j, z.1 ∈ C := fun j ↦ by
    obtain ⟨r, K, hK, -, hev⟩ := exists_nhds_points X j (OrthonormalFrameB.proj f₀)
    obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : Fin r → ℝ)
    refine ⟨extendZero r '' Metric.closedBall 0 R,
      (isCompact_closedBall _ _).image (extendCoords r).continuous, ?_⟩
    filter_upwards [OrthonormalFrameB.continuous_proj.continuousAt.eventually
      (hev _ Metric.isOpen_ball hR)] with f hf z hz
    exact image_mono Metric.ball_subset_closedBall (hf z.1 ((exists_link_iff X).1 ⟨z.2, hz⟩))
  choose C hC hev using hex
  obtain ⟨U, hU, hUo, hf₀⟩ := eventually_nhds_iff.1 (eventually_all.2 hev)
  exact ⟨U, hUo, hf₀, ⋃ j, C j, isCompact_iUnion hC,
    fun f hf j z hz ↦ mem_iUnion.2 ⟨j, hU f hf j z hz⟩⟩

/-- The points with their frames form closed sets. -/
theorem isClosed_ofShape (j : Fin ((I : ℕ) + 1)) :
    IsClosed {x : (ofShape X.toStructuredShape).Frame I.succ × (ℕ → ℝ) |
      ∃ r, (x.2, r) ∈ (ofShape X.toStructuredShape).link I x.1 j} := by
  simp only [exists_link_iff]
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 ?_)
  rintro ⟨f₀, e₀⟩ (he₀ : ¬ _)
  obtain ⟨r, K, hK, hmem, hev⟩ := exists_nhds_points X j (OrthonormalFrameB.proj f₀)
  have hC : IsCompact (extendZero r '' K) := hK.image (extendCoords r).continuous
  obtain ⟨O, V, hO, hV, hCO, heV, hd⟩ :=
    SeparatedNhds.of_isCompact_isCompact hC isCompact_singleton
      (disjoint_singleton_right.2 fun ⟨a, ha, (hae : extendZero r a = e₀)⟩ ↦
        he₀ (by subst hae; exact hmem a ha))
  rw [nhds_prod_eq]
  filter_upwards [(OrthonormalFrameB.continuous_proj.continuousAt.eventually
    (hev (extendZero r ⁻¹' O) (hO.preimage (extendCoords r).continuous)
      fun a ha ↦ hCO (mem_image_of_mem _ ha))).prod_mk (hV.mem_nhds (heV rfl))]
    with x ⟨hx, hxV⟩ hmem'
  obtain ⟨a, ha, hae⟩ := hx x.2 hmem'
  exact Set.disjoint_left.1 hd (show x.2 ∈ O from hae ▸ ha) hxV

end CobordismSingularities.Collar
