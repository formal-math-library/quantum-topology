/-
The identity component of the stabiliser of a connection.
-/
import Canon.Lemmas.ChernSimons.NearbyStabiliser
import Canon.Lemmas.ChernSimons.SurfaceGauge
import Canon.Lemmas.ChernSimons.Universal.BundleTopology
import Canon.Lemmas.Checks.ChernSimons.CentralGauge
import Canon.Lemmas.Gauge.PrincipalDivision

/-!
# The identity component of the stabiliser of a connection

Let `A` be a connection on a bundle `P` over a surface whose group `G` is compact.  The gauge
transformations that fix `A` form a group `Γ`, a compact Lie group.  Its identity component, in the
compact-open topology or in any other topology in which `Γ` acts continuously on `P` and smooth
paths are continuous, consists of the transformations that are joined to the identity by a smooth
path in `Γ`.

## Main results

* `ChernSimons.SurfaceBundle.isStabiliserHomotopic_iff_mem_connectedComponent`
* `ChernSimons.SurfaceBundle.isStabiliserHomotopic_iff_mem_connectedComponentIn`
-/

open MulOpposite Set Checks.CentralGauge
open scoped Manifold ContDiff Topology

noncomputable section

/-- The total space of a principal bundle of a compact group over a compact space is compact. -/
theorem PrincipalBundle.compactSpace_totalSpace {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] {B : Type*} [TopologicalSpace B] [CompactSpace B] [T2Space B]
    (P : PrincipalBundle G B) : CompactSpace P.E := by
  have key : ∀ b : B, ∃ K ∈ 𝓝 b, IsCompact (P.proj ⁻¹' K) := fun b => by
    obtain ⟨e, hb, -⟩ := P.exists_trivialization b
    obtain ⟨K, hK, hbK, hKe⟩ := exists_compact_subset e.open_baseSet hb
    refine ⟨K, mem_interior_iff_mem_nhds.1 hbK, ?_⟩
    have h : P.proj ⁻¹' K = e.toOpenPartialHomeomorph.symm '' (K ×ˢ univ) := by
      refine Subset.antisymm (fun p hp => ?_) ?_
      · have hps : p ∈ e.source := e.mem_source.2 (hKe hp)
        exact ⟨e p, ⟨by rwa [e.coe_fst hps], mem_univ _⟩, e.toOpenPartialHomeomorph.left_inv hps⟩
      · rintro _ ⟨x, ⟨hx, -⟩, rfl⟩
        exact mem_preimage.2 ((e.proj_symm_apply (e.mem_target.2 (hKe hx))).symm ▸ hx)
    rw [h]
    exact (hK.prod isCompact_univ).image_of_continuousOn
      (e.toOpenPartialHomeomorph.continuousOn_symm.mono fun x hx => e.mem_target.2 (hKe hx.1))
  choose K hK hc using key
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover K fun b _ => hK b
  refine ⟨(t.isCompact_biUnion fun b _ => hc b).of_isClosed_subset isClosed_univ fun p _ => ?_⟩
  simpa using ht (mem_univ (P.proj p))

namespace ChernSimons.SurfaceBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [IsTopologicalGroup G] {P : SurfaceBundle I G} {A : P.Connection}

/-- Near a gauge transformation that fixes `A` there are only those that differ from it by one that
is joined to the identity. -/
theorem eventually_isStabiliserHomotopic
    [TopologicalSpace {φ : P.Gauge // P.IsPullback φ A A}]
    (hev : Continuous fun z : {φ : P.Gauge // P.IsPullback φ A A} × P.bundle.E =>
      z.1.1.toDiffeomorph z.2) (ψ : {φ : P.Gauge // P.IsPullback φ A A}) :
    ∀ᶠ φ : {φ : P.Gauge // P.IsPullback φ A A} in 𝓝 ψ,
      P.IsStabiliserHomotopic A (gaugeTrans (gaugeSymm ψ.1) φ.1) ∧
        P.IsStabiliserHomotopic A (gaugeTrans (gaugeSymm φ.1) ψ.1) := by
  obtain ⟨U, hU, hU1, h⟩ := exists_isOpen_isStabiliserHomotopic A
  have : CompactSpace P.bundle.E := P.bundle.compactSpace_totalSpace
  choose d hd using fun x : {x : P.bundle.E × P.bundle.E //
    P.bundle.proj x.1 = P.bundle.proj x.2} => P.bundle.exists_smul_eq x.2
  let f (φ : {φ : P.Gauge // P.IsPullback φ A A}) (q : P.bundle.E) :
      {x : P.bundle.E × P.bundle.E // P.bundle.proj x.1 = P.bundle.proj x.2} :=
    ⟨(ψ.1.toDiffeomorph q, φ.1.toDiffeomorph q),
      (ψ.1.proj_apply q).trans (φ.1.proj_apply q).symm⟩
  have hf : Continuous fun z : {φ : P.Gauge // P.IsPullback φ A A} × P.bundle.E => f z.1 z.2 :=
    ((ψ.1.toDiffeomorph.continuous.comp continuous_snd).prodMk hev).subtype_mk _
  have h1 : ∀ q, d (f ψ q) = 1 := fun q => P.bundle.eq_one_of_smul_eq (hd _)
  filter_upwards [isCompact_univ.eventually_forall_of_forall_eventually
    (P := fun φ q => d (f φ q) ∈ U ∩ U⁻¹) fun q _ =>
      ((P.bundle.continuous_of_smul_eq hd).comp hf).continuousAt.eventually
        ((hU.inter hU.inv).mem_nhds (by simp [h1, hU1]))] with φ hφ
  refine ⟨h _ (IsPullback.trans (fun _ => rfl) φ.2 ψ.2.symm) fun q =>
      ⟨_, (hφ (ψ.1.toDiffeomorph.symm q) (mem_univ _)).1, (hd (f φ _)).symm.trans ?_⟩,
    h _ (IsPullback.trans (fun _ => rfl) ψ.2 φ.2.symm) fun q =>
      ⟨_, (hφ (φ.1.toDiffeomorph.symm q) (mem_univ _)).2, ?_⟩⟩
  · exact congrArg (_ • ·) (ψ.1.toDiffeomorph.apply_symm_apply q)
  · rw [op_inv, eq_inv_smul_iff]
    exact (hd (f φ _)).trans (φ.1.toDiffeomorph.apply_symm_apply q)

/-- **The identity component of a stabiliser.**  Let the group `Γ` of the gauge transformations
that fix `A` have any topology in which it acts continuously on `P` and smooth paths are continuous,
as in the compact-open topology, the smooth topology and that of a Lie group.  Its elements that are
joined to the identity by a smooth path are the elements of the component of the identity. -/
theorem isStabiliserHomotopic_iff_mem_connectedComponent
    [TopologicalSpace {φ : P.Gauge // P.IsPullback φ A A}]
    (hev : Continuous fun z : {φ : P.Gauge // P.IsPullback φ A A} × P.bundle.E =>
      z.1.1.toDiffeomorph z.2)
    (hpath : ∀ Φ : ℝ → {φ : P.Gauge // P.IsPullback φ A A}, ContMDiff (𝓘(ℝ, ℝ).prod P.IQ) P.IQ ∞
      (fun z : ℝ × P.bundle.E => (Φ z.1).1.toDiffeomorph z.2) → Continuous Φ)
    (φ : {φ : P.Gauge // P.IsPullback φ A A}) :
    P.IsStabiliserHomotopic A φ.1 ↔ φ ∈ connectedComponent ⟨gaugeRefl P, .refl A⟩ := by
  constructor
  · rintro ⟨Φ, hΦ, hfix, h0, h1⟩
    exact (isPreconnected_range (hpath (fun t => ⟨Φ t, hfix t⟩) hΦ)).subset_connectedComponent
      ⟨0, Subtype.ext (gauge_ext h0)⟩ ⟨1, Subtype.ext (gauge_ext h1)⟩
  · intro hφ
    refine IsPreconnected.induction₂' isPreconnected_connectedComponent
      (fun ψ χ => P.IsStabiliserHomotopic A (gaugeTrans (gaugeSymm ψ.1) χ.1))
      (fun ψ _ => (eventually_isStabiliserHomotopic hev ψ).filter_mono inf_le_left)
      (fun ψ χ θ _ _ _ => ?_) mem_connectedComponent hφ
    rintro ⟨Φ, hΦ, hfix, h0, h1⟩ ⟨Φ', hΦ', hfix', h0', h1'⟩
    refine ⟨fun t => gaugeTrans (Φ t) (Φ' t), hΦ'.comp (contMDiff_fst.prodMk hΦ),
      fun t => IsPullback.trans (fun _ => rfl) (hfix' t) (hfix t), fun q => ?_, fun q => ?_⟩
    · exact (h0' _).trans (h0 q)
    · refine (congrArg (Φ' 1).toDiffeomorph (h1 q)).trans ((h1' _).trans ?_)
      exact congrArg θ.1.toDiffeomorph (χ.1.toDiffeomorph.symm_apply_apply _)

/-- **The identity component of a stabiliser** in the compact-open topology: the gauge
transformations that fix `A` and are joined to the identity by a smooth path of such transformations
are those in the connected component of the identity. -/
theorem isStabiliserHomotopic_iff_mem_connectedComponentIn (φ : P.Gauge) :
    P.IsStabiliserHomotopic A φ ↔
      (φ.toDiffeomorph.toHomeomorph : C(P.bundle.E, P.bundle.E)) ∈ connectedComponentIn
        {f : C(P.bundle.E, P.bundle.E) |
          ∃ ψ : P.Gauge, P.IsPullback ψ A A ∧ ⇑ψ.toDiffeomorph = f} (.id _) := by
  have : LocallyCompactSpace P.bundle.E := P.bundle.locallyCompactSpace_totalSpace
  let F (φ : {φ : P.Gauge // P.IsPullback φ A A}) : C(P.bundle.E, P.bundle.E) :=
    φ.1.toDiffeomorph.toHomeomorph
  let := TopologicalSpace.induced F inferInstance
  have hF : Continuous F := continuous_induced_dom
  have hev : Continuous fun z : {φ : P.Gauge // P.IsPullback φ A A} × P.bundle.E => F z.1 z.2 :=
    (hF.comp continuous_fst).eval continuous_snd
  have key := isStabiliserHomotopic_iff_mem_connectedComponent hev fun Φ hΦ =>
    continuous_induced_rng.2 (ContinuousMap.continuous_of_continuous_uncurry _ hΦ.continuous)
  set S := {f : C(P.bundle.E, P.bundle.E) |
    ∃ ψ : P.Gauge, P.IsPullback ψ A A ∧ ⇑ψ.toDiffeomorph = f}
  have hFS : range F = S := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨ψ, rfl⟩
      exact ⟨ψ.1, ψ.2, rfl⟩
    · rintro f ⟨ψ, hψ, hf⟩
      exact ⟨⟨ψ, hψ⟩, ContinuousMap.ext (congrFun hf)⟩
  constructor
  · intro h
    have hφ : P.IsPullback φ A A := by
      obtain ⟨Φ, -, hfix, -, h1⟩ := h
      exact gauge_ext h1 ▸ hfix 1
    exact (isPreconnected_connectedComponent.image F hF.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem F mem_connectedComponent) (hFS ▸ image_subset_range F _)
        (mem_image_of_mem F ((key ⟨φ, hφ⟩).1 h))
  · intro h
    obtain ⟨ψ, hψ, hφψ⟩ := connectedComponentIn_subset _ _ h
    obtain rfl : ψ = φ := gauge_ext (congrFun hφψ)
    have hK : IsPreconnected (F ⁻¹' connectedComponentIn S (.id _)) := by
      rw [← (Topology.IsInducing.induced F).isPreconnected_image, image_preimage_eq_of_subset
        (hFS ▸ connectedComponentIn_subset _ _)]
      exact isPreconnected_connectedComponentIn
    have hid : ContinuousMap.id P.bundle.E ∈ S := ⟨gaugeRefl P, .refl A, rfl⟩
    exact (key ⟨ψ, hψ⟩).2 (hK.subset_connectedComponent (mem_connectedComponentIn hid) h)

end ChernSimons.SurfaceBundle

end
