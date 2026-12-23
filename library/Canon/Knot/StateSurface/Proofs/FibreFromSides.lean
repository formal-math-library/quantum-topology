/-
A fibration from two sides of a surface and pushed loops.
-/
import Canon.Knot.Complement
import Canon.Knot.StateSurface.Proofs.FibreRecognition
import Canon.Knot.StateSurface.Proofs.TwoSidedCollar
import Canon.Knot.StateSurface.Proofs.FibreTransfer
import Canon.Lemmas.SkeinStructure.StateSurface.DeformationGroups
import Canon.Lemmas.SkeinStructure.StateSurface.ExteriorTransfer
import Canon.Lemmas.SkeinStructure.StateSurface.PushedLoops

/-!
# A fibration from two sides of a surface

Let a surface bounded by a link have two sides near it, inject on fundamental groups into the
complement of the link, and have connected complement whose loops are all pushes of loops of the
surface into either side.  Then an exterior adapted to the surface fibres over the circle with
the surface for a fibre.

## Main results

* `SkeinStructure.Fibre.exists_fibration_of_sides`
-/

noncomputable section

open scoped Manifold unitInterval
open Metric Set Function Filter Topology

namespace SkeinStructure.Fibre

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {F E Up Um : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- **A fibration from two sides.** The hypotheses on a side `U` say: some track leaves the
surface into `U`, and every loop of the complement at its end is homotopic there to the last row
of a square with that track for both sides, first row in the surface and all other rows in `U`. -/
theorem exists_fibration_of_sides (h : L.IsExteriorAdaptedTo F E)
    (hM : TopManifold.IsTopologicalManifold 3 E) (hF : IsClosed F)
    (hflat : ∀ x ∈ (Subtype.val ⁻¹' F : Set E), ∃ e,
      Manifold3.IsSideChart (Subtype.val ⁻¹' F : Set E) e ∧ x ∈ e.source)
    (hbd : ((Subtype.val ⁻¹' F : Set E) ∩ TopManifold.boundary 3 E).Nonempty)
    (hFc : IsPathConnected (F \ L.carrier))
    (hinj : ∀ y : ↥(F \ L.carrier), Injective (FundamentalGroup.map
      (⟨fun y => ⟨y, y.2.2⟩, by fun_prop⟩ : C(↥(F \ L.carrier), ↥L.carrierᶜ)) y))
    (hp : IsOpen Up) (hm : IsOpen Um) (hdis : Disjoint Up Um)
    (hN : ∀ x ∈ F \ L.carrier, ∃ N ∈ 𝓝 x, N \ F ⊆ Up ∪ Um)
    (hboth : ∀ x ∈ F \ L.carrier, x ∈ closure Up ∧ x ∈ closure Um)
    (hcompl : IsPathConnected Fᶜ)
    (hpush : ∀ U, U = Up ∨ U = Um → ∃ β : C(I, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      β 0 ∈ F \ L.carrier ∧
      (∀ t, t ≠ 0 → β t ∈ U \ F) ∧ ∀ (hx : β 1 ∈ Fᶜ) (ℓ : Path (⟨β 1, hx⟩ : ↥Fᶜ) ⟨β 1, hx⟩),
        ∃ m : Path (⟨β 1, hx⟩ : ↥Fᶜ) ⟨β 1, hx⟩, ℓ.Homotopic m ∧
          ∃ Γ : C(I × I, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
          (∀ s, Γ (0, s) ∈ F \ L.carrier) ∧ (∀ t s, t ≠ 0 → Γ (t, s) ∈ U \ F) ∧
          (∀ t, Γ (t, 0) = β t ∧ Γ (t, 1) = β t) ∧ ∀ s, (m s).1 = Γ (1, s)) :
    ∃ p : C(E, Circle), (∀ z, ∃ e : Bundle.Trivialization (p ⁻¹' {z}) p, z ∈ e.baseSet) ∧
      p ⁻¹' {1} = (Subtype.val ⁻¹' F : Set E) := by
  classical
  set S : Set E := Subtype.val ⁻¹' F with hSdef
  have hSc : IsClosed S := hF.preimage continuous_subtype_val
  have : CompactSpace E := by
    obtain ⟨ν, hν, -, -, -, rfl⟩ := h
    exact isCompact_iff_compactSpace.1 (isOpen_iUnion fun i => (hν i).isOpenMap _
      (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)).isClosed_compl.isCompact
  obtain ⟨G, hG0, hG1, hGE, hGF, hGoff⟩ := exists_radialPush h
  have hEK : E ⊆ L.carrierᶜ := exterior_subset_compl_carrier h
  have hKo : IsOpen L.carrierᶜ :=
    L.isClosed_carrier.isOpen_compl
  let r : C(↥L.carrierᶜ, E) := ⟨fun x => ⟨(G (1, x)).1, hG1 x⟩, by fun_prop⟩
  have hrid : ∀ (e : E), r ⟨e.1, hEK e.2⟩ = e := fun e =>
    Subtype.ext (congrArg (fun y : ↥L.carrierᶜ => y.1) (hGE 1 ⟨e.1, hEK e.2⟩ e.2))
  have hrS : ∀ x : ↥L.carrierᶜ, x.1 ∉ F → r x ∉ S := fun x hx hS' => hx (hGoff 1 x hS')
  -- near a point of the surface in the exterior the radial push keeps the sides
  have hkeep : ∀ x : E, x ∈ S → ∀ W ∈ 𝓝 x, ∀ U, U = Up ∨ U = Um →
      ∀ᶠ y : ↥L.carrierᶜ in 𝓝 ⟨x.1, hEK x.2⟩,
        r y ∈ W ∧ (y.1 ∈ U → y.1 ∉ F → (r y).1 ∈ U) := by
    intro x hx W hW U hU
    obtain ⟨N, hN', hNS⟩ := hN x.1 ⟨hx, hEK x.2⟩
    have h1 : ∀ᶠ y in 𝓝 (⟨x.1, hEK x.2⟩ : ↥L.carrierᶜ), ∀ t, (G (t, y)).1 ∈ N := by
      refine (isCompact_univ.eventually_forall_of_forall_eventually fun t _ => ?_).mono
        fun y hy t => hy t (mem_univ t)
      refine (continuous_subtype_val.comp G.continuous).continuousAt
        |>.comp (continuous_swap.continuousAt) |>.preimage_mem_nhds ?_
      show N ∈ 𝓝 (G (t, ⟨x.1, hEK x.2⟩)).1
      rw [hGE t _ x.2]
      exact hN'
    have h2 : ∀ᶠ y in 𝓝 (⟨x.1, hEK x.2⟩ : ↥L.carrierᶜ), r y ∈ W :=
      r.continuous.continuousAt.preimage_mem_nhds (by rwa [hrid x])
    filter_upwards [h1, h2] with y hy hyW
    refine ⟨hyW, fun hyU hyF => ?_⟩
    have hsub : range (fun t => (G (t, y)).1) ⊆ Up ∪ Um := by
      rintro _ ⟨t, rfl⟩
      exact hNS ⟨hy t, fun h' => hyF (hGoff t y h')⟩
    have hconn : IsPreconnected (range fun t => (G (t, y)).1) :=
      isPreconnected_range (continuous_subtype_val.comp (G.continuous.comp (by fun_prop)))
    have h0 : y.1 ∈ range fun t => (G (t, y)).1 := ⟨0, congrArg Subtype.val (hG0 y)⟩
    rcases hconn.subset_or_subset hp hm hdis hsub with hV | hV <;> rcases hU with rfl | rfl
    · exact hV ⟨1, rfl⟩
    · exact absurd hyU (disjoint_left.1 hdis (hV h0))
    · exact absurd (hV h0) (disjoint_left.1 hdis hyU)
    · exact hV ⟨1, rfl⟩
  have hboth' : ∀ x ∈ S, ∀ U, U = Up ∨ U = Um → x ∈ closure (Subtype.val ⁻¹' U) := by
    intro x hx U hU
    refine mem_closure_iff_nhds.2 fun W hW => ?_
    have hcl : x.1 ∈ closure U := by
      rcases hU with rfl | rfl
      exacts [(hboth _ ⟨hx, hEK x.2⟩).1, (hboth _ ⟨hx, hEK x.2⟩).2]
    obtain ⟨V, hV, hVsub⟩ := mem_nhds_subtype _ _ _ |>.1 (hkeep x hx W hW U hU)
    obtain ⟨p, ⟨hpV, hpK⟩, hpU⟩ :=
      mem_closure_iff_nhds.1 hcl _ (inter_mem hV (hKo.mem_nhds (hEK x.2)))
    have hpF : p ∉ F := fun hpF => by
      rcases hU with rfl | rfl
      exacts [disjoint_left.1 (hdis.closure_right hp) hpU (hboth p ⟨hpF, hpK⟩).2,
        disjoint_left.1 (hdis.symm.closure_right hm) hpU (hboth p ⟨hpF, hpK⟩).1]
    have := hVsub (show (⟨p, hpK⟩ : ↥L.carrierᶜ) ∈ Subtype.val ⁻¹' V from hpV)
    exact ⟨r ⟨p, hpK⟩, this.1, this.2 hpU hpF⟩
  obtain ⟨c, hc, hc0, hcS, hcp, hcm⟩ := exists_collar_of_sides hM hSc hflat
    (Up := Subtype.val ⁻¹' Up) (Um := Subtype.val ⁻¹' Um)
    (hp.preimage continuous_subtype_val) (hm.preimage continuous_subtype_val) (hdis.preimage _)
    (fun x hx => by
      obtain ⟨N, hN', hNS⟩ := hN x.1 ⟨hx, hEK x.2⟩
      exact ⟨_, continuous_subtype_val.continuousAt.preimage_mem_nhds hN', fun y hy => hNS hy⟩)
    fun x hx => ⟨hboth' x hx Up (.inl rfl), hboth' x hx Um (.inr rfl)⟩
  have hSp : TopManifold.IsProperSubmanifold 3 2 S :=
    Manifold3.isProperSubmanifold_of_sideCharts hSc hflat
  -- connectedness
  have : PathConnectedSpace ↥(F \ L.carrier) := isPathConnected_iff_pathConnectedSpace.1 hFc
  have : PathConnectedSpace S := pathConnectedSpace_exterior h
  have hFK : Fᶜ ⊆ L.carrierᶜ := compl_subset_compl.2 (carrier_subset_of_adapted h)
  let i : C(↥Fᶜ, ↥L.carrierᶜ) := ⟨Set.inclusion hFK, continuous_inclusion hFK⟩
  let rc : C(↥Fᶜ, ↥Sᶜ) := ⟨fun y => ⟨r (i y), hrS _ y.2⟩, by fun_prop⟩
  have hrc : ∀ y : ↥Sᶜ, rc ⟨y.1.1, y.2⟩ = y := fun y => Subtype.ext (hrid y.1)
  have : PathConnectedSpace ↥Fᶜ := isPathConnected_iff_pathConnectedSpace.1 hcompl
  have : PathConnectedSpace ↥Sᶜ :=
    Surjective.pathConnectedSpace (f := rc) (fun y => ⟨_, hrc y⟩) rc.continuous
  refine exists_fibration_of_adapted h hM rfl hSp
    (isConnected_iff_connectedSpace.2 inferInstance) hbd
    (isConnected_iff_connectedSpace.2 inferInstance) hc hc0 fun t ht j hj x => ?_
  have ht0 : t ≠ 0 := by rcases ht with rfl | rfl <;> norm_num
  constructor
  · -- injective: the push-off is homotopic to the inclusion in the exterior
    refine injective_map_of_homotopic j ⟨Subtype.val, continuous_subtype_val⟩
      (i := ⟨Subtype.val, continuous_subtype_val⟩) ⟨⟨⟨fun q => c (q.2, (q.1 : ℝ) * t), ?_⟩,
        fun y => ?_, fun y => ?_⟩⟩ x fun a b hab => isPi1Injective_exterior h hinj x hab
    · exact hc.continuous.comp (by fun_prop)
    · simp [hc0]
    · simp [hj]
  -- surjective
  obtain ⟨U, hU, hUlev⟩ : ∃ U, (U = Up ∨ U = Um) ∧
      ∀ q : S × ℝ, q.2 ≠ 0 → ((c q).1 ∈ U ↔ 0 < q.2 * t) := by
    rcases ht with rfl | rfl
    · refine ⟨Up, .inl rfl, fun q hq => ⟨fun hqU => ?_, fun hq' => hcp q.1 q.2 (by linarith)⟩⟩
      by_contra hn
      exact disjoint_left.1 hdis hqU (hcm q.1 q.2 (lt_of_le_of_ne (by linarith) hq))
    · refine ⟨Um, .inr rfl, fun q hq => ⟨fun hqU => ?_, fun hq' => hcm q.1 q.2 (by linarith)⟩⟩
      by_contra hn
      exact disjoint_left.1 hdis (hcp q.1 q.2 (lt_of_le_of_ne (by linarith) (Ne.symm hq))) hqU
  set Z : Set ↥Sᶜ := {y | ∃ q : S × ℝ, 0 < q.2 * t ∧ c q = y.1} with hZdef
  -- points beside the surface are pushed into the piece `Z`
  have hlow : ∀ y₀ : ↥L.carrierᶜ, y₀.1 ∈ F →
      ∀ᶠ y in 𝓝 y₀, ∀ hyF : y.1 ∈ Fᶜ, y.1 ∈ U → rc ⟨y.1, hyF⟩ ∈ Z := by
    intro y₀ hy₀
    have hrS₀ : r y₀ ∈ S := hGF 1 y₀ hy₀
    have hrange : ∀ᶠ y in 𝓝 y₀, r y ∈ range c := r.continuous.continuousAt.preimage_mem_nhds
      (hc.isOpen_range.mem_nhds ⟨(⟨r y₀, hrS₀⟩, 0), hc0 _⟩)
    obtain ⟨N, hN', hNS⟩ : ∃ N ∈ 𝓝ˢ (range fun u => (G (u, y₀)).1), N \ F ⊆ Up ∪ Um := by
      refine ⟨{p | p ∉ F → p ∈ Up ∪ Um}, mem_nhdsSet_iff_forall.2 ?_, fun p hp => hp.1 hp.2⟩
      rintro _ ⟨u, rfl⟩
      obtain ⟨N, hN', hNS⟩ := hN _ ⟨hGF u y₀ hy₀, (G (u, y₀)).2⟩
      exact mem_of_superset hN' fun p hp hpF => hNS ⟨hp, hpF⟩
    have h1 : ∀ᶠ y in 𝓝 y₀, ∀ u, (G (u, y)).1 ∈ N := by
      refine (isCompact_univ.eventually_forall_of_forall_eventually fun u _ => ?_).mono
        fun y hy u => hy u (mem_univ u)
      exact ((continuous_subtype_val.comp G.continuous).continuousAt
        |>.comp (continuous_swap.continuousAt)).preimage_mem_nhds
        (mem_nhdsSet_iff_forall.1 hN' _ ⟨u, rfl⟩)
    filter_upwards [h1, hrange] with y hy hyc hyF hyU
    obtain ⟨q, hq⟩ := hyc
    refine ⟨q, (hUlev q fun hq0 => ?_).1 ?_, hq⟩
    · refine hrS y hyF ?_
      rw [← hq, show q = (q.1, 0) from Prod.ext rfl hq0, hc0]
      exact q.1.2
    rw [hq]
    have hsub : range (fun u => (G (u, y)).1) ⊆ Up ∪ Um := by
      rintro _ ⟨u, rfl⟩
      exact hNS ⟨hy u, fun h' => hyF (hGoff u y h')⟩
    have hconn : IsPreconnected (range fun u => (G (u, y)).1) :=
      isPreconnected_range (continuous_subtype_val.comp (G.continuous.comp (by fun_prop)))
    have h0 : y.1 ∈ range fun u => (G (u, y)).1 := ⟨0, congrArg Subtype.val (hG0 y)⟩
    rcases hconn.subset_or_subset hp hm hdis hsub with hV | hV <;> rcases hU with rfl | rfl
    · exact hV ⟨1, rfl⟩
    · exact absurd hyU (disjoint_left.1 hdis (hV h0))
    · exact absurd (hV h0) (disjoint_left.1 hdis hyU)
    · exact hV ⟨1, rfl⟩
  obtain ⟨β, hβ0, hβ, hloop⟩ := hpush U hU
  have hne : ∀ t : ↥(Ioc (0 : ℝ) 1), (⟨(t : ℝ), t.2.1.le, t.2.2⟩ : I) ≠ 0 := fun t h' =>
    t.2.1.ne' (congrArg Subtype.val h')
  let q : C(↥(Ioc (0 : ℝ) 1), ↥Sᶜ) :=
    ⟨fun t => rc ⟨β ⟨t, t.2.1.le, t.2.2⟩, (hβ _ (hne t)).2⟩, by fun_prop⟩
  have hKβ : ∀ t, β t ∈ L.carrierᶜ := fun t => by
    by_cases ht' : t = 0
    · exact ht' ▸ hβ0.2
    · exact hFK (hβ t ht').2
  obtain ⟨t₁, hq⟩ : ∃ t₁ : ↥(Ioc (0 : ℝ) 1), ∀ s, s ≤ t₁ → q s ∈ Z := by
    have hcont : Continuous fun u : I => (⟨β u, hKβ u⟩ : ↥L.carrierᶜ) := by fun_prop
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
      (hcont.continuousAt.preimage_mem_nhds (hlow ⟨β 0, hKβ 0⟩ hβ0.1))
    refine ⟨⟨min (ε / 2) 1, by positivity, min_le_right _ _⟩, fun s hs => ?_⟩
    refine hball ?_ (hβ _ (hne s)).2 (hβ _ (hne s)).1
    rw [Metric.mem_ball, Subtype.dist_eq]
    show dist (s : ℝ) 0 < ε
    rw [Real.dist_0_eq_abs, abs_of_pos s.2.1]
    exact (show (s : ℝ) ≤ ε / 2 from le_trans hs (min_le_left _ _)).trans_lt (half_lt_self hε)
  have hZsurj : Surjective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Z, ↥Sᶜ)) ⟨q t₁, hq t₁ le_rfl⟩) := by
    refine surjective_map_of_pushedLoops q t₁ hq fun ℓ => ?_
    let x₀ : ↥Fᶜ := ⟨β 1, (hβ 1 one_ne_zero).2⟩
    let ex : ↥Fᶜ := ⟨(q ⟨1, one_pos, le_rfl⟩).1.1, (q ⟨1, one_pos, le_rfl⟩).2⟩
    have hrx : rc x₀ = q ⟨1, one_pos, le_rfl⟩ := by
      show rc _ = rc _
      congr 1
    -- the loop comes from the complement in the sphere
    let track : Path x₀ ex :=
      { toFun := fun u => ⟨(G (u, i x₀)).1, fun h' => x₀.2 (hGoff u (i x₀) h')⟩
        source' := Subtype.ext (congrArg (fun y : ↥L.carrierᶜ => y.1) (hG0 (i x₀)))
        target' := Subtype.ext (congrArg (fun y : ↥Sᶜ => y.1.1) hrx) }
    have hsurj : Surjective (FundamentalGroup.map rc x₀) := by
      refine surjective_map_of_path rc track.symm fun g => ?_
      obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
      have hex : rc ex = q ⟨1, one_pos, le_rfl⟩ := hrc _
      let γ' : Path ex ex :=
        { toFun := fun u => ⟨(γ u).1.1, (γ u).2⟩
          source' := Subtype.ext (congrArg (fun y : ↥Sᶜ => y.1.1) (γ.source.trans hex))
          target' := Subtype.ext (congrArg (fun y : ↥Sᶜ => y.1.1) (γ.target.trans hex)) }
      refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ'), ?_⟩
      exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun u => hrc (γ u)) :
        γ'.map rc.continuous = γ)
    obtain ⟨a, ha⟩ := hsurj (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (ℓ.cast hrx hrx)))
    obtain ⟨ℓ', rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath a)
    obtain ⟨m, hℓm, Γ, hΓ0, hΓ, hΓside, hΓm⟩ := hloop (hβ 1 one_ne_zero).2 ℓ'
    have hKΓ : ∀ z, Γ z ∈ L.carrierᶜ := fun z => by
      by_cases hz : z.1 = 0
      · exact show Γ (z.1, z.2) ∈ _ from hz.symm ▸ (hΓ0 z.2).2
      · exact hFK (hΓ z.1 z.2 hz).2
    let Φ : C(↥(Ioc (0 : ℝ) 1) × I, ↥Sᶜ) :=
      ⟨fun z => rc ⟨Γ (⟨z.1, z.1.2.1.le, z.1.2.2⟩, z.2), (hΓ _ _ (hne z.1)).2⟩, by fun_prop⟩
    refine ⟨Φ, fun u => ⟨?_, ?_⟩, ?_, (m.map rc.continuous).cast hrx.symm hrx.symm,
      fun s => ?_, ?_⟩
    · exact congrArg rc (Subtype.ext (hΓside _).1)
    · exact congrArg rc (Subtype.ext (hΓside _).2)
    · have hev : ∀ᶠ u in 𝓝 (0 : I), ∀ s ∈ (univ : Set I), ∀ hyF : Γ (u, s) ∈ Fᶜ,
          Γ (u, s) ∈ U → rc ⟨Γ (u, s), hyF⟩ ∈ Z := by
        refine isCompact_univ.eventually_forall_of_forall_eventually fun s _ => ?_
        exact ((show Continuous fun z : I × I => (⟨Γ z, hKΓ z⟩ : ↥L.carrierᶜ) by
          fun_prop).continuousAt.eventually (hlow ⟨Γ (0, s), hKΓ _⟩ (hΓ0 s).1) :)
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hev
      refine ⟨ball 0 ε, ball_mem_nhds _ hε, fun u hu s => ?_⟩
      refine hball ?_ s (mem_univ s) (hΓ _ _ (hne u)).2 (hΓ _ _ (hne u)).1
      simpa [Metric.mem_ball, Subtype.dist_eq] using hu
    · exact congrArg rc (Subtype.ext (hΓm s))
    · have h1 : (ℓ'.map rc.continuous).Homotopic (ℓ.cast hrx hrx) := Quotient.exact ha
      exact (h1.symm.trans (hℓm.map rc)).pathCast hrx.symm hrx.symm
  -- the piece is a collar of the level
  have hpos : ∀ y : ↥Z, ∃ q : S × ℝ, 0 < q.2 * t ∧ c q = y.1.1 := fun y => y.2
  let e := hc.toIsEmbedding.toHomeomorph
  have hcq : ∀ (y : ↥Z), ∃ hy : y.1.1 ∈ range c, 0 < (e.symm ⟨y.1.1, hy⟩).2 * t := fun y => by
    obtain ⟨q, hq1, hq2⟩ := hpos y
    refine ⟨⟨q, hq2⟩, ?_⟩
    rw [show (⟨y.1.1, ⟨q, hq2⟩⟩ : range c) = e q from Subtype.ext hq2.symm, e.symm_apply_apply]
    exact hq1
  choose hy hyt using hcq
  let back : C(↥Z, S × ℝ) := ⟨fun y => e.symm ⟨y.1.1, hy y⟩, by fun_prop⟩
  have hback : ∀ y, c (back y) = y.1.1 := fun y =>
    congrArg Subtype.val (e.apply_symm_apply ⟨y.1.1, hy y⟩)
  have htt : 0 < t * t := mul_self_pos.2 ht0
  have hoffS : ∀ q : S × ℝ, 0 < q.2 * t → c q ∈ Sᶜ := fun q hq =>
    hcS q.1 q.2 fun h0 => by rw [h0, zero_mul] at hq; exact lt_irrefl _ hq
  let lev : C(S, ↥Z) := ⟨fun z => ⟨⟨c (z, t), hoffS (z, t) htt⟩, (z, t), htt, rfl⟩,
    ((hc.continuous.comp (by fun_prop)).subtype_mk _).subtype_mk _⟩
  have hlev : ∀ u : I, ∀ y : ↥Z, 0 < ((1 - (u : ℝ)) * (back y).2 + u * t) * t := fun u y => by
    rw [add_mul, mul_assoc, mul_assoc]
    rcases u.2.1.eq_or_lt with h0 | h0
    · rw [← h0]
      simpa [back] using hyt y
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 u.2.2) (hyt y).le)
        (mul_pos h0 htt)
  let slide : C(I × ↥Z, ↥Z) :=
    ⟨fun w => ⟨⟨c ((back w.2).1, (1 - (w.1 : ℝ)) * (back w.2).2 + w.1 * t),
      hoffS (_, _) (hlev w.1 w.2)⟩, _, hlev w.1 w.2, rfl⟩,
      ((hc.continuous.comp (by fun_prop)).subtype_mk _).subtype_mk _⟩
  have hbl : ∀ z : S, back (lev z) = (z, t) := fun z => hc.injective (hback _)
  have hlevbij := bijective_map_of_deformation lev
    ⟨fun y => (back y).1, by fun_prop⟩ (fun z => congrArg Prod.fst (hbl z)) slide
    (fun y => Subtype.ext (Subtype.ext (by simp [slide, hback])))
    (fun y => Subtype.ext (Subtype.ext (by simp [slide, lev])))
    (fun u z => Subtype.ext (Subtype.ext (by
      show c _ = c _
      rw [hbl]
      congr 2
      ring)))
  -- the push-off goes through the piece
  have : PathConnectedSpace ↥Z := by
    refine ⟨⟨lev x⟩, fun y y' => ?_⟩
    have hj1 : ∀ y : ↥Z, Joined y (lev (back y).1) := fun y =>
      ⟨{ toFun := fun u => slide (u, y)
         source' := Subtype.ext (Subtype.ext (by simp [slide, hback]))
         target' := Subtype.ext (Subtype.ext (by simp [slide, lev])) }⟩
    exact (hj1 y).trans ((Joined.trans ⟨(PathConnectedSpace.somePath _ _).map lev.continuous⟩
      (hj1 y').symm))
  have hjlev : j = (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Z, ↥Sᶜ)).comp lev :=
    ContinuousMap.ext fun z => Subtype.ext (hj z)
  rw [hjlev]
  intro g
  obtain ⟨g', rfl⟩ := surjective_map_of_path _
    (PathConnectedSpace.somePath (⟨q t₁, hq t₁ le_rfl⟩ : ↥Z) (lev x)) hZsurj g
  obtain ⟨g'', rfl⟩ := (hlevbij x).2 g'
  exact ⟨g'', FundamentalGroup.map_comp_apply _ _ _ _⟩

end SkeinStructure.Fibre
