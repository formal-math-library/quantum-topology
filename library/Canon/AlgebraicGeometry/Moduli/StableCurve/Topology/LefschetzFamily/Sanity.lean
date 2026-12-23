/-
Tests for Lefschetz families of stable curves.
-/
import Canon.AlgebraicGeometry.Moduli.StableCurve.DeligneMumford
import Canon.AlgebraicGeometry.Moduli.StableCurve.Topology.LefschetzFamily
import Canon.Lemmas.StableMappingClass.Moduli.Lefschetz.Critical
import Canon.Lemmas.StableMappingClass.Moduli.Lefschetz.Openness

/-!
# Lefschetz families of stable curves: tests

* `StableNodalCurve.IsBallFamily.isLefschetzFamily`: families of smooth curves are Lefschetz
  families.
* `StableNodalCurve.exists_isLefschetzFamily`: every stable curve, with any number of nodes, is a
  member of a Lefschetz family.
* `StableNodalCurve.IsLefschetzFamily.dense_nodes_eq_zero`: the smooth members of a Lefschetz family
  are dense.
* `StableNodalCurve.not_isLefschetzFamily`: a family all of whose members have a node, such as a
  constant one, is no Lefschetz family.
-/

namespace StableNodalCurve

open Set Function Metric Topology
open scoped Manifold ContDiff

variable {g n d : ℕ}

/-- **Families of smooth curves** are Lefschetz families. -/
theorem IsBallFamily.isLefschetzFamily {C : ball (0 : Fin d → ℂ) 1 → StableNodalCurve g n}
    (h : IsBallFamily d C) : IsLefschetzFamily d C := by
  obtain ⟨h0, E, _, _, _, _, π, σ, i, hπ, hdπ, hsub, hpr, hσ, hi⟩ := h
  refine ⟨E, _, ‹_›, _, ‹_›, π, σ, i, hπ, hdπ, fun x => .inl (hsub x), hpr, hσ, fun b => ?_⟩
  obtain ⟨hd, hinj, himm, hr, hm⟩ := hi b
  refine ⟨hd, himm, fun x y => ⟨fun e => congrArg _ (hinj e), fun e => ?_⟩, hr, hm⟩
  have key : ∀ u v : (C b).carrier, (C b).toGlued u = (C b).toGlued v → u = v := fun u v e =>
    congrArg (Quot.lift id fun _ _ ⟨k, _⟩ => ((h0 b) ▸ k : Fin 0).elim0) e
  rw [key x y e]

/-- **Every stable curve**, with any number of nodes, is a member of a Lefschetz family. -/
theorem exists_isLefschetzFamily (C : StableNodalCurve g n) :
    ∃ (d : ℕ) (D : ball (0 : Fin d → ℂ) 1 → StableNodalCurve g n),
      IsLefschetzFamily d D ∧ Moduli.mk (D ⟨0, mem_ball_self one_pos⟩) = Moduli.mk C := by
  obtain ⟨d, D, hD, h0, -⟩ := StableMappingClass.Moduli.exists_isLefschetzFamily_image_mem_nhds C
  exact ⟨d, D, hD, h0⟩

/-- The points whose image in a chart has a vanishing coordinate are nowhere dense. -/
theorem isNowhereDense_setOf_coordinate_eq_zero
    (c : OpenPartialHomeomorph (Fin d → ℂ) (Fin d → ℂ)) (k : Fin d) :
    IsNowhereDense {b | b ∈ c.source ∧ c b k = 0} := by
  refine isNowhereDense_iff_forall_notMem_nhds.2 fun x hx h => ?_
  have h1 : ∀ᶠ b in 𝓝 x, c b k = 0 := by
    filter_upwards [h, c.open_source.mem_nhds hx.1] with b hb hbs
    exact isClosed_singleton.mem_of_frequently_of_tendsto
      ((mem_closure_iff_frequently.1 hb).mono fun z hz => hz.2)
      ((continuous_apply k).continuousAt.tendsto.comp (c.continuousAt hbs))
  have h2 : ∀ᶠ u in 𝓝 (c x), u k = 0 := by
    filter_upwards [(c.symm.continuousAt (c.map_source hx.1)).tendsto.eventually
      ((c.left_inv hx.1).symm ▸ h1), c.open_target.mem_nhds (c.map_source hx.1)] with u hu hut
    rwa [c.right_inv hut] at hu
  have h3 : ∀ᶠ t in 𝓝 (c x k), Function.update (c x) k t k = 0 :=
    ((continuous_const.update k continuous_id).tendsto' (c x k) (c x)
      (Function.update_eq_self k _)).eventually h2
  simp only [Function.update_self, hx.2] at h3
  obtain ⟨t, h0, ht⟩ := ((h3.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin).exists
    (f := 𝓝[≠] 0)
  exact ht h0

/-- **The smooth members of a Lefschetz family are dense**: near a node the curves with this node
are those over `t = 0`. -/
theorem IsLefschetzFamily.dense_nodes_eq_zero
    {C : ball (0 : Fin d → ℂ) 1 → StableNodalCurve g n} (h : IsLefschetzFamily d C) :
    Dense {b | (C b).nodes = 0} := by
  obtain ⟨E, _, _, _, _, π, σ, i, hball, hπ, hnode, hproper, -, hi⟩ := h
  have := isOpen_ball.locallyCompactSpace (X := Fin d → ℂ) (s := ball 0 1)
  have : SigmaCompactSpace E := ⟨⟨fun m => π ⁻¹' (Subtype.val '' compactCovering (ball 0 1) m),
    fun m => hproper _ ((isCompact_compactCovering _ m).image continuous_subtype_val)
      (Subtype.coe_image_subset _ _), by
    rw [← preimage_iUnion, ← image_iUnion, iUnion_compactCovering, image_univ, Subtype.range_coe]
    exact eq_univ_of_forall fun x => hball (mem_range_self x)⟩⟩
  have := ChartedSpace.secondCountable_of_sigmaCompact (Fin (d + 1) → ℂ) E
  set Z := {x | ¬ Surjective (mfderiv 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin d → ℂ) π x)}
  have hZ : ∀ x ∈ Z, ∃ U ∈ 𝓝 x, IsNowhereDense (π '' (U ∩ Z)) := fun x hx => by
    obtain ⟨e, he, c, hc, k, hxe, hmaps, hπe⟩ := (hnode x).resolve_left hx
    refine ⟨e.source, e.open_source.mem_nhds hxe,
      (isNowhereDense_setOf_coordinate_eq_zero c k).mono ?_⟩
    rintro _ ⟨y, ⟨hy, hyZ⟩, rfl⟩
    have := not_not.1 ((StableMappingClass.Moduli.surjective_mfderiv_iff_of_nodeChart he hc hmaps
      hπe hy (hπ y)).not.1 hyZ)
    exact ⟨hmaps hy, by rw [hπe y hy k, if_pos rfl, this.1, zero_mul]⟩
  choose! U hU hUZ using hZ
  obtain ⟨t, htZ, ht, hcover⟩ := TopologicalSpace.countable_cover_nhdsWithin
    fun x hx => mem_nhdsWithin_of_mem_nhds (hU x hx)
  refine dense_iff_inter_open.2 fun V hV hV' => ?_
  by_contra hempty
  refine not_isMeagre_of_isOpen (isOpen_ball.isOpenEmbedding_subtypeVal.isOpenMap V hV)
    (hV'.image _) ((isMeagre_biUnion ht fun x hx => (hUZ x (htZ hx)).isMeagre).mono ?_)
  rintro _ ⟨b, hb, rfl⟩
  obtain ⟨hd, -, hglue, hr, -⟩ := hi b
  have h0 : (C b).nodes ≠ 0 := fun h0 => hempty ⟨b, hb, h0⟩
  let k : Fin (C b).nodes := ⟨0, Nat.pos_of_ne_zero h0⟩
  have hk : i b ((C b).node k).1 ∈ Z := fun hs =>
    (StableMappingClass.Moduli.surjective_mfderiv_iff_notMem_branchSet hπ hnode hd hglue hr
      ((C b).node k).1).1 hs (.inl ⟨k, rfl⟩)
  obtain ⟨x, hx, hxk⟩ := mem_iUnion₂.1 (hcover hk)
  exact mem_iUnion₂.2 ⟨x, hx, _, ⟨hxk, hk⟩, hr.subset (mem_range_self _)⟩

/-- **A family all of whose members have a node**, such as a constant one, is no Lefschetz
family. -/
theorem not_isLefschetzFamily {C : ball (0 : Fin d → ℂ) 1 → StableNodalCurve g n}
    (hC : ∀ b, (C b).nodes ≠ 0) : ¬ IsLefschetzFamily d C := fun h =>
  have : Nonempty (ball (0 : Fin d → ℂ) 1) := ⟨0, mem_ball_self one_pos⟩
  let ⟨b, hb⟩ := h.dense_nodes_eq_zero.nonempty
  hC b hb

end StableNodalCurve
