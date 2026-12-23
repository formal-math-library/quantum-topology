/-
The classes of a Heegaard surface against the two families of circles.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CutSystemLogarithm
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.DiagramHomology
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.DoubledFamily
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.UnlinkHomology

/-!
# Classes of a Heegaard surface

On the surface of a Heegaard diagram, with a smooth structure in which the circles are smooth,
there are `g` maps to the circle with logarithms off the lower circles and with the identity as
degrees along further loops; the matrix of their degrees along the upper circles presents the
abelianised fundamental group, and every map of degree zero along the upper circles has a
logarithm off them.  So the abelianised fundamental group of a diagram with equal families is free
of rank the genus, and that of a double cover branched along a trivial link of `r + 1` components
is free of rank `r`.

## Main results

* `FloerAnalysis.BDC.exists_surfacePairing`: the maps and the presentation.
* `FloerAnalysis.BDC.exists_surfacePairing_of_isCellCode`: for the surface of a cell code.
* `FloerAnalysis.BDC.nonempty_abelianization_equiv_of_unlink`: the cover of a trivial link.
-/

open Set Function Metric Topology Bruschlinsky Manifold3 HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.BDC

variable {M : Type} [TopologicalSpace M] [T2Space M] {g m : ℕ} {H₁ H₂ : Set M}
  {a b : Fin g → Circle → M}

omit [T2Space M] in
/-- The complement in the surface of circles with connected complement, smoothly parametrised. -/
private theorem isPreconnected_compl_circles {c : Fin g → Circle → M}
    {f : Fin g → Circle → ↥(H₁ ∩ H₂)}
    (hfc : ∀ i, range (f i) = Subtype.val ⁻¹' range (c i))
    (hc : IsConnected ((H₁ ∩ H₂) \ ⋃ i, range (c i))) :
    IsPreconnected (⋃ i, range (f i))ᶜ := by
  refine (IsInducing.subtypeVal.isPreconnected_image).1 ?_
  convert hc.isPreconnected using 1
  ext y
  simp only [hfc, mem_image, mem_compl_iff, mem_iUnion, mem_preimage, Set.mem_sdiff, not_exists]
  exact ⟨fun ⟨x, hx, e⟩ => e ▸ ⟨x.2, hx⟩, fun ⟨hy, hy'⟩ => ⟨⟨y, hy⟩, hy', rfl⟩⟩

/-- **The pairing on a smoothed Heegaard surface.** -/
theorem exists_surfacePairing (h : IsHeegaardDiagram g H₁ H₂ a b)
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) ↥(H₁ ∩ H₂)] [IsManifold (𝓡 2) ∞ ↥(H₁ ∩ H₂)]
    (o : Canon.ManifoldOrientation (𝓡 2) ↥(H₁ ∩ H₂)) {fa fb : Fin g → Circle → ↥(H₁ ∩ H₂)}
    (hfa : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (fa i))
    (hfb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (fb i))
    (hra : ∀ i, range (fa i) = Subtype.val ⁻¹' range (a i))
    (hrb : ∀ i, range (fb i) = Subtype.val ⁻¹' range (b i))
    (aC bC : Fin g → C(Circle, ↥(H₁ ∩ H₂))) (ha : ∀ i z, (aC i z : M) = a i z)
    (hb : ∀ i z, (bC i z : M) = b i z) :
    ∃ (u : Fin g → C(↥(H₁ ∩ H₂), Circle)) (γ : Fin g → C(Circle, ↥(H₁ ∩ H₂))),
      (∀ i (x : ↥(H₁ ∩ H₂)), (x : M) ∉ range (uncurry a) → u i x ≠ -1) ∧
      (∀ i k, Circle.degree ((u i).comp (aC k)) = 0) ∧
      (∀ i k, Circle.degree ((u i).comp (γ k)) = if i = k then 1 else 0) ∧
      (∀ θ : C(↥(H₁ ∩ H₂), Circle), (∀ j, Circle.degree (θ.comp (bC j)) = 0) →
        IsNull (θ.comp (⟨Subtype.val, continuous_subtype_val⟩ :
          C({x : ↥(H₁ ∩ H₂) // (x : M) ∉ range (uncurry b)}, ↥(H₁ ∩ H₂))))) ∧
      ∀ x₀ : ↥(H₁ ∩ H₂), Nonempty (Additive (Abelianization (FundamentalGroup M (x₀ : M))) ≃+
        ((Fin g → ℤ) ⧸ AddSubgroup.closure
          (range fun j i => Circle.degree ((u i).comp (bC j))))) := by
  have hmem : ∀ {c : Fin g → Circle → M} {f : Fin g → Circle → ↥(H₁ ∩ H₂)},
      (∀ i, range (f i) = Subtype.val ⁻¹' range (c i)) → ∀ x : ↥(H₁ ∩ H₂),
        x ∈ ⋃ i, range (f i) ↔ (x : M) ∈ range (uncurry c) := fun {c f} hfc x => by
    simp only [hfc, mem_iUnion, mem_preimage]
    exact ⟨fun ⟨i, z, e⟩ => ⟨(i, z), e⟩, fun ⟨⟨i, z⟩, e⟩ => ⟨i, z, e⟩⟩
  have hfd : ∀ {c : Fin g → Circle → M} {f : Fin g → Circle → ↥(H₁ ∩ H₂)},
      (∀ i, range (f i) = Subtype.val ⁻¹' range (c i)) →
      (Pairwise fun i j => Disjoint (range (c i)) (range (c j))) →
      Pairwise fun i j => Disjoint (range (f i)) (range (f j)) := fun {c f} hfc hd i j hij => by
    simp only [hfc]
    exact (hd hij).preimage _
  have heq : ∀ {c : Fin g → Circle → M} {f : Fin g → Circle → ↥(H₁ ∩ H₂)}
      (C : Fin g → C(Circle, ↥(H₁ ∩ H₂))), (∀ i z, (C i z : M) = c i z) →
      (∀ i, range (f i) = Subtype.val ⁻¹' range (c i)) → (∀ i, IsEmbedding (c i)) →
      ∀ i, range (C i) = range (f i) ∧ IsEmbedding (C i) := fun {c f} C hC hfc he i => by
    refine ⟨?_, IsEmbedding.of_comp (C i).continuous continuous_subtype_val ?_⟩
    · rw [hfc]
      ext x
      exact ⟨fun ⟨z, e⟩ => e ▸ ⟨z, (hC i z).symm⟩,
        fun ⟨z, e⟩ => ⟨z, Subtype.ext ((hC i z).trans e)⟩⟩
    · rw [show Subtype.val ∘ ⇑(C i) = c i from funext (hC i)]
      exact he i
  have hda := hfd hra h.lower_disjoint
  have hdb := hfd hrb h.upper_disjoint
  have hca := isPreconnected_compl_circles hra h.lower_connected
  have hcb := isPreconnected_compl_circles hrb h.upper_connected
  have hA := heq aC ha hra h.lower_isEmbedding
  have hB := heq bC hb hrb h.upper_isEmbedding
  obtain ⟨u, W, ht, γ, hband, hnull, hdual⟩ := exists_bandMaps o hfa hda hca
  obtain ⟨v, hv⟩ := exists_dual_circleMaps o hfa hda hca aC (fun i => (hA i).2) fun i => (hA i).1
  obtain ⟨v', hv'⟩ := exists_dual_circleMaps o hfb hdb hcb bC (fun i => (hB i).2) fun i => (hB i).1
  have hu : ∀ i k, Circle.degree ((u i).comp (aC k)) = 0 := fun i k => by
    obtain ⟨ε, hε⟩ := exists_units_degree_comp (aC k) ⟨fa k, (hfa k).isEmbedding.continuous⟩
      (hA k).2 (hfa k).isEmbedding (hA k).1
    rw [hε, hnull, mul_zero]
  refine ⟨u, γ, fun i x hx hux => hx ((hmem hra x).1 (mem_iUnion.2
    ⟨i, ((hband i).2.2.2.2.2.1 x).1 hux⟩)), hu, hdual, fun θ hθ => ?_,
    fun x₀ => nonempty_abelianization_equiv_quotient h x₀ aC bC ha hb u v v' γ hu hdual hv hv'⟩
  obtain ⟨l, hl⟩ := isNull_restrict_of_degree_eq_zero o h.isHeegaardSplitting.isOfType_inter hfb
    hdb hcb θ fun i => by
      obtain ⟨ε, hε⟩ := exists_units_degree_comp (bC i) ⟨fb i, (hfb i).isEmbedding.continuous⟩
        (hB i).2 (hfb i).isEmbedding (hB i).1
      have := hθ i
      rw [hε] at this
      exact (mul_eq_zero.1 this).resolve_left (Units.ne_zero ε)
  exact ⟨l.comp ⟨fun x => ⟨x.1, fun hx => x.2 ((hmem hrb x.1).1 hx)⟩,
    continuous_subtype_val.subtype_mk _⟩,
    fun x => hl ⟨x.1, fun hx => x.2 ((hmem hrb x.1).1 hx)⟩⟩

omit [T2Space M] in
/-- A family of circles on a Heegaard surface as maps into it. -/
theorem exists_surfaceCircles {c : Fin g → Circle → M} (hs : ∀ i, range (c i) ⊆ H₁ ∩ H₂)
    (he : ∀ i, IsEmbedding (c i)) (hd : Pairwise fun i j => Disjoint (range (c i)) (range (c j))) :
    ∃ C : Fin g → C(Circle, ↥(H₁ ∩ H₂)), (∀ i z, (C i z : M) = c i z) ∧
      (∀ i, IsEmbedding (C i)) ∧ (Pairwise fun i j => Disjoint (range (C i)) (range (C j))) ∧
        ∀ i, range (C i) = Subtype.val ⁻¹' range (c i) := by
  refine ⟨fun i => ⟨fun z => ⟨c i z, hs i (mem_range_self z)⟩, (he i).continuous.subtype_mk _⟩,
    fun _ _ => rfl, fun i => (he i).codRestrict _ _, fun i j hij => ?_, fun i => ?_⟩
  · exact disjoint_left.2 fun x ⟨z, hz⟩ ⟨z', hz'⟩ => disjoint_left.1 (hd hij)
      ⟨z, congrArg Subtype.val hz⟩ ⟨z', congrArg Subtype.val hz'⟩
  · ext x
    exact ⟨fun ⟨z, e⟩ => ⟨z, congrArg Subtype.val e⟩, fun ⟨z, e⟩ => ⟨z, Subtype.ext e⟩⟩

variable {w : M} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)}

/-- **The pairing on the surface of a cell code.** -/
theorem exists_surfacePairing_of_isCellCode (h : IsHeegaardDiagram g H₁ H₂ a b)
    (hcode : IsCellCode (H₁ ∩ H₂) (uncurry a) (uncurry b) w edge circ P) :
    ∃ (u : Fin g → C(↥(H₁ ∩ H₂), Circle)) (γ : Fin g → C(Circle, ↥(H₁ ∩ H₂)))
      (bC : Fin g → C(Circle, ↥(H₁ ∩ H₂))),
      (∀ i (x : ↥(H₁ ∩ H₂)), (x : M) ∉ range (uncurry a) → u i x ≠ -1) ∧
      (∀ i k, Circle.degree ((u i).comp (γ k)) = if i = k then 1 else 0) ∧
      (∀ θ : C(↥(H₁ ∩ H₂), Circle), (∀ j, Circle.degree (θ.comp (bC j)) = 0) →
        IsNull (θ.comp (⟨Subtype.val, continuous_subtype_val⟩ :
          C({x : ↥(H₁ ∩ H₂) // (x : M) ∉ range (uncurry b)}, ↥(H₁ ∩ H₂))))) ∧
      ∀ x₀ : ↥(H₁ ∩ H₂), Nonempty (Additive (Abelianization (FundamentalGroup M (x₀ : M))) ≃+
        ((Fin g → ℤ) ⧸ AddSubgroup.closure
          (range fun j i => Circle.degree ((u i).comp (bC j))))) := by
  obtain ⟨e⟩ := h.isHeegaardSplitting.nonempty_homeomorph_inter
  have hS : Canon.IsSurfaceOfType g 0 ↥(H₁ ∩ H₂) :=
    (isOfType_frontier_handlebody g).isSurfaceOfType.of_homeomorph e.symm
  have := hS.compactSpace
  obtain ⟨aC, ha, hae, had, har⟩ :=
    exists_surfaceCircles h.lower_subset h.lower_isEmbedding h.lower_disjoint
  obtain ⟨bC, hb, hbe, hbd, hbr⟩ :=
    exists_surfaceCircles h.upper_subset h.upper_isEmbedding h.upper_disjoint
  have hu : ∀ (c : Fin g → Circle → M) (C : Fin g → C(Circle, ↥(H₁ ∩ H₂))),
      (∀ i, range (C i) = Subtype.val ⁻¹' range (c i)) → ∀ x : ↥(H₁ ∩ H₂),
        x ∈ ⋃ i, range (C i) ↔ (x : M) ∈ range (uncurry c) := fun c C hC x => by
    simp only [hC, mem_iUnion, mem_preimage]
    exact ⟨fun ⟨i, z, e⟩ => ⟨(i, z), e⟩, fun ⟨⟨i, z⟩, e⟩ => ⟨i, z, e⟩⟩
  obtain ⟨pt, c, ⟨-, hpt⟩, -, hchart, -⟩ := id hcode
  obtain ⟨_, _, o, hsa, hsb, -⟩ := Bridge.exists_smooth_curveSystem (k := 0) hS
    (fun i => aC i) (fun j => bC j) Fin.elim0 hae hbe had hbd fun p hp => by
      obtain ⟨q, hq⟩ := (hpt (p : M)).2 ⟨(hu a aC har p).1 hp.1, (hu b bC hbr p).1 hp.2⟩
      obtain ⟨htar, h0, hax⟩ := hchart q
      have hsym : (c q).symm 0 = p := Subtype.ext (h0.trans hq)
      have hz : (0 : ℂ) ∈ (c q).target := htar ▸ mem_ball_self one_pos
      refine ⟨c q, hsym ▸ (c q).map_target hz, hsym ▸ (c q).right_inv hz, fun x hx => ?_⟩
      have hball := hax (c q x) (htar ▸ (c q).map_source hx)
      rw [(c q).left_inv hx] at hball
      exact ⟨(hu a aC har x).trans hball.1, (hu b bC hbr x).trans hball.2⟩
  choose fa hfa hfar using hsa
  choose fb hfb hfbr using hsb
  obtain ⟨u, γ, h1, -, h2, h3, h4⟩ := exists_surfacePairing h o hfa hfb
    (fun i => (hfar i).trans (har i)) (fun i => (hfbr i).trans (hbr i)) aC bC ha hb
  exact ⟨u, γ, bC, h1, h2, h3, h4⟩

/-- **Equal families.**  A diagram whose families are equal presents a free abelian group of
rank the genus. -/
theorem nonempty_abelianization_equiv_of_doubled {c : Fin g → Circle → M}
    (h : IsHeegaardDiagram g H₁ H₂ c c) (x₀ : ↥(H₁ ∩ H₂)) :
    Nonempty (Additive (Abelianization (FundamentalGroup M (x₀ : M))) ≃+ (Fin g → ℤ)) := by
  obtain ⟨e⟩ := h.isHeegaardSplitting.nonempty_homeomorph_inter
  have hS : Canon.IsSurfaceOfType g 0 ↥(H₁ ∩ H₂) :=
    (isOfType_frontier_handlebody g).isSurfaceOfType.of_homeomorph e.symm
  have := hS.compactSpace
  have hplane : Canon.HasPlaneCharts ↥(H₁ ∩ H₂) := by
    refine Canon.hasPlaneCharts_of_manifoldInterior_eq_univ (compl_empty_iff.1 ?_)
    have := hS.boundaryComponents.some.isEmpty
    exact eq_empty_of_forall_notMem fun x hx => isEmptyElim (ConnectedComponents.mk
      (⟨x, hx⟩ : Canon.manifoldBoundary 2 ↥(H₁ ∩ H₂)))
  obtain ⟨C, hC, hCe, hCd, hCr⟩ :=
    exists_surfaceCircles h.lower_subset h.lower_isEmbedding h.lower_disjoint
  have hne : (⋃ i, range (C i))ᶜ.Nonempty := by
    obtain ⟨y, hy, hy'⟩ := h.lower_connected.nonempty
    refine ⟨⟨y, hy⟩, fun hx => hy' ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨i, (hCr i).subset hi⟩
  obtain ⟨B, hBe, hBd, hBA⟩ := exists_circles_subset hplane
    (isClosed_iUnion_of_finite fun i => (isCompact_range (hCe i).continuous).isClosed).isOpen_compl
    hne g
  obtain ⟨_, _, o, hs, -, -⟩ := Bridge.exists_smooth_curveSystem hS (fun i => C i) B
    (fun i : Fin 0 => i.elim0) hCe hBe hCd hBd fun p hp => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hp.2
      exact absurd hp.1 (hBA i hi)
  choose f hf hfr using hs
  obtain ⟨u, γ, -, hu, -, -, hE⟩ := exists_surfacePairing h o hf hf
    (fun i => (hfr i).trans (hCr i)) (fun i => (hfr i).trans (hCr i)) C C hC hC
  obtain ⟨E⟩ := hE x₀
  refine ⟨E.trans (QuotientAddGroup.quotientAddEquivOfEq ?_ |>.trans
    QuotientAddGroup.quotientBot)⟩
  rw [AddSubgroup.closure_eq_bot_iff]
  rintro _ ⟨j, rfl⟩
  exact funext fun i => hu i j

omit [T2Space M] in
/-- The abelianised fundamental groups of homeomorphic path connected spaces. -/
theorem nonempty_abelianization_equiv_of_homeomorph {Y : Type*} [TopologicalSpace Y]
    [PathConnectedSpace Y] (e : M ≃ₜ Y) (x : M) (y : Y) :
    Nonempty (Additive (Abelianization (FundamentalGroup M x)) ≃+
      Additive (Abelianization (FundamentalGroup Y y))) :=
  ⟨((MulEquiv.ofBijective _ (FundamentalGroup.map_homeomorph_bijective e x)).trans
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (e x) y)).abelianizationCongr
      |>.toAdditive⟩

variable {r : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (r + 1)}
  {Y : Type*} [TopologicalSpace Y] {π : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

omit [T2Space M] in
/-- **The first homology of the cover of a trivial link**: the abelianised fundamental group of a
connected manifold homeomorphic to a double cover branched along a trivial link of `r + 1`
components is free of rank `r`. -/
theorem nonempty_abelianization_equiv_of_unlink [PathConnectedSpace M]
    (hL : L.IsotopicB (Knot.unlink (r + 1)).toSphere) (hπ : IsDoubleBranchedCover π L.carrier)
    (e : M ≃ₜ Y) (x : M) :
    Nonempty (Additive (Abelianization (FundamentalGroup M x)) ≃+ (Fin r → ℤ)) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · obtain ⟨f⟩ := nonempty_homeomorph_sphere_of_unknot hL hπ e
    have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
    have : Subsingleton (FundamentalGroup M x) :=
      (FundamentalGroup.map_homeomorph_bijective f x).1.subsingleton
    have : Subsingleton (Additive (Abelianization (FundamentalGroup M x))) :=
      (QuotientGroup.mk_surjective (s := commutator (FundamentalGroup M x))).subsingleton
    exact ⟨AddEquiv.ofBijective (0 : _ →+ (Fin 0 → ℤ)) ⟨fun _ _ _ => Subsingleton.elim _ _,
      fun _ => ⟨0, Subsingleton.elim _ _⟩⟩⟩
  · obtain ⟨L₀, Y₀, _, _, π₀, K₁, K₂, c, hL₀, hπ₀, hd⟩ := UnlinkChord.exists_isHeegaardDiagram hr
    obtain ⟨f⟩ := nonempty_homeomorph_of_isDoubleBranchedCover_of_isotopic (Nat.succ_pos r)
      (hL.trans hL₀.symm) (BranchedCover.isDoubleBranchedCover_comp_homeomorph hπ e) hπ₀
    obtain ⟨x₀⟩ := hd.isHeegaardSplitting.inter_nonempty.to_subtype
    have : PathConnectedSpace Y₀ := f.surjective.pathConnectedSpace f.continuous
    obtain ⟨E⟩ := nonempty_abelianization_equiv_of_doubled hd x₀
    obtain ⟨E'⟩ := nonempty_abelianization_equiv_of_homeomorph f x (x₀ : Y₀)
    exact ⟨E'.trans E⟩

end FloerAnalysis.BDC

end
