/-
The thickened graph of a closed connected filling lifted to space along a surgery map.
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.BlackboardSurgery
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold3.OrientedSurgeryUnique
import Canon.Lemmas.Manifold3.SurgeryMapDiffeomorph
import Canon.Lemmas.FurtherProofs.Manifold.BoxPush
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Present.Drawing
import Canon.Manifold.Orientation.ModelChange

/-!
# The graph of a closed filling in space

A closed connected oriented manifold is surgery on a link in space.  What the surgery map does not
reach from space is a closed set of finitely many curves.  An orientation preserving
diffeomorphism moves the thickened coupons off these curves and then, keeping the coupons, the
thickened arcs; so the thickened graph lifts to space, off the link.

## Main results

* `FieldTheoryResults.SurgeryHQFT.exists_surgeryCurves`: what a surgery map does not reach from space.
* `FieldTheoryResults.SurgeryHQFT.exists_diffeomorph_graph_avoid`: the graph moved off curves.
* `FieldTheoryResults.SurgeryHQFT.exists_graphLift`: the graph in space.
-/

open Set Filter Function CategoryTheory TensorCat DefectTQFT HQFT
open scoped Manifold ContDiff Topology

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

/-- **What a surgery map does not reach from space.**  It is a closed set covered by finitely many
smooth curves: the cores of the glued solid tori and the image of the pole. -/
theorem exists_surgeryCurves {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M} {m : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} {T : Knot.Tube L.toSphere}
    {p q : Fin m → ℤ} {σ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hσ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T p q o σ) :
    ∃ (Z : Set M) (γ : Option (Fin m) → ℝ → M), IsClosed Z ∧
      (∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i)) ∧ Z ⊆ ⋃ i, range (γ i) ∧
      ∀ y ∉ Z, ∃ v, Knot.stereoInv v ∈ L.toSphere.complement ∧ σ (Knot.stereoInv v) = y := by
  obtain ⟨hT2, -, h₀, r₀, s₀, hemb, -, -, hh₀, -, hcov, -, hglue, -, -⟩ := hσ
  refine ⟨(range fun y : L.toSphere.complement => σ y)ᶜ ∪
    σ '' ({Knot.spherePole} ∩ L.toSphere.complement),
    fun c t => c.elim (σ Knot.spherePole) fun c => h₀ c (t, 0),
    hemb.isOpen_range.isClosed_compl.union
      (((finite_singleton _).inter_of_left _).image _).isClosed, fun c => ?_, ?_, fun y hy => ?_⟩
  · cases c with
    | none => exact contMDiff_const
    | some c => exact (hh₀ c).comp (contDiff_id.prodMk contDiff_const).contMDiff
  · rintro y (hy | ⟨z, ⟨rfl, -⟩, rfl⟩)
    · rcases (hcov ▸ mem_univ y : y ∈ _) with h | h
      · exact absurd h hy
      obtain ⟨c, ⟨t, w⟩, rfl⟩ := mem_iUnion.1 h
      rcases eq_or_ne w 0 with rfl | hw
      · exact mem_iUnion.2 ⟨some c, t, rfl⟩
      have hexp : Complex.exp ((Real.log ‖w‖ : ℂ) + (w.arg : ℂ) * Complex.I) = w := by
        rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 hw),
          Complex.norm_mul_exp_arg_mul_I]
      set ξ : L.toSphere.complement := ⟨_, T.mem_complement c
        ((q c : ℝ) * w.arg + (s₀ c : ℝ) * t) (Complex.exp_ne_zero ((Real.log ‖w‖ : ℂ) +
          (((p c : ℝ) * w.arg + (r₀ c : ℝ) * t : ℝ) : ℂ) * Complex.I))⟩
      exact absurd ⟨ξ, (hglue c ξ t (Real.log ‖w‖) w.arg rfl).trans
        (congrArg (fun u => h₀ c (t, u)) hexp)⟩ hy
    · exact mem_iUnion.2 ⟨none, 0, rfl⟩
  · rw [mem_union, not_or, notMem_compl_iff] at hy
    obtain ⟨⟨z, rfl⟩, hy2⟩ := hy
    have hne : (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≠ Knot.spherePole := fun h =>
      hy2 ⟨z, ⟨h, z.2⟩, rfl⟩
    have hz := Knot.stereoInv_stereoProj_of_ne_spherePole hne
    exact ⟨_, show Knot.stereoInv _ ∈ L.toSphere.complement by rw [hz]; exact z.2, congrArg σ hz⟩

variable {W : HQFT.Cobordism.{0} 2}

/-- A box embedding is an oriented parametrisation of an open set. -/
theorem IsBoxEmbedding.exists_parametrisation {e : ℝ × ℝ × ℝ → W.W} (he : IsBoxEmbedding W e) :
    ∃ U : Set (ℝ × ℝ × ℝ), IsOpen U ∧ box ⊆ U ∧ InjOn e U ∧ ∀ p ∈ U,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ e p ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation).PreservesAt
        W.orientation.toOrientation e p := by
  obtain ⟨U, hU, hbU, hs, hi, -, ho⟩ := he
  exact ⟨U, hU, hbU, hi, fun p hp => ⟨Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (eventually_of_mem (hU.mem_nhds hp) fun z hz => hs.contMDiffAt (hU.mem_nhds hz))
    (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (ho p hp)), ho p hp⟩⟩

/-- A place across an arc lies on the base of its coupon. -/
theorem portPlace_mem_Icc {n i : ℕ} (hi : i < n) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    portPlace n i s ∈ Icc (0 : ℝ) 1 := by
  have h : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast hi
  have h0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  obtain ⟨hs0, hs1⟩ := hs
  exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- **The graph moved off curves.**  An orientation preserving diffeomorphism moves all thickened
coupons and arcs off a closed set of countably many curves. -/
theorem exists_diffeomorph_graph_avoid (Γ : RibbonGraph W) {ι : Type*} [Countable ι]
    {Z : Set W.W} (hZ : IsClosed Z) {γ : ι → ℝ → W.W}
    (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) ∞ (γ i)) (hZγ : Z ⊆ ⋃ i, range (γ i)) :
    ∃ Φ : W.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.W,
      W.orientation.toOrientation.Preserves W.orientation.toOrientation Φ ∧
      (∀ c, ∀ q ∈ box, Φ (Γ.coupon c q) ∉ Z) ∧ ∀ a, ∀ q ∈ box, Φ (Γ.arc a q) ∉ Z := by
  classical
  set o := W.orientation.toOrientation
  have hboxc : IsCompact box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  choose Uc hUc hbUc hic hlc using fun c => (Γ.isBoxEmbedding_coupon c).exists_parametrisation
  choose Ua hUa hbUa hia hla using fun a => (Γ.isBoxEmbedding_arc a).exists_parametrisation
  have hcK : ∀ c, IsCompact (Γ.coupon c '' box) := fun c => hboxc.image_of_continuousOn
    fun q hq => (hlc c q (hbUc c hq)).1.contMDiffAt.continuousAt.continuousWithinAt
  have haK : ∀ a, IsCompact (Γ.arc a '' box) := fun a => hboxc.image_of_continuousOn
    fun q hq => (hla a q (hbUa a hq)).1.contMDiffAt.continuousAt.continuousWithinAt
  have hpull : ∀ Φ : W.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.W,
      Φ ⁻¹' Z ⊆ ⋃ i, range (Φ.symm ∘ γ i) := fun Φ y hy => by
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 (hZγ hy)
    exact mem_iUnion.2 ⟨i, t, show Φ.symm (γ i t) = y by rw [ht]; exact Φ.symm_apply_apply y⟩
  -- first the coupons
  have hcoupons : ∀ A : Finset (Fin Γ.coupons), ∃ Φ : W.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.W,
      o.Preserves o Φ ∧ ∀ c ∈ A, ∀ q ∈ box, Φ (Γ.coupon c q) ∉ Z := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      exact ⟨Diffeomorph.refl _ _ ∞, Manifold.Orientation.preserves_diffeomorph_refl o, by simp⟩
    | @insert c A hcA ih =>
      obtain ⟨Φ, hΦo, hΦ⟩ := ih
      obtain ⟨Ψ, hΨo, hΨK, hΨB, -⟩ := exists_diffeomorph_boxPush o (hUc c)
        (fun q hq => (hlc c q hq).1) (hic c) zero_le_one (hbUc c) (hZ.preimage Φ.continuous)
        (fun i => Φ.symm.contMDiff.comp (hγ i)) (hpull Φ)
        (A.finite_toSet.isCompact_biUnion fun c' _ => hcK c').isClosed
        fun q hq hmem => by
          obtain ⟨c', hc', hqc⟩ := mem_iUnion₂.1 hmem
          exact (Γ.coupon_disjoint c c' fun e => hcA (e ▸ hc')).notMem_of_mem_left
            (mem_image_of_mem _ hq) hqc
      refine ⟨Ψ.trans Φ, hΦo.comp hΨo (Φ.mdifferentiable (by simp))
        (Ψ.mdifferentiable (by simp)), fun c' hc' q hq => ?_⟩
      rcases Finset.mem_insert.1 hc' with rfl | hc'
      · exact hΨB q hq
      · show Φ (Ψ (Γ.coupon c' q)) ∉ Z
        rw [hΨK _ (mem_iUnion₂.2 ⟨c', hc', mem_image_of_mem _ hq⟩)]
        exact hΦ c' hc' q hq
  -- then the arcs
  have harcs : ∀ A : Finset Γ.Arc, ∃ Φ : W.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.W,
      o.Preserves o Φ ∧ (∀ c, ∀ q ∈ box, Φ (Γ.coupon c q) ∉ Z) ∧
        ∀ a ∈ A, ∀ q ∈ box, Φ (Γ.arc a q) ∉ Z := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      obtain ⟨Φ, hΦo, hΦ⟩ := hcoupons Finset.univ
      exact ⟨Φ, hΦo, fun c => hΦ c (Finset.mem_univ c), by simp⟩
    | @insert a A haA ih =>
      obtain ⟨Φ, hΦo, hΦc, hΦa⟩ := ih
      -- the ends of the arc are free
      set K₀ : Set (ℝ × ℝ × ℝ) := box ∩ Γ.arc a ⁻¹' (Φ ⁻¹' Z) with hK₀
      have hK₀c : IsCompact K₀ := hboxc.of_isClosed_subset
        (ContinuousOn.preimage_isClosed_of_isClosed
          (fun q hq => (hla a q (hbUa a hq)).1.contMDiffAt.continuousAt.continuousWithinAt)
          hboxc.isClosed (hZ.preimage Φ.continuous)) inter_subset_left
      have hends : ∀ q ∈ K₀, 0 < min q.2.1 (1 - q.2.1) := by
        rintro ⟨s, t, z⟩ ⟨⟨hs, ht, hz⟩, hq⟩
        refine lt_min (ht.1.lt_of_ne' fun e => ?_) (sub_pos.2 (ht.2.lt_of_ne fun e => ?_))
        · obtain ⟨δ, hδ, hd⟩ := Γ.arc_end a
          have e' := hd s hs z hz 0 (by simpa using hδ)
          rw [mul_zero, add_zero] at e'
          subst e
          exact hΦc _ (portPlace (Γ.size (Γ.perm a).1) (Γ.perm a).2 s, 1, z)
            ⟨portPlace_mem_Icc (Γ.perm a).2.isLt hs, by norm_num, hz⟩
            ((congrArg (fun y => Φ y ∈ Z) e').mp hq)
        · obtain ⟨δ, hδ, hd⟩ := Γ.arc_start a
          have e' := hd s hs z hz 0 (by simpa using hδ)
          rw [mul_zero, add_zero] at e'
          subst e
          exact hΦc _ (portPlace (Γ.size a.1) a.2 s, 0, z)
            ⟨portPlace_mem_Icc a.2.isLt hs, by norm_num, hz⟩
            ((congrArg (fun y => Φ y ∈ Z) e').mp hq)
      obtain ⟨δ, hδ, hδK⟩ := hK₀c.exists_forall_le' (f := fun q => min q.2.1 (1 - q.2.1))
        (a := (0 : ℝ)) (by fun_prop) hends
      set ε := min (δ / 2) (1 / 4) with hε
      have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
      have hεδ : ε < δ := (min_le_left _ _).trans_lt (by linarith)
      have hε4 : ε ≤ 1 / 4 := min_le_right _ _
      have hsub : Icc (0 : ℝ) 1 ×ˢ Icc ε (1 - ε) ×ˢ Icc (-1 : ℝ) 1 ⊆ box := fun q hq =>
        ⟨hq.1, ⟨hε0.le.trans hq.2.1.1, hq.2.1.2.trans (by linarith)⟩, hq.2.2⟩
      obtain ⟨Ψ, hΨo, hΨK, hΨB, hΨS⟩ := exists_diffeomorph_boxPush o (hUa a)
        (fun q hq => (hla a q hq).1) (hia a) (show ε ≤ 1 - ε by linarith) (hsub.trans (hbUa a))
        (hZ.preimage Φ.continuous) (fun i => Φ.symm.contMDiff.comp (hγ i)) (hpull Φ)
        ((isCompact_iUnion hcK).union
          (A.finite_toSet.isCompact_biUnion fun a' _ => haK a')).isClosed
        fun q hq hmem => by
          rcases hmem with hm | hm
          · obtain ⟨c, p, hp, e⟩ := mem_iUnion.1 hm
            rcases Γ.arc_coupon a c q (hsub hq) p hp e.symm with ⟨h1, -⟩ | ⟨h0, -⟩
            · linarith [hq.2.1.2]
            · linarith [hq.2.1.1]
          · obtain ⟨a', ha', hqa⟩ := mem_iUnion₂.1 hm
            exact (Γ.arc_disjoint a a' fun e => haA (e ▸ ha')).notMem_of_mem_left
              (mem_image_of_mem _ (hsub hq)) hqa
      refine ⟨Ψ.trans Φ, hΦo.comp hΨo (Φ.mdifferentiable (by simp))
        (Ψ.mdifferentiable (by simp)), fun c q hq => ?_, fun a' ha' q hq => ?_⟩
      · show Φ (Ψ (Γ.coupon c q)) ∉ Z
        rw [hΨK _ (Or.inl (mem_iUnion.2 ⟨c, mem_image_of_mem _ hq⟩))]
        exact hΦc c q hq
      rcases Finset.mem_insert.1 ha' with rfl | ha'
      · by_cases hmid : q.2.1 ∈ Icc ε (1 - ε)
        · exact hΨB q ⟨hq.1, hmid, hq.2.2⟩
        obtain ⟨q', -, h1, h2, h3, e⟩ := hΨS q (hbUa a' hq) hq.1 hq.2.2
        show Φ (Ψ (Γ.arc a' q)) ∉ Z
        rw [e]
        intro hZ'
        have hd := le_min_iff.1 (hδK q' ⟨⟨h1, h2 ▸ hq.2.1, h3⟩, hZ'⟩)
        rw [h2] at hd
        exact hmid ⟨by linarith [hd.1], by linarith [hd.2]⟩
      · show Φ (Ψ (Γ.arc a' q)) ∉ Z
        rw [hΨK _ (Or.inr (mem_iUnion₂.2 ⟨a', ha', mem_image_of_mem _ hq⟩))]
        exact hΦa a' ha' q hq
  obtain ⟨Φ, hΦo, hΦc, hΦa⟩ := harcs Finset.univ
  exact ⟨Φ, hΦo, hΦc, fun a => hΦa a (Finset.mem_univ a)⟩

/-- **The thickened graph in space.**  The graph of a closed connected filling lifts to space along
a surgery map, off the link. -/
theorem exists_graphLift (P : Filling S φ) (h : IsEmpty P.surface.M)
    (hc : ConnectedSpace P.bare.W) : Nonempty (GraphLift P) := by
  have h₀ : IsEmpty P.bare.base₀.M := P.isEmpty₀
  have h₁ : IsEmpty P.bare.base₁.M := h
  have hW : BoundarylessManifold (𝓡∂ (2 + 1)) P.bare.W :=
    ModelWithCorners.Boundaryless.of_boundary_eq_empty
      (by rw [← P.bare.range_union, range_eq_empty, range_eq_empty, union_empty])
  set o := P.bare.orientation.toOrientation
  let Φ₀ := Manifold.OverEuclidean.diffeomorph (2 + 1) P.bare.W ∞
  have hΦ₀ : o.Preserves (Manifold.OverEuclidean.orientation (2 + 1) o) Φ₀ :=
    Manifold.ModelChange.preserves_equiv _ _ _
  obtain ⟨-, -, m, -, L, T, σ₀, -, -, hσ₀⟩ := exists_closedBraid_isSurgeryMap
    (M := Manifold.OverEuclidean (2 + 1) P.bare.W) (Manifold.OverEuclidean.orientation (2 + 1) o)
  set σ₁ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → P.bare.W := fun y => Φ₀.symm (σ₀ y)
  have hσ₁ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 o σ₁ :=
    hσ₀.comp_diffeomorph Φ₀.symm hΦ₀.diffeomorph_symm
  obtain ⟨Z, γ, hZ, hγ, hZγ, hreach⟩ := exists_surgeryCurves hσ₁
  obtain ⟨Φ, hΦo, hΦc, hΦa⟩ := exists_diffeomorph_graph_avoid P.graph hZ hγ hZγ
  -- the surgery map read from space
  set A : Set (EuclideanSpace ℝ (Fin 3)) := {v | Knot.stereoInv v ∈ L.toSphere.complement}
  have hAo : IsOpen A := L.toSphere.complement.2.preimage Knot.contMDiff_stereoInv.continuous
  set F : EuclideanSpace ℝ (Fin 3) → P.bare.W := fun v => σ₁ (Knot.stereoInv v)
  obtain ⟨-, -, -, -, -, hemb, hgs, ⟨oU, hoU, hgo⟩, -⟩ := hσ₁
  have hσd : ∀ y ∈ L.toSphere.complement, ContMDiffAt (𝓡 3) (𝓡∂ (2 + 1)) ∞ σ₁ y ∧
      (Manifold.sphereOrientation 3).PreservesAt o σ₁ y := fun y hy => by
    have h1 : ContMDiffAt (𝓡 3) (𝓡∂ (2 + 1)) ∞ σ₁ y :=
      contMDiffAt_subtype_iff.1 (hgs (⟨y, hy⟩ : L.toSphere.complement))
    exact ⟨h1, Manifold.Orientation.PreservesAt.of_comp_right (j := Subtype.val)
      (hoU (⟨y, hy⟩ : L.toSphere.complement)) (hgo ⟨y, hy⟩) (h1.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))⟩
  have hFl : ∀ v ∈ A, IsLocalDiffeomorphAt (𝓡 3) (𝓡∂ (2 + 1)) ∞ F v ∧
      (Manifold.Orientation.euclidean 3).PreservesAt o F v := fun v hv => by
    obtain ⟨h1, h2⟩ := hσd _ hv
    have h3 : (Manifold.Orientation.euclidean 3).PreservesAt o F v :=
      h2.comp (Knot.preserves_stereoInv v) (h1.mdifferentiableAt (by simp))
        (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp))
    refine ⟨Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint ?_
      (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt h3), h3⟩
    filter_upwards [hAo.mem_nhds hv] with z hz
    exact (hσd _ hz).1.comp z Knot.contMDiff_stereoInv.contMDiffAt
  have hFi : InjOn F A := fun v hv v' hv' e => Knot.stereoInv_injective <|
    congrArg Subtype.val (hemb.injective (a₁ := ⟨_, hv⟩) (a₂ := ⟨_, hv'⟩) e)
  -- the boxes lifted
  have hlift : ∀ e : ℝ × ℝ × ℝ → P.bare.W, IsBoxEmbedding P.bare.toCobordism e →
      (∀ q ∈ box, Φ (e q) ∉ Z) → ∃ f : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3), IsSpaceBox f ∧
        ∀ᶠ q in 𝓝ˢ box, (∀ i t, L i t ≠ f q) ∧ e q = Φ.symm (σ₁ (Knot.stereoInv (f q))) := by
    intro e he heZ
    obtain ⟨U, hU, hbU, hei, hel⟩ := he.exists_parametrisation
    set V : Set (ℝ × ℝ × ℝ) := U ∩ (fun q => Φ (e q)) ⁻¹' Zᶜ
    have hV : IsOpen V := ContinuousOn.isOpen_inter_preimage
      (fun q hq => (Φ.continuous.continuousAt.comp (x := q)
        (hel q hq).1.contMDiffAt.continuousAt).continuousWithinAt) hU hZ.isOpen_compl
    set f : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun q => invFunOn F A (Φ (e q))
    have hfA : ∀ q ∈ V, f q ∈ A ∧ F (f q) = Φ (e q) := fun q hq => invFunOn_pos (by
      obtain ⟨v, hv, hve⟩ := hreach _ hq.2
      exact ⟨v, hv, hve⟩)
    have hfl : ∀ q ∈ V, ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ f q ∧
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation).PreservesAt
          (Manifold.Orientation.euclidean 3) f q := fun q hq => by
      obtain ⟨hqA, hqF⟩ := hfA q hq
      have hl := Manifold.isLocalDiffeomorphAt_invFunOn hAo hFi hqA (hFl _ hqA).1
      have hp : o.PreservesAt (Manifold.Orientation.euclidean 3) (invFunOn F A) (F (f q)) := by
        refine Manifold.Orientation.PreservesAt.of_comp_right (hFl _ hqA).2 ?_
          (hl.mdifferentiableAt (by simp)) ((hFl _ hqA).1.mdifferentiableAt (by simp))
        exact (Manifold.Orientation.preservesAt_id _ _).congr_of_eventuallyEq
          (eventually_of_mem (hAo.mem_nhds hqA) fun z hz => (hFi.leftInvOn_invFunOn hz).symm)
      rw [hqF] at hl hp
      have hΦe : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (Φ ∘ e) q :=
        Φ.contMDiff.contMDiffAt.comp q (hel q hq.1).1.contMDiffAt
      exact ⟨ContMDiffAt.comp (g := invFunOn F A) q hl.contMDiffAt hΦe,
        Manifold.Orientation.PreservesAt.comp (f := Φ ∘ e) (x := q) hp
          ((hΦo (e q)).comp (hel q hq.1).2 (Φ.mdifferentiable (by simp) _)
            ((hel q hq.1).1.mdifferentiableAt (by simp)))
          (hl.mdifferentiableAt (by simp)) (hΦe.mdifferentiableAt (by simp))⟩
    refine ⟨f, ⟨V, hV, fun q hq => ⟨hbU hq, heZ q hq⟩,
      fun q hq => (hfl q hq).1.contDiffAt.contDiffWithinAt, fun q hq q' hq' hqq => ?_,
      fun q hq => (hfl q hq).2⟩, eventually_of_mem
        (hV.mem_nhdsSet.2 fun q hq => ⟨hbU hq, heZ q hq⟩) fun q hq => ?_⟩
    · exact hei hq.1 hq'.1 (Φ.injective
        ((hfA q hq).2.symm.trans ((congrArg F hqq).trans (hfA q' hq').2)))
    · obtain ⟨hqA, hqF⟩ := hfA q hq
      refine ⟨fun i t hit => (Knot.Link.mem_complement _ _).1 hqA i t ?_, ?_⟩
      · show Knot.stereoInv (L i t) = Knot.stereoInv (f q)
        rw [hit]
      · rw [show σ₁ (Knot.stereoInv (f q)) = Φ (e q) from hqF]
        exact (Φ.symm_apply_apply _).symm
  choose coupon hcoupon hcoupon' using fun c =>
    hlift _ (P.graph.isBoxEmbedding_coupon c) (hΦc c)
  choose arc harc harc' using fun a => hlift _ (P.graph.isBoxEmbedding_arc a) (hΦa a)
  exact ⟨{
    components := m
    link := L
    tube := T
    surgery := fun y => Φ.symm (σ₁ y)
    isSurgeryMap := (hσ₀.comp_diffeomorph Φ₀.symm hΦ₀.diffeomorph_symm).comp_diffeomorph Φ.symm
      hΦo.diffeomorph_symm
    coupon := coupon
    arc := arc
    isSpaceBox_coupon := hcoupon
    isSpaceBox_arc := harc
    coupon_eq := hcoupon'
    arc_eq := harc' }⟩

end FieldTheoryResults.SurgeryHQFT

end
