import Canon.Bridge.Proofs.Skein.Ribbon.GraphDrawing
import Canon.Bridge.Proofs.Skein.Ribbon.UnitNormal

/-!
# Every picture is drawn in every upright chart

The normals of a picture are, up to positive factors and multiples of the velocity, one smooth
field in each chart.  A picture of a closed graph is therefore the graph drawn by a lift of it in
any upright chart.

## Main definitions and results

* `RibbonSkein.OtherBridge.exists_framing_eq`: a point of a ribbon has one framing up to positive
  multiples and multiples of the tangent vector.
* `RibbonSkein.OtherBridge.IsPictureOf.normal`: the normals of a picture read in a chart.
* `RibbonSkein.OtherBridge.exists_lift_graph_eq`: the picture is drawn by a lift.
-/

universe v u

open CategoryTheory MonoidalCategory Set Module Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace RibbonSkein.OtherBridge

open Canon (ClosedEmbeddedRibbonGraph CouponColour differential IsPositiveFrame)
open RibbonGraphB (det3 unitSquare outward unitNormal)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {φ : SpaceChart o}
  {T : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M}
  {T' : RibbonGraphB.InManifold V o}

/-- The embedding of a drawing as a chart of space. -/
def chartOfDrawing (P : RibbonGraphB.InManifold.Drawing V o) : SpaceChart o :=
  ⟨P.nhd, P.chart, P.isOpen_nhd, P.contMDiffOn_chart, P.injOn_chart, P.preservesAt_chart⟩

/-- A periodic function has one value at parameters one apart. -/
theorem periodic_eq_of_abs_sub {β : Type*} {f : ℝ → β} (hf : Function.Periodic f 1) {s s' : ℝ}
    (h : |s - s'| = 1) : f s = f s' := by
  rcases (abs_eq zero_le_one).1 h with h | h
  · rw [show s = s' + 1 by linarith, hf]
  · rw [show s' = s + 1 by linarith, hf]

/-- The velocity of an annulus of a diagram is periodic. -/
theorem periodic_deriv_annular {A B : RibbonGraphB.Boundary V} (D : RibbonGraphB.Diagram A B)
    {r : Fin D.graph.ribbons} (hr : D.graph.annular r = true) :
    Function.Periodic (deriv (D.strand r)) 1 := fun t => by
  rw [← deriv_comp_add_const (D.strand r) 1 t]
  exact congrArg (deriv · t) (funext (D.annular_periodic r hr).1)

/-- **A point of a ribbon has one framing** up to positive multiples and multiples of the tangent
vector. -/
theorem exists_framing_eq {x : M} {τ n n' : EuclideanSpace ℝ (Fin 3)} {X X' : V}
    (h : (⟨x, τ, n, X⟩ : Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × V) ∈ T'.strands)
    (h' : (⟨x, τ, n', X'⟩ : Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × V) ∈
      T'.strands) :
    ∃ b > (0 : ℝ), ∃ c : ℝ, n' = b • n + c • τ := by
  obtain rfl | ⟨P, rfl⟩ := T'.eq_void_or_exists_graph_eq
  · exact absurd h (notMem_empty _)
  obtain ⟨r, s, hs, a, ha, b, hb, c, hz⟩ := P.mem_strands_graph_iff.1 h
  obtain ⟨r', s', hs', a', -, b', hb', c', hz'⟩ := P.mem_strands_graph_iff.1 h'
  clear h h'
  have hmem : ∀ (r : Fin P.diagram.graph.ribbons) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
      P.diagram.strand r s ∈ P.nhd := fun r s hs =>
    P.support_subset_nhd (Or.inl (mem_iUnion.2 ⟨r, mem_image_of_mem _ hs⟩))
  obtain ⟨rfl, hss⟩ := P.diagram.strand_injective r r' s s' hs hs' (P.injOn_chart (hmem r s hs)
    (hmem r' s' hs') ((congrArg Sigma.fst hz).symm.trans (congrArg Sigma.fst hz')))
  obtain ⟨e1, e2, e3⟩ : P.diagram.strand r s' = P.diagram.strand r s ∧
      deriv (P.diagram.strand r) s' = deriv (P.diagram.strand r) s ∧
      P.diagram.framing r s' = P.diagram.framing r s := by
    rcases hss with rfl | ⟨han, habs⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨(periodic_eq_of_abs_sub (P.diagram.annular_periodic r han).1 habs).symm,
        (periodic_eq_of_abs_sub (periodic_deriv_annular P.diagram han) habs).symm,
        (periodic_eq_of_abs_sub (P.diagram.annular_periodic r han).2 habs).symm⟩
  set L : ℝ × ℝ × ℝ → (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    fun p => mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) P.chart p
  have hτ : τ = L (P.diagram.strand r s)
      ((a * outward (P.diagram.graph.dir r)) • deriv (P.diagram.strand r) s) :=
    congrArg (fun z : Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × V =>
      (z.2.1 : EuclideanSpace ℝ (Fin 3))) hz
  have hn : n = L (P.diagram.strand r s)
      (b • P.diagram.framing r s + c • deriv (P.diagram.strand r) s) :=
    congrArg (fun z : Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × V =>
      (z.2.2.1 : EuclideanSpace ℝ (Fin 3))) hz
  have hn' : n' = L (P.diagram.strand r s')
      (b' • P.diagram.framing r s' + c' • deriv (P.diagram.strand r) s') :=
    congrArg (fun z : Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × V =>
      (z.2.2.1 : EuclideanSpace ℝ (Fin 3))) hz'
  refine ⟨b' / b, div_pos hb' hb,
    (c' - b' / b * c) / (a * outward (P.diagram.graph.dir r)), ?_⟩
  rw [hn', hn, hτ, e1, e2, e3, ← map_smul, ← map_smul, ← map_add]
  congr 1
  have ho : a * outward (P.diagram.graph.dir r) ≠ 0 :=
    mul_ne_zero ha.ne' (by cases P.diagram.graph.dir r <;> simp [RibbonGraphB.outward])
  rw [smul_smul ((c' - b' / b * c) / _), div_mul_cancel₀ _ ho, smul_add, smul_smul, smul_smul,
    div_mul_cancel₀ _ hb.ne']
  module

/-- The values of a lift at parameters with the same point. -/
theorem Lift.eq_of_curve_eq (L : Lift φ T) {e e' : T.1.Strand} {t t' : ℝ} (ht : t ∈ T.1.domain e)
    (ht' : t' ∈ T.1.domain e') (h : T.1.curve e t = T.1.curve e' t') :
    e = e' ∧ T.1.band e t = T.1.band e' t' ∧ deriv (L.strand e) t = deriv (L.strand e') t' := by
  rcases e with i | i <;> rcases e' with j | j
  · obtain ⟨rfl, k, rfl⟩ := T.1.isFramedLinkBand.injective i j t t' h
    refine ⟨rfl, ?_, ?_⟩
    · have := (T.1.isFramedLinkBand.periodic i).int_mul k t
      rw [mul_one] at this
      exact this.symm
    · have := (L.periodic_deriv_strand i).int_mul k t
      rw [mul_one] at this
      exact this.symm
  · exact absurd h (T.1.loop_ne_edge i j t t' ht')
  · exact absurd h.symm (T.1.loop_ne_edge j i t' t ht)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (@T.1.injOn_edge (i, t) ht (j, t') ht' h)
    exact ⟨rfl, rfl, rfl⟩

/-- The velocity of a strand does not vanish. -/
theorem velocity_ne_zero (e : T.1.Strand) {t : ℝ} (ht : t ∈ T.1.domain e) :
    T.1.velocity e t ≠ 0 := by
  rcases e with i | i
  · rw [Canon.EmbeddedRibbonGraph.velocity, Canon.EmbeddedRibbonGraph.domain, Sum.elim_inl,
      mfderivWithin_univ]
    exact (T.1.isFramedLinkBand.independent i t).ne_zero 0
  · exact (T.1.independent_edge i t ht).ne_zero 0

theorem subset_image_of_picture {P : RibbonGraphB.InManifold.Drawing V o}
    (hP : IsPictureOf T P.graph) : T.1.image ⊆ (chartOfDrawing P).image := by
  rw [← hP.carrier_eq]
  exact image_mono P.support_subset_nhd

namespace IsPictureOf

/-- A chosen framing vector of a picture at a point of a strand, with the velocity as tangent
vector. -/
theorem exists_normal (hP : IsPictureOf T T') (e : T.1.Strand) {t : ℝ} (ht : t ∈ T.1.domain e) :
    ∃ n : EuclideanSpace ℝ (Fin 3), (⟨T.1.curve e t, T.1.velocity e t, n, T.1.strandColour e⟩ :
      Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × V) ∈ T'.strands := by
  obtain ⟨n, hn⟩ := hP.strand_mem e t ht 1 one_pos
  rw [one_smul] at hn
  exact ⟨n, hn⟩

open Classical in
/-- The normals of a picture, read in a chart and normalised. -/
def normal (hP : IsPictureOf T T') (φ : SpaceChart o) (e : T.1.Strand) (t : ℝ) : ℝ × ℝ × ℝ :=
  if ht : t ∈ T.1.domain e then
    unitNormal (φ.pull (T.1.curve e t) (T.1.velocity e t))
      (φ.pull (T.1.curve e t) (T.1.band e t).2)
      (φ.pull (T.1.curve e t) (hP.exists_normal e ht).choose)
  else 0

/-- The normals are those of any framing vector of the picture at the point. -/
theorem normal_eq (hP : IsPictureOf T T') (e : T.1.Strand) {t : ℝ} (ht : t ∈ T.1.domain e)
    {τ n : EuclideanSpace ℝ (Fin 3)} {X : V}
    (h : (⟨T.1.curve e t, τ, n, X⟩ :
      Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × V) ∈ T'.strands) :
    hP.normal φ e t = unitNormal (φ.pull (T.1.curve e t) (T.1.velocity e t))
      (φ.pull (T.1.curve e t) (T.1.band e t).2) (φ.pull (T.1.curve e t) n) := by
  rw [normal, dif_pos ht]
  have hc := (hP.exists_normal e ht).choose_spec
  obtain ⟨-, r, hr, hrτ⟩ := T'.eq_of_mem_strands h hc
  have h' := T'.smul_tangent_mem_strands h hr
  rw [← hrτ] at h'
  obtain ⟨b, hb, c, hbc⟩ := exists_framing_eq h' hc
  rw [hbc, map_add, map_smul, map_smul]
  exact RibbonGraphB.unitNormal_combination _ _ _ hb.ne' c

/-- The chosen framing vectors complete velocity and band vector to positive triples. -/
theorem det3_pos (hP : IsPictureOf T T') (hT : T.1.image ⊆ φ.image) (L : Lift φ T)
    (e : T.1.Strand) {t : ℝ} (ht : t ∈ T.1.domain e) {r : ℝ} (hr : 0 < r)
    {n : EuclideanSpace ℝ (Fin 3)} {X : V}
    (h : (⟨T.1.curve e t, r • T.1.velocity e t, n, X⟩ :
      Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × V) ∈ T'.strands) :
    0 < det3 (φ.pull (T.1.curve e t) (T.1.velocity e t))
      (φ.pull (T.1.curve e t) (T.1.band e t).2) (φ.pull (T.1.curve e t) n) := by
  obtain ⟨e', t', ht', r', -, hx, -, -, hpos⟩ := hP.exists_strand _ h
  obtain ⟨-, hband, -⟩ := L.eq_of_curve_eq ht ht' hx
  have hpos' : IsPositiveFrame (o.toFun (T.1.curve e t)) (frame3 (x := T.1.curve e t)
      (r • T.1.velocity e t) (T.1.band e t).2 n) := by
    have key : ∀ (b b' : TangentBundle (𝓡 3) M), b = b' →
        ((b.2 : EuclideanSpace ℝ (Fin 3)) = (b'.2 : EuclideanSpace ℝ (Fin 3))) :=
      fun b b' hb => by rw [hb]
    rw [key _ _ hband]
    exact hpos
  have h2 := (φ.isPositiveFrame_iff (hT (curve_mem_image e ht)) (r • T.1.velocity e t)
    (T.1.band e t).2 n).1 hpos'
  have e1 := det3_smul_left_add (φ.pull (T.1.curve e t) (T.1.velocity e t))
    (φ.pull (T.1.curve e t) (T.1.band e t).2) (φ.pull (T.1.curve e t) n) r 1 0
  rw [one_smul, zero_smul, add_zero, mul_one] at e1
  rw [map_smul, e1] at h2
  exact pos_of_mul_pos_right h2 hr.le

theorem normal_periodic (hP : IsPictureOf T T') (hT : T.1.image ⊆ φ.image) (L : Lift φ T)
    (i : Fin T.1.numLoops) : Function.Periodic (hP.normal φ (Sum.inl i)) 1 := fun t => by
  have ht : t ∈ T.1.domain (Sum.inl i) := mem_univ t
  have ht1 : t + 1 ∈ T.1.domain (Sum.inl i) := mem_univ _
  have hband : T.1.band (Sum.inl i) (t + 1) = T.1.band (Sum.inl i) t :=
    T.1.isFramedLinkBand.periodic i t
  have hcurve : T.1.curve (Sum.inl i) (t + 1) = T.1.curve (Sum.inl i) t :=
    congrArg Bundle.TotalSpace.proj hband
  obtain ⟨n, hn⟩ := hP.exists_normal (Sum.inl i) ht
  rw [hP.normal_eq (φ := φ) _ ht hn,
    hP.normal_eq (φ := φ) _ ht1 (τ := T.1.velocity (Sum.inl i) t) (n := n)
      (X := T.1.strandColour (Sum.inl i)) (hcurve ▸ hn),
    ← L.deriv_strand hT _ ht1, ← L.deriv_strand hT _ ht, L.periodic_deriv_strand i t, hcurve]
  have key : ∀ (b b' : TangentBundle (𝓡 3) M), b = b' →
      ((b.2 : EuclideanSpace ℝ (Fin 3)) = (b'.2 : EuclideanSpace ℝ (Fin 3))) :=
    fun b b' hb => by rw [hb]
  rw [key _ _ hband]

/-- The normals are smooth. -/
theorem contDiffOn_normal (hP : IsPictureOf T T') (hT : T.1.image ⊆ φ.image) (e : T.1.Strand) :
    ContDiffOn ℝ ∞ (hP.normal φ e) (T.1.domain e) := by
  intro t₀ ht₀
  obtain ⟨n₀, hn₀⟩ := hP.exists_normal e ht₀
  obtain rfl | ⟨P, rfl⟩ := T'.eq_void_or_exists_graph_eq
  · exact absurd hn₀ (notMem_empty _)
  set ψ := chartOfDrawing P with hψ
  have hTψ : T.1.image ⊆ ψ.image := subset_image_of_picture hP
  obtain ⟨L'⟩ := exists_lift (φ := ψ) hTψ
  obtain ⟨L⟩ := exists_lift (φ := φ) hT
  obtain ⟨γ, β, hγ, hβ, -, hβeq⟩ := exists_read_extension (φ := φ) hT e
  set D := P.diagram with hD
  have hmem : ∀ (r : Fin D.graph.ribbons) (s : ℝ), s ∈ Icc (0 : ℝ) 1 → D.strand r s ∈ P.nhd :=
    fun r s hs => P.support_subset_nhd (Or.inl (mem_iUnion.2 ⟨r, mem_image_of_mem _ hs⟩))
  have hread : ∀ t ∈ T.1.domain e, ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
      P.chart (D.strand r s) = T.1.curve e t → D.strand r s = L'.strand e t := by
    intro t ht r s hs h
    rw [L'.strand_eq e t ht, ← h]
    exact (ψ.inv_chart (hmem r s hs)).symm
  obtain ⟨r, s₀, hs₀, a, ha, b, hb, c, hz⟩ := P.mem_strands_graph_iff.1 hn₀
  have hp₀ : D.strand r s₀ = L'.strand e t₀ :=
    hread t₀ ht₀ r s₀ hs₀ (congrArg Sigma.fst hz).symm
  -- a local parameter along the ribbon
  have hd₀ : deriv (D.strand r) s₀ ≠ 0 := (D.framing_independent r s₀ hs₀).ne_zero 0
  obtain ⟨ℓ, -, hℓ⟩ := exists_dual_vector ℝ (deriv (D.strand r) s₀) (norm_ne_zero_iff.2 hd₀)
  set f : ℝ → ℝ := fun s => ℓ (D.strand r s) with hf
  have hfc : ContDiff ℝ ∞ f := ℓ.contDiff.comp (D.strand_contDiff r)
  have hfd : HasDerivAt f (ℓ (deriv (D.strand r) s₀)) s₀ :=
    ℓ.hasFDerivAt.comp_hasDerivAt s₀
      ((D.strand_contDiff r).differentiable (by simp) s₀).hasDerivAt
  have hne : ℓ (deriv (D.strand r) s₀) ≠ 0 := by
    rw [hℓ]
    exact_mod_cast norm_ne_zero_iff.2 hd₀
  let ρ : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (Units.mk0 _ hne)
  have hfd' : HasFDerivAt f (ρ : ℝ →L[ℝ] ℝ) s₀ := by
    refine hfd.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext_ring ?_)
    simp [ρ]
  set g := hfc.contDiffAt.localInverse hfd' (by simp) with hg
  have hgd : ContDiffAt ℝ ∞ g (f s₀) := hfc.contDiffAt.to_localInverse hfd' (by simp)
  have hgs : g (f s₀) = s₀ := hfc.contDiffAt.localInverse_apply_image hfd' (by simp)
  obtain ⟨O, hO, hOopen, hs₀O⟩ : ∃ O, (∀ s ∈ O, g (f s) = s) ∧ IsOpen O ∧ s₀ ∈ O :=
    eventually_nhds_iff.1
      (hfc.contDiffAt.hasStrictFDerivAt' hfd' (by simp)).eventually_left_inverse
  -- the points that are not near the given one
  let G : Set ℝ := O ∪ {s | D.graph.annular r = true ∧ (s + 1 ∈ O ∨ s - 1 ∈ O)}
  have hG : IsOpen G := by
    refine hOopen.union ?_
    by_cases hr : D.graph.annular r = true
    · simp only [hr, true_and, ofPred_or]
      exact (hOopen.preimage (by fun_prop)).union (hOopen.preimage (by fun_prop))
    · simp [hr]
  let K : Set (ℝ × ℝ × ℝ) :=
    ⋃ r', D.strand r' '' (Icc (0 : ℝ) 1 ∩ if r' = r then Gᶜ else univ)
  have hK : IsClosed K := by
    refine isClosed_iUnion_of_finite fun r' => IsCompact.isClosed ?_
    refine IsCompact.image ?_ (D.strand_contDiff r').continuous
    split_ifs
    exacts [isCompact_Icc.inter_right hG.isClosed_compl, isCompact_Icc.inter_right isClosed_univ]
  have hp₀K : L'.strand e t₀ ∉ K := by
    rw [← hp₀]
    intro hmemK
    obtain ⟨r', s, ⟨hs, hsG⟩, heq⟩ := mem_iUnion.1 hmemK
    obtain ⟨rfl, hss⟩ := D.strand_injective r' r s s₀ hs hs₀ heq
    rw [if_pos rfl] at hsG
    refine hsG ?_
    rcases hss with rfl | ⟨han, habs⟩
    · exact Or.inl hs₀O
    · refine Or.inr ⟨han, ?_⟩
      rcases (abs_eq zero_le_one).1 habs with h | h
      · exact Or.inr (by rwa [show s - 1 = s₀ by linarith])
      · exact Or.inl (by rwa [show s + 1 = s₀ by linarith])
  -- the framing of the drawing along the strand, read in the chart
  set τ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := φ.inv ∘ P.chart with hτ
  set σ : ℝ → ℝ := fun t => g (ℓ (L'.strand e t)) with hσ
  set w : ℝ → ℝ × ℝ × ℝ := fun t => fderiv ℝ τ (L'.strand e t) (D.framing r (σ t)) with hw
  have hkey : ∀ t ∈ T.1.domain e, L'.strand e t ∉ K →
      hP.normal φ e t = unitNormal (deriv (L.strand e) t) (β t) (w t) ∧
        0 < det3 (deriv (L.strand e) t) (β t) (w t) := by
    intro t ht htK
    obtain ⟨n, hn⟩ := hP.exists_normal e ht
    obtain ⟨r', s, hs, a', ha', b', hb', c', hz'⟩ := P.mem_strands_graph_iff.1 hn
    have hps : D.strand r' s = L'.strand e t := hread t ht r' s hs (congrArg Sigma.fst hz').symm
    obtain ⟨rfl, hsG⟩ : r' = r ∧ s ∈ G := by
      by_contra hcon
      refine htK (mem_iUnion.2 ⟨r', s, ⟨hs, ?_⟩, hps⟩)
      by_cases hr : r' = r
      · rw [if_pos hr]
        exact fun hsG => hcon ⟨hr, hsG⟩
      · rw [if_neg hr]
        exact mem_univ s
    obtain ⟨s', hs'O, e1, e3⟩ : ∃ s' ∈ O, D.strand r' s' = D.strand r' s ∧
        D.framing r' s' = D.framing r' s := by
      rcases hsG with hsO | ⟨han, hsO | hsO⟩
      · exact ⟨s, hsO, rfl, rfl⟩
      · exact ⟨s + 1, hsO, (D.annular_periodic r' han).1 s, (D.annular_periodic r' han).2 s⟩
      · refine ⟨s - 1, hsO, ?_, ?_⟩
        exacts [(D.annular_periodic r' han).1.sub_eq s, (D.annular_periodic r' han).2.sub_eq s]
    have hσt : σ t = s' := by
      simp only [hσ, ← hps, ← e1]
      exact hO s' hs'O
    have hx : T.1.curve e t ∈ φ.image := hT (curve_mem_image e ht)
    have hchart : P.chart (D.strand r' s) = T.1.curve e t := (congrArg Sigma.fst hz').symm
    have hchain : ∀ v, fderiv ℝ τ (D.strand r' s) v =
        φ.pull (T.1.curve e t) (ψ.push (D.strand r' s) v) := by
      intro v
      have hi : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) φ.inv (P.chart (D.strand r' s)) :=
        φ.mdifferentiableAt_inv (by rw [hchart]; exact hx)
      have hcomp := mfderiv_comp (D.strand r' s) hi (ψ.mdifferentiableAt_chart (hmem r' s hs))
      rw [mfderiv_eq_fderiv] at hcomp
      rw [← hchart]
      exact DFunLike.congr_fun hcomp v
    have hsmem : (⟨T.1.curve e t, T.1.velocity e t,
        ψ.push (D.strand r' s) (D.framing r' s), T.1.strandColour e⟩ :
        Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × V) ∈ P.graph.strands := by
      refine P.mem_strands_graph_iff.2 ⟨r', s, hs, a', ha', 1, one_pos, 0, ?_⟩
      have hvel : (T.1.velocity e t : EuclideanSpace ℝ (Fin 3)) = ψ.push (D.strand r' s)
          ((a' * outward (D.graph.dir r')) • deriv (D.strand r') s) :=
        congrArg (fun z : Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × V =>
          (z.2.1 : EuclideanSpace ℝ (Fin 3))) hz'
      have hcol : T.1.strandColour e = D.colouring.ribbon r' :=
        congrArg (fun z : Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × V => z.2.2.2) hz'
      refine RibbonGraphB.sigma_tangent_ext hchart.symm (Prod.ext hvel (Prod.ext ?_ hcol))
      show ψ.push (D.strand r' s) (D.framing r' s) = ψ.push (D.strand r' s)
        ((1 : ℝ) • D.framing r' s + (0 : ℝ) • deriv (D.strand r') s)
      rw [one_smul, zero_smul, add_zero]
    have hwt : w t = φ.pull (T.1.curve e t) (ψ.push (D.strand r' s) (D.framing r' s)) := by
      simp only [hw, hσt, e3, ← hps]
      exact hchain _
    rw [hwt, L.deriv_strand hT e ht, (hβeq t ht).2]
    exact ⟨hP.normal_eq e ht hsmem, hP.det3_pos hT L e ht one_pos (by rwa [one_smul])⟩
  -- smoothness
  have hτs : ContDiffAt ℝ ∞ τ (L'.strand e t₀) := by
    have hx : T.1.curve e t₀ ∈ φ.image := hT (curve_mem_image e ht₀)
    have hc : P.chart (L'.strand e t₀) = T.1.curve e t₀ := L'.curve_eq_chart hTψ e ht₀
    refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := φ.inv) (f := P.chart) _ ?_
      (P.contMDiffOn_chart.contMDiffAt (P.isOpen_nhd.mem_nhds ?_)))
    · rw [hc]
      exact φ.contMDiffOn_inv.contMDiffAt (φ.isOpen_image.mem_nhds hx)
    · rw [L'.strand_eq e t₀ ht₀]
      exact ψ.inv_mem (hTψ (curve_mem_image e ht₀))
  have hσs : ContDiffAt ℝ ∞ σ t₀ := by
    refine ContDiffAt.comp t₀ ?_ (ℓ.contDiff.comp (L'.strand_contDiff e)).contDiffAt
    show ContDiffAt ℝ ∞ g (ℓ (L'.strand e t₀))
    rw [← hp₀]
    exact hgd
  have hws : ContDiffAt ℝ ∞ w t₀ := by
    refine ContDiffAt.clm_apply ?_ ((D.framing_contDiff r).contDiffAt.comp t₀ hσs)
    exact (hτs.fderiv_right (m := ∞) (by simp)).comp t₀ (L'.strand_contDiff e).contDiffAt
  obtain ⟨hN, hpos⟩ := hkey t₀ ht₀ hp₀K
  have hsm : ContDiffAt ℝ ∞ (fun t => unitNormal (deriv (L.strand e) t) (β t) (w t)) t₀ :=
    RibbonGraphB.contDiffAt_unitNormal
      ((contDiff_infty_iff_deriv.1 (L.strand_contDiff e)).2.contDiffAt) hβ.contDiffAt hws hpos.ne'
  refine hsm.contDiffWithinAt.congr_of_eventuallyEq ?_ hN
  filter_upwards
      [nhdsWithin_le_nhds ((L'.strand_contDiff e).continuous.continuousAt.preimage_mem_nhds
    (hK.isOpen_compl.mem_nhds hp₀K)), self_mem_nhdsWithin] with t htK ht
  exact (hkey t ht htK).1

end IsPictureOf

/-- **Every picture is drawn by a lift** in an upright chart. -/
theorem exists_lift_graph_eq (hT : IsUprightIn φ T) (hP : IsPictureOf T T') :
    ∃ L : Lift φ T, (L.drawing hT).graph = T' := by
  obtain ⟨L₀⟩ := exists_lift (φ := φ) hT.subset_image
  have hext : ∀ e, ∃ N : ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ N ∧
      (e.isLeft = true → Function.Periodic N 1) ∧ EqOn N (hP.normal φ e) (T.1.domain e) := by
    intro e
    have hs := hP.contDiffOn_normal hT.subset_image e
    rcases e with i | i
    · exact ⟨_, contDiffOn_univ.1 hs, fun _ => hP.normal_periodic hT.subset_image L₀ i,
        fun _ _ => rfl⟩
    · obtain ⟨N, hN, hNeq⟩ := Canon.exists_contDiff_eqOn_Icc zero_lt_one hs
      exact ⟨N, hN, fun h => by simp at h, hNeq⟩
  choose N hN hNper hNeq using hext
  have hpp : ∀ {x : M}, x ∈ φ.image → ∀ a, φ.pull x (φ.push (φ.inv x) a) = a := by
    intro x hx a
    have h := φ.pull_push (φ.inv_mem hx) a
    rwa [φ.chart_inv hx] at h
  have hnormal : ∀ e, ∀ t ∈ T.1.domain e, ∃ b > (0 : ℝ), ∃ c : ℝ, ∃ n : EuclideanSpace ℝ (Fin 3),
      (⟨T.1.curve e t, T.1.velocity e t, n, T.1.strandColour e⟩ :
        Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × V) ∈ T'.strands ∧
      φ.pull (T.1.curve e t) n = b • N e t + c • deriv (L₀.strand e) t ∧
      det3 (deriv (L₀.strand e) t) (φ.pull (T.1.curve e t) (T.1.band e t).2) (N e t) = 1 := by
    intro e t ht
    obtain ⟨n, hn⟩ := hP.exists_normal e ht
    have hpos := hP.det3_pos hT.subset_image L₀ e ht one_pos (by rwa [one_smul])
    obtain ⟨b, hb, c, hbc⟩ := RibbonGraphB.exists_combination_unitNormal hpos
    rw [← hP.normal_eq (φ := φ) e ht hn, ← hNeq e ht] at hbc
    refine ⟨b, hb, c, n, hn, ?_, ?_⟩
    · rw [L₀.deriv_strand hT.subset_image e ht]
      exact hbc
    · rw [hNeq e ht, hP.normal_eq (φ := φ) e ht hn, L₀.deriv_strand hT.subset_image e ht,
        RibbonGraphB.det3_unitNormal hpos]
  let L : Lift φ T := { L₀ with
    framing := N
    framing_contDiff := hN
    periodic := fun i => ⟨(L₀.periodic i).1, hNper _ rfl⟩
    positive := fun e t ht => by
      obtain ⟨-, -, -, -, -, -, h⟩ := hnormal e t ht
      rw [h]
      exact one_pos }
  refine ⟨L, RibbonGraphB.InManifold.ext_figure (Prod.ext ?_ ?_)⟩
  swap
  · exact (L.isPictureOf hT).coupons_eq.trans hP.coupons_eq.symm
  show (L.drawing hT).graph.strands = T'.strands
  ext ⟨x, τ, n, X⟩
  constructor
  · intro hz
    obtain ⟨r, s, hs, a, ha, b, hb, c, hzr⟩ := (L.drawing hT).mem_strands_graph_iff.1 hz
    set e := (ribbonIndex T).symm r with he
    have hs' : s ∈ T.1.domain e := Icc_subset_domain e hs
    have hxi : T.1.curve e s ∈ φ.image := hT.subset_image (curve_mem_image e hs')
    obtain ⟨b₀, hb₀, c₀, n₀, hn₀, hn₀eq, -⟩ := hnormal e s hs'
    have h := T'.smul_tangent_mem_strands
      (T'.add_framing_mem_strands hn₀ (div_pos hb hb₀) (c - b / b₀ * c₀)) ha
    rw [hzr]
    refine Eq.mp (congrArg (· ∈ T'.strands) ?_) h
    refine RibbonGraphB.sigma_tangent_ext (L.curve_eq_chart hT.subset_image e hs').symm
      (Prod.ext ?_ (Prod.ext ?_ rfl))
    · show a • T.1.velocity e s = φ.push (L.strand e s) ((a * outward true) • deriv (L.strand e) s)
      rw [L.deriv_strand hT.subset_image e hs', L.strand_eq e s hs', RibbonGraphB.outward,
        if_pos rfl, mul_one, map_smul, φ.push_pull hxi]
    · show (b / b₀) • n₀ + (c - b / b₀ * c₀) • T.1.velocity e s =
        φ.push (L.strand e s) (b • N e s + c • deriv (L.strand e) s)
      apply φ.injective_pull hxi
      rw [map_add, map_smul, map_smul, hn₀eq, ← L.deriv_strand hT.subset_image e hs',
        L.strand_eq e s hs']
      rw [hpp hxi]
      show (b / b₀) • (b₀ • N e s + c₀ • deriv (L₀.strand e) s) +
        (c - b / b₀ * c₀) • deriv (L₀.strand e) s = b • N e s + c • deriv (L₀.strand e) s
      rw [smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ hb₀.ne']
      module
  · intro hz
    obtain ⟨e, t, ht, a, ha, hx, hτ, hX, -⟩ := hP.exists_strand _ hz
    simp only at hx hτ hX
    subst hX
    subst hx
    obtain ⟨b₀, hb₀, c₀, n₀, hn₀, hn₀eq, -⟩ := hnormal e t ht
    have hn₀' := T'.smul_tangent_mem_strands hn₀ ha
    subst hτ
    obtain ⟨b, hb, c, hbc⟩ := exists_framing_eq hn₀' hz
    obtain ⟨s, hs, -, hst, hdst, hfst⟩ := L.exists_mem_Icc e ht
    have he : (ribbonIndex T).symm (ribbonIndex T e) = e := (ribbonIndex T).symm_apply_apply e
    have hxi : T.1.curve e t ∈ φ.image := hT.subset_image (curve_mem_image e ht)
    refine (L.drawing hT).mem_strands_graph_iff.2 ⟨ribbonIndex T e, s, hs, a, ha, b * b₀,
      mul_pos hb hb₀, b * c₀ + c * a, ?_⟩
    have hx' : T.1.curve e t = φ.chart (L.strand ((ribbonIndex T).symm (ribbonIndex T e)) s) := by
      rw [he, ← hst, L.curve_eq_chart hT.subset_image e ht]
    refine RibbonGraphB.sigma_tangent_ext hx' ?_
    show (_, _, _) = (φ.push (L.strand ((ribbonIndex T).symm (ribbonIndex T e)) s)
        ((a * outward true) • deriv (L.strand ((ribbonIndex T).symm (ribbonIndex T e))) s),
      φ.push (L.strand ((ribbonIndex T).symm (ribbonIndex T e)) s)
        ((b * b₀) • L.framing ((ribbonIndex T).symm (ribbonIndex T e)) s +
          (b * c₀ + c * a) • deriv (L.strand ((ribbonIndex T).symm (ribbonIndex T e))) s),
      T.1.strandColour ((ribbonIndex T).symm (ribbonIndex T e)))
    rw [he, ← hst, ← hdst, ← hfst, RibbonGraphB.outward, if_pos rfl, mul_one]
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · show a • T.1.velocity e t = φ.push (L.strand e t) (a • deriv (L.strand e) t)
      rw [L.deriv_strand hT.subset_image e ht, L.strand_eq e t ht, map_smul,
        φ.push_pull hxi]
    · show n = φ.push (L.strand e t) ((b * b₀) • N e t + (b * c₀ + c * a) • deriv (L.strand e) t)
      rw [hbc, L.strand_eq e t ht]
      show (b • n₀ + c • a • T.1.velocity e t : EuclideanSpace ℝ (Fin 3)) = _
      apply φ.injective_pull hxi
      rw [map_add, map_smul, map_smul, map_smul, hn₀eq,
        ← L.deriv_strand hT.subset_image e ht]
      rw [hpp hxi]
      show b • (b₀ • N e t + c₀ • deriv (L₀.strand e) t) + c • a • deriv (L₀.strand e) t =
        (b * b₀) • N e t + (b * c₀ + c * a) • deriv (L₀.strand e) t
      module

end RibbonSkein.OtherBridge
