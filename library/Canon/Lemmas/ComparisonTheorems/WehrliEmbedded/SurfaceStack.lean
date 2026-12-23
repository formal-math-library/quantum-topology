/-
The components of a stack of two embedded surfaces.
-/
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.EulerMeasureCurve
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.SurfaceWeight

/-!
# The components of a stack of two embedded surfaces

Let an embedded surface be put on top of another one.  The components of the stack are made of the
components of the two surfaces, which touch along the arcs and loops of the curve between them.
Euler characteristics, numbers of boundary points and numbers of dots add up, so the record of the
stack is the composite of the two records.

## Main results

* `ComparisonTheorems.WehrliEmbedded.eq_iff_eqvGen_touch`: the components of the stack.
* `ComparisonTheorems.WehrliEmbedded.weight_stack`: their weights.
* `ComparisonTheorems.WehrliEmbedded.dots_stack`: their dots.
* `ComparisonTheorems.WehrliEmbedded.record_stack`: the record of the stack.
* `ComparisonTheorems.WehrliEmbedded.exists_records`, `ComparisonTheorems.WehrliEmbedded.Records.comp`: the same
  for decorated cobordisms.
-/

open Set Metric Topology AlgebraicTopology BarNatan BarNatan.Cobordism BarNatan.CylinderCobordism
  BarNatan.EmbeddedCob3 FurtherNotions

noncomputable section

namespace ComparisonTheorems.WehrliEmbedded

variable {k : ℕ} {O O' O'' : Smoothing k} {p : Fin k → ℂ} {γ : O.Loop → Set ℂ}
  {γ' : O'.Loop → Set ℂ} {γ'' : O''.Loop → Set ℂ} {T T' T'' : Set ℂ} {F G D E : Set (ℂ × ℝ)}

/-- The part of the stack of the surface `G` on top of the surface `F` that a component of one of
the two surfaces becomes. -/
def stackPart : pieces F ⊕ pieces G → Set (ℂ × ℝ)
  | .inl L => rescale 0 ⁻¹' L
  | .inr L => rescale 1 ⁻¹' L

/-- The stack is the union of these parts. -/
theorem stack_eq_iUnion : stack G F = ⋃ x : pieces F ⊕ pieces G, stackPart x := by
  ext q
  rw [mem_iUnion]
  constructor
  · rintro (h | h)
    · refine ⟨.inl ⟨_, mem_image_of_mem _ h⟩, ?_⟩
      have h1 : rescale 0 q = (q.1, 2 * q.2) := Prod.ext rfl (sub_zero _)
      rw [stackPart, mem_preimage, h1]
      exact mem_connectedComponentIn h
    · exact ⟨.inr ⟨_, mem_image_of_mem _ h⟩, mem_connectedComponentIn h⟩
  · rintro ⟨L | L, hL⟩
    · have h1 : rescale 0 q = (q.1, 2 * q.2) := Prod.ext rfl (sub_zero _)
      rw [stackPart, mem_preimage, h1] at hL
      exact Or.inl (subset_of_mem_pieces L.2 hL)
    · exact Or.inr (subset_of_mem_pieces L.2 hL)

/-- The parts are closed and connected. -/
theorem isConnected_stackPart (hF : IsClosed F) (hG : IsClosed G) (x : pieces F ⊕ pieces G) :
    IsClosed (stackPart x) ∧ IsConnected (stackPart x) := by
  have key : ∀ {S K : Set (ℂ × ℝ)} (c : ℝ), IsClosed S → K ∈ pieces S →
      IsClosed (rescale c ⁻¹' K) ∧ IsConnected (rescale c ⁻¹' K) := fun {S K} c hS hK => by
    refine ⟨(isClosed_of_mem_pieces hS hK).preimage (rescale c).continuous, ?_⟩
    obtain ⟨a, ha, rfl⟩ := hK
    exact (rescale c).isConnected_preimage.2 (isConnected_connectedComponentIn_iff.2 ha)
  rcases x with L | L
  exacts [key 0 hF L.2, key 1 hG L.2]

/-- A part lies on the component of the stack that contains it. -/
theorem exists_stackPart_subset (hF : IsClosed F) (hG : IsClosed G) (x : pieces F ⊕ pieces G) :
    ∃ K : pieces (stack G F), stackPart x ⊆ K := by
  obtain ⟨q, hq⟩ := (isConnected_stackPart hF hG x).2.nonempty
  have hsub : stackPart x ⊆ stack G F := stack_eq_iUnion ▸ subset_iUnion _ x
  exact ⟨⟨_, mem_image_of_mem _ (hsub hq)⟩,
    (isConnected_stackPart hF hG x).2.isPreconnected.subset_connectedComponentIn hq hsub⟩

variable {P : Pieces O O' (pieces F)} {Q : Pieces O' O'' (pieces G)}
  {R : Pieces O O'' (pieces (stack G F))}

/-- **The contacts.**  A component of the lower surface and a component of the upper surface meet in
the stack exactly when an arc or a loop of the smoothing between them lies on both. -/
theorem nonempty_inter_stackPart_iff (hF : IsCobordism (range p) T T' F)
    (hG : IsCobordism (range p) T' T'' G) (hX : RecordsCurve p T O γ)
    (hX' : RecordsCurve p T' O' γ') (hX'' : RecordsCurve p T'' O'' γ'')
    (hP : P.AreComponents p γ γ' D) (hQ : Q.AreComponents p γ' γ'' E) (L : pieces F)
    (M : pieces G) :
    (rescale 0 ⁻¹' (L : Set (ℂ × ℝ)) ∩ rescale 1 ⁻¹' (M : Set (ℂ × ℝ))).Nonempty ↔
      P.Touch Q (.inl L) (.inr M) := by
  have e0 : ∀ z : ℂ, rescale 0 (z, 1 / 2) = (z, 1) := fun z => Prod.ext rfl (by norm_num [rescale])
  have e1 : ∀ z : ℂ, rescale 1 (z, 1 / 2) = (z, 0) := fun z => Prod.ext rfl (by norm_num [rescale])
  constructor
  · rintro ⟨⟨z, t⟩, h0, h1⟩
    have h0 : (z, 2 * t - 0) ∈ (L : Set (ℂ × ℝ)) := h0
    have h1 : (z, 2 * t - 1) ∈ (M : Set (ℂ × ℝ)) := h1
    have h2 := (mem_solidCylinder.1 (hF.2.2.2.1 (subset_of_mem_pieces L.2 h0))).2.2
    have h3 := (mem_solidCylinder.1 (hG.2.2.2.1 (subset_of_mem_pieces M.2 h1))).2.1
    obtain rfl : t = 1 / 2 := by linarith
    rw [show (2 : ℝ) * (1 / 2) - 0 = 1 by norm_num] at h0
    rw [show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num] at h1
    have hz : z ∈ T' := (hF.2.2.2.2.2.2.1 z).1 (subset_of_mem_pieces L.2 h0)
    rcases hX'.exists_of_mem hF.2.1 hz with ⟨l, hl⟩ | ⟨i, hi⟩
    · refine ⟨.inr (.inr l), .inr (.inl l), rfl, congrArg _ (Eq.symm ?_), congrArg _ (Eq.symm ?_)⟩
      · exact (hP.piece_eq_iff hX hX').2
          (portSet_subset_of_mem (q := (z, 1)) hX hX' hF L.2 ⟨hl, rfl⟩ h0)
      · exact (hQ.piece_eq_iff hX' hX'').2
          (portSet_subset_of_mem (q := (z, 0)) hX' hX'' hG M.2 ⟨hl, rfl⟩ h1)
    · have h4 := mem_of_mem_connectedComponentIn (fun w hw => (hF.2.2.2.2.2.2.1 w).2 hw) L.2 h0 hz
        hi
      have h5 := mem_of_mem_connectedComponentIn (fun w hw => (hG.2.2.2.2.2.1 w).2 hw) M.2 h1 hz hi
      refine ⟨.inl i, .inl i, rfl, congrArg _ (Eq.symm ?_), congrArg _ (Eq.symm ?_)⟩
      · exact (hP.piece_eq_iff hX hX').2
          (portSet_subset_of_mem (q := (p i, 1)) hX hX' hF L.2 ⟨rfl, zero_le_one, le_rfl⟩ h4)
      · exact (hQ.piece_eq_iff hX' hX'').2
          (portSet_subset_of_mem (q := (p i, 0)) hX' hX'' hG M.2 ⟨rfl, le_rfl, zero_le_one⟩ h5)
  · rintro ⟨x, y, hxy, hL, hM⟩
    obtain rfl := Sum.inl.inj hL
    obtain rfl := Sum.inr.inj hM
    have key : ∀ z : ℂ, (z, (1 : ℝ)) ∈ portSet p γ γ' x → (z, (0 : ℝ)) ∈ portSet p γ' γ'' y →
        (rescale 0 ⁻¹' (P.piece x : Set (ℂ × ℝ)) ∩ rescale 1 ⁻¹' (Q.piece y : Set _)).Nonempty :=
      fun z hz hz' => ⟨(z, 1 / 2), mem_preimage.2 ((e0 z).symm ▸ hP.portSet_subset x hz),
        mem_preimage.2 ((e1 z).symm ▸ hQ.portSet_subset y hz')⟩
    rcases x with i | l | l <;> rcases y with j | m | m <;> try cases hxy
    · exact key (p i) ⟨rfl, zero_le_one, le_rfl⟩ ⟨rfl, le_rfl, zero_le_one⟩
    · obtain ⟨⟨z, t⟩, hz, -⟩ := (isConnected_portSet hX hX' (.inr (.inr l))).nonempty
      exact key z ⟨hz, rfl⟩ ⟨hz, rfl⟩

variable {f : pieces F ⊕ pieces G → pieces (stack G F)}

/-- **The components of a stack**: two components of the two surfaces lie on the same component of
the stack exactly when a chain of contacts joins them. -/
theorem eq_iff_eqvGen_touch [Finite (pieces F)] [Finite (pieces G)]
    (hF : IsCobordism (range p) T T' F) (hG : IsCobordism (range p) T' T'' G)
    (hX : RecordsCurve p T O γ) (hX' : RecordsCurve p T' O' γ') (hX'' : RecordsCurve p T'' O'' γ'')
    (hP : P.AreComponents p γ γ' D) (hQ : Q.AreComponents p γ' γ'' E) (hf : ∀ x, stackPart x ⊆ f x)
    (x y : pieces F ⊕ pieces G) : f x = f y ↔ Relation.EqvGen (P.Touch Q) x y := by
  have hpart := isConnected_stackPart hF.2.2.1.isClosed hG.2.2.1.isClosed
  have hmeet := nonempty_inter_stackPart_iff hF hG hX hX' hX'' hP hQ
  rw [eq_iff_eqvGen_of_iUnion (fun x => (hpart x).1) (fun x => (hpart x).2.nonempty)
    stack_eq_iUnion.le hf]
  constructor
  · refine fun h => Relation.EqvGen.rec (fun x y h => ?_) .refl (fun _ _ _ => .symm _ _)
      (fun _ _ _ _ _ => .trans _ _ _) h
    rcases x with L | M <;> rcases y with L' | M'
    · obtain ⟨q, hq, hq'⟩ := h
      exact eq_of_mem_pieces (K := L) (L := L') hq hq' ▸ .refl _
    · exact .rel _ _ ((hmeet L M').1 h)
    · exact .symm _ _ (.rel _ _ ((hmeet L' M).1 (inter_comm _ _ ▸ h)))
    · obtain ⟨q, hq, hq'⟩ := h
      exact eq_of_mem_pieces (K := M) (L := M') hq hq' ▸ .refl _
  · refine Relation.EqvGen.mono ?_ x y
    rintro _ _ ⟨a, b, hab, rfl, rfl⟩
    exact (hmeet _ _).2 ⟨a, b, hab, rfl, rfl⟩

/-- A port of the stack lies on the component of the stack that contains the component of one of the
two surfaces on which it lies. -/
theorem piece_eq_of_liesOn (hX : RecordsCurve p T O γ) (hX' : RecordsCurve p T' O' γ')
    (hX'' : RecordsCurve p T'' O'' γ'') (hP : P.AreComponents p γ γ' D)
    (hQ : Q.AreComponents p γ' γ'' E) {D' : Set (ℂ × ℝ)} (hR : R.AreComponents p γ γ'' D')
    (hf : ∀ x, stackPart x ⊆ f x) (x : Port O O'') (y : pieces F ⊕ pieces G)
    (h : P.LiesOn Q (keepPort O' x) y) : R.piece x = f y := by
  have e0 : ∀ z : ℂ, rescale 0 (z, 0) = (z, 0) := fun z => Prod.ext rfl (by norm_num [rescale])
  have e1 : ∀ z : ℂ, rescale 1 (z, 1) = (z, 1) := fun z => Prod.ext rfl (by norm_num [rescale])
  have key0 : ∀ (z : ℂ) (a : Port O O'), (z, (0 : ℝ)) ∈ portSet p γ γ'' x →
      (z, (0 : ℝ)) ∈ portSet p γ γ' a → R.piece x = f (.inl (P.piece a)) := fun z a h h' =>
    eq_of_mem_pieces (hR.portSet_subset x h) (hf (.inl (P.piece a))
      (mem_preimage.2 ((e0 z).symm ▸ hP.portSet_subset a h')))
  have key1 : ∀ (z : ℂ) (a : Port O' O''), (z, (1 : ℝ)) ∈ portSet p γ γ'' x →
      (z, (1 : ℝ)) ∈ portSet p γ' γ'' a → R.piece x = f (.inr (Q.piece a)) := fun z a h h' =>
    eq_of_mem_pieces (hR.portSet_subset x h) (hf (.inr (Q.piece a))
      (mem_preimage.2 ((e1 z).symm ▸ hQ.portSet_subset a h')))
  rcases h with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;> rcases x with i | l | l <;>
    rcases a with j | m | m <;> try cases ha
  · exact key0 (p i) _ ⟨rfl, le_rfl, zero_le_one⟩ ⟨rfl, le_rfl, zero_le_one⟩
  · obtain ⟨⟨z, t⟩, hz, -⟩ := (isConnected_portSet hX hX' (.inr (.inl l))).nonempty
    exact key0 z _ ⟨hz, rfl⟩ ⟨hz, rfl⟩
  · exact key1 (p i) _ ⟨rfl, zero_le_one, le_rfl⟩ ⟨rfl, zero_le_one, le_rfl⟩
  · obtain ⟨⟨z, t⟩, hz, -⟩ := (isConnected_portSet hX' hX'' (.inr (.inr l))).nonempty
    exact key1 z _ ⟨hz, rfl⟩ ⟨hz, rfl⟩

/-- **The weights add up** in a stack. -/
theorem weight_stack [Fintype (pieces F)] [Fintype (pieces G)]
    (hp : Function.Injective p) (hF : IsCobordism (range p) T T' F) (hFv : IsVertical F)
    (hG : IsCobordism (range p) T' T'' G) (hGv : IsVertical G) (hX : RecordsCurve p T O γ)
    (hX' : RecordsCurve p T' O' γ') (hX'' : RecordsCurve p T'' O'' γ'')
    (hP : P.AreComponents p γ γ' D) (hQ : Q.AreComponents p γ' γ'' E) {D' : Set (ℂ × ℝ)}
    (hR : R.AreComponents p γ γ'' D') (hf : ∀ x, stackPart x ⊆ f x) (K : pieces (stack G F))
    [DecidablePred fun x => f x = K] :
    R.weight K = ∑ x with f x = K, Sum.elim P.weight Q.weight x := by
  have hS := isCobordism_stack hG hGv hF hFv
  have := locallyConnectedSpace_of_isNeatSurface hS.2.2.2.2.1 hS.2.2.2.1
  have := (finite_pieces hS.2.2.1).fintype
  obtain ⟨η, hη, -, hbot, -⟩ := exists_levels hG hGv
  obtain ⟨η', hη', -, -, htop⟩ := exists_levels hF hFv
  have m1 := min_le_left η η'
  have m2 := min_le_right η η'
  obtain ⟨δ, hδ⟩ : ∃ δ, 2 * δ = min η η' := ⟨min η η' / 2, by ring⟩
  have hδ0 : 0 < δ := by linarith [lt_min hη hη']
  have hstack : ∀ z t, 1 / 2 - δ < t → t < 1 / 2 + δ → ((z, t) ∈ stack G F ↔ z ∈ T') := by
    intro z t h h'
    rcases le_total t (1 / 2) with ht | ht
    · rw [mem_stack_of_le hG hF ht]
      exact htop z _ (by linarith) (by linarith)
    · rw [mem_stack_of_ge hG hF ht]
      exact hbot z _ (by linarith) (by linarith)
  have hseg : ∀ z s t, s ∈ Ioo (1 / 2 - δ) (1 / 2 + δ) → t ∈ Ioo (1 / 2 - δ) (1 / 2 + δ) →
      (z, s) ∈ (K : Set (ℂ × ℝ)) → (z, t) ∈ (K : Set (ℂ × ℝ)) := by
    intro z s t hs ht hz
    have hzT := (hstack z s hs.1 hs.2).1 (subset_of_mem_pieces K.2 hz)
    obtain ⟨a, -, ha⟩ := K.2
    rw [← ha] at hz ⊢
    rw [connectedComponentIn_eq hz]
    refine (isPreconnected_singleton.prod isPreconnected_Ioo).subset_connectedComponentIn
      (s := {z} ×ˢ Ioo (1 / 2 - δ) (1 / 2 + δ)) ⟨rfl, hs⟩ ?_ ⟨rfl, ht⟩
    rintro ⟨w, r⟩ ⟨hw, hr⟩
    obtain rfl : w = z := hw
    exact (hstack w r hr.1 hr.2).2 hzT
  have hmid : (1 / 2 : ℝ) ∈ Ioo (1 / 2 - δ) (1 / 2 + δ) := ⟨by linarith, by linarith⟩
  set Γ : Set ℂ := {z | (z, (1 / 2 : ℝ)) ∈ (K : Set (ℂ × ℝ))}
  have hcont : Continuous fun z : ℂ => (z, (1 / 2 : ℝ)) := by fun_prop
  have hΓ : IsSmoothing (range p ∩ Γ) Γ := by
    refine isSmoothing_inter hF.2.1
      (fun z hz => (hstack z _ hmid.1 hmid.2).1 (subset_of_mem_pieces K.2 hz))
      ((isClosed_of_mem_pieces hS.2.2.1.isClosed K.2).preimage hcont) ?_
    convert (isClosed_sdiff_of_mem_pieces hS.2.2.1.isClosed K.2).preimage hcont using 1
    ext z
    exact and_congr_left fun _ => (hstack z _ hmid.1 hmid.2).symm
  have hports : ∀ i, (Sum.inl i : Port O O'') ∈ R.ports K ↔ p i ∈ Γ := fun i => by
    rw [R.mem_ports, hR.piece_eq_iff hX hX'']
    exact ⟨fun h => h ⟨rfl, by norm_num⟩, fun h => portSet_subset_of_mem hX hX'' hS K.2
      (q := (p i, 1 / 2)) ⟨rfl, by norm_num⟩ h⟩
  have hχΓ : 2 * eulerCharacteristic Γ = pointCount (R.ports K) := by
    rw [two_mul_eulerCharacteristic hΓ]
    have h1 : range p ∩ Γ =
        p '' ↑(Finset.univ.filter fun i => (Sum.inl i : Port O O'') ∈ R.ports K) := by
      ext z
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, hports, mem_image, mem_ofPred_eq]
      constructor
      · rintro ⟨⟨i, rfl⟩, hi⟩
        exact ⟨i, hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, rfl⟩, hi⟩
    rw [h1, ncard_image_of_injective _ hp, ncard_coe_finset]
    rfl
  have hfinF := fun L => (hP.isOfType hp hX hX' hF L).eulerCharacteristic_eq_of_compact.1
  have hfinG := fun L => (hQ.isOfType hp hX' hX'' hG L).eulerCharacteristic_eq_of_compact.1
  obtain ⟨⟨N₁, h₁⟩, hχ₁⟩ := eulerCharacteristic_part (H := {q | q.2 ≤ 1 / 2}) (c := 0)
    (g := fun L => f (.inl L)) hF.2.2.1.isClosed hfinF (fun L => hf (.inl L)) (by
      ext ⟨z, t⟩
      show (z, t) ∈ stack G F ∧ t ≤ 1 / 2 ↔ (z, 2 * t - 0) ∈ F
      rw [sub_zero]
      refine ⟨fun h => (mem_stack_of_le hG hF h.2).1 h.1, fun h => ?_⟩
      have ht : t ≤ 1 / 2 := by linarith [(mem_solidCylinder.1 (hF.2.2.2.1 h)).2.2]
      exact ⟨(mem_stack_of_le hG hF ht).2 h, ht⟩) K
  obtain ⟨⟨N₂, h₂⟩, hχ₂⟩ := eulerCharacteristic_part (H := {q | 1 / 2 ≤ q.2}) (c := 1)
    (g := fun L => f (.inr L)) hG.2.2.1.isClosed hfinG (fun L => hf (.inr L)) (by
      ext ⟨z, t⟩
      show (z, t) ∈ stack G F ∧ 1 / 2 ≤ t ↔ (z, 2 * t - 1) ∈ G
      refine ⟨fun h => (mem_stack_of_ge hG hF h.2).1 h.1, fun h => ?_⟩
      have ht : 1 / 2 ≤ t := by linarith [(mem_solidCylinder.1 (hG.2.2.2.1 h)).2.1]
      exact ⟨(mem_stack_of_ge hG hF ht).2 h, ht⟩) K
  obtain ⟨N₃, h₃⟩ := exists_isHomologyFinite_of_isSmoothing hΓ
  have hcut := (eulerCharacteristic_cut (X := (K : Set (ℂ × ℝ))) (Γ := Γ) hδ0 (fun z t h h' =>
    ⟨fun hz => hseg z t _ ⟨h, h'⟩ hmid hz, fun hz => hseg z _ t hmid ⟨h, h'⟩ hz⟩) h₁ h₂ h₃).2
  have hR2 := hR.two_mul_weight hp hX hX'' hS K
  have hpiece := piece_eq_of_liesOn hX hX' hX'' hP hQ hR hf
  have hP2 := P.sum_pointCount_ports R (g := fun L => f (.inl L))
    (fun i => hpiece (.inl i) _ (Or.inl ⟨.inl i, rfl, rfl⟩)) K
  have hQ2 := Q.sum_pointCount_ports R (g := fun L => f (.inr L))
    (fun i => hpiece (.inl i) _ (Or.inr ⟨.inl i, rfl, rfl⟩)) K
  have hsum : 2 * ∑ x with f x = K, Sum.elim P.weight Q.weight x =
      2 * eulerCharacteristic ↥((K : Set (ℂ × ℝ)) ∩ {q | q.2 ≤ 1 / 2}) - pointCount (R.ports K) +
        (2 * eulerCharacteristic ↥((K : Set (ℂ × ℝ)) ∩ {q | 1 / 2 ≤ q.2}) -
          pointCount (R.ports K)) := by
    rw [Finset.sum_filter, Fintype.sum_sum_type, ← Finset.sum_filter, ← Finset.sum_filter, mul_add,
      hχ₁, hχ₂, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    nth_rw 1 [← hP2]
    rw [← hQ2, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun L _ => hP.two_mul_weight hp hX hX' hF L)
      (Finset.sum_congr rfl fun L _ => hQ.two_mul_weight hp hX' hX'' hG L)
  omega

/-- **The dots add up** in a stack. -/
theorem dots_stack [Fintype (pieces F)] [Fintype (pieces G)] (hP : P.AreComponents p γ γ' D)
    (hQ : Q.AreComponents p γ' γ'' E) (hR : R.AreComponents p γ γ'' (stack E D))
    (hDF : D ⊆ F) (hEG : E ⊆ G) (hD : ∀ q ∈ D, q.2 < 1) (hE : ∀ q ∈ E, 0 < q.2)
    (hf : ∀ x, stackPart x ⊆ f x) (K : pieces (stack G F)) [DecidablePred fun x => f x = K] :
    R.dots K = ∑ x with f x = K, Sum.elim P.dots Q.dots x := by
  have key : ∀ {A : Set (ℂ × ℝ)} {n : ℕ}, A.encard = n → A.Finite ∧ A.ncard = n := fun h =>
    ⟨finite_of_encard_eq_coe h, congrArg ENat.toNat h⟩
  let A : pieces F ⊕ pieces G → Set (ℂ × ℝ) := Sum.elim (fun L => rescale 0 ⁻¹' (D ∩ L))
    fun L => rescale 1 ⁻¹' (E ∩ L)
  have hA : ∀ x, (A x).Finite ∧ (A x).ncard = Sum.elim P.dots Q.dots x := by
    rintro (L | L)
    · exact key ((encard_preimage_of_bijective (rescale 0).bijective _).trans
        (hP.hasGenusAndDots L).2)
    · exact key ((encard_preimage_of_bijective (rescale 1).bijective _).trans
        (hQ.hasGenusAndDots L).2)
  have hAf : ∀ x, A x ⊆ f x := by
    rintro (L | L)
    exacts [fun q hq => hf (.inl L) hq.2, fun q hq => hf (.inr L) hq.2]
  have hd : Pairwise (Function.onFun Disjoint A) := by
    rintro (L | L) (M | M) h <;> refine disjoint_left.2 fun q hq hq' => ?_
    · exact h (congrArg Sum.inl (eq_of_mem_pieces hq.2 hq'.2))
    · have h1 : 2 * q.2 - 0 < 1 := hD _ hq.1
      have h2 : 0 < 2 * q.2 - 1 := hE _ hq'.1
      linarith
    · have h1 : 2 * q.2 - 0 < 1 := hD _ hq'.1
      have h2 : 0 < 2 * q.2 - 1 := hE _ hq.1
      linarith
    · exact h (congrArg Sum.inr (eq_of_mem_pieces hq.2 hq'.2))
  have hU : stack E D ∩ K = ⋃ x : {x // f x = K}, A x := by
    ext q
    constructor
    · rintro ⟨hq | hq, hqK⟩
      · have h1 : rescale 0 q = (q.1, 2 * q.2) := Prod.ext rfl (sub_zero _)
        have h2 : q ∈ A (.inl ⟨_, mem_image_of_mem _ (hDF hq)⟩) := by
          show rescale 0 q ∈ D ∩ _
          rw [h1]
          exact ⟨hq, mem_connectedComponentIn (hDF hq)⟩
        exact mem_iUnion.2 ⟨⟨_, eq_of_mem_pieces (hAf _ h2) hqK⟩, h2⟩
      · have h2 : q ∈ A (.inr ⟨_, mem_image_of_mem _ (hEG hq)⟩) :=
          ⟨hq, mem_connectedComponentIn (hEG hq)⟩
        exact mem_iUnion.2 ⟨⟨_, eq_of_mem_pieces (hAf _ h2) hqK⟩, h2⟩
    · intro hq
      obtain ⟨⟨x, rfl⟩, hx⟩ := mem_iUnion.1 hq
      refine ⟨?_, hAf x hx⟩
      rcases x with L | L
      · have h1 : rescale 0 q = (q.1, 2 * q.2) := Prod.ext rfl (sub_zero _)
        exact Or.inl (h1 ▸ hx.1)
      · exact Or.inr hx.1
  rw [← (key (hR.hasGenusAndDots K).2).2, hU,
    ncard_iUnion_of_finite (s := fun x : {x // f x = K} => A x) (fun x => (hA x).1)
    fun x y h => hd fun e => h (Subtype.ext e), finsum_eq_sum_of_fintype]
  exact (Finset.sum_congr rfl fun x _ => (hA x.1).2).trans (Finset.sum_subtype
    (Finset.univ.filter fun x => f x = K) (fun x => by simp) (Sum.elim P.dots Q.dots)).symm

/-- **The record of a stack of two surfaces is the composite of their records.** -/
theorem record_stack [Fintype (pieces F)] [Fintype (pieces G)] [Fintype (pieces (stack G F))]
    (hp : Function.Injective p) (hF : IsCobordism (range p) T T' F) (hFv : IsVertical F)
    (hG : IsCobordism (range p) T' T'' G) (hGv : IsVertical G) (hX : RecordsCurve p T O γ)
    (hX' : RecordsCurve p T' O' γ') (hX'' : RecordsCurve p T'' O'' γ'')
    (hP : P.AreComponents p γ γ' D) (hQ : Q.AreComponents p γ' γ'' E)
    (hR : R.AreComponents p γ γ'' (stack E D)) (hDF : D ⊆ F) (hEG : E ⊆ G) (hD : ∀ q ∈ D, q.2 < 1)
    (hE : ∀ q ∈ E, 0 < q.2) : P.record.comp Q.record = R.record := by
  choose f hf using exists_stackPart_subset hF.2.2.1.isClosed hG.2.2.1.isClosed
  refine Pieces.IsStack.record_comp (f := f)
    ⟨surjective_of_iUnion stack_eq_iUnion.le hf, eq_iff_eqvGen_touch hF hG hX hX' hX'' hP hQ hf,
      piece_eq_of_liesOn hX hX' hX'' hP hQ hR hf,
      fun K => by convert weight_stack hp hF hFv hG hGv hX hX' hX'' hP hQ hR hf K⟩
    fun K => by convert dots_stack hP hQ hR hDF hEG hD hE hf K

variable {V : DecoratedCobordism (range p) T T'} {W : DecoratedCobordism (range p) T' T''}

/-- Every decorated cobordism has a record. -/
theorem exists_records (hX : RecordsCurve p T O γ) (hX' : RecordsCurve p T' O' γ')
    (V : DecoratedCobordism (range p) T T') : ∃ C, Records p γ γ' V.surface V.dots C := by
  have hV := V.isCobordism
  have := (finite_pieces_of_isNeatSurface hV.2.2.2.2.1 hV.2.2.1 hV.2.2.2.1).1.fintype
  obtain ⟨P, hP⟩ := exists_areComponents hX hX' hV V.finite_dots
  exact ⟨_, hP.records hX hX' hV⟩

/-- **Records are composed when surfaces are stacked.** -/
theorem Records.comp (hp : Function.Injective p) (hX : RecordsCurve p T O γ)
    (hX' : RecordsCurve p T' O' γ') (hX'' : RecordsCurve p T'' O'' γ'') {C : DottedCobordism O O'}
    {C' : DottedCobordism O' O''} (h : Records p γ γ' V.surface V.dots C)
    (h' : Records p γ' γ'' W.surface W.dots C') :
    Records p γ γ'' (V.comp W).surface (V.comp W).dots (C.comp C') := by
  have hV := V.isCobordism
  have hW := W.isCobordism
  have hVW : IsCobordism (range p) T T'' (stack W.surface V.surface) := (V.comp W).isCobordism
  have := (finite_pieces_of_isNeatSurface hV.2.2.2.2.1 hV.2.2.1 hV.2.2.2.1).1.fintype
  have := (finite_pieces_of_isNeatSurface hW.2.2.2.2.1 hW.2.2.1 hW.2.2.2.1).1.fintype
  have := (finite_pieces_of_isNeatSurface hVW.2.2.2.2.1 hVW.2.2.1 hVW.2.2.2.1).1.fintype
  obtain ⟨P, hP⟩ := exists_areComponents hX hX' hV V.finite_dots
  obtain ⟨Q, hQ⟩ := exists_areComponents hX' hX'' hW W.finite_dots
  obtain ⟨R, hR⟩ := exists_areComponents hX hX'' hVW (V.comp W).finite_dots
  rw [(hP.records_iff hX hX' hV).1 h, (hQ.records_iff hX' hX'' hW).1 h']
  refine (hR.records_iff hX hX'' hVW).2 ?_
  refine record_stack hp hV V.isVertical hW W.isVertical hX hX' hX'' hP hQ hR V.dots_subset_surface
    W.dots_subset_surface (fun q hq => ?_) fun q hq => ?_
  · exact (interior_solidCylinder ▸ (V.dots_subset hq).2).2.2
  · exact (interior_solidCylinder ▸ (W.dots_subset hq).2).2.1

end ComparisonTheorems.WehrliEmbedded
