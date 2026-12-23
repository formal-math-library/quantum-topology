/-
The arcs of a placed link in the two closed sides and their axes as shadows.
-/
import Canon.Lemmas.FloerAnalysis.BP.Proofs.ArcEnds
import Canon.Lemmas.FloerAnalysis.BP.Proofs.SmallPair
import Canon.Lemmas.FloerAnalysis.INV.Proofs.PieceSphere
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Axes
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.PlacedMoves
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Successor
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.SurfaceFlow

/-!
# The arcs in a closed side

The arcs of a placed link in a closed side run between the numbered points of their pieces.  A
piece off the circles of the side holds only the two ends of an axis, and the circles bound discs
off the link, so the axis is a shadow of the arc, whatever path was known to be one.  The arcs of
one side are disjoint, and the arcs of both sides cover the components which cross the surface.

## Main definitions

* `FloerAnalysis.Link.arcSet`, `FloerAnalysis.Link.IsArcSide`.

## Main results

* `FloerAnalysis.Link.IsArcSide.pairwise_disjoint`.
* `FloerAnalysis.Link.LinkPointed.IsPlacedFor.exists_lowerArcs`, `exists_upperArcs`.
* `FloerAnalysis.Link.LinkPointed.IsPlacedFor.lowerAxis_shadow`, `upperAxis_shadow`.
* `FloerAnalysis.Link.LinkPointed.IsPlacedFor.carrier_subset_arcs`.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

open Canon MOV

variable {M : Canon.ClosedOrientedManifold 3} {r k : ℕ} {L : Knot.Link (𝓡 3) M.carrier r}
  {comp : Fin k → Fin r}

/-- The arc of the component of the pair `i` over its interval of angles. -/
def arcSet (L : Knot.Link (𝓡 3) M.carrier r) (comp : Fin k → Fin r) (θ θ' : Fin k → ℝ)
    (i : Fin k) : Set M.carrier :=
  L (comp i) '' Icc (θ i) (θ' i)

/-- In the closed side `A` the link has the arcs over `[θ i, θ' i]`, from `x i` to `y i`. -/
structure IsArcSide {S : Type*} (L : Knot.Link (𝓡 3) M.carrier r) (comp : Fin k → Fin r)
    (e : S → M.carrier) (A : Set M.carrier) (x y : Fin k → S) (θ θ' : Fin k → ℝ) : Prop where
  lt : ∀ i, θ i < θ' i
  left : ∀ i, L (comp i) (θ i) = e (x i)
  right : ∀ i, L (comp i) (θ' i) = e (y i)
  mem : ∀ i, ∀ s ∈ Ioo (θ i) (θ' i), L (comp i) s ∈ interior A

namespace IsArcSide

variable {S : Type*} {e : S → M.carrier} {A : Set M.carrier} {x y : Fin k → S}
  {θ θ' : Fin k → ℝ}

/-- An arc of the side is one in the interior of the side. -/
theorem isArcIn (h : IsArcSide L comp e A x y θ θ') (he : ∀ p, e p ∉ interior A) (i : Fin k) :
    BP.IsArcIn (L.toCircle (comp i)) (interior A) (θ i) (θ' i) :=
  ⟨h.lt i, fun s hs => by rw [Knot.Link.toCircle_exp]; exact h.mem i s hs,
    by rw [Knot.Link.toCircle_exp, h.left]; exact he _,
    by rw [Knot.Link.toCircle_exp, h.right]; exact he _⟩

/-- The arc is shorter than a turn. -/
theorem length_lt (h : IsArcSide L comp e A x y θ θ') (he : ∀ p, e p ∉ interior A)
    (heinj : Injective e) (hxy : ∀ i, x i ≠ y i) (i : Fin k) : |θ' i - θ i| < 2 * Real.pi := by
  rw [abs_of_pos (sub_pos.2 (h.lt i))]
  by_contra! hle
  have hper : L (comp i) (θ i + 2 * Real.pi) = e (x i) := (L.periodic _ _).trans (h.left i)
  rcases hle.lt_or_eq with hlt | heq
  · exact he _ (hper ▸ h.mem i _ ⟨by linarith [Real.pi_pos], by linarith⟩)
  · rw [heq, add_sub_cancel, h.right] at hper
    exact hxy i (heinj hper).symm

/-- The arc is in the side. -/
theorem arcSet_subset (h : IsArcSide L comp e A x y θ θ') (heA : ∀ p, e p ∈ A) (i : Fin k) :
    arcSet L comp θ θ' i ⊆ A := by
  rintro _ ⟨s, hs, rfl⟩
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs
  exacts [h.left i ▸ heA _, h.right i ▸ heA _, interior_subset (h.mem i s hs)]

/-- The arcs of one side are disjoint. -/
theorem pairwise_disjoint (h : IsArcSide L comp e A x y θ θ') (he : ∀ p, e p ∉ interior A)
    (heinj : Injective e) (hx : Injective x) (hy : Injective y) (hxy : ∀ i j, x i ≠ y j) :
    Pairwise fun i j => Disjoint (arcSet L comp θ θ' i) (arcSet L comp θ θ' j) := by
  refine fun i j hij => disjoint_left.2 ?_
  rintro _ ⟨s, hs, rfl⟩ ⟨u, hu, he'⟩
  obtain ⟨hc, -⟩ := L.injective he'
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs <;>
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hu with rfl | rfl | hu
  · rw [h.left, h.left] at he'; exact hij (hx (heinj he')).symm
  · rw [h.left, h.right] at he'; exact hxy i j (heinj he').symm
  · exact he _ (h.left i ▸ he' ▸ h.mem j u hu)
  · rw [h.left, h.right] at he'; exact hxy j i (heinj he')
  · rw [h.right, h.right] at he'; exact hij (hy (heinj he')).symm
  · exact he _ (h.right i ▸ he' ▸ h.mem j u hu)
  · exact he _ (h.left j ▸ he'.symm ▸ h.mem i s hs)
  · exact he _ (h.right j ▸ he'.symm ▸ h.mem i s hs)
  · have hj := h.isArcIn he j
    rw [hc] at hj
    obtain ⟨m, hm, -⟩ := BP.IsArcIn.eq_turn_of_meet (L.injective_toCircle _) (h.isArcIn he i) hj
      hs hu (by rw [Knot.Link.toCircle_exp, Knot.Link.toCircle_exp, ← he', hc])
    refine hij (hx (heinj ?_))
    rw [← h.left, ← h.left, hc, hm, (L.periodic _).int_mul m]

end IsArcSide

/-- Shadows of an arc are shadows of the arcs a whole number of turns away. -/
theorem hasShadow_add_turn {S : Type*} [TopologicalSpace S] {K : Circle → M.carrier}
    {A : Set M.carrier} {e : S → M.carrier} {avoid : Set S} {θ θ' : ℝ} (m : ℤ)
    (h : BP.HasShadow K A e avoid θ θ') :
    BP.HasShadow K A e avoid (θ + m * (2 * Real.pi)) (θ' + m * (2 * Real.pi)) := by
  obtain ⟨σ, G, hσ, hG, hav, he, hc, hrest⟩ := h
  refine ⟨σ, G, hσ, hG, hav, fun s hs => ⟨(he s hs).1, (he s hs).2.trans ?_⟩,
    fun t ht => ⟨(hc t ht).1.trans (BP.IsArcIn.apply_add_turn K θ m).symm,
      (hc t ht).2.trans (BP.IsArcIn.apply_add_turn K θ' m).symm⟩, hrest⟩
  rw [show (1 - s) * (θ + m * (2 * Real.pi)) + s * (θ' + m * (2 * Real.pi)) =
    (1 - s) * θ + s * θ' + m * (2 * Real.pi) by ring, BP.IsArcIn.apply_add_turn K]

namespace LinkPointed.IsPlacedFor

variable {P : LinkPointed k} {U : Set M.carrier} {e : P.D.Surface → M.carrier}

/-- The surface is outside the interiors of both closed sides. -/
theorem notMem_interior (h : P.IsPlacedFor L comp U e) (p : P.D.Surface) :
    e p ∉ interior (closure U) ∧ e p ∉ interior Uᶜ := by
  obtain ⟨hcl, hU⟩ := h.mem_sides p
  obtain ⟨C, hC, -, hC0, hCU⟩ :=
    exists_collar_of_embedding h.isSide h.isEmbedding h.contMDiff h.injective_mfderiv h.range_eq
  have hc : Continuous fun t : ℝ => C (p, t) :=
    hC.contMDiff.continuous.comp (Continuous.prodMk_right p)
  have := h.isEmbedding.t2Space
  constructor
  · intro hm
    rw [← hC0 p] at hm
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_interior.preimage hc) 0 hm
    have hpos : C (p, ε / 2) ∈ closure U := interior_subset
      (hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith))
    obtain ⟨z, ⟨⟨q, t⟩, ht, hqt⟩, hz⟩ := mem_closure_iff.1 hpos _
      (hC.isOpenMap _ (isOpen_univ.prod isOpen_Ioi))
      ⟨(p, ε / 2), ⟨mem_univ _, (half_pos hε : (0 : ℝ) < ε / 2)⟩, rfl⟩
    exact lt_irrefl (0 : ℝ) (ht.2.trans ((hCU q t).1 (hqt ▸ hz)))
  · intro hm
    rw [← hC0 p] at hm
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_interior.preimage hc) 0 hm
    exact interior_subset (hball (show -(ε / 2) ∈ Metric.ball (0 : ℝ) ε by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hε)]; linarith))
      ((hCU p _).2 (neg_neg_of_pos (half_pos hε)))

/-- **The arcs in the lower closed side.** -/
theorem exists_lowerArcs (h : P.IsPlacedFor L comp U e) :
    ∃ θ θ' : Fin k → ℝ, IsArcSide L comp e (closure U) P.z P.w θ θ' := by
  choose θ θ' hlt hz hw hin _ using h.lower_arc
  simp only [Knot.Link.toCircle_exp] at hz hw hin
  exact ⟨θ, θ', hlt, hz, hw, fun i s hs =>
    interior_maximal subset_closure (BP.isOpen_of_isSide h.isSide) (hin i s hs)⟩

/-- A shadow of an arc from one end of an axis leads to the other, and the axis is a shadow. -/
private theorem shadow_to_axis (h : P.IsPlacedFor L comp U e) {A : Set M.carrier}
    (heA : ∀ p, e p ∈ A) {γ : Fin P.D.d → Circle → P.D.Surface}
    (hγ : INV.IsPointedFamily P.D.w γ)
    (hdisc : ∀ l, ∃ F : C(Metric.closedBall (0 : ℂ) 1, M.carrier), range F ⊆ A \ L.carrier ∧
      ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (γ l u))
    {x y : Fin k → P.D.Surface} {ξ : Fin k → ℂ → P.D.Surface}
    (hξ : IsAxes x y (⋃ l, range (γ l)) ξ) (hw : ∀ i, P.w i = x i ∨ P.w i = y i)
    (hmarks : range x ∪ range y = range P.w ∪ range P.z) (i : Fin k) {p : P.D.Surface}
    (hp : p ∈ range P.w ∪ range P.z) (hne : p ≠ x i) {θ θ' : ℝ}
    (h0 : L.toCircle (comp i) (Circle.exp θ) = e (x i))
    (h1 : L.toCircle (comp i) (Circle.exp θ') = e p)
    (hs : BP.HasShadow (L.toCircle (comp i)) (A ∩ offOthers L (comp i)) e
      (⋃ l, range (γ l)) θ θ') :
    p = y i ∧ BP.IsAvoidingHomotopic (A ∩ offOthers L (comp i)) (range (L.toCircle (comp i)))
      (fun s => e (ξ i ((2 * s - 1 : ℝ) : ℂ)))
      fun s => L.toCircle (comp i) (Circle.exp ((1 - s) * θ + s * θ')) := by
  obtain ⟨σ, hσ, hσΓ, hσ0, hσ1, hhom⟩ := hs.exists_avoidingHomotopic
  set Γ : Set P.D.Surface := ⋃ l, range (γ l)
  have e0 : σ 0 = x i := h.isEmbedding.injective (hσ0.trans h0)
  have e1 : σ 1 = p := h.isEmbedding.injective (hσ1.trans h1)
  have hD : ∀ l, ∃ m, P.D.w m = P.w l := fun l => P.range_w.le (mem_range_self l)
  choose m hm using hD
  have haxis : ∀ l, ξ l '' axisSeg ⊆ connectedComponentIn Γᶜ (P.D.w (m l)) := fun l => by
    obtain ⟨O, hO, hsub⟩ := hξ.isDisc l
    refine IsPreconnected.subset_connectedComponentIn
      ((isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn).image _
        (hO.contMDiffOn.continuousOn.mono hsub)) ?_ fun q hq hqΓ =>
          disjoint_left.1 (hξ.avoids l) hq hqΓ
    rw [hm l]
    rcases hw l with e | e <;> rw [e]
    · exact ⟨((-1 : ℝ) : ℂ), mem_image_of_mem _ (by simp), by simpa using hξ.left l⟩
    · exact ⟨((1 : ℝ) : ℂ), mem_image_of_mem _ (by simp), by simpa using hξ.right l⟩
  have hx : ∀ l, x l ∈ connectedComponentIn Γᶜ (P.D.w (m l)) := fun l =>
    haxis l ⟨((-1 : ℝ) : ℂ), mem_image_of_mem _ (by simp), by simpa using hξ.left l⟩
  have hy : ∀ l, y l ∈ connectedComponentIn Γᶜ (P.D.w (m l)) := fun l =>
    haxis l ⟨((1 : ℝ) : ℂ), mem_image_of_mem _ (by simp), by simpa using hξ.right l⟩
  -- a piece holds the marks of one pair
  have hone : ∀ {q l}, q ∈ connectedComponentIn Γᶜ (P.D.w (m i)) →
      q ∈ connectedComponentIn Γᶜ (P.D.w (m l)) → l = i := fun {q l} hq hq' => by
    refine P.w_injective ?_
    rw [← hm l, ← hm i]
    refine congrArg P.D.w ((hγ.component q (connectedComponentIn_subset _ _ hq)).unique ?_ ?_)
    · rw [← connectedComponentIn_eq hq']; exact mem_connectedComponentIn (hγ.notMem _)
    · rw [← connectedComponentIn_eq hq]; exact mem_connectedComponentIn (hγ.notMem _)
  have hmark : ∀ {q}, q ∈ range P.w ∪ range P.z → q ∈ connectedComponentIn Γᶜ (P.D.w (m i)) →
      q = x i ∨ q = y i := by
    intro q hq hqi
    rcases hmarks.ge hq with ⟨l, rfl⟩ | ⟨l, rfl⟩
    · exact Or.inl (congrArg x (hone hqi (hx l)))
    · exact Or.inr (congrArg y (hone hqi (hy l)))
  have hσmem : ∀ s ∈ Icc (0 : ℝ) 1, σ s ∈ connectedComponentIn Γᶜ (P.D.w (m i)) := fun s hs => by
    have hsub := (isPreconnected_Icc.image σ hσ).subset_connectedComponentIn
      ⟨0, left_mem_Icc.2 zero_le_one, e0⟩ (F := Γᶜ)
      (by rintro _ ⟨s, hs, rfl⟩; exact hσΓ s hs)
    rw [connectedComponentIn_eq (hx i)]
    exact hsub ⟨s, hs, rfl⟩
  have hpy : p = y i := (hmark hp (e1 ▸ hσmem 1 (right_mem_Icc.2 zero_le_one))).resolve_left hne
  refine ⟨hpy, ?_⟩
  obtain ⟨O, hO, hsub⟩ := hξ.isDisc i
  set τ : ℝ → P.D.Surface := fun s => ξ i ((2 * s - 1 : ℝ) : ℂ) with hτ
  have hτseg : ∀ s ∈ Icc (0 : ℝ) 1, ((2 * s - 1 : ℝ) : ℂ) ∈ axisSeg := fun s hs =>
    mem_image_of_mem _ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hτc : ContinuousOn τ (Icc 0 1) := hO.contMDiffOn.continuousOn.comp
    (by fun_prop) fun s hs => hsub (hτseg s hs)
  have hτ0 : τ 0 = x i := by simp [hτ, hξ.left]
  have hτ1 : τ 1 = y i := by simp [hτ]; norm_num [hξ.right]
  have hxy : x i ≠ y i := fun e => hne (hpy.trans e.symm)
  have hτend : ∀ s ∈ Ioo (0 : ℝ) 1, τ s ∉ ({x i, y i} : Set P.D.Surface) := by
    intro s hs hm'
    have hinj := hO.injOn.mono hsub
    rcases hm' with e | e
    · rw [← hτ0] at e
      have := congrArg Complex.re (hinj (hτseg s (Ioo_subset_Icc_self hs))
        (hτseg 0 (left_mem_Icc.2 zero_le_one)) e)
      simp at this
      linarith [hs.1]
    · rw [mem_singleton_iff, ← hτ1] at e
      have := congrArg Complex.re (hinj (hτseg s (Ioo_subset_Icc_self hs))
        (hτseg 1 (right_mem_Icc.2 zero_le_one)) e)
      simp at this
      linarith [hs.2]
  set K : Set P.D.Surface := range P.w ∪ range P.z
  have hσend : ∀ s ∈ Ioo (0 : ℝ) 1, σ s ∉ ({x i, y i} : Set P.D.Surface) := by
    intro s hs hm'
    refine hhom.notMem hs ?_
    rcases hm' with e | e
    · exact ⟨_, h0.trans (congrArg _ e).symm⟩
    · rw [mem_singleton_iff, ← hpy] at e
      exact ⟨_, h1.trans (congrArg _ e).symm⟩
  have hoff : ∀ {q}, e q ∈ L.carrier → q ∈ K := fun {q} hq => h.preimage_carrier.le hq
  refine (INV.isAvoidingHomotopic_of_piece (B := A \ L.carrier) (K := K) P.D.isOfType P.D.d_add_one
    hγ (m i) (hx i) (hy i) hxy h.isEmbedding.continuous
    ((finite_range _).union (finite_range _)).isClosed (fun l => disjoint_left.2 ?_)
    (fun q hq => hmark hq.1 hq.2) (fun q hq => ⟨heA q, fun hL => hq (hoff hL)⟩)
    (fun q hq => mem_inter_offOthers_iff.2 ⟨hq.1, fun hL => absurd hL hq.2⟩)
    (disjoint_left.2 fun q hq hq' => hq.2 (range_toCircle_subset_carrier _ hq'))
    (mem_inter_offOthers_iff.2 ⟨heA _, fun _ => ⟨_, h0⟩⟩)
    (mem_inter_offOthers_iff.2 ⟨heA _, fun _ => ⟨_, hpy ▸ h1⟩⟩) hdisc hτc hσ
    (fun s hs => ⟨haxis i ⟨_, hτseg s (Ioo_subset_Icc_self hs), rfl⟩, hτend s hs⟩)
    (fun s hs => ⟨hσmem s (Ioo_subset_Icc_self hs), hσend s hs⟩)
    hτ0 hτ1 e0 (e1.trans hpy)).trans hhom
  rintro _ ⟨u, rfl⟩ hu
  obtain ⟨F, hF, hFu⟩ := hdisc l
  have hbad := (hF (mem_range_self ⟨u, circle_mem_closedBall u⟩)).2
  rw [hFu _ u rfl] at hbad
  exact hbad (h.preimage_carrier.ge hu)

/-- **Lower axes are shadows.** -/
theorem lowerAxis_shadow (h : P.IsPlacedFor L comp U e) {ξ : Fin k → ℂ → P.D.Surface}
    (hξ : IsAxes P.z P.w (⋃ j, range (P.D.lower j)) ξ) {θ θ' : Fin k → ℝ}
    (ha : IsArcSide L comp e (closure U) P.z P.w θ θ') (i : Fin k) :
    BP.IsAvoidingHomotopic (closure U ∩ offOthers L (comp i)) (range (L.toCircle (comp i)))
      (fun s => e (ξ i ((2 * s - 1 : ℝ) : ℂ)))
      fun s => L.toCircle (comp i) (Circle.exp ((1 - s) * θ i + s * θ' i)) := by
  obtain ⟨φ, φ', hlt, hφz, hφw, hin, hs⟩ := h.lower_arc i
  have harc : BP.IsArcIn (L.toCircle (comp i)) (interior (closure U)) φ φ' :=
    ⟨hlt, fun s hs => interior_maximal subset_closure (BP.isOpen_of_isSide h.isSide) (hin s hs),
      hφz ▸ (h.notMem_interior _).1, hφw ▸ (h.notMem_interior _).1⟩
  obtain ⟨n, hn, hn'⟩ := BP.IsArcIn.eq_turn_of_right (L.injective_toCircle _) harc
    (ha.isArcIn (fun p => (h.notMem_interior p).1) i)
    (by rw [hφw, Knot.Link.toCircle_exp, ha.right])
  have hs' := hasShadow_add_turn n hs
  rw [← hn, ← hn'] at hs'
  exact (h.shadow_to_axis (fun p => (h.mem_sides p).1) (INV.isPointedFamily_lower P.D) h.lower_null
    hξ (fun _ => Or.inr rfl) (union_comm _ _) i (Or.inl (mem_range_self i)) (h.w_ne_z i i)
    ((Knot.Link.toCircle_exp _ _ _).trans (ha.left i))
    ((Knot.Link.toCircle_exp _ _ _).trans (ha.right i)) hs').2

/-- The upper arc at a basepoint ends where its axis does. -/
private theorem upper_arc_end (h : P.IsPlacedFor L comp U e) {π : Equiv.Perm (Fin k)}
    {η : Fin k → ℂ → P.D.Surface}
    (hη : IsAxes P.w (P.z ∘ π) (⋃ j, range (P.D.upper j)) η) (i : Fin k) :
    ∃ φ φ' : ℝ, φ < φ' ∧ L.toCircle (comp i) (Circle.exp φ) = e (P.w i) ∧
      L.toCircle (comp i) (Circle.exp φ') = e (P.z (π i)) ∧
      (∀ s ∈ Ioo φ φ', L.toCircle (comp i) (Circle.exp s) ∈ interior Uᶜ) ∧
      BP.IsAvoidingHomotopic (Uᶜ ∩ offOthers L (comp i)) (range (L.toCircle (comp i)))
        (fun s => e (η i ((2 * s - 1 : ℝ) : ℂ)))
        fun s => L.toCircle (comp i) (Circle.exp ((1 - s) * φ + s * φ')) := by
  obtain ⟨φ, φ', hlt, ⟨p, hp, hp'⟩, hw, hout, hs⟩ := h.upper_arc i
  have hne : p ≠ P.w i := fun e => by
    obtain ⟨l, rfl⟩ := hp
    exact h.w_ne_z i l e.symm
  obtain ⟨hpy, hhom⟩ := h.shadow_to_axis (fun p => (h.mem_sides p).2)
    (INV.isPointedFamily_upper P.D) h.upper_null hη (fun _ => Or.inl rfl)
    (by rw [range_comp, Equiv.range_eq_univ, image_univ]) i (Or.inr hp) hne hw hp'.symm hs
  exact ⟨φ, φ', hlt, hw, hp'.symm.trans (congrArg e hpy),
    fun s hs => interior_compl (s := U) ▸ hout s hs, hhom⟩

/-- **The arcs in the upper closed side.** -/
theorem exists_upperArcs (h : P.IsPlacedFor L comp U e) {π : Equiv.Perm (Fin k)}
    {η : Fin k → ℂ → P.D.Surface}
    (hη : IsAxes P.w (P.z ∘ π) (⋃ j, range (P.D.upper j)) η) :
    ∃ φ φ' : Fin k → ℝ, IsArcSide L comp e Uᶜ P.w (P.z ∘ π) φ φ' := by
  choose φ φ' hlt hw hz hin _ using h.upper_arc_end hη
  simp only [Knot.Link.toCircle_exp] at hw hz hin
  exact ⟨φ, φ', hlt, hw, hz, hin⟩

/-- **Upper axes are shadows.** -/
theorem upperAxis_shadow (h : P.IsPlacedFor L comp U e) {π : Equiv.Perm (Fin k)}
    {η : Fin k → ℂ → P.D.Surface}
    (hη : IsAxes P.w (P.z ∘ π) (⋃ j, range (P.D.upper j)) η) {φ φ' : Fin k → ℝ}
    (ha : IsArcSide L comp e Uᶜ P.w (P.z ∘ π) φ φ') (i : Fin k) :
    BP.IsAvoidingHomotopic (Uᶜ ∩ offOthers L (comp i)) (range (L.toCircle (comp i)))
      (fun s => e (η i ((2 * s - 1 : ℝ) : ℂ)))
      fun s => L.toCircle (comp i) (Circle.exp ((1 - s) * φ i + s * φ' i)) := by
  obtain ⟨ψ, ψ', hlt, hw, hz, hin, hhom⟩ := h.upper_arc_end hη i
  have harc : BP.IsArcIn (L.toCircle (comp i)) (interior Uᶜ) ψ ψ' :=
    ⟨hlt, hin, hw ▸ (h.notMem_interior _).2, hz ▸ (h.notMem_interior _).2⟩
  obtain ⟨n, hn, hn'⟩ := BP.IsArcIn.eq_turn_of_left (L.injective_toCircle _) harc
    (ha.isArcIn (fun p => (h.notMem_interior p).2) i)
    (by rw [hw, Knot.Link.toCircle_exp, ha.left])
  refine hhom.congr (fun _ _ => rfl) fun s _ => ?_
  rw [hn, hn', show (1 - s) * (ψ + n * (2 * Real.pi)) + s * (ψ' + n * (2 * Real.pi)) =
    (1 - s) * ψ + s * ψ' + n * (2 * Real.pi) by ring,
    BP.IsArcIn.apply_add_turn (L.toCircle (comp i))]

/-- **The arcs cover the link** when every component crosses the surface. -/
theorem carrier_subset_arcs (h : P.IsPlacedFor L comp U e) (hcomp : Surjective comp)
    {π : Equiv.Perm (Fin k)} {θ θ' φ φ' : Fin k → ℝ}
    (hl : IsArcSide L comp e (closure U) P.z P.w θ θ')
    (hu : IsArcSide L comp e Uᶜ P.w (P.z ∘ π) φ φ') :
    L.carrier ⊆ (⋃ i, arcSet L comp θ θ' i) ∪ ⋃ i, arcSet L comp φ φ' i := by
  intro q hq
  obtain ⟨c, t, rfl⟩ := mem_iUnion.1 hq
  set Z : Set ℝ := L c ⁻¹' frontier U ∩ Iic t
  have hZc : IsClosed Z :=
    (isClosed_frontier.preimage (L.contMDiff c).continuous).inter isClosed_Iic
  obtain ⟨i₀, rfl⟩ := hcomp c
  have hne : Z.Nonempty := by
    refine ⟨toIocMod Real.two_pi_pos (t - 2 * Real.pi) (θ i₀), ?_, ?_⟩
    · show L (comp i₀) _ ∈ frontier U
      rw [toIocMod, zsmul_eq_mul, (L.periodic _).sub_int_mul_eq, hl.left]
      exact h.range_eq.le (mem_range_self _)
    · have := (toIocMod_mem_Ioc Real.two_pi_pos (t - 2 * Real.pi) (θ i₀)).2
      show _ ≤ t
      linarith
  set c := comp i₀
  set s₀ := sSup Z
  have hs₀ : s₀ ∈ Z := hZc.csSup_mem hne ⟨t, fun s hs => hs.2⟩
  have key : ∀ {A : Set M.carrier} {x y : Fin k → P.D.Surface} {α β : Fin k → ℝ},
      IsArcSide L comp e A x y α β → ∀ l, L c s₀ = e (x l) → comp l = c →
        L c t ∈ arcSet L comp α β l := by
    intro A x y α β ha l hx hc
    rw [← ha.left l, hc] at hx
    obtain ⟨-, n, hn⟩ := L.injective hx
    refine ⟨t - n * (2 * Real.pi), ⟨by linarith [hs₀.2.out], ?_⟩,
      by rw [hc]; exact (L.periodic c).sub_int_mul_eq n⟩
    by_contra! hlt
    have hmem : β l + n * (2 * Real.pi) ∈ Z := by
      refine ⟨?_, show _ ≤ t by linarith⟩
      show L c _ ∈ frontier U
      rw [(L.periodic c).int_mul n _, ← hc, ha.right]
      exact h.range_eq.le (mem_range_self _)
    have := le_csSup ⟨t, fun s hs => hs.2⟩ hmem
    linarith [ha.lt l, show sSup Z = s₀ from rfl]
  obtain ⟨p, hp, hpe⟩ := h.inter_eq.le ⟨mem_iUnion.2 ⟨c, mem_range_self s₀⟩, hs₀.1⟩
  rcases hp with ⟨l, rfl⟩ | ⟨l, rfl⟩
  · obtain ⟨a, ha, -⟩ := h.crossesOut l
    rw [Knot.Link.toCircle_exp] at ha
    exact Or.inr (mem_iUnion.2 ⟨l, key hu l hpe.symm (L.injective (ha.trans hpe)).1⟩)
  · exact Or.inl (mem_iUnion.2 ⟨l, key hl l hpe.symm
      (h.comp_eq_of_apply_eq ((Knot.Link.toCircle_exp L c s₀).trans hpe.symm))⟩)

end LinkPointed.IsPlacedFor

end FloerAnalysis.Link

end
