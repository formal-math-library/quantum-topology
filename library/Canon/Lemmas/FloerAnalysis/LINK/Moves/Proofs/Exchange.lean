/-
Families which bound discs in a closed side replace those of a placed numbered diagram.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.FamilyExchange
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.PlacedMoves
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.NullFamilies
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.OtherSide

/-!
# Exchange of families of a placed diagram

In a diagram placed for a link a family of one side is exchanged for any pointed family that
bounds discs in that closed side, when axes join each further point to its basepoint off both
families.  The families are joined by steps off the basepoints, and along the axes these steps
are kept off the further points.  Nothing moves in the manifold, so the new diagram is placed by
the same map.

This is bookkeeping of the proof that diagrams of a link are joined.

## Main results

* `FloerAnalysis.Link.LinkPointed.IsPlacedFor.withFamilies_of_chains`: placement along steps.
* `FloerAnalysis.Link.LinkPointed.IsPlacedFor.exists_exchange_lower`, `exists_exchange_upper`:
  one family is exchanged, up to isotopy.
* `FloerAnalysis.Link.LinkPointed.IsPlacedFor.exists_exchange_both`: both families are exchanged.
-/

open Set Function Relation Topology Canon
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

open MOV
open INV (IsPointedFamily IsFamilyStepOff)
open HeegaardFloer.CurveFamily (Crosses)

variable {M : Canon.ClosedOrientedManifold 3} {r k : ℕ} {P : LinkPointed k}
  {L : Knot.Link (𝓡 3) M.carrier r} {comp : Fin k → Fin r} {U : Set M.carrier}
  {e : P.D.Surface → M.carrier}

section Axes

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {x y : Fin k → S} {B : Set S}
  {ξ : Fin k → ℂ → S}

/-- The axes are compact and connected. -/
theorem IsAxes.isCompact_and_isPreconnected (h : IsAxes x y B ξ) (i : Fin k) :
    IsCompact (ξ i '' axisSeg) ∧ IsPreconnected (ξ i '' axisSeg) := by
  obtain ⟨O, hO, hsub⟩ := h.isDisc i
  have hc : ContinuousOn (ξ i) axisSeg := hO.contMDiffOn.continuousOn.mono hsub
  exact ⟨(isCompact_Icc.image Complex.continuous_ofReal).image_of_continuousOn hc,
    (isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn).image _ hc⟩

/-- The ends of the axis `i` are on it. -/
theorem IsAxes.ends_mem (h : IsAxes x y B ξ) (i : Fin k) :
    x i ∈ ξ i '' axisSeg ∧ y i ∈ ξ i '' axisSeg :=
  ⟨⟨-1, ⟨-1, ⟨le_rfl, by norm_num⟩, by simp⟩, h.left i⟩,
    ⟨1, ⟨1, ⟨by norm_num, le_rfl⟩, by simp⟩, h.right i⟩⟩

/-- An axis meets no end of another one. -/
theorem IsAxes.inter_ends (h : IsAxes x y B ξ) (i : Fin k) :
    ξ i '' axisSeg ∩ (range x ∪ range y) ⊆ {x i, y i} := by
  rintro p ⟨hp, ⟨j, rfl⟩ | ⟨j, rfl⟩⟩ <;> rcases eq_or_ne i j with rfl | hij
  · exact Or.inl rfl
  · exact absurd (h.ends_mem j).1 (disjoint_left.1 (h.disjoint hij) hp)
  · exact Or.inr rfl
  · exact absurd (h.ends_mem j).2 (disjoint_left.1 (h.disjoint hij) hp)

/-- The starts of the axes are not among their ends. -/
theorem IsAxes.disjoint_ends (h : IsAxes x y B ξ) : Disjoint (range x) (range y) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
  rcases eq_or_ne i j with rfl | hij
  · obtain ⟨O, hO, hsub⟩ := h.isDisc i
    have h1 : (1 : ℂ) ∈ O := hsub ⟨1, ⟨by norm_num, le_rfl⟩, by simp⟩
    have h2 : (-1 : ℂ) ∈ O := hsub ⟨-1, ⟨le_rfl, by norm_num⟩, by simp⟩
    have := hO.injOn h2 h1 ((h.left i).trans (hj.symm.trans (h.right i).symm))
    norm_num at this
  · exact disjoint_left.1 (h.disjoint hij) (h.ends_mem i).1 (hj ▸ (h.ends_mem j).2)

end Axes

/-- Steps off the points of the link keep the discs off the link and the shadows off the other
components. -/
private theorem discs_and_shadows_of_steps {D : PointedDiagram} {e : D.Surface → M.carrier}
    {Z : Set D.Surface} {A : Set M.carrier} (he : IsEmbedding e) (hA : ∀ y, e y ∈ A)
    (hmarks : e ⁻¹' L.carrier = range D.w ∪ Z) {n : ℕ}
    {γ γ' : Fin n → Circle → D.Surface}
    (h : ReflTransGen (IsFamilyStepOff D.w Z) γ γ')
    (hd : ∀ i, BoundsDiscIn (A \ L.carrier) (e ∘ γ i)) :
    (∀ i, BoundsDiscIn (A \ L.carrier) (e ∘ γ' i)) ∧
      ∀ c θ θ', BP.HasShadow (L.toCircle c) (A ∩ offOthers L c) e (⋃ i, range (γ i)) θ θ' →
        BP.HasShadow (L.toCircle c) (A ∩ offOthers L c) e (⋃ i, range (γ' i)) θ θ' := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real D.Surface
  induction h with
  | refl => exact ⟨hd, fun _ _ _ hs => hs⟩
  | @tail b c' _ hs ih =>
    obtain ⟨ihd, ihs⟩ := ih
    have hb := fun i => (hs.1.isSmoothEmbedding i).isEmbedding
    have hc := fun i => (hs.2.1.isSmoothEmbedding i).isEmbedding.continuous
    rcases hs.2.2 with hi | hi <;> rw [← hmarks] at hi
    · obtain ⟨hd', hsh⟩ :=
        BP.discs_and_shadows_of_isotopy isClosed_carrier he hA hb hc hi ihd
      exact ⟨hd', fun c θ θ' h0 => hsh (range_toCircle_subset_carrier c)
        (fun _ => mem_inter_offOthers_iff) θ θ' (ihs c θ θ' h0)⟩
    · obtain ⟨hd', hsh⟩ :=
        BP.discs_and_shadows_of_handleslide isClosed_carrier he hA hb hc hi ihd
      exact ⟨hd', fun c θ θ' h0 => hsh (range_toCircle_subset_carrier c)
        (fun _ => mem_inter_offOthers_iff) θ θ' (ihs c θ θ' h0)⟩

namespace LinkPointed.IsPlacedFor

/-- **Placement along steps.**  Families to which steps off all numbered points lead make a
diagram placed by the same map. -/
theorem withFamilies_of_chains (h : P.IsPlacedFor L comp U e)
    {a b : Fin P.D.d → Circle → P.D.Surface}
    (hla : ReflTransGen (IsFamilyStepOff P.D.w (range P.z)) P.D.lower a)
    (hub : ReflTransGen (IsFamilyStepOff P.D.w (range P.z)) P.D.upper b)
    (ha : IsPointedFamily P.D.w a) (hb : IsPointedFamily P.D.w b) (hx : Crosses a b) :
    (P.withFamilies ha hb hx).IsPlacedFor L comp U e := by
  have hmarks : e ⁻¹' L.carrier = range P.D.w ∪ range P.z := by
    rw [h.preimage_carrier, P.range_w]
  obtain ⟨hld, hls⟩ := discs_and_shadows_of_steps h.isEmbedding (fun y => (h.mem_sides y).1)
    hmarks hla h.lower_null
  obtain ⟨hud, hus⟩ := discs_and_shadows_of_steps h.isEmbedding (fun y => (h.mem_sides y).2)
    hmarks hub h.upper_null
  exact h.change (Q := P.withFamilies ha hb hx)
    (realDiffeomorph (Diffeomorph.refl 𝓘(ℂ) P.D.Surface ∞))
    (BP.isOrientationPreservingOn_biholomorphism _) (fun _ => ⟨rfl, rfl⟩) hld hud hls hus

/-- The further points miss the circles and the basepoints when axes join them to these. -/
theorem isFurtherPoints (h : P.IsPlacedFor L comp U e) {B : Set P.D.Surface}
    {ξ : Fin k → ℂ → P.D.Surface} (hξ : IsAxes P.z P.w B ξ) :
    BP.IsFurtherPoints P.D (range P.z) := by
  have hs : e '' range P.z ⊆ L.carrier := fun p hp =>
    (h.inter_eq.ge (image_mono subset_union_right hp)).1
  exact ⟨finite_range _, disjoint_union_right.2 ⟨disjoint_union_right.2
    ⟨disjoint_iUnion_right.2 fun i => (disjoint_of_null (h.lower_null i) hs).symm,
      disjoint_iUnion_right.2 fun i => (disjoint_of_null (h.upper_null i) hs).symm⟩,
    P.range_w ▸ hξ.disjoint_ends⟩⟩

/-- A pointed family null in the closed side is exchangeable for the lower one. -/
theorem isExchangeable_lower (h : P.IsPlacedFor L comp U e)
    {a : Fin P.D.d → Circle → P.D.Surface} (ha : IsPointedFamily P.D.w a)
    (hnull : ∀ j, BoundsDiscIn (closure U) (e ∘ a j)) {ξ : Fin k → ℂ → P.D.Surface}
    (hξ : IsAxes P.z P.w ((⋃ j, range (P.D.lower j)) ∪ ⋃ j, range (a j)) ξ) :
    P.IsExchangeable P.D.lower a where
  joined := familySteps_of_boundsDiscIn h.isSide P.D.isOfType h.contMDiff h.isEmbedding.injective
    h.injective_mfderiv h.range_eq P.D.d_add_one P.D.w_injective (INV.isPointedFamily_lower P.D) ha
    (fun i => let ⟨F, hF, hu⟩ := h.lower_null i; ⟨F, hF.trans sdiff_subset, hu⟩) hnull
  left := INV.isPointedFamily_lower P.D
  connected i := ⟨i, ξ i '' axisSeg, (hξ.isCompact_and_isPreconnected i).2, (hξ.ends_mem i).1,
    (hξ.ends_mem i).2, hξ.avoids i, by
      rw [union_comm (range P.w)]
      exact hξ.inter_ends i⟩

/-- A pointed family null in the other closed side is exchangeable for the upper one. -/
theorem isExchangeable_upper (h : P.IsPlacedFor L comp U e)
    {b : Fin P.D.d → Circle → P.D.Surface} (hb : IsPointedFamily P.D.w b)
    (hnull : ∀ j, BoundsDiscIn Uᶜ (e ∘ b j)) {π : Equiv.Perm (Fin k)}
    {η : Fin k → ℂ → P.D.Surface}
    (hη : IsAxes P.w (P.z ∘ π) ((⋃ j, range (P.D.upper j)) ∪ ⋃ j, range (b j)) η) :
    P.IsExchangeable P.D.upper b where
  joined := by
    obtain ⟨hside, hcl, hfr⟩ := h.isSide.reverse
    exact familySteps_of_boundsDiscIn (M := M.reverse) hside P.D.isOfType h.contMDiff
      h.isEmbedding.injective h.injective_mfderiv (h.range_eq.trans hfr.symm) P.D.d_add_one
      P.D.w_injective (INV.isPointedFamily_upper P.D) hb
      (fun i => let ⟨F, hF, hu⟩ := h.upper_null i
        ⟨F, (hF.trans sdiff_subset).trans hcl.superset, hu⟩)
      fun i => let ⟨F, hF, hu⟩ := hnull i; ⟨F, hF.trans hcl.superset, hu⟩
  left := INV.isPointedFamily_upper P.D
  connected i := ⟨π.symm i, η (π.symm i) '' axisSeg,
    (hη.isCompact_and_isPreconnected _).2, by simpa using (hη.ends_mem (π.symm i)).2,
    (hη.ends_mem _).1, hη.avoids _, by
      have := hη.inter_ends (π.symm i)
      rw [π.surjective.range_comp] at this
      simpa [pair_comm] using this⟩

/-- A translate of a family crosses another family and keeps off the axes. -/
private theorem exists_translate {x y : Fin k → P.D.Surface}
    {a c : Fin P.D.d → Circle → P.D.Surface} (ha : IsPointedFamily P.D.w a)
    (hc : IsPointedFamily P.D.w c) (hz : ∀ i, P.z i ∉ ⋃ j, range (a j)) {B : Set P.D.Surface}
    {ξ : Fin k → ℂ → P.D.Surface} (hξ : IsAxes x y (B ∪ ⋃ j, range (a j)) ξ)
    {A : Set P.D.Surface} (hA : IsClosed A) (hAa : Disjoint A (⋃ j, range (a j))) :
    ∃ a' : Fin P.D.d → Circle → P.D.Surface, IsPointedFamily P.D.w a' ∧ Crosses a' c ∧
      IsSmoothCircleIsotopy (range P.D.w ∪ range P.z ∪ A) a a' ∧
      IsAxes x y (⋃ j, range (a' j)) ξ ∧
      IsFamilyStepOff P.D.w (range P.z) a a' := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real P.D.Surface
  set K : Set P.D.Surface := range P.D.w ∪ range P.z ∪ A ∪ ⋃ i, ξ i '' axisSeg
  have hK : IsClosed K := (((finite_range P.D.w).union (finite_range P.z)).isClosed.union hA).union
    (isClosed_iUnion_of_finite fun i => (hξ.isCompact_and_isPreconnected i).1.isClosed)
  have haK : ∀ j, Disjoint (range (a j)) K := fun j => by
    have hj : range (a j) ⊆ ⋃ j, range (a j) := subset_iUnion (fun j => range (a j)) j
    refine disjoint_union_right.2 ⟨disjoint_union_right.2 ⟨disjoint_union_right.2
      ⟨disjoint_left.2 fun p hp ⟨n, hn⟩ => ha.notMem n (hn ▸ hj hp),
        disjoint_left.2 fun p hp ⟨n, hn⟩ => hz n (hn ▸ hj hp)⟩, hAa.symm.mono_left hj⟩,
      disjoint_iUnion_right.2 fun i => ((hξ.avoids i).mono_right
        (hj.trans subset_union_right)).symm⟩
  obtain ⟨a', E, hemb, -, haK', hiso, hx, -, -, hfix, hr⟩ := MOV.exists_transverse_translate
    ha.isSmoothEmbedding ha.disjoint hK haK (b := c) fun j => (hc.isSmoothEmbedding j).contMDiff
  have ha' : IsPointedFamily P.D.w a' := BP.isPointedFamily_image ha (E 1)
    (fun m => hfix 1 _ (Or.inl (Or.inl (Or.inl ⟨m, rfl⟩)))) hemb fun j => (hr j).symm
  exact ⟨a', ha', hx, Isotopy.isSmoothCircleIsotopy_mono hiso subset_union_left,
    { hξ with avoids := fun i => disjoint_iUnion_right.2 fun j =>
        ((haK' j).mono_right ((subset_iUnion (fun i => ξ i '' axisSeg) i).trans
          subset_union_right)).symm },
    ha, ha', Or.inl (Isotopy.isSmoothCircleIsotopy_mono hiso
      (subset_union_left.trans subset_union_left))⟩

/-- A chain of moves leads along. -/
private theorem leadsTo_of_moves {Q : LinkPointed k} (h : ReflTransGen IsSurfaceMove P Q) :
    LeadsTo (⟨k, P, comp⟩ : OnComponents r) ⟨k, Q, comp⟩ :=
  ReflTransGen.lift (fun R : LinkPointed k => (⟨k, R, comp⟩ : OnComponents r))
    (fun _ _ hm => .move hm.isMove) _ _ h

/-- **Exchange of the lower family.**  A pointed family null in the closed side, with axes off it
and the old lower family, replaces the lower family after an isotopy off any given closed set
which it misses, by steps after which the diagram is placed by the same map. -/
theorem exists_exchange_lower (h : P.IsPlacedFor L comp U e)
    {a : Fin P.D.d → Circle → P.D.Surface} (ha : IsPointedFamily P.D.w a)
    (hz : ∀ i, P.z i ∉ ⋃ j, range (a j))
    (hnull : ∀ j, ∃ F : C(Metric.closedBall (0 : ℂ) 1, M.carrier), range F ⊆ closure U ∧
      ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (a j u))
    {ξ : Fin k → ℂ → P.D.Surface}
    (hξ : IsAxes P.z P.w ((⋃ j, range (P.D.lower j)) ∪ ⋃ j, range (a j)) ξ)
    {A : Set P.D.Surface} (hA : IsClosed A) (hAa : Disjoint A (⋃ j, range (a j))) :
    ∃ (a' : Fin P.D.d → Circle → P.D.Surface) (ha' : IsPointedFamily P.D.w a')
      (hx : Crosses a' P.D.upper),
      IsSmoothCircleIsotopy (range P.D.w ∪ range P.z ∪ A) a a' ∧
      IsAxes P.z P.w (⋃ j, range (a' j)) ξ ∧
      LeadsTo ⟨k, P, comp⟩ ⟨k, P.withFamilies ha' (INV.isPointedFamily_upper P.D) hx, comp⟩ ∧
      (P.withFamilies ha' (INV.isPointedFamily_upper P.D) hx).IsPlacedFor L comp U e := by
  obtain ⟨a', ha', hx, hiso, hξ', hstep⟩ :=
    exists_translate ha (INV.isPointedFamily_upper P.D) hz hξ hA hAa
  have hZ := h.isFurtherPoints hξ
  have hchain := ((h.isExchangeable_lower ha hnull hξ).exists_chain
    (hZ.disjoint.mono_right subset_union_right)).tail hstep
  exact ⟨a', ha', hx, hiso, hξ', leadsTo_of_moves (P.exists_moves_withFamilies hZ hchain .refl
    ha' (INV.isPointedFamily_upper P.D) hx), h.withFamilies_of_chains hchain .refl _ _ _⟩

/-- **Exchange of the upper family.**  A pointed family null in the other closed side, with axes
off it and the old upper family, replaces the upper family after an isotopy off any given closed
set which it misses, by steps after which the diagram is placed by the same map. -/
theorem exists_exchange_upper (h : P.IsPlacedFor L comp U e)
    {b : Fin P.D.d → Circle → P.D.Surface} (hb : IsPointedFamily P.D.w b)
    (hz : ∀ i, P.z i ∉ ⋃ j, range (b j))
    (hnull : ∀ j, ∃ F : C(Metric.closedBall (0 : ℂ) 1, M.carrier), range F ⊆ Uᶜ ∧
      ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (b j u))
    {π : Equiv.Perm (Fin k)} {η : Fin k → ℂ → P.D.Surface}
    (hη : IsAxes P.w (P.z ∘ π) ((⋃ j, range (P.D.upper j)) ∪ ⋃ j, range (b j)) η)
    {A : Set P.D.Surface} (hA : IsClosed A) (hAb : Disjoint A (⋃ j, range (b j))) :
    ∃ (b' : Fin P.D.d → Circle → P.D.Surface) (hb' : IsPointedFamily P.D.w b')
      (hx : Crosses P.D.lower b'),
      IsSmoothCircleIsotopy (range P.D.w ∪ range P.z ∪ A) b b' ∧
      IsAxes P.w (P.z ∘ π) (⋃ j, range (b' j)) η ∧
      LeadsTo ⟨k, P, comp⟩ ⟨k, P.withFamilies (INV.isPointedFamily_lower P.D) hb' hx, comp⟩ ∧
      (P.withFamilies (INV.isPointedFamily_lower P.D) hb' hx).IsPlacedFor L comp U e := by
  obtain ⟨b', hb', hxs, hiso, hη', hstep⟩ :=
    exists_translate hb (INV.isPointedFamily_lower P.D) hz hη hA hAb
  have hx : Crosses P.D.lower b' := fun i j s t hst => by
    have h0 := hxs j i t s hst.symm
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h0 ⊢
    intro h1
    exact h0 (by linarith)
  have hs : e '' range P.z ⊆ L.carrier := fun p hp =>
    (h.inter_eq.ge (image_mono subset_union_right hp)).1
  have hZ : BP.IsFurtherPoints P.D (range P.z) := ⟨finite_range _, disjoint_union_right.2
    ⟨disjoint_union_right.2
      ⟨disjoint_iUnion_right.2 fun i => (disjoint_of_null (h.lower_null i) hs).symm,
        disjoint_iUnion_right.2 fun i => (disjoint_of_null (h.upper_null i) hs).symm⟩,
      by simpa [π.surjective.range_comp, P.range_w, disjoint_comm] using hη.disjoint_ends⟩⟩
  have hchain := ((h.isExchangeable_upper hb hnull hη).exists_chain
    (hZ.disjoint.mono_right subset_union_right)).tail hstep
  exact ⟨b', hb', hx, hiso, hη', leadsTo_of_moves (P.exists_moves_withFamilies hZ .refl hchain
    (INV.isPointedFamily_lower P.D) hb' hx), h.withFamilies_of_chains .refl hchain _ _ _⟩

/-- **Exchange of both families.**  Crossing pointed families null in the two closed sides, with
axes off them and the old families, replace both families by steps after which the diagram is
placed by the same map. -/
theorem exists_exchange_both (h : P.IsPlacedFor L comp U e)
    {a b : Fin P.D.d → Circle → P.D.Surface} (ha : INV.IsPointedFamily P.D.w a)
    (hb : INV.IsPointedFamily P.D.w b) (hx : HeegaardFloer.CurveFamily.Crosses a b)
    (hanull : ∀ j, ∃ F : C(Metric.closedBall (0 : ℂ) 1, M.carrier), range F ⊆ closure U ∧
      ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (a j u))
    (hbnull : ∀ j, ∃ F : C(Metric.closedBall (0 : ℂ) 1, M.carrier), range F ⊆ Uᶜ ∧
      ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (b j u))
    {π : Equiv.Perm (Fin k)} {ξ η : Fin k → ℂ → P.D.Surface}
    (hξ : IsAxes P.z P.w ((⋃ j, range (P.D.lower j)) ∪ ⋃ j, range (a j)) ξ)
    (hη : IsAxes P.w (P.z ∘ π) ((⋃ j, range (P.D.upper j)) ∪ ⋃ j, range (b j)) η) :
    LeadsTo ⟨k, P, comp⟩ ⟨k, P.withFamilies ha hb hx, comp⟩ ∧
      (P.withFamilies ha hb hx).IsPlacedFor L comp U e := by
  have hZ := h.isFurtherPoints hξ
  have hzw : Disjoint (range P.z) (range P.D.w) := hZ.disjoint.mono_right subset_union_right
  have hla := (h.isExchangeable_lower ha hanull hξ).exists_chain hzw
  have hub := (h.isExchangeable_upper hb hbnull hη).exists_chain hzw
  exact ⟨leadsTo_of_moves (P.exists_moves_withFamilies hZ hla hub ha hb hx),
    h.withFamilies_of_chains hla hub _ _ _⟩

end LinkPointed.IsPlacedFor

end FloerAnalysis.Link

end
