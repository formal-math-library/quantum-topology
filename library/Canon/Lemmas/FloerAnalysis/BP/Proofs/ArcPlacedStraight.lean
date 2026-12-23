/-
Arc placed diagrams of a knot straightened at its crossings with the surface.
-/
import Canon.Bridge.Proofs.Heegaard.NodeSides
import Canon.Bridge.Proofs.Heegaard.SmoothSides
import Canon.Lemmas.FloerAnalysis.BP.AvoidingHomotopy
import Canon.Lemmas.FloerAnalysis.BP.Proofs.ArcPlaced
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.PlacedMove
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.StraightEnds

/-!
# Straightened knots

Every side is the low side of a node.  An end move makes the knot a line of its collar at every
crossing, and carries the discs and shadows of an arc placed diagram to ones for the moved knot
on the same side.  An arc placed diagram is carried by a diffeomorphism which preserves the
orientation to one for the image knot, so whatever is arc placed for the moved knot gives back
an arc placed diagram for the knot itself.

## Main results

* `FloerAnalysis.BP.exists_node_lowSide_eq`: sides are low sides of nodes.
* `FloerAnalysis.BP.IsArcPlaced.map`: images under diffeomorphisms.
* `FloerAnalysis.BP.IsArcPlaced.exists_straightened`: straight crossings.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace FloerAnalysis.BP

open Canon MOV

variable {M : ClosedOrientedManifold 3}

/-- A side is the low side of a node. -/
theorem exists_node_lowSide_eq {U : Set M.carrier} (hU : IsSide U) :
    ∃ N : SplittingNode M, N.middle.lowSide = U := by
  obtain ⟨N, hN⟩ := hU
  induction hN with
  | refl => exact ⟨N, rfl⟩
  | @tail A B _ hAB ih =>
    obtain ⟨ψ, Y, -, hψ, rfl⟩ := hAB
    obtain ⟨N', rfl⟩ := ih
    obtain ⟨N'', -, hlow⟩ :=
      N'.exists_image (hψ.timeDiffeo 1) (Or.inl (preservesOrientation_time hψ))
    exact ⟨N'', hlow⟩

/-- An avoiding homotopy is carried to the image of a set by a homeomorphism which fixes the
first path. -/
theorem IsAvoidingHomotopic.map_homeomorph {A R : Set M.carrier} {γ γ' : ℝ → M.carrier}
    (h : IsAvoidingHomotopic A R γ γ') (T : M.carrier ≃ₜ M.carrier) (hA : MapsTo T A A)
    (hfix : ∀ s ∈ Icc (0 : ℝ) 1, T (γ s) = γ s) :
    IsAvoidingHomotopic A (T '' R) γ (T ∘ γ') :=
  (h.map T.continuous.continuousOn hA fun _ _ hx hm => hx (T.injective.mem_set_image.1 hm)).congr
    (fun s hs => (hfix s hs).symm) fun _ _ => rfl

namespace IsArcPlaced

variable {D : PointedDiagram} {z : Set D.Surface} {K : Circle → M.carrier} {U : Set M.carrier}
  {e : D.Surface → M.carrier}

/-- A diffeomorphism which preserves the orientation carries an arc placed diagram to one for
the image knot at the image side. -/
theorem map [ConnectedSpace M.carrier] (h : IsArcPlaced D z K U e)
    (F : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier)
    (hpres : IsOrientationPreserving M.orientation M.orientation F) :
    IsArcPlaced D z (F ∘ K) (F '' U) (F ∘ e) := by
  have hcl : closure (F '' U) = F '' closure U := (F.toHomeomorph.image_closure U).symm
  have hF : Injective (F : M.carrier → M.carrier) := F.injective
  have hco : (F '' U)ᶜ = F '' Uᶜ := (image_compl_eq (f := F) F.bijective).symm
  have hshadow : ∀ {A : Set M.carrier} {avoid : Set D.Surface} {θ θ' : ℝ},
      HasShadow K A e avoid θ θ' → HasShadow (F ∘ K) (F '' A) (F ∘ e) avoid θ θ' := by
    rintro A avoid θ θ' ⟨σ, G, hσ, hG, hav, he, hc, hGA, hoff⟩
    refine ⟨σ, F ∘ G, hσ, F.continuous.comp_continuousOn hG, hav,
      fun s hs => ⟨congrArg F (he s hs).1, congrArg F (he s hs).2⟩,
      fun t ht => ⟨congrArg F (hc t ht).1, congrArg F (hc t ht).2⟩,
      fun p hp => mem_image_of_mem F (hGA p hp), fun s hs t ht hm => hoff s hs t ht ?_⟩
    rw [range_comp] at hm
    exact F.injective.mem_set_image.1 hm
  obtain ⟨N, hN⟩ := exists_node_lowSide_eq h.isSide
  obtain ⟨N', -, hN'⟩ := N.exists_image F (Or.inl hpres)
  refine { toIsPlaced := range_comp F K ▸ h.toIsPlaced.map F hpres
           isSide := ⟨N', hN ▸ hN' ▸ Relation.ReflTransGen.refl⟩
           crossesOut := fun i => ?_
           crossesIn := fun x hx => ?_
           inter_eq := ?_
           lower_arc := fun i => ?_
           upper_arc := fun i => ?_ }
  · obtain ⟨θ, hθ, hev⟩ := h.crossesOut i
    refine ⟨θ, congrArg F hθ, hev.mono fun u hu => ⟨?_, mem_image_of_mem F hu.2⟩⟩
    rw [hcl, Function.comp_apply, hF.mem_set_image]
    exact hu.1
  · obtain ⟨θ, hθ, hev⟩ := h.crossesIn x hx
    refine ⟨θ, congrArg F hθ, hev.mono fun u hu => ⟨mem_image_of_mem F hu.1, ?_⟩⟩
    rw [hcl, Function.comp_apply, hF.mem_set_image]
    exact hu.2
  · rw [range_comp, show frontier (F '' U) = F '' frontier U from
      (F.toHomeomorph.image_frontier U).symm, ← image_inter hF, h.inter_eq, image_comp]
  · obtain ⟨θ, θ', hlt, hz, hw, hin, hs⟩ := h.lower_arc i
    refine ⟨θ, θ', hlt, ?_, congrArg F hw, fun s hs' => mem_image_of_mem F (hin s hs'),
      hcl ▸ hshadow hs⟩
    rw [image_comp]
    exact mem_image_of_mem F hz
  · obtain ⟨θ, θ', hlt, hz, hw, hin, hs⟩ := h.upper_arc i
    refine ⟨θ, θ', hlt, ?_, congrArg F hw, fun s hs' => ?_, hco ▸ hshadow hs⟩
    · rw [image_comp]
      exact mem_image_of_mem F hz
    · rw [hcl, Function.comp_apply, hF.mem_set_image]
      exact hin s hs'

/-- **Straight crossings.**  The knot of an arc placed diagram moves to one which is a line of
the collar at every crossing, for which the diagram is arc placed at the same side. -/
theorem exists_straightened [ConnectedSpace M.carrier] {L : Knot.Link (𝓡 3) M.carrier 1}
    (h : IsArcPlaced D z (L.toCircle 0) U e) (hz : z.Finite) :
    ∃ (N : SplittingNode M) (Φ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier) (T : M.carrier ≃ₜ M.carrier)
      (L' : Knot.Link (𝓡 3) M.carrier 1),
      N.middle.lowSide = U ∧ IsEndMove (closure U) Uᶜ univ (L 0) Φ T ∧
      L'.toCircle 0 = Φ ∘ L.toCircle 0 ∧ (∀ t, L' 0 t = Φ (L 0 t)) ∧
      range (L'.toCircle 0) = T '' range (L.toCircle 0) ∧ (∀ x, T (e x) = e x) ∧
      IsArcPlaced D z (L'.toCircle 0) U e ∧
      (∀ p, N.middle.collar (p, 0) ∈ range (L' 0) →
        IsStraightAt N.middle.collar (range (L' 0)) p) ∧
      ∀ (D' : PointedDiagram) (z' : Set D'.Surface) (U' : Set M.carrier)
        (e' : D'.Surface → M.carrier), IsArcPlaced D' z' (L'.toCircle 0) U' e' →
          ∃ U'' e'', IsArcPlaced D' z' (L.toCircle 0) U'' e'' := by
  obtain ⟨N, rfl⟩ := exists_node_lowSide_eq h.isSide
  set m := N.middle
  set K := L.toCircle 0 with hKdef
  have hcl := Bridge.isSideBicollar_closure_lowSide m
  have h₂ : ∀ q t, m.collar (q, t) ∈ m.lowSideᶜ ↔ 0 ≤ t := fun q t => by
    simpa using (Bridge.isSideBicollar_compl_lowSide m).mem_iff q (-t)
  have hlev : ∀ x, ∃ y, m.collar (y, 0) = e x := fun x => by
    obtain ⟨⟨y, t⟩, ⟨-, rfl : t = 0⟩, hy⟩ :=
      (h.range_eq.trans m.closure_lowSide.1).subset (mem_range_self x)
    exact ⟨y, hy⟩
  set P := (fun p => m.collar (p, 0)) ⁻¹' (e '' (range D.w ∪ z))
  have hP : P.Finite := (((finite_range D.w).union hz).image e).preimage
    fun a _ b _ hab => (Prod.ext_iff.1 (m.injective hab)).1
  have hpass : ∀ q ∈ P, ∃ θ σ, L 0 θ = m.collar (q, 0) ∧
      PassesAt (closure m.lowSide) m.lowSideᶜ (L 0) θ σ := by
    rintro q ⟨x, hx, hxq⟩
    rcases hx with ⟨i, rfl⟩ | hx
    · obtain ⟨θ, hθ, hev⟩ := h.crossesOut i
      refine ⟨θ, 1, ?_, Or.inl rfl, hev.mono fun u hu => ?_⟩
      · rw [← L.toCircle_exp]; exact hθ.trans hxq
      · simpa only [hKdef, Knot.Link.toCircle_exp, one_mul, mem_compl_iff, not_not] using hu
    · obtain ⟨θ, hθ, hev⟩ := h.crossesIn x hx
      refine ⟨θ, -1, ?_, Or.inr rfl, hev.mono fun u hu => ?_⟩
      · rw [← L.toCircle_exp]; exact hθ.trans hxq
      · simpa only [hKdef, Knot.Link.toCircle_exp, neg_one_mul, ← sub_eq_add_neg, sub_neg_eq_add,
          mem_compl_iff, not_not] using And.intro hu.2 hu.1
  obtain ⟨Φ, T, hm, hst⟩ := exists_straightEnds m.isLocalDiffeomorph m.injective hcl.mem_iff h₂ L
    hP hpass isOpen_univ fun _ _ => mem_univ _
  let L' : Knot.Link (𝓡 3) M.carrier 1 := L.map Φ Φ.contMDiff Φ.injective fun x =>
    ((Φ.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).injective
  have hL' : L'.toCircle 0 = Φ ∘ K := funext fun u => by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective u
    rw [Function.comp_apply, hKdef, Knot.Link.toCircle_exp, Knot.Link.toCircle_exp]
    rfl
  have hTK : ∀ u, T (K u) = Φ (K u) := fun u => by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective u
    simp [hKdef, hm.eq_on t]
  have hrange : range (L'.toCircle 0) = T '' range K := by
    rw [hL', ← range_comp]
    exact congrArg range (funext fun u => (hTK u).symm)
  have hTe : ∀ x, T (e x) = e x := fun x => by
    obtain ⟨y, hy⟩ := hlev x
    exact hm.fix _ (hy ▸ ⟨(hcl.mem_iff y 0).2 le_rfl, (h₂ y 0).2 le_rfl⟩)
  have hlow : ∀ y, T y ∈ m.lowSide ↔ y ∈ m.lowSide := fun y =>
    not_iff_not.1 (hm.mem_snd y)
  have hdisc : ∀ {A : Set M.carrier} {c : Circle → D.Surface}, (∀ y, T y ∈ A ↔ y ∈ A) →
      (∃ F : C(Metric.closedBall (0 : ℂ) 1, M.carrier), range F ⊆ A \ range K ∧
        ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (c u)) →
      ∃ F : C(Metric.closedBall (0 : ℂ) 1, M.carrier), range F ⊆ A \ range (L'.toCircle 0) ∧
        ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (c u) := by
    rintro A c hA ⟨F, hF, hFc⟩
    refine ⟨(⟨T, T.continuous⟩ : C(M.carrier, M.carrier)).comp F, ?_,
      fun ζ u hu => (congrArg T (hFc ζ u hu)).trans (hTe _)⟩
    rintro - ⟨ζ, rfl⟩
    obtain ⟨h1, h2⟩ := hF (mem_range_self ζ)
    exact ⟨(hA _).2 h1, fun hm' => h2 (T.injective.mem_set_image.1 (hrange ▸ hm'))⟩
  have hshadow : ∀ {A : Set M.carrier} {avoid : Set D.Surface} {θ θ' : ℝ},
      (∀ y, T y ∈ A ↔ y ∈ A) → HasShadow K A e avoid θ θ' →
        HasShadow (L'.toCircle 0) A e avoid θ θ' := by
    rintro A avoid θ θ' hA ⟨σ, G, hσ, hG, hav, he, hc, hGA, hoff⟩
    refine ⟨σ, T ∘ G, hσ, T.continuous.comp_continuousOn hG, hav,
      fun s hs => ⟨(congrArg T (he s hs).1).trans (hTe _), ?_⟩, fun t ht => ⟨?_, ?_⟩,
      fun p hp => (hA _).2 (hGA p hp), fun s hs t ht hm' => hoff s hs t ht ?_⟩
    · rw [hL', Function.comp_apply, (he s hs).2, hTK]; rfl
    · rw [hL', Function.comp_apply, (hc t ht).1, hTK]; rfl
    · rw [hL', Function.comp_apply, (hc t ht).2, hTK]; rfl
    · exact T.injective.mem_set_image.1 (hrange ▸ hm')
  have hmark : ∀ {t : Circle} {x : D.Surface}, K t = e x → L'.toCircle 0 t = e x :=
    fun {t x} ht => by rw [hL', Function.comp_apply, ← hTK, ht, hTe]
  have hinter : range (L'.toCircle 0) ∩ frontier m.lowSide = e '' (range D.w ∪ z) := by
    rw [← h.inter_eq, hrange]
    ext y
    constructor
    · rintro ⟨⟨_, ⟨t, rfl⟩, rfl⟩, hy⟩
      obtain ⟨x, hx⟩ := h.range_eq.ge hy
      have hKt : K t = e x := T.injective (hx.symm.trans (hTe x).symm)
      rw [hKt, hTe]
      exact ⟨⟨t, hKt⟩, h.range_eq.le (mem_range_self x)⟩
    · rintro ⟨hy, hy'⟩
      obtain ⟨x, rfl⟩ := h.range_eq.ge hy'
      exact ⟨⟨e x, hy, hTe x⟩, hy'⟩
  have hplaced : IsArcPlaced D z (L'.toCircle 0) m.lowSide e :=
    { isEmbedding := h.isEmbedding
      contMDiff := h.contMDiff
      injective_mfderiv := h.injective_mfderiv
      range_eq := h.range_eq
      oriented := h.oriented
      lower_null := fun i => hdisc hm.mem_fst (h.lower_null i)
      upper_null := fun i => hdisc hm.mem_snd (h.upper_null i)
      isSide := h.isSide
      crossesOut := fun i => by
        obtain ⟨θ, hθ, hev⟩ := h.crossesOut i
        refine ⟨θ, hmark hθ, hev.mono fun u hu => ?_⟩
        rw [hL', Function.comp_apply, Function.comp_apply, ← hTK, ← hTK, hm.mem_fst, hlow]
        exact hu
      crossesIn := fun x hx => by
        obtain ⟨θ, hθ, hev⟩ := h.crossesIn x hx
        refine ⟨θ, hmark hθ, hev.mono fun u hu => ?_⟩
        rw [hL', Function.comp_apply, Function.comp_apply, ← hTK, ← hTK, hm.mem_fst, hlow]
        exact hu
      inter_eq := hinter
      lower_arc := fun i => by
        obtain ⟨θ, θ', hlt, ⟨x, hx, hxe⟩, hw, hin, hs⟩ := h.lower_arc i
        refine ⟨θ, θ', hlt, ⟨x, hx, (hmark hxe.symm).symm⟩, hmark hw, fun s hs' => ?_,
          hshadow hm.mem_fst hs⟩
        rw [hL', Function.comp_apply, ← hTK, hlow]
        exact hin s hs'
      upper_arc := fun i => by
        obtain ⟨θ, θ', hlt, ⟨x, hx, hxe⟩, hw, hin, hs⟩ := h.upper_arc i
        refine ⟨θ, θ', hlt, ⟨x, hx, (hmark hxe.symm).symm⟩, hmark hw, fun s hs' => ?_,
          hshadow hm.mem_snd hs⟩
        rw [hL', Function.comp_apply, ← hTK, hm.mem_fst]
        exact hin s hs' }
  refine ⟨N, Φ, T, L', rfl, hm, hL', fun t => rfl, hrange, hTe, hplaced, fun p hp => ?_,
    fun D' z' U' e' h' => ?_⟩
  · refine hst p ?_
    rw [mem_preimage, ← hinter, Knot.Link.range_toCircle]
    refine ⟨hp, ?_⟩
    rw [m.closure_lowSide.1]
    exact ⟨(p, 0), ⟨trivial, rfl⟩, rfl⟩
  · have := h'.map Φ.symm hm.preserves.symm_diffeomorph
    rw [hL', ← Function.comp_assoc,
      show (⇑Φ.symm ∘ ⇑Φ) = id from funext Φ.symm_apply_apply, Function.id_comp] at this
    exact ⟨_, _, this⟩

end IsArcPlaced

end FloerAnalysis.BP

end
