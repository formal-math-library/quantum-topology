/-
Numbered diagrams placed for a link follow moves and diffeomorphisms of the manifold.
-/
import Canon.Lemmas.FloerAnalysis.BP.Proofs.ArcPlacedMoves
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Axes
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Placed
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.PlacedMap
import Canon.Lemmas.Knot.Isotopy

/-!
# Diagrams placed for a link follow the moves

Nothing moves in the manifold when the circles of a numbered diagram move by isotopies or slide
off the numbered points, or when its surface is parametrised again: the discs stay off the link
and each shadow stays off the components other than that of its arc.  An orientation preserving
diffeomorphism of the manifold carries a placed diagram to one placed for the image link.

## Main results

* `FloerAnalysis.Link.LinkPointed.IsPlacedFor.of_areDiffeomorphic`, `of_isIsotopic`,
  `of_isHandleslide`: the moves on the surface.
* `FloerAnalysis.Link.LinkPointed.IsPlacedFor.withFamilies`: new families by the same map.
* `FloerAnalysis.Link.LinkPointed.IsPlacedFor.mapDiffeo`: diffeomorphisms of the manifold.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace FloerAnalysis

open Canon MOV

variable {M : Canon.ClosedOrientedManifold 3}

/-- A diffeomorphism of the manifold carries shadows to shadows of the image knot. -/
theorem BP.HasShadow.map {S : Type*} [TopologicalSpace S] {K : Circle → M.carrier}
    {A : Set M.carrier} {e : S → M.carrier} {avoid : Set S} {θ θ' : ℝ}
    (φ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier) (h : BP.HasShadow K A e avoid θ θ') :
    BP.HasShadow (φ ∘ K) (φ '' A) (φ ∘ e) avoid θ θ' := by
  obtain ⟨σ, G, hσ, hG, hav, hedge, hends, hA, hK⟩ := h
  exact ⟨σ, φ ∘ G, hσ, φ.continuous.comp_continuousOn hG, hav,
    fun s hs => ⟨congrArg φ (hedge s hs).1, congrArg φ (hedge s hs).2⟩,
    fun t ht => ⟨congrArg φ (hends t ht).1, congrArg φ (hends t ht).2⟩,
    fun p hp => mem_image_of_mem _ (hA p hp),
    fun s hs t ht hm => hK s hs t ht (φ.injective.mem_set_image.1 (range_comp φ K ▸ hm))⟩

/-- An orientation preserving diffeomorphism carries sides to sides. -/
theorem MOV.IsSide.map_diffeomorph (φ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier)
    (hφ : IsOrientationPreserving M.orientation M.orientation φ) {U : Set M.carrier}
    (h : IsSide U) : IsSide (φ '' U) := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N.map φ hφ, ?_⟩
  rw [SplittingNode.lowSide_map]
  induction hN with
  | refl => exact .refl
  | @tail A B _ hAB ih =>
    obtain ⟨ψ, Y, hY, hψ, rfl⟩ := hAB
    exact ih.tail ⟨_, _, contMDiff_fieldImage φ hY, hψ.map φ, by simp [image_image]⟩

namespace Link

variable {r k : ℕ} {L : Knot.Link (𝓡 3) M.carrier r}

/-- A point is off the other components when it is in the link only as a point of the named
one. -/
theorem mem_offOthers_iff {c : Fin r} {x : M.carrier} :
    x ∈ offOthers L c ↔ (x ∈ L.carrier → x ∈ range (L.toCircle c)) := by
  rw [L.carrier_eq_iUnion_range_toCircle]
  refine ⟨fun h hx => ?_, fun h j hj hx => ?_⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    by_cases hjc : j = c
    · exact hjc ▸ hj
    · exact absurd hj (h j hjc)
  · exact disjoint_left.1 (L.pairwise_disjoint_range_toCircle hj) hx (h (mem_iUnion.2 ⟨j, hx⟩))

/-- The part of a set off the other components. -/
theorem mem_inter_offOthers_iff {A : Set M.carrier} {c : Fin r} {x : M.carrier} :
    x ∈ A ∩ offOthers L c ↔ x ∈ A ∧ (x ∈ L.carrier → x ∈ range (L.toCircle c)) :=
  and_congr_right fun _ => mem_offOthers_iff

/-- A link in a closed manifold is closed. -/
theorem isClosed_carrier : IsClosed L.carrier := by
  rw [L.carrier_eq_iUnion_range_toCircle]
  exact isClosed_iUnion_of_finite fun i =>
    (isCompact_range (L.contMDiff_toCircle i).continuous).isClosed

/-- The components are in the link. -/
theorem range_toCircle_subset_carrier (c : Fin r) : range (L.toCircle c) ⊆ L.carrier := by
  rw [L.carrier_eq_iUnion_range_toCircle]
  exact subset_iUnion (fun i => range (L.toCircle i)) c

/-- The circle maps of the image of a link. -/
theorem toCircle_mapDiffeo (φ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier) (c : Fin r) :
    (L.mapDiffeo φ).toCircle c = φ ∘ L.toCircle c := by
  funext z
  rw [comp_apply, ← Circle.exp_arg z, Knot.Link.toCircle_exp, Knot.Link.toCircle_exp,
    Knot.Link.mapDiffeo_apply]

/-- The points off the other components are carried to those off the other components of the
image link. -/
theorem image_offOthers (φ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier) (c : Fin r) :
    φ '' offOthers L c = offOthers (L.mapDiffeo φ) c := by
  ext y
  obtain ⟨x, rfl⟩ : ∃ x, φ x = y := φ.surjective y
  have hinj : Injective φ := φ.injective
  rw [hinj.mem_set_image]
  simp only [offOthers, mem_ofPred_eq, toCircle_mapDiffeo, range_comp, hinj.mem_set_image]

/-- A step of the circles of one side off the points of the link keeps their discs off the link
and the shadows off the other components. -/
private theorem discs_and_shadows_of_step {D : PointedDiagram} {e : D.Surface → M.carrier}
    {Z : Set D.Surface} {A : Set M.carrier} (he : IsEmbedding e) (hA : ∀ y, e y ∈ A)
    (hmarks : e ⁻¹' L.carrier = Z) {n m : ℕ} {γ : Fin n → Circle → D.Surface}
    {γ' : Fin m → Circle → D.Surface}
    (hγ : ∀ i, IsEmbedding (γ i)) (hγ' : ∀ i, Continuous (γ' i))
    (h : range (range ∘ γ) = range (range ∘ γ') ∨ IsSmoothCircleIsotopy Z γ γ' ∨
      IsSmoothHandleslide Z γ γ')
    (hd : ∀ i, ∃ F : C(Metric.closedBall (0 : ℂ) 1, M.carrier), range F ⊆ A \ L.carrier ∧
      ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (γ i u)) :
    (∀ i, ∃ F : C(Metric.closedBall (0 : ℂ) 1, M.carrier), range F ⊆ A \ L.carrier ∧
      ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (γ' i u)) ∧
    ∀ c θ θ', BP.HasShadow (L.toCircle c) (A ∩ offOthers L c) e (⋃ i, range (γ i)) θ θ' →
      BP.HasShadow (L.toCircle c) (A ∩ offOthers L c) e (⋃ i, range (γ' i)) θ θ' := by
  subst hmarks
  rcases h with heq | hiso | hslide
  · exact (BP.discs_and_shadows_of_range_eq he hγ hγ' heq hd).imp_right fun h c θ θ' => h θ θ'
  · exact (BP.discs_and_shadows_of_isotopy isClosed_carrier he hA hγ hγ' hiso hd).imp_right
      fun h c => h (range_toCircle_subset_carrier c) fun _ => mem_inter_offOthers_iff
  · exact (BP.discs_and_shadows_of_handleslide isClosed_carrier he hA hγ hγ' hslide hd).imp_right
      fun h c => h (range_toCircle_subset_carrier c) fun _ => mem_inter_offOthers_iff

namespace LinkPointed.IsPlacedFor

variable {P Q : LinkPointed k} {comp : Fin k → Fin r} {U : Set M.carrier}
  {e : P.D.Surface → M.carrier}

/-- The surface lies in both closed sides. -/
theorem mem_sides (h : P.IsPlacedFor L comp U e) (x : P.D.Surface) :
    e x ∈ closure U ∧ e x ∈ Uᶜ := by
  have hx : e x ∈ frontier U := h.range_eq.le (mem_range_self x)
  rw [(BP.isOpen_of_isSide h.isSide).frontier_eq] at hx
  exact hx

/-- The surface meets the link exactly in the numbered points. -/
theorem preimage_carrier (h : P.IsPlacedFor L comp U e) :
    e ⁻¹' L.carrier = range P.w ∪ range P.z := by
  ext x
  refine ⟨fun hx => h.isEmbedding.injective.mem_set_image.1
    (h.inter_eq.le ⟨hx, h.range_eq.le (mem_range_self x)⟩),
    fun hx => (h.inter_eq.ge (mem_image_of_mem e hx)).1⟩

/-- Another numbered diagram on a surface identified with that of a placed one is placed when
its circles bound in the two sides off the link and every shadow gives one off them. -/
theorem change (h : P.IsPlacedFor L comp U e)
    (φ : P.D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.D.Surface) (hφ : IsOrientationPreservingOn φ univ)
    (hm : P.Matches Q φ)
    (hl : ∀ i, ∃ F : C(Metric.closedBall (0 : ℂ) 1, M.carrier),
      range F ⊆ closure U \ L.carrier ∧ ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle),
        (ζ : ℂ) = u → F ζ = e (φ.symm (Q.D.lower i u)))
    (hu : ∀ i, ∃ F : C(Metric.closedBall (0 : ℂ) 1, M.carrier),
      range F ⊆ Uᶜ \ L.carrier ∧ ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle),
        (ζ : ℂ) = u → F ζ = e (φ.symm (Q.D.upper i u)))
    (hls : ∀ c θ θ', BP.HasShadow (L.toCircle c) (closure U ∩ offOthers L c) e
        (⋃ j, range (P.D.lower j)) θ θ' →
      BP.HasShadow (L.toCircle c) (closure U ∩ offOthers L c) (e ∘ φ.symm)
        (⋃ j, range (Q.D.lower j)) θ θ')
    (hus : ∀ c θ θ', BP.HasShadow (L.toCircle c) (Uᶜ ∩ offOthers L c) e
        (⋃ j, range (P.D.upper j)) θ θ' →
      BP.HasShadow (L.toCircle c) (Uᶜ ∩ offOthers L c) (e ∘ φ.symm)
        (⋃ j, range (Q.D.upper j)) θ θ') :
    Q.IsPlacedFor L comp U (e ∘ φ.symm) := by
  have hsymm : ∀ x, e (φ.symm (φ x)) = e x := fun x => by rw [φ.symm_apply_apply]
  have hw : ∀ i, (e ∘ φ.symm) (Q.w i) = e (P.w i) := fun i => by rw [← (hm i).1]; exact hsymm _
  have hz : ∀ i, (e ∘ φ.symm) (Q.z i) = e (P.z i) := fun i => by rw [← (hm i).2]; exact hsymm _
  have hzimg : (e ∘ φ.symm) '' range Q.z = e '' range P.z := by
    rw [← range_comp, ← range_comp]
    exact congrArg range (funext hz)
  refine { toIsPlaced := h.toIsPlaced.change φ hφ hl hu
           isSide := h.isSide
           crossesOut := fun i => hw i ▸ h.crossesOut i
           crossesIn := fun i => hz i ▸ h.crossesIn i
           inter_eq := ?_
           z_injective := fun i j hij => h.z_injective
             (φ.injective (((hm i).2.trans hij).trans (hm j).2.symm))
           lower_arc := fun i => ?_
           upper_arc := fun i => ?_ }
  · rw [h.inter_eq, image_union, image_union, hzimg,
      show (e ∘ φ.symm) '' range Q.w = e '' range P.w by
        rw [← range_comp, ← range_comp]; exact congrArg range (funext hw)]
  · obtain ⟨θ, θ', hlt, h0, h1, hopen, hsh⟩ := h.lower_arc i
    exact ⟨θ, θ', hlt, h0.trans (hz i).symm, h1.trans (hw i).symm, hopen, hls _ θ θ' hsh⟩
  · obtain ⟨θ, θ', hlt, h0, h1, hopen, hsh⟩ := h.upper_arc i
    exact ⟨θ, θ', hlt, hzimg.ge h0, h1.trans (hw i).symm, hopen, hus _ θ θ' hsh⟩

/-- **Diffeomorphic numbered diagrams are placed at the same side.** -/
theorem of_areDiffeomorphic (h : P.IsPlacedFor L comp U e) (hd : P.AreDiffeomorphic Q) :
    ∃ e', Q.IsPlacedFor L comp U e' := by
  obtain ⟨φ, ⟨hφ, hlo, hup, -⟩, hm⟩ := hd
  refine ⟨e ∘ φ.symm, h.change φ hφ hm (fun i => ?_) (fun i => ?_) (fun c θ θ' hs => ?_)
    (fun c θ θ' hs => ?_)⟩
  · obtain ⟨j, hj⟩ := BP.exists_symm_range_subset φ.toEquiv _ _ hlo i
    exact exists_disc_of_range_eq (f := e ∘ P.D.lower j) (g := e ∘ φ.symm ∘ Q.D.lower i)
      (h.isEmbedding.comp (P.D.lower_isSmoothEmbedding j).isEmbedding)
      (h.isEmbedding.continuous.comp
        (φ.symm.continuous.comp (Q.D.lower_isSmoothEmbedding i).isEmbedding.continuous))
      (by rw [range_comp e, range_comp e]; exact image_mono hj) (h.lower_null j)
  · obtain ⟨j, hj⟩ := BP.exists_symm_range_subset φ.toEquiv _ _ hup i
    exact exists_disc_of_range_eq (f := e ∘ P.D.upper j) (g := e ∘ φ.symm ∘ Q.D.upper i)
      (h.isEmbedding.comp (P.D.upper_isSmoothEmbedding j).isEmbedding)
      (h.isEmbedding.continuous.comp
        (φ.symm.continuous.comp (Q.D.upper_isSmoothEmbedding i).isEmbedding.continuous))
      (by rw [range_comp e, range_comp e]; exact image_mono hj) (h.upper_null j)
  · rw [← BP.image_iUnion_range_eq φ _ _ hlo]
    exact hs.transfer φ.toHomeomorph fun x => congrArg e (φ.symm_apply_apply x)
  · rw [← BP.image_iUnion_range_eq φ _ _ hup]
    exact hs.transfer φ.toHomeomorph fun x => congrArg e (φ.symm_apply_apply x)

/-- A diagram on the same Riemann surface is placed, by the same identification, when each family
keeps its circles, moves by an isotopy or slides, off the numbered points. -/
theorem comp_symm_of_steps (h : P.IsPlacedFor L comp U e)
    (f : P.D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Q.D.Surface) (hm : P.Matches Q f)
    (hl : range (fun i => range (f ∘ P.D.lower i)) = range (range ∘ Q.D.lower) ∨
      IsSmoothCircleIsotopy (range Q.D.w ∪ range Q.z) (fun i => f ∘ P.D.lower i) Q.D.lower ∨
      IsSmoothHandleslide (range Q.D.w ∪ range Q.z) (fun i => f ∘ P.D.lower i) Q.D.lower)
    (hu : range (fun i => range (f ∘ P.D.upper i)) = range (range ∘ Q.D.upper) ∨
      IsSmoothCircleIsotopy (range Q.D.w ∪ range Q.z) (fun i => f ∘ P.D.upper i) Q.D.upper ∨
      IsSmoothHandleslide (range Q.D.w ∪ range Q.z) (fun i => f ∘ P.D.upper i) Q.D.upper) :
    Q.IsPlacedFor L comp U (e ∘ f.symm) := by
  set φ := realDiffeomorph f
  have hsymm : ∀ x, e (φ.symm (f x)) = e x := fun x => congrArg e (φ.symm_apply_apply x)
  have hmarks : (e ∘ φ.symm) ⁻¹' L.carrier = range Q.D.w ∪ range Q.z := by
    rw [preimage_comp, h.preimage_carrier, P.range_w, ← hm.image_range_w, ← hm.image_range_z,
      ← image_union]
    exact (φ.toEquiv.image_eq_preimage_symm _).symm
  have he' := h.isEmbedding.comp φ.symm.toHomeomorph.isEmbedding
  obtain ⟨hld, hls⟩ := discs_and_shadows_of_step (L := L) he'
    (fun y => (h.mem_sides _).1) hmarks
    (fun i => f.toHomeomorph.isEmbedding.comp (P.D.lower_isSmoothEmbedding i).isEmbedding)
    (fun i => (Q.D.lower_isSmoothEmbedding i).isEmbedding.continuous) hl fun i => by
      obtain ⟨F, hF, hFu⟩ := h.lower_null i
      exact ⟨F, hF, fun ζ u huζ => (hFu ζ u huζ).trans (hsymm _).symm⟩
  obtain ⟨hud, hus⟩ := discs_and_shadows_of_step (L := L) he'
    (fun y => (h.mem_sides _).2) hmarks
    (fun i => f.toHomeomorph.isEmbedding.comp (P.D.upper_isSmoothEmbedding i).isEmbedding)
    (fun i => (Q.D.upper_isSmoothEmbedding i).isEmbedding.continuous) hu fun i => by
      obtain ⟨F, hF, hFu⟩ := h.upper_null i
      exact ⟨F, hF, fun ζ u huζ => (hFu ζ u huζ).trans (hsymm _).symm⟩
  have himg : ∀ {p : ℕ} (c : Fin p → Circle → P.D.Surface),
      φ.toHomeomorph '' (⋃ i, range (c i)) = ⋃ i, range (f ∘ c i) := fun c => by
    simp only [image_iUnion, ← range_comp]
    rfl
  refine h.change φ (BP.isOrientationPreservingOn_biholomorphism f) hm hld hud
    (fun c θ θ' hs => hls c θ θ' ?_) fun c θ θ' hs => hus c θ θ' ?_
  · exact himg P.D.lower ▸ hs.transfer φ.toHomeomorph fun x => congrArg e (φ.symm_apply_apply x)
  · exact himg P.D.upper ▸ hs.transfer φ.toHomeomorph fun x => congrArg e (φ.symm_apply_apply x)

/-- The diagram of two families on the surface of a placed one, each got by keeping the circles,
by an isotopy or by a slide off the numbered points, is placed by the same map. -/
theorem withFamilies (h : P.IsPlacedFor L comp U e) {a b : Fin P.D.d → Circle → P.D.Surface}
    (ha : INV.IsPointedFamily P.D.w a) (hb : INV.IsPointedFamily P.D.w b)
    (hx : HeegaardFloer.CurveFamily.Crosses a b)
    (hl : range (range ∘ P.D.lower) = range (range ∘ a) ∨
      IsSmoothCircleIsotopy (range P.D.w ∪ range P.z) P.D.lower a ∨
      IsSmoothHandleslide (range P.D.w ∪ range P.z) P.D.lower a)
    (hu : range (range ∘ P.D.upper) = range (range ∘ b) ∨
      IsSmoothCircleIsotopy (range P.D.w ∪ range P.z) P.D.upper b ∨
      IsSmoothHandleslide (range P.D.w ∪ range P.z) P.D.upper b) :
    (P.withFamilies ha hb hx).IsPlacedFor L comp U e :=
  h.comp_symm_of_steps (Q := P.withFamilies ha hb hx)
    (Diffeomorph.refl 𝓘(ℂ) P.D.Surface ∞) (fun _ => ⟨rfl, rfl⟩) hl hu

/-- **Placed diagrams follow isotopies off the numbered points.** -/
theorem of_isIsotopic (h : P.IsPlacedFor L comp U e) (hs : P.IsIsotopic Q) :
    ∃ e', Q.IsPlacedFor L comp U e' :=
  let ⟨f, hm, hl, hu⟩ := hs
  ⟨_, h.comp_symm_of_steps f hm (.inr (.inl hl)) (.inr (.inl hu))⟩

/-- **Placed diagrams follow handleslides off the numbered points.** -/
theorem of_isHandleslide (h : P.IsPlacedFor L comp U e) (hs : P.IsHandleslide Q) :
    ∃ e', Q.IsPlacedFor L comp U e' := by
  obtain ⟨f, hm, ⟨heq, hslide⟩ | ⟨heq, hslide⟩⟩ := hs
  · exact ⟨_, h.comp_symm_of_steps f hm (.inl heq) (.inr (.inr hslide))⟩
  · exact ⟨_, h.comp_symm_of_steps f hm (.inr (.inr hslide)) (.inl heq)⟩

/-- **An orientation preserving diffeomorphism carries a placed diagram to one placed for the
image link.** -/
theorem mapDiffeo (h : P.IsPlacedFor L comp U e) (φ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier)
    (hφ : IsOrientationPreserving M.orientation M.orientation φ) :
    P.IsPlacedFor (L.mapDiffeo φ) comp (φ '' U) (φ ∘ e) := by
  have hcl : closure (φ '' U) = φ '' closure U := (φ.toHomeomorph.image_closure U).symm
  have hinj : Injective φ := φ.injective
  refine { toIsPlaced := (L.carrier_mapDiffeo φ).symm ▸ h.toIsPlaced.map φ hφ
           isSide := h.isSide.map_diffeomorph φ hφ
           crossesOut := fun i => toCircle_mapDiffeo φ (comp i) ▸ (h.crossesOut i).map φ
           crossesIn := fun i => toCircle_mapDiffeo φ (comp i) ▸ (h.crossesIn i).map φ
           inter_eq := ?_
           z_injective := h.z_injective
           lower_arc := fun i => ?_
           upper_arc := fun i => ?_ }
  · rw [L.carrier_mapDiffeo, show frontier (φ '' U) = φ '' frontier U from
      (φ.toHomeomorph.image_frontier U).symm, ← image_inter hinj, h.inter_eq, image_comp]
  · obtain ⟨θ, θ', hlt, h0, h1, hopen, hsh⟩ := h.lower_arc i
    rw [toCircle_mapDiffeo, hcl, ← image_offOthers, ← image_inter hinj]
    exact ⟨θ, θ', hlt, congrArg φ h0, congrArg φ h1,
      fun s hs => mem_image_of_mem _ (hopen s hs), hsh.map φ⟩
  · obtain ⟨θ, θ', hlt, h0, h1, hopen, hsh⟩ := h.upper_arc i
    rw [toCircle_mapDiffeo, hcl, ← image_offOthers,
      show (φ '' U)ᶜ = φ '' Uᶜ from (image_compl_eq (f := φ) φ.bijective).symm, ← image_inter hinj]
    refine ⟨θ, θ', hlt, ?_, congrArg φ h1,
      fun s hs hm => hopen s hs (hinj.mem_set_image.1 hm), hsh.map φ⟩
    rw [image_comp]
    exact mem_image_of_mem _ h0

end LinkPointed.IsPlacedFor

end Link

end FloerAnalysis

end
