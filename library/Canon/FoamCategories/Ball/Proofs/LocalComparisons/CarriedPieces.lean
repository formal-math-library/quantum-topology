/-
Flat pieces of traces inside a disc without crossings.
-/
import Canon.FoamCategories.Ball.Proofs.LocalComparisons.UncutDraws
import Canon.FoamCategories.Ball.Proofs.LocalMapsLaws
import Canon.Lemmas.FloerLinks.FlatMap.Products
import Canon.Lemmas.FloerLinks.FlatMap.Shapes
import Canon.Lemmas.FloerLinks.InnerMoves.CutMaps
import Canon.Lemmas.FloerLinks.Moved.MovedMap
import Canon.Lemmas.FloerLinks.SameLink.Shrink
import Canon.Lemmas.FloerLinks.TangleMaps.Middle
import Canon.Lemmas.FloerLinks.TraceMatching.Ends

/-!
# Carried pieces

Where all crossings lie outside a disc, a map of traces of an isotopy that fixes what is off the
interior is a flat map, and its piece, seen through the isotopy, is the product over the segments
in the disc.  Such pieces stack.

## Main definitions

* `FloerLinks.InnerMoves.IsCarriedPiece`: a flat map whose piece an isotopy carries.

## Main results

* `FloerLinks.InnerMoves.isCarriedPiece_of_traces`: traces with one piece give such a map.
* `FloerLinks.InnerMoves.IsCarriedPiece.compose`: **composites.**
* `FloerLinks.InnerMoves.isCarriedPiece_cut`: cuts.
* `FloerLinks.InnerMoves.isCarriedPiece_uncut`: joins.
-/

open Set AffineMap GlFoam GlFoam.FoamBetween FoamCat
open scoped Manifold

noncomputable section

namespace FloerLinks.InnerMoves

open SameLink TraceMatching TangleMaps FlatMap SmallMove

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {D D' D'' : DrawnDiagram} {U : Set (ℝ × ℝ)}

/-- A flat map in the disc has a piece that the isotopy carries from the product over the segments
there; the isotopy fixes what is off the interior and carries the drawings of every link. -/
def IsCarriedPiece (U : Set (ℝ × ℝ)) (D D' : DrawnDiagram) (ω : PlaneIsotopy)
    (f : GradedChainMap N D D' 0) : Prop :=
  (∀ x ∉ interior U, ω.toFun 1 x = x) ∧
    ω.toFun 1 '' discSupport D U = discSupport D' U ∧
    (∀ ⦃n : ℕ⦄ ⦃L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n⦄
      ⦃k : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)⦄, Draws D L k → Draws D' L ((ω.toFun 1).symm.trans k)) ∧
    ∃ T : LocalTerm N, IsFlatMap U T f ∧
      IsShaped (Homeomorph.refl _) (ω.toFun 1).symm (rimPoints D U) T
        (discSupport D U ×ˢ Icc (0 : ℝ) 1)

/-- The closure of what a resolution has over the interior is what the diagram has in the disc. -/
theorem closure_resolution_inter (hU : StrictConvex ℝ U) (hint : (interior U).Nonempty)
    (hDu : D.IsUncoloured) (hD : FitsDisc D U D.numCrossings) (r : D.State) :
    closure (webSupport (D.resolution r) ×ˢ Icc (0 : ℝ) 1 ∩ interior U ×ˢ univ) =
      discSupport D U ×ˢ Icc (0 : ℝ) 1 := by
  refine Subset.antisymm (closure_minimal (fun x hx => ⟨?_, hx.1.2⟩) ?_) ?_
  · obtain ⟨e, he⟩ := mem_iUnion.1 hx.1.1
    rcases isClearOutside_resolution hU.convex hint hD (hasClearSegments_of_strictConvex hU hD) r e
      with hin | hout
    · exact mem_iUnion₂.2
        ⟨_, mem_discSegments_of_resolution hU.convex hint hD r e hin.1 hin.2, he⟩
    · exact absurd ⟨he, hx.2.1⟩ (Set.eq_empty_iff_forall_notMem.1 hout.1 x.1)
  · refine IsClosed.prod ?_ isClosed_Icc
    exact Set.Finite.isClosed_biUnion ((Set.finite_range fun e => (D.tail e, D.head e)).subset
      fun x ⟨e, _, hx⟩ => ⟨e, hx.symm⟩) fun s _ => by
        rw [← convexHull_pair]
        exact ((finite_singleton _).insert _).isClosed_convexHull (𝕜 := ℝ)
  · rintro ⟨q, z⟩ ⟨hq, hz⟩
    obtain ⟨s, hs, hqs⟩ := mem_iUnion₂.1 hq
    obtain ⟨e, he₁, he₂⟩ := exists_resolution_of_discSegments hU.convex hint hDu hD r hs
    obtain ⟨g, ⟨ht, hh⟩, rfl⟩ := hs
    refine closure_mono (s := openSegment ℝ (D.tail g) (D.head g) ×ˢ {z}) ?_ ?_
    · rintro ⟨p, w⟩ ⟨hp, rfl⟩
      exact ⟨⟨mem_iUnion.2 ⟨e, by rw [he₁, he₂]; exact openSegment_subset_segment ℝ _ _ hp⟩, hz⟩,
        hU.openSegment_subset ht hh (D.tail_ne_head g) hp, trivial⟩
    · rw [closure_prod_eq, closure_openSegment, closure_singleton]
      exact ⟨hqs, rfl⟩

/-- **Traces that have one piece inside give a carried piece**, if they keep the numbers of the
crossings. -/
theorem isCarriedPiece_of_traces {ψ : PlaneIsotopy}
    {σ : Fin D.numCrossings ≃ Fin D'.numCrossings} {f : GradedChainMap N D D' 0}
    (hA : AgreeOutside D D' U D.numCrossings) (hf : IsTraceMap ψ σ f) (hσ : ∀ c, (σ c : ℕ) = c)
    (hfix : ∀ x ∉ interior U, ∀ z, ψ.toFun z x = x) {P : Set ((Fin 3 → Trace.Space) × ℕ)}
    (hone : ∀ p ∈ P, p.2 = 1)
    (hfoam : ∀ (r : D.State) (r' : D'.State), (∀ c, (r c : ℕ) = r' (σ c)) →
      ∃ W : FoamBetween (D.resolution r) (D'.resolution r'),
        IsTraceFoam ψ W ∧ IsWallsOutside U W ∧ localPieces U W = P)
    (hdraw : ∀ ⦃n : ℕ⦄ ⦃L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) n⦄ ⦃k : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)⦄,
      Draws D L k → Draws D' L ((ψ.toFun 1).symm.trans k)) :
    IsCarriedPiece U D D' ψ f := by
  obtain ⟨hU, -, hint, hDu, hD'u, hD, hD', -, -⟩ := id hA
  have hn : D'.numCrossings = D.numCrossings := (Fin.equiv_iff_eq.1 ⟨σ⟩).symm
  have hD'' : FitsDisc D' U D'.numCrossings := hn ▸ hD'
  let T : LocalTerm N := (1, P, [])
  let Φ : Trace.Space ≃ₜ Trace.Space :=
    { toFun := fun x => (ψ.toFun x.2 x.1, x.2)
      invFun := fun x => ((ψ.toFun x.2).symm x.1, x.2)
      left_inv := fun x => Prod.ext ((ψ.toFun x.2).symm_apply_apply x.1) rfl
      right_inv := fun x => Prod.ext ((ψ.toFun x.2).apply_symm_apply x.1) rfl
      continuous_toFun :=
        (ψ.2.1.comp (continuous_snd.prodMk continuous_fst)).prodMk continuous_snd
      continuous_invFun := ((LocalMaps.continuous_symm_family ψ.2.1).comp
        (continuous_snd.prodMk continuous_fst)).prodMk continuous_snd }
  have hΦ : ∀ x : Trace.Space, Φ x = (ψ.toFun x.2 x.1, x.2) := fun _ => rfl
  have hintU : ∀ z x, ψ.toFun z x ∈ interior U ↔ x ∈ interior U := fun z x => by
    constructor <;> intro hx <;> by_contra h
    · exact h (by rwa [hfix x h z] at hx)
    · exact h (by rwa [(ψ.toFun z).injective (hfix _ h z)])
  -- every piece is the moved product over the segments in the disc
  let r₀ : D.State := fun _ => 0
  let r₀' : D'.State := fun _ => 0
  obtain ⟨W, hW, hwall, hP⟩ := hfoam r₀ r₀' fun _ => rfl
  have hsupp : T.support = Φ '' (discSupport D U ×ˢ Icc (0 : ℝ) 1) := by
    rw [support_eq_closure (T := T) hU hwall hP.symm,
      ← closure_resolution_inter hU hint hDu hD r₀, Φ.image_closure, hW.2]
    refine congrArg closure (Set.ext fun y => ⟨?_, ?_⟩)
    · rintro ⟨⟨hz, x, hx, e⟩, hy, -⟩
      exact ⟨(x, y.2), ⟨⟨hx, hz⟩, (hintU y.2 x).1 (e ▸ hy), trivial⟩, Prod.ext e rfl⟩
    · rintro ⟨x, ⟨⟨hx, hz⟩, hxU, -⟩, rfl⟩
      exact ⟨⟨hz, x.1, hx, rfl⟩, (hintU x.2 x.1).2 hxU, trivial⟩
  have htop : ψ.toFun 1 '' discSupport D U = discSupport D' U := by
    let Ψ : Trace.Space ≃ₜ Trace.Space := (ψ.toFun 1).prodCongr (Homeomorph.refl ℝ)
    have e : Ψ '' (discSupport D U ×ˢ Icc (0 : ℝ) 1) = discSupport D' U ×ˢ Icc (0 : ℝ) 1 := by
      rw [← closure_resolution_inter hU hint hDu hD r₀,
        ← closure_resolution_inter hU hint hD'u hD'' r₀', Ψ.image_closure,
        ← image_webSupport hW]
      refine congrArg closure (Set.ext fun y => ⟨?_, ?_⟩)
      · rintro ⟨x, ⟨⟨hx, hz⟩, hxU, -⟩, rfl⟩
        exact ⟨⟨mem_image_of_mem _ hx, hz⟩, (hintU 1 x.1).2 hxU, trivial⟩
      · rintro ⟨⟨⟨x, hx, e⟩, hz⟩, hy, -⟩
        exact ⟨(x, y.2), ⟨⟨hx, hz⟩, (hintU 1 x).1 (e ▸ hy), trivial⟩, Prod.ext e rfl⟩
    refine Set.ext fun q => ⟨?_, fun hq => ?_⟩
    · rintro ⟨x, hx, rfl⟩
      exact (e.subset ⟨(x, 0), ⟨hx, left_mem_Icc.2 zero_le_one⟩, rfl⟩).1
    · obtain ⟨x, hx, hxq⟩ := e.symm.subset (mk_mem_prod hq (left_mem_Icc.2 (zero_le_one' ℝ)))
      exact ⟨x.1, hx.1, congrArg Prod.fst hxq⟩
  refine ⟨fun x hx => hfix x hx 1, htop, hdraw, T, ⟨D.numCrossings, hA, rfl, hn, rfl, rfl, hone,
    fun r r' => ⟨fun hne => ?_, fun h => ?_⟩⟩, ?_⟩
  · simp only [SameOuter, not_forall] at hne
    obtain ⟨c, c', e, -, hne⟩ := hne
    exact hf.component_eq_zero r r' ⟨c, by rwa [show σ c = c' from Fin.ext ((hσ c).trans e)]⟩
  · have hm : ∀ c, (r c : ℕ) = r' (σ c) := fun c => h c (σ c) (hσ c).symm c.isLt
    obtain ⟨V, hV, hVwall, hVP⟩ := hfoam r r' hm
    obtain ⟨V', hV', hcomp⟩ := hf.component_eq r r' hm
    refine ⟨V, isRealizedBy_of_localPieces T rfl hVP.symm hVwall hV.1, ?_⟩
    rw [hcomp, OrientedAffine.renumberSign_refl _ hσ, one_smul,
      Trace.foamMap_eq_of_isTraceFoam ψ hV' hV]
  · have hmem : ∀ x ∈ T.support, x.2 ∈ Icc (0 : ℝ) 1 := by
      rw [hsupp]
      rintro _ ⟨x, hx, rfl⟩
      exact hx.2
    have hS : movedPoint (fun t => (ψ.toFun t).symm) '' T.support =
        discSupport D U ×ˢ Icc (0 : ℝ) 1 := by
      rw [hsupp, ← image_comp]
      refine (image_congr (g := id) fun x _ => ?_).trans (image_id _)
      exact Prod.ext ((ψ.toFun x.2).symm_apply_apply x.1) rfl
    rw [← hS]
    refine isShaped_of_levels (LocalMaps.continuous_symm_family ψ.2.1) (fun t _ x hx => ?_) hmem
      (fun x _ _ => ?_) fun _ _ _ => rfl
    · exact (ψ.toFun t).symm_apply_eq.2 (hfix x (rimPoints_subset hx) t).symm
    · exact (ψ.toFun 0).symm_apply_eq.2 (ψ.2.2 _).symm

/-- A shape is moved by a homeomorphism of the plane, with both charts. -/
theorem isShaped_map {h₀ h₁ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {Z : Set (ℝ × ℝ)} {T : LocalTerm N}
    {S : Set Trace.Space} (h : IsShaped h₀ h₁ Z T S) (g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) :
    IsShaped (h₀.trans g) (h₁.trans g) Z T (Prod.map g id '' S) := by
  obtain ⟨a, ha, hai, rfl, har, hab⟩ := h
  have hg : Function.Injective (Prod.map g (id : ℝ → ℝ)) :=
    g.injective.prodMap Function.injective_id
  refine ⟨Prod.map g id ∘ a, (g.continuous.prodMap continuous_id).comp_continuousOn ha,
    hg.comp_injOn hai, image_comp .., fun x hx => ?_, fun x hx hr => ?_⟩
  · show Prod.map g id (a x) = _
    rw [har hx]
    unfold endMap
    split_ifs <;> rfl
  · refine hab x hx (hr.imp_left ?_)
    rintro ⟨z, hz, e⟩
    exact ⟨z, hz, g.injective e⟩

/-- **Composites of carried pieces**, if the middle reaches the rim at ends alone. -/
theorem IsCarriedPiece.compose {ψ χ ω : PlaneIsotopy} {f : GradedChainMap N D D' 0}
    {g : GradedChainMap N D' D'' 0} (h : IsCarriedPiece U D D' ψ f)
    (h' : IsCarriedPiece U D' D'' χ g) (hω : ∀ x, ω.toFun 1 x = χ.toFun 1 (ψ.toFun 1 x))
    (hrim : TouchesRimAtEnds D' U) : IsCarriedPiece U D D'' ω (FoamKom.compose f g) := by
  obtain ⟨hfix, himg, hdraw, T, hT, hshape⟩ := h
  obtain ⟨hfix', himg', hdraw', R, hR, hshape'⟩ := h'
  have hsymm : (χ.toFun 1).symm.trans (ψ.toFun 1).symm = (ω.toFun 1).symm :=
    Homeomorph.ext fun x => ((ω.toFun 1).symm_apply_eq.2 (by simp [hω])).symm
  refine ⟨fun x hx => ?_, ?_, fun n L k hk => ?_, stackTerm T R, ?_, ?_⟩
  · rw [hω, hfix x hx, hfix' x hx]
  · rw [← himg', ← himg, image_image]
    exact image_congr fun x _ => hω x
  · rw [← hsymm]
    convert hdraw' (hdraw hk) using 1
    exact Homeomorph.ext fun _ => rfl
  · obtain ⟨m, hA, -⟩ := id hT
    exact isFlatMap_compose hT hR (sharesRim_of_touchesRimAtEnds hA hrim)
  obtain ⟨hc, hcU⟩ := isCompact_support_of_isFlatMap hT
  obtain ⟨hc', hcU'⟩ := isCompact_support_of_isFlatMap hR
  obtain ⟨m, hA, -⟩ := id hT
  rw [← rimPoints_congr hA] at hshape'
  have hmoved := isShaped_map hshape' (ψ.toFun 1).symm
  rw [hsymm] at hmoved
  have hS : Prod.map (ψ.toFun 1).symm (id : ℝ → ℝ) '' (discSupport D' U ×ˢ Icc (0 : ℝ) 1) =
      discSupport D U ×ˢ Icc (0 : ℝ) 1 := by
    rw [prodMap_image_prod, image_id, ← himg, ← image_comp]
    exact congrArg (· ×ˢ Icc (0 : ℝ) 1) ((image_congr fun x _ =>
      (ψ.toFun 1).symm_apply_apply x).trans (image_id _))
  rw [hS] at hmoved
  have heq : EqOn (Homeomorph.refl (ℝ × ℝ)) (ψ.toFun 1).symm (rimPoints D U) := fun x hx =>
    ((ψ.toFun 1).symm_apply_eq.2 (hfix x (rimPoints_subset hx)).symm).symm
  have hhalves : lowerHalf '' (discSupport D U ×ˢ Icc (0 : ℝ) 1) ∪
      upperHalf '' (discSupport D U ×ˢ Icc (0 : ℝ) 1) = discSupport D U ×ˢ Icc (0 : ℝ) 1 := by
    refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ (⟨x, ⟨hx, h₀, h₁⟩, rfl⟩ | ⟨x, ⟨hx, h₀, h₁⟩, rfl⟩) <;>
        refine ⟨hx, ?_, ?_⟩ <;> simp [lowerHalf, upperHalf] <;> linarith
    · obtain ⟨hx, h₀, h₁⟩ := hx
      rcases le_total x.2 (1 / 2) with hz | hz
      · exact Or.inl ⟨(x.1, 2 * x.2), ⟨hx, by linarith, by linarith⟩,
          Prod.ext rfl (show 2 * x.2 / 2 = x.2 by ring)⟩
      · exact Or.inr ⟨(x.1, 2 * x.2 - 1), ⟨hx, by linarith, by linarith⟩,
          Prod.ext rfl (show (2 * x.2 - 1 + 1) / 2 = x.2 by ring)⟩
  rw [← hhalves]
  exact hshape.stack hmoved heq hc hc' (fun x hx => (hcU hx).2) (fun x hx => (hcU' hx).2)
    (fun x hx => hx.2) fun x hx => hx.2

/-- Straight foams between webs of thickness one inside have pieces of thickness one. -/
theorem thickness_localPieces_straight {Γ Γ' : PlaneWeb}
    {parent : Fin Γ'.numEdges → Fin Γ.numEdges} (h : IsSubdivision Γ Γ' parent)
    (hΓ : IsClearOutside U Γ) (hΓ' : IsClearOutside U Γ')
    (hone : ∀ e, Γ.tail e ∈ U → Γ.head e ∈ U → Γ.thickness e = 1)
    (hone' : ∀ e, Γ'.tail e ∈ U → Γ'.head e ∈ U → Γ'.thickness e = 1) :
    (∀ p ∈ localPieces U h.downFoam, p.2 = 1) ∧ ∀ p ∈ localPieces U h.upFoam, p.2 = 1 := by
  have inner : ∀ {Θ : PlaneWeb}, IsClearOutside U Θ → ∀ e, Θ.segmentMiddle e ∈ U →
      (Θ.tail e ∈ U ∨ Θ.head e ∈ U) → Θ.tail e ∈ U ∧ Θ.head e ∈ U := by
    intro Θ hΘ e hm he
    exact (hΘ e).resolve_right fun hout => hout.2.elim
      (fun q => q (by simpa [PlaneWeb.segmentMiddle] using hm)) fun q => he.elim q.1 q.2
  have key : ∀ (rev : Bool) (t : Fin (subdivisionSize Γ Γ')),
      (∀ i, (subdivisionVertex Γ Γ' parent rev t i).1 ∈ U) → subdivisionLabel Γ Γ' t = 1 := by
    intro rev t hall
    obtain ⟨u, rfl⟩ := (subdivisionCell Γ Γ').surjective t
    rw [subdivisionVertex_cell] at hall
    have h0 := hall 0
    have h1 := hall 1
    have h2 := hall 2
    simp only [subdivisionLabel, Equiv.symm_apply_apply]
    rcases u with ⟨e, l⟩ | ⟨e, l⟩ | ⟨e, l⟩ | e
    · obtain ⟨ht, hh⟩ := inner hΓ e h2 (by
        fin_cases l <;> cases rev <;> simp [rimTail, fanStart, fanFinish] at h0 <;> simp [h0])
      exact hone e ht hh
    · obtain ⟨ht, hh⟩ := inner hΓ' e h2 (by
        fin_cases l <;> cases rev <;> simp [rimTail, fanStart, fanFinish] at h0 <;> simp [h0])
      exact hone' e ht hh
    · obtain ⟨ht, hh⟩ := inner hΓ e h2 (by
        fin_cases l <;> cases rev <;> simp [rimTail, fanStart, fanFinish] at h0 <;> simp [h0])
      exact hone e ht hh
    · refine hone' e ?_ ?_ <;> cases rev <;>
        simp [rimTail, rimHead, fanStart, fanFinish] at h0 h1 <;> simp [h0, h1]
  exact ⟨fun q ⟨t, _, hall, _, hl⟩ => hl.trans (key false t hall),
    fun q ⟨t, _, hall, _, hl⟩ => hl.trans (key true t hall)⟩

variable {p : Fin D'.numEdges → Fin D.numEdges} {σ : Fin D.numCrossings ≃ Fin D'.numCrossings}

/-- Resolutions of a diagram with all crossings outside have one set of segments inside. -/
theorem innerSegments_resolution_eq (hU : StrictConvex ℝ U) (hint : (interior U).Nonempty)
    (hDu : D.IsUncoloured) (hD : FitsDisc D U D.numCrossings) (r t : D.State) :
    innerSegments U (D.resolution r) = innerSegments U (D.resolution t) :=
  innerSegments_resolution_congr hU.convex hint hDu hDu
    ⟨rfl, rfl, fun c _ hc _ => absurd c.isLt (not_lt.2 hc)⟩ hD hD r t
    fun i => by simp [innerState]

/-- **Cutting gives carried pieces.** -/
theorem isCarriedPiece_cut (hA : AgreeOutside D D' U D.numCrossings)
    (h : IsSegmentSubdivision D D' p σ) {f : GradedChainMap N D D' 0}
    (hf : IsTraceMap PlaneIsotopy.refl σ f) : IsCarriedPiece U D D' PlaneIsotopy.refl f := by
  obtain ⟨hU, -, hint, hDu, hD'u, hD, hD', -, -⟩ := id hA
  have hD'' : FitsDisc D' U D'.numCrossings := (Fin.equiv_iff_eq.1 ⟨σ⟩).symm ▸ hD'
  have hclear := fun r => isClearOutside_resolution hU.convex hint hD
    (hasClearSegments_of_strictConvex hU hD) r
  have hclear' := fun r => isClearOutside_resolution hU.convex hint hD''
    (hasClearSegments_of_strictConvex hU hD'') r
  let W₀ := (h.isSubdivision_resolution hDu hD'u fun _ => 0).downFoam
  refine isCarriedPiece_of_traces hA hf (fun c => crossing_outer hA h c.isLt)
    (fun _ _ _ => rfl) (P := localPieces U W₀)
    (thickness_localPieces_straight _ (hclear _) (hclear' _)
      (thickness_of_inner hU.convex hint hDu hD _)
      (thickness_of_inner hU.convex hint hD'u hD'' _)).1 (fun r r' hm => ?_) fun n L k hk => ?_
  · obtain rfl : r' = h.subdividedState hDu hD'u r := funext fun c' => by
      obtain ⟨c, rfl⟩ := σ.surjective c'
      exact Fin.ext ((hm c).symm.trans (h.codeMatch.val_stateEquiv hDu hD'u r c).symm)
    exact ⟨_, (isTraceFoam_straight (h.isSubdivision_resolution hDu hD'u r)).1,
      (isWallsOutside_straight _ hU (hclear _)).1,
      (localPieces_straight_congr _ _ hU (hclear _) (hclear' _) (hclear _) (hclear' _)
        (innerSegments_resolution_eq hU hint hDu hD _ _)
        (innerSegments_resolution_eq hU hint hD'u hD'' _ _)).1⟩
  · convert draws_of_subdivision h hk using 1
    exact Homeomorph.ext fun _ => rfl

/-- **Joining again gives carried pieces.** -/
theorem isCarriedPiece_uncut (hA : AgreeOutside D D' U D.numCrossings)
    (h : IsSegmentSubdivision D D' p σ) {f : GradedChainMap N D' D 0}
    (hf : IsTraceMap PlaneIsotopy.refl σ.symm f) :
    IsCarriedPiece U D' D PlaneIsotopy.refl f := by
  obtain ⟨hU, -, hint, hDu, hD'u, hD, hD', -, -⟩ := id hA
  have hn : D.numCrossings = D'.numCrossings := Fin.equiv_iff_eq.1 ⟨σ⟩
  have hD'' : FitsDisc D' U D'.numCrossings := hn ▸ hD'
  have hclear := fun r => isClearOutside_resolution hU.convex hint hD
    (hasClearSegments_of_strictConvex hU hD) r
  have hclear' := fun r => isClearOutside_resolution hU.convex hint hD''
    (hasClearSegments_of_strictConvex hU hD'') r
  let W₀ := (h.isSubdivision_resolution hDu hD'u fun _ => 0).upFoam
  refine isCarriedPiece_of_traces (hn ▸ hA.symm) hf (fun c => ?_) (fun _ _ _ => rfl)
    (P := localPieces U W₀)
    (thickness_localPieces_straight _ (hclear _) (hclear' _)
      (thickness_of_inner hU.convex hint hDu hD _)
      (thickness_of_inner hU.convex hint hD'u hD'' _)).2 (fun r' r hm => ?_) fun n L k hk => ?_
  · obtain ⟨c, rfl⟩ := σ.surjective c
    rw [σ.symm_apply_apply]
    exact (crossing_outer hA h c.isLt).symm
  · obtain rfl : r' = h.subdividedState hDu hD'u r := funext fun c' => by
      obtain ⟨c, rfl⟩ := σ.surjective c'
      refine Fin.ext ?_
      rw [hm, σ.symm_apply_apply]
      exact (h.codeMatch.val_stateEquiv hDu hD'u r c).symm
    exact ⟨_, (isTraceFoam_straight (h.isSubdivision_resolution hDu hD'u r)).2,
      (isWallsOutside_straight _ hU (hclear _)).2,
      (localPieces_straight_congr _ _ hU (hclear _) (hclear' _) (hclear _) (hclear' _)
        (innerSegments_resolution_eq hU hint hDu hD _ _)
        (innerSegments_resolution_eq hU hint hD'u hD'' _ _)).2⟩
  · convert draws_of_uncut h hk using 1
    exact Homeomorph.ext fun _ => rfl

end FloerLinks.InnerMoves

end
