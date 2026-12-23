/-
A stage with one saddle is a Morse event of the shape of its shadow.
-/
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Basic
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Shadows
import Canon.FoamCategories.Ball.Proofs.PowerNormal
import Canon.Lemmas.FloerLinks.FlatMap.TangleMap
import Canon.Lemmas.FloerLinks.MorseFlat.PlacedTangleMaps
import Canon.Lemmas.FloerLinks.MorseFlat.Proofs.PlacedSurgery
import Canon.Lemmas.FloerLinks.MorseFlat.SaddleSheet

/-!
# Saddle stages

A stage that is, moved to the origin, the normal form of a saddle has a flat map from a drawing of
its first end redrawn in the small disc.  The piece is a disc and the inside before the saddle two
arcs, so the map has the power of its degree: it is the map of a Morse event, and the piece has the
shape of the shadow of the stage.

## Main results

* `FloerLinks.MorseFlat.SquareInDisc.isMoveShape_inside`: an inside of a saddle is two arcs.
* `FloerLinks.MorseFlat.SquareInDisc.isDiscs_of_isLevelMap`: the piece of a saddle is a disc.
* `FloerLinks.EventValues.exists_saddleStep`: **a saddle stage is a Morse event of its shape.**
-/

noncomputable section

open FoamCat Set GlFoam
open scoped Manifold

namespace FloerLinks.MorseFlat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

namespace SquareInDisc

variable {S : SquareInDisc} {b u : Bool} {D D' : DrawnDiagram}

/-- The segments of an inside start at different points, two of them start an arc, and every
segment is at most two steps from those. -/
theorem insideArcs : ∀ b u,
    (∀ z z', tailIndex b z = tailIndex b z' → z = z') ∧
    (Finset.univ.filter fun z => ∀ z', headIndex b u z' ≠ tailIndex b z).card = 2 ∧
    ∀ z, ∃ x, (∀ z', headIndex b u z' ≠ tailIndex b x) ∧ (x = z ∨
      tailIndex b z = headIndex b u x ∨
      ∃ y, tailIndex b y = headIndex b u x ∧ tailIndex b z = headIndex b u y) := by
  decide +kernel

/-- **An inside of a saddle is two arcs without crossings.** -/
theorem isMoveShape_inside (hD : discSegments D (roundDisc 0 S.r) =
    range fun e => ((S.inside b u).tail e, (S.inside b u).head e)) :
    IsMoveShape D (roundDisc 0 S.r) D.numCrossings 2 0 := by
  classical
  obtain ⟨hinj, hcard, hcover⟩ := insideArcs b u
  have hedge : ∀ z, ∃ e, InDisc D (roundDisc 0 S.r) e ∧ D.tail e = S.point (tailIndex b z) ∧
      D.head e = S.point (headIndex b u z) := fun z => by
    obtain ⟨e, he, h⟩ := hD.ge (mem_range_self z)
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    exact ⟨e, he, h₁.symm, h₂.symm⟩
  choose ψ hψ ht hh using hedge
  have hall : ∀ e, InDisc D (roundDisc 0 S.r) e → ∃ z, ψ z = e := fun e he => by
    obtain ⟨z, hz⟩ := hD.le ⟨e, he, rfl⟩
    exact ⟨z, D.tail_injective ((ht z).trans (congrArg Prod.fst hz))⟩
  have hentry : ∀ z, (∀ e', D.head e' = D.tail (ψ z) → ¬InDisc D (roundDisc 0 S.r) e') ↔
      ∀ z', headIndex b u z' ≠ tailIndex b z := fun z => by
    refine ⟨fun h z' e => h (ψ z') (by rw [hh, ht, e]) (hψ z'), fun h e' he hin => ?_⟩
    obtain ⟨z', rfl⟩ := hall e' hin
    exact h z' (S.point_injective (by rw [← hh, he, ht]))
  have hset : {e | InDisc D (roundDisc 0 S.r) e ∧
      ∀ e', D.head e' = D.tail e → ¬InDisc D (roundDisc 0 S.r) e'} =
      ψ '' ↑(Finset.univ.filter fun z => ∀ z', headIndex b u z' ≠ tailIndex b z) := by
    ext e
    constructor
    · rintro ⟨he, h⟩
      obtain ⟨z, rfl⟩ := hall e he
      exact ⟨z, by simpa using (hentry z).1 h, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨hψ z, (hentry z).2 (by simpa using hz)⟩
  have step : ∀ x y, tailIndex b y = headIndex b u x →
      DiscNeighbours D (roundDisc 0 S.r) (ψ x) (ψ y) := fun x y e =>
    ⟨hψ x, hψ y, .inl (by rw [ht, hh, e])⟩
  refine ⟨rfl, ?_, fun e he => ?_, fun _ c hc => absurd c.isLt hc.not_gt,
    fun _ c _ hc => absurd c.isLt hc.not_gt⟩
  · rw [hset, ncard_image_of_injective _ fun z z' e =>
      hinj z z' (S.point_injective (by rw [← ht, e, ht])), ncard_coe_finset, hcard]
  · obtain ⟨z, rfl⟩ := hall e he
    obtain ⟨x, hx, hxz⟩ := hcover z
    refine ⟨ψ x, ⟨hψ x, (hentry x).2 hx⟩, ?_⟩
    rcases hxz with rfl | e | ⟨y, e, e'⟩
    exacts [.refl, .single (step _ _ e), (Relation.ReflTransGen.single (step _ _ e)).tail
      (step _ _ e')]

/-- **The piece of a level map of a saddle is a disc**: its levels move vertically onto the
sheet. -/
theorem isDiscs_of_isLevelMap {N : ℕ} {d : ℤ} {T : LocalTerm N} {F : GradedChainMap N D D' d}
    {h : IsFlatStep D D' (roundDisc 0 S.r) (S.turnPolygon b) 0} (hlev : h.IsLevelMap T F)
    (hD : discSegments D (roundDisc 0 S.r) =
      range fun e => ((S.inside b false).tail e, (S.inside b false).head e))
    (hD' : discSegments D' (roundDisc 0 S.r) =
      range fun e => ((S.inside b true).tail e, (S.inside b true).head e)) :
    T.IsDiscs False := by
  obtain ⟨f, hfc, hfm, -, hsupp⟩ := hlev.exists_height
  have hin : ∀ {u : Bool} {E : DrawnDiagram}, discSegments E (roundDisc 0 S.r) =
      range (fun e => ((S.inside b u).tail e, (S.inside b u).head e)) →
      discSupport E (roundDisc 0 S.r) =
        S.chords ∪ if u then S.uprightSides else S.levelSides := by
    intro u E hE
    rw [← S.support_inside b u, discSupport, hE, biUnion_range]
  rw [hin hD, hin hD', S.fanRegion_eq] at hfc hfm hsupp
  obtain hrel := isRelHomeomorph_levelSupport (Z := ∅) hfc continuousOn_const hfm
    (f' := fun _ => 5 / 8) (fun q _ => by norm_num) fun q hq => hq.2.elim
  have hsheet : levelSupport (S.chords ∪ if false then S.uprightSides else S.levelSides)
      (S.chords ∪ if true then S.uprightSides else S.levelSides) S.square (fun _ => 5 / 8) =
      S.sheet := by
    ext ⟨q, t⟩
    simp only [levelSupport, sheet, mem_union, mem_ofPred_eq, mem_prod, mem_Icc,
      mem_singleton_iff, Bool.false_eq_true, if_false, if_true]
    constructor
    · rintro ((⟨hq | hq, h₀, h₁⟩ | ⟨hq | hq, h₀, h₁⟩) | hq)
      exacts [.inl (.inl (.inl ⟨hq, h₀, by linarith⟩)), .inl (.inl (.inr ⟨hq, h₀, h₁⟩)),
        .inl (.inl (.inl ⟨hq, by linarith, h₁⟩)), .inl (.inr ⟨hq, h₀, h₁⟩), .inr hq]
    · rintro (((⟨hq, h₀, h₁⟩ | ⟨hq, h₀, h₁⟩) | ⟨hq, h₀, h₁⟩) | hq)
      exacts [(le_total t (5 / 8)).elim (fun ht => .inl (.inl ⟨.inl hq, h₀, ht⟩))
          fun ht => .inl (.inr ⟨.inl hq, ht, h₁⟩),
        .inl (.inl ⟨.inr hq, h₀, h₁⟩), .inl (.inr ⟨.inr hq, h₀, h₁⟩), .inr hq]
  rw [hsheet, ← hsupp] at hrel
  obtain ⟨hconn, ⟨e⟩⟩ := S.isDisc_sheet
  let φ : T.support ≃ₜ S.sheet :=
    { toFun := hrel.mapsTo.restrict
      invFun := hrel.mapsTo'.restrict
      left_inv := fun x => Subtype.ext (hrel.leftInvOn x.2)
      right_inv := fun x => Subtype.ext (hrel.rightInvOn x.2)
      continuous_toFun := hrel.continuousOn.mapsToRestrict hrel.mapsTo
      continuous_invFun := hrel.continuousOn'.mapsToRestrict hrel.mapsTo' }
  have hpre : IsPreconnected T.support := by
    rw [← show heightShift (fun _ => 5 / 8) f '' S.sheet = T.support from
      subset_antisymm hrel.mapsTo'.image_subset
        fun x hx => ⟨_, hrel.mapsTo hx, hrel.leftInvOn hx⟩]
    exact hconn.image _ hrel.continuousOn'
  obtain ⟨m, -, -, -, hcoeff, hdots, -⟩ := id hlev.isMap
  refine ⟨hcoeff, hdots, fun x hx => ⟨?_, fun h => h.elim⟩⟩
  rw [hpre.connectedComponentIn hx]
  exact ⟨φ.trans e⟩

end SquareInDisc

variable {n₀ n₁ : ℕ}
  {K₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {K₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {P E' : Knot.LinkCobordism K₀ K₁} {t ε r : ℝ} {w θ σ : ℝ → ℝ} {D : DrawnDiagram}
  {hc : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}

open Knot in
/-- A flat saddle of a retimed window, with the shape of its first inside and of its piece. -/
theorem IsSaddleSlab.exists_discSaddle {N : ℕ} {e : ℤ} (he : e = (N : ℤ) - 1)
    (h : IsSaddleSlab P.toSlab t ε r w θ) (hR : IsRimDrawing D K₀ hc r) (hσc : Continuous σ)
    (hσm : StrictMono σ) (hσ₀ : σ 0 = 0) (hσ₁ : σ 1 = 1) (hσt : σ (5 / 8) = t)
    (hE' : ∀ z x, (x, z) ∈ E'.carrier ↔ (x, σ z) ∈ P.carrier) :
    ∃ (D₀ D₁ : DrawnDiagram) (T : LocalTerm N) (F : GradedChainMap N D₀ D₁ e)
      (G : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)),
      IsFlatSurgery E' D D₀ D₁ hc (roundDisc 0 r) (roundDisc 0 r) 0 T F G ∧
        HasLevelStep 4 (roundDisc 0 r) T F ∧ D₀.numCrossings = D.numCrossings ∧
        T.IsDiscs False ∧ IsMoveShape D₀ (roundDisc 0 r) D₀.numCrossings 2 0 := by
  subst he
  have hr := h.radius_pos
  have hu : 0 < (r ^ 2 - ε) / 2 := by linarith [h.eps_le, h.eps_pos]
  -- the square
  let S : SquareInDisc :=
    { lam := √((r ^ 2 - ε) / 2) / 2
      u := √((r ^ 2 - ε) / 2)
      v := √((r ^ 2 + ε) / 2)
      r := r
      lam_pos := by positivity
      two_lam_le := by linarith
      u_le := Real.sqrt_le_sqrt (by linarith [h.eps_pos])
      r_pos := hr
      sq_add_sq := by
        rw [Real.sq_sqrt hu.le, Real.sq_sqrt (by linarith [h.eps_pos])]
        ring }
  have hS : S.u ^ 2 = (S.r ^ 2 - ε) / 2 := Real.sq_sqrt hu.le
  have h' : IsSaddleSlab P.toSlab t ε S.r w θ := h
  have hR' : IsRimDrawing D K₀ hc S.r := hR
  -- the sense of the chords
  have hs₀ : 1 / (16 * S.lam) * S.lam < 1 / 8 := by
    rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by linarith [S.lam_pos])]
    linarith [S.lam_pos]
  obtain ⟨G₀, -, -, hE₀, hE₁, -⟩ := h'.exists_charts hS hR' hσc hσm hσ₀ hσ₁ hσt hE'
    (div_pos one_pos (by linarith [S.lam_pos])) hs₀
  obtain ⟨b, hF⟩ := SquareInDisc.exists_fitsInside hR' hE₀ hE₁
  have hA := SquareInDisc.agreeOutside_surgered hR' hF
  have hD := SquareInDisc.discSegments_surgered hR' hF false
  have hD' := SquareInDisc.discSegments_surgered hR' hF true
  obtain ⟨s, T, Φ, hs, hs8, hΦ, hT, hlev⟩ := S.exists_isFlatMap_saddle (N := N) hA
    ((SquareInDisc.numCrossings_surgered hR' hF true).trans
      (SquareInDisc.numCrossings_surgered hR' hF false).symm) hD hD'
  obtain ⟨G, hGc, hGout, hE₀, hE₁, hin⟩ := h'.exists_charts hS hR' hσc hσm hσ₀ hσ₁ hσt hE' hs hs8
  have himg : G 0 '' roundDisc 0 S.r = roundDisc 0 S.r := Set.ext fun p =>
    ⟨fun ⟨q, hq, e⟩ => e ▸ (hE₀.keeps hR' q).1.2 hq, fun hp =>
      ⟨(G 0).symm p, (hE₀.keeps hR' _).1.1 (by simpa using hp), (G 0).apply_symm_apply p⟩⟩
  have hflow := S.edgeFlow_turnPolygon hA hD
  have hshape := SquareInDisc.isMoveShape_inside hD
  refine ⟨_, _, T, Φ, G, ⟨SquareInDisc.isUncoloured_surgered hR' hF false,
    SquareInDisc.isUncoloured_surgered hR' hF true,
    SquareInDisc.crossingsApart_surgered hR' hF false,
    SquareInDisc.crossingsApart_surgered hR' hF true,
    SquareInDisc.draws_surgered hR' hF hE₀, SquareInDisc.draws_surgered hR' hF hE₁,
    SquareInDisc.agreeOutside_left hR' hF false, SquareInDisc.agreeOutside_left hR' hF true,
    SquareInDisc.touchesRimAtEnds_surgered hR' hF false,
    SquareInDisc.touchesRimAtEnds_surgered hR' hF true, hΦ, hGc, hGout, himg,
    fun z hz x hx => ?_, fun z hz x hx => ?_⟩,
    ⟨_, _, _, degree_saddle (by simpa using hflow 0) (by simpa using hflow 1)
      (by simpa using hflow 2) (by simpa using hflow 3), hlev⟩,
    SquareInDisc.numCrossings_surgered hR' hF false, SquareInDisc.isDiscs_of_isLevelMap hlev hD hD',
    hshape⟩
  · have hx' : r ^ 2 / 2 ≤ x 0 ^ 2 + x 1 ^ 2 := le_of_lt (lt_of_le_of_lt (by linarith [sq_nonneg r])
      (not_le.1 fun hle => hx (mem_roundDisc_zero_iff.1.2 hle) : r ^ 2 < _))
    have hσz : σ z ∈ Icc (0 : ℝ) 1 := ⟨hσ₀ ▸ hσm.monotone hz.1, hσ₁ ▸ hσm.monotone hz.2⟩
    rw [hE', ← mem_carrier_toSlab_iff P hσz, h.rest _ hσz x hx',
      ← Link.image_toPeriodOne, ← P.toSlab.slice_zero.1]
    rfl
  · rw [hin z hz x hx]
    simp only [hT _ z hz]
    rfl

open FloerLinks.MovePlacement (dilation) in
/-- A drawing split by the rim of a disc, moved to the origin, is split by the rim there. -/
theorem isRimDrawing_centred {o c : ℝ × ℝ} {ρ z₀ : ℝ} (hρ : 0 < ρ) (hr : 0 < r)
    (hdraw : Draws D K₀ hc) (hu : D.IsUncoloured) (ha : CrossingsApart D)
    (hfit : ∀ e, InDisc D (roundDisc o ρ) e ∨
      segment ℝ (D.tail e) (D.head e) ∩ interior (roundDisc o ρ) = ∅)
    (hquad : ∀ x, Disjoint (convexHull ℝ (corners D x)) (roundDisc o ρ))
    (himg : hc '' roundDisc o ρ = roundDisc c r)
    (hfix : ∀ p ∈ frontier (roundDisc o ρ), hc p = c + (r / ρ) • (p - o))
    (htr : ∀ i s, planeProj (K₀.translate (centring c z₀) i s) ∈ frontier (roundDisc 0 r) →
      deriv (fun τ => K₀.translate (centring c z₀) i τ 0 ^ 2 +
        K₀.translate (centring c z₀) i τ 1 ^ 2) s ≠ 0) :
    IsRimDrawing ((dilation o 0 hρ hr).diagram D) (K₀.translate (centring c z₀))
      (centred hc (dilation o 0 hρ hr) c) r := by
  have hmem := dilation_mem_iff (o := o) hρ hr
  obtain ⟨hpv, -⟩ := planeProj_centring c z₀
  set A := dilation o 0 hρ hr
  have hA : A.map '' roundDisc o ρ = roundDisc 0 r := MovePlacement.image_dilation hρ hr
  refine ⟨draws_moved hdraw A _ ?_ fun p => ?_, (A.isUncoloured_diagram _).2 hu,
    MovePlacement.crossingsApart_diagram A ha, fun e => ?_, fun x => ?_, fun p => ?_, ?_, htr⟩
  · obtain ⟨ψ, hψ⟩ := exists_planeIsotopy_similarity (div_pos hρ hr) o
    refine ⟨ψ, fun p => (hψ p).trans (A.map.injective ?_)⟩
    rw [A.map.apply_symm_apply, dilation_zero_apply, add_sub_cancel_left, smul_smul]
    field_simp
    simp
  · rw [centred_apply, hpv, sub_eq_add_neg]
  · rw [← hA, A.interior_image]
    refine (hfit e).imp (A.inDisc_diagram (D := D) e).2 fun he => ?_
    show segment ℝ (A.map (D.tail e)) (A.map (D.head e)) ∩ _ = ∅
    rw [← A.image_segment, ← image_inter A.map.injective, he, image_empty]
  · have hcorn : corners (A.diagram D) x = A.map '' corners D x := by
      simp [corners, image_insert_eq]
    rw [← hA, hcorn, ← A.image_convexHull]
    exact (hquad x).image (fun a _ b _ e => A.map.injective e) (subset_univ _) (subset_univ _)
  · obtain ⟨q, rfl⟩ := A.map.surjective p
    rw [centred_apply, (sub_mem_roundDisc_zero_iff hr.ne').1, (sub_mem_roundDisc_zero_iff hr.ne').2,
      ← himg, ← hc.image_interior, hc.injective.mem_set_image, hc.injective.mem_set_image]
    exact ⟨(hmem q).1.symm, (hmem q).2.1.symm⟩
  · intro p hp
    obtain ⟨q, rfl⟩ := A.map.surjective p
    rw [centred_apply, hfix q ((hmem q).2.2.1 hp), dilation_zero_apply, add_sub_cancel_left, id]

end FloerLinks.MorseFlat

namespace FloerLinks.EventValues

open FlatMap MorseFlat
open FloerLinks.MovePlacement (dilation)

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {X : DrawnLink} {o' c' : ℝ × ℝ} {ρ' r' : ℝ}

/-- **A saddle stage is a Morse event of its shape**: from a drawing of its first end redrawn in
the small disc, a flat map that is the map of a saddle, whose piece has the shape of the shadow. -/
theorem exists_saddleStep (hN : 2 ≤ N) (hρ : 0 < ρ')
    (hfit : FitsDisc X.diagram (Canon.roundDisc o' ρ') X.diagram.numCrossings)
    (hquad : ∀ x, Disjoint (convexHull ℝ (corners X.diagram x)) (Canon.roundDisc o' ρ'))
    (himg : X.chart '' Canon.roundDisc o' ρ' = Canon.roundDisc c' r')
    (hfix : ∀ p ∈ frontier (Canon.roundDisc o' ρ'), X.chart p = c' + (r' / ρ') • (p - o'))
    {n : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {S : Knot.LinkCobordism X.link L} {V : Set (ℝ × ℝ)} {z₀ : ℝ}
    (hone : IsOneCritical V (-1) c' r' S) {t ε : ℝ} {w θ : ℝ → ℝ}
    (hslab : IsSaddleSlab (translated S (centring c' z₀)).toSlab t ε r' w θ) :
    ∃ (D₀ : DrawnDiagram) (hu₀ : D₀.IsUncoloured) (ha₀ : CrossingsApart D₀)
      (h₀ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (hd₀ : Draws D₀ X.link h₀)
      (D : DrawnDiagram) (hu : D.IsUncoloured) (ha : CrossingsApart D)
      (h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (hd : Draws D L h)
      (T : LocalTerm N) (F : GradedChainMap N D₀ D ((1 - (N : ℤ)) * (-1))),
      AgreeOutside X.diagram D₀ (Canon.roundDisc o' ρ') X.diagram.numCrossings ∧
      D₀.numCrossings = X.diagram.numCrossings ∧
      EqOn h₀ X.chart (interior (Canon.roundDisc o' ρ'))ᶜ ∧
      IsFlatMap (Canon.roundDisc o' ρ') T F ∧
      IsMorseEvent (N := N) ⟨D₀, hu₀, ha₀, _, X.link, h₀, hd₀⟩ ⟨D, hu, ha, n, L, h, hd⟩ S o' ρ'
        (-1) F c' r' ∧
      IsShaped h₀ h (rimPoints D₀ (Canon.roundDisc o' ρ')) T
        (flatShadow (X := ⟨D₀, hu₀, ha₀, _, X.link, h₀, hd₀⟩) (Y := ⟨D, hu, ha, n, L, h, hd⟩)
          S (Canon.roundDisc c' r')) := by
  have hr := hone.1
  obtain ⟨E, σ, -, hσc, hσm, hσ₀, hσ₁, hσt, hE⟩ :=
    exists_retimed S (a := 5 / 8) (by norm_num) hslab.time_mem
  have hR := isRimDrawing_centred (z₀ := z₀) hρ hr X.draws X.uncoloured X.apart hfit.2.1 hquad himg
    hfix fun i τ e => hslab.transversal i τ ((mem_roundDisc_zero_iff.2 hr.ne').2.1 e)
  obtain ⟨D₀', D₁', T', F', G', hf', hlev', hcard, hdisc', hshape'⟩ :=
    hslab.exists_discSaddle (N := N) (e := (1 - (N : ℤ)) * -1) (by ring) hR hσc hσm hσ₀ hσ₁ hσt
      (E' := translated E (centring c' z₀)) fun z x => by
        rw [mem_carrier_translated, hE, mem_carrier_translated]
  have hf := hf'.placed hρ hr
  have hback := symm_image_roundDisc (o := o') hρ hr
  obtain ⟨P, C, hstep, hdeg, hlev⟩ := hlev'.chainMap (dilation o' 0 hρ hr).symm
  have hdisc := (dilation o' 0 hρ hr).symm.isDiscs_term hdisc'
  have hshape := (dilation o' 0 hρ hr).symm.isMoveShape_diagram hshape'
  rw [hback] at hstep hshape
  have htangle := hback ▸ isTangleMap_chainMap (dilation o' 0 hρ hr).symm
    (let ⟨_, _, h, hd, hl⟩ := hlev'; h.isTangleMap hd hl.isMap hl.component_eq)
  set G : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := fun z =>
    ((dilation o' 0 hρ hr).planeHomeo.trans (G' z)).trans (Homeomorph.addRight c') with hG
  refine ⟨_, hf.uncoloured₀, hf.apart₀, G 0, hf.draws₀, _, hf.uncoloured₁, hf.apart₁, G 1,
    hf.draws₁, _, _, hf.agree₀, hcard, hf.eqOn 0, hf.isMap, ⟨hρ, htangle,
      LocalMaps.isPowerNormal_of_isFlatMap hN (by norm_num) rfl hf.isMap hdisc (.inl hshape),
      hf.touches₀, hf.touches₁, hf.image, fun q hq => (hf.eqOn 0 hq).trans (hf.eqOn 1 hq).symm,
      hone.2.2.1, hone.2.2.2.1, hone.2.2.2.2⟩, ?_⟩
  set X₀ : DrawnLink := ⟨_, hf.uncoloured₀, hf.apart₀, _, X.link, G 0, hf.draws₀⟩
  set Y : DrawnLink := ⟨_, hf.uncoloured₁, hf.apart₁, n, L, G 1, hf.draws₁⟩
  obtain ⟨hTc, hTsub⟩ := isCompact_support_of_isFlatMap hf.isMap
  have hout : ∀ z ∈ Icc (0 : ℝ) 1, EqOn (G z) (G 0) (interior (Canon.roundDisc o' ρ'))ᶜ :=
    fun z _ q hq => (hf.eqOn z hq).trans (hf.eqOn 0 hq).symm
  have hshadow : flatShadow (X := X₀) (Y := Y) E (Canon.roundDisc c' r') =
      movedPoint G '' ((dilation o' 0 hρ hr).symm.term T').support := by
    have := flatShadow_eq_image (X := X₀) (Y := Y) (E := E) (z₀ := z₀) (H := G) hTsub hout
      fun z hz x hx => hf.levels z hz x (hf.image ▸ hx)
    rwa [show X₀.chart '' roundDisc o' ρ' = roundDisc c' r' from hf.image] at this
  have hshaped := isShaped_of_levels (h₀ := G 0) (h₁ := G 1)
    (Z := rimPoints X₀.diagram (Canon.roundDisc o' ρ')) hf.continuous
    (fun z hz => (hout z hz).mono rimPoints_subset) (fun x hx => (hTsub hx).2)
    (fun _ _ _ => rfl) fun _ _ _ => rfl
  rw [← hshadow] at hshaped
  obtain ⟨s, hs₀, hs, hrest⟩ := hone.2.2.1
  have hoff : ∀ q ∈ G 0 '' rimPoints X₀.diagram (Canon.roundDisc o' ρ'),
      q ∉ interior (Canon.roundDisc c' r') := by
    rintro _ ⟨q, hq, rfl⟩ hi
    rw [show Canon.roundDisc c' r' = G 0 '' roundDisc o' ρ' from hf.image.symm,
      ← (G 0).image_interior, (G 0).injective.mem_set_image] at hi
    exact rimPoints_subset hq hi
  -- over the smaller disc all lies at one height
  have hsq : s ^ 2 < r' ^ 2 := pow_lt_pow_left₀ hs hs₀ two_ne_zero
  have hin : ∀ {q : ℝ × ℝ}, q ∈ Canon.roundDisc c' s → discFun c' r' q < 0 := fun {q} hq => by
    have : (q.1 - c'.1) ^ 2 + (q.2 - c'.2) ^ 2 ≤ s ^ 2 := hq
    simp only [discFun]
    linarith
  have hS : IsFlatOver S (Canon.roundDisc c' s) z₀ := ⟨hrest,
    fun z hz x hx hxS => by
      obtain ⟨h2, -⟩ := (hslab.shape z hz (x + centring c' z₀) (by
        have := hin hx
        simp only [discFun, planeProj] at this
        simp [centring, ← sub_eq_add_neg]
        linarith)).1 ((mem_carrier_toSlab_iff _ hz _).2 (by
          rwa [mem_carrier_translated, add_sub_cancel_right]))
      simpa [centring, ← sub_eq_add_neg, sub_eq_zero] using h2⟩
  have hσI : ∀ z ∈ Icc (0 : ℝ) 1, σ z ∈ Icc (0 : ℝ) 1 := fun z hz =>
    ⟨hσ₀ ▸ hσm.monotone hz.1, hσ₁ ▸ hσm.monotone hz.2⟩
  have hE' : IsFlatOver E (Canon.roundDisc c' s) z₀ :=
    ⟨fun z hz x hx => (hE z x).trans (hS.rest _ (hσI z hz) x hx),
      fun z hz x hx hxE => hS.height _ (hσI z hz) x hx ((hE z x).1 hxE)⟩
  obtain ⟨f, g, hfg⟩ := exists_relHomeomorph_retime (X := X₀) (Y := Y) (S := S) (S' := E)
    (isCompact_roundDisc c' s).isClosed
    (isCompact_roundDisc c' r') (fun q hq => (mem_interior_iff_discFun hr.ne').2 (hin hq)) hS hE'
    (disjoint_left.2 hoff) hσc.continuousOn (hσm.strictMonoOn _) hσ₀ hσ₁ fun z _ x => hE z x
  exact hshaped.congr
    (fun q hq => (hout 1 (right_mem_Icc.2 zero_le_one) (rimPoints_subset hq)).symm) hfg

end FloerLinks.EventValues

end
