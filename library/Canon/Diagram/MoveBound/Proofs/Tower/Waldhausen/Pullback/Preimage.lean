/-
The pulled cut of a matched piece.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.CutManifold
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.SideDisc
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.BandTarget
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.PieceEquivalence
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.CutNodes
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.Insides
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.KeptNumbers
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.PieceComplex
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.PreimageBounds
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.PreimageFrontier
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.PreimageSurface
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.PulledCut

/-!
# The pulled cut

The map by walks of a matched piece pulls the surface of a cut target back to a surface in the
piece.  It is compressed until its discs retreat, its closed components are dropped, and its points
on the frontier are moved onto the crossed edges under them.  The list of the cut along it is a
pulled cut, with numerals in towers of the size of the piece.

## Main results

* `LowDimensionalTopology.Tower.IsMatchedPiece.exists_isPulledCut`: the pulled cut.
-/

open Set Function Diagram NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3
open NormalSurfaces.Knottedness NormalSurfaces.Knottedness.PatternedComplex Canon.Chartwise
open NormalSurfaces.Haken NormalSurfaces.Haken.Hierarchy
open NormalSurfaces.Knottedness.Simplicial (far apex ends_ne EdgeDart)
open StateCircles

noncomputable section

namespace LowDimensionalTopology.Tower

/-- **The pulled cut of a matched piece.** -/
theorem IsMatchedPiece.exists_isPulledCut {s j : ℕ} {dY d : ℕ × List (List ℕ)} {X g P f π}
    {V : Fin (tetraList dY).length → Fin 4 → Fin (dY.1 + 1)}
    {y : Fin (tetraList dY).length × Fin 10 → ℕ} {pos : Fin (dY.1 + 1) → Fin (dY.1 + 1) → Prop}
    {Φ : ℕ → ℕ}
    (hY : IsTetrahedronList dY)
    (hman : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace dY))
    (hp : IsMatchedPiece s dY X g d P f π) (hy : IsTargetCut s j dY V y)
    (hmark : IsMarking (listFace dY) (IsCrossed V y))
    (hswap : ∀ a b, IsCrossed V y a b → (pos b a ↔ ¬ pos a b))
    (hside : ∀ p q, IsSlide (listFace dY) (IsCrossed V y) p q → (pos p.1 p.2 ↔ pos q.1 q.2))
    (hmono : Monotone Φ) (hΦ : ∀ n, Φ n ≤ iteratedExp 3 (s + n + 10))
    (hfill : ∀ {p q : Fin (dY.1 + 1) × Fin (dY.1 + 1)} {k k' : ℕ}
      {l r l' r' : List (Fin (dY.1 + 1))},
      SlideWalk (listFace dY) (IsCrossed V y) p q k l r →
      SlideWalk (listFace dY) (IsCrossed V y) p q k' l' r' →
      (∃ i, MovesWithin (listFace dY) i r r') →
      MovesWithin (offFaces (listFace dY) (IsCrossed V y)) (Φ (k + k')) l l') :
    ∃ Vd x d₁ L q f₁ π₁, IsPulledCut (iteratedExp 512 (s + 10)) dY V y X d P f Vd x d₁ L q f₁ π₁ :=
  by
  classical
  obtain ⟨Vd, σ, hVd, hmand, hembd, hirrd, hlink, h, hinj, hC, hlakeX, hXlake⟩ :=
    hp.toIsPulledPiece.exists_pieceComplex
  have hd := hp.isList
  have hG : IsFaceRel (listFace d) := isFaceRel_listFace
  have hF : IsFaceRel (listFace dY) := isFaceRel_listFace
  have : CompactSpace (tetrahedraSpace d) := compactSpace_tetrahedraSpace
  -- labels
  obtain ⟨hVinj, hVne⟩ := injective_label_and_range hd hVd
  have hvrange : ∀ t, range (Vd t ∘ σ t) = range (Vd t) := fun t => (σ t).surjective.range_comp _
  have heq : ∀ t u, range (Vd t ∘ σ t) = range (Vd u ∘ σ u) → t = u := fun t u e =>
    hVne t u (by rwa [hvrange, hvrange] at e)
  have hV' : ∀ t : Fin (tetraList d).length, ∃ ρ : Equiv.Perm (Fin 4),
      ∀ b, ((Vd t ∘ σ t) b : ℕ) = cornerLabel (tetraList d) t (ρ b) := fun t =>
    ⟨σ t, fun b => (hVd t (σ t b)).symm⟩
  have hmem : ∀ t : Fin (tetraList d).length, ∃ l ∈ d.2, ∀ b, (Vd t b : ℕ) ∈ l := fun t => by
    obtain ⟨V₁, hV₁, -, -, hmem₁, -⟩ := exists_memberLabels hd
    obtain rfl : V₁ = Vd :=
      funext fun t => funext fun b => Fin.ext ((hV₁ t b).symm.trans (hVd t b))
    obtain ⟨l, hl, hr⟩ := hmem₁ t
    exact ⟨l, hl, fun b => (hr _).1 (mem_range_self b)⟩
  have hedge₀ : ∀ a b, IsCrossed V y a b → listFace dY a a b := by
    rintro a b ⟨t, i, i', rfl, rfl, -⟩
    exact (listFace_iff_exists hY hy.label).2
      ⟨t, mem_range_self i, mem_range_self i, mem_range_self i'⟩
  -- the target with standing faces
  have hX := hmark.stillFaces
  have hedge : ∀ a b, IsCrossed V y a b → stillFaces (listFace dY) a a b := fun a b e =>
    Or.inl (hedge₀ a b e)
  have hrefl := stillFaces_self (listFace dY)
  have hside' : ∀ p q, IsSlide (stillFaces (listFace dY)) (IsCrossed V y) p q →
      (pos p.1 p.2 ↔ pos q.1 q.2) := fun p q e => hside p q ((isSlide_stillFaces_iff hmark).1 e)
  -- the space of the piece is not empty
  have : Nonempty (tetrahedraSpace d) := by
    obtain ⟨_, hz⟩ := hy.nonempty
    obtain ⟨t, -⟩ := mem_iUnion.1 hz
    obtain ⟨l, hl, hr, -, -⟩ := (listFace_iff_exists hY hy.label
      (a := V t 0) (b := V t 0) (c := V t 0)).2
      ⟨t, mem_range_self 0, mem_range_self 0, mem_range_self 0⟩
    obtain ⟨a, -, ha, -, -⟩ := hp.exists_path_to (V t 0) (List.mem_flatten.2 ⟨l, hl, hr⟩)
    obtain ⟨m, hm, ham⟩ := List.mem_flatten.1 ha
    exact ⟨⟨_, midpoint_mem_tetrahedraSpace hm ham ham⟩⟩
  have horient := isOrientableManifold_of_embedding hmand hembd
  have hlen₀ : (tetraList d).length ≠ 0 := fun e => by
    obtain ⟨_, hz⟩ : Nonempty (tetrahedraSpace d) := inferInstance
    obtain ⟨l, hl, -, -⟩ := NormalSurfaces.Conjugacy.mem_tetrahedraSpace.1 hz
    obtain ⟨t, -⟩ := exists_tetrahedron_of_mem hd hVd hl
    have := t.2
    omega
  -- the map by walks, the same backwards
  obtain ⟨π₁, hπ₁, hrev₁, hor, hnear⟩ := hp.isWalkMap.exists_reverse hG hF
  have he₁ : IsPathEquivalence (listFace d) (listFace dY) f π₁ :=
    IsPathEquivalence.of_tracks hG hF hp.toIsPulledPiece.isPathEquivalence hp.isWalkMap hπ₁
      (τ := fun a => [f a]) (fun a => IsTrack.refl (f a))
      hp.toIsPulledPiece.isPathEquivalence.maps_vertex (fun a b hab => by
        obtain ⟨r, hr⟩ := exists_eq_cons (hp.isWalkMap.ends a b).1
        have e₁ : MovesWithin (listFace dY) 1 ([f a] ++ π a b) (π a b) := by
          rw [hr]
          exact .of_move (.repeated [] r (f a))
        have e₂ : MovesWithin (listFace dY) 1 (π a b) (π a b ++ [f b]) :=
          MovesWithin.repeat_last (hp.isWalkMap.ends a b).2
        have e₃ := e₁.symm.append_right [f b]
        exact ((hnear a b hab).trans e₂).trans e₃)
  have hnull₁ := ((isPathEquivalence_iff hπ₁).1 he₁).2.1
  -- on the complex
  let f₀ : h.simplicialComplex.Vertex → Fin (dY.1 + 1) := fun a => f (h.vertexLabel a)
  let π₀ : h.simplicialComplex.Vertex → h.simplicialComplex.Vertex → List (Fin (dY.1 + 1)) :=
    fun a b => π₁ (h.vertexLabel a) (h.vertexLabel b)
  set A := 4 * (s + 2 * (s + 1) + 1) with hA
  have hface : ∀ a b c, h.simplicialComplex.CellFill a b c →
      listFace d (h.vertexLabel a) (h.vertexLabel b) (h.vertexLabel c) := fun a b c e => by
    obtain ⟨t, i, i', i'', ha, hb, hc⟩ := h.exists_corners_of_cellFill e
    obtain ⟨l, hl, hlt⟩ := hmem t
    exact ⟨l, hl, by rw [ha]; exact hlt _, by rw [hb]; exact hlt _, by rw [hc]; exact hlt _⟩
  have hπ : IsWalkMap h.simplicialComplex.CellFill (stillFaces (listFace dY)) s A f₀ π₀ :=
    ⟨fun a => hπ₁.self _, fun a b => hπ₁.ends _ _,
      fun a b e => hπ₁.stillFaces.walk _ _ (hface a a b e),
      fun a b c e => hπ₁.stillFaces.face _ _ _ (hface a b c e)⟩
  have hrev : ∀ a b, π₀ b a = (π₀ a b).reverse := fun a b => hrev₁ _ _
  -- a dart on the frontier
  have hends : ∀ e, h.vertexLabel (h.simplicialComplex.vertexOf e) =
        Vd (dartEquiv h e).1 (σ (dartEquiv h e).1 (dartEquiv h e).2.1) ∧
      h.vertexLabel (h.simplicialComplex.vertexOf (h.simplicialComplex.flip e)) =
        Vd (dartEquiv h e).1 (σ (dartEquiv h e).1 (far (dartEquiv h e).2)) := fun e =>
    ⟨h.vertexLabel_vertexOf e, h.vertexLabel_vertexOf_flip e⟩
  have hlake : ∀ e, h.simplicialComplex.kind e ≠ .glued →
      π₀ (h.simplicialComplex.vertexOf e)
          (h.simplicialComplex.vertexOf (h.simplicialComplex.flip e)) =
        [f₀ (h.simplicialComplex.vertexOf e),
          f₀ (h.simplicialComplex.vertexOf (h.simplicialComplex.flip e))] := fun e he => by
    simp only [π₀, f₀]
    obtain ⟨ha, hb⟩ := hends e
    have hne : h.vertexLabel (h.simplicialComplex.vertexOf e) ≠
        h.vertexLabel (h.simplicialComplex.vertexOf (h.simplicialComplex.flip e)) :=
      fun e' => hC.loopless e (hinj e')
    obtain ⟨l, hl, hlt⟩ := hmem (dartEquiv h e).1
    set a := h.vertexLabel (h.simplicialComplex.vertexOf e)
    set b := h.vertexLabel (h.simplicialComplex.vertexOf (h.simplicialComplex.flip e))
    have hz := midpoint_mem_tetrahedraSpace hl (a := a) (b := b) (by rw [ha]; exact hlt _)
      (by rw [hb]; exact hlt _)
    have hPz := hlakeX e he _ hz fun i hi => by
      rcases midpoint_apply_ne_zero_iff.1 hi with rfl | rfl
      · exact ⟨_, (ends_ne _).2.1, ha.symm⟩
      · exact ⟨_, (ends_ne _).2.2, hb.symm⟩
    have e₁ := hp.walk_frontier _ hz hPz a b (midpoint_apply_ne_zero_iff.2 (Or.inl rfl))
      (midpoint_apply_ne_zero_iff.2 (Or.inr rfl)) hne
    have e₂ := hp.walk_frontier _ hz hPz b a (midpoint_apply_ne_zero_iff.2 (Or.inr rfl))
      (midpoint_apply_ne_zero_iff.2 (Or.inl rfl)) hne.symm
    rcases hor a b with e' | e' <;> rw [e']
    exacts [e₁, by rw [e₂]; rfl]
  -- the compressed preimage
  set m := h.simplicialComplex.size with hm
  set T := iteratedExp 9 ((tetraList d).length + d.1 + 2 * preimagePoints m s + 10) with hT
  obtain ⟨x, hx, t, r, τ, ht, hR, hlake₁, hcard, hmap⟩ := exists_compressedPreimage (L := s)
    (T := T) (k := 2000) heq hlink
    (fun x => DiscsRetreat (tetrahedraSpace d) (placedBand (fun t => Vd t ∘ σ t) x {0})) hX hedge
    hrefl hswap hside' hmono (hmark.fill_stillFaces hfill) hπ hrev hlake
    fun Q u hu hQ _ => forall_or_exists_compressor Q hu _
      (K := T * (Fintype.card (Point Q.count) + 2) ^ 2000)
      (fun x hx => hx.isPLManifoldSet hd horient hV' hlink hu) fun x hx hnot => by
        obtain ⟨b, jd, md, tri, h₁, h₂, h₃, h₄⟩ := exists_bounded_side_disc hd hmand hembd hV' hx
          (hx.isPLManifoldSet hd horient hV' hlink hu) hu hnot
        exact ⟨b, jd, md, tri, h₁, h₂, h₃, h₄.trans (Nat.mul_le_mul_right _
          (iteratedExp_mono_right 9 (by rw [hm]; omega)))⟩
  -- the closed components are dropped
  obtain ⟨In, hIn, hInlake⟩ := exists_isInside_of_discsRetreat hd hVd h hinj hmand hembd hirrd hY
    hman hy hπ₁ hnull₁ hx hR ht hmap
  have hne : ∀ p, ((h.numbersPattern hx).arc p).1 ≠ p.1 :=
    (isArcSystem_triangleArc h.next_next_next_simplicialComplex (h.edgePoints_eq x)
      h.next_simplicialComplex_ne).dart_ne
  obtain ⟨hk, f', π', θ, τ', hrel⟩ := hmap.exists_drop hC ht hne hIn hπ hrev hX hedge hrefl hmono
    (hmark.fill_stillFaces hfill)
  have hO : ∀ (t : Fin (tetraList d).length) (z : stdSimplex ℝ (Fin 4)),
      placeMap (fun t => Vd t ∘ σ t) t z ∈ tetrahedraSpace d := fun t z => by
    obtain ⟨l, hl, hlt⟩ := hmem t
    refine NormalSurfaces.Conjugacy.mem_tetrahedraSpace.2
      ⟨l, hl, LowDimensionalTopology.Tower.placeMap_mem_stdSimplex t z.2, fun i hi =>
        placeMap_apply_of_notMem t _ fun b e => hi ?_⟩
    rw [← e]
    exact hlt _
  obtain ⟨x', hx', hpart, hret⟩ := exists_keptNumbers hx hlink hC hinj ht hO hR hk
  set keep := fun p => ¬ (h.numbersPattern hx).IsDropped In p
  set B₁ := PatternedComplex.Pattern.dropBound Φ (Fintype.card (Point (h.numbersPattern hx).count) +
    m + s + A + (6 * (3 * preimageBound Φ m s A + 3) * (trackingBound m T 2000 s + 2) +
      (trackingBound m T 2000 s + 1) * A + s * (trackingBound m T 2000 s + 1) + 6) + 8)
  obtain ⟨u, r', τ'', hu, hrel', hlake', hreach, hcard'⟩ :
      ∃ (u : Point (h.numbersPattern hx').count → Bool)
        (r' : Point (h.numbersPattern hx').count → Fin (dY.1 + 1) × Fin (dY.1 + 1))
        (τ'' : Point (h.numbersPattern hx').count → List (Fin (dY.1 + 1))),
        (h.numbersPattern hx').IsCoorientation u ∧
        (h.numbersPattern hx').IsRelativeSplitMap (stillFaces (listFace dY)) (IsCrossed V y) pos
          f₀ π₀ B₁ f' π' θ u r' τ'' ∧
        (∀ e, h.simplicialComplex.kind e ≠ .glued → (h.numbersPattern hx').count e ≤ 1) ∧
        (∀ p, ∃ q, Relation.ReflTransGen (h.numbersPattern hx').SurfaceStep p q ∧
          h.simplicialComplex.kind q.1 ≠ .glued) ∧
        Fintype.card (Point (h.numbersPattern hx').count) ≤
          Fintype.card (Point (h.numbersPattern hx).count) := by
    rw [← hpart]
    refine ⟨_, _, τ', ht.part hk, hrel, fun e he =>
      ((Finset.card_le_univ (Pattern.keptNumbers keep e)).trans
        (Fintype.card_fin _).le).trans (hlake₁ e he), fun p => ?_,
      Fintype.card_le_of_injective _ (Pattern.oldPoint_injective keep)⟩
    obtain ⟨q₀, hq₀, hq₀e⟩ : ∃ q, Relation.ReflTransGen (h.numbersPattern hx).SurfaceStep
        (Pattern.oldPoint keep p) q ∧ h.simplicialComplex.kind q.1 ≠ .glued := by
      by_contra hcon
      push Not at hcon
      exact Pattern.keep_oldPoint keep p (hInlake _ hcon)
    suffices ∀ q', Relation.ReflTransGen (h.numbersPattern hx).SurfaceStep
          (Pattern.oldPoint keep p) q' →
        ∃ q, Pattern.oldPoint keep q = q' ∧
          Relation.ReflTransGen (PatternedComplex.Pattern.part hk).SurfaceStep p q by
      obtain ⟨q, rfl, hq⟩ := this _ hq₀
      exact ⟨q, hq, hq₀e⟩
    intro q' hq'
    induction hq' with
    | refl => exact ⟨p, rfl, .refl⟩
    | tail _ hstep ih =>
      obtain ⟨q, rfl, hq⟩ := ih
      rcases hstep with rfl | rfl | rfl
      · exact ⟨_, Pattern.oldPoint_partArc hk q, hq.tail (Or.inl rfl)⟩
      · exact ⟨_, Pattern.oldPoint_flipPoint hk q, hq.tail (Or.inr (Or.inl rfl))⟩
      · exact ⟨_, Pattern.oldPoint_gluePoint hk q, hq.tail (Or.inr (Or.inr rfl))⟩
  -- the points on the frontier go straight
  obtain ⟨r₃, τ₃, hrel₃, hone, hstr⟩ := hrel'.exists_straight_lakes hX hedge hrefl hmono
    (hmark.fill_stillFaces hfill) hside' fun e he => ⟨hlake' e he, hlake e he⟩
  have hcrossed : ∀ e, h.simplicialComplex.kind e ≠ .glued →
      ((h.numbersPattern hx').count e = 1 ↔ IsCrossed V y
        (f (Vd (dartEquiv h e).1 (σ (dartEquiv h e).1 (dartEquiv h e).2.1)))
        (f (Vd (dartEquiv h e).1 (σ (dartEquiv h e).1 (far (dartEquiv h e).2))))) := fun e he => by
    rw [← (hends e).1, ← (hends e).2]
    exact hone e he
  obtain ⟨hcar, hcount, harc⟩ := carriesPattern_numbersPattern (h := h) hx'
  -- every component meets the frontier
  have hmeet : ∀ z ∈ placedBand (fun t => Vd t ∘ σ t) x' {0},
      (connectedComponentIn (placedBand (fun t => Vd t ∘ σ t) x' {0}) z ∩
        P ⁻¹' frontier X).Nonempty := fun z hz =>
    connectedComponentIn_meets hx' hu (fun p => by
      obtain ⟨q, hq, hqe⟩ := hreach p
      refine ⟨q, hq, hlakeX q.1 hqe _ (hO _ ⟨_, (h.pointSpot_mem q).1⟩) fun i hi => ?_⟩
      obtain ⟨c, hc⟩ : ∃ c, (Vd (dartEquiv h q.1).1 ∘ σ (dartEquiv h q.1).1) c = i := by
        by_contra hcon
        push Not at hcon
        exact hi (placeMap_apply_of_notMem _ _ hcon)
      refine ⟨c, fun e => hi ?_, hc⟩
      rw [← hc]
      refine (placeMap_apply_label hx'.label_injective _ _ _).trans ?_
      rw [e]
      exact (h.pointSpot_mem q).2) hz
  -- the gaps at the frontier
  have hgaps : ∀ t i i', P ((1 / 2 : ℝ) • Pi.single ((Vd t ∘ σ t) i) 1 +
        (1 / 2 : ℝ) • Pi.single ((Vd t ∘ σ t) i') 1) ∈ frontier X →
      edgeGaps x' t i i' ≤ 2 ∧
        (edgeGaps x' t i i' = 2 ↔
          IsCrossed V y (f ((Vd t ∘ σ t) i)) (f ((Vd t ∘ σ t) i'))) := fun t i i' hP => by
    refine edgeGaps_of_frontier_darts hx' (Q := fun a b => IsCrossed V y (f a) (f b))
      (fun _ _ => hmark.symm) (fun a => hmark.irrefl (f a))
      (fun e he => ⟨hlake' e he, hcrossed e he⟩) fun _ => ?_
    obtain ⟨l, hl, hlt⟩ := hmem t
    obtain ⟨e, he, hsupp⟩ := hXlake _ (midpoint_mem_tetrahedraSpace hl (hlt _) (hlt _)) hP
    exact ⟨e, he, hsupp _ (midpoint_apply_ne_zero_iff.2 (Or.inl rfl)),
      hsupp _ (midpoint_apply_ne_zero_iff.2 (Or.inr rfl))⟩
  have hsigns : ∃ ν, NormalSurfaces.Haken.Hierarchy.IsEdgeSideChoice
      (fun t => Vd t ∘ σ t) x' ν := by
    obtain ⟨σ', hσ'⟩ := h.exists_sideSign_eq hx' hu
    exact ⟨_, h.isEdgeSideChoice_of_sideSign hlink hx' (hσ' ▸ hu)⟩
  obtain ⟨x₀, d₁, L₁, q, f₁, ρ, hcut⟩ := exists_isPulledCut_of_splitMap
    hmark hmono hfill hedge₀ hπ₁ he₁ hd (pos_iff_ne_zero.2 hlen₀)
    hVd (fun _ _ => rfl) h hinj hC hcar (fun t => sum_le_card_point hx' t) hcount harc hu hrel₃
    hXlake
    (fun e he => ⟨hlake' e he, hcrossed e he, by
      rw [← (hends e).1, ← (hends e).2]; exact hlake e he⟩)
    (fun p hp => by
      obtain ⟨h₁, h₂⟩ := hstr p hp
      simp only [f₀, (hends p.1).1, (hends p.1).2] at h₁ h₂
      refine ⟨h₁, ?_⟩
      rw [h₂]
      exact .refl _ _)
    hgaps hmeet hsigns hret
  refine ⟨Vd, x₀, d₁, L₁, q, f₁, ρ, hcut.mono ?_⟩
  exact pulledNumeral_le hΦ hp.card_tetraList_le hp.card_label_le
    (show m ≤ 12 * s by
      have : m = (tetraList d).length * 12 := rfl
      have := hp.card_tetraList_le
      omega) hA hT rfl rfl rfl rfl hcard hcard'

end LowDimensionalTopology.Tower
