/-
The vertices of a refinement, for vectors that come from the edges.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Subdivision.SubdividedFrame

/-!
# The values at the vertices of a refinement

With vectors taken from the edges around the pieces, a vertex of the complex keeps its value in the
refinement, and a new vertex pairs a vector of the piece after it with one of the piece before it.

## Main results

* `Geometry.SimplicialComplex.IsSurfaceRefinement.exists_node_vertex`
* `Geometry.SimplicialComplex.IsSurfaceRefinement.exists_node_inner`
-/

open CategoryTheory MonoidalCategory TensorCat TensorCat.Shadow TensorNetwork Set Canon

noncomputable section

namespace Geometry.SimplicialComplex

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C] {k : Type w} [Field k] [Linear k C]
  {ι : Type*} {V : ι → C} {r : ι → k} {θ : 𝟭 C ≅ 𝟭 C}

/-- A relisting of equal listings. -/
theorem relist_of_eq {E : Type*} [DecidableEq E] (leg : E → ι × Bool)
    {p q : Fin 3 → E} (e : p = q)
    (f : multiplicitySpace V (leg (p 0)) (leg (p 1)) (leg (p 2))) :
    relist k V r leg p q f = recast V f := by
  subst e
  rw [relist_self, recast_self]

/-- The pairing of vectors moved to equal legs. -/
theorem multiplicityPairing_congr {x y z x' y' z' a b c a' b' c' : ι × Bool} (hx : x' = x)
    (hy : y' = y) (hz : z' = z) (ha : a' = a) (hb : b' = b) (hc : c' = c)
    (f : multiplicitySpace V x y z) (g : multiplicitySpace V a b c) :
    multiplicityPairing k θ V (recast V f : multiplicitySpace V x' y' z')
        (recast V (recast V g : multiplicitySpace V a' b' c')) =
      multiplicityPairing k θ V f (recast V g) := by
  subst hx hy hz ha hb hc
  rw [recast_self, recast_self]

/-- The symbol of vectors moved to equal legs. -/
theorem normalisedSixJ_congr {lg lg' : Fin 4 → Fin 3 → ι × Bool} (e : ∀ p i, lg' p i = lg p i)
    (v : ∀ p, multiplicitySpace V (lg p 0) (lg p 1) (lg p 2))
    (v' : ∀ p, multiplicitySpace V (lg' p 0) (lg' p 1) (lg' p 2)) (hv : ∀ p, v' p = recast V (v p)) :
    normalisedSixJ k θ V (a := lg' 0 0) (b := lg' 0 1) (c := lg' 0 2) (d := lg' 1 1)
        (e := lg' 1 2) (f := lg' 2 1) (v' 0) (recast V (v' 1)) (recast V (v' 2))
        (recast V (v' 3)) =
      normalisedSixJ k θ V (a := lg 0 0) (b := lg 0 1) (c := lg 0 2) (d := lg 1 1) (e := lg 1 2)
        (f := lg 2 1) (v 0) (recast V (v 1)) (recast V (v 2)) (recast V (v 3)) := by
  obtain rfl : lg' = lg := funext fun p => funext (e p)
  simp only [hv, recast_self]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T' T : SimplicialComplex ℝ E} {ε : T.RegionOrientation} {ε' : T'.RegionOrientation}
  {col col' : Finset E → ι} (h : IsSurfaceRefinement T' T) (F : T.GermFrame)

namespace IsSurfaceRefinement

/-- The edge around a piece, from its first end. -/
def pieceEdge (e : FirstEnds (h.subdividedFrame F)) : FirstEnds F :=
  ⟨carrierEnds T' T e.1.1 e.1.2, by
    obtain ⟨u, v, huv, hp⟩ := h.isSingularEdge_iff_piece.1 e.2.1
    exact hp.carrierEnds_eq.symm ▸ huv, e.2.2⟩

/-- A piece lies on its edge. -/
theorem isPiece_pieceEdge (e : FirstEnds (h.subdividedFrame F)) :
    IsPiece T' T e.1.1 e.1.2 (h.pieceEdge F e).1.1 (h.pieceEdge F e).1.2 := by
  obtain ⟨u, v, -, hp⟩ := h.isSingularEdge_iff_piece.1 e.2.1
  show IsPiece T' T _ _ (carrierEnds T' T e.1.1 e.1.2).1 (carrierEnds T' T e.1.1 e.1.2).2
  rw [hp.carrierEnds_eq]
  exact hp

/-- The sides of a piece at its first end. -/
theorem side_pieceEdge (e : FirstEnds (h.subdividedFrame F)) (i : Fin 3) :
    (h.subdividedFrame F).side e.1.1 e.1.2 i =
      apex T' e.1.1 e.1.2 (h.pieceEdge F e).1.1 (h.pieceEdge F e).1.2
        (F.side (h.pieceEdge F e).1.1 (h.pieceEdge F e).1.2 i) := by
  have hp := h.isPiece_pieceEdge F e
  show apex T' _ _ _ _ (germListing F T' e.1.1 e.1.2 i) = _
  rw [germListing_first F hp (h.pieceEdge F e).2.2, hp.carrierEnds_eq]

/-- Every edge has a piece. -/
theorem pieceEdge_surjective : Function.Surjective (h.pieceEdge F) := by
  rintro ⟨⟨u, v⟩, huv, hF⟩
  have hu : ({u} : Finset E) ∈ T.faces :=
    T.down_closed huv.pair_mem (by simp) (Finset.singleton_nonempty u)
  have hp := h.nextPoint_spec huv.pair_mem (h.singleton_mem hu)
    (subset_convexHull ℝ _ (by simp)) huv.1
  have hF' : (h.subdividedFrame F).isFirst u (nextPoint T' T u v u) := by
    show F.isFirst _ _
    rw [hp.carrierEnds_eq]
    exact hF
  exact ⟨⟨(u, nextPoint T' T u v u), h.isSingularEdge_iff_piece.2 ⟨u, v, huv, hp⟩, hF'⟩,
    Subtype.ext hp.carrierEnds_eq⟩

variable (hε : IsInducedOrientation ε ε')
  (hcolour : ∀ r ∈ T'.faces, r.card = 3 → ∀ t ∈ T.faces,
    (r : Set E) ⊆ convexHull ℝ (t : Set E) → col' r = col t)

include hε hcolour

/-- The legs of a piece at its first end. -/
theorem germLeg_pieceEdge (e : FirstEnds (h.subdividedFrame F)) (i : Fin 3) :
    germLeg ε' col' e.1.1 e.1.2 ((h.subdividedFrame F).side e.1.1 e.1.2 i) =
      germLeg ε col (h.pieceEdge F e).1.1 (h.pieceEdge F e).1.2
        (F.side (h.pieceEdge F e).1.1 (h.pieceEdge F e).1.2 i) := by
  rw [h.side_pieceEdge F e, h.germLeg_apex hε hcolour (h.isPiece_pieceEdge F e)
    (F.isOrderedFace_side (h.pieceEdge F e).2.1 i)]

/-- A germ at a vertex has the vector of the germ of the edge around it. -/
theorem germVectorOf_vertex (u : ∀ d, firstSpace V ε F col d) (u' : ∀ d, secondSpace V ε F col d)
    {w v x : E} (hwv : T.IsSingularEdge w v) (hp : IsPiece T' T w x w v) :
    germVectorOf k V r ε' (h.subdividedFrame F) col' (fun e => recast V (u (h.pieceEdge F e)))
        (fun e => recast V (u' (h.pieceEdge F e))) w x =
      recast V (germVectorOf k V r ε F col u u' w v) := by
  have hwx : T'.IsSingularEdge w x := h.isSingularEdge_iff_piece.2 ⟨w, v, hwv, hp⟩
  have hG : (h.subdividedFrame F).isFirst w x ↔ F.isFirst w v := by
    show F.isFirst _ _ ↔ _
    rw [hp.carrierEnds_eq]
  by_cases hF : F.isFirst w v
  · have hd : h.pieceEdge F ⟨(w, x), hwx, hG.2 hF⟩ = ⟨(w, v), hwv, hF⟩ :=
      Subtype.ext hp.carrierEnds_eq
    simp only [germVectorOf, dif_pos (And.intro hwx (hG.2 hF)), dif_pos (And.intro hwv hF)]
    generalize h.pieceEdge F ⟨(w, x), hwx, hG.2 hF⟩ = d at hd
    subst hd
    rfl
  have hF' : F.isFirst v w := by
    by_contra h'
    exact hF ((F.isFirst_spec w v hwv).2 h')
  have hxw : T'.IsSingularEdge x w := hwx.symm
  have hG' : (h.subdividedFrame F).isFirst x w := by
    show F.isFirst _ _
    rw [hp.symm.carrierEnds_eq]
    exact hF'
  simp only [germVectorOf, hF, hG, and_false, dite_false, dif_pos (And.intro hxw hG'),
    dif_pos (And.intro hwv.symm hF')]
  have hd : h.pieceEdge F ⟨(x, w), hxw, hG'⟩ = ⟨(v, w), hwv.symm, hF'⟩ :=
    Subtype.ext hp.symm.carrierEnds_eq
  have hx : ∀ i, (h.subdividedFrame F).side x w i = apex T' x w v w (F.side v w i) := fun i => by
    show apex T' _ _ _ _ (germListing F T' x w i) = _
    rw [germListing_first F hp.symm hF', hp.symm.carrierEnds_eq]
  choose β hβ using fun i => F.side_mem_swap F hwv i
  have hord : ∀ i, T.IsOrderedFace ![w, v, F.side v w i] := fun i => by
    obtain ⟨g₁, g₂, g₃, gf⟩ := isOrderedFace_triple.1 (F.isOrderedFace_side hwv.symm i)
    exact isOrderedFace_triple.2 ⟨g₁.symm, g₃, g₂, Finset.insert_comm v w _ ▸ gf⟩
  have hw : ∀ i, (h.subdividedFrame F).side w x i = apex T' x w v w (F.side v w (β i)) := fun i => by
    show apex T' _ _ _ _ (germListing F T' w x i) = _
    rw [germListing_vertex F hp, hp.carrierEnds_eq, hβ,
      h.apex_symm hp (F.isOrderedFace_side hwv i)]
  have hl : (germLeg ε' col' w x ∘ fun i => apex T' x w v w (F.side v w i)) =
      germLeg ε col w v ∘ F.side v w := funext fun i => by
    simp only [Function.comp_apply]
    rw [h.apex_symm hp (hord i), h.germLeg_apex hε hcolour hp (hord i)]
  have hinj : Function.Injective fun i => apex T' x w v w (F.side v w i) := fun i j e =>
    (F.side_spec v w hwv.symm).1 (h.apex_inj hp.symm (F.isOrderedFace_side hwv.symm i)
      (F.isOrderedFace_side hwv.symm j) e)
  generalize h.pieceEdge F ⟨(x, w), hxw, hG'⟩ = d at hd
  subst hd
  rw [relist_names hinj _ (a := ![2, 1, 0]) (b := β)
      (funext fun i => by fin_cases i <;> simp [hx]) (funext fun i => hw i),
    relist_names (F.side_spec v w hwv.symm).1 _ (a := ![2, 1, 0]) (b := β)
      (funext fun i => by fin_cases i <;> simp) (funext fun i => (hβ i).symm)]
  have key : ∀ {L L' : Fin 3 → ι × Bool}, L' = L → ∀ {a b c x₀ x₁ x₂ : ι × Bool}
      (f : multiplicitySpace V a b c),
      (recast V (relist k V r L' ![2, 1, 0] β (recast V f)) : multiplicitySpace V x₀ x₁ x₂) =
        recast V (relist k V r L ![2, 1, 0] β (recast V f)) := by
    rintro L L' rfl a b c x₀ x₁ x₂ f
    rfl
  have hs := fun i => (germLeg_swap ε' col' ((h.subdividedFrame F).isOrderedFace_side hxw i)).symm
  have hs' := fun i => (germLeg_swap ε col (F.isOrderedFace_side hwv.symm i)).symm
  have hg : ∀ i, germLeg ε col v w (F.side v w i) =
      germLeg ε' col' x w ((h.subdividedFrame F).side x w i) := fun i => by
    rw [hx, h.germLeg_apex hε hcolour hp.symm (F.isOrderedFace_side hwv.symm i)]
  rw [key hl]
  refine Eq.trans ?_ (recast_recast (by simp [hβ]) (by simp [hβ]) (by simp [hβ]) _).symm
  refine congrArg (recast V) (congrArg _ ?_)
  exact (recast_recast (hs 2) (hs 1) (hs 0) _).trans
    ((recast_recast (congrArg negLeg (hg 2)) (congrArg negLeg (hg 1)) (congrArg negLeg (hg 0))
      _).trans (recast_recast (hs' 2) (hs' 1) (hs' 0) _).symm)

/-- A vertex keeps its value. -/
theorem exists_node_vertex (u : ∀ d, firstSpace V ε F col d) (u' : ∀ d, secondSpace V ε F col d)
    (n : Nodes T) : ∃ n' : Nodes T', nodePoint n' = nodePoint n ∧
      nodeValue k θ V ε' (h.subdividedFrame F) col'
          (germVectorOf k V r ε' (h.subdividedFrame F) col'
            (fun e => recast V (u (h.pieceEdge F e))) fun e => recast V (u' (h.pieceEdge F e))) n' =
        nodeValue k θ V ε F col (germVectorOf k V r ε F col u u') n := by
  have hne : (T.branches (nodePoint n)).Nonempty := by
    rcases n with ⟨w, hw⟩ | ⟨w, hw⟩ <;>
      exact Set.nonempty_of_ncard_ne_zero (show (T.branches w).ncard ≠ 0 by omega)
  obtain ⟨v, hv⟩ := hne
  have hwT : ({nodePoint n} : Finset E) ∈ T.faces :=
    T.down_closed (IsSingularEdge.pair_mem hv) (by simp) (Finset.singleton_nonempty _)
  have hp : ∀ z, T.IsSingularEdge (nodePoint n) z →
      IsPiece T' T (nodePoint n) (nextPoint T' T (nodePoint n) z (nodePoint n)) (nodePoint n) z :=
    fun z hz => h.nextPoint_spec hz.pair_mem (h.singleton_mem hwT)
      (subset_convexHull ℝ _ (by simp)) hz.1
  have hleg : ∀ z (hz : T.IsSingularEdge (nodePoint n) z) i,
      germLeg ε' col' (nodePoint n) (nextPoint T' T (nodePoint n) z (nodePoint n))
          ((h.subdividedFrame F).side (nodePoint n) (nextPoint T' T (nodePoint n) z (nodePoint n)) i) =
        germLeg ε col (nodePoint n) z (F.side (nodePoint n) z i) := fun z hz i => by
    show germLeg ε' col' _ _ (apex T' _ _ _ _ (germListing F T' _ _ i)) = _
    rw [germListing_vertex F (hp z hz), (hp z hz).carrierEnds_eq,
      h.germLeg_apex hε hcolour (hp z hz) (F.isOrderedFace_side hz i)]
  rcases n with ⟨w, hw⟩ | ⟨w, hw⟩ <;> simp only [nodePoint] at hwT hp hleg
  · refine ⟨.inl ⟨w, (h.ncard_branches_vertex hwT).trans hw⟩, rfl, ?_⟩
    have hs : ∀ i, T.IsSingularEdge w (F.pairNumbering w i) := fun i =>
      (F.pair_spec w hw).1.subset ⟨i, rfl⟩
    have hpn : ∀ i, (h.subdividedFrame F).pairNumbering w i =
        nextPoint T' T w (F.pairNumbering w i) w := fun i => if_pos hwT
    simp only [nodeValue]
    set vec' := germVectorOf k V r ε' (h.subdividedFrame F) col'
      (fun e => recast V (u (h.pieceEdge F e))) fun e => recast V (u' (h.pieceEdge F e))
    have move : ∀ {a b}, (h.subdividedFrame F).pairNumbering w 0 = a →
        (h.subdividedFrame F).pairNumbering w 1 = b →
          pairValueOf k θ V ε' (h.subdividedFrame F) col' vec' w =
            multiplicityPairing k θ V (vec' w a) (recast V (vec' w b)) := by
      rintro a b rfl rfl
      rfl
    rw [move (hpn 0) (hpn 1)]
    simp only [vec']
    rw [h.germVectorOf_vertex F hε hcolour u u' (hs 0) (hp _ (hs 0)),
      h.germVectorOf_vertex F hε hcolour u u' (hs 1) (hp _ (hs 1))]
    exact multiplicityPairing_congr (hleg _ (hs 0) 0) (hleg _ (hs 0) 1) (hleg _ (hs 0) 2)
      (hleg _ (hs 1) 0) (hleg _ (hs 1) 1) (hleg _ (hs 1) 2) _ _
  · refine ⟨.inr ⟨w, (h.ncard_branches_vertex hwT).trans hw⟩, rfl, ?_⟩
    have hs : ∀ i, T.IsSingularEdge w (F.quadNumbering w i) := fun i =>
      (F.quad_spec w hw).1.subset ⟨i, rfl⟩
    exact normalisedSixJ_congr (k := k) (θ := θ)
      (lg := fun p i => germLeg ε col w (F.quadNumbering w p) (F.side w (F.quadNumbering w p) i))
      (lg' := fun p i => germLeg ε' col' w ((h.subdividedFrame F).quadNumbering w p)
        ((h.subdividedFrame F).side w ((h.subdividedFrame F).quadNumbering w p) i))
      (fun p i => hleg _ (hs p) i) (fun p => germVectorOf k V r ε F col u u' w (F.quadNumbering w p))
      _ fun p => h.germVectorOf_vertex F hε hcolour u u' (hs p) (hp _ (hs p))

/-- A new vertex pairs the piece after it with the piece before it. -/
theorem exists_node_inner (u : ∀ e, firstSpace V ε F col (h.pieceEdge F e))
    (u' : ∀ e, secondSpace V ε F col (h.pieceEdge F e)) (e : FirstEnds (h.subdividedFrame F))
    (he : ({e.1.1} : Finset E) ∉ T.faces) :
    ∃ (n : Nodes T') (e₀ : FirstEnds (h.subdividedFrame F)), nodePoint n = e.1.1 ∧
      e₀.1.2 = e.1.1 ∧ ∃ hd : h.pieceEdge F e₀ = h.pieceEdge F e,
        nodeValue k θ V ε' (h.subdividedFrame F) col'
            (germVectorOf k V r ε' (h.subdividedFrame F) col' (fun e => recast V (u e))
              fun e => recast V (u' e)) n =
          multiplicityPairing k θ V (u e) (hd ▸ u' e₀) := by
  obtain ⟨⟨w, x⟩, hwx, hG⟩ := e
  dsimp only at he ⊢
  obtain ⟨a, b, hab, hF, hwa, hwb, hp, hp', epn, hbr⟩ := h.pieceNumbering_inner F ⟨x, hwx⟩ he
  set x₁ := nextPoint T' T a b w
  set x₀ := nextPoint T' T b a w
  have hne : x₁ ≠ x₀ := fun e => hab.1 (hp.ends_eq (e ▸ hp')).1
  obtain rfl : x = x₁ := by
    rcases hbr.subset hwx with rfl | rfl
    · rfl
    · refine absurd ?_ ((F.isFirst_spec a b hab).1 hF)
      have := hG
      rwa [show (h.subdividedFrame F).isFirst w x₀ ↔ F.isFirst b a by
        show F.isFirst _ _ ↔ _; rw [hp'.carrierEnds_eq]] at this
  have hx₀ : T'.IsSingularEdge x₀ w :=
    h.isSingularEdge_iff_piece.2 ⟨a, b, hab, hp'.symm⟩
  have hG₀ : (h.subdividedFrame F).isFirst x₀ w := by
    show F.isFirst _ _
    rw [hp'.symm.carrierEnds_eq]
    exact hF
  have hd : h.pieceEdge F ⟨(x₀, w), hx₀, hG₀⟩ = h.pieceEdge F ⟨(w, x₁), hwx, hG⟩ :=
    Subtype.ext (hp'.symm.carrierEnds_eq.trans hp.carrierEnds_eq.symm)
  refine ⟨.inl ⟨w, by rw [hbr, Set.ncard_pair hne]⟩, ⟨(x₀, w), hx₀, hG₀⟩, rfl, rfl, hd, ?_⟩
  simp only [nodeValue]
  set vec := germVectorOf k V r ε' (h.subdividedFrame F) col' (fun e => recast V (u e))
    fun e => recast V (u' e) with hvec
  have move : ∀ {a b}, (h.subdividedFrame F).pairNumbering w 0 = a →
      (h.subdividedFrame F).pairNumbering w 1 = b →
        pairValueOf k θ V ε' (h.subdividedFrame F) col' vec w =
          multiplicityPairing k θ V (vec w a) (recast V (vec w b)) := by
    rintro a b rfl rfl
    rfl
  rw [move (a := x₁) (b := x₀) (congrFun epn 0) (congrFun epn 1)]
  have hrev : (h.subdividedFrame F).side w x₀ =
      ![(h.subdividedFrame F).side x₀ w 2, (h.subdividedFrame F).side x₀ w 1,
        (h.subdividedFrame F).side x₀ w 0] := by
    have hz : ∀ i, (h.subdividedFrame F).side w x₀ i = apex T' x₀ w a b (F.side a b i.rev) ∧
        (h.subdividedFrame F).side x₀ w i = apex T' x₀ w a b (F.side a b i) := fun i => by
      refine ⟨?_, ?_⟩
      · show apex T' _ _ _ _ (germListing F T' w x₀ i) = _
        rw [germListing_second F hp' hwb ((F.isFirst_spec a b hab).1 hF), hp'.carrierEnds_eq]
        exact h.apex_symm hp'.symm (F.isOrderedFace_side hab i.rev)
      · show apex T' _ _ _ _ (germListing F T' x₀ w i) = _
        rw [germListing_first F hp'.symm hF, hp'.symm.carrierEnds_eq]
    funext i
    fin_cases i <;> simp [hz, Fin.rev]
  have hsw := fun i => germLeg_swap ε' col' ((h.subdividedFrame F).isOrderedFace_side hx₀ i)
  have hnot : ¬((h.subdividedFrame F).isFirst w x₀) :=
    ((h.subdividedFrame F).isFirst_spec x₀ w hx₀).1 hG₀
  simp only [hvec, germVectorOf, dif_pos (And.intro hwx hG), hnot, and_false, dite_false,
    dif_pos (And.intro hx₀ hG₀)]
  have hl₁ := h.germLeg_pieceEdge F hε hcolour ⟨(w, x₁), hwx, hG⟩
  have hl₀ := h.germLeg_pieceEdge F hε hcolour ⟨(x₀, w), hx₀, hG₀⟩
  rw [relist_of_eq _ hrev.symm]
  refine Eq.trans (congrArg (multiplicityPairing k θ V _) (congrArg (recast V)
    ((recast_recast (hsw 2).symm (hsw 1).symm (hsw 0).symm _).trans
      (recast_recast (congrArg negLeg (hl₀ 2).symm) (congrArg negLeg (hl₀ 1).symm)
        (congrArg negLeg (hl₀ 0).symm) _)))) ?_
  have move' : ∀ {d₀ d : FirstEnds F} (hd : d₀ = d) (f : firstSpace V ε F col d)
      (g : secondSpace V ε F col d₀) {x y z a b c : ι × Bool},
      x = germLeg ε col d.1.1 d.1.2 (F.side d.1.1 d.1.2 0) →
      y = germLeg ε col d.1.1 d.1.2 (F.side d.1.1 d.1.2 1) →
      z = germLeg ε col d.1.1 d.1.2 (F.side d.1.1 d.1.2 2) →
      a = negLeg (germLeg ε col d₀.1.1 d₀.1.2 (F.side d₀.1.1 d₀.1.2 2)) →
      b = negLeg (germLeg ε col d₀.1.1 d₀.1.2 (F.side d₀.1.1 d₀.1.2 1)) →
      c = negLeg (germLeg ε col d₀.1.1 d₀.1.2 (F.side d₀.1.1 d₀.1.2 0)) →
      multiplicityPairing k θ V (recast V f : multiplicitySpace V x y z)
          (recast V (recast V g : multiplicitySpace V a b c)) =
        multiplicityPairing k θ V f (hd ▸ g) := by
    rintro d₀ d rfl f g x y z a b c hx hy hz ha hb hc
    rw [multiplicityPairing_congr hx hy hz ha hb hc]
    exact congrArg _ (recast_self V g)
  have hm : ∀ i, germLeg ε' col' w x₀ ((h.subdividedFrame F).side x₀ w i) = _ := fun i =>
    (hsw i).trans (congrArg negLeg (hl₀ i))
  exact move' hd (u _) (u' _) (hl₁ 0) (hl₁ 1) (hl₁ 2)
    ((congrArg (germLeg ε' col' w x₀) (congrFun hrev 0)).trans (hm 2))
    ((congrArg (germLeg ε' col' w x₀) (congrFun hrev 1)).trans (hm 1))
    ((congrArg (germLeg ε' col' w x₀) (congrFun hrev 2)).trans (hm 0))

end IsSurfaceRefinement

end Geometry.SimplicialComplex

end
