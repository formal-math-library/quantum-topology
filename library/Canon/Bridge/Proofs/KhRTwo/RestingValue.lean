/-
The formal value of a cobordism that rests outside a disc.
-/
import Canon.Bridge.Proofs.KhRTwo.CutStates
import Canon.Bridge.Proofs.KhRTwo.OutsideEquiv
import Canon.Bridge.Proofs.KhRTwo.Over
import Canon.Bridge.Proofs.KhRTwo.PieceColours
import Canon.Bridge.Proofs.LevineZemke.CarriedDots
import Canon.Lasagna.SphereProduct.Proofs.CapCup.SaddleColumn

/-!
# The value of a cobordism that rests outside a disc

Whatever a cobordism between drawn links does over a disc, if it rests outside then its formal
value is that of a map over the disc and identities at the crossings outside.  So on labelled states
this value keeps what lies outside.

## Main definitions

* `KhRTwo.cutMap`: the map of the two cuts given by a map over the disc.

## Main results

* `KhRTwo.exists_isFormalValue_map`: it is the value for some map over the disc.
* `KhRTwo.exists_isFormalValue_keepsOutside`: the value of a cobordism that rests outside a disc.
* `KhRTwo.exists_isFormalValue_mirror`: the value of the mirror image of such a cobordism.
-/

noncomputable section

open CategoryTheory Set
open Canon Canon.BarNatan Canon.LinkCobordism Canon.LinkHomology
open FurtherProofs.LasagnaAlgebra (mem_carrier_mirror mirrorCobordism)
open FoamCat (DrawnLink planeProj)

namespace KhRTwo

variable {X Y : DrawnDiagram} {T : LinkCobordism X.link Y.link} {c : ℝ × ℝ} {r : ℝ}
  (hcol : T.IsColumn c r 0 1)
  (hrest : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (x 0, x 1) ∉ openRoundDisc c r →
    ((x, t) ∈ T.carrier ↔ x ∈ X.link.image))
  (K : T.ColumnCut c r 0 1 X.drawing Y.drawing)

/-- The map of the two cuts given by a map over the disc. -/
abbrev cutMap (f : K.discBracket ⟶ K.discBracket') : drawnBracket X ⟶ drawnBracket Y :=
  K.cut.map K.cut' X.drawing.isPlanar_ofLinkDiagram Y.drawing.isPlanar_ofLinkDiagram
    (slotFamily (hT := K.isPlanar) (hT' := K.isPlanar') K.discHole f)

include hcol hrest in
/-- **The value of a resting column** is the map of its cuts given by a map over the disc. -/
theorem exists_isFormalValue_map :
    ∃ f : K.discBracket ⟶ K.discBracket', T.IsFormalValue X.drawing Y.drawing (K.map f) := by
  obtain ⟨ε, hε, hnear⟩ := K.exists_nearby_motion hcol hrest
  obtain ⟨φ, hφ⟩ := T.exists_isFormalValue X.drawing Y.drawing
  obtain ⟨v, G, hv, hG, hfine, hval⟩ := StatementNotions.exists_isFine_hasValue hφ hε
  obtain ⟨hcolG, M, hplane, hspace, hcircle⟩ := hnear v hv G hG.carrier_eq (by
    rintro t (rfl | rfl) z
    · exact Set.ext_iff.1 (G.slice_zero.1.trans T.slice_zero.1.symm) z
    · exact Set.ext_iff.1 (G.slice_one.1.trans T.slice_one.1.symm) z)
  let K' : G.ColumnCut c r 0 1 X.drawing Y.drawing := K.withMotion M hplane hspace hcircle
  obtain ⟨δ, hδ, hinner⟩ := hcolG.exists_small_inner hfine
  obtain ⟨ψ, hψ⟩ := hfine.hasSmallValues δ 0 hδ 0 1 X Y zero_le_one (fun _ => subset_rfl)
    G.slice_zero G.slice_one
  obtain rfl := StatementNotions.value_unique hfine hval hψ
  obtain ⟨f, -, hmap⟩ := K'.exists_disc_map (P := G.IsSmallColumn δ 0) hcolG G.slice_zero
    G.slice_one (fun _ _ _ => True) (fun _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun hP hr has htb => hinner hP hr has htb) hψ
  exact ⟨f, hmap ▸ hφ⟩

include hcol hrest in
/-- The second link of a resting column is cut along the pieces of the first. -/
theorem isCutBy_of_resting :
    Y.drawing.IsCutBy (PictureRegion.ofDisc (0, 0) K.largeRadius c r K.outside) K.hole K.circle
      K.point' K.ends' K.innerCircle' K.cut' := by
  obtain ⟨hplane, hspace, hcircle⟩ := K.motion_rigid hcol hrest
  have hR : (PictureRegion.ofDisc (0, 0) K.largeRadius c r K.outside).map K.motion.planeMap =
      PictureRegion.ofDisc (0, 0) K.largeRadius c r K.outside := by
    refine congrArg (fun H => ((0, 0), K.largeRadius, H)) (funext fun i => ?_)
    induction i using Fin.addCases with
    | left z => simp [PictureRegion.ofDisc, PictureHole.map]
    | right x => simp [PictureRegion.ofDisc, PictureHole.map, hplane]
  have hH : (fun i j => Prod.map K.motion.spaceMap id (K.hole i j)) = K.hole :=
    funext₂ fun i j => Prod.ext (hspace i j) rfl
  have h : Y.drawing.IsCutBy _ _ _ _ _ _ K.cut' :=
    ⟨K.isPiece', K.isFilling', K.crossingPoint_cut', K.circleSet_cut'⟩
  rwa [hR, hH, funext hcircle] at h

/-- The crossings of the filling of a hole lie over the hole. -/
theorem point_mem_carrier {L : Canon.Link} {k : ℕ} {H : PictureHole} {e : Fin k → PictureEnd}
    {P : VirtualTangleDiagram k} {point : Fin P.numCrossings → ℝ × ℝ}
    {ends : Fin P.numCrossings → Fin 4 → PictureEnd}
    {circle : Fin P.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
    (h : L.IsFilling H e P point ends circle) (a : Fin P.numCrossings) : point a ∈ H.carrier := by
  rcases h.refines with ⟨o, ρ, rfl, hp⟩ | ⟨hk, -⟩
  · exact le_of_lt (α := ℝ) (hp.proper.2.2.1 a (mem_singleton _))
  · rw [← hk.hole_eq a]
    exact mem_singleton _

include hcol hrest in
/-- It joins only states that agree at the crossings outside the disc. -/
theorem exists_state_of_cutMap (f : K.discBracket ⟶ K.discBracket') {R : Type*} [CommRing R]
    {v : Chains R X.diagram} {g' : KhovanovGenerator Y.diagram.toUnorientedDiagram}
    (hv : formalChains R (cutMap K f) v g' ≠ 0) :
    ∃ g, v g ≠ 0 ∧ ∀ x x', X.drawing.crossingPoint x ∉ roundDisc c r →
      Y.drawing.crossingPoint x' = X.drawing.crossingPoint x → (x ∈ g.state ↔ x' ∈ g'.state) := by
  obtain ⟨g, hg, hst⟩ := K.cut.exists_of_formalChains_map_ne_zero K.cut' K.isPlanar K.isPlanar'
    (fun _ => K.tangle_eq_of_ne) f hv
  refine ⟨g, hg, fun x x' hx hx' => ?_⟩
  obtain ⟨⟨i, a⟩, rfl⟩ := K.cut.crossing.surjective x
  have hcar := point_mem_carrier (K.isFilling i) a
  rw [K.crossingPoint_cut] at hx hx'
  by_cases hi : i = K.discHole
  · subst hi
    rw [K.hole_discHole.1] at hcar
    exact absurd hcar hx
  obtain ⟨P, hP⟩ := K.hole_discHole.2 i hi
  refine (hst i hi a).trans (iff_of_eq (congrArg (· ∈ g'.state)
    (Y.drawing.crossingPoint_injective ?_)))
  have hcar' := point_mem_carrier ((isCutBy_of_resting hcol hrest K).isFilling i)
    (finCongr (congrArg (fun Q : VirtualTangleDiagram (K.numEnds i) => Q.numCrossings)
      (K.tangle_eq_of_ne hi)) a)
  rw [hP] at hcar hcar'
  exact (K.crossingPoint_cut' _ _).trans ((hcar' :).trans ((hcar :).symm.trans hx'.symm))

include K in
/-- A point of the first link off the disc, which is no crossing, lies over the piece outside. -/
theorem shadow_mem_interior {i : Fin X.link.numComponents} {s : ℝ}
    (hs : X.link.shadow i s ∉ roundDisc c r) (hd : ¬X.link.IsDoublePoint (i, s)) :
    X.link.shadow i s ∈ (PictureRegion.ofDisc (0, 0) K.largeRadius c r K.outside).interior := by
  refine ⟨X.drawing.shadow_mem_of_cut K.isPiece K.isFilling K.cut K.crossingPoint_cut
    K.circleSet_cut i s, fun hm => ?_⟩
  obtain ⟨h, hh⟩ := mem_iUnion.1 hm
  have hl := K.isPiece.isHoleList h
  induction h using Fin.addCases with
  | left z =>
    simp only [PictureRegion.ofDisc, PictureRegion.hole_mk, Fin.append_left] at hh
    exact hs hh
  | right x =>
    simp only [PictureRegion.ofDisc, PictureRegion.hole_mk, Fin.append_right] at hh hl
    obtain ⟨-, u, w, -, hu, hw, hlt, -⟩ := hl
    refine hd (Canon.Link.isDoublePoint_iff_curve_ne.2 ?_)
    by_cases he : X.link.curve u.1 u.2 = X.link.curve i s
    · exact ⟨w.1, w.2, fun e => hlt.ne (by rw [e, he]), hw.trans hh.symm⟩
    · exact ⟨u.1, u.2, he, hu.trans hh.symm⟩

/-- A link agrees with itself. -/
theorem agreesOn_self (L : Canon.Link) (Ω : Set (ℝ × ℝ)) : L.AgreesOn L Ω := by
  refine ⟨fun _ _ => Iff.rfl, fun i s _ j t h => ⟨1, one_pos, ?_⟩⟩
  obtain ⟨rfl, n, rfl⟩ := L.eq_imp _ _ _ _ h
  have hper : (fun u => L.curve j (u + n)) = L.curve j :=
    funext fun u => by simpa using (L.periodic j).int_mul n u
  rw [one_smul, ← deriv_comp_add_const, hper]

include hcol hrest in
/-- The map of the cuts commutes with the dots outside the disc. -/
theorem signedDot_comp_cutMap (hag : X.link.AgreesOn Y.link (openRoundDisc c r)ᶜ)
    (f : K.discBracket ⟶ K.discBracket') {y : ℝ × ℝ} (hy : y ∉ roundDisc c r)
    {q : MarkedPoint X.diagram.toUnorientedDiagram} {q' : MarkedPoint Y.diagram.toUnorientedDiagram}
    (hq : IsOver X q y) (hq' : IsOver Y q' y) (R : Type*) [CommRing R] :
    signedDot R Y q' ∘ₗ formalChains R (cutMap K f) =
      formalChains R (cutMap K f) ∘ₗ signedDot R X q := by
  obtain ⟨i, s, rfl, hd, -⟩ := id hq
  obtain ⟨z, hz⟩ := K.isPiece.exists_colour_eq (fun u => X.drawing.shadow_mem_of_cut K.isPiece
    K.isFilling K.cut K.crossingPoint_cut K.circleSet_cut i u) (shadow_mem_interior K hy hd)
  -- the point of the piece whose colour is that of the arc
  let w : K.code.FillSpot fun h => {_w : (K.tangle h).Spot // h ≠ K.discHole} :=
    z.elim (fun y => .inl (.inr (.inl y))) .inr
  obtain ⟨p, hp⟩ := K.cut.exists_spotColour_point (K.cut.outsideSpot w)
  obtain ⟨p', hp'⟩ := K.cut'.exists_spotColour_point
    (Cut.outsideSpot' (i₀ := K.discHole) (fun _ => K.tangle_eq_of_ne) K.cut' w)
  have h : IsOver X p (X.link.shadow i s) := ⟨i, s, rfl, hd, fun col circ hc => by
    rw [hz X.link _ (agreesOn_self X.link univ) (fun _ _ _ => mem_univ _) col circ hc,
      ← hp (markColour X col circ) _ (K.isCutBy.isSpotColour_cutColour hc (fun _ _ => rfl)
        fun _ => rfl)]
    cases z <;> rfl⟩
  have h' : IsOver Y p' (X.link.shadow i s) := by
    obtain ⟨j, t, ht, hd', -⟩ := id hq'
    refine ⟨j, t, ht, hd', fun col circ hc => ?_⟩
    have e : Y.link.curve j t = X.link.curve i s := by
      by_contra hne
      obtain ⟨m, u, hu⟩ : ∃ m u, X.link.curve m u = Y.link.curve j t := by
        simpa using mem_iUnion.1 ((hag.mem_iff _ fun hlt =>
          hy (ht ▸ le_of_lt (α := ℝ) hlt)).1 (mem_iUnion.2 ⟨j, t, rfl⟩))
      exact hd (Canon.Link.isDoublePoint_iff_curve_ne.2 ⟨m, u, hu ▸ hne,
        (congrArg (fun x => ((x 0, x 1) : ℝ × ℝ)) hu).trans ht⟩)
    rw [e, hz Y.link _ hag (fun P _ hP => hP K.discHole c r K.hole_discHole.1) col circ hc,
      ← hp' (markColour Y col circ) _ ((isCutBy_of_resting hcol hrest K).isSpotColour_cutColour hc
        (fun _ _ => rfl) fun _ => rfl)]
    cases z <;> rfl
  have hD := X.drawing.isPlanar_ofLinkDiagram
  have hD' := Y.drawing.isPlanar_ofLinkDiagram
  have hw : windingColour X p = windingColour Y p' := by
    obtain ⟨B, hB⟩ := K.cut.exists_state_eq
      (VirtualTangleDiagram.ofLinkDiagram X.diagram).orientedLayer.1
    obtain ⟨B', hB'⟩ := K.cut'.exists_state_eq
      (VirtualTangleDiagram.ofLinkDiagram Y.diagram).orientedLayer.1
    exact (hp _ _ (Cut.IsSpotColour.of_isColoured (B := B) K.isPlanar hD
      (hB.symm ▸ (isCanonicalColour_windingColour X).toIsColoured))).symm.trans
      ((isKeptOutside_windingColour K hcol T.slice_zero T.slice_one w).trans
        (hp' _ _ (Cut.IsSpotColour.of_isColoured (B := B') K.isPlanar' hD'
          (hB'.symm ▸ (isCanonicalColour_windingColour Y).toIsColoured))))
  have key := K.cut.formalChains_map_comp_pointDot K.cut' K.isPlanar K.isPlanar'
    (fun _ => K.tangle_eq_of_ne) R f (K.cut.fillCircle_closedPoint_eq K.isPlanar hD hp)
    (K.cut'.fillCircle_closedPoint_eq K.isPlanar' hD' hp') (hD := hD) (hD' := hD')
  rw [signedDot_eq_of_samePlace R (hq.samePlace h), signedDot_eq_of_samePlace R (hq'.samePlace h'),
    signedDot, signedDot, ← hw, LinearMap.smul_comp, LinearMap.comp_smul, ← key]

/-- Links that agree over a part of the plane agree over each smaller part. -/
theorem agreesOn_of_subset {L L' : Canon.Link} {Ω Ω' : Set (ℝ × ℝ)} (hΩ : Ω' ⊆ Ω)
    (h : L.AgreesOn L' Ω) : L.AgreesOn L' Ω' :=
  ⟨fun x hx => h.mem_iff x (hΩ hx), fun i s hs => h.exists_pos_smul i s (hΩ hs)⟩

/-- Where a surface rests over an open part of the plane, its first and last link agree. -/
theorem agreesOn_of_resting {L L' : Canon.Link} {T : LinkCobordism L L'} {O : Set (ℝ × ℝ)}
    (hO : IsOpen O) (hrest : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (x 0, x 1) ∈ O →
      ((x, t) ∈ T.carrier ↔ x ∈ L.image)) : L.AgreesOn L' O :=
  have h₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h₁ : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  ⟨fun x hx => (Set.ext_iff.1 T.slice_one.1 x).symm.trans (hrest 1 h₁ x hx),
    fun _ _ hs _ _ he => IsSliceAt.exists_pos_smul_of_resting (T := T) T.slice_zero T.slice_one
      zero_lt_one hO (fun t ht x hx => (hrest t ht x hx).trans (hrest 0 h₀ x hx).symm) h₀ h₁ hs he⟩

/-- **The value of a cobordism that rests outside a disc keeps the outside.** -/
theorem exists_isFormalValue_keepsOutside (T : LinkCobordism X.link Y.link) {c : ℝ × ℝ}
    {r₀ r₁ : ℝ} (h₀ : 0 ≤ r₀) (h : r₀ < r₁)
    (hrest : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (x 0, x 1) ∉ roundDisc c r₀ →
      ((x, t) ∈ T.carrier ↔ x ∈ X.link.image)) :
    ∃ ψ : drawnBracket X ⟶ drawnBracket Y,
      T.IsFormalValue X.drawing Y.drawing ((toKobUpToSign ℤ).map ψ) ∧
        KeepsOutside X Y id (roundDisc c r₁)ᶜ (formalChains ℤ ψ) := by
  obtain ⟨r, hr, hrim⟩ := X.drawing.generic.exists_cleanRadius c h₀ h
  have hclosed : IsClosed (roundDisc c r₀) := isClosed_le (by fun_prop) continuous_const
  have hsub : roundDisc c r₀ ⊆ openRoundDisc c r := fun x hx =>
    lt_of_le_of_lt (show (x.1 - c.1) ^ 2 + (x.2 - c.2) ^ 2 ≤ r₀ ^ 2 from hx)
      (pow_lt_pow_left₀ hr.1 h₀ two_ne_zero)
  have hsub' : roundDisc c r ⊆ roundDisc c r₁ := fun x hx =>
    (show (x.1 - c.1) ^ 2 + (x.2 - c.2) ^ 2 ≤ r ^ 2 from hx).trans
      (pow_le_pow_left₀ (h₀.trans hr.1.le) hr.2.le 2)
  have hX : T.IsSliceAt 0 X.link := T.slice_zero
  have hY : T.IsSliceAt 1 Y.link := T.slice_one
  have hcol : T.IsColumn c r 0 1 := isColumn_of_resting (h₀.trans_lt hr.1) zero_lt_one subset_rfl
    hclosed hsub hrest X.drawing.generic (hX.isGenericOver_of_drawing X.drawing)
    (hY.isGenericOver_of_drawing Y.drawing) hrim
  have hrest' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (x 0, x 1) ∉ openRoundDisc c r →
      ((x, t) ∈ T.carrier ↔ x ∈ X.link.image) := fun t ht x hx =>
    hrest t ht x fun hx' => hx (hsub hx')
  obtain ⟨K⟩ := hcol.exists_columnCut hX hY X.drawing Y.drawing
  obtain ⟨f, hf⟩ := exists_isFormalValue_map hcol hrest' K
  have hag : X.link.AgreesOn Y.link (openRoundDisc c r)ᶜ :=
    agreesOn_of_subset (compl_subset_compl.2 hsub) (agreesOn_of_resting hclosed.isOpen_compl hrest)
  refine ⟨cutMap K f, hf, ⟨fun v g' hv => ?_, fun y hy q q' hq hq' =>
    signedDot_comp_cutMap hcol hrest' K hag f (fun hy' => hy (hsub' hy')) hq hq' ℤ⟩⟩
  obtain ⟨g, hg, hst⟩ := exists_state_of_cutMap hcol hrest' K f hv
  exact ⟨g, hg, fun x x' hx hx' => hst x x' (fun hx'' => hx (hsub' hx'')) hx'⟩

/-- What lies over a part of the plane where two links agree is found again in the second. -/
theorem matches_of_agreesOn {Z W : DrawnDiagram} {Ω : Set (ℝ × ℝ)}
    (hag : Z.link.AgreesOn W.link Ω) : Matches Z W id Ω where
  crossing x hx := by
    exact W.drawing.exists_crossingPoint_eq
      ((hag.mem_iff _ hx).2 (mem_iUnion.2 ⟨_, _, rfl⟩))
      ((hag.mem_iff _ (mem_of_eq_of_mem (Z.drawing.meets x).symm hx)).2 (mem_iUnion.2 ⟨_, _, rfl⟩))
      (fun e => (Z.drawing.higher x).ne' (by rw [e])) (Z.drawing.meets x)
  arc y hy q hq := by
    obtain ⟨i, s, rfl, hd, -⟩ := hq
    obtain ⟨j, t, ht⟩ := mem_iUnion.1 ((hag.mem_iff _ hy).2 (mem_iUnion.2 ⟨i, s, rfl⟩))
    have e : W.link.shadow j t = Z.link.shadow i s := congrArg (fun x => ((x 0, x 1) : ℝ × ℝ)) ht
    exact ⟨_, e ▸ isOver_pointAt ((hag.isDoublePoint_iff hy ht).not.2 hd)⟩

/-- **The value of a cobordism of drawn links that rests outside a disc keeps the outside.** -/
theorem exists_isFormalValue_mirror {X Y : DrawnLink} (E : Knot.LinkCobordism X.link Y.link)
    {c : ℝ × ℝ} {r₀ r₁ : ℝ} (h₀ : 0 ≤ r₀) (h : r₀ < r₁)
    (hrest : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∉ roundDisc c r₀ →
      ((x, t) ∈ E.carrier ↔ x ∈ X.link.carrier)) :
    Matches (mirrorDrawn X) (mirrorDrawn Y) id (roundDisc c r₁)ᶜ ∧
      ∃ ψ : drawnBracket (mirrorDrawn X) ⟶ drawnBracket (mirrorDrawn Y),
        (mirrorCobordism E).toSlab.IsFormalValue
          (mirrorRecord X).frame.toDrawing (mirrorRecord Y).frame.toDrawing
          ((toKobUpToSign ℤ).map ψ) ∧
        KeepsOutside (mirrorDrawn X) (mirrorDrawn Y) id (roundDisc c r₁)ᶜ (formalChains ℤ ψ) := by
  have hrest' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (x 0, x 1) ∉ roundDisc c r₀ →
      ((x, t) ∈ (mirrorCobordism E).toSlab.carrier ↔
        x ∈ (mirrorDrawn X).link.image) := fun t ht x hx => by
    refine Iff.trans ⟨fun hz => hz.1, fun hz => ⟨hz, ht.1, ht.2⟩⟩
      ((hrest t ht (Knot.mirrorMap x) hx).trans ?_)
    exact (mem_carrier_mirror X.link x).symm.trans
      (Set.ext_iff.1 (Knot.Link.image_toPeriodOne X.link.mirror) x).symm
  exact ⟨matches_of_agreesOn (agreesOn_of_subset
      (compl_subset_compl.2 fun x hx => le_trans (α := ℝ) hx (pow_le_pow_left₀ h₀ h.le 2))
      (agreesOn_of_resting (isClosed_le (by fun_prop)
        continuous_const : IsClosed (roundDisc c r₀)).isOpen_compl hrest')),
    exists_isFormalValue_keepsOutside (X := mirrorDrawn X) (Y := mirrorDrawn Y) _ h₀ h hrest'⟩

end KhRTwo

end
