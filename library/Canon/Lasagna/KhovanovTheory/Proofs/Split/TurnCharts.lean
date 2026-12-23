/-
Charts of turned links.
-/
import Canon.Lasagna.KhovanovTheory.Proofs.FullTurn
import Canon.Lasagna.KhovanovTheory.Proofs.Split.Beside
import Canon.Lasagna.KhovanovTheory.Proofs.Split.PlanarValue
import Canon.Lemmas.Knot.Beside.HalfTurn
import Canon.Lemmas.Knot.Cobordism.LevelHomotopy
import Canon.Lemmas.Knot.OrientedSkeinTriple

/-!
# Charts of turned links

A track can be turned about the axis of projection.  A turn of a link followed by the turned track
is isotopic to the track followed by the turn of its last link, because the two motions slide past
one another.  So a chart of a link gives one of every turned link, of the same record, in which
the turn is read as the identity.

## Main results

* `Knot.LinkCobordism.IsTrack.exists_turned`: turned tracks.
* `Knot.LinkCobordism.IsTrack.turn_stack_isotopicB`: a turn slides past a track.
* `Lasagna.GlTwo.Chart.exists_turned`: turned charts.
* `Lasagna.GlTwo.Chart.value_turn_eq_id`, `Lasagna.GlTwo.Chart.value_turnTrack`: the turn is the
  identity in these charts.
* `Lasagna.GlTwo.Chart.value_turn_beside_eq_id`: the same for two records side by side.
* `Lasagna.GlTwo.Chart.turned_mem_gt`, `Lasagna.GlTwo.Chart.turned_mem_lt`: a half turn exchanges
  the sides.
* `Lasagna.DrawnRecord.isPlanarIsotopy_beside_turned`: two records side by side, turned by a half
  turn, are the turned records in the other order.
-/

open CategoryTheory
open scoped Manifold ContDiff
open Set

noncomputable section

namespace Knot.LinkCobordism

variable {a a' b : ℕ} {A : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) a}
  {A' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) a'}
  {B B' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) b} {θ : ℝ → ℝ} {α ε : ℝ}

/-- A link turned by the angles `θ t`, as an isotopy to the turned link. -/
def turnPath (B : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) b) (hθ : ContDiff ℝ ∞ θ) (hε : 0 < ε)
    (h0 : ∀ t < ε, θ t = 0) (h1 : ∀ t > 1 - ε, θ t = α) : B.Isotopy (B.rotZ α) where
  toFun t := B.rotZ (θ t)
  contMDiff' i := Link.contMDiff_prod_iff_contDiff.2
    (contDiff_rotZ_comp (hθ.comp contDiff_fst) ((B.contDiff i).comp contDiff_snd))
  start' := ⟨ε, hε, fun t ht => by rw [h0 t ht, B.rotZ_zero]⟩
  finish' := ⟨ε, hε, fun t ht => by rw [h1 t ht, h1 1 (by linarith)]⟩
  isReparametrization' := by
    rw [h1 1 (by linarith)]
    exact Link.IsReparametrization.refl _

/-- A link has a track of turns to every link that is it turned, in any numbering. -/
theorem exists_turnTrack {b' : ℕ} {B'' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) b'}
    (e : Fin b ≃ Fin b') (hθ : ContDiff ℝ ∞ θ) (hε : 0 < ε) (h0 : ∀ t < ε, θ t = 0)
    (h1 : ∀ t > 1 - ε, θ t = α) (hB : ∀ i s, B'' (e i) s = Knot.rotZ α (B i s)) :
    ∃ R : LinkCobordism B B'', ∀ t x,
      (x, t) ∈ R.carrier ↔ x ∈ Knot.rotZ (θ t) '' B.carrier :=
  ⟨(turnPath B hθ hε h0 h1).track e fun i s => (hB i s).symm,
    fun t x => by rw [← Link.carrier_rotZ]; rfl⟩

/-- **A turn slides past a track**: if `C'` has the turned levels of the track `C` from `A`, the
turn of `A` followed by `C'` is isotopic to `C` followed by the turn of its last link. -/
theorem IsTrack.turn_stack_isotopicB {b' : ℕ} {B'' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) b'}
    {C : LinkCobordism A B} (hC : C.IsTrack) {S : LinkCobordism A A'} (hθ : ContDiff ℝ ∞ θ)
    (hε : 0 < ε) (h0 : ∀ t < ε, θ t = 0) (h1 : ∀ t > 1 - ε, θ t = α)
    (hS : ∀ t x, (x, t) ∈ S.carrier ↔ x ∈ Knot.rotZ (θ t) '' A.carrier)
    {C' : LinkCobordism A' B''}
    (hC' : ∀ t x, (x, t) ∈ C'.carrier ↔ ∃ y, (y, t) ∈ C.carrier ∧ x = Knot.rotZ α y)
    {R : LinkCobordism B B''}
    (hR : ∀ t x, (x, t) ∈ R.carrier ↔ x ∈ Knot.rotZ (θ t) '' B.carrier) :
    (S.stack C').IsotopicB (C.stack R) := by
  obtain ⟨e, f, hf⟩ := hC.exists_isotopy
  subst e
  obtain ⟨ε₁, hε₁, hfs⟩ := f.start'
  obtain ⟨ε₂, hε₂, hff⟩ := f.finish'
  have hC'lev : ∀ t x, (x, t) ∈ C'.carrier ↔ x ∈ Knot.rotZ α '' (f.toFun t).carrier :=
    fun t x => (hC' t x).trans
      ⟨fun ⟨y, hy, he⟩ => ⟨y, (hf.2 t y).1 hy, he.symm⟩,
        fun ⟨y, hy, he⟩ => ⟨y, (hf.2 t y).2 hy, he.symm⟩⟩
  obtain ⟨δ, hδ, hle, hle₁, hle₂⟩ : ∃ δ, 0 < δ ∧ δ ≤ ε ∧ δ ≤ ε₁ ∧ δ ≤ ε₂ :=
    ⟨min ε (min ε₁ ε₂), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  let H := Lasagna.GlTwo.Chart.slide f.toFun θ
  have hfs' : ∀ t < δ, f.toFun t = A := fun t ht => hfs t (by linarith)
  have hff' : ∀ t > 1 - δ, f.toFun t = f.toFun 1 := fun t ht => hff t (by linarith)
  have hH0 : ∀ u, ∀ t < δ / 2, H u t = A := fun u t ht => by
    have := Real.smoothTransition.nonneg u
    have := Real.smoothTransition.le_one u
    show Link.rotZ _ _ = A
    rw [hfs' _ (by linarith), h0 _ (by linarith), Link.rotZ_zero]
  have hH1 : ∀ u, ∀ t > 1 - δ / 2, H u t = (f.toFun 1).rotZ α := fun u t ht => by
    have := Real.smoothTransition.nonneg u
    have := Real.smoothTransition.le_one u
    show Link.rotZ _ _ = _
    rw [hff' _ (by linarith), h1 _ (by linarith)]
  have hBc : B.carrier = (f.toFun 1).carrier := f.carrier_toFun_one.symm
  refine isotopicB_of_homotopic_levels _ _ (H := H)
    (Lasagna.GlTwo.Chart.contDiff_slide f.contDiff_apply hθ) (half_pos hδ)
    (fun r r' t ht => ?_) 0 1 (fun t x => ?_) (fun t x => ?_)
    fun t ht i => ⟨i, fun s => by rw [hH0 0 t (by linarith)]⟩
  · rcases ht with ht | ht
    · rw [hH0 r t ht, hH0 r' t ht]
    · rw [hH1 r t ht, hH1 r' t ht]
  · show (t ≤ 1 / 2 ∧ (x, 2 * t) ∈ S.carrier ∨ 1 / 2 ≤ t ∧ (x, 2 * t - 1) ∈ C'.carrier) ↔
      x ∈ (Lasagna.GlTwo.Chart.slide f.toFun θ 0 t).carrier
    rw [hC'lev, Lasagna.GlTwo.Chart.slide, Real.smoothTransition.zero, add_zero, sub_zero, hS,
      Link.carrier_rotZ]
    rcases lt_trichotomy t (1 / 2) with ht | ht | ht
    · rw [hfs' _ (by linarith : 2 * t - 1 < δ)]
      simp only [ht.le, not_le.2 ht, true_and, false_and, or_false]
    · rw [hfs' _ (by linarith : 2 * t - 1 < δ), h1 _ (by linarith : 2 * t > 1 - ε)]
      simp only [ht.le, ht.ge, true_and, or_self]
    · rw [h1 _ (by linarith : 2 * t > 1 - ε)]
      simp only [ht.le, not_le.2 ht, true_and, false_and, false_or]
  · show (t ≤ 1 / 2 ∧ (x, 2 * t) ∈ C.carrier ∨ 1 / 2 ≤ t ∧ (x, 2 * t - 1) ∈ R.carrier) ↔
      x ∈ (Lasagna.GlTwo.Chart.slide f.toFun θ 1 t).carrier
    rw [Lasagna.GlTwo.Chart.slide, Real.smoothTransition.one, sub_add_cancel, hR, hf.2, hBc,
      Link.carrier_rotZ]
    rcases lt_trichotomy t (1 / 2) with ht | ht | ht
    · rw [h0 _ (by linarith : 2 * t - 1 < ε)]
      simp only [ht.le, not_le.2 ht, true_and, false_and, or_false, ← Link.carrier_rotZ,
        Link.rotZ_zero]
    · rw [h0 _ (by linarith : 2 * t - 1 < ε), hff' _ (by linarith : 2 * t > 1 - δ)]
      simp only [ht.le, ht.ge, true_and, ← Link.carrier_rotZ, Link.rotZ_zero, or_self]
    · rw [hff' _ (by linarith : 2 * t > 1 - δ)]
      simp only [ht.le, not_le.2 ht, true_and, false_and, false_or]

/-- **A turned track.**  If `A'` is the end of a turn of `A`, a track from `A` gives one from `A'`
through the turned levels. -/
theorem IsTrack.exists_turned {C : LinkCobordism A B} (hC : C.IsTrack) {S : LinkCobordism A A'}
    (hθ : ContDiff ℝ ∞ θ) (hε : 0 < ε) (h0 : ∀ t < ε, θ t = 0) (h1 : ∀ t > 1 - ε, θ t = α)
    (hS : ∀ t x, (x, t) ∈ S.carrier ↔ x ∈ Knot.rotZ (θ t) '' A.carrier)
    (hB' : ∀ i s, B' i s = Knot.rotZ α (B i s)) :
    ∃ C' : LinkCobordism A' B', C'.IsTrack ∧
      ∀ t x, (x, t) ∈ C'.carrier ↔ ∃ y, (y, t) ∈ C.carrier ∧ x = Knot.rotZ α y := by
  obtain ⟨e, f, hf⟩ := hC.exists_isotopy
  subst e
  have hT : S.IsTrackOf (turnPath A hθ hε h0 h1) :=
    ⟨⟨Equiv.refl _, fun _ _ => rfl⟩, fun t x => by rw [hS, ← Link.carrier_rotZ]; rfl⟩
  obtain ⟨e, hrep⟩ := hT.isReparametrization
  subst e
  have hrep' : A'.IsReparametrization (A.rotZ α) := by
    have : (turnPath A hθ hε h0 h1).toFun 1 = A.rotZ α := by
      show A.rotZ (θ 1) = _
      rw [h1 1 (by linarith)]
    exact this ▸ hrep
  obtain ⟨σ, ρ, hρ⟩ := hrep'.symm
  obtain ⟨ε₁, hε₁, hfs⟩ := f.start'
  obtain ⟨ε₂, hε₂, hff⟩ := f.finish'
  let g : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) _ := fun t =>
    (((f.toFun t).rotZ α).reindex σ).reparam ρ (fun i => (hρ i).1) (fun i => (hρ i).2.1)
      fun i => (hρ i).2.2.1
  have hg : ∀ t i s, g t i s = Knot.rotZ α (f.toFun t (σ i) (ρ i s)) := fun _ _ _ => rfl
  have hgc : ∀ t, (g t).carrier = Knot.rotZ α '' (f.toFun t).carrier := fun t =>
    ((Link.carrier_reparam _ _ _ _ _).trans (Link.carrier_reindex _ _)).trans
      (Link.carrier_rotZ _ _)
  have hend : B'.IsReparametrization ((f.toFun 1).rotZ α) := by
    obtain ⟨τ, ν, hν⟩ := f.isReparametrization'
    exact ⟨τ, ν, fun i => ⟨(hν i).1, (hν i).2.1, (hν i).2.2.1, fun t => by
      rw [Link.rotZ_apply, (hν i).2.2.2 t, hB']⟩⟩
  let G : A'.Isotopy B' :=
    ⟨g, fun i => Link.contMDiff_prod_iff_contDiff.2
      ((Knot.rotZ α).contDiff.comp ((f.contDiff_apply (σ i)).comp
        (contDiff_fst.prodMk ((hρ i).1.comp contDiff_snd)))),
      ⟨ε₁, hε₁, fun t ht => Link.ext fun i s => by
        rw [hg, hfs t ht, (hρ i).2.2.2 s, Link.rotZ_apply]⟩,
      ⟨ε₂, hε₂, fun t ht => Link.ext fun i s => by rw [hg, hg, hff t ht]⟩,
      hend.trans ⟨σ, ρ, fun i => ⟨(hρ i).1, (hρ i).2.1, (hρ i).2.2.1, fun _ => rfl⟩⟩⟩
  refine ⟨G.track (Equiv.refl _) fun _ _ => rfl, ⟨_, G, G.isTrackOf_track _ _⟩, fun t x => ?_⟩
  show x ∈ (g t).carrier ↔ _
  rw [hgc]
  exact ⟨fun ⟨y, hy, he⟩ => ⟨y, (hf.2 t y).2 hy, he.symm⟩,
    fun ⟨y, hy, he⟩ => ⟨y, (hf.2 t y).1 hy, he.symm⟩⟩

end Knot.LinkCobordism

namespace Lasagna

/-- A record whose frame is turned about the axis of projection. -/
@[simps diagram frame]
def DrawnRecord.turned (X : DrawnRecord) (α : ℝ) : DrawnRecord where
  diagram := X.diagram
  frame := X.frame.move α 0
  shows' := X.shows'.move α 0

theorem DrawnRecord.turned_link_apply (X : DrawnRecord) (α : ℝ) (i : Fin X.frame.n) (s : ℝ) :
    (X.turned α).link i s = Knot.rotZ α (X.link i s) :=
  (Knot.Link.move_apply _ _ _ _ _).trans (add_zero _)

/-- A half turn exchanges the two sides. -/
theorem DrawnRecord.IsLeftOf.turned {X Y : DrawnRecord} (h : X.IsLeftOf Y) :
    (Y.turned Real.pi).IsLeftOf (X.turned Real.pi) := by
  obtain ⟨c, hX, hY⟩ := h
  have key : ∀ (Z : DrawnRecord) (i : Fin Z.frame.n) (t : ℝ),
      (Z.turned Real.pi).frame.diagram i t 0 = -Z.frame.diagram i t 0 := fun Z i t => by
    refine ((Z.turned Real.pi).diagram_apply_zero i t).trans ?_
    rw [Z.diagram_apply_zero i t]
    exact (congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0)
      (Knot.Link.move_apply Z.link Real.pi 0 i t)).trans (Knot.spaceMove_pi_apply_zero _)
  exact ⟨-c, fun j t => (key Y j t).trans_lt (neg_lt_neg (hY j t)),
    fun i t => (neg_lt_neg (hX i t)).trans_eq (key X i t).symm⟩

/-- Two records side by side have, turned by a half turn, the link of the turned records in the
other order. -/
theorem DrawnRecord.beside_turned_link_apply {X Y : DrawnRecord}
    {W : BarNatan.OrientedTangleDiagram []} (u : X.diagram.Union Y.diagram W) (h : X.IsLeftOf Y)
    (k : Fin (X.frame.n + Y.frame.n)) (s : ℝ) :
    ((Y.turned Real.pi).beside (X.turned Real.pi) u.swap h.turned).link
        (Knot.swapEquiv X.frame.n Y.frame.n k) s =
      Knot.rotZ Real.pi ((X.beside Y u h).link k s) := by
  show (Y.turned Real.pi).frame.link.append (X.turned Real.pi).frame.link
      (Knot.Frame.disjoint_of_apart h.turned.apart) (Knot.swapEquiv X.frame.n Y.frame.n k) s =
    Knot.rotZ Real.pi
      (X.frame.link.append Y.frame.link (Knot.Frame.disjoint_of_apart h.apart) k s)
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · rw [Knot.swapEquiv_castAdd, Knot.Link.append_castAdd]
    exact (Knot.Link.append_natAdd _ _ _ _ _).trans (X.turned_link_apply Real.pi i s)
  · rw [Knot.swapEquiv_natAdd, Knot.Link.append_natAdd]
    exact (Knot.Link.append_castAdd _ _ _ _ _).trans (Y.turned_link_apply Real.pi j s)

/-- **A half turn of two records side by side** is a planar isotopy to the turned records in the
other order. -/
theorem DrawnRecord.isPlanarIsotopy_beside_turned {X Y : DrawnRecord}
    {W : BarNatan.OrientedTangleDiagram []} (u : X.diagram.Union Y.diagram W) (h : X.IsLeftOf Y)
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (h0 : θ 0 = 0) (h1 : θ 1 = Real.pi)
    (R : Knot.LinkCobordism (X.beside Y u h).link
      ((Y.turned Real.pi).beside (X.turned Real.pi) u.swap h.turned).link)
    (hR : ∀ t x, (x, t) ∈ R.carrier ↔
      x ∈ GlTwo.turn (θ t) '' (X.beside Y u h).link.carrier) :
    Knot.IsPlanarIsotopy (X.beside Y u h).frame
      ((Y.turned Real.pi).beside (X.turned Real.pi) u.swap h.turned).frame R :=
  Knot.Frame.isPlanarIsotopy_beside_move_swap u.toCodeUnion X.frame Y.frame h.apart Real.pi 0
    h.turned.apart hθ contDiff_const h0 rfl h1 rfl R fun t _ x => (hR t x).trans (by
      rw [show Knot.spaceMove (θ t) (0 : EuclideanSpace ℝ (Fin 3)) = GlTwo.turn (θ t) from
        funext fun y => add_zero _]
      rfl)

namespace GlTwo

namespace Chart

variable (so : StateOrders) {L L' : SpaceLink} (c : Chart L) {α : ℝ} {θ : ℝ → ℝ}
  {S : Knot.LinkCobordism L.2 L'.2}

/-- **A chart of a turned link**: the same record with the turned frame, reached through the
turned levels. -/
theorem exists_turned (hS : IsTurnTrack α θ S) :
    ∃ T : Knot.LinkCobordism L'.2 (c.record.turned α).link, T.IsTrack ∧
      ∀ t x, (x, t) ∈ T.carrier ↔ ∃ y, (y, t) ∈ c.track.carrier ∧ x = turn α y := by
  obtain ⟨hθ, ⟨ε, hε, h0, h1⟩, hlev⟩ := hS
  exact c.isTrack'.exists_turned hθ hε h0 h1 (B' := (c.record.turned α).link) hlev
    (c.record.turned_link_apply α)

/-- A turn followed by the turned levels of a chart is the chart followed by the turn of its drawn
link. -/
theorem toHom_turn_comp (hS : IsTurnTrack α θ S) {n : ℕ} {B : Knot.Link (𝓡 3) R3 n}
    {T : Knot.LinkCobordism L'.2 B}
    (hT : ∀ t x, (x, t) ∈ T.carrier ↔ ∃ y, (y, t) ∈ c.track.carrier ∧ x = turn α y)
    (R : Knot.LinkCobordism c.record.link B)
    (hR : ∀ t x, (x, t) ∈ R.carrier ↔ x ∈ turn (θ t) '' c.record.link.carrier) :
    S.toCollared.toHom ≫ T.toCollared.toHom =
      c.track.toCollared.toHom ≫ R.toCollared.toHom := by
  obtain ⟨hθ, ⟨ε, hε, h0, h1⟩, hlev⟩ := hS
  rw [← Knot.LinkCobordism.toHom_toCollared_stack, ← Knot.LinkCobordism.toHom_toCollared_stack]
  exact Knot.LinkCobordism.toHom_toCollared_eq
    (c.isTrack'.turn_stack_isotopicB hθ hε h0 h1 hlev hT hR)

/-- The turn of a frame is a planar isotopy to the turned frame. -/
theorem isPlanarIsotopy_turned (X : DrawnRecord) (hS : IsTurnTrack α θ S)
    (R : Knot.LinkCobordism X.link (X.turned α).link)
    (hR : ∀ t x, (x, t) ∈ R.carrier ↔ x ∈ turn (θ t) '' X.link.carrier) :
    Knot.IsPlanarIsotopy X.frame (X.frame.move α 0) R := by
  obtain ⟨hθ, ⟨ε, hε, h0, h1⟩, -⟩ := hS
  refine X.frame.isPlanarIsotopy_move α 0 hθ contDiff_const (h0 0 hε) rfl
    (h1 1 (by linarith)) rfl R fun t _ x => (hR t x).trans ?_
  rw [show Knot.spaceMove (θ t) (0 : EuclideanSpace ℝ (Fin 3)) = turn (θ t) from
    funext fun y => add_zero _]

/-- **A turn is read as the identity** in a chart and a chart of the turned link with the turned
levels, when the turn of the drawn link is a planar isotopy to a frame of the same record. -/
theorem value_turn_eq_id (hS : IsTurnTrack α θ S) {G : Knot.Frame c.record.diagram.toCode}
    (hG : c.record.diagram.IsPlaneRecord G) {T : Knot.LinkCobordism L'.2 G.link} (hT : T.IsTrack)
    (hlev : ∀ t x, (x, t) ∈ T.carrier ↔ ∃ y, (y, t) ∈ c.track.carrier ∧ x = turn α y)
    (R : Knot.LinkCobordism c.record.link G.link)
    (hR : ∀ t x, (x, t) ∈ R.carrier ↔ x ∈ turn (θ t) '' c.record.link.carrier)
    (hRp : Knot.IsPlanarIsotopy c.record.frame G R) (r : ℤ) :
    c.value so ⟨⟨c.record.diagram, G, hG⟩, T, hT⟩ S r = LinearMap.id := by
  have e : (c.carried (⟨⟨c.record.diagram, G, hG⟩, T, hT⟩ : Chart L') S).toCollared.toHom =
      R.toCollared.toHom := by
    rw [toHom_carried, c.toHom_turn_comp hS hlev R hR, ← Category.assoc,
      c.isTrack'.toHom_reverse_comp, Category.id_comp]
  exact (congrFun (DrawnRecord.value_eq_of_toHom so e) r).trans
    (congrFun ((DrawnRecord.isIntegralValue_value (X := c.record)
      (Y := ⟨c.record.diagram, G, hG⟩) so R).eq
      (.of_isPlanarIsotopy_frames c.record.shows' hG hRp)) r)

/-- **The turn is read as the identity** in a chart and its turn. -/
theorem value_turnTrack (hS : IsTurnTrack α θ S)
    {T : Knot.LinkCobordism L'.2 (c.record.turned α).link} (hT : T.IsTrack)
    (hlev : ∀ t x, (x, t) ∈ T.carrier ↔ ∃ y, (y, t) ∈ c.track.carrier ∧ x = turn α y)
    (r : ℤ) : c.value so ⟨c.record.turned α, T, hT⟩ S r = LinearMap.id := by
  obtain ⟨hθ, ⟨ε, hε, h0, h1⟩, -⟩ := id hS
  obtain ⟨R, hR⟩ := Knot.LinkCobordism.exists_turnTrack (B := c.record.link)
    (B'' := (c.record.turned α).link) (Equiv.refl _) hθ hε h0 h1 (c.record.turned_link_apply α)
  exact c.value_turn_eq_id so hS (c.record.turned α).shows' hT hlev R hR
    (isPlanarIsotopy_turned c.record hS R hR) r

/-- **A half turn of two records side by side is read as the identity**, from a chart with them as
its drawn link to one with the turned records in the other order and the turned levels. -/
theorem value_turn_beside_eq_id {X Y : DrawnRecord} {W : BarNatan.OrientedTangleDiagram []}
    (u : X.diagram.Union Y.diagram W) (h : X.IsLeftOf Y) (hS : IsTurnTrack Real.pi θ S)
    {C : Knot.LinkCobordism L.2 (X.beside Y u h).link} (hC : C.IsTrack)
    {T : Knot.LinkCobordism L'.2
      ((Y.turned Real.pi).beside (X.turned Real.pi) u.swap h.turned).link} (hT : T.IsTrack)
    (hlev : ∀ t x, (x, t) ∈ T.carrier ↔ ∃ y, (y, t) ∈ C.carrier ∧ x = turn Real.pi y)
    (r : ℤ) :
    (⟨X.beside Y u h, C, hC⟩ : Chart L).value so
      ⟨(Y.turned Real.pi).beside (X.turned Real.pi) u.swap h.turned, T, hT⟩ S r = LinearMap.id := by
  obtain ⟨hθ, ⟨ε, hε, h0, h1⟩, -⟩ := id hS
  obtain ⟨R, hR⟩ := Knot.LinkCobordism.exists_turnTrack (B := (X.beside Y u h).link)
    (B'' := ((Y.turned Real.pi).beside (X.turned Real.pi) u.swap h.turned).link)
    (Knot.swapEquiv X.frame.n Y.frame.n) hθ hε h0 h1 (DrawnRecord.beside_turned_link_apply u h)
  exact (⟨X.beside Y u h, C, hC⟩ : Chart L).value_turn_eq_id so hS
    ((Y.turned Real.pi).beside (X.turned Real.pi) u.swap h.turned).shows' hT hlev R hR
    (DrawnRecord.isPlanarIsotopy_beside_turned u h hθ (h0 0 hε) (h1 1 (by linarith)) R hR) r

/-- A half turn of a track on the negative side of `x₀ = b` is on the positive side of
`x₀ = -b`. -/
theorem turned_mem_gt {T : Set (R3 × ℝ)} {b : ℝ}
    (hT : ∀ t x, (x, t) ∈ T ↔ ∃ y, (y, t) ∈ c.track.carrier ∧ x = turn Real.pi y)
    (hc : ∀ p ∈ c.track.carrier, p.1 0 < b) : ∀ p ∈ T, -b < p.1 0 := fun p hp => by
  obtain ⟨y, hy, he⟩ := (hT p.2 p.1).1 hp
  have := hc _ hy
  rw [he]
  simp [turn]
  linarith

/-- A half turn of a track on the positive side of `x₀ = b` is on the negative side of
`x₀ = -b`. -/
theorem turned_mem_lt {T : Set (R3 × ℝ)} {b : ℝ}
    (hT : ∀ t x, (x, t) ∈ T ↔ ∃ y, (y, t) ∈ c.track.carrier ∧ x = turn Real.pi y)
    (hc : ∀ p ∈ c.track.carrier, b < p.1 0) : ∀ p ∈ T, p.1 0 < -b := fun p hp => by
  obtain ⟨y, hy, he⟩ := (hT p.2 p.1).1 hp
  have := hc _ hy
  rw [he]
  simp [turn]
  linarith

end Chart

end GlTwo

end Lasagna

end
