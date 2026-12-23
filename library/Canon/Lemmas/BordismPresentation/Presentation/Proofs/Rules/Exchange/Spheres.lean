/-
Exchange of a birth with a piece which does not meet it.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.BornPoints
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Natural.Translation
import Canon.Lemmas.BordismPresentation.Presentation.Rules.OfStandard

/-!
# Exchange with births

A birth and a piece which does not meet it may be attached in either order, for values natural
in translations, if every piece has some square with births in which this holds and births cancel
after classes.  Indeed, in two squares with one composite the second pieces are translates of each
other: their circles are carried from one circle, or their born or dying points agree.  The
diffeomorphism left in the middle keeps the born sphere, so it passes the birth and fixes the
other piece.  The positions of the circles are not used.

## Main definitions

* `Surgery.CancelsBirths`: classes followed by one birth determine the classes.
* `Surgery.StandardPieces.HasBirthSquare S q'`, `HasBirthSquares S`: a piece, every piece, has a
  square with births.

## Main results

* `Surgery.StandardPieces.exchange_of_index_zero`: exchange when the first piece is a birth.
-/

open scoped Manifold ContDiff
open CategoryTheory BordismB
open BordismPresentation.Generation

noncomputable section

namespace BordismPresentation.Surgery

universe w v u

/-- Classes into a surface which is not empty are determined by their composites with a birth
there. -/
def CancelsBirths : Prop :=
  ∀ {L M N : ClosedOrientedManifold 2} (x x' : L ⟶ M) (y : M ⟶ N), IsBirth y →
    Nonempty M.carrier → x ≫ y = x' ≫ y → x = x'

variable {L M N L' M' M₀ N₀ : ClosedOrientedManifold 2}

/-- After a birth, a diffeomorphism which fixes the composite is cancelled. -/
theorem CancelsBirths.comp_ofDiffeo (hcan : CancelsBirths) {x : L ⟶ M} {y : M ⟶ N}
    (hy : IsBirth y) (b : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M.carrier)
    (hb : M.orientation.Preserves M.orientation b)
    (h : (x ≫ Hom.ofDiffeo b hb) ≫ y = x ≫ y) :
    x ≫ Hom.ofDiffeo b hb = x := by
  rcases isEmpty_or_nonempty M.carrier with he | hne
  · obtain rfl : b = Diffeomorph.refl (𝓡 2) M.carrier ∞ := Diffeomorph.ext fun z => he.elim z
    exact (congrArg (CategoryStruct.comp x) (Hom.ofDiffeo_refl M)).trans (Category.comp_id x)
  · exact hcan _ _ y hy hne h

/-- The composite of two translations with one middle map. -/
theorem comp_ofDiffeo_congr {x : L ⟶ M} {y : M ⟶ N} {x' : L' ⟶ M'} {y' : M' ⟶ N₀}
    {f : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L'.carrier} {hf : L.orientation.Preserves L'.orientation f}
    {g : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M'.carrier} {hg : M.orientation.Preserves M'.orientation g}
    {h : N.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N₀.carrier} {hh : N.orientation.Preserves N₀.orientation h}
    (hx : x ≫ Hom.ofDiffeo g hg = Hom.ofDiffeo f hf ≫ x')
    (hy : y ≫ Hom.ofDiffeo h hh = Hom.ofDiffeo g hg ≫ y') :
    (x ≫ y) ≫ Hom.ofDiffeo h hh = Hom.ofDiffeo f hf ≫ x' ≫ y' := by
  rw [Category.assoc, hy, ← Category.assoc, hx, Category.assoc]

/-- The identity diffeomorphism acts as the identity on classes. -/
theorem ofDiffeo_refl_comp (x : L ⟶ M) :
    CategoryStruct.comp (X := L)
      (Hom.ofDiffeo (Diffeomorph.refl (𝓡 2) L.carrier ∞) (preserves_refl L)) x = x := by
  rw [Hom.ofDiffeo_refl]
  exact Category.id_comp x

/-- Pointwise equal diffeomorphisms have one class. -/
theorem ofDiffeo_congr {f g : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M.carrier} (h : ∀ z, f z = g z)
    {hf : L.orientation.Preserves M.orientation f} {hg : L.orientation.Preserves M.orientation g} :
    (Hom.ofDiffeo f hf : L ⟶ M) = Hom.ofDiffeo g hg := by
  obtain rfl : f = g := Diffeomorph.ext h
  rfl

namespace StandardPieces

variable {D : Type u} [Category.{v} D] {ι : Type w} {Z : ι → ClosedOrientedManifold 2}
  (S : StandardPieces D Z)

/-- The piece has a square with births in which exchange holds, with carried circles; in that of
a birth the two pieces born last bear different points. -/
def HasBirthSquare {L M' : ClosedOrientedManifold 2} {x' : L ⟶ M'} (q' : Piece x') : Prop :=
  ∃ (M N : ClosedOrientedManifold 2) (x : L ⟶ M) (y : M ⟶ N) (y' : M' ⟶ N) (hx : IsBirth x)
    (q : Piece y) (hy' : IsBirth y'),
    q.index = q'.index ∧ x ≫ y = x' ≫ y' ∧ Carried y' q'.outCircle q.outCircle ∧
    Carried x q'.inCircle q.inCircle ∧ (q'.index = 0 → ∀ v, IsBorn y v → ¬IsBorn y' v) ∧
    S.el (Piece.zero hx) ≫ S.el q = S.el q' ≫ S.el (Piece.zero hy')

/-- Every piece has such a square. -/
def HasBirthSquares : Prop :=
  ∀ {L M' : ClosedOrientedManifold 2} {x' : L ⟶ M'} (q' : Piece x'), S.HasBirthSquare q'

variable {S}

/-- The values of diffeomorphisms compose. -/
theorem mapOf_trans (f : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M.carrier) (hf)
    (g : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N.carrier) (hg) :
    S.mapOf _ (diffeoClasses.ofDiffeo f hf) ≫ S.mapOf _ (diffeoClasses.ofDiffeo g hg) =
      S.mapOf _ (diffeoClasses.ofDiffeo (f.trans g) (preserves_trans hf hg)) := by
  refine (S.mapOf_comp _ _).symm.trans ?_
  simp only [ofDiffeo_comp]

/-- The value of the identity diffeomorphism. -/
theorem mapOf_refl (L : ClosedOrientedManifold 2) :
    S.mapOf _ (diffeoClasses.ofDiffeo (Diffeomorph.refl (𝓡 2) L.carrier ∞) (preserves_refl L)) =
      𝟙 (S.objOf L) := by
  refine Eq.trans ?_ (S.mapOf_id L)
  simp only [Hom.ofDiffeo_refl]
  rfl

variable {x : L ⟶ M} {y : M ⟶ N}

/-- A translation which keeps the incoming surface. -/
theorem el_comp_mapOf {x' : L ⟶ M'} {p : Piece x} {q : Piece x'}
    {g : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M'.carrier} {hg : M.orientation.Preserves M'.orientation g}
    (h : p.IsTranslate (Diffeomorph.refl (𝓡 2) L.carrier ∞) (preserves_refl L) g hg q) :
    S.el p ≫ S.mapOf _ (diffeoClasses.ofDiffeo g hg) = S.el q := by
  rw [S.natural_el _ _ _ _ h, mapOf_refl, Category.id_comp]

/-- A translation which keeps the outgoing surface. -/
theorem el_eq_mapOf_comp {x' : L' ⟶ M} {p : Piece x} {q : Piece x'}
    {f : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L'.carrier} {hf : L.orientation.Preserves L'.orientation f}
    (h : p.IsTranslate f hf (Diffeomorph.refl (𝓡 2) M.carrier ∞) (preserves_refl M) q) :
    S.el p = S.mapOf _ (diffeoClasses.ofDiffeo f hf) ≫ S.el q := by
  have := S.natural_el _ _ _ _ h
  rwa [mapOf_refl, Category.comp_id] at this

/-- **Two pairs of births** with one composite and the same points born last have one value. -/
theorem el_comp_el_of_births (hcan : CancelsBirths) {x₀ : L ⟶ M₀} {y₀ : M₀ ⟶ N₀}
    (hx₀ : IsBirth x₀) (hy₀ : IsBirth y₀) (hx : IsBirth x) (hy : IsBirth y)
    (h : N₀.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N.carrier) (hh : N₀.orientation.Preserves N.orientation h)
    (e : (x₀ ≫ y₀) ≫ Hom.ofDiffeo h hh = x ≫ y) {v : N₀.carrier} (hv : IsBorn y₀ v)
    (hv' : IsBorn y (h v)) :
    (S.el (Piece.zero hx₀) ≫ S.el (Piece.zero hy₀)) ≫
        S.mapOf _ (diffeoClasses.ofDiffeo h hh) =
      S.el (Piece.zero hx) ≫ S.el (Piece.zero hy) := by
  obtain ⟨a, ha, t⟩ := exists_isTranslate_zero_of_born hy₀ hy h hh
    (hy₀.isBorn_apply_iff hy h.toHomeomorph hv hv')
  have hne : Nonempty M.carrier := ⟨hx.exists_isBorn.choose⟩
  have e' : x₀ ≫ Hom.ofDiffeo a ha = x := by
    refine hcan _ _ y hy hne ?_
    rw [Category.assoc, ← t.comm, ← Category.assoc, e]
  have t' : (Piece.zero hx₀).IsTranslate (Diffeomorph.refl (𝓡 2) L.carrier ∞) (preserves_refl L)
      a ha (Piece.zero hx) :=
    ⟨e'.trans (ofDiffeo_refl_comp x).symm, rfl, .none, .none⟩
  rw [Category.assoc, S.natural_el _ _ _ _ t, ← Category.assoc, el_comp_mapOf t']

variable {x' : L ⟶ M'} {y' : M' ⟶ N} {hx : IsBirth x} {q : Piece y} {q' : Piece x'}
  {hy' : IsBirth y'} {x₀ : L ⟶ M₀} {y₀ : M₀ ⟶ N₀} {y₀' : M' ⟶ N₀} {hx₀ : IsBirth x₀}
  {q₀ : Piece y₀} {hy₀' : IsBirth y₀'}
  {g : M₀.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M.carrier} {hg : M₀.orientation.Preserves M.orientation g}
  {h : N₀.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N.carrier} {hh : N₀.orientation.Preserves N.orientation h}
  (hp : (Piece.zero hx₀).IsTranslate (Diffeomorph.refl (𝓡 2) L.carrier ∞) (preserves_refl L)
    g hg (Piece.zero hx))
  (hp' : (Piece.zero hy₀').IsTranslate (Diffeomorph.refl (𝓡 2) M'.carrier ∞) (preserves_refl M')
    h hh (Piece.zero hy'))
  (heq : x ≫ y = x' ≫ y') (heq₀ : x₀ ≫ y₀ = x' ≫ y₀')
  (hval : S.el (Piece.zero hx₀) ≫ S.el q₀ = S.el q' ≫ S.el (Piece.zero hy₀'))

include hp' in
/-- The second births are translated by their outgoing diffeomorphism. -/
theorem comp_ofDiffeo_eq : (x' ≫ y₀') ≫ Hom.ofDiffeo h hh = x' ≫ y' := by
  rw [Category.assoc, hp'.comm, ofDiffeo_refl_comp]

include hp hp' heq heq₀ hval in
/-- Exchange, when the second pieces are translates and the piece has index one. -/
theorem exchange_of_translate_out (hcan : CancelsBirths) (hi : q'.index = 1)
    (hi₀ : q₀.index = 1) {a : M₀.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M.carrier}
    {ha : M₀.orientation.Preserves M.orientation a} (t : q₀.IsTranslate a ha h hh q) :
    S.el (Piece.zero hx) ≫ S.el q = S.el q' ≫ S.el (Piece.zero hy') := by
  have hne : Nonempty M'.carrier := by
    cases q' with
    | one γ _ => exact ⟨γ 1⟩
    | _ => simp [Piece.index] at hi
  let u := g.trans a.symm
  have hu : M₀.orientation.Preserves M₀.orientation u := preserves_trans hg (preserves_symm a ha)
  have hua : ∀ z, u.trans a z = g z := fun z => a.apply_symm_apply (g z)
  have e : (x₀ ≫ Hom.ofDiffeo u hu) ≫ y₀ = x₀ ≫ y₀ := by
    rw [← cancel_mono (ClosedOrientedManifold.isoOfDiffeo h hh).hom]
    show ((x₀ ≫ Hom.ofDiffeo u hu) ≫ y₀) ≫ Hom.ofDiffeo h hh = (x₀ ≫ y₀) ≫ Hom.ofDiffeo h hh
    have e1 : CategoryStruct.comp (X := M₀) (Hom.ofDiffeo u hu)
        (CategoryStruct.comp (X := M₀) (Hom.ofDiffeo a ha) y) =
        CategoryStruct.comp (X := M₀) (Hom.ofDiffeo g hg) y := by
      rw [← Category.assoc, ofDiffeo_comp, ofDiffeo_congr hua]
    rw [heq₀, comp_ofDiffeo_eq hp', ← heq, Category.assoc, t.comm, Category.assoc, e1,
      ← Category.assoc, hp.comm, ofDiffeo_refl_comp]
  obtain ⟨s, hs⟩ := hy₀'.exists_isBorn
  have hs' : IsBorn (x₀ ≫ y₀) s := heq₀ ▸ hy₀'.isBorn_comp hs
  obtain ⟨z, hz⟩ := q₀.exists_linked_out (by omega) s
  have hzb : IsBorn x₀ z := by
    by_contra hn
    obtain ⟨k, hk⟩ := exists_linked_of_not_isBorn hn
    exact (hk.comp hz).not_isBorn hs'
  have hzu : IsBorn x₀ (u.symm z) := by
    by_contra hn
    obtain ⟨k, hk⟩ := exists_linked_of_not_isBorn hn
    have hu' : Linked (CategoryStruct.comp (X := M₀) (Hom.ofDiffeo u hu) y₀) (u.symm z) s :=
      hz.translate (g := Diffeomorph.refl (𝓡 2) N₀.carrier ∞) (hg := preserves_refl N₀)
        (f := u.symm) (hf := preserves_symm u hu) (by
          rw [← Category.assoc, ofDiffeo_comp, Hom.ofDiffeo_refl]
          refine (Category.comp_id y₀).trans (Eq.symm ?_)
          rw [ofDiffeo_congr (g := Diffeomorph.refl (𝓡 2) M₀.carrier ∞) (hg := preserves_refl M₀)
            u.apply_symm_apply]
          exact ofDiffeo_refl_comp y₀)
    exact (hk.comp hu').not_isBorn (by rwa [← Category.assoc, e])
  obtain ⟨a₀, ha₀, t₀⟩ := exists_isTranslate_zero_of_born hx₀ hx₀ u hu
    (hx₀.isBorn_apply_iff hx₀ u.toHomeomorph hzu (by
      show IsBorn x₀ (u (u.symm z))
      rwa [u.apply_symm_apply]))
  have e₀ : CategoryStruct.comp (X := L) (Hom.ofDiffeo a₀ ha₀) x' = x' := by
    refine hcan _ _ y₀' hy₀' hne ?_
    rw [Category.assoc, ← heq₀, ← Category.assoc, ← t₀.comm, e]
  have t' : q'.IsTranslate a₀ ha₀ (Diffeomorph.refl (𝓡 2) M'.carrier ∞) (preserves_refl M') q' := by
    refine ⟨?_, rfl, ?_, rel_refl _⟩
    · rw [e₀, Hom.ofDiffeo_refl]
      exact Category.comp_id x'
    · cases q' <;> simp [Piece.index] at hi
      exact .none
  have eg : S.mapOf _ (diffeoClasses.ofDiffeo g hg) =
      S.mapOf _ (diffeoClasses.ofDiffeo u hu) ≫ S.mapOf _ (diffeoClasses.ofDiffeo a ha) := by
    rw [mapOf_trans]
    exact S.map_congr (congrArg S.transport (ofDiffeo_congr hua).symm) _ _
  rw [← el_comp_mapOf (S := S) hp, ← el_comp_mapOf (S := S) hp', eg]
  simp only [Category.assoc]
  rw [← S.natural_el _ _ _ _ t, ← Category.assoc (S.el (Piece.zero hx₀)),
    S.natural_el _ _ _ _ t₀, Category.assoc, ← Category.assoc (S.el (Piece.zero hx₀)), hval,
    Category.assoc, ← Category.assoc (S.mapOf _ _) (S.el q'), ← el_eq_mapOf_comp t']

include hp hp' heq heq₀ hval in
/-- Exchange, when the second pieces are translates by given incoming maps. -/
theorem exchange_of_translate_in (hcan : CancelsBirths) (hi : 2 ≤ q'.index)
    {b : N₀.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N.carrier} {hb : N₀.orientation.Preserves N.orientation b}
    (t : q₀.IsTranslate g hg b hb q) :
    S.el (Piece.zero hx) ≫ S.el q = S.el q' ≫ S.el (Piece.zero hy') := by
  let u := b.trans h.symm
  have hu : N₀.orientation.Preserves N₀.orientation u := preserves_trans hb (preserves_symm h hh)
  have huh : ∀ z, u.trans h z = b z := fun z => h.apply_symm_apply (b z)
  have e : (x' ≫ y₀') ≫ Hom.ofDiffeo u hu = x' ≫ y₀' := by
    rw [← cancel_mono (ClosedOrientedManifold.isoOfDiffeo h hh).hom]
    show ((x' ≫ y₀') ≫ Hom.ofDiffeo u hu) ≫ Hom.ofDiffeo h hh = (x' ≫ y₀') ≫ Hom.ofDiffeo h hh
    rw [Category.assoc, ofDiffeo_comp, ofDiffeo_congr (hg := hb) huh,
      comp_ofDiffeo_eq hp', ← heq₀, comp_ofDiffeo_congr hp.comm t.comm, ofDiffeo_refl_comp, heq]
  obtain ⟨s, hs⟩ := hy₀'.exists_isBorn
  have hus : IsBorn y₀' (u s) := by
    have hc : IsBorn (x' ≫ y₀') (u s) :=
      (isBorn_iff_of_comm (f := Diffeomorph.refl (𝓡 2) L.carrier ∞) (hf := preserves_refl L)
        (e.trans (ofDiffeo_refl_comp _).symm) s).2 (hy₀'.isBorn_comp hs)
    by_contra hn
    obtain ⟨w, hw⟩ := exists_linked_of_not_isBorn hn
    obtain ⟨k, hk⟩ := q'.exists_linked_out (by omega) w
    exact (hk.comp hw).not_isBorn hc
  obtain ⟨b₀, hb₀, t₀⟩ := exists_isTranslate_zero_of_born hy₀' hy₀' u hu
    (hy₀'.isBorn_apply_iff hy₀' u.toHomeomorph hs hus)
  have e₀ : x' ≫ Hom.ofDiffeo b₀ hb₀ = x' := by
    refine hcan.comp_ofDiffeo hy₀' b₀ hb₀ ?_
    rw [Category.assoc, ← t₀.comm, ← Category.assoc, e]
  have t' : q'.IsTranslate (Diffeomorph.refl (𝓡 2) L.carrier ∞) (preserves_refl L) b₀ hb₀ q' := by
    refine ⟨e₀.trans (ofDiffeo_refl_comp x').symm, rfl, rel_refl _, ?_⟩
    cases q' <;> simp [Piece.index] at hi <;> exact .none
  have eb : S.mapOf _ (diffeoClasses.ofDiffeo b hb) =
      S.mapOf _ (diffeoClasses.ofDiffeo u hu) ≫ S.mapOf _ (diffeoClasses.ofDiffeo h hh) := by
    rw [mapOf_trans]
    exact S.map_congr (congrArg S.transport (ofDiffeo_congr huh).symm) _ _
  rw [← el_comp_mapOf hp, Category.assoc, ← S.natural_el _ _ _ _ t, ← Category.assoc, hval, eb,
    Category.assoc, ← Category.assoc (S.el (Piece.zero hy₀')), S.natural_el _ _ _ _ t₀]
  rw [Category.assoc, ← Category.assoc (S.el q'), el_comp_mapOf t', el_comp_mapOf hp']

/-- A point which dies in the second of two pieces exchanged with births comes from one which
dies in the other. -/
theorem exists_dying_linked {x : L ⟶ M} {y : M ⟶ N} {x' : L ⟶ M'} {y' : M' ⟶ N}
    (hx : IsBirth x) (hy : IsBirth (Hom.reverse y : N ⟶ M)) (hy' : IsBirth y')
    (heq : x ≫ y = x' ≫ y') {w : M.carrier} (hw : IsBorn (Hom.reverse y : N ⟶ M) w) :
    ∃ z, IsBorn (Hom.reverse x' : M' ⟶ L) z ∧ Linked x z w := by
  have hne : ¬IsBorn x w := fun hb => by
    obtain ⟨s, hs⟩ := hy'.exists_isBorn
    have hs' : IsBorn (x ≫ y) s := heq ▸ hy'.isBorn_comp hs
    obtain ⟨w', hw'⟩ := (Piece.three hy).exists_linked_out (by simp [Piece.index]) s
    have hb' : IsBorn x w' := by
      by_contra hn
      obtain ⟨k, hk⟩ := exists_linked_of_not_isBorn hn
      exact (hk.comp hw').not_isBorn hs'
    have hl : Linked y w s := hw'.congr_left (hx.mem_connectedComponent_of_isBorn hb' hb)
    exact hl.reverse.not_isBorn hw
  obtain ⟨z, hz⟩ := exists_linked_of_not_isBorn hne
  refine ⟨z, ?_, hz⟩
  by_contra hn
  obtain ⟨k, hk⟩ := exists_linked_of_not_isBorn hn
  have hk' : Linked x' z k := by simpa only [Hom.reverse_reverse] using hk.reverse
  obtain ⟨v, hv⟩ := hy'.exists_linked k
  exact (Linked.of_comp hx.separated hz (heq ▸ hk'.comp hv)).reverse.not_isBorn hw

/-- **Exchange when the first piece is a birth.** -/
theorem exchange_of_index_zero (hsq : S.HasBirthSquares) (hcan : CancelsBirths)
    {L M M' N : ClosedOrientedManifold 2} {x : L ⟶ M} {y : M ⟶ N} {x' : L ⟶ M'} {y' : M' ⟶ N}
    (p : Piece x) (q : Piece y) (q' : Piece x') (p' : Piece y') (heq : x ≫ y = x' ≫ y')
    (hi : p.index = p'.index) (hj : q.index = q'.index)
    (hout : Carried y' q'.outCircle q.outCircle) (hin : Carried x q'.inCircle q.inCircle)
    (hp0 : p.index = 0) : S.el p ≫ S.el q = S.el q' ≫ S.el p' := by
  cases p with
  | zero hx => ?_
  | _ => simp [Piece.index] at hp0
  cases p' with
  | zero hy' => ?_
  | _ => simp [Piece.index] at hi
  obtain ⟨M₀, N₀, x₀, y₀, y₀', hx₀, q₀, hy₀', hj₀, heq₀, hout₀, hin₀, hdiff, hval⟩ := hsq q'
  obtain ⟨g, hg, hp⟩ :=
    exists_isTranslate_zero hx₀ hx (Diffeomorph.refl (𝓡 2) L.carrier ∞) (preserves_refl L)
  obtain ⟨h, hh, hp'⟩ :=
    exists_isTranslate_zero hy₀' hy' (Diffeomorph.refl (𝓡 2) M'.carrier ∞) (preserves_refl M')
  cases q' with
  | zero hx' =>
    cases q with
    | zero hy => ?_
    | _ => simp [Piece.index] at hj
    cases q₀ with
    | zero hy₀ => ?_
    | _ => simp [Piece.index] at hj₀
    rw [← el_comp_mapOf (S := S) hp', ← Category.assoc]
    obtain ⟨s, hs⟩ := hy₀'.exists_isBorn
    by_cases hsy : IsBorn y (h s)
    · exact (el_comp_el_of_births hcan hx' hy₀' hx hy h hh
        ((comp_ofDiffeo_eq hp').trans heq.symm) hs hsy).symm
    obtain ⟨v, hv⟩ := hy₀.exists_isBorn
    obtain ⟨v', hv'⟩ := hy.exists_isBorn
    have hc' : IsBorn (x' ≫ y₀') (h.symm v') :=
      (isBorn_iff_of_comm (f := Diffeomorph.refl (𝓡 2) L.carrier ∞) (hf := preserves_refl L)
        ((comp_ofDiffeo_eq hp').trans (heq.symm.trans (ofDiffeo_refl_comp _).symm))
          (h.symm v')).1 (by rw [h.apply_symm_apply]; exact hy.isBorn_comp hv')
    have hc : IsBorn (x' ≫ y₀') v := heq₀ ▸ hy₀.isBorn_comp hv
    have hn' : ¬IsBorn y₀' (h.symm v') := fun hb => hsy <| hv'.congr (by
      have := h.toHomeomorph.continuous.image_connectedComponent_subset (h.symm v')
        ⟨s, hy₀'.mem_connectedComponent_of_isBorn hb hs, rfl⟩
      simpa using this)
    obtain ⟨w, hw⟩ := exists_linked_of_not_isBorn (hdiff rfl v hv)
    obtain ⟨w', hw'⟩ := exists_linked_of_not_isBorn hn'
    have hwb : IsBorn x' w := by
      by_contra hn
      obtain ⟨k, hk⟩ := exists_linked_of_not_isBorn hn
      exact (hk.comp hw).not_isBorn hc
    have hwb' : IsBorn x' w' := by
      by_contra hn
      obtain ⟨k, hk⟩ := exists_linked_of_not_isBorn hn
      exact (hk.comp hw').not_isBorn hc'
    have hm : v ∈ connectedComponent (h.symm v') := Linked.mem hy₀'.separated
      (hw'.congr_left (hx'.mem_connectedComponent_of_isBorn hwb' hwb)) hw
    rw [← hval]
    exact (el_comp_el_of_births hcan hx₀ hy₀ hx hy h hh
      (by rw [heq₀, comp_ofDiffeo_eq hp', heq]) hv (hv'.congr (by
        simpa using h.toHomeomorph.continuous.image_connectedComponent_subset (h.symm v')
          ⟨v, hm, rfl⟩))).symm
  | one γ' hq' =>
    cases q with
    | one γ hq => ?_
    | _ => simp [Piece.index] at hj
    cases q₀ with
    | one γ₀ hq₀ => ?_
    | _ => simp [Piece.index] at hj₀
    have hc : Carried y' (some γ')
        (some ((h.toHomeomorph : C(N₀.carrier, N.carrier)).comp γ₀)) := by
      exact Carried.translate hout₀ hp'.comm
    obtain ⟨a, ha, t⟩ := exists_isTranslate_one_of_sameCircle hq₀ hq h hh
      (hy'.sameCircle_of_carried hc hout)
    exact exchange_of_translate_out hp hp' heq heq₀ hval hcan rfl rfl t
  | two γ' hq' =>
    cases q with
    | two γ hq => ?_
    | _ => simp [Piece.index] at hj
    cases q₀ with
    | two γ₀ hq₀ => ?_
    | _ => simp [Piece.index] at hj₀
    have hc : Carried x (some γ')
        (some ((g.toHomeomorph : C(M₀.carrier, M.carrier)).comp γ₀)) := by
      exact Carried.translate hin₀ hp.comm
    obtain ⟨b, hb, t⟩ := exists_isTranslate_two_of_sameCircle hq₀ hq g hg
      (hx.sameCircle_of_carried hc hin)
    exact exchange_of_translate_in hp hp' heq heq₀ hval hcan (by simp [Piece.index]) t
  | three hq' =>
    cases q with
    | three hq => ?_
    | _ => simp [Piece.index] at hj
    cases q₀ with
    | three hq₀ => ?_
    | _ => simp [Piece.index] at hj₀
    obtain ⟨w, hw⟩ := hq.exists_isBorn
    obtain ⟨w₀, hw₀⟩ := hq₀.exists_isBorn
    obtain ⟨z, hz, hzw⟩ := exists_dying_linked hx hq hy' heq hw
    obtain ⟨z₀, hz₀, hzw₀⟩ := exists_dying_linked hx₀ hq₀ hy₀' heq₀ hw₀
    have hl : Linked x z (g w₀) :=
      (hzw₀.congr_left (hq'.mem_connectedComponent_of_isBorn hz₀ hz)).translate hp.comm
    obtain ⟨b, hb, t⟩ := exists_isTranslate_zero_of_born hq₀ hq g hg
      (hq₀.isBorn_apply_iff hq g.toHomeomorph hw₀ (hw.congr (Linked.mem hx.separated hzw hl)))
    exact exchange_of_translate_in hp hp' heq heq₀ hval hcan (by simp [Piece.index])
      (b := b) (hb := hb) ⟨comm_of_reverse t.comm, rfl, .none, .none⟩

end StandardPieces

end BordismPresentation.Surgery
