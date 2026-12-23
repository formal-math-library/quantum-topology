/-
Handles of index one and two pass each other.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.IndexOne
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.NullOpposite
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.MiddleKept
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.MiddleLinks

/-!
# Mixed exchange

Let the second handle of one side read backwards pass the second handle of another side on the
other circles, as classes.  Then the values pass.  An opposite side of either side gives the
equation for a handle with the same belt up to a middle diffeomorphism, unless both first belts
are null-homotopic.  Then a middle component which is no sphere tells which opposite to take, and
when there is none the two spheres are exchanged.

## Main results

* `BordismPresentation.Surgery.Side.isMixed_of_comp_eq`: the theorem.
* `BordismPresentation.Surgery.exchange_one_two`: the rule of exchange.
-/

open scoped Manifold ContDiff unitInterval Topology
open Set Function Metric Topology CategoryTheory BordismB
open BordismPresentation.Generation BordismPresentation.Handle

noncomputable section

namespace BordismPresentation.Surgery

universe w v u

variable {D : Type u} [Category.{v} D] {ι : Type w} {Z : ι → ClosedOrientedManifold 2}
  {K L M : ClosedOrientedManifold 2}

namespace Side

variable {X Y Y₁ : K ⟶ M} {a b : C(Circle, M.carrier)}

/-- Classes pass in both orders. -/
theorem comp_eq_symm (Q : Side X a b) (P : Side Y b a)
    (h : Q.snd ≫ (Hom.reverse P.snd : M ⟶ P.middle) =
      (Hom.reverse Q.fst : Q.middle ⟶ K) ≫ P.fst) :
    P.snd ≫ (Hom.reverse Q.snd : M ⟶ Q.middle) =
      (Hom.reverse P.fst : P.middle ⟶ K) ≫ Q.fst := by
  have e := congrArg (fun z : Q.middle ⟶ P.middle => (Hom.reverse z : P.middle ⟶ Q.middle)) h
  simpa only [Hom.reverse_comp_eq, Hom.reverse_reverse] using e

/-- Sides which pass read backwards pass. -/
theorem IsMixed.of_op {S : StandardPieces D Z} {Q : Side X a b} {P : Side Y b a}
    (h : IsMixed S.op P Q) : IsMixed S Q P := by
  refine ⟨comp_eq_symm P Q h.1, ?_⟩
  have e := h.2
  rw [S.el_op_one, S.el_op_one, S.el_op_reverse, S.el_op_reverse] at e
  exact Quiver.Hom.op_inj e

/-- The second handles of two sides with the same circles are translates over the identity. -/
theorem exists_translate_snd (P₁ : Side Y₁ b a) (P : Side Y b a) :
    ∃ (k : P₁.middle.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ P.middle.carrier)
      (hk : P₁.middle.orientation.Preserves P.middle.orientation k),
      (Piece.one P₁.belt₂ P₁.isBelt_snd).IsTranslate k hk (Diffeomorph.refl (𝓡 2) M.carrier ∞)
        (preserves_refl M) (.one P.belt₂ P.isBelt_snd) := by
  obtain ⟨k, hk, h⟩ := exists_isTranslate_one_of_sameCircle P₁.isBelt_snd P.isBelt_snd
    (Diffeomorph.refl (𝓡 2) M.carrier ∞) (preserves_refl M)
    (P₁.sameCircle.symm.trans P.sameCircle)
  exact ⟨k, hk, h⟩

variable {S : StandardPieces D Z}

/-- **Replacing a side by one with the same first belt.** -/
theorem IsMixed.replace {Q : Side X a b} {P : Side Y b a} {P₁ : Side Y₁ b a}
    (h : Q.snd ≫ (Hom.reverse P.snd : M ⟶ P.middle) =
      (Hom.reverse Q.fst : Q.middle ⟶ K) ≫ P.fst)
    (h₁ : IsMixed S Q P₁) {k : P₁.middle.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ P.middle.carrier}
    {hk : P₁.middle.orientation.Preserves P.middle.orientation k}
    (hk₂ : (Piece.one P₁.belt₂ P₁.isBelt_snd).IsTranslate k hk
      (Diffeomorph.refl (𝓡 2) M.carrier ∞) (preserves_refl M) (.one P.belt₂ P.isBelt_snd))
    (hc : SameCircle ((k.toHomeomorph : C(P₁.middle.carrier, P.middle.carrier)).comp P₁.belt₁)
      P.belt₁) : IsMixed S Q P := by
  obtain ⟨f, hf, hk₁⟩ := exists_isTranslate_one_of_sameCircle P₁.isBelt_fst P.isBelt_fst k hk hc
  have hid : (Hom.ofDiffeo (Diffeomorph.refl (𝓡 2) M.carrier ∞) (preserves_refl M) : M ⟶ M) =
      𝟙 M := Hom.ofDiffeo_refl _
  have e₂ := comm_reverse hk₂.comm
  rw [hid, Category.id_comp] at e₂
  have n₂ := S.natural_el _ _ _ _ hk₂.reverse
  rw [S.mapOf_ofDiffeo_eq_id hid, Category.id_comp] at n₂
  have n₁ := S.natural_el _ _ _ _ hk₁
  have hc' : (Hom.reverse Q.fst : Q.middle ⟶ K) ≫ (Hom.ofDiffeo f hf : K ⟶ K) ≫ P.fst =
      (Hom.reverse Q.fst : Q.middle ⟶ K) ≫ P.fst := by
    rw [← hk₁.comm, ← Category.assoc, ← h₁.1, Category.assoc, e₂, h]
  refine ⟨h, ?_⟩
  rw [← S.el_comp_mapOf_comp_el Q.isBelt_fst P.isBelt_fst hc', ← n₂, ← n₁, ← Category.assoc,
    h₁.2, Category.assoc]

/-- Replacing a side by one whose null-homotopic first belt lies in the same component. -/
theorem IsMixed.replace_of_mem {Q : Side X a b} {P : Side Y b a} {P₁ : Side Y₁ b a}
    (h : Q.snd ≫ (Hom.reverse P.snd : M ⟶ P.middle) =
      (Hom.reverse Q.fst : Q.middle ⟶ K) ≫ P.fst)
    (h₁ : IsMixed S Q P₁) {k : P₁.middle.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ P.middle.carrier}
    {hk : P₁.middle.orientation.Preserves P.middle.orientation k}
    (hk₂ : (Piece.one P₁.belt₂ P₁.isBelt_snd).IsTranslate k hk
      (Diffeomorph.refl (𝓡 2) M.carrier ∞) (preserves_refl M) (.one P.belt₂ P.isBelt_snd))
    (hm : k (P₁.belt₁ 1) ∈ connectedComponent (P.belt₁ 1)) : IsMixed S Q P := by
  refine h₁.replace h hk₂ ?_
  rcases sameCircle_or_nullhomotopic_of_carried (fun _ e => P.isBelt_snd.isAscending e)
    (P₁.carried.translate hk₂.comm) P.carried with hs | ⟨hs, hs'⟩
  · exact hs
  · exact sameCircle_of_nullhomotopic hs hs' (mem_connectedComponent_symm hm)

/-- A side passes another, or the first belt of the other is null-homotopic. -/
theorem isMixed_or_nullhomotopic {Q : Side X a b} {P : Side Y b a} {P₁ : Side Y₁ b a}
    (h : Q.snd ≫ (Hom.reverse P.snd : M ⟶ P.middle) =
      (Hom.reverse Q.fst : Q.middle ⟶ K) ≫ P.fst)
    (h₁ : IsMixed S Q P₁) : IsMixed S Q P ∨ P.belt₁.Nullhomotopic := by
  obtain ⟨k, hk, hk₂⟩ := exists_translate_snd P₁ P
  rcases sameCircle_or_nullhomotopic_of_carried (fun _ e => P.isBelt_snd.isAscending e)
    (P₁.carried.translate hk₂.comm) P.carried with hs | ⟨-, hs'⟩
  exacts [.inl (h₁.replace h hk₂ hs), .inr hs']

/-- **A component which is no sphere decides.**  Opposites whose first handles both stand on such a
component have their first belts in one component. -/
theorem IsMixed.of_linked {Q : Side X a b} {P : Side Y b a} {P₁ : Side Y₁ b a}
    (h : Q.snd ≫ (Hom.reverse P.snd : M ⟶ P.middle) =
      (Hom.reverse Q.fst : Q.middle ⟶ K) ≫ P.fst)
    (h₁ : IsMixed S Q P₁) {p : K.carrier}
    (hp : ¬Surface.IsOfType (connectedComponent p) 0 0 0)
    (hp₁ : Linked P₁.fst p (P₁.belt₁ 1)) (hpP : Linked P.fst p (P.belt₁ 1)) : IsMixed S Q P := by
  obtain ⟨k, hk, hk₂⟩ := exists_translate_snd P₁ P
  refine h₁.replace_of_mem h hk₂ ?_
  have hid : ∀ N : ClosedOrientedManifold 2,
      (Hom.ofDiffeo (Diffeomorph.refl (𝓡 2) N.carrier ∞) (preserves_refl N) : N ⟶ N) = 𝟙 N :=
    fun N => Hom.ofDiffeo_refl _
  let B : K ⟶ P.middle := P₁.fst ≫ (Hom.ofDiffeo k hk : P₁.middle ⟶ P.middle)
  have hcomm : B ≫ (Hom.ofDiffeo k.symm (preserves_symm k hk) : P.middle ⟶ P₁.middle) =
      (Hom.ofDiffeo (Diffeomorph.refl (𝓡 2) K.carrier ∞) (preserves_refl K) : K ⟶ K) ≫ P₁.fst := by
    rw [hid, Category.id_comp, Category.assoc]
    exact (congrArg (P₁.fst ≫ ·) (ClosedOrientedManifold.isoOfDiffeo k hk).hom_inv_id).trans
      (Category.comp_id _)
  have hB := P₁.isBelt_fst.of_comm hcomm
  have e₂ := comm_reverse hk₂.comm
  rw [hid, Category.id_comp] at e₂
  have hc : (Hom.reverse Q.fst : Q.middle ⟶ K) ≫ B =
      (Hom.reverse Q.fst : Q.middle ⟶ K) ≫ P.fst := by
    rw [← Category.assoc, ← h₁.1, Category.assoc, e₂, h]
  have hl : Linked B p (k (P₁.belt₁ 1)) :=
    (linked_iff_of_comm hcomm p (k (P₁.belt₁ 1))).1 (by rwa [k.symm_apply_apply])
  exact hpP.mem P.isBelt_fst.separated
    (linked_of_middle_eq Q.isBelt_fst hB P.isBelt_fst hc hp hl)

/-- A point of the middle in another component than the first belt which the second handle links
to its belt. -/
theorem exists_other_of_nullhomotopic {Q : Side X a b} {P : Side Y b a} {P₁ : Side Y₁ b a}
    (h : Q.snd ≫ (Hom.reverse P.snd : M ⟶ P.middle) =
      (Hom.reverse Q.fst : Q.middle ⟶ K) ≫ P.fst)
    (h₁ : IsMixed S Q P₁) (hno : ¬IsMixed S Q P) :
    ∃ (k : P₁.middle.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ P.middle.carrier)
      (hk : P₁.middle.orientation.Preserves P.middle.orientation k)
      (_ : (Piece.one P₁.belt₂ P₁.isBelt_snd).IsTranslate k hk
        (Diffeomorph.refl (𝓡 2) M.carrier ∞) (preserves_refl M) (.one P.belt₂ P.isBelt_snd)),
      k (P₁.belt₁ 1) ∉ connectedComponent (P.belt₁ 1) ∧
        Linked P.snd (k (P₁.belt₁ 1)) (P.belt₂ 1) ∧ Linked P.snd (P.belt₁ 1) (P.belt₂ 1) ∧
          a 1 ∈ connectedComponent (P.belt₂ 1) := by
  obtain ⟨k, hk, hk₂⟩ := exists_translate_snd P₁ P
  have hne : k (P₁.belt₁ 1) ∉ connectedComponent (P.belt₁ 1) := fun hm =>
    hno (h₁.replace_of_mem h hk₂ hm)
  have h0 : Linked P.snd (k (P₁.belt₁ 1)) (a 1) := by
    simpa using P₁.linked_belt₁.translate hk₂.comm
  have hbelt : Linked P.snd (P.belt₁ 1) (P.belt₂ 1) := by
    by_contra hb
    exact hne (P.isBelt_snd.mem_of_linked P.linked_belt₁ h0 hb)
  have hmem : a 1 ∈ connectedComponent (P.belt₂ 1) :=
    hbelt.mem P.isBelt_snd.separated P.linked_belt₁
  exact ⟨k, hk, hk₂, hne, h0.congr mem_connectedComponent (mem_connectedComponent_symm hmem),
    hbelt, hmem⟩

/-- **Mixed exchange.**  Sides with the circles exchanged whose classes pass each other have
values which pass. -/
theorem isMixed_of_comp_eq
    (hsq : ∀ (K : ClosedOrientedManifold 2) (p q : Bool → K.carrier), HasSquareOver S p q)
    (Q : Side X a b) (P : Side Y b a) (hab : Apart (some a) (some b))
    (h : Q.snd ≫ (Hom.reverse P.snd : M ⟶ P.middle) =
      (Hom.reverse Q.fst : Q.middle ⟶ K) ≫ P.fst) : IsMixed S Q P := by
  have h' := comp_eq_symm Q P h
  by_contra hno
  -- both first belts are null-homotopic
  have hP : Q.IsAdmissible → P.belt₁.Nullhomotopic := fun hQ => by
    obtain ⟨N, -, hN, -, -⟩ := exists_opposite hsq Q hab hQ
    exact (isMixed_or_nullhomotopic h hN).resolve_left hno
  have hQ : P.IsAdmissible → Q.belt₁.Nullhomotopic := fun hP' => by
    obtain ⟨N, -, -, hN, -⟩ := exists_opposite hsq P hab.symm hP'
    exact (isMixed_or_nullhomotopic h' hN.op).resolve_left fun e => hno e.of_op
  have hc : Q.belt₁.Nullhomotopic := by
    by_cases hQa : Q.IsAdmissible
    · exact hQ (.inr (.inl (hP hQa)))
    · exact hQ (.inl fun hbn => hQa (.inr (.inl
        (Q.carried.nullhomotopic (fun _ e => Q.isBelt_snd.isAscending e) hbn))))
  have ha : P.belt₁.Nullhomotopic := hP (.inr (.inl hc))
  -- the other components
  obtain ⟨N, -, hN, -, -⟩ := exists_opposite hsq Q hab (.inr (.inl hc))
  obtain ⟨N', -, -, hN', -⟩ := exists_opposite hsq P hab.symm (.inr (.inl ha))
  obtain ⟨k, hk, hk₂, hEF, hE, hF, ha2⟩ := exists_other_of_nullhomotopic h hN hno
  obtain ⟨l, hl, hl₂, hHG, hH, hG, hb2⟩ :=
    exists_other_of_nullhomotopic h' hN'.op fun e => hno e.of_op
  set E := k (N.belt₁ 1) with hEdef
  set H := l (N'.belt₁ 1) with hHdef
  have hfeetP : StandsOn P.snd P.belt₂ fun i => bif i then E else P.belt₁ 1 :=
    StandsOn.of_linked P.isBelt_snd (fun i => by cases i; exacts [hF, hE]) hEF
  have hfeetQ : StandsOn Q.snd Q.belt₂ fun i => bif i then H else Q.belt₁ 1 :=
    StandsOn.of_linked Q.isBelt_snd (fun i => by cases i; exacts [hG, hH]) hHG
  have hba : SameCircle b a := by
    rcases nullhomotopic_or_sameCircle Q hab hc hG hfeetQ hHG with hbn | e
    · rcases nullhomotopic_or_sameCircle P hab.symm ha hF hfeetP hEF with han | e'
      · refine (sameCircle_of_nullhomotopic han hbn ?_).symm
        exact mem_connectedComponent_trans
          (mem_connectedComponent_symm (mem_connectedComponent_of_sameCircle Q.sameCircle.symm)) hb2
      · exact e'.symm
    · exact e
  have haa : a 1 ∈ connectedComponent (Q.belt₂ 1) :=
    mem_connectedComponent_of_sameCircle Q.sameCircle.symm
  have hbb : b 1 ∈ connectedComponent (P.belt₂ 1) :=
    mem_connectedComponent_of_sameCircle P.sameCircle.symm
  -- decided by a component which is no sphere and stands at the belt of `P`
  have byP : ∀ {p t u : K.carrier}, ¬Surface.IsOfType (connectedComponent p) 0 0 0 →
      Linked P.fst p (P.belt₁ 1) → Linked Q.fst t H → Linked Q.fst u (Q.belt₁ 1) →
      (Surface.IsOfType (connectedComponent t) 0 0 0 ∨
        Surface.IsOfType (connectedComponent u) 0 0 0) →
      (p ∈ connectedComponent t ∨ p ∈ connectedComponent u) → False :=
    fun {p t u} hp hpP ht hu hs hm => by
      obtain ⟨N₁, hN₁, -, hst⟩ :=
        exists_opposite_of_nullhomotopic hsq Q hba hc hH hHG ht hu hs
      exact hno (hN₁.of_linked h hp (hst p hm hp) hpP)
  have byQ : ∀ {p t u : K.carrier}, ¬Surface.IsOfType (connectedComponent p) 0 0 0 →
      Linked Q.fst p (Q.belt₁ 1) → Linked P.fst t E → Linked P.fst u (P.belt₁ 1) →
      (Surface.IsOfType (connectedComponent t) 0 0 0 ∨
        Surface.IsOfType (connectedComponent u) 0 0 0) →
      (p ∈ connectedComponent t ∨ p ∈ connectedComponent u) → False :=
    fun {p t u} hp hpQ ht hu hs hm => by
      obtain ⟨N₁, -, hN₁, hst⟩ :=
        exists_opposite_of_nullhomotopic hsq P hba.symm ha hE hEF ht hu hs
      exact hno (hN₁.op.of_linked h' hp (hst p hm hp) hpQ).of_op
  -- a sphere at each null belt
  have hsphere : ∀ {L' M' : ClosedOrientedManifold 2} {x : L' ⟶ M'} {γ : C(Circle, M'.carrier)},
      IsBelt x γ → γ.Nullhomotopic →
      ∃ z, Linked x z (γ 1) ∧ Surface.IsOfType (connectedComponent z) 0 0 0 :=
    fun {L' M' x γ} hx hn => by
      obtain ⟨W, d, e, g, -, Hd, hγ, hst⟩ := hx.exists_feet_standsOn
      obtain ⟨i, hi⟩ := Hd.exists_isOfType_zero hγ hn
      exact ⟨_, hst.linked i, hi⟩
  -- the one component over the other side of `Q`
  obtain ⟨t, ht⟩ := Q.isBelt_fst.exists_linked_out H
  have htc : ¬Linked Q.fst t (Q.belt₁ 1) := fun hb =>
    hHG (hb.mem Q.isBelt_fst.separated ht)
  obtain ⟨w₀, hw₀⟩ := P.isBelt_fst.exists_linked t
  have hX : Linked ((Hom.reverse Q.fst : Q.middle ⟶ K) ≫ P.fst) H (P.belt₁ 1) := by
    rw [← h]
    exact hH.comp ((hF.congr mem_connectedComponent
      (mem_connectedComponent_trans ha2 (mem_connectedComponent_symm haa))).reverse)
  by_cases hHs : Surface.IsOfType (connectedComponent H) 0 0 0
  swap
  · have hts : ¬Surface.IsOfType (connectedComponent t) 0 0 0 := fun hs => by
      obtain ⟨W, d, e, g, hW, Hd, hγ, hst⟩ := Q.isBelt_fst.exists_feet_standsOn
      exact hHs (Hd.isOfType_zero_of_linked hW (fun i hi =>
        htc ((hst.linked i).congr (mem_connectedComponent_symm hi) mem_connectedComponent))
          ht hs)
    obtain ⟨u, hu, hus⟩ := hsphere Q.isBelt_fst hc
    by_cases htP : Linked P.fst t (P.belt₁ 1)
    · exact byP hts htP ht hu (.inr hus) (.inl mem_connectedComponent)
    · exact not_linked_reverse_comp Q.isBelt_fst P.isBelt_fst ht hw₀
        (fun z hz => Q.isBelt_fst.mem_of_linked ht hz htc)
        (fun z hz => P.isBelt_fst.mem_of_linked hw₀ hz htP)
        (fun hm => htP (hw₀.congr mem_connectedComponent hm)) hX
  have hts : Surface.IsOfType (connectedComponent t) 0 0 0 :=
    ht.isOfType_zero (fun _ e => Q.isBelt_fst.isAscending e) Q.isBelt_fst.separated hHs
  by_cases hGs : Surface.IsOfType (connectedComponent (Q.belt₁ 1)) 0 0 0
  · -- two spheres are exchanged
    obtain ⟨τ, hτ, hτH, -, -, hτx⟩ :=
      Q.isBelt_snd.exists_exchange hH hG (fun hm => hHG (mem_connectedComponent_symm hm)) hHs hGs
    have hτ₂ : (Piece.one Q.belt₂ Q.isBelt_snd).IsTranslate τ hτ
        (Diffeomorph.refl (𝓡 2) M.carrier ∞) (preserves_refl M) (.one Q.belt₂ Q.isBelt_snd) :=
      ⟨((congrArg (Q.snd ≫ ·) (Hom.ofDiffeo_refl _)).trans (Category.comp_id _)).trans hτx.symm,
        rfl, .none, .some (SameCircle.refl _)⟩
    exact hno (hN'.op.replace_of_mem h' (hl₂.trans hτ₂) hτH).of_op
  -- a component which is no sphere at the first belt of `Q`
  obtain ⟨r, hr, hrs⟩ := Q.isBelt_fst.exists_linked_not_isOfType hc hGs
  by_cases hrP : Linked P.fst r (P.belt₁ 1)
  · exact byP hrs hrP ht hr (.inl hts) (.inr mem_connectedComponent)
  obtain ⟨w, hw⟩ := P.isBelt_fst.exists_linked r
  have hGw : Linked P.snd w (a 1) := by
    have e : Linked (Q.snd ≫ (Hom.reverse P.snd : M ⟶ P.middle)) (Q.belt₁ 1) w :=
      h.symm ▸ hr.reverse.comp hw
    have e' := (Linked.of_comp Q.isBelt_snd.separated Q.linked_belt₁ e).reverse
    rw [Hom.reverse_reverse] at e'
    exact e'.congr mem_connectedComponent
      (mem_connectedComponent_of_sameCircle hba)
  rcases P.isBelt_snd.mem_or_mem hF hE
    (hGw.congr mem_connectedComponent (mem_connectedComponent_symm ha2)) hEF with hm | hm
  · exact hrP (hw.congr mem_connectedComponent (mem_connectedComponent_symm hm))
  · obtain ⟨u, hu, hus⟩ := hsphere P.isBelt_fst ha
    exact byQ hrs hr (hw.congr mem_connectedComponent (mem_connectedComponent_symm hm)) hu
      (.inr hus) (.inl mem_connectedComponent)

end Side

/-- The value of a handle of index two. -/
theorem el_two (S : StandardPieces D Z) {x : L ⟶ M} {γ : C(Circle, L.carrier)}
    (hx : IsBelt (Hom.reverse x : M ⟶ L) γ) :
    HEq (S.el (Piece.one γ hx).reverse) (S.el (.two γ hx)) := by
  have key : ∀ {x' : L ⟶ M} (_ : x' = x) (h' : IsBelt (Hom.reverse x' : M ⟶ L) γ),
      HEq (S.el (.two γ h')) (S.el (.two γ hx)) := fun {x'} e h' => by subst e; rfl
  exact key (Hom.reverse_reverse x) _

/-- **Exchange of indices one and two.** -/
theorem exchange_one_two (S : StandardPieces D Z)
    (hsq : ∀ (K : ClosedOrientedManifold 2) (p q : Bool → K.carrier), HasSquareOver S p q)
    {L' : ClosedOrientedManifold 2} {x : K ⟶ L} {y : L ⟶ M} {x' : K ⟶ L'} {y' : L' ⟶ M}
    {a b : C(Circle, L.carrier)} {c : C(Circle, K.carrier)} {a' : C(Circle, M.carrier)}
    (hx : IsBelt x a) (hy : IsBelt (Hom.reverse y : M ⟶ L) b)
    (hx' : IsBelt (Hom.reverse x' : L' ⟶ K) c) (hy' : IsBelt y' a') (hxy : x ≫ y = x' ≫ y')
    (hc : Carried x (some c) (some b)) (ha : Carried y (some a) (some a'))
    (hab : Apart (some a) (some b)) :
    S.el (.one a hx) ≫ S.el (.two b hy) = S.el (.two c hx') ≫ S.el (.one a' hy') := by
  let Q : Side ((Hom.reverse x' : L' ⟶ K) ≫ x) a b :=
    { middle := K, fst := Hom.reverse x', snd := x, belt₁ := c, belt₂ := a
      isBelt_fst := hx', isBelt_snd := hx, comp_eq := rfl
      sameCircle := SameCircle.refl a, carried := hc }
  let P : Side (y' ≫ (Hom.reverse y : M ⟶ L)) b a :=
    { middle := M, fst := y', snd := Hom.reverse y, belt₁ := a', belt₂ := b
      isBelt_fst := hy', isBelt_snd := hy, comp_eq := rfl
      sameCircle := SameCircle.refl b, carried := ha.reverse }
  have e := (Side.isMixed_of_comp_eq hsq Q P hab (by
    show x ≫ (Hom.reverse (Hom.reverse y) : L ⟶ M) =
      (Hom.reverse (Hom.reverse x') : K ⟶ L') ≫ y'
    rw [Hom.reverse_reverse, Hom.reverse_reverse]
    exact hxy)).2
  rw [← eq_of_heq (el_two S hy), ← eq_of_heq (el_two S hx')]
  exact e

end BordismPresentation.Surgery
