import Canon.DGGPR.StateSpace.Proofs.Words.OpenedValue
import Canon.Lyubashenko.Proofs.Bichrome.BlowDown

/-!
# Blowing down a red circle round a graph with readable coupons

In a closed word a piece without coupons may be replaced as in closed plain words: beside a based
strand the rest of the word is read as a plain word that does not depend on this piece.  So red
circles of framing `±1` are blown down beside graphs with readable coupons as well.

## Main results

* `DGGPR.exists_isOpened_middle`: a closed word with a variable piece in the middle.
* `DGGPR.openedValue_redLoops_blowDown`: **the blow-down**.
* `DGGPR.redLaws_openedValue`: the laws behind the surgery formula, given the reversal of red loops.
-/

open CategoryTheory MonoidalCategory Limits Set
open Canon Canon.SlicedTangle Canon.RibbonCategory Canon.RibbonValue TensorCat
open Canon.Skein Canon.Skein.Encircled Canon.Skein.RibbonLevel
open Lyubashenko.Contraction Lyubashenko.Bichrome

noncomputable section

namespace DGGPR

universe w v u

section Words

variable {κ : Type w} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {J : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t → List (TangleEnd κ) → List (Slice κ Coupon)}
  {red base : κ → Prop} {R : Exchange Coupon red base} {S T : List (TangleEnd κ)}

/-- Minima represent themselves. -/
theorem represents_cupsWord (m r : List (TangleEnd κ)) :
    Represents J R r (m ++ (dualEnds m ++ r)) ((cupsWord m).map (Slice.whisker · [] r))
      ((cupsWord m).map (Slice.whisker · [] r)) :=
  represents_of_gen (by simpa using (isPath_cupsWord m).whisker [] r) fun x hx s t box h => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨e, he⟩ := exists_cup_of_mem_cupsWord hy
    simp [Slice.whisker, he] at h

/-- Maxima represent themselves. -/
theorem represents_capsWord (m r : List (TangleEnd κ)) :
    Represents J R (m ++ (dualEnds m ++ r)) r ((capsWord m).map (Slice.whisker · [] r))
      ((capsWord m).map (Slice.whisker · [] r)) :=
  represents_of_gen (by simpa using (isPath_capsWord m).whisker [] r) fun x hx s t box h => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨e, he⟩ := exists_cap_of_mem_capsWord hy
    simp [Slice.whisker, he] at h

variable {b a p q : List (Slice κ Coupon)} {m : List (TangleEnd κ)}

/-- The piece in the middle is opened beside the strands of a based line below it. -/
theorem exists_isOpened_above (hp : IsPath [] p m) (hq : IsPath m q S) (ha : IsPath T a [])
    (rp : IsReadable J R p) (rq : IsReadable J R q) (ra : IsReadable J R a) (hm : IsBased base m) :
    ∃ (N : List (TangleEnd κ)) (B A : List (Slice κ Coupon)), IsBased base N ∧
      IsPlain red [] (S ++ N) B ∧ IsPlain red (T ++ N) [] A ∧
      ∀ u : List (Slice κ Coupon), IsPath S u T →
        (∀ x ∈ u, ∀ s t (box : Coupon s t), x.gen ≠ .coupon box) →
        ∃ w, WordIsotopic [] [] (p ++ (q ++ (u ++ a))) w ∧
          IsOpened J R w (B ++ (u.map (Slice.whisker · [] N) ++ A)) := by
  obtain ⟨X, hX⟩ := exists_represents hp rp (hm.append_left _)
  have h₁ := represents_cupsWord (J := J) (R := R) m m
  have h₂ := represents_capsWord (J := J) (R := R) (dualEnds m) []
  rw [dualEnds_dualEnds, List.append_nil] at h₂
  set N := dualEnds m ++ m
  have hN : IsBased base N := hm.append_left _
  refine ⟨N, X ++ ((cupsWord m).map (Slice.whisker · [] m) ++ readWord J q N),
    readWord J a N ++ (capsWord (dualEnds m)).map (Slice.whisker · [] []), hN,
    hX.plain.append (h₁.plain.append ((rq.isFamily hq).plain hN)),
    ((ra.isFamily ha).plain hN).append h₂.plain, fun u hu hgen => ?_⟩
  have hr : IsReadable J R (q ++ (u ++ a)) :=
    isReadable_append.2 ⟨rq, isReadable_append.2 ⟨.of_gen hgen, ra⟩⟩
  have hpath : IsPath m (q ++ (u ++ a)) [] := hq.append (hu.append ha)
  have h₃ := (represents_readWord hpath hr hN).append h₂
  refine ⟨(p ++ (cupsWord m).map (Slice.whisker · [] m)) ++
      ((q ++ (u ++ a)).map (Slice.whisker · [] N) ++
        (capsWord (dualEnds m)).map (Slice.whisker · [] [])), ?_,
    _, _, m ++ N, _, _, rfl, hp.append h₁.plain.path, ?_, hN.append_left _, hX.append h₁, h₃, ?_⟩
  · simpa using ((wordIsotopic_zigzag_src hpath).appendLeft hp).symm
  · simpa using (hpath.whisker [] N).append h₂.plain.path
  · simp [readWord_append, readWord_of_gen hgen]

/-- The piece in the middle is opened beside the strands of a based line above it. -/
theorem exists_isOpened_below (hb : IsPath [] b S) (hp : IsPath T p m) (hq : IsPath m q [])
    (rb : IsReadable J R b) (rp : IsReadable J R p) (rq : IsReadable J R q) (hm : IsBased base m) :
    ∃ (N : List (TangleEnd κ)) (B A : List (Slice κ Coupon)), IsBased base N ∧
      IsPlain red [] (S ++ N) B ∧ IsPlain red (T ++ N) [] A ∧
      ∀ u : List (Slice κ Coupon), IsPath S u T →
        (∀ x ∈ u, ∀ s t (box : Coupon s t), x.gen ≠ .coupon box) →
        ∃ w, WordIsotopic [] [] (b ++ (u ++ (p ++ q))) w ∧
          IsOpened J R w (B ++ (u.map (Slice.whisker · [] N) ++ A)) := by
  obtain ⟨Y, hY⟩ := exists_represents hq rq (hm.append_right _)
  have h₁ := represents_cupsWord (J := J) (R := R) (dualEnds m) []
  have h₂ := represents_capsWord (J := J) (R := R) m m
  rw [dualEnds_dualEnds, List.append_nil] at h₁
  set N := dualEnds m ++ m
  have hN : IsBased base N := hm.append_left _
  refine ⟨N, (cupsWord (dualEnds m)).map (Slice.whisker · [] []) ++ readWord J b N,
    readWord J p N ++ ((capsWord m).map (Slice.whisker · [] m) ++ Y), hN,
    h₁.plain.append ((rb.isFamily hb).plain hN),
    ((rp.isFamily hp).plain hN).append (h₂.plain.append hY.plain), fun u hu hgen => ?_⟩
  have hr : IsReadable J R (b ++ (u ++ p)) :=
    isReadable_append.2 ⟨rb, isReadable_append.2 ⟨.of_gen hgen, rp⟩⟩
  have hpath : IsPath [] (b ++ (u ++ p)) m := hb.append (hu.append hp)
  have h₃ := h₁.append (represents_readWord hpath hr hN)
  refine ⟨((cupsWord (dualEnds m)).map (Slice.whisker · [] []) ++
      (b ++ (u ++ p)).map (Slice.whisker · [] N)) ++
        ((capsWord m).map (Slice.whisker · [] m) ++ q), ?_,
    _, _, m ++ N, _, _, rfl, ?_, h₂.plain.path.append hq, hN.append_left _, h₃, h₂.append hY, ?_⟩
  · simpa using ((wordIsotopic_zigzag_tgt hpath).appendRight hq).symm
  · simpa using h₁.plain.path.append (hpath.whisker [] N)
  · simp [N, readWord_append, readWord_of_gen hgen]

/-- **A closed word with a variable piece in the middle** is opened to a closed plain word with this
piece in the middle, the rest of which does not depend on the piece. -/
theorem exists_isOpened_middle (hb : IsPath [] b S) (ha : IsPath T a []) (rb : IsReadable J R b)
    (ra : IsReadable J R a) {c : κ} (hc : base c) (ho : Occurs c (b ++ a)) :
    ∃ (N : List (TangleEnd κ)) (B A : List (Slice κ Coupon)), IsBased base N ∧
      IsPlain red [] (S ++ N) B ∧ IsPlain red (T ++ N) [] A ∧
      ∀ u : List (Slice κ Coupon), IsPath S u T →
        (∀ x ∈ u, ∀ s t (box : Coupon s t), x.gen ≠ .coupon box) →
        ∃ w, WordIsotopic [] [] (b ++ (u ++ a)) w ∧
          IsOpened J R w (B ++ (u.map (Slice.whisker · [] N) ++ A)) := by
  rcases occurs_append.1 ho with ⟨x, hx, e, he, rfl⟩ | ⟨x, hx, e, he, rfl⟩ <;>
    obtain ⟨p, q, rfl⟩ := List.append_of_mem hx <;>
    rw [List.append_cons] at *
  · obtain ⟨m, hp, hq⟩ := isPath_append_iff.1 hb
    obtain ⟨rp, rq⟩ := isReadable_append.1 rb
    obtain rfl : x.tgt = m := (isPath_append_iff.1 hp).choose_spec.2.2
    simpa using exists_isOpened_above hp hq ha rp rq ra ⟨e, he, hc⟩
  · obtain ⟨m, hp, hq⟩ := isPath_append_iff.1 ha
    obtain ⟨rp, rq⟩ := isReadable_append.1 ra
    obtain rfl : x.tgt = m := (isPath_append_iff.1 hp).choose_spec.2.2
    exact exists_isOpened_below hb hp hq rb rp rq ⟨e, he, hc⟩

end Words

section Value

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
  [Canon.RibbonCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F} {red : C → Prop} {I : ObjectProperty C}
  {hj : IsRightDualCoend F j} {hI : ModifiedTrace.IsIdeal I}
  {J : ∀ ⦃s t : List (TangleEnd C)⦄, Box C s t → List (TangleEnd C) → List (Sl C)}

omit [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The value of a readable graph is that of every plain word in the place of one of its words. -/
theorem openedValue_eq_of_isGraphWord {t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) → k}
    {ht : ∀ (P Q : I.FullSubcategory) (f : P.obj ⟶ Q.obj) (g : Q.obj ⟶ P.obj),
      t P (f ≫ g) = t Q (g ≫ f)} {G : ClosedGraph C}
    (hG : IsReadableGraph J (valueExchange hj α red hI ht) G) {w Z : List (Sl C)}
    (hw : IsGraphWord G w) (hZ : IsOpened J (valueExchange hj α red hI ht) w Z) :
    openedValue hj α red hI ht J G = value j α red t Z := by
  obtain ⟨G', d, hiso, hd, p, q, e⟩ := hw
  have hG' := hG.of_isIsotopic hiso
  obtain ⟨Z₀, hZ₀⟩ := hG'.exists_isOpened hd
  rw [openedValue_eq hG hiso hd hZ₀]
  exact (value_eq_of_rel (hZ₀.unique_of_equivalent e (hG'.isReadable hd) hZ) hZ₀.isAdmissible).2

/-- **The blow-down.** A red circle of framing `ε = ±1` on the horizontal unit circle, beside a
readable graph that misses the wall of the cylinder over it, gives the scalar of `ε` times the value
of the graph with `-ε` full twists, if the circle may be run backwards and one colour is absent from
the graph. -/
theorem openedValue_redLoops_blowDown (t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k)
    (ht : ∀ (P Q : I.FullSubcategory) (f : P.obj ⟶ Q.obj) (g : Q.obj ⟶ P.obj),
      t P (f ≫ g) = t Q (g ≫ f)) {dp dm : k}
    (hΦ : ∀ (o : Bool) (A : C), ∃ Φ : A ⊗ F ⟶ A,
      (∀ U : C, A ◁ ((twist U).hom ▷ (Uᘁ : C) ≫ (β_ U (Uᘁ : C)).hom ≫ j U) ≫ Φ =
        (α_ A U (Uᘁ : C)).inv ≫ circleBody o A U ▷ (Uᘁ : C) ≫ (α_ A U (Uᘁ : C)).hom ≫
          A ◁ pivotalEvaluation U ≫ (ρ_ A).hom) ∧
      A ◁ α ≫ Φ = (bif o then dp else dm) • ((ρ_ A).hom ≫ kinkMap (!o) A))
    {ρ ρ' : C} (hρ : red ρ) (R R' : ClosedGraph C)
    (hR : IsReadableGraph J (valueExchange hj α red hI (t := fun P f => t P f) ht) R)
    (hρ' : ∀ e, R.1.strandColour e ≠ ρ') (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (K : SpatialFramedLink)
    (hK : K.numComponents = 1) (hcirc : ∀ i, range (K.curve i) = horizontalUnitCircle)
    (hf : ∀ i, K.framingNumber i = ε) (hwall : Disjoint R.1.image twistWall)
    (hR' : EmbeddedRibbonGraph.IsCarriedBy (fullTwist (-ε)) R.1 R'.1)
    (hd : Disjoint K.toFramedLink.image R.1.image)
    (hrev : ∀ σ hd', openedValue hj α red hI (t := fun P f => t P f) ht J
        (redLoops ρ R (K.reverseComponents σ) hd') =
      openedValue hj α red hI (t := fun P f => t P f) ht J (redLoops ρ R K hd)) :
    openedValue hj α red hI (t := fun P f => t P f) ht J (redLoops ρ R K hd) =
      signFactor dp dm ε * openedValue hj α red hI (t := fun P f => t P f) ht J R' := by
  obtain ⟨e, he⟩ := hR.2
  obtain ⟨o, σ, hd', s, r, b, a, rfl, hb, ha, hocc, hw, hw'⟩ :=
    exists_blowDown_words_of_framing ρ R R' e hρ' ε hε K hK hcirc hf hwall hR' hd
  have hR'₀ := hR.of_isCarriedBy hR' R'.1.isCarriedBy_id
  have hr : IsReadable J (valueExchange hj α red hI (t := fun P f => t P f) ht) (b ++
      ((fullTurnWord (!o) s).map (Slice.whisker · [] r) ++ a)) := by
    obtain ⟨G, d, hiso, hdr, p, q, e⟩ := hw'
    exact (isReadable_iff_of_equivalent e).1 ((hR'₀.of_isIsotopic hiso).isReadable hdr)
  obtain ⟨N, B, A, ⟨c, hcN, hcr, hcI⟩, hB, hA, hmid⟩ := exists_isOpened_middle hb ha
    (isReadable_append.1 hr).1 (isReadable_append.1 (isReadable_append.1 hr).2).2 he (hocc e)
  have plain : ∀ {W : List (Slice C (NoCoupon C))}, ∀ x ∈ (W.map Slice.liftNoCoupon).map
      (Slice.whisker · [] r), ∀ s t (box : Box C s t), x.gen ≠ .coupon box :=
    fun x hx _ _ box h => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact gen_ne_coupon_of_mem_map_liftNoCoupon hy box h
  obtain ⟨w₁, e₁, h₁⟩ := hmid _ (isPath_kinkedCircleWord o s ρ r)
    (map_liftNoCoupon_kinkedCircleWord (Coupon := Box C) o s ρ o ▸ plain)
  obtain ⟨w₂, e₂, h₂⟩ := hmid ((fullTurnWord (!o) s).map (Slice.whisker · [] r))
    (by simpa using (isPath_fullTurnWord (Coupon := Box C) (!o) s).whisker [] r)
    (map_liftNoCoupon_fullTurnWord (Coupon := Box C) (!o) s ▸ plain)
  obtain ⟨z, hz, hzc⟩ : ∃ z ∈ (nf red B).ends, z.1 = c.1 := by
    rcases exists_mem_ends (red := red) hB.path (a := c) (by simp [hcN]) hcr with
      ⟨d, hd, -⟩ | ⟨d, hd, hd'⟩
    exacts [absurd hd List.not_mem_nil, ⟨d, hd, hd'⟩]
  have trans : ∀ {G : ClosedGraph C} {u v : List (Sl C)}, IsGraphWord G u → WordIsotopic [] [] u v →
      IsGraphWord G v := fun ⟨G', d, hiso, hdr, h⟩ h' => ⟨G', d, hiso, hdr, h.trans h'⟩
  rw [← hrev σ hd', openedValue_eq_of_isGraphWord (hR.withLoops _ _ hd') (trans hw e₁) h₁,
    openedValue_eq_of_isGraphWord hR'₀ (trans hw' e₂) h₂]
  have key := value_kinkedCircle hj hI t ht o hρ (hΦ o) (s := s) (r := r ++ N)
    (by simpa using hB.path) (by simpa using hA.path) (isSeparated_iff.2 hB.blue)
    (isSeparated_iff.2 hA.blue) (List.mem_append_left _ hz) (hzc ▸ hcI)
  simp only [map_whisker_map_whisker, List.nil_append] at key ⊢
  rw [key]
  cases o <;> simp [signFactor]

/-- **The value of readable graphs obeys the laws of red loops**, if red loops may be run backwards,
the element blows kinked circles down for nonzero scalars and every finite set misses a colour. -/
theorem redLaws_openedValue (t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k)
    (ht : ∀ (P Q : I.FullSubcategory) (f : P.obj ⟶ Q.obj) (g : Q.obj ⟶ P.obj),
      t P (f ≫ g) = t Q (g ≫ f)) {dp dm : k} (hp : dp ≠ 0) (hm : dm ≠ 0)
    (hΦ : ∀ (o : Bool) (A : C), ∃ Φ : A ⊗ F ⟶ A,
      (∀ U : C, A ◁ ((twist U).hom ▷ (Uᘁ : C) ≫ (β_ U (Uᘁ : C)).hom ≫ j U) ≫ Φ =
        (α_ A U (Uᘁ : C)).inv ≫ circleBody o A U ▷ (Uᘁ : C) ≫ (α_ A U (Uᘁ : C)).hom ≫
          A ◁ pivotalEvaluation U ≫ (ρ_ A).hom) ∧
      A ◁ α ≫ Φ = (bif o then dp else dm) • ((ρ_ A).hom ≫ kinkMap (!o) A))
    (hfresh : ∀ S : Set C, S.Finite → ∃ X, X ∉ S) {ρ : C} (hρ : red ρ)
    (hrev : ∀ (G : ClosedGraph C) (L : SpatialFramedLink) (s : Fin L.numComponents → Bool)
      (hd : Disjoint L.toFramedLink.image G.1.image)
      (hd' : Disjoint (L.reverseComponents s).toFramedLink.image G.1.image),
      IsReadableGraph J (valueExchange hj α red hI (t := fun P f => t P f) ht) G →
      openedValue hj α red hI (t := fun P f => t P f) ht J
          (redLoops ρ G (L.reverseComponents s) hd') =
        openedValue hj α red hI (t := fun P f => t P f) ht J (redLoops ρ G L hd)) :
    RedLaws (openedValue hj α red hI (t := fun P f => t P f) ht J) ρ
      (IsReadableGraph J (valueExchange hj α red hI (t := fun P f => t P f) ht)) dp dm where
  adm_congr h hG := hG.of_isIsotopic h
  adm_carried hf hg hG := hG.of_isCarriedBy hf hg
  adm_withLoops L hd hG := hG.withLoops L _ hd
  value_congr h hG := openedValue_eq_of_isIsotopic hG h
  value_reverse G L s hd hd' hG := hrev G L s hd hd' hG
  blowDown R R' ε hε K hK hcirc hf hwall hcar hd hR := by
    obtain ⟨ρ', hρ'⟩ := hfresh _ (Set.finite_range R.1.strandColour)
    exact openedValue_redLoops_blowDown t ht hΦ hρ R R' hR (fun e he => hρ' ⟨e, he⟩) ε hε K hK hcirc
      hf hwall hcar hd fun σ hd' => hrev R K σ hd hd' hR
  dp_ne_zero := hp
  dm_ne_zero := hm

end Value

end DGGPR

end
