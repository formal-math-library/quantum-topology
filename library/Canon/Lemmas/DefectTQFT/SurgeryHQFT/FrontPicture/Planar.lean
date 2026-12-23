/-
Planar pieces of sliced pictures, placed by their arcs.
-/
import Canon.Lemmas.DefectTQFT.FRS.TwoPointDisc.Pieces
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.Push

/-!
# Planar pieces placed by arcs

In a piece with one turn the two places that turn round into each other are the ends of an arc,
and in a piece with one coupon the first and the last place below the coupon have arcs that run
into it.  These arcs tell where the turn or the coupon sits between the passing strands, also
where the signs alone do not.

## Main results

* `RibbonGraphB.Diagram.planarValue_cap_of_arc`,
  `RibbonGraphB.Diagram.planarValue_cup_of_arc`: the pieces with a turn.
* `RibbonGraphB.Diagram.planarValue_coupon_of_arcs`: the piece with a coupon.
-/

open CategoryTheory MonoidalCategory Set Autonomous Autonomous.WordCat
open TangleB.RibbonCat
open TangleB (FramedHom)
open DefectTQFT.FrobeniusNetwork

universe v u

noncomputable section

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X Y B B' : Boundary C} {E : Diagram B B'} {T : Diagram X Y} {a b : ℝ}

/-- An arc of a diagram between the heights of a piece is seen in the piece with connected
image. -/
theorem exists_arc_image (h : IsPiece T E a b) (r : Fin E.graph.ribbons) {s₀ s₁ : ℝ}
    (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) (hs₁ : s₁ ∈ Icc (0 : ℝ) 1)
    (hmem : ∀ s ∈ uIcc s₀ s₁, (E.strand r s).2.2 ∈ Icc a b) :
    ∃ K : Set (ℝ × ℝ × ℝ), _root_.IsPreconnected K ∧ K ⊆ ⋃ ρ, T.strand ρ '' Icc 0 1 ∧
      scaleHeight a b (E.strand r s₀) ∈ K ∧ scaleHeight a b (E.strand r s₁) ∈ K := by
  refine ⟨(fun s => scaleHeight a b (E.strand r s)) '' uIcc s₀ s₁,
    isPreconnected_uIcc.image _ ?_, ?_, mem_image_of_mem _ left_mem_uIcc,
    mem_image_of_mem _ right_mem_uIcc⟩
  · have hc := (E.strand_contDiff r).continuous
    exact ((hc.fst).prodMk ((hc.snd.fst).prodMk
      ((hc.snd.snd.sub continuous_const).div_const _))).continuousOn
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨ρ, σ, hσ, e, -⟩ := h.exists_of_point r (uIcc_subset_Icc hs₀ hs₁ hs) (hmem s hs)
    exact mem_iUnion.2 ⟨ρ, σ, hσ, e⟩

/-- The colourings of the trace of a piece agree at places joined by an arc. -/
theorem eq_of_mem_colourings_arc (h : IsPiece T E a b) (r : Fin E.graph.ribbons) {s₀ s₁ : ℝ}
    (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) (hs₁ : s₁ ∈ Icc (0 : ℝ) 1)
    (hmem : ∀ s ∈ uIcc s₀ s₁, (E.strand r s).2.2 ∈ Icc a b) {α : Type*} {e : α → ℝ × ℝ}
    {g : α → Bool} {F : planarTrace T → Bool} (hF : F ∈ colourings (planarTrace T) e g) {i j : α}
    (hi : scaleTrace a b (E.strand r s₀).2 = e i) (hj : scaleTrace a b (E.strand r s₁).2 = e j) :
    g i = g j := by
  obtain ⟨K, hK, hsub, h₀, h₁⟩ := exists_arc_image h r hs₀ hs₁ hmem
  refine eq_of_mem_colourings hF (hK.image _ continuous_snd.continuousOn) ?_ ⟨_, h₀, hi⟩
    ⟨_, h₁, hj⟩
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨ρ, σ, hσ, e⟩ := mem_iUnion.1 (hsub hp)
  exact Or.inl (mem_iUnion.2 ⟨ρ, σ, hσ, congrArg Prod.snd e⟩)

/-- The colour `true` up to the place `i` alone. -/
theorem exists_admitted_cap (n : ℕ) (i : ℕ) {m : ℕ} (hm : m + 2 ≤ n) (hne : m ≠ i) :
    ∃ (L R : List Bool) (x : Bool), L.length = m ∧ R.length = n - (m + 2) ∧
      List.ofFn (fun j : Fin n => decide (j.1 ≤ i)) = L ++ ([x, x] ++ R) := by
  set l := List.ofFn (fun j : Fin n => decide (j.1 ≤ i)) with hl
  have hlen : l.length = n := List.length_ofFn
  refine ⟨l.take m, l.drop (m + 2), decide (m ≤ i), by simp [hlen]; omega, by simp [hlen], ?_⟩
  have e₁ : decide (m + 1 ≤ i) = decide (m ≤ i) := by
    rw [decide_eq_decide]; omega
  conv_lhs => rw [← List.take_append_drop m l]
  rw [List.drop_eq_getElem_cons (by omega : m < l.length),
    List.drop_eq_getElem_cons (by omega : m + 1 < l.length)]
  simp only [hl, List.getElem_ofFn, e₁, List.cons_append, List.nil_append]

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsRibbon θ) (h : IsPiece T E a b)
  (hplane : ∀ T' : Diagram X Y, IsPiece T' E a b → T'.InCentrePlane) (hab : a < b)
  (hX : X.IsCentred) (hY : Y.IsCentred)

include h hplane hab in
/-- **A piece with one cap**, between the places joined by an arc. -/
theorem planarValue_cap_of_arc (hann : ∀ r, E.graph.annular r = false)
    (hc : ∀ c, ∀ q ∈ unitSquare, (E.plaque c q).2.2 ∉ Icc a b)
    (hone : HasOneHorizontalBetween E a b) {Lc Mc Rc : List (C × Bool)} (d : Bool)
    (hm : Mc.map Prod.snd = (Gen.cap d : Gen sig).dom)
    (hA : (genClass (.cap d)).Admits (Mc.map Prod.fst) [])
    (r : Fin E.graph.ribbons) {s₀ s₁ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) (hs₁ : s₁ ∈ Icc (0 : ℝ) 1)
    (hmem : ∀ s ∈ uIcc s₀ s₁, (E.strand r s).2.2 ∈ Icc a b)
    (h₀ : ∀ i, i.1 = Lc.length → edgePoints X false i = scaleTrace a b (E.strand r s₀).2)
    (h₁ : ∀ i, i.1 = Lc.length + 1 → edgePoints X false i = scaleTrace a b (E.strand r s₁).2)
    (hx : X.colWord = Lc ++ (Mc ++ Rc)) (hy : Y.colWord = Lc ++ ([] ++ Rc)) :
    planarValue hθ T hX hY = (castIso signedObj hx).hom ≫
      listWhiskerLeft signedObj Lc ((appIso signedObj Mc Rc).hom ≫
        (genClass (.cap d)).cval hθ Mc [] ▷ listObj signedObj Rc ≫
          (appIso signedObj [] Rc).inv) ≫ (castIso signedObj hy).inv := by
  have hMc : Mc.length = 2 := by simpa [Gen.dom, sig] using congrArg List.length hm
  have lx : X.colWord.length = Lc.length + (2 + Rc.length) := by simp [hx, hMc]
  have ly : Y.colWord.length = Lc.length + Rc.length := by simp [hy]
  refine h.planarValue_eq_turn_of_plane hθ hplane hann hab hc hone hX hY (by omega)
    (Mc := Mc) (Mc' := []) (.cap d) hm rfl hA (fun l G R hG hl hl' hcol => ?_) hx hy
  have lX : X.colWord.length = l.length + (G.dom.length + R.length) := by
    simpa using congrArg List.length hl
  have lY : Y.colWord.length = l.length + (G.cod.length + R.length) := by
    simpa using congrArg List.length hl'
  obtain ⟨t, rfl⟩ : ∃ t, G = .cap t := by
    obtain ⟨t, rfl | rfl⟩ := hG
    · simp only [Gen.dom, Gen.cod, sig, List.length_cons, List.length_nil] at lX lY
      omega
    · exact ⟨t, rfl⟩
  simp only [Gen.dom, Gen.cod, sig, List.length_cons, List.length_nil] at lX lY
  have hlen : l.length = Lc.length := by
    by_contra hne
    obtain ⟨L, R', x, hL, hR, e⟩ := exists_admitted_cap X.colWord.length Lc.length
      (m := l.length) (by omega) hne
    obtain ⟨F, hF⟩ := hcol (fun j => decide (j.1 ≤ Lc.length))
      (fun j => (L ++ R').get (j.cast (by simp [hL, hR]; omega))) <| by
        refine (admits_slabClass_iff FramedHom.stacking _).2 ⟨L, [x, x], [], R', e, ?_, hL,
          by simp only; omega, x, rfl, rfl⟩
        rw [List.nil_append]
        exact List.ext_getElem (by simp [hL, hR]; omega) fun k _ _ => by simp
    have := eq_of_mem_colourings_arc h r hs₀ hs₁ hmem hF
      (i := Sum.inl ⟨Lc.length, by omega⟩) (j := Sum.inl ⟨Lc.length + 1, by omega⟩)
      (h₀ _ rfl).symm (h₁ _ rfl).symm
    simp at this
  rw [hx, List.map_append, List.map_append] at hl
  obtain ⟨rfl, hl₂⟩ := List.append_inj hl (by simp [hlen])
  obtain ⟨hg, rfl⟩ := List.append_inj hl₂ (by simp [Gen.dom, sig, hMc])
  refine ⟨rfl, ?_, rfl⟩
  rw [hm] at hg
  cases t <;> cases d <;> simp_all [Gen.dom, sig]

include h hplane hab in
/-- **A piece with one cup**, between the places joined by an arc. -/
theorem planarValue_cup_of_arc (hann : ∀ r, E.graph.annular r = false)
    (hc : ∀ c, ∀ q ∈ unitSquare, (E.plaque c q).2.2 ∉ Icc a b)
    (hone : HasOneHorizontalBetween E a b) {Lc Mc' Rc : List (C × Bool)} (d : Bool)
    (hm : Mc'.map Prod.snd = (Gen.cup d : Gen sig).cod)
    (hA : (genClass (.cup d)).Admits [] (Mc'.map Prod.fst))
    (r : Fin E.graph.ribbons) {s₀ s₁ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) (hs₁ : s₁ ∈ Icc (0 : ℝ) 1)
    (hmem : ∀ s ∈ uIcc s₀ s₁, (E.strand r s).2.2 ∈ Icc a b)
    (h₀ : ∀ i, i.1 = Lc.length → edgePoints Y true i = scaleTrace a b (E.strand r s₀).2)
    (h₁ : ∀ i, i.1 = Lc.length + 1 → edgePoints Y true i = scaleTrace a b (E.strand r s₁).2)
    (hx : X.colWord = Lc ++ ([] ++ Rc)) (hy : Y.colWord = Lc ++ (Mc' ++ Rc)) :
    planarValue hθ T hX hY = (castIso signedObj hx).hom ≫
      listWhiskerLeft signedObj Lc ((appIso signedObj [] Rc).hom ≫
        (genClass (.cup d)).cval hθ [] Mc' ▷ listObj signedObj Rc ≫
          (appIso signedObj Mc' Rc).inv) ≫ (castIso signedObj hy).inv := by
  have hMc : Mc'.length = 2 := by simpa [Gen.cod, sig] using congrArg List.length hm
  have ly : Y.colWord.length = Lc.length + (2 + Rc.length) := by simp [hy, hMc]
  have lx : X.colWord.length = Lc.length + Rc.length := by simp [hx]
  refine h.planarValue_eq_turn_of_plane hθ hplane hann hab hc hone hX hY (by omega)
    (Mc := []) (Mc' := Mc') (.cup d) rfl hm hA (fun l G R hG hl hl' hcol => ?_) hx hy
  have lX : X.colWord.length = l.length + (G.dom.length + R.length) := by
    simpa using congrArg List.length hl
  have lY : Y.colWord.length = l.length + (G.cod.length + R.length) := by
    simpa using congrArg List.length hl'
  obtain ⟨t, rfl⟩ : ∃ t, G = .cup t := by
    obtain ⟨t, rfl | rfl⟩ := hG
    · exact ⟨t, rfl⟩
    · simp only [Gen.dom, Gen.cod, sig, List.length_cons, List.length_nil] at lX lY
      omega
  simp only [Gen.dom, Gen.cod, sig, List.length_cons, List.length_nil] at lX lY
  have hlen : l.length = Lc.length := by
    by_contra hne
    obtain ⟨L, R', x, hL, hR, e⟩ := exists_admitted_cap Y.colWord.length Lc.length
      (m := l.length) (by omega) hne
    obtain ⟨F, hF⟩ := hcol (fun j => (L ++ R').get (j.cast (by simp [hL, hR]; omega)))
      (fun j => decide (j.1 ≤ Lc.length)) <| by
        refine (admits_slabClass_iff FramedHom.stacking _).2 ⟨L, [], [x, x], R', ?_, e, hL,
          by simp only; omega, x, rfl, rfl⟩
        rw [List.nil_append]
        exact List.ext_getElem (by simp [hL, hR]; omega) fun k _ _ => by simp
    have := eq_of_mem_colourings_arc h r hs₀ hs₁ hmem hF
      (i := Sum.inr ⟨Lc.length, by omega⟩) (j := Sum.inr ⟨Lc.length + 1, by omega⟩)
      (h₀ _ rfl).symm (h₁ _ rfl).symm
    simp at this
  rw [hy, List.map_append, List.map_append] at hl'
  obtain ⟨rfl, hl₂⟩ := List.append_inj hl' (by simp [hlen])
  obtain ⟨hg, rfl⟩ := List.append_inj hl₂ (by simp [Gen.cod, sig, hMc])
  refine ⟨rfl, ?_, rfl⟩
  rw [hm] at hg
  cases t <;> cases d <;> simp_all [Gen.cod, sig]

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- A connected set in the ribbons of a diagram lies in one of them. -/
theorem exists_ribbon_of_preconnected (D : Diagram X Y)
    {K : Set (ℝ × ℝ × ℝ)} (hK : _root_.IsPreconnected K)
    (hsub : K ⊆ ⋃ ρ, D.strand ρ '' Icc 0 1) {p q : ℝ × ℝ × ℝ} (hp : p ∈ K) (hq : q ∈ K)
    {ρ : Fin D.graph.ribbons} (hρ : p ∈ D.strand ρ '' Icc 0 1) : q ∈ D.strand ρ '' Icc 0 1 := by
  have hcl : ∀ σ, IsClosed (D.strand σ '' Icc 0 1) := fun σ =>
    (isCompact_Icc.image (D.strand_contDiff σ).continuous).isClosed
  have hdis : Disjoint (D.strand ρ '' Icc 0 1) (⋃ σ ∈ {σ | σ ≠ ρ}, D.strand σ '' Icc 0 1) := by
    refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨σ, hσ, s', hs', rfl⟩ := mem_iUnion₂.1 hx'
    obtain ⟨s, hs, e⟩ := hx
    exact hσ (D.strand_injective σ ρ s' s hs' hs e.symm).1
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hK (D.strand ρ '' Icc 0 1)
      (⋃ σ ∈ {σ | σ ≠ ρ}, D.strand σ '' Icc 0 1) (hcl ρ)
      ((Set.toFinite _).isClosed_biUnion fun σ _ => hcl σ) (fun x hx => by
        obtain ⟨σ, hσ⟩ := mem_iUnion.1 (hsub hx)
        by_cases e : σ = ρ
        · exact Or.inl (e ▸ hσ)
        · exact Or.inr (mem_iUnion₂.2 ⟨σ, e, hσ⟩))
      (by rw [hdis.inter_eq, inter_empty]) with hl | hr
  · exact hl hq
  · exact absurd (hr hp) (disjoint_left.1 hdis hρ)

include h hplane hab in
/-- **A piece with one coupon**, over the places from which arcs run into it. -/
theorem planarValue_coupon_of_arcs
    (hmono : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (E.strand r s).2.2 ∈ Icc a b →
      (deriv (E.strand r) s).2.2 ≠ 0)
    {c₀ : Fin E.graph.coupons}
    (hends : ∀ r e top, (r, e) ∈ E.graph.legs c₀ top → e = !top ∧ E.graph.dir r = true)
    (hrect : ∃ l r lo hi : ℝ, l < r ∧ lo < hi ∧
      ∀ q ∈ unitSquare, E.plaque c₀ q = (1 / 2, l + (r - l) * q.1, lo + (hi - lo) * q.2))
    (hne₀ : ∃ top, E.graph.legs c₀ top ≠ [])
    (hin : ∀ q ∈ unitSquare, (E.plaque c₀ q).2.2 ∈ Ioo a b)
    (honly : ∀ c, ∀ q ∈ unitSquare, (E.plaque c q).2.2 ∈ Icc a b → c = c₀)
    {Lc Mc Mc' Rc : List (C × Bool)}
    (f : tensorList (Mc.map signedObj) ⟶ tensorList (Mc'.map signedObj))
    (hf : Arrow.mk f = Arrow.mk (E.colouring.coupon c₀))
    (hlegs : ∀ top, (E.graph.legs c₀ top).map (fun p => (E.colouring.ribbon p.1, true)) =
      if top then Mc' else Mc)
    (hMc : Mc ≠ [])
    (harc : ∀ k, k = 0 ∨ k + 1 = Mc.length → ∃ r, (r, true) ∈ E.graph.legs c₀ false ∧
      ∃ s₀ ∈ Icc (0 : ℝ) 1, (∀ s ∈ Icc s₀ 1, (E.strand r s).2.2 ∈ Icc a b) ∧
        ∀ i, i.1 = Lc.length + k → edgePoints X false i = scaleTrace a b (E.strand r s₀).2)
    (hx : X.colWord = Lc ++ (Mc ++ Rc)) (hy : Y.colWord = Lc ++ (Mc' ++ Rc)) :
    planarValue hθ T hX hY = (castIso signedObj hx).hom ≫
      listWhiskerLeft signedObj Lc ((appIso signedObj Mc Rc).hom ≫
        ((tensorListIso signedObj Mc).inv ≫ f ≫ (tensorListIso signedObj Mc').hom) ▷
          listObj signedObj Rc ≫ (appIso signedObj Mc' Rc).inv) ≫
      (castIso signedObj hy).inv := by
  refine h.planarValue_eq_uprightCoupon_of_plane hθ hplane hab hmono hends hrect hne₀ hin honly
    hX hY f hf hlegs (fun T' hfig hu L em => ?_) hx hy
  have h' : IsPiece T' E a b := by rw [IsPiece, hfig]; exact h
  have lm : L.below.length = Mc.length := by rw [← em, List.length_map]
  have lw : X.colWord.length = L.lefts.length + (L.below.length + L.rights.length) := by
    simp [(L.colWord_face_split hu hX hY).1]
  have lx : X.colWord.length = Lc.length + (Mc.length + Rc.length) := by simp [hx]
  have hpos : 0 < Mc.length := List.length_pos_iff.2 hMc
  -- the places of the legs below
  have key : ∀ k, k = 0 ∨ k + 1 = Mc.length → L.lefts.length ≤ Lc.length + k ∧
      Lc.length + k < L.lefts.length + Mc.length := by
    intro k hk
    obtain ⟨r, hr, s₀, hs₀, hmem, hplace⟩ := harc k hk
    have hk' : Lc.length + k < X.colWord.length := by rcases hk with hk | hk <;> omega
    -- the end of the arc is on the bottom base
    obtain ⟨xs, -, hx01, hF⟩ := E.legs_attached c₀ false
    obtain ⟨n, hn⟩ := List.mem_iff_get.1 hr
    have hl := hF.get (i := n.1) n.2 (hF.length_eq ▸ n.2)
    rw [Fin.eta, hn] at hl
    set x := xs.get ⟨n.1, hF.length_eq ▸ n.2⟩
    have hq : (x, level false) ∈ unitSquare :=
      ⟨Ioo_subset_Icc_self (hx01 _ (List.get_mem _ _)), by simp [level]⟩
    obtain ⟨K, hK, hsub, k₀, k₁⟩ := exists_arc_image h' r hs₀ (right_mem_Icc.2 zero_le_one)
      (fun s hs => hmem s (by rwa [uIcc_of_le hs₀.2] at hs))
    obtain ⟨c', e', -⟩ := h'.exists_of_coupon c₀ hq (Ioo_subset_Icc_self (hin _ hq))
    obtain rfl := L.unique c'
    obtain ⟨ρ, σ, hσ, eσ⟩ := mem_iUnion.1 (hsub k₁)
    obtain ⟨eb, top, hleg, rfl, htop⟩ := T'.strand_plaque ρ L.coupon σ (x, level false) hσ hq
      (eσ.trans (by rw [e' _ hq]; exact congrArg _ hl.1))
    obtain rfl : top = false := by cases top <;> simp [level] at htop ⊢
    rw [L.legs_false] at hleg
    have hb : ρ ∈ L.below := by
      obtain ⟨ρ', hρ', e⟩ := List.mem_map.1 hleg
      cases e
      exact hρ'
    -- its start is the end of a leg below
    obtain ⟨τ, hτ, eτ⟩ := exists_ribbon_of_preconnected T' hK hsub k₁ k₀
      ⟨_, hσ, eσ⟩
    have hp := hplace ⟨Lc.length + k, hk'⟩ rfl
    have hheight : ribbonHeight T' ρ τ = 0 := by
      have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) eτ
      rw [show ribbonHeight T' ρ τ = (T'.strand ρ τ).2.2 from rfl, this]
      exact (congrArg Prod.snd hp).symm.trans (by simp [edgePoints, level])
    have hτ0 : τ = 0 := injOn_ribbonHeight (D := T') (fun ρ' s hs => by
        intro h0
        obtain ⟨r', s', hs', hm', -, hz⟩ := h'.exists_horizontal hab ρ' hs h0
        exact hmono r' s' hs' hm' hz) ρ hτ (left_mem_Icc.2 zero_le_one)
      (hheight.trans (L.below_ends ρ hb).1.symm)
    subst hτ0
    have hy' : L.pos ρ 0 = place X ⟨Lc.length + k, hk'⟩ := by
      have e₁ := L.strand_eq ρ 0 (left_mem_Icc.2 zero_le_one)
      rw [hheight, eτ] at e₁
      exact ((congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e₁).symm).trans (congrArg Prod.fst hp).symm
    -- its place in the word
    obtain ⟨m, hm⟩ := List.mem_iff_get.1 hb
    have hmX : L.lefts.length + m.1 < X.colWord.length := by have := m.2; omega
    have hplaces := L.places_face hu hX hY false
    simp only [Bool.false_eq_true, if_false, CouponLanes.face, level] at hplaces
    have e₂ : place X ⟨L.lefts.length + m.1, hmX⟩ = L.pos ρ 0 := by
      rw [← places_getElem]
      simp only [hplaces, List.getElem_map, List.append_assoc]
      rw [List.getElem_append_right (by omega), List.getElem_append_left (by simp)]
      simp [← hm]
    have e₃ : Lc.length + k = L.lefts.length + m.1 := congrArg Fin.val
      ((strictMono_place hX).injective (hy'.symm.trans e₂.symm))
    have := m.2
    omega
  obtain ⟨k₁, k₂⟩ := key 0 (Or.inl rfl)
  obtain ⟨k₃, k₄⟩ := key (Mc.length - 1) (Or.inr (by omega))
  omega

end RibbonGraphB.Diagram

end
