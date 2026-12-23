/-
Moving the arcs of a sector by inner covariance of the two nets.
-/
import Canon.Lemmas.ConformalNet.CentralElement
import Canon.Lemmas.ConformalNet.Gluing
import Canon.Lemmas.ConformalNet.Intertwiners
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SupportedExtension

/-!
# Moving arcs inside a sector

Two embeddings of a bicoloured interval into one around the upper defect point that differ only
inside the white part are conjugate on every sector by a unitary of a white interval, by inner
covariance, strong additivity and locality.  The same holds for the black part.

## Main results

* `FieldTheoryResults.ConformalNets.exists_move_white`, `exists_move_black`: the unitaries.
-/

open Set VonNeumannAlgebra ConformalNet
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

variable {A B : Net}

/-- An embedding given by a function of the line that is the identity near both ends is onto. -/
theorem range_ofFun_eq {J : Interval} {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (hd : ∀ t, 0 < deriv Φ t) (hlo : Φ J.lo = J.lo) (hhi : Φ J.hi = J.hi) :
    ∃ φ : Interval.Emb J J, φ.IsPreserving ∧ φ.range = J.carrier ∧
      ∀ t : J.carrier, (φ t : ℝ) = Φ t := by
  have hmono : StrictMono Φ := strictMono_of_deriv_pos hd
  refine ⟨Interval.Emb.ofFun Φ hΦ (fun t _ => (hd t).ne') fun t ht =>
    ⟨hlo ▸ hmono.monotone ht.1, hhi ▸ hmono.monotone ht.2⟩, fun x y h => hmono h, ?_,
    fun _ => rfl⟩
  refine Subset.antisymm (by rintro _ ⟨x, rfl⟩; exact (_ : J.carrier).2) fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc J.lt.le hΦ.continuous.continuousOn
    (by rw [hlo, hhi]; exact hy)
  exact ⟨⟨x, hx⟩, rfl⟩

/-- The restriction of a bicoloured embedding to a segment is given by a smooth function with
positive derivative there. -/
theorem exists_pos_extension {I W : BiInterval} (g : BiInterval.Emb I W) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ (∀ t ∈ Icc I.lo I.hi, 0 < deriv F t) ∧
      ∀ t (ht : t ∈ I.toInterval.carrier), F t = g.toFun ⟨t, ht⟩ := by
  obtain ⟨F, hF, hFg⟩ := g.toEmb.exists_extension
  exact ⟨F, hF, fun t ht => g.toEmb.deriv_pos g.strictMono hF hFg ⟨t, ht⟩,
    fun t ht => (hFg ⟨t, ht⟩).1⟩

variable {D E : BicolouredNet A B}

/-- **Moving the white part.** Two embeddings that agree on the black part are conjugate by a
unitary of a white interval. -/
theorem exists_move_white (hA : A.IsConformal) (hD : D.IsDefect) (H : Sector D E)
    {I W : BiInterval} (hI : I.positive = true) (hW : W.IsUpper) (g₁ g₂ : BiInterval.Emb I W)
    (heq : ∀ x : I.toInterval.carrier, 0 ≤ (x : ℝ) → (g₁.toFun x : ℝ) = g₂.toFun x) :
    ∃ (J : Interval) (hJ : J.IsWhite) (u : (A.alg J).Elements), u ∈ unitary (A.alg J).Elements ∧
      ∀ x, H.white J hJ u * H.upper W hW (D.map g₁ x) =
        H.upper W hW (D.map g₂ x) * H.white J hJ u := by
  obtain ⟨δ₁, hδ₁, hn₁⟩ := g₁.eq_self_near
  obtain ⟨δ₂, hδ₂, hn₂⟩ := g₂.eq_self_near
  set δ : ℝ := min (min δ₁ δ₂) (-I.lo) with hδdef
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (neg_pos.2 I.lo_neg)
  set m : ℝ := -δ / 2 with hmdef
  have hm : m < 0 := by rw [hmdef]; linarith
  have hIm : I.lo < m := by linarith [min_le_right (min δ₁ δ₂) (-I.lo)]
  have hmI : m ≤ I.hi := hm.le.trans I.hi_pos.le
  have hnear : ∀ x : I.toInterval.carrier, |(x : ℝ)| < δ →
      (g₁.toFun x : ℝ) = x ∧ (g₂.toFun x : ℝ) = x := fun x hx =>
    ⟨hn₁ x (hx.trans_le ((min_le_left _ _).trans (min_le_left _ _))),
      hn₂ x (hx.trans_le ((min_le_left _ _).trans (min_le_right _ _)))⟩
  have habs : ∀ t, t < δ → -δ < t → |t| < δ := fun t h h' => abs_lt.2 ⟨h', h⟩
  let mI : I.toInterval.carrier := ⟨m, hIm.le, hmI⟩
  have hgm := hnear mI (habs m (hm.trans hδ) (by show -δ < -δ / 2; linarith))
  have hWm : W.lo < m := by
    have h := g₁.strictMono (show (⟨I.lo, I.toInterval.lo_mem⟩ : I.toInterval.carrier) < mI from hIm)
    exact (g₁.toFun _).2.1.trans_lt ((Subtype.coe_lt_coe.2 h).trans_eq hgm.1)
  -- the diffeomorphism
  obtain ⟨F₁, hF₁, hd₁, hv₁⟩ := exists_pos_extension g₁
  obtain ⟨F₂, hF₂, hd₂, hv₂⟩ := exists_pos_extension g₂
  set c : ℝ := (-2 + W.lo) / 2 with hc
  have hc2 : -2 < c := by linarith [hW.2.1]
  have hcW : c < W.lo := by linarith [hW.2.1]
  set c' : ℝ := (c + W.lo) / 2 with hc'
  have hmem : ∀ t ∈ Icc I.lo m, t ∈ I.toInterval.carrier := fun t ht => ⟨ht.1, ht.2.trans hmI⟩
  have hlo : ∀ (F : ℝ → ℝ) (g : BiInterval.Emb I W),
      (∀ t (ht : t ∈ I.toInterval.carrier), F t = g.toFun ⟨t, ht⟩) → c' < F I.lo :=
    fun F g hv => by
      rw [hv I.lo I.toInterval.lo_mem]
      exact lt_of_lt_of_le (by linarith) (g.toFun _).2.1
  have hfix : ∀ (F : ℝ → ℝ) (g : BiInterval.Emb I W),
      (∀ t (ht : t ∈ I.toInterval.carrier), F t = g.toFun ⟨t, ht⟩) →
      (∀ x : I.toInterval.carrier, |(x : ℝ)| < δ → (g.toFun x : ℝ) = x) →
      ∃ ε > (0 : ℝ), ∀ t ∈ Icc (m - ε) m, F t = t := fun F g hv hg =>
    ⟨min (m - I.lo) (δ / 4), lt_min (sub_pos.2 hIm) (by linarith), fun t ht => by
      have h₁ := min_le_left (m - I.lo) (δ / 4)
      have h₂ := min_le_right (m - I.lo) (δ / 4)
      have htI : t ∈ I.toInterval.carrier := ⟨by linarith [ht.1], ht.2.trans hmI⟩
      rw [hv t htI]
      exact hg _ (habs t (by linarith [ht.2]) (by show -δ < t; linarith [ht.1]))⟩
  obtain ⟨Φ, hΦ, hΦd, hΦeq, hΦc, ε, hε, hΦm⟩ := exists_supported_transition hF₁ hF₂ hIm
    (fun t ht => hd₁ t (hmem t ht)) (fun t ht => hd₂ t (hmem t ht))
    (hfix F₁ g₁ hv₁ fun x hx => (hnear x hx).1) (hfix F₂ g₂ hv₂ fun x hx => (hnear x hx).2)
    (hlo F₁ g₁ hv₁) (hlo F₂ g₂ hv₂)
  let J : Interval := ⟨c, m, hcW.trans hWm⟩
  have hJ : J.IsWhite := ⟨hc2, hm⟩
  obtain ⟨φ, hφ, hφr, hφv⟩ := range_ofFun_eq (J := J) hΦ hΦd
    (hΦc c (by linarith)) (hΦm m (by linarith))
  obtain ⟨u, hu, hux⟩ := hA.innerCovariance φ hφr
    ⟨min (c' - c) ε, lt_min (by linarith) hε, fun t ht => Subtype.ext (by
      rw [hφv]
      rcases ht with ht | ht
      · exact hΦc t ((ht.trans_le (add_le_add le_rfl (min_le_left _ _))).le.trans_eq
          (add_sub_cancel c c'))
      · exact hΦm t ((sub_le_sub_left (min_le_right _ _) m).trans ht.le))⟩
  refine ⟨J, hJ, u, hu, ?_⟩
  -- the two generating pieces
  let Q : BiInterval := ⟨⟨m, I.hi, hm.trans I.hi_pos⟩, hm, I.hi_pos, true⟩
  let L : Interval := ⟨I.lo, m, hIm⟩
  let ιQ : BiInterval.Emb Q I := BiInterval.Emb.incl hIm.le (le_refl I.hi)
  let ιL : BiInterval.WhiteEmb L I := BiInterval.WhiteEmb.incl (le_refl I.lo) hm
  let Q' : BiInterval := ⟨⟨m, W.hi, hm.trans W.hi_pos⟩, hm, W.hi_pos, true⟩
  have hQ' : Q'.IsUpper := ⟨rfl, hc2.trans (hcW.trans hWm), hW.2.2⟩
  let q : BiInterval.Emb Q Q' :=
    ⟨(g₁.comp ιQ).toEmb.corestrict Q'.toInterval (by
      rintro _ ⟨x, rfl⟩
      exact ⟨hgm.1.ge.trans (g₁.strictMono.monotone (show mI ≤ ιQ.toFun x from x.2.1)),
        (g₁.toFun _).2.2⟩), (g₁.comp ιQ).eq_self_near⟩
  have hq : ∀ x, (g₁.toFun (ιQ.toFun x) : ℝ) = g₂.toFun (ιQ.toFun x) := fun x => by
    rcases le_or_gt 0 (x : ℝ) with h | h
    · exact heq _ h
    · have hb := hnear (ιQ.toFun x) (habs _ (h.trans hδ) (by
        show -δ < (x : ℝ)
        linarith [show m ≤ (x : ℝ) from x.2.1]))
      exact hb.1.trans hb.2.symm
  let Jw : Interval := ⟨W.lo, m, hWm⟩
  have hJw : Jw.IsWhite := ⟨hc2.trans hcW, hm⟩
  have piece : ∀ (g : BiInterval.Emb I W), (g.toFun mI : ℝ) = m →
      ∃ k : Interval.Emb L J, (∀ t : L.carrier, (k t : ℝ) = g.toFun (ιL.toFun t)) ∧
        ∀ a, H.upper W hW (D.map g (D.white ιL a)) = H.white J hJ (A.map k a) := fun g hg => by
    let w : Interval.Emb L Jw := (g.compWhite ιL).toEmb.corestrict Jw (by
      rintro _ ⟨x, rfl⟩
      exact ⟨(g.toFun _).2.1,
        (Subtype.coe_le_coe.2 (g.strictMono.monotone (show ιL.toFun x ≤ mI from x.2.2))).trans_eq hg⟩)
    refine ⟨(Interval.Emb.incl (I := Jw) (J := J) hcW.le (le_refl m)).comp w, fun t => rfl,
      fun a => ?_⟩
    have e : g.compWhite ιL =
        (BiInterval.WhiteEmb.incl (J := Jw) (I := W) (le_refl W.lo) hm).comp w :=
      BiInterval.WhiteEmb.ext (funext fun t => Subtype.ext rfl)
    rw [← D.map_white, e, D.white_comp, H.upper_white hJw, A.map_comp, H.white_incl hJw]
  obtain ⟨k₁, hk₁, hp₁⟩ := piece g₁ hgm.1
  obtain ⟨k₂, hk₂, hp₂⟩ := piece g₂ hgm.2
  intro x
  have hpres : ∀ g : BiInterval.Emb I W, g.IsPreserving := fun g => hI.trans hW.1.symm
  let π : BiInterval.Emb I W → ((D.alg I).Elements →⋆ₐ[ℂ] (H.space →L[ℂ] H.space)) := fun g =>
    compHom (H.upper W hW) (D.map g) (D.map_oriented g) (hpres g)
  have hn : ∀ g, IsNormalMap fun z => π g z := fun g =>
    isNormalMap_comp (φ := fun z => D.map g z) (π := fun z => H.upper W hW z)
      (D.map_oriented g).normal (H.upper_normal W hW)
  refine Sector.comp_eq_of_generated (π := π g₁) (π' := π g₂) (hn g₁) (hn g₂)
    (D.map_oriented ιQ).map_star (D.white_oriented ιL).map_star (hD.additivity_white ιQ ιL ?_)
    (H.white J hJ u) (fun z => ?_) (fun a => ?_) x
  · refine Eq.trans (congrArg₂ (· ∪ ·)
      (Interval.Emb.range_incl (I := Q.toInterval) (J := I.toInterval) hIm.le (le_refl I.hi))
      (Interval.Emb.range_incl (I := L) (J := I.toInterval) (le_refl I.lo) hmI))
      ((union_comm _ _).trans ?_)
    exact Icc_union_Icc_eq_Icc hIm.le hmI
  · show H.white J hJ u * H.upper W hW (D.map g₁ (D.map ιQ z)) =
      H.upper W hW (D.map g₂ (D.map ιQ z)) * H.white J hJ u
    have e₁ : g₁.comp ιQ = (BiInterval.Emb.incl (I := Q') (J := W) hWm.le (le_refl W.hi)).comp q :=
      BiInterval.Emb.ext (funext fun t => Subtype.ext rfl)
    have e₂ : g₂.comp ιQ = g₁.comp ιQ :=
      BiInterval.Emb.ext (funext fun t => Subtype.ext (hq t).symm)
    rw [← D.map_comp, ← D.map_comp, e₂, e₁, D.map_comp, H.upper_incl hQ' hW]
    exact H.white_upper_comm hJ hQ' le_rfl u _
  · show H.white J hJ u * H.upper W hW (D.map g₁ (D.white ιL a)) =
      H.upper W hW (D.map g₂ (D.white ιL a)) * H.white J hJ u
    have hk : A.map φ (A.map k₁ a) = A.map k₂ a := A.map_map_eq φ k₁ k₂ (fun t => by
      rw [hφv, hk₁, hk₂, ← hv₁, ← hv₂]
      exact hΦeq _ ⟨t.2.1, t.2.2⟩) a
    rw [hp₁, hp₂, ← map_mul, ← map_mul]
    refine congrArg (H.white J hJ) ?_
    rw [← hk, hux, mul_assoc, Unitary.star_mul_self_of_mem hu, mul_one]

/-- **Moving the black part.** Two embeddings that agree on the white part are conjugate by a
unitary of a black interval. -/
theorem exists_move_black (hB : B.IsConformal) (hD : D.IsDefect) (H : Sector D E)
    {I W : BiInterval} (hI : I.positive = true) (hW : W.IsUpper) (g₁ g₂ : BiInterval.Emb I W)
    (heq : ∀ x : I.toInterval.carrier, (x : ℝ) ≤ 0 → (g₁.toFun x : ℝ) = g₂.toFun x) :
    ∃ (J : Interval) (hJ : J.IsBlack) (u : (B.alg J).Elements), u ∈ unitary (B.alg J).Elements ∧
      ∀ x, H.black J hJ u * H.upper W hW (D.map g₁ x) =
        H.upper W hW (D.map g₂ x) * H.black J hJ u := by
  obtain ⟨δ₁, hδ₁, hn₁⟩ := g₁.eq_self_near
  obtain ⟨δ₂, hδ₂, hn₂⟩ := g₂.eq_self_near
  set δ : ℝ := min (min δ₁ δ₂) I.hi with hδdef
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) I.hi_pos
  set m : ℝ := δ / 2 with hmdef
  have hm : 0 < m := half_pos hδ
  have hIm : m < I.hi := by linarith [min_le_right (min δ₁ δ₂) I.hi]
  have hmI : I.lo ≤ m := I.lo_neg.le.trans hm.le
  have hnear : ∀ x : I.toInterval.carrier, |(x : ℝ)| < δ →
      (g₁.toFun x : ℝ) = x ∧ (g₂.toFun x : ℝ) = x := fun x hx =>
    ⟨hn₁ x (hx.trans_le ((min_le_left _ _).trans (min_le_left _ _))),
      hn₂ x (hx.trans_le ((min_le_left _ _).trans (min_le_right _ _)))⟩
  have habs : ∀ t, t < δ → -δ < t → |t| < δ := fun t h h' => abs_lt.2 ⟨h', h⟩
  let mI : I.toInterval.carrier := ⟨m, hmI, hIm.le⟩
  have hgm := hnear mI (habs m (by show δ / 2 < δ; linarith) (by show -δ < δ / 2; linarith))
  have hWm : m < W.hi := by
    have h := g₁.strictMono (show mI < (⟨I.hi, I.toInterval.hi_mem⟩ : I.toInterval.carrier) from hIm)
    exact (hgm.1.symm.trans_lt h).trans_le (g₁.toFun _).2.2
  -- the diffeomorphism
  obtain ⟨F₁, hF₁, hd₁, hv₁⟩ := exists_pos_extension g₁
  obtain ⟨F₂, hF₂, hd₂, hv₂⟩ := exists_pos_extension g₂
  set c : ℝ := (2 + W.hi) / 2 with hc
  have hc2 : c < 2 := by linarith [hW.2.2]
  have hcW : W.hi < c := by linarith [hW.2.2]
  set c' : ℝ := (c + W.hi) / 2 with hc'
  have hmem : ∀ t ∈ Icc m I.hi, t ∈ I.toInterval.carrier := fun t ht => ⟨hmI.trans ht.1, ht.2⟩
  have hhi : ∀ (F : ℝ → ℝ) (g : BiInterval.Emb I W),
      (∀ t (ht : t ∈ I.toInterval.carrier), F t = g.toFun ⟨t, ht⟩) → F I.hi < c' :=
    fun F g hv => by
      rw [hv I.hi I.toInterval.hi_mem]
      exact lt_of_le_of_lt (g.toFun _).2.2 (by linarith)
  have hfix : ∀ (F : ℝ → ℝ) (g : BiInterval.Emb I W),
      (∀ t (ht : t ∈ I.toInterval.carrier), F t = g.toFun ⟨t, ht⟩) →
      (∀ x : I.toInterval.carrier, |(x : ℝ)| < δ → (g.toFun x : ℝ) = x) →
      ∃ ε > (0 : ℝ), ∀ t ∈ Icc m (m + ε), F t = t := fun F g hv hg =>
    ⟨min (I.hi - m) (δ / 4), lt_min (sub_pos.2 hIm) (by linarith), fun t ht => by
      have h₁ := min_le_left (I.hi - m) (δ / 4)
      have h₂ := min_le_right (I.hi - m) (δ / 4)
      have htI : t ∈ I.toInterval.carrier := ⟨hmI.trans ht.1, by linarith [ht.2]⟩
      rw [hv t htI]
      exact hg _ (habs t (by linarith [ht.2]) (by show -δ < t; linarith [ht.1]))⟩
  obtain ⟨Φ, hΦ, hΦd, hΦeq, hΦc, ε, hε, hΦm⟩ := exists_supported_transition_right hF₁ hF₂ hIm
    (fun t ht => hd₁ t (hmem t ht)) (fun t ht => hd₂ t (hmem t ht))
    (hfix F₁ g₁ hv₁ fun x hx => (hnear x hx).1) (hfix F₂ g₂ hv₂ fun x hx => (hnear x hx).2)
    (hhi F₁ g₁ hv₁) (hhi F₂ g₂ hv₂)
  let J : Interval := ⟨m, c, hWm.trans hcW⟩
  have hJ : J.IsBlack := ⟨hm, hc2⟩
  obtain ⟨φ, hφ, hφr, hφv⟩ := range_ofFun_eq (J := J) hΦ hΦd
    (hΦm m (by linarith)) (hΦc c (by linarith))
  obtain ⟨u, hu, hux⟩ := hB.innerCovariance φ hφr
    ⟨min (c - c') ε, lt_min (by linarith) hε, fun t ht => Subtype.ext (by
      rw [hφv]
      rcases ht with ht | ht
      · exact hΦm t (ht.trans_le (add_le_add le_rfl (min_le_right _ _))).le
      · exact hΦc t ((sub_sub_cancel c c').ge.trans
          ((sub_le_sub_left (min_le_left _ _) c).trans ht.le)))⟩
  refine ⟨J, hJ, u, hu, ?_⟩
  -- the two generating pieces
  let Q : BiInterval := ⟨⟨I.lo, m, I.lo_neg.trans hm⟩, I.lo_neg, hm, true⟩
  let L : Interval := ⟨m, I.hi, hIm⟩
  let ιQ : BiInterval.Emb Q I := BiInterval.Emb.incl (le_refl I.lo) hIm.le
  let ιL : BiInterval.BlackEmb L I := BiInterval.BlackEmb.incl hm (le_refl I.hi)
  let Q' : BiInterval := ⟨⟨W.lo, m, W.lo_neg.trans hm⟩, W.lo_neg, hm, true⟩
  have hQ' : Q'.IsUpper := ⟨rfl, hW.2.1, hWm.trans (hcW.trans hc2)⟩
  let q : BiInterval.Emb Q Q' :=
    ⟨(g₁.comp ιQ).toEmb.corestrict Q'.toInterval (by
      rintro _ ⟨x, rfl⟩
      exact ⟨(g₁.toFun _).2.1,
        (Subtype.coe_le_coe.2
          (g₁.strictMono.monotone (show ιQ.toFun x ≤ mI from x.2.2))).trans_eq hgm.1⟩),
      (g₁.comp ιQ).eq_self_near⟩
  have hq : ∀ x, (g₁.toFun (ιQ.toFun x) : ℝ) = g₂.toFun (ιQ.toFun x) := fun x => by
    rcases le_or_gt (x : ℝ) 0 with h | h
    · exact heq _ h
    · have hb := hnear (ιQ.toFun x) (habs _ (by
        show (x : ℝ) < δ
        linarith [show (x : ℝ) ≤ m from x.2.2]) ((neg_lt_zero.2 hδ).trans h))
      exact hb.1.trans hb.2.symm
  let Jw : Interval := ⟨m, W.hi, hWm⟩
  have hJw : Jw.IsBlack := ⟨hm, hcW.trans hc2⟩
  have piece : ∀ (g : BiInterval.Emb I W), (g.toFun mI : ℝ) = m →
      ∃ k : Interval.Emb L J, (∀ t : L.carrier, (k t : ℝ) = g.toFun (ιL.toFun t)) ∧
        ∀ a, H.upper W hW (D.map g (D.black ιL a)) = H.black J hJ (B.map k a) := fun g hg => by
    let w : Interval.Emb L Jw := (g.compBlack ιL).toEmb.corestrict Jw (by
      rintro _ ⟨x, rfl⟩
      exact ⟨hg.ge.trans (g.strictMono.monotone (show mI ≤ ιL.toFun x from x.2.1)),
        (g.toFun _).2.2⟩)
    refine ⟨(Interval.Emb.incl (I := Jw) (J := J) (le_refl m) hcW.le).comp w, fun t => rfl,
      fun a => ?_⟩
    have e : g.compBlack ιL =
        (BiInterval.BlackEmb.incl (J := Jw) (I := W) hm (le_refl W.hi)).comp w :=
      BiInterval.BlackEmb.ext (funext fun t => Subtype.ext rfl)
    rw [← D.map_black, e, D.black_comp, H.upper_black hJw, B.map_comp, H.black_incl hJw]
  obtain ⟨k₁, hk₁, hp₁⟩ := piece g₁ hgm.1
  obtain ⟨k₂, hk₂, hp₂⟩ := piece g₂ hgm.2
  intro x
  have hpres : ∀ g : BiInterval.Emb I W, g.IsPreserving := fun g => hI.trans hW.1.symm
  let π : BiInterval.Emb I W → ((D.alg I).Elements →⋆ₐ[ℂ] (H.space →L[ℂ] H.space)) := fun g =>
    compHom (H.upper W hW) (D.map g) (D.map_oriented g) (hpres g)
  have hn : ∀ g, IsNormalMap fun z => π g z := fun g =>
    isNormalMap_comp (φ := fun z => D.map g z) (π := fun z => H.upper W hW z)
      (D.map_oriented g).normal (H.upper_normal W hW)
  refine Sector.comp_eq_of_generated (π := π g₁) (π' := π g₂) (hn g₁) (hn g₂)
    (D.map_oriented ιQ).map_star (D.black_oriented ιL).map_star (hD.additivity_black ιQ ιL ?_)
    (H.black J hJ u) (fun z => ?_) (fun a => ?_) x
  · refine Eq.trans (congrArg₂ (· ∪ ·)
      (Interval.Emb.range_incl (I := Q.toInterval) (J := I.toInterval) (le_refl I.lo) hIm.le)
      (Interval.Emb.range_incl (I := L) (J := I.toInterval) hmI (le_refl I.hi))) ?_
    exact Icc_union_Icc_eq_Icc hmI hIm.le
  · show H.black J hJ u * H.upper W hW (D.map g₁ (D.map ιQ z)) =
      H.upper W hW (D.map g₂ (D.map ιQ z)) * H.black J hJ u
    have e₁ : g₁.comp ιQ = (BiInterval.Emb.incl (I := Q') (J := W) (le_refl W.lo) hWm.le).comp q :=
      BiInterval.Emb.ext (funext fun t => Subtype.ext rfl)
    have e₂ : g₂.comp ιQ = g₁.comp ιQ :=
      BiInterval.Emb.ext (funext fun t => Subtype.ext (hq t).symm)
    rw [← D.map_comp, ← D.map_comp, e₂, e₁, D.map_comp, H.upper_incl hQ' hW]
    exact H.black_upper_comm hJ hQ' le_rfl u _
  · show H.black J hJ u * H.upper W hW (D.map g₁ (D.black ιL a)) =
      H.upper W hW (D.map g₂ (D.black ιL a)) * H.black J hJ u
    have hk : B.map φ (B.map k₁ a) = B.map k₂ a := B.map_map_eq φ k₁ k₂ (fun t => by
      rw [hφv, hk₁, hk₂, ← hv₁, ← hv₂]
      exact hΦeq _ ⟨t.2.1, t.2.2⟩) a
    rw [hp₁, hp₂, ← map_mul, ← map_mul]
    refine congrArg (H.black J hJ) ?_
    rw [← hk, hux, mul_assoc, Unitary.star_mul_self_of_mem hu, mul_one]

end FieldTheoryResults.ConformalNets
