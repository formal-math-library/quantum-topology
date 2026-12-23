/-
Existence of the actions of the intervals around a defect point.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SideExtension

/-!
# Existence of the actions around a defect point

An interval around a defect point is carried into the half of the circle by a diffeomorphism that
moves its white end inside a white interval and its black end inside a black one. The two
implementing unitaries turn the action of the half into that of the interval.

## Main results

* `FieldTheoryResults.ConformalNets.IntervalRep.exists_implementer`: implementers read in a chart.
* `FieldTheoryResults.ConformalNets.SideData.exists_isCompatible`: the compatible action, which is injective
  when that of the half is.
-/

open Set VonNeumannAlgebra ConformalNet
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

/-- A representation conjugated by a unitary: normal, and injective when the representation is. -/
theorem exists_conj_unitary {M : VonNeumannAlgCat.{0}} {X : Type} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] [CompleteSpace X] (f : M.Elements →⋆ₐ[ℂ] (X →L[ℂ] X))
    (hf : IsNormalMap fun x => f x) (V : unitary (X →L[ℂ] X)) :
    ∃ g : M.Elements →⋆ₐ[ℂ] (X →L[ℂ] X), IsNormalMap (fun x => g x) ∧
      (∀ x, g x = star (V : X →L[ℂ] X) * f x * V) ∧
      (Function.Injective f → Function.Injective g) := by
  let g : M.Elements →⋆ₐ[ℂ] (X →L[ℂ] X) := ((Unitary.conjStarAlgAut ℂ (X →L[ℂ] X) (star V) :
    (X →L[ℂ] X) →⋆ₐ[ℂ] (X →L[ℂ] X))).comp f
  have hg : ∀ x, g x = star (V : X →L[ℂ] X) * f x * V := fun x => by
    show (Unitary.conjStarAlgAut ℂ (X →L[ℂ] X) (star V)) (f x) = _
    rw [Unitary.conjStarAlgAut_star_apply]
  refine ⟨g, ?_, hg, fun h => ?_⟩
  · have h := IsNormalMap.compress hf (V : X →L[ℂ] X) (by
      rcases subsingleton_or_nontrivial (X →L[ℂ] X) with h | h
      · simp [Subsingleton.elim (V : X →L[ℂ] X) 0]
      · exact (CStarRing.norm_coe_unitary V).le)
    convert h using 2 with z
    rw [hg, mul_assoc]
    rfl
  · exact (Unitary.conjStarAlgAut ℂ (X →L[ℂ] X) (star V)).injective.comp h

/-- A diffeomorphism read in a chart is a diffeomorphism of the same kind. -/
theorem chart_conj_props (p : Bool) (c : ℝ) {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (hF' : ∀ t, 0 < deriv F t) :
    ContDiff ℝ ∞ (fun t => chart p c (F (chart p c t))) ∧
      ∀ t, 0 < deriv (fun t => chart p c (F (chart p c t))) t := by
  cases p
  · refine ⟨contDiff_const.sub (hF.comp (contDiff_const.sub contDiff_id)), fun t => ?_⟩
    have h₁ : HasDerivAt F (deriv F (c - t)) (c - t) :=
      ((hF.differentiable (by simp)) (c - t)).hasDerivAt
    have h₂ : HasDerivAt (fun s : ℝ => c - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub c
    have h₃ : HasDerivAt (fun s => c - F (c - s)) (deriv F (c - t)) t := by
      simpa using (h₁.comp t h₂).const_sub c
    show 0 < deriv (fun s => c - F (c - s)) t
    rw [h₃.deriv]
    exact hF' _
  · exact ⟨hF, hF'⟩

/-- **A diffeomorphism supported inside an interval, both read in a chart, has an implementer on
the segment.** -/
theorem IntervalRep.exists_implementer {A : Net} (hA : A.IsConformal) {X : Type}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] {α β : ℝ}
    (w : IntervalRep A X α β) (p : Bool) (c : ℝ) (N : Interval)
    (hN : α < (chartImage p c N).lo ∧ (chartImage p c N).hi < β) {F : ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hF' : ∀ t, 0 < deriv F t) {ε : ℝ} (hε : 0 < ε)
    (hfix : ∀ t, t ≤ N.lo + ε ∨ N.hi - ε ≤ t → F t = t) :
    ∃ V : unitary (X →L[ℂ] X),
      (∃ u, (V : X →L[ℂ] X) = w.rep (chartImage p c N) hN u) ∧
        ∀ {J K : Interval} (hJ : α < J.lo ∧ J.hi < β) (hK : α < K.lo ∧ K.hi < β)
          (ψ : Interval.Emb J K), (∀ t, (ψ t : ℝ) = chart p c (F (chart p c t))) → ∀ x,
            w.rep K hK (A.map ψ x) =
              (V : X →L[ℂ] X) * w.rep J hJ x * star (V : X →L[ℂ] X) := by
  obtain ⟨hG, hG'⟩ := chart_conj_props p c hF hF'
  set G := fun t => chart p c (F (chart p c t)) with hGdef
  set N' := chartImage p c N
  have hGfix : ∀ t, t ≤ N'.lo + ε ∨ N'.hi - ε ≤ t → G t = t := by
    intro t ht
    have hc : F (chart p c t) = chart p c t := by
      refine hfix _ ?_
      cases p
      · have ht' : t ≤ c - N.hi + ε ∨ c - N.lo - ε ≤ t := ht
        exact ht'.symm.imp (fun h => show c - t ≤ _ by linarith) fun h => show _ ≤ c - t by linarith
      · exact ht
    show chart p c (F (chart p c t)) = t
    rw [hc, chart_chart]
  have hlo : G N'.lo = N'.lo := hGfix _ (.inl (by linarith))
  have hhi : G N'.hi = N'.hi := hGfix _ (.inr (by linarith))
  have hmono : StrictMono G := strictMono_of_deriv_pos hG'
  have hm : ∀ t ∈ N'.carrier, G t ∈ N'.carrier := fun t ht =>
    ⟨hlo ▸ hmono.monotone ht.1, hhi ▸ hmono.monotone ht.2⟩
  let φ : Interval.Emb N' N' := Interval.Emb.ofFun G hG (fun t _ => (hG' t).ne') hm
  have hφr : φ.range = N'.carrier := by
    refine Subset.antisymm (by rintro _ ⟨x, rfl⟩; exact hm x x.2) fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc N'.lt.le hG.continuous.continuousOn
      (by rw [hlo, hhi]; exact hy)
    exact ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨u, hu, huA⟩ := hA.innerCovariance φ hφr
    ⟨ε, hε, fun x hx => Subtype.ext (hGfix x (hx.imp le_of_lt le_of_lt))⟩
  refine ⟨⟨w.rep N' hN u, ?_⟩, ⟨u, rfl⟩, fun {J K} hJ hK ψ hψ x => ?_⟩
  · constructor
    · rw [← StarHomClass.map_star, ← _root_.map_mul, hu.1, _root_.map_one]
    · rw [← StarHomClass.map_star, ← _root_.map_mul, hu.2, _root_.map_one]
  · refine w.implements hA hN hG hG'
      (fun t ht => hGfix t (ht.imp (fun h => by linarith) fun h => by linarith))
      φ (fun _ => rfl) u ⟨w.rep N' hN u, _⟩ rfl (fun y => ?_) hJ hK ψ hψ x
    show _ = w.rep N' hN u * w.rep N' hN y * star (w.rep N' hN u)
    rw [huA y, _root_.map_mul, _root_.map_mul, StarHomClass.map_star]

namespace SideData

variable {A B : Net} {D : BicolouredNet A B} {p : Bool} {X : Type} [NormedAddCommGroup X]
  [InnerProductSpace ℂ X] [CompleteSpace X] (d : SideData D p X)

/-- **Every interval around the defect point acts compatibly.** -/
theorem exists_isCompatible (hA : A.IsConformal) (hB : B.IsConformal) (hD : D.IsDefect)
    (I : BiInterval) (hIp : I.positive = p) (hI₁ : -2 < I.lo) (hI₂ : I.hi < 2) :
    ∃ π : (D.alg I).Elements →⋆ₐ[ℂ] (X →L[ℂ] X), d.IsCompatible I π ∧
      (Function.Injective d.act → Function.Injective π) := by
  have hlo := I.lo_neg
  have hhi := I.hi_pos
  set cw := max I.lo (-1 / 2) / 2 with hcw
  set cb := min I.hi (1 / 2) / 2 with hcb
  have hcw₀ : cw < 0 := by
    have : max I.lo (-1 / 2) < 0 := max_lt hlo (by norm_num)
    linarith
  have hcw₁ : I.lo < cw ∧ -1 / 2 < cw := by
    constructor <;> linarith [le_max_left I.lo (-1 / 2), le_max_right I.lo (-1 / 2)]
  have hcb₀ : 0 < cb := by
    have : 0 < min I.hi (1 / 2) := lt_min hhi (by norm_num)
    linarith
  have hcb₁ : cb < I.hi ∧ cb < 1 / 2 := by
    constructor <;> linarith [min_le_left I.hi (1 / 2), min_le_right I.hi (1 / 2)]
  set a' := (min I.lo (-1 / 2) - 2) / 2 with ha'
  set d' := (max I.hi (1 / 2) + 2) / 2 with hd'
  have ha₀ : -2 < a' := by
    have : -2 < min I.lo (-1 / 2) := lt_min hI₁ (by norm_num)
    linarith
  have ha₁ : a' < I.lo ∧ a' < -1 / 2 := by
    constructor <;> linarith [min_le_left I.lo (-1 / 2), min_le_right I.lo (-1 / 2)]
  have hd₀ : d' < 2 := by
    have : max I.hi (1 / 2) < 2 := max_lt hI₂ (by norm_num)
    linarith
  have hd₁ : I.hi < d' ∧ 1 / 2 < d' := by
    constructor <;> linarith [le_max_left I.hi (1 / 2), le_max_right I.hi (1 / 2)]
  obtain ⟨Fw, hFw, hFw', hFwlo, εw, hεw, hFwfix⟩ :=
    Interval.Emb.exists_moving_fun (a := a') (b := cw) (p := I.lo) (q := -1 / 2)
      ⟨ha₁.1, hcw₁.1⟩ ⟨ha₁.2, hcw₁.2⟩
  obtain ⟨Fb, hFb, hFb', hFbhi, εb, hεb, hFbfix⟩ :=
    Interval.Emb.exists_moving_fun (a := cb) (b := d') (p := I.hi) (q := 1 / 2)
      ⟨hcb₁.1, hd₁.1⟩ ⟨hcb₁.2, hd₁.2⟩
  let Nw : Interval := ⟨a', cw, ha₁.1.trans hcw₁.1⟩
  let Nb : Interval := ⟨cb, d', hcb₁.1.trans hd₁.1⟩
  have hNw := isWhite_chartImage p (K := Nw) ha₀ hcw₀
  have hNb := isBlack_chartImage p (K := Nb) hcb₀ hd₀
  obtain ⟨Vw, ⟨uw, huw⟩, hVw⟩ := d.white.exists_implementer hA p (-2) Nw hNw hFw hFw' hεw hFwfix
  obtain ⟨Vb, ⟨ub, hub⟩, hVb⟩ := d.black.exists_implementer hB p 2 Nb hNb hFb hFb' hεb hFbfix
  -- the diffeomorphism of the whole coordinate
  set F := fun t => Fw (Fb t) with hFdef
  have hF : ContDiff ℝ ∞ F := hFw.comp hFb
  have hF' : ∀ t, 0 < deriv F t := fun t => by
    rw [show F = Fw ∘ Fb from rfl, deriv_comp _ ((hFw.differentiable (by simp)).differentiableAt)
      ((hFb.differentiable (by simp)).differentiableAt)]
    exact mul_pos (hFw' _) (hFb' t)
  have hmono : StrictMono F := strictMono_of_deriv_pos hF'
  have hFneg : ∀ t, t ≤ cb → F t = Fw t := fun t ht => by
    show Fw (Fb t) = Fw t
    rw [hFbfix t (.inl (by linarith))]
  have hFpos : ∀ t, 0 ≤ t → F t = Fb t := fun t ht => by
    have h0 : Fb 0 = 0 := hFbfix 0 (.inl (by linarith))
    exact hFwfix _ (.inr (by linarith [h0 ▸ (strictMono_of_deriv_pos hFb').monotone ht]))
  have hF0 : F 0 = 0 := (hFpos 0 le_rfl).trans (hFbfix 0 (.inl (by linarith)))
  have hFid : ∀ t, cw ≤ t → t ≤ cb → F t = t := fun t h₁ h₂ => by
    rw [hFneg t h₂]; exact hFwfix t (.inr (by linarith))
  have hFI : ∀ t ∈ I.toInterval.carrier, F t ∈ Icc (-1 / 2 : ℝ) (1 / 2) := fun t ht => by
    refine ⟨?_, ?_⟩
    · have := hmono.monotone ht.1
      rwa [hFneg I.lo (by linarith), hFwlo] at this
    · have := hmono.monotone ht.2
      rwa [hFpos I.hi hhi.le, hFbhi] at this
  let χ : BiInterval.Emb I (half p) :=
    ⟨Interval.Emb.ofFun F hF (fun t _ => (hF' t).ne') fun t ht =>
      ⟨show (-1 : ℝ) ≤ F t by linarith [(hFI t ht).1],
        show F t ≤ (1 : ℝ) by linarith [(hFI t ht).2]⟩,
      min (-cw) cb, lt_min (by linarith) hcb₀, fun t ht => hFid t
        (by linarith [neg_abs_le (t : ℝ), min_le_left (-cw) cb])
        (by linarith [le_abs_self (t : ℝ), min_le_right (-cw) cb])⟩
  have hχ : χ.IsPreserving := hIp
  set v : unitary (X →L[ℂ] X) := Vw * Vb
  obtain ⟨π, hπn, hπ, hπi⟩ := exists_conj_unitary
    (compHom d.act (D.map χ) (D.map_oriented χ) hχ)
    (isNormalMap_comp (φ := fun x => D.map χ x) (π := fun x => d.act x) (D.map_oriented χ).normal
      d.act_normal) v
  have hv : ((v : unitary (X →L[ℂ] X)) : X →L[ℂ] X) = (Vw : X →L[ℂ] X) * (Vb : X →L[ℂ] X) := rfl
  have hπ' : ∀ x, π x = star (Vb : X →L[ℂ] X) * (star (Vw : X →L[ℂ] X) * d.act (D.map χ x) *
      (Vw : X →L[ℂ] X)) * (Vb : X →L[ℂ] X) := fun x => by
    rw [hπ, hv, star_mul]
    simp only [mul_assoc]
    rfl
  -- what a unitary commutes with it fixes
  have fix : ∀ (V : unitary (X →L[ℂ] X)) (a : X →L[ℂ] X), Commute (V : X →L[ℂ] X) a →
      star (V : X →L[ℂ] X) * a * V = a := fun V a h => by
    rw [mul_assoc, ← h.eq, ← mul_assoc, Unitary.star_mul_self_of_mem V.2, one_mul]
  have hwb : ∀ (J : Interval) (hJ : J.IsWhite) x,
      Commute (Vb : X →L[ℂ] X) (d.white.rep J hJ x) := fun J hJ x => by
    rw [hub]; exact (d.white_black hJ hNb x ub).symm
  have hbw : ∀ (J : Interval) (hJ : J.IsBlack) x,
      Commute (Vw : X →L[ℂ] X) (d.black.rep J hJ x) := fun J hJ x => by
    rw [huw]; exact d.white_black hNw hJ uw x
  have mapWhite : ∀ {J : Interval} (hJ : J.IsWhite) (g : BiInterval.WhiteEmb J I),
      (∀ t, (g.toFun t : ℝ) = chart p (-2) t) → ∀ x, π (D.white g x) = d.white.rep J hJ x := by
    intro J hJ g hg x
    set S := chartImage p (-2) J
    have hends : ∀ t ∈ S.carrier, t ∈ I.toInterval.carrier ∧ t < 0 := fun t ht => by
      have h := hg ⟨chart p (-2) t, chart_mem_carrier ht⟩
      rw [chart_chart] at h
      exact ⟨h ▸ (g.toFun ⟨_, chart_mem_carrier ht⟩).2, h ▸ g.neg ⟨_, chart_mem_carrier ht⟩⟩
    let K : Interval := ⟨F S.lo, F S.hi, hmono S.lt⟩
    have hK₁ : -1 ≤ K.lo := by
      show (-1 : ℝ) ≤ F S.lo
      linarith [(hFI S.lo (hends _ S.lo_mem).1).1]
    have hK₂ : K.hi < 0 := by
      show F S.hi < 0
      rw [← hF0]; exact hmono (hends _ S.hi_mem).2
    let K' := chartImage p (-2) K
    have hK' : K'.IsWhite := isWhite_chartImage p (show (-2 : ℝ) < K.lo by linarith) hK₂
    obtain ⟨hG, hG'⟩ := chart_conj_props p (-2) hF hF'
    let ψ : Interval.Emb J K' := Interval.Emb.ofFun _ hG (fun t _ => (hG' t).ne') fun t ht =>
      chart_mem_chartImage (K := K) ⟨hmono.monotone (chart_mem_chartImage ht).1,
        hmono.monotone (chart_mem_chartImage ht).2⟩
    let g' := whiteChartEmb p (half p) K hK₁ hK₂
    have hψ : ∀ t, (ψ t : ℝ) = chart p (-2) (Fw (chart p (-2) t)) := fun t => by
      show chart p (-2) (F (chart p (-2) t)) = _
      rw [hFneg]
      have := (hends _ (chart_mem_chartImage t.2)).2
      linarith
    have e : d.act (D.map χ (D.white g x)) =
        (Vw : X →L[ℂ] X) * d.white.rep J hJ x * star (Vw : X →L[ℂ] X) := by
      rw [← D.map_white, show D.white (χ.compWhite g) x = D.white (g'.comp ψ) x from
        white_congr D (fun t => by
          show F (g.toFun t : ℝ) = chart p (-2) (chart p (-2) (F (chart p (-2) (t : ℝ))))
          rw [chart_chart, hg]) x,
        D.white_comp, d.act_white hK' g' (fun _ => rfl), hVw hJ hK' ψ hψ]
    rw [hπ', e]
    simp only [← mul_assoc, Unitary.star_mul_self_of_mem Vw.2, one_mul]
    rw [mul_assoc _ (star (Vw : X →L[ℂ] X)) (Vw : X →L[ℂ] X), Unitary.star_mul_self_of_mem Vw.2,
      mul_one]
    exact fix Vb _ (hwb J hJ x)
  have mapBlack : ∀ {J : Interval} (hJ : J.IsBlack) (g : BiInterval.BlackEmb J I),
      (∀ t, (g.toFun t : ℝ) = chart p 2 t) → ∀ x, π (D.black g x) = d.black.rep J hJ x := by
    intro J hJ g hg x
    set S := chartImage p 2 J
    have hends : ∀ t ∈ S.carrier, t ∈ I.toInterval.carrier ∧ 0 < t := fun t ht => by
      have h := hg ⟨chart p 2 t, chart_mem_carrier ht⟩
      rw [chart_chart] at h
      exact ⟨h ▸ (g.toFun ⟨_, chart_mem_carrier ht⟩).2, h ▸ g.pos ⟨_, chart_mem_carrier ht⟩⟩
    let K : Interval := ⟨F S.lo, F S.hi, hmono S.lt⟩
    have hK₁ : 0 < K.lo := by
      show 0 < F S.lo
      rw [← hF0]; exact hmono (hends _ S.lo_mem).2
    have hK₂ : K.hi ≤ 1 := by
      show F S.hi ≤ (1 : ℝ)
      linarith [(hFI S.hi (hends _ S.hi_mem).1).2]
    let K' := chartImage p 2 K
    have hK' : K'.IsBlack := isBlack_chartImage p hK₁ (show K.hi < (2 : ℝ) by linarith)
    obtain ⟨hG, hG'⟩ := chart_conj_props p 2 hF hF'
    let ψ : Interval.Emb J K' := Interval.Emb.ofFun _ hG (fun t _ => (hG' t).ne') fun t ht =>
      chart_mem_chartImage (K := K) ⟨hmono.monotone (chart_mem_chartImage ht).1,
        hmono.monotone (chart_mem_chartImage ht).2⟩
    let g' := blackChartEmb p (half p) K hK₁ hK₂
    have hψ : ∀ t, (ψ t : ℝ) = chart p 2 (Fb (chart p 2 t)) := fun t => by
      show chart p 2 (F (chart p 2 t)) = _
      rw [hFpos]
      exact ((hends _ (chart_mem_chartImage t.2)).2).le
    have e : d.act (D.map χ (D.black g x)) =
        (Vb : X →L[ℂ] X) * d.black.rep J hJ x * star (Vb : X →L[ℂ] X) := by
      rw [← D.map_black, show D.black (χ.compBlack g) x = D.black (g'.comp ψ) x from
        black_congr D (fun t => by
          show F (g.toFun t : ℝ) = chart p 2 (chart p 2 (F (chart p 2 (t : ℝ))))
          rw [chart_chart, hg]) x,
        D.black_comp, d.act_black hK' g' (fun _ => rfl)]
      exact hVb hJ hK' ψ hψ _
    have hc : Commute (Vw : X →L[ℂ] X) (Vb : X →L[ℂ] X) := by
      rw [hub]; exact hbw _ hNb ub
    have hc' : Commute (Vw : X →L[ℂ] X) (star (Vb : X →L[ℂ] X)) := by
      rw [hub, ← StarHomClass.map_star]; exact hbw _ hNb (star ub)
    rw [hπ', e, fix Vw _ ((hc.mul_right (hbw J hJ x)).mul_right hc')]
    simp only [← mul_assoc, Unitary.star_mul_self_of_mem Vb.2, one_mul]
    rw [mul_assoc, Unitary.star_mul_self_of_mem Vb.2, mul_one]
  refine ⟨π, ⟨hπn, mapWhite, mapBlack, fun {K} hKp e e' he he' x => ?_⟩, fun hi => hπi ?_⟩
  · have hKI : I.lo ≤ K.lo ∧ K.hi ≤ I.hi := by
      have h₁ := (e.toFun ⟨K.lo, K.toInterval.lo_mem⟩).2.1
      have h₂ := (e.toFun ⟨K.hi, K.toInterval.hi_mem⟩).2.2
      rw [he] at h₁ h₂
      exact ⟨h₁, h₂⟩
    have hKh : -1 ≤ K.lo ∧ K.hi ≤ 1 := by
      have h₁ := (e'.toFun ⟨K.lo, K.toInterval.lo_mem⟩).2.1
      have h₂ := (e'.toFun ⟨K.hi, K.toInterval.hi_mem⟩).2.2
      rw [he'] at h₁ h₂
      exact ⟨h₁, h₂⟩
    have hep : e.IsPreserving := hKp.trans hIp.symm
    have hep' : e'.IsPreserving := hKp
    let M : BiInterval := biInterval p (max K.lo cw) (min K.hi cb) (max_lt K.lo_neg hcw₀)
      (lt_min K.hi_pos hcb₀)
    have key := comp_eq_of_parts hD p (π := compHom π (D.map e) (D.map_oriented e) hep)
      (π' := compHom d.act (D.map e') (D.map_oriented e') hep')
      (isNormalMap_comp (φ := fun y => D.map e y) (π := fun y => π y)
        (D.map_oriented e).normal hπn)
      (isNormalMap_comp (φ := fun y => D.map e' y) (π := fun y => d.act y)
        (D.map_oriented e').normal d.act_normal) (1 : X →L[ℂ] X) M (le_max_left _ _)
      (min_le_left _ _) (fun y => ?_) (fun h y => ?_) (fun h y => ?_) x
    · exact (one_mul _).symm.trans (key.trans (mul_one _))
    · refine (one_mul _).trans (Eq.trans ?_ (mul_one _).symm)
      show π (D.map e (D.map _ y)) = d.act (D.map e' (D.map _ y))
      let i : BiInterval.Emb M (half p) := BiInterval.Emb.incl (I := M) (J := half p)
        (hKh.1.trans (le_max_left _ _)) ((min_le_left _ _).trans hKh.2)
      rw [hπ', ← D.map_comp e, ← D.map_comp χ, ← D.map_comp e',
        show D.map (χ.comp (e.comp (BiInterval.Emb.incl (le_max_left _ _) (min_le_left _ _)))) y =
          D.map i y from map_congr D (fun t => by
            show F (e.toFun _ : ℝ) = (t : ℝ)
            rw [he]
            exact hFid _ ((le_max_right _ _).trans t.2.1) (t.2.2.trans (min_le_right _ _))) y,
        show D.map (e'.comp (BiInterval.Emb.incl (le_max_left _ _) (min_le_left _ _))) y =
          D.map i y from map_congr D (fun t => he' _) y]
      rw [fix Vw _ ?_, fix Vb _ ?_]
      · rw [hub]
        exact d.black_act hNb rfl i (fun _ => rfl)
          (fun t => (min_le_right _ _).trans (chart_mem_carrier t.2).1) ub y
      · rw [huw]
        exact d.white_act hNw rfl i (fun _ => rfl)
          (fun t => (chart_mem_carrier t.2).2.trans (le_max_right _ _)) uw y
    · refine (one_mul _).trans (Eq.trans ?_ (mul_one _).symm)
      show π (D.map e (D.white _ y)) = d.act (D.map e' (D.white _ y))
      have hw := isWhite_chartImage p (K := ⟨K.lo, M.lo, h⟩)
        (show -2 < K.lo by linarith [hKh.1]) M.lo_neg
      rw [← D.map_white, ← D.map_white, mapWhite hw _ (fun t => he _),
        d.act_white hw _ (fun t => he' _)]
    · refine (one_mul _).trans (Eq.trans ?_ (mul_one _).symm)
      show π (D.map e (D.black _ y)) = d.act (D.map e' (D.black _ y))
      have hb := isBlack_chartImage p (K := ⟨M.hi, K.hi, h⟩) M.hi_pos
        (show K.hi < 2 by linarith [hKh.2])
      rw [← D.map_black, ← D.map_black, mapBlack hb _ (fun t => he _),
        d.act_black hb _ (fun t => he' _)]
  · exact hi.comp (D.map_injective χ)

end SideData

end FieldTheoryResults.ConformalNets
