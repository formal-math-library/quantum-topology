/-
Independence of the framed curves of a link of a marked surface of its parametrisation.
-/
import Canon.Bridge.Proofs.Skein.Marked.ArcMoves
import Canon.Bridge.Proofs.Skein.Marked.AxisFields
import Canon.Bridge.Proofs.Skein.Marked.ParamChange

/-!
# The axis of a link does not depend on the parametrisation

Two good parametrisations of one link of a marked surface have the same annuli and the same
rectangles.  After turning, the transition between two parametrisations of one rectangle keeps
the ends and the lower side, so their core lines are joined inside the rectangle.

## Main results

* `Skein.MarkedBridge.RectChange.exists_aligned_turn`: a change of parameters, after a turn.
* `Skein.MarkedBridge.isIsotopic_axis_of_bandSystemSet_eq`.
-/

noncomputable section

open Set Function Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  {g g' : ℝ × ℝ → F × ℝ} {B : Set F} {n m n' m' : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ}
  {a : Fin m → ℝ × ℝ → F × ℝ} {c' : Fin n' → ℝ × ℝ → F × ℝ} {a' : Fin m' → ℝ × ℝ → F × ℝ}

/-! ### Turns of the rectangle -/

/-- The sign of a turn. -/
def turnSign (b : Bool) : ℝ := cond b (-1) 1

/-- The turn of the rectangle which reverses the first variable if `r` and the second if `s`. -/
def rectTurn (r s : Bool) (p : ℝ × ℝ) : ℝ × ℝ :=
  (cond r 1 0 + turnSign r * p.1, turnSign s * p.2)

/-- The first variable of a turn. -/
def revTime (b : Bool) (t : ℝ) : ℝ := if b then 1 - t else t

theorem rectTurn_fst (r s : Bool) (p : ℝ × ℝ) : (rectTurn r s p).1 = revTime r p.1 := by
  cases r <;> simp [rectTurn, revTime, turnSign, sub_eq_add_neg]

theorem contDiff_revTime (b : Bool) : ContDiff ℝ ∞ (revTime b) := by
  cases b
  · exact contDiff_id
  · exact contDiff_const.sub contDiff_id

theorem revTime_mem (b : Bool) : MapsTo (revTime b) (Icc 0 1) (Icc 0 1) := fun t ht => by
  cases b
  · exact ht
  · exact ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩

theorem revTime_endTime (r b : Bool) : revTime r (endTime b) = endTime (r ^^ b) := by
  cases r <;> cases b <;> simp [revTime, endTime]

theorem turnSign_ne_zero (b : Bool) : turnSign b ≠ 0 := by cases b <;> simp [turnSign]

theorem rectTurn_rectTurn (r s : Bool) (p : ℝ × ℝ) : rectTurn r s (rectTurn r s p) = p := by
  cases r <;> cases s <;> simp [rectTurn, turnSign]

theorem rectTurn_injective (r s : Bool) : Injective (rectTurn r s) :=
  Function.LeftInverse.injective (rectTurn_rectTurn r s)

theorem rectTurn_mem {p : ℝ × ℝ} (hp : p ∈ bandRect) (r s : Bool) : rectTurn r s p ∈ bandRect := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
  cases r <;> cases s <;>
    simp only [rectTurn, turnSign, bandRect, mem_prod, mem_Icc, cond_false, cond_true] <;>
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem image_rectTurn (r s : Bool) : rectTurn r s '' bandRect = bandRect :=
  Subset.antisymm (image_subset_iff.2 fun _ hp => rectTurn_mem hp r s)
    fun p hp => ⟨_, rectTurn_mem hp r s, rectTurn_rectTurn r s p⟩

theorem rectTurn_fst_end {p : ℝ × ℝ} (r s : Bool) :
    (rectTurn r s p).1 = 0 ∨ (rectTurn r s p).1 = 1 ↔ p.1 = 0 ∨ p.1 = 1 := by
  cases r
  · simp [rectTurn, turnSign]
  · simp only [rectTurn, turnSign, cond_true]
    constructor <;> rintro (h | h) <;> first | (left; linarith) | (right; linarith)

/-- The differential of a turn. -/
def rectTurnLin (r s : Bool) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (turnSign r • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (turnSign s • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem hasFDerivAt_rectTurn (r s : Bool) (p : ℝ × ℝ) :
    HasFDerivAt (rectTurn r s) (rectTurnLin r s) p :=
  ((hasFDerivAt_fst.const_mul _).const_add _).prodMk (hasFDerivAt_snd.const_mul _)

theorem contDiff_rectTurn (r s : Bool) : ContDiff ℝ ∞ (rectTurn r s) :=
  (contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk (contDiff_const.mul contDiff_snd)

theorem rectTurnLin_injective (r s : Bool) : Injective (rectTurnLin r s) := fun _ _ h =>
  Prod.ext (mul_left_cancel₀ (turnSign_ne_zero r) (congrArg Prod.fst h))
    (mul_left_cancel₀ (turnSign_ne_zero s) (congrArg Prod.snd h))

variable [IsManifold (𝓡∂ 2) ∞ F]

omit [IsManifold (𝓡∂ 2) ∞ F] in
theorem mfderivWithin_turn (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ g bandRect)
    (r s : Bool) {p : ℝ × ℝ} (hp : p ∈ bandRect) (v : ℝ × ℝ) :
    (mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (g ∘ rectTurn r s) bandRect p v : Vec3) =
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel g bandRect (rectTurn r s p)
        (rectTurnLin r s v) := by
  have h := ((hg _ (rectTurn_mem hp r s)).mdifferentiableWithinAt
      (by simp)).hasMFDerivWithinAt.comp p
    (hasFDerivAt_rectTurn r s p).hasFDerivWithinAt.hasMFDerivWithinAt
    fun q hq => rectTurn_mem hq r s
  exact DFunLike.congr_fun (h.mfderivWithin (uniqueDiffOn_rect p hp).uniqueMDiffWithinAt) v

omit [IsManifold (𝓡∂ 2) ∞ F] in
theorem bandVel_turn (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ g bandRect) (r s : Bool)
    {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    bandVel (g ∘ rectTurn r s) p = turnSign r • bandVel g (rectTurn r s p) :=
  (mfderivWithin_turn hg r s hp _).trans ((band_apply g _ _).trans (by simp [rectTurnLin]; rfl))

omit [IsManifold (𝓡∂ 2) ∞ F] in
theorem bandAcross_turn (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ g bandRect) (r s : Bool)
    {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    bandAcross (g ∘ rectTurn r s) p = turnSign s • bandAcross g (rectTurn r s p) :=
  (mfderivWithin_turn hg r s hp _).trans ((band_apply g _ _).trans (by simp [rectTurnLin]; rfl))

omit [IsManifold (𝓡∂ 2) ∞ F] in
theorem isRectBand_turn (hg : IsRectBand (𝓡∂ 2) g) (r s : Bool) :
    IsRectBand (𝓡∂ 2) (g ∘ rectTurn r s) where
  smooth := hg.smooth.comp (contDiff_rectTurn r s).contMDiff.contMDiffOn
    fun _ hp => rectTurn_mem hp r s
  immersion _ hp v w h := rectTurnLin_injective r s <| hg.immersion _ (rectTurn_mem hp r s) <|
    (mfderivWithin_turn hg.smooth r s hp v).symm.trans
      (Eq.trans h (mfderivWithin_turn hg.smooth r s hp w))
  injOn _ hp _ hq h :=
    rectTurn_injective r s (hg.injOn (rectTurn_mem hp r s) (rectTurn_mem hq r s) h)
  boundary_iff _ hp := (hg.boundary_iff _ (rectTurn_mem hp r s)).trans (rectTurn_fst_end r s)

omit [IsManifold (𝓡∂ 2) ∞ F] in
theorem isGood_turn (hg : IsRectBand (𝓡∂ 2) g) (hgood : IsGood g) (r s : Bool) :
    IsGood (g ∘ rectTurn r s) := fun p hp he => by
  rw [bandVel_turn hg.smooth r s hp, Prod.smul_fst, PiLp.smul_apply, smul_eq_mul]
  exact mul_ne_zero (turnSign_ne_zero r)
    (hgood _ (rectTurn_mem hp r s) ((rectTurn_fst_end r s).2 he))

/-- A turned level is in the band. -/
theorem turnSign_mul_mem {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (s : Bool) :
    turnSign s * x ∈ Icc (-1 : ℝ) 1 :=
  (rectTurn_mem (p := (0, x)) ⟨by simp, hx⟩ false s).2

theorem rectTurn_level (r s : Bool) (t x : ℝ) :
    rectTurn r s (t, turnSign s * x) = (revTime r t, x) := by
  refine Prod.ext (rectTurn_fst r s _) ?_
  cases s <;> simp [rectTurn, turnSign]

/-- A normal of a band in turned parameters is one of the turned band. -/
theorem isNormal_turn (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ g bandRect) {σ : ℝ → ℝ}
    (hσ : ∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ Icc (-1 : ℝ) 1) {w : ℝ → Vec3} (h : IsNormal g σ w)
    (r s : Bool) : IsNormal (g ∘ rectTurn r s) (fun t => turnSign s * σ (revTime r t))
      fun t => w (revTime r t) := by
  refine ⟨(h.1.comp (contDiff_revTime r).contMDiff.contMDiffOn (revTime_mem r)).congr
    fun t _ => framedPoint_ext (congrArg g (rectTurn_level r s t _)) rfl, fun t ht => ?_,
    fun b => ?_⟩
  · have hp : (t, turnSign s * σ (revTime r t)) ∈ bandRect :=
      ⟨ht, turnSign_mul_mem (hσ _ (revTime_mem r ht)) s⟩
    rw [bandVel_turn hg _ _ hp, bandAcross_turn hg _ _ hp, rectTurn_level]
    refine Fintype.linearIndependent_iff.2 fun x hx => ?_
    have := Fintype.linearIndependent_iff.1 (h.2.1 _ (revTime_mem r ht))
      ![x 0 * turnSign r, x 1 * turnSign s, x 2] (by
        rw [← hx]
        simp [Fin.sum_univ_three, smul_smul])
    intro i
    fin_cases i
    · exact (mul_eq_zero.1 (this 0)).resolve_right (turnSign_ne_zero _)
    · exact (mul_eq_zero.1 (this 1)).resolve_right (turnSign_ne_zero _)
    · exact this 2
  · show ∃ c > (0 : ℝ), w (revTime r (endTime b)) = (0, c)
    rw [revTime_endTime]
    exact h.2.2 _

/-! ### Changes of parameters, turned -/

/-- A change of parameters of the rectangle carries no side to an interior point. -/
theorem RectChange.mem_interior {Λ : ℝ × ℝ → ℝ × ℝ} (hΛ : RectChange Λ) {p : ℝ × ℝ}
    (hp : p ∈ bandRect) (h : Λ p ∈ interior bandRect) : p ∈ interior bandRect := by
  have hid : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (id : ℝ × ℝ → ℝ × ℝ) bandRect :=
    contMDiffOn_id
  have := rectTransition_mem_interior (f := id) hid hΛ.contDiffOn.contMDiffOn hΛ.injOn
    (by rw [image_id]; exact hΛ.surjOn)
    (fun q hq => by rw [mfderivWithin_eq_fderivWithin]; exact hΛ.immersion q hq) h
    (by rw [mfderivWithin_id (uniqueDiffOn_rect _ (hΛ.mapsTo hp)).uniqueMDiffWithinAt]
        exact fun _ _ e => e)
  rwa [rectTransition_eq hΛ.injOn hp (by rfl)] at this

/-- A continuous function on a preconnected set with two possible values is constant. -/
theorem eqOn_const_or_of_two_values {S : Set ℝ} (hS : IsPreconnected S) {f : ℝ → ℝ}
    (hf : ContinuousOn f S) {c d : ℝ} (hcd : c < d) (h : ∀ x ∈ S, f x = c ∨ f x = d) :
    (∀ x ∈ S, f x = c) ∨ ∀ x ∈ S, f x = d := by
  by_contra hn
  push Not at hn
  obtain ⟨⟨x, hx, hxc⟩, y, hy, hyd⟩ := hn
  obtain ⟨z, hz, e⟩ := hS.intermediate_value hy hx hf
    (show (c + d) / 2 ∈ Icc (f y) (f x) by
      rw [(h x hx).resolve_left hxc, (h y hy).resolve_right hyd]
      exact ⟨by linarith, by linarith⟩)
  rcases h z hz with e' | e' <;> linarith

/-- **A change of parameters of the rectangle keeps, after a turn, each end and the lower
side.** -/
theorem RectChange.exists_aligned_turn {Λ : ℝ × ℝ → ℝ × ℝ} (hΛ : RectChange Λ) :
    ∃ r s, let θ := fun p => rectTurn r s (Λ p)
      ContDiffOn ℝ ∞ θ bandRect ∧ MapsTo θ bandRect bandRect ∧
      (∀ y ∈ Icc (-1 : ℝ) 1, (θ (0, y)).1 = 0) ∧ (∀ y ∈ Icc (-1 : ℝ) 1, (θ (1, y)).1 = 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (θ (t, -1)).2 = -1) ∧
      ∀ q ∈ bandRect, Injective (fderivWithin ℝ θ bandRect q) := by
  have h0I : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by simp
  obtain ⟨r, hr⟩ : ∃ r : Bool, ∀ b, ∀ y ∈ Icc (-1 : ℝ) 1,
      (Λ (endTime b, y)).1 = endTime (r ^^ b) := by
    have hne : (Λ (0, 0)).1 ≠ (Λ (1, 0)).1 := fun e =>
      zero_ne_one (hΛ.end_inj (.inl rfl) (.inr rfl) e)
    have h0 := (hΛ.end_iff _ (mem_bandRect_end (.inl rfl) h0I)).2 (.inl rfl)
    have h1 := (hΛ.end_iff _ (mem_bandRect_end (.inr rfl) h0I)).2 (.inr rfl)
    rcases h0 with e0 | e0 <;> rcases h1 with e1 | e1
    · exact absurd (e0.trans e1.symm) hne
    · refine ⟨false, fun b y hy => ?_⟩
      rw [hΛ.end_fst (endTime_eq b) hy]
      cases b <;> simpa [endTime]
    · refine ⟨true, fun b y hy => ?_⟩
      rw [hΛ.end_fst (endTime_eq b) hy]
      cases b <;> simpa [endTime]
    · exact absurd (e0.trans e1.symm) hne
  -- the lower side goes into one side
  have hside : ∀ t ∈ Ioo (0 : ℝ) 1, (Λ (t, -1)).2 = -1 ∨ (Λ (t, -1)).2 = 1 := by
    intro t ht
    have hp : ((t, -1) : ℝ × ℝ) ∈ bandRect := ⟨Ioo_subset_Icc_self ht, by simp⟩
    by_contra hn
    push Not at hn
    have hne : ¬((Λ (t, -1)).1 = 0 ∨ (Λ (t, -1)).1 = 1) := fun h =>
      ((hΛ.end_iff _ hp).1 h).elim ht.1.ne' ht.2.ne
    push Not at hne
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hΛ.mapsTo hp
    have hin := hΛ.mem_interior hp (by
      rw [interior_bandRect]
      exact ⟨⟨h1.lt_of_ne' hne.1, h2.lt_of_ne hne.2⟩, h3.lt_of_ne' hn.1, h4.lt_of_ne hn.2⟩)
    rw [interior_bandRect] at hin
    exact lt_irrefl _ hin.2.1
  have hlow : ContinuousOn (fun t : ℝ => (Λ (t, -1)).2) (Icc 0 1) :=
    hΛ.contDiffOn.continuousOn.snd.comp (continuousOn_id.prodMk continuousOn_const)
      fun t ht => ⟨ht, by simp⟩
  obtain ⟨s, hs⟩ : ∃ s : Bool, ∀ t ∈ Icc (0 : ℝ) 1, turnSign s * (Λ (t, -1)).2 = -1 := by
    have hcl : Icc (0 : ℝ) 1 ⊆ closure (Ioo 0 1) := by rw [closure_Ioo zero_ne_one]
    rcases eqOn_const_or_of_two_values isPreconnected_Ioo (hlow.mono Ioo_subset_Icc_self)
      (by norm_num : (-1 : ℝ) < 1) hside with h | h
    · refine ⟨false, fun t ht => ?_⟩
      have e := EqOn.of_subset_closure (g := fun _ => (-1 : ℝ)) h hlow continuousOn_const
        Ioo_subset_Icc_self hcl ht
      simp only [turnSign, cond_false, one_mul]
      exact e
    · refine ⟨true, fun t ht => ?_⟩
      have e := EqOn.of_subset_closure (g := fun _ => (1 : ℝ)) h hlow continuousOn_const
        Ioo_subset_Icc_self hcl ht
      simp only [turnSign, cond_true]
      rw [show (Λ (t, -1)).2 = 1 from e]
      norm_num
  refine ⟨r, s, (contDiff_rectTurn r s).comp_contDiffOn hΛ.contDiffOn,
    fun p hp => rectTurn_mem (hΛ.mapsTo hp) r s, fun y hy => ?_, fun y hy => ?_, hs,
    fun q hq => ?_⟩
  · have e := hr false y hy
    cases r <;> simp_all [rectTurn, turnSign, endTime]
  · have e := hr true y hy
    cases r <;> simp_all [rectTurn, turnSign, endTime]
  · have hd := ((hasFDerivAt_rectTurn r s (Λ q)).comp_hasFDerivWithinAt q
      (hΛ.contDiffOn.differentiableOn (by simp) q hq).hasFDerivWithinAt).fderivWithin
        (uniqueDiffOn_rect q hq)
    rw [show (fun p => rectTurn r s (Λ p)) = rectTurn r s ∘ Λ from rfl, hd]
    exact (rectTurnLin_injective r s).comp (hΛ.immersion q hq)

/-! ### The main theorem -/

variable {loop : Fin n → ℝ → FramedPoint F} {arc : Fin m → ℝ → FramedPoint F}
  {loop' : Fin n' → ℝ → FramedPoint F} {arc' : Fin m' → ℝ → FramedPoint F}

/-- **The axes of two good parametrisations of one link are isotopic.** -/
theorem isIsotopic_axis_of_bandSystemSet_eq [T2Space F] [CompactSpace F]
    (o : ManifoldOrientation (𝓡∂ 2) F) (h : IsGoodParam B c a) (h' : IsGoodParam B c' a')
    (he : bandSystemSet c a = bandSystemSet c' a')
    (hT : IsAxis B c a loop arc) (hT' : IsAxis B c' a' loop' arc') :
    (⟨n, m, loop, arc, hT.1⟩ : MarkedCurves F B).IsIsotopic ⟨n', m', loop', arc', hT'.1⟩ := by
  obtain ⟨hcc, τ, Λ, hΛ, hΛe⟩ := exists_rectChange h'.1 h.1 he
  obtain ⟨hp, hgood⟩ := h
  obtain ⟨hp', hgood'⟩ := h'
  obtain ⟨hs, hhor, -, -⟩ := id hp
  obtain ⟨hs', hhor', huniq', -⟩ := id hp'
  obtain ⟨hTm, hl0, hlw, ha0, haw⟩ := hT
  obtain ⟨hTm', hl0', hlw', ha0', haw'⟩ := hT'
  obtain ⟨e, r', hloops⟩ := exists_loopMoves_of_bandSet_eq hs.1 hs'.1 hcc hTm.loops hl0 hlw
    hTm'.loops hl0' hlw'
  choose r s hθ hθm h0 h1 hbot hinj using fun j => (hΛ j).exists_aligned_turn
  set θ : Fin m → ℝ × ℝ → ℝ × ℝ := fun j p => rectTurn (r j) (s j) (Λ j p)
  set f : Fin m → ℝ × ℝ → F × ℝ := fun j => a' (τ j) ∘ rectTurn (r j) (s j)
  set K := arcBandSet a
  have hθe : ∀ j, ∀ q ∈ bandRect, f j (θ j q) = a j q := fun j q hq => by
    show a' (τ j) (rectTurn (r j) (s j) (rectTurn (r j) (s j) (Λ j q))) = _
    rw [rectTurn_rectTurn, hΛe j q hq]
  have hτ : ∀ j, a' (τ j) '' bandRect = a j '' bandRect := fun j => by
    conv_lhs => rw [← (hΛ j).surjOn.image_eq_of_mapsTo (hΛ j).mapsTo, image_image]
    exact image_congr (hΛe j)
  have hg : IsGoodBands K a :=
    ⟨isRectBand_of_param hp, hhor, hgood, fun i j hij => Set.disjoint_left.2 (by
        rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
        exact hij (hs.2.2.2.1 j i q hq p hp e).1.symm),
      fun j => subset_iUnion (fun i => a i '' bandRect) j⟩
  have himg : ∀ j, f j '' bandRect = a j '' bandRect := fun j => by
    rw [image_comp, image_rectTurn, hτ j]
  have hf : IsGoodBands K f := by
    refine ⟨fun j => isRectBand_turn (isRectBand_of_param hp' (τ j)) _ _,
      fun j p hp q hq e he' => hhor' (τ j) _ (rectTurn_mem hp _ _) _ (rectTurn_mem hq _ _) ?_
        ((rectTurn_fst_end _ _).2 he'),
      fun j => isGood_turn (isRectBand_of_param hp' (τ j)) (hgood' (τ j)) _ _, ?_,
      fun j => (himg j).subset.trans (hg.subset j)⟩
    · simp only [rectTurn, e]
    · intro i j hij
      show Disjoint (f i '' bandRect) (f j '' bandRect)
      rw [himg, himg]
      exact hg.disjoint hij
  -- the arcs of the second axis in the turned parametrisation
  let arc'' : Fin m → ℝ → FramedPoint F := fun j t => arc' (τ j) (revTime (r j) t)
  let σ : Fin m → ℝ → ℝ := fun j => coreLevel B (a j)
  let σ' : Fin m → ℝ → ℝ := fun j t =>
    turnSign (s j) * coreLevel B (a' (τ j)) (revTime (r j) t)
  have hturn : ∀ j t, rectTurn (r j) (s j) (t, σ' j t) =
      (revTime (r j) t, coreLevel B (a' (τ j)) (revTime (r j) t)) := fun j t =>
    rectTurn_level _ _ _ _
  have hσm' : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, σ' j t ∈ Icc (-1 : ℝ) 1 := fun j t ht =>
    turnSign_mul_mem (coreLevel_mem hp' _ (revTime_mem _ ht)) _
  have hproj : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (arc'' j t).proj = f j (t, σ' j t) := fun j t ht => by
    show _ = a' (τ j) (rectTurn (r j) (s j) (t, σ' j t))
    rw [hturn]
    exact ha0' (τ j) _ (revTime_mem _ ht)
  have hw' : ∀ j, IsNormal (f j) (σ' j) fun t => (arc'' j t).vector := fun j =>
    isNormal_turn (isRectBand_of_param hp' (τ j)).smooth (fun t ht => coreLevel_mem hp' _ ht)
      (haw' (τ j)) _ _
  have hB : ∀ j b, (a j (endTime b, σ j (endTime b))).1 ∈ B := fun j b => by
    rw [← ha0 j _ (endTime_mem b)]
    exact hTm.end_mem j b
  -- the two lines have the same ends
  have hends : ∀ j b, θ j (endTime b, σ j (endTime b)) = (endTime b, σ' j (endTime b)) := by
    intro j b
    have hq : (endTime b, σ j (endTime b)) ∈ bandRect :=
      ⟨endTime_mem b, coreLevel_mem hp j (endTime_mem b)⟩
    have h1' : (θ j (endTime b, σ j (endTime b))).1 = endTime b := by
      cases b
      · exact h0 j _ hq.2
      · exact h1 j _ hq.2
    have hp : (endTime b, σ' j (endTime b)) ∈ bandRect :=
      ⟨endTime_mem b, hσm' j _ (endTime_mem b)⟩
    refine rectTurn_injective (r j) (s j) ((huniq' (τ j) (endTime (r j ^^ b)) ?_).unique
      ⟨rectTurn_mem (hθm j hq) _ _, ?_, ?_⟩ ⟨rectTurn_mem hp _ _, ?_, ?_⟩)
    · cases r j <;> cases b <;> simp [endTime]
    · rw [rectTurn_fst, h1', revTime_endTime]
    · show (f j (θ j (endTime b, σ j (endTime b)))).1 ∈ B
      rw [hθe j _ hq]
      exact hB j b
    · rw [hturn, revTime_endTime]
    · rw [hturn, revTime_endTime, ← ha0' (τ j) _ (endTime_mem _)]
      exact hTm'.end_mem _ _
  have harcs : Relation.EqvGen (ArcMove B K) arc arc'' :=
    exists_moves_of_transition o hg hf hθ hθm h0 h1 hbot hinj hθe
      (fun j => (contDiff_coreLevel _).contDiffOn)
      (fun j => (contDiff_const.mul ((contDiff_coreLevel _).comp (contDiff_revTime _))).contDiffOn)
      (fun j t ht => coreLevel_mem hp j ht) hσm' hends hB haw hw'
      (fun j t ht => ⟨ha0 j t ht, rfl⟩) fun j t ht => ⟨hproj j t ht, rfl⟩
  -- assembling
  have hd : Disjoint (bandSet c) K := hs.2.2.2.2.2
  have hK : ∀ x ∈ bandSet c, (𝓡∂ 2).IsInteriorPoint x.1 := by
    rintro _ ⟨i, u, v, huv, rfl⟩
    refine ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint _).resolve_right fun hb => ?_
    exact (thickeningModel.isInteriorPoint_iff_not_isBoundaryPoint _).1
      (hs.1.2.2.2.2 i u v huv) (TangleStack.mem_boundary_prod_real_iff.2 hb)
  have hL : IsLoopsIn (bandSet c) loop :=
    ⟨hTm.loops, fun i t => ⟨i, t, 0, by simp, (hl0 i t).symm⟩⟩
  have hA : IsArcsIn B K arc :=
    ⟨hTm.smooth, hTm.injective, fun j t ht => by
      rw [ha0 j t ht]
      exact hg.subset j (mem_image_of_mem _ ⟨ht, coreLevel_mem hp j ht⟩),
      hTm.arc_interior, hTm.end_boundary, hTm.end_mem, hTm.transverse, hTm.independent,
      hTm.vertical⟩
  have hT'' : IsMarkedCurves B (fun i t => loop' (e i) (if r' i then -t else t)) arc'' :=
    isMarkedCurves_of_parts hd hK ((isLoopsIn_iff_of_moves hloops).1 hL)
      ((isArcsIn_iff_of_moves harcs).1 hA)
  refine .trans _ _ _ (isIsotopic_of_moves hd hK hL hA hTm hT'' hloops harcs)
    (.rel _ _ (MarkedCurves.IsStep.of_Icc τ r e r'
      (Φ := fun i p => loop' (e i) (if r' i then -p.2 else p.2))
      (Ψ := fun j p => arc'' j p.2) (fun i => ?_)
      (fun j => (((hTm'.smooth (τ j)).comp (contDiff_revTime _).contMDiff.contMDiffOn (revTime_mem
          _))).comp
        contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2)
      (fun _ _ => hT'') (fun i t => rfl) (fun j t _ => rfl) (fun i t => rfl) fun j t _ => rfl))
  refine (ContMDiff.contMDiffOn ?_)
  cases r' i
  · exact (hTm'.loops.smooth (e i)).comp contDiff_snd.contMDiff
  · exact (hTm'.loops.smooth (e i)).comp contDiff_snd.neg.contMDiff

end Skein.MarkedBridge
