/-
A product structure on a collared space can be made the identity along the collar.
-/
import Canon.Lemmas.Bordism.CollarUnique
import Canon.Lemmas.Manifold.CollarTwist
import Mathlib.Topology.Piecewise

/-!
# Straightening a product structure along a collar

Let `c` be a collar of a compact `B` in a space `X` and `G` a closed set which near the bottom
consists of the segments over a set `P` of `B`.  If the space off `G` is `(B ∖ P) × [0, 1)` with
the bottom going to height zero, then it is so in a way which is the inverse of the collar on a
band: the band is squeezed onto the bottom, the given structure is applied and scaled to the
heights above the band, and the band is put back underneath.

## Main results

* `SkeinStructure.GraphBasis.exists_homeomorph_straight`.
-/

open Set Function Manifold Topology

noncomputable section

universe u v

namespace SkeinStructure.GraphBasis

variable {B : Type u} {X : Type v} {c : EuclideanHalfSpace 1 × B → X} {s : ℝ}

/-- The squeeze of the half-line which sends `[0, s]` to `0` and is the identity from `2 s` on. -/
def squeeze (s u : ℝ) : ℝ := max 0 (min u (2 * (u - s)))

/-- The right inverse of the squeeze with values above `s`. -/
def unsqueeze (s u : ℝ) : ℝ := max u (s + u / 2)

/-- The self map of `X` which moves the depth in the collar by `φ`. -/
def depthMap (c : EuclideanHalfSpace 1 × B → X) (φ : ℝ → ℝ) : X → X :=
  collarMap c fun q => (halfLineMk (φ (halfLineCoord q.1)), q.2)

/-- The depth in the collar cut off at `s`, and `s` outside the collar. -/
def depthBelow (c : EuclideanHalfSpace 1 × B → X) (s : ℝ) : X → ℝ :=
  extend c (fun q => min (halfLineCoord q.1) s) fun _ => s

variable [TopologicalSpace B] [CompactSpace B] [TopologicalSpace X] [T2Space X]

/-- A function which is continuous on the collar and agrees with a continuous function off a band
of the collar is continuous. -/
theorem continuous_of_comp_collar {Y : Type*} [TopologicalSpace Y] (hc : IsOpenEmbedding c)
    {f g : X → Y} (hf : Continuous (f ∘ c)) (hg : Continuous g) {R : ℝ}
    (hfg : ∀ x ∉ c '' {q | halfLineCoord q.1 ≤ R}, f x = g x) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ range c
  · obtain ⟨q, rfl⟩ := hx
    exact hc.continuousAt_iff.1 hf.continuousAt
  · refine hg.continuousAt.congr (Filter.eventually_of_mem
      ((isClosed_image_halfLineCoord_le hc.continuous R).isOpen_compl.mem_nhds
        fun h => hx (image_subset_range _ _ h)) fun y hy => (hfg y hy).symm)

/-- A depth change which is the identity far out is continuous on the space. -/
theorem continuous_depthMap (hc : IsOpenEmbedding c) {φ : ℝ → ℝ} (hφ : Continuous φ) {R : ℝ}
    (hR : ∀ u, R ≤ u → φ u = u) : Continuous (depthMap c φ) := by
  refine continuous_of_comp_collar hc (g := id) (R := R) ?_ continuous_id fun x hx => ?_
  · refine Continuous.congr (f := fun q => c (halfLineMk (φ (halfLineCoord q.1)), q.2)) ?_
      fun q => ?_
    swap
    · show _ = depthMap c φ (c q)
      rw [depthMap, collarMap_apply hc.injective]
    exact hc.continuous.comp ((continuous_halfLineMk.comp (hφ.comp
      (continuous_halfLineCoord.comp continuous_fst))).prodMk continuous_snd)
  · exact collarMap_of_notMem_image hc.injective
      (fun q hq => by simp [hR _ hq, halfLineMk_coord]) hx

/-- The cut off depth is continuous. -/
theorem continuous_depthBelow (hc : IsOpenEmbedding c) (s : ℝ) :
    Continuous (depthBelow c s) := by
  refine continuous_of_comp_collar hc (g := fun _ => s) (R := s) ?_ continuous_const fun x hx => ?_
  · refine Continuous.congr (f := fun q => min (halfLineCoord q.1) s) ?_
      fun q => ?_
    swap
    · show _ = depthBelow c s (c q)
      rw [depthBelow, hc.injective.extend_apply]
    exact (continuous_halfLineCoord.comp continuous_fst).min continuous_const
  · by_cases h : x ∈ range c
    · obtain ⟨q, rfl⟩ := h
      rw [depthBelow, hc.injective.extend_apply,
        min_eq_right (le_of_not_ge fun h => hx ⟨q, h, rfl⟩)]
    · exact extend_apply' _ _ _ fun ⟨q, hq⟩ => h ⟨q, hq⟩

omit [CompactSpace B] [T2Space X] in
/-- A depth change moves no point into `G` or out of it when it is the identity above the band in
which `G` is straight. -/
theorem depthMap_mem_iff (hc : IsOpenEmbedding c) {G : Set X} {P : Set B} {ε : ℝ} {φ : ℝ → ℝ}
    (hG : ∀ q, halfLineCoord q.1 < ε → (c q ∈ G ↔ q.2 ∈ P))
    (hφ : ∀ u, 0 ≤ u → u < ε → 0 ≤ φ u ∧ φ u < ε) (hid : ∀ u, ε ≤ u → φ u = u) (x : X) :
    depthMap c φ x ∈ G ↔ x ∈ G := by
  by_cases hx : x ∈ range c
  · obtain ⟨q, rfl⟩ := hx
    rw [depthMap, collarMap_apply hc.injective]
    rcases lt_or_ge (halfLineCoord q.1) ε with h | h
    · have h' := hφ _ (halfLineCoord_nonneg _) h
      rw [hG q h, hG _ (by rw [halfLineCoord_mk_of_nonneg h'.1]; exact h'.2)]
    · rw [hid _ h, halfLineMk_coord]
  · rw [depthMap, collarMap_of_notMem_range hx]

/-- **Straightening along the collar.** A product structure of the space off `G` can be chosen to
be the inverse of the collar on a band. -/
theorem exists_homeomorph_straight (hc : IsOpenEmbedding c) {G : Set X} {P : Set B} {ε : ℝ}
    (hε : 0 < ε) (hG : ∀ q, halfLineCoord q.1 < ε → (c q ∈ G ↔ q.2 ∈ P))
    (h : {x // x ∉ G} ≃ₜ {p : B // p ∉ P} × Ico (0 : ℝ) 1)
    (h0 : ∀ x p, x.1 = c (halfLineMk 0, p.1) → h x = (p, ⟨0, le_rfl, zero_lt_one⟩)) :
    ∃ (s : ℝ) (h' : {x // x ∉ G} ≃ₜ {p : B // p ∉ P} × Ico (0 : ℝ) 1),
      0 < s ∧ s < 1 ∧ s < ε ∧
      ∀ x p t, halfLineCoord t ≤ s → x.1 = c (t, p.1) →
        (h' x).1 = p ∧ ((h' x).2 : ℝ) = halfLineCoord t := by
  set s := min ε 1 / 3 with hs_def
  have hsb : 0 < s ∧ s < 1 ∧ 2 * s < ε := by
    have h1 := lt_min hε zero_lt_one
    refine ⟨by positivity, ?_, ?_⟩ <;>
      linarith [min_le_left ε 1, min_le_right ε 1, hs_def]
  obtain ⟨hs0, hs1, hsε⟩ := hsb
  have hsq : ∀ u, 2 * s ≤ u → squeeze s u = u := fun u hu => by
    rw [squeeze, min_eq_left (by linarith), max_eq_right (by linarith)]
  have hsq0 : ∀ u, u ≤ s → squeeze s u = 0 := fun u hu =>
    max_eq_left ((min_le_right _ _).trans (by linarith))
  have hun : ∀ u, 2 * s ≤ u → unsqueeze s u = u := fun u hu => max_eq_left (by linarith)
  have hsun : ∀ u, 0 ≤ u → squeeze s (unsqueeze s u) = u := by
    intro u hu
    rcases le_total (2 * s) u with h | h
    · rw [hun u h, hsq u h]
    · rw [unsqueeze, max_eq_right (by linarith), squeeze, min_eq_right (by linarith),
        max_eq_right (by linarith)]
      ring
  have huns : ∀ u, s ≤ u → unsqueeze s (squeeze s u) = u := by
    intro u hu
    rcases le_total (2 * s) u with h | h
    · rw [hsq u h, hun u h]
    · rw [squeeze, min_eq_right (by linarith), max_eq_right (by linarith), unsqueeze,
        max_eq_right (by linarith)]
      ring
  set Q := depthMap c (squeeze s)
  set R := depthMap c (unsqueeze s)
  have hQapply : ∀ q, Q (c q) = c (halfLineMk (squeeze s (halfLineCoord q.1)), q.2) :=
    fun q => collarMap_apply hc.injective _ q
  have hRapply : ∀ q, R (c q) = c (halfLineMk (unsqueeze s (halfLineCoord q.1)), q.2) :=
    fun q => collarMap_apply hc.injective _ q
  have hQc : Continuous Q := continuous_depthMap hc (by unfold squeeze; fun_prop) hsq
  have hRc : Continuous R := continuous_depthMap hc (by unfold unsqueeze; fun_prop) hun
  have hQG : ∀ x, Q x ∈ G ↔ x ∈ G := depthMap_mem_iff hc hG
    (fun u h0 hu => ⟨le_max_left _ _, max_lt (h0.trans_lt hu) ((min_le_left _ _).trans_lt hu)⟩)
    fun u hu => hsq u (by linarith)
  have hRG : ∀ x, R x ∈ G ↔ x ∈ G := depthMap_mem_iff hc hG
    (fun u h0 hu => ⟨h0.trans (le_max_left _ _), max_lt hu (by linarith)⟩)
    fun u hu => hun u (by linarith)
  have hQR : ∀ x, Q (R x) = x := fun x => by
    by_cases hx : x ∈ range c
    · obtain ⟨q, rfl⟩ := hx
      rw [hRapply, hQapply]
      dsimp only
      rw [halfLineCoord_mk_of_nonneg (show 0 ≤ unsqueeze s _ from
          (halfLineCoord_nonneg q.1).trans (le_max_left _ _)),
        hsun _ (halfLineCoord_nonneg _), halfLineMk_coord]
    · have hR : R x = x := collarMap_of_notMem_range hx _
      rw [hR]
      exact collarMap_of_notMem_range hx _
  have hd : ∀ q, depthBelow c s (c q) = min (halfLineCoord q.1) s :=
    fun q => hc.injective.extend_apply _ _ q
  have hdmem : ∀ x, depthBelow c s x ∈ Icc 0 s := fun x => by
    by_cases hx : x ∈ range c
    · obtain ⟨q, rfl⟩ := hx
      rw [hd]
      exact ⟨le_min (halfLineCoord_nonneg _) hs0.le, min_le_right _ _⟩
    · rw [depthBelow, extend_apply' _ _ _ fun ⟨q, hq⟩ => hx ⟨q, hq⟩]
      exact ⟨hs0.le, le_rfl⟩
  have hdR : ∀ x, depthBelow c s (R x) = s := fun x => by
    by_cases hx : x ∈ range c
    · obtain ⟨q, rfl⟩ := hx
      have hle : s ≤ unsqueeze s (halfLineCoord q.1) :=
        (by linarith [halfLineCoord_nonneg q.1] :
          s ≤ s + halfLineCoord q.1 / 2).trans (le_max_right _ _)
      rw [hRapply, hd]
      dsimp only
      rw [halfLineCoord_mk_of_nonneg (hs0.le.trans hle), min_eq_right hle]
    · have hR : R x = x := collarMap_of_notMem_range hx _
      rw [hR, depthBelow, extend_apply' _ _ _ fun ⟨q, hq⟩ => hx ⟨q, hq⟩]
  -- the squeezed point and the height of the straightened structure
  let q₁ : {x // x ∉ G} → {x // x ∉ G} := fun x => ⟨Q x.1, fun h' => x.2 ((hQG _).1 h')⟩
  have hq₁ : Continuous q₁ := (hQc.comp continuous_subtype_val).subtype_mk _
  let ht : {x // x ∉ G} → ℝ := fun x => depthBelow c s x.1 + (1 - s) * (h (q₁ x)).2
  have htmem : ∀ x, ht x ∈ Ico (0 : ℝ) 1 := fun x => by
    have h1 := hdmem x.1
    have h2 := (h (q₁ x)).2.2
    refine ⟨add_nonneg h1.1 (mul_nonneg (by linarith) h2.1), ?_⟩
    have : (1 - s) * ((h (q₁ x)).2 : ℝ) < 1 - s := mul_lt_of_lt_one_right (by linarith) h2.2
    linarith [h1.2, show ht x = depthBelow c s x.1 + (1 - s) * (h (q₁ x)).2 from rfl]
  let F : {x // x ∉ G} → {p : B // p ∉ P} × Ico (0 : ℝ) 1 := fun x =>
    ((h (q₁ x)).1, ⟨ht x, htmem x⟩)
  have hF : Continuous F :=
    ((h.continuous.comp hq₁).fst).prodMk ((((continuous_depthBelow hc s).comp
      continuous_subtype_val).add (continuous_const.mul
        (continuous_subtype_val.comp (h.continuous.comp hq₁).snd))).subtype_mk _)
  have hband : ∀ (x : {x // x ∉ G}) (p : {p : B // p ∉ P}) t (ht' : halfLineCoord t ≤ s),
      x.1 = c (t, p.1) → F x = (p, ⟨halfLineCoord t, halfLineCoord_nonneg t,
        ht'.trans_lt hs1⟩) := by
    intro x p t ht' hx
    have hq : h (q₁ x) = (p, ⟨0, le_rfl, zero_lt_one⟩) := by
      refine h0 _ _ ?_
      show Q x.1 = _
      rw [hx, hQapply, hsq0 _ ht']
    refine Prod.ext (show (h (q₁ x)).1 = p from congrArg Prod.fst hq) (Subtype.ext ?_)
    show depthBelow c s x.1 + (1 - s) * ((h (q₁ x)).2 : ℝ) = halfLineCoord t
    rw [hq, hx, hd, min_eq_left ht']
    simp
  -- the inverse
  have hlo : ∀ y : {p : B // p ∉ P} × Ico (0 : ℝ) 1, c (halfLineMk (min (y.2 : ℝ) s), y.1.1) ∉ G :=
    fun y hy => y.1.2 ((hG _ (by
      rw [halfLineCoord_mk_of_nonneg (le_min y.2.2.1 hs0.le)]
      exact (min_le_right _ _).trans_lt (by linarith))).1 hy)
  let up : {p : B // p ∉ P} × Ico (0 : ℝ) 1 → {p : B // p ∉ P} × Ico (0 : ℝ) 1 := fun y =>
    (y.1, ⟨max 0 ((y.2 - s) / (1 - s)), le_max_left _ _,
      max_lt zero_lt_one (by rw [div_lt_one (by linarith)]; linarith [y.2.2.2])⟩)
  let G₁ : {p : B // p ∉ P} × Ico (0 : ℝ) 1 → {x // x ∉ G} := fun y =>
    if (y.2 : ℝ) ≤ s then ⟨_, hlo y⟩
    else ⟨R (h.symm (up y)).1, fun h' => (h.symm (up y)).2 ((hRG _).1 h')⟩
  have hG₁ : Continuous G₁ := by
    refine Continuous.if_le ?_ ?_ (continuous_subtype_val.comp continuous_snd) continuous_const ?_
    · exact (hc.continuous.comp ((continuous_halfLineMk.comp
        ((continuous_subtype_val.comp continuous_snd).min continuous_const)).prodMk
          (continuous_subtype_val.comp continuous_fst))).subtype_mk _
    · refine (hRc.comp (continuous_subtype_val.comp (h.symm.continuous.comp ?_))).subtype_mk _
      exact continuous_fst.prodMk ((continuous_const.max
        (((continuous_subtype_val.comp continuous_snd).sub continuous_const).div_const _)
          ).subtype_mk _)
    · intro y hy
      refine Subtype.ext ?_
      have hb : c (halfLineMk 0, y.1.1) ∉ G := fun h' =>
        y.1.2 ((hG _ (by rw [halfLineCoord_mk_of_nonneg le_rfl]; exact hε)).1 h')
      have hup : h.symm (up y) = ⟨_, hb⟩ := by
        rw [h.symm_apply_eq, h0 ⟨_, hb⟩ y.1 rfl]
        exact Prod.ext rfl (Subtype.ext (by simp [up, hy]))
      show c _ = R (h.symm (up y)).1
      rw [hup, hRapply, hy, min_self]
      dsimp only
      rw [halfLineCoord_mk_of_nonneg le_rfl, unsqueeze, max_eq_right (by linarith)]
      simp
  have hright : ∀ y, F (G₁ y) = y := by
    intro y
    by_cases hy : (y.2 : ℝ) ≤ s
    · rw [show G₁ y = ⟨_, hlo y⟩ from if_pos hy]
      rw [hband ⟨_, hlo y⟩ y.1 (halfLineMk (min (y.2 : ℝ) s))
        (by rw [halfLineCoord_mk_of_nonneg (le_min y.2.2.1 hs0.le)]; exact min_le_right _ _) rfl]
      exact Prod.ext rfl (Subtype.ext (by
        simpa [min_eq_left hy] using halfLineCoord_mk_of_nonneg y.2.2.1))
    · set w := h.symm (up y)
      rw [show G₁ y = ⟨R w.1, fun h' => w.2 ((hRG _).1 h')⟩ from if_neg hy]
      have hq : q₁ ⟨R w.1, fun h' => w.2 ((hRG _).1 h')⟩ = w := Subtype.ext (hQR _)
      refine Prod.ext ?_ (Subtype.ext ?_)
      · show (h (q₁ _)).1 = _
        rw [hq, h.apply_symm_apply]
      · show depthBelow c s (R w.1) + (1 - s) * ((h (q₁ _)).2 : ℝ) = _
        rw [hq, hdR, h.apply_symm_apply]
        show s + (1 - s) * max 0 (((y.2 : ℝ) - s) / (1 - s)) = _
        rw [max_eq_right (div_nonneg (by linarith) (by linarith)),
          mul_div_cancel₀ _ (by linarith)]
        ring
  have hleft : ∀ x, G₁ (F x) = x := by
    intro x
    by_cases hx : x.1 ∈ c '' {q | halfLineCoord q.1 ≤ s}
    · obtain ⟨⟨t, p⟩, ht', hxq⟩ := hx
      have hp : p ∉ P := fun hp => x.2 (hxq ▸ (hG (t, p) (lt_of_le_of_lt ht' (by linarith))).2 hp)
      rw [hband x ⟨p, hp⟩ t ht' hxq.symm]
      refine (if_pos ht').trans (Subtype.ext ?_)
      show c (halfLineMk (min (halfLineCoord t) s), p) = x.1
      rw [min_eq_left ht', halfLineMk_coord, hxq]
    · have hds : depthBelow c s x.1 = s := by
        by_cases h' : x.1 ∈ range c
        · obtain ⟨q, hq⟩ := h'
          rw [← hq, hd, min_eq_right (le_of_not_ge fun h => hx ⟨q, h, hq⟩)]
        · exact extend_apply' _ _ _ fun ⟨q, hq⟩ => h' ⟨q, hq⟩
      -- squeezing takes the point off the bottom
      have hpos : 0 < ((h (q₁ x)).2 : ℝ) := by
        refine (h (q₁ x)).2.2.1.lt_of_ne fun he => hx ?_
        have hb : c (halfLineMk 0, (h (q₁ x)).1.1) ∉ G := fun h' =>
          (h (q₁ x)).1.2 ((hG _ (by rw [halfLineCoord_mk_of_nonneg le_rfl]; exact hε)).1 h')
        have hq' : h (q₁ x) = ((h (q₁ x)).1, ⟨0, le_rfl, zero_lt_one⟩) :=
          Prod.ext rfl (Subtype.ext he.symm)
        have hq : q₁ x = ⟨_, hb⟩ := h.injective (hq'.trans (h0 ⟨_, hb⟩ _ rfl).symm)
        have hQx : Q x.1 = c (halfLineMk 0, (h (q₁ x)).1.1) := congrArg Subtype.val hq
        by_cases h' : x.1 ∈ range c
        · obtain ⟨q, hq'⟩ := h'
          refine ⟨q, ?_, hq'⟩
          rw [← hq', hQapply] at hQx
          have h2 := congrArg (fun z => halfLineCoord z.1) (hc.injective hQx)
          replace h2 : squeeze s (halfLineCoord q.1) = 0 :=
            (halfLineCoord_mk_of_nonneg (show 0 ≤ squeeze s _ from le_max_left _ _)).symm.trans
              (h2.trans (halfLineCoord_mk_of_nonneg le_rfl))
          by_contra hlt
          have hlt' : s < halfLineCoord q.1 := not_le.1 hlt
          exact (lt_max_of_lt_right (lt_min (hs0.trans hlt') (by linarith))).ne' h2
        · have hQ' : Q x.1 = x.1 := collarMap_of_notMem_range h' _
          exact absurd ⟨_, hQx.symm.trans hQ'⟩ h'
      have hgt : ¬ ((F x).2 : ℝ) ≤ s := not_le.2 (by
        show s < depthBelow c s x.1 + (1 - s) * ((h (q₁ x)).2 : ℝ)
        rw [hds]
        exact lt_add_of_pos_right _ (mul_pos (by linarith) hpos))
      refine (if_neg hgt).trans (Subtype.ext ?_)
      have hup : up (F x) = h (q₁ x) := by
        refine Prod.ext rfl (Subtype.ext ?_)
        show max 0 ((depthBelow c s x.1 + (1 - s) * ((h (q₁ x)).2 : ℝ) - s) / (1 - s)) = _
        rw [hds, add_sub_cancel_left, mul_div_cancel_left₀ _ (by linarith),
          max_eq_right hpos.le]
      show R (h.symm (up (F x))).1 = x.1
      rw [hup, h.symm_apply_apply]
      by_cases h' : x.1 ∈ range c
      · obtain ⟨q, hq⟩ := h'
        show R (Q x.1) = _
        rw [← hq, hQapply, hRapply]
        dsimp only
        rw [halfLineCoord_mk_of_nonneg (show 0 ≤ squeeze s _ from le_max_left _ _),
          huns _ (le_of_not_ge fun h => hx ⟨q, h, hq⟩), halfLineMk_coord]
      · show R (Q x.1) = _
        rw [show Q x.1 = x.1 from collarMap_of_notMem_range h' _]
        exact collarMap_of_notMem_range h' _
  refine ⟨s, ⟨⟨F, G₁, hleft, hright⟩, hF, hG₁⟩, hs0, hs1, by linarith, fun x p t ht' hx => ?_⟩
  exact ⟨congrArg Prod.fst (hband x p t ht' hx),
    congrArg (fun y : _ × Ico (0 : ℝ) 1 => (y.2 : ℝ)) (hband x p t ht' hx)⟩

end SkeinStructure.GraphBasis

end
