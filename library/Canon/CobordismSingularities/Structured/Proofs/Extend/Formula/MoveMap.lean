import Canon.CobordismSingularities.Structured.Proofs.Extend.Formula.BandExtension

/-!
# The moved map of positions

Disjoint open sets around the parts of the stratum of codimension `i + 1` with one label separate
the symmetric extensions of the moved free coordinates: together they give one map of positions,
smooth on an open set, which moves only the free coordinates, is the identity outside the band and
commutes with the reflections in the radial coordinates.

## Main definitions

* `CobordismSingularities.Extend.labelArg N k i u`: the point of the stratum under a point, folded.
* `CobordismSingularities.Extend.bandSet`, `bandMove`, `moveDomain`: the map and its domain.

## Main results

* `CobordismSingularities.Extend.exists_labelNhds`: the disjoint open sets.
* `CobordismSingularities.Extend.contDiffOn_bandMove`: smoothness.
* `CobordismSingularities.Extend.bandMove_flip`: the symmetry.
-/

open Filter HigherBord Set Topology
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l r N : ℕ} {K : Fin n → ℕ}

/-- The first `N` coordinates of the point of the stratum of codimension `i + 1` under a point,
the radial ones without sign. -/
def labelArg (N k i : ℕ) (u : Ambient r n l) : Ambient N n l :=
  (fun c => (stratumCoords k (i + 1)).indicator
    (fun p => if p < k then |extendZero r u.1 p| else extendZero r u.1 p) c, u.2)

/-- Taking it is continuous. -/
theorem continuous_labelArg (i : ℕ) : Continuous (labelArg (r := r) (n := n) (l := l) N k i) := by
  refine (continuous_pi fun c => ?_).prodMk continuous_snd
  have h := (contDiff_ambientPoint (r := r) (n := n) (l := l) (c : ℕ)).continuous
  by_cases hc : (c : ℕ) ∈ stratumCoords k (i + 1)
  · simp only [indicator_of_mem hc]
    split_ifs
    · exact h.abs
    · exact h
  · simpa only [indicator_of_notMem hc] using continuous_const

/-- A reflection in a radial coordinate in a point of `ℝ^r`. -/
def flipPoint (c : Fin r) (u : Ambient r n l) : Ambient r n l := (flipFst c u.1, u.2)

/-- A reflection negates one coordinate. -/
theorem extendZero_flipFst (c : Fin r) (e : Fin r → ℝ) (p : ℕ) :
    extendZero r (flipFst c e) p = if p = c then -extendZero r e p else extendZero r e p := by
  by_cases hp : p < r
  · simp only [extendZero, dif_pos hp, flipFst_eq_update, Function.update_apply, Fin.ext_iff]
    split_ifs with h
    · exact congrArg (fun a => -e a) (Fin.ext h.symm)
    · rfl
  · simp [extendZero, hp]

/-- The free part commutes with the reflections. -/
theorem freeFin_flipFst (i : ℕ) (c : Fin r) (e : Fin r → ℝ) :
    freeFin r k i (flipFst c e) = flipFst c (freeFin r k i e) := by
  funext p
  simp only [freeFin, keepCoords_apply, flipFst_eq_update, Function.update_apply]
  split_ifs <;> simp_all

/-- The folded point of the stratum does not see the reflections. -/
theorem labelArg_flipPoint (i : ℕ) {c : Fin r} (hc : (c : ℕ) < k) (u : Ambient r n l) :
    labelArg N k i (flipPoint c u) = labelArg N k i u := by
  refine Prod.ext (funext fun p => ?_) rfl
  show (stratumCoords k (i + 1)).indicator
      (fun q => if q < k then |extendZero r (flipFst c u.1) q| else extendZero r (flipFst c u.1) q)
      (p : ℕ) = (stratumCoords k (i + 1)).indicator
      (fun q => if q < k then |extendZero r u.1 q| else extendZero r u.1 q) (p : ℕ)
  refine congrFun (congrArg _ (funext fun q => ?_)) _
  rw [extendZero_flipFst]
  split_ifs with h1 h2 h2
  · rw [abs_neg]
  · rfl
  · omega
  · rfl

/-- **The free part and the rest under a reflection.** -/
theorem movedArg_flipPoint {i : ℕ} (hi : i < k) {W : ℝ} {c : Fin r} (hc : (c : ℕ) < k)
    (u : Ambient r n l) :
    movedArg r k i W (flipPoint c u) =
      (flipFst c (movedArg r k i W u).1, (movedArg r k i W u).2) := by
  refine Prod.ext (freeFin_flipFst i c u.1) (Prod.ext (funext fun p => ?_) rfl)
  simp only [movedArg, restPoint, flipPoint]
  by_cases hp : (p : ℕ) ∈ range (linkCoord k i)
  · simp [hp]
  simp only [hp, if_false]
  rcases eq_or_ne p c with rfl | hne
  · have hlt : (p : ℕ) < k - i := by
      by_contra hge
      exact hp ((mem_range_linkCoord hi).2 ⟨by
        rintro (h | ⟨h, -⟩) <;> omega, by unfold radialCoord; omega⟩)
    simp [hlt, flipFst_eq_update, squashCoord_neg]
  · simp [flipFst_eq_update, Function.update_of_ne hne]

variable {ι : Type*} (i : ℕ) (W : ℝ) (U : ι → Set (Ambient N n l))
  (O : ι → Set ((Fin r → ℝ) × Ambient r n l))
  (g : ι → (Fin r → ℝ) × Ambient r n l → Fin r → ℝ)

variable (k) in
/-- The points in the band over the label `v` where its extension is given. -/
def bandSet (v : ι) : Set (Ambient r n l) :=
  {u | |extendZero r u.1 (radialCoord k i)| < W / 2 ∧ labelArg N k i u ∈ U v ∧
    movedArg r k i W u ∈ O v}

variable (k) in
/-- Where the moved map is smooth. -/
def moveDomain : Set (Ambient r n l) :=
  {u | W / 4 < |extendZero r u.1 (radialCoord k i)|} ∪ ⋃ v, bandSet k i W U O v

open scoped Classical in
variable (k) in
/-- **The moved map**: in the band over a label the free coordinates go to the extension, cut
off where the band ends. -/
def bandMove (u : Ambient r n l) : Fin r → ℝ :=
  if h : ∃ v, u ∈ bandSet k i W U O v then
    u.1 + bandProfile (W / 2) (extendZero r u.1 (radialCoord k i)) •
      freeFin r k i (g h.choose (movedArg r k i W u) - u.1)
  else u.1

variable {i W U O g}

/-- The sets are open. -/
theorem isOpen_bandSet (hW : 0 < W) {v : ι} (hU : IsOpen (U v)) (hO : IsOpen (O v)) :
    IsOpen (bandSet k i W U O v) :=
  (isOpen_lt (contDiff_ambientPoint (r := r) (n := n) (l := l) _).continuous.abs
    continuous_const).inter ((hU.preimage (continuous_labelArg i)).inter
      (hO.preimage (((freeFin r k i).continuous.comp continuous_fst).prodMk
        (contDiff_restPoint hW).continuous)))

/-- The domain is open. -/
theorem isOpen_moveDomain (hW : 0 < W) (hU : ∀ v, IsOpen (U v)) (hO : ∀ v, IsOpen (O v)) :
    IsOpen (moveDomain k i W U O) :=
  (isOpen_lt continuous_const
    (contDiff_ambientPoint (r := r) (n := n) (l := l) _).continuous.abs).union
    (isOpen_iUnion fun v => isOpen_bandSet hW (hU v) (hO v))

/-- The map in the band over a label. -/
theorem bandMove_of_mem (hdisj : Pairwise (Function.onFun Disjoint U)) {v : ι} {u : Ambient r n l}
    (hu : u ∈ bandSet k i W U O v) :
    bandMove k i W U O g u = u.1 + bandProfile (W / 2) (extendZero r u.1 (radialCoord k i)) •
      freeFin r k i (g v (movedArg r k i W u) - u.1) := by
  have h : ∃ v, u ∈ bandSet k i W U O v := ⟨v, hu⟩
  rw [bandMove, dif_pos h,
    hdisj.eq (Set.not_disjoint_iff.2 ⟨_, h.choose_spec.2.1, hu.2.1⟩)]

/-- **Only free coordinates move.** -/
theorem bandMove_apply_of_notMem (u : Ambient r n l) {c : Fin r}
    (hc : (c : ℕ) ∉ range (linkCoord k i)) : bandMove k i W U O g u c = u.1 c := by
  unfold bandMove
  split_ifs
  · simp [freeFin, keepCoords_apply, hc]
  · rfl

/-- **Outside the band nothing moves.** -/
theorem bandMove_eq_self (hW : 0 < W) {u : Ambient r n l}
    (h : W / 4 ≤ |extendZero r u.1 (radialCoord k i)|) : bandMove k i W U O g u = u.1 := by
  unfold bandMove
  split_ifs
  · simp [bandProfile_eq_zero (show 0 < W / 2 by linarith)
      (show W / 2 / 2 ≤ |extendZero r u.1 (radialCoord k i)| by linarith)]
  · rfl

/-- **The moved map is smooth.** -/
theorem contDiffOn_bandMove (hW : 0 < W) (hdisj : Pairwise (Function.onFun Disjoint U))
    (hU : ∀ v, IsOpen (U v)) (hO : ∀ v, IsOpen (O v)) (hg : ∀ v, ContDiffOn ℝ ∞ (g v) (O v)) :
    ContDiffOn ℝ ∞ (bandMove k i W U O g) (moveDomain k i W U O) := by
  rintro u (hu | hu)
  · refine (contDiff_fst.contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [(isOpen_lt continuous_const
      (contDiff_ambientPoint (r := r) (n := n) (l := l) _).continuous.abs).mem_nhds hu] with z hz
      using bandMove_eq_self hW (le_of_lt hz)
  · obtain ⟨v, hv⟩ := mem_iUnion.1 hu
    have hopen := isOpen_bandSet (k := k) (i := i) hW (hU v) (hO v)
    have harg : ContDiff ℝ ∞ (movedArg (n := n) (l := l) r k i W) :=
      ((freeFin r k i).contDiff.comp contDiff_fst).prodMk (contDiff_restPoint hW)
    have h : ContDiffOn ℝ ∞ (fun u : Ambient r n l => u.1 +
        bandProfile (W / 2) (extendZero r u.1 (radialCoord k i)) •
          freeFin r k i (g v (movedArg r k i W u) - u.1)) (bandSet k i W U O v) :=
      contDiff_fst.contDiffOn.add ((((contDiff_bandProfile _).comp
        (contDiff_ambientPoint _))).contDiffOn.smul ((freeFin r k i).contDiff.comp_contDiffOn
          (((hg v).comp harg.contDiffOn fun z hz => hz.2.2).sub contDiff_fst.contDiffOn)))
    exact ((h.contDiffAt (hopen.mem_nhds hv)).congr_of_eventuallyEq
      ((hopen.eventually_mem hv).mono fun z hz => bandMove_of_mem hdisj hz)).contDiffWithinAt

/-- **The moved map and its domain are symmetric.** -/
theorem bandMove_flip (hi : i < k) (hdisj : Pairwise (Function.onFun Disjoint U)) {c : Fin r}
    (hc : (c : ℕ) < k)
    {u : Ambient r n l}
    (hflip : ∀ v, ((flipFst c (movedArg r k i W u).1, (movedArg r k i W u).2) ∈ O v ↔
        movedArg r k i W u ∈ O v) ∧
      (movedArg r k i W u ∈ O v →
        freeFin r k i (g v (flipFst c (movedArg r k i W u).1, (movedArg r k i W u).2)) =
          flipFst c (freeFin r k i (g v (movedArg r k i W u))))) :
    (flipPoint c u ∈ moveDomain k i W U O ↔ u ∈ moveDomain k i W U O) ∧
      bandMove k i W U O g (flipPoint c u) = flipFst c (bandMove k i W U O g u) := by
  have habs : |extendZero r (flipPoint c u).1 (radialCoord k i)| =
      |extendZero r u.1 (radialCoord k i)| := by
    simp only [flipPoint, extendZero_flipFst]
    split_ifs
    · exact abs_neg _
    · rfl
  have hmem : ∀ v, flipPoint c u ∈ bandSet k i W U O v ↔ u ∈ bandSet k i W U O v := fun v => by
    simp only [bandSet, mem_ofPred_eq, habs, labelArg_flipPoint i hc,
      movedArg_flipPoint hi hc, (hflip v).1]
  have hprof : bandProfile (W / 2) (extendZero r (flipPoint c u).1 (radialCoord k i)) =
      bandProfile (W / 2) (extendZero r u.1 (radialCoord k i)) := by
    simp only [flipPoint, extendZero_flipFst]
    split_ifs
    · simp [bandProfile, neg_div]
    · rfl
  refine ⟨?_, ?_⟩
  · simp only [moveDomain, mem_union, mem_iUnion, mem_ofPred_eq, habs, hmem]
  by_cases h : ∃ v, u ∈ bandSet k i W U O v
  · obtain ⟨v, hv⟩ := h
    rw [bandMove_of_mem hdisj ((hmem v).2 hv), bandMove_of_mem hdisj hv, hprof,
      movedArg_flipPoint hi hc]
    simp only [flipPoint, map_add, map_smul, map_sub, (hflip v).2 hv.2.2, freeFin_flipFst]
  · rw [bandMove, bandMove, dif_neg h, dif_neg fun ⟨v, hv⟩ => h ⟨v, (hmem v).1 hv⟩]
    rfl

variable {X : SingularityShape n k} {p : X.toStructured.Tuple m K l}

/-- The parts of a stratum with different indices have no point in common. -/
theorem eq_index_of_fst_fst_eq {j : Fin (k + 1)} {β β' : Fin m} {z z' : X.toStructured.Graph j l}
    (hz : z ∈ p.strata j β) (hz' : z' ∈ p.strata j β') (he : z.1.1 = z'.1.1) : β = β' := by
  obtain ⟨r, σ, hdisj, hσ⟩ := p.2.1 j
  obtain ⟨-, -, F, -, -, hG⟩ := hσ β
  obtain ⟨-, -, F', -, -, hG'⟩ := hσ β'
  change z ∈ p.1.2.1 j β at hz
  change z' ∈ p.1.2.1 j β' at hz'
  rw [hG] at hz
  rw [hG'] at hz'
  obtain ⟨q, rfl⟩ := hz
  obtain ⟨q', rfl⟩ := hz'
  refine hdisj.eq (Set.not_disjoint_iff.2 ⟨q.1.1, q.2.1.1, ?_⟩)
  have h1 : q.1.1 = q'.1.1 := by
    refine Prod.ext (funext fun c => ?_) (congrArg Prod.snd he :)
    simpa [HigherBord.Total.toInf, extendZero] using congrFun (congrArg Prod.fst he) (c : ℕ)
  exact h1 ▸ q'.2.1.1

/-- **Disjoint open sets around the parts of the stratum with one index and one label.** -/
theorem exists_labelNhds {i : Fin k} (N : ℕ)
    (hzero : ∀ β, ∀ z ∈ p.strata i.succ β, ∀ c, N ≤ c → z.1.1.1 c = 0) :
    ∃ U : Fin m × (X.toStructured.bundle i.succ).Base → Set (Ambient N n l),
      (∀ v, IsOpen (U v)) ∧ Pairwise (Function.onFun Disjoint U) ∧
        ∀ β, ∀ z ∈ p.strata i.succ β, restrictPoint N z.1.1 ∈ U (β, z.2.proj) := by
  classical
  have := discreteTopology_label (X := X) i
  let S : Fin m → Set (Ambient N n l) := fun β =>
    (fun z => restrictPoint N z.1.1) '' p.strata i.succ β
  by_cases hne : Nonempty (Fin m × (X.toStructured.bundle i.succ).Base)
  swap
  · exact ⟨fun _ => ∅, fun _ => isOpen_empty, fun _ _ _ => disjoint_bot_left, fun β z _ =>
      absurd ⟨(β, z.2.proj)⟩ hne⟩
  have : Nonempty (X.toStructured.bundle i.succ).Base :=
    ⟨(Classical.arbitrary (Fin m × (X.toStructured.bundle i.succ).Base)).2⟩
  choose c hc hcz using fun β => exists_continuousOn_label (p := p) (i := i) (β := β)
  have hamb : ∀ β, ∀ z ∈ p.strata i.succ β, ambientPoint (restrictPoint N z.1.1) = z.1.1 :=
    fun β z hz => ambientPoint_restrictPoint (hzero β z hz)
  have huniq : ∀ β β', ∀ s ∈ S β, s ∈ S β' → β = β' := by
    rintro β β' _ ⟨z, hz, rfl⟩ ⟨z', hz', he⟩
    refine eq_index_of_fst_fst_eq hz hz' ?_
    rw [← hamb β z hz, ← hamb β' z' hz']
    exact congrArg _ he.symm
  have hpoint : Continuous (ambientPoint : Ambient N n l → TotalInf n l) := by
    refine (continuous_pi fun q => ?_).prodMk continuous_boxParam
    exact (contDiff_ambientPoint q).continuous
  have hclosed : ∀ β β', ∀ s ∈ S β, s ∈ closure (S β') → s ∈ S β' := by
    rintro β β' _ ⟨z, hz, rfl⟩ hcl
    have hmap : MapsTo (fun s => ((ambientPoint s, 0) : TotalInf n l × ((ℕ → ℝ) × (Fin n → ℝ))))
        (S β') (Prod.fst '' p.strata i.succ β') := by
      rintro _ ⟨z', hz', rfl⟩
      exact ⟨_, exists_zero_vector (p.2.1 i.succ) β' hz', by simp only [hamb β' z' hz']⟩
    obtain ⟨z', hz', he⟩ := mem_image_fst_of_mem_closure (p.2.1 i.succ) β'
      (map_mem_closure (hpoint.prodMk continuous_const) hcl hmap)
      (show (ambientPoint (restrictPoint N z.1.1)).2 ∈ _ by
        rw [hamb β z hz]; exact p.subset_box i.succ β hz)
    exact ⟨z', hz', by simp only [he, hamb β z hz]⟩
  let f : Ambient N n l → Fin m × (X.toStructured.bundle i.succ).Base := fun s =>
    if h : ∃ β, s ∈ S β then (h.choose, c h.choose (ambientPoint s)) else Classical.arbitrary _
  have hf : ∀ β, ∀ s ∈ S β, f s = (β, c β (ambientPoint s)) := fun β s hs => by
    have h : ∃ β, s ∈ S β := ⟨β, hs⟩
    simp only [f, dif_pos h, huniq _ β s h.choose_spec hs]
  have hcont : ContinuousOn f (⋃ β, S β) := by
    intro s hs
    obtain ⟨β, hβ⟩ := mem_iUnion.1 hs
    have hev : ∀ᶠ s' in 𝓝[⋃ β, S β] s, s' ∈ S β := by
      have hout : ∀ᶠ s' in 𝓝[⋃ β, S β] s, ∀ β', β' ≠ β → s' ∉ S β' := by
        refine eventually_all.2 fun β' => ?_
        by_cases hb : β' = β
        · exact Eventually.of_forall fun _ h => absurd hb h
        have hn : s ∉ closure (S β') := fun h => hb (huniq β' β s (hclosed β β' s hβ h) hβ)
        filter_upwards [nhdsWithin_le_nhds (isClosed_closure.isOpen_compl.mem_nhds hn)]
          with s' hs' _ h using hs' (subset_closure h)
      filter_upwards [hout, self_mem_nhdsWithin] with s' h1 h2
      obtain ⟨β', hb'⟩ := mem_iUnion.1 h2
      exact not_not.1 fun h => h1 β' (fun he => h (he ▸ hb')) hb'
    have hcβ : ContinuousWithinAt (fun s => (β, c β (ambientPoint s))) (S β) s := by
      refine continuousWithinAt_const.prodMk (((hc β).comp hpoint.continuousOn ?_) s hβ)
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨z, hz, (hamb β z hz).symm⟩
    refine ((hcβ.congr (fun s' hs' => hf β s' hs') (hf β s hβ)).mono_of_mem_nhdsWithin hev)
  obtain ⟨U, hU, hdisj, hmem⟩ := exists_isOpen_pairwise_disjoint_levels hcont
  refine ⟨U, hU, hdisj, fun β z hz => ?_⟩
  have hz' : restrictPoint N z.1.1 ∈ S β := ⟨z, hz, rfl⟩
  have := hmem _ (mem_iUnion.2 ⟨β, hz'⟩)
  rwa [hf β _ hz', hamb β z hz, hcz β z hz] at this

end CobordismSingularities.Extend
