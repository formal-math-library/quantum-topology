/-
Index two with one level: the three kinds of ends at east infinity.
-/
import Canon.Lemmas.BorderedFloer.EmbeddedCurve.Ends
import Canon.Lemmas.BorderedFloer.Strips.Assembly.OrbitSpace
import Canon.Lemmas.BorderedFloer.Strips.Compactness.BranchedData
import Canon.Lemmas.BorderedFloer.Strips.Compactness.LevelChords
import Canon.Lemmas.BorderedFloer.Strips.Compactness.OneLevel

/-!
# The ends at east infinity

Late curves of index two with one level of weight one lose either a height, two neighbouring sets
of chords colliding, or one branch value at a height, the set there splitting or being shuffled.
The translates tend to the level, a curve of index one with the chords so changed.

## Main results

* `BorderedFloer.Strips.LimitLevels.comp`: late curves along a subsequence.
* `BorderedFloer.Strips.LimitLevels.exists_collision`, `exists_weakMove`: the chords of the level.
* `BorderedFloer.Strips.LimitLevels.exists_eastEnd`: the end.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer FloerAnalysis
open BorderedFloer.Strips.East (eastPoint eastPoint_injective eastPoint_im)

noncomputable section

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {J : H.StructureFamily} {V : H.Surface → ℂ} {x y : H.Generator} {n : H.Surface → ℤ}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {G : Type*} [MetricSpace G]
  {e : SymmetricProductSpace H.Surface H.genus → G}
  {w : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {U : Set H.Surface}

namespace LimitLevels

/-- Late curves along a subsequence. -/
def comp (D : LimitLevels H J V x y n ρs e w) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    LimitLevels H J V x y n ρs e fun j => w (φ j) :=
  { D with
    X := fun j => D.X (φ j), topology := fun j => D.topology (φ j)
    charts := fun j => D.charts (φ j)
    Pm := fun j => D.Pm (φ j), Pp := fun j => D.Pp (φ j), E := fun j => D.E (φ j)
    u := fun j => D.u (φ j), v := fun j => D.v (φ j)
    isCurve := fun j => D.isCurve (φ j), isDomain := fun j => D.isDomain (φ j)
    isTautological := fun j => D.isTautological (φ j)
    t := fun j => D.t (φ j), strictMono := fun j => D.strictMono (φ j)
    cover := fun j => D.cover (φ j), mem_iff := fun j => D.mem_iff (φ j)
    c := fun j => D.c (φ j), system := D.system.comp hφ
    tendsto_height := fun l => (D.tendsto_height l).comp hφ.tendsto_atTop
    free := fun j => D.free (φ j), free_subset := fun j => D.free_subset (φ j)
    eventually_ramification_eq := hφ.tendsto_atTop.eventually D.eventually_ramification_eq
    exists_half_disc := fun l =>
      (D.exists_half_disc l).imp fun _ hR => ⟨hR.1, hφ.tendsto_atTop.eventually hR.2⟩ }

/-- **Collision.**  With one level, no excess and one height lost, the level carries the join of
two neighbouring sets, in which no chord is lost, and the other sets. -/
theorem exists_collision (D : LimitLevels H J V x y n ρs e w) (hU : IsOpen U)
    (hpU : H.puncture ∈ U)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver U) (hm : D.m = 1)
    (i : Fin D.m) (hex : D.excess = 0) (hlen : (D.ρl i).length + 1 = ρs.length) :
    ∃ (l : ℕ) (hl : l + 1 < ρs.length),
      D.ρl i = ρs.take l ++ joinChordSets ρs[l] ρs[l + 1] :: ρs.drop (l + 2) ∧
      (joinChordSets ρs[l] ρs[l + 1]).card + (composablePairs ρs[l] ρs[l + 1]).card =
        ρs[l].card + ρs[l + 1].card := by
  classical
  have hall : ∀ j : Fin D.m, j = i := fun j => Fin.ext (by omega)
  have hmono : Monotone D.τ := fun a b hab => D.τ_le a b hab ((hall _).trans (hall _).symm)
  have himg : (Finset.univ.image D.τ).card + 1 = ρs.length := by
    refine Eq.trans (congrArg (· + 1) ?_) hlen
    have h := D.sum_length
    rw [Fintype.sum_eq_single i fun j hj => absurd (hall j) hj] at h
    rw [h, ← Finset.card_image_of_injective (Finset.univ.image D.τ) (Prod.mk_right_injective i),
      Finset.image_image]
    exact congrArg Finset.card (Finset.image_congr fun l _ => by simp [hall (D.blk l)])
  -- one neighbouring pair
  obtain ⟨a, b, hab, he⟩ : ∃ a b : Fin ρs.length, a < b ∧ D.τ a = D.τ b := by
    by_contra hcon
    simp only [not_exists, not_and] at hcon
    have hinj : Function.Injective D.τ := fun a b hab => by
      rcases lt_trichotomy a b with h | h | h
      exacts [absurd hab (hcon a b h), h, absurd hab.symm (hcon b a h)]
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at himg
    omega
  set a' : Fin ρs.length := ⟨a + 1, by omega⟩
  have ha' : D.τ a' = D.τ a := le_antisymm
    ((hmono (show a' ≤ b from Fin.le_def.2 (by simp [a']; omega))).trans he.ge)
    (hmono (Fin.le_def.2 (by simp [a'])))
  have huniq : ∀ c d : Fin ρs.length, c < d → D.τ c = D.τ d → c = a ∧ d = a' := by
    have hinj : InjOn D.τ ↑(Finset.univ.erase a') := by
      refine Finset.card_image_iff.1 ?_
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        show (Finset.univ.erase a').image D.τ = Finset.univ.image D.τ from ?_]
      · omega
      refine (Finset.image_subset_image (Finset.erase_subset _ _)).antisymm fun s hs => ?_
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hs
      by_cases hc : c = a'
      · exact Finset.mem_image.2 ⟨a, by simp [a', Fin.ext_iff], by rw [hc, ha']⟩
      · exact Finset.mem_image.2 ⟨c, by simp [hc], rfl⟩
    have hne : a ≠ a' := fun e => by simp [a', Fin.ext_iff] at e
    intro c d hcd hτ
    by_cases hd : d = a'
    · subst hd
      exact ⟨hinj (by simp [hcd.ne]) (by simp [hne]) (hτ.trans ha'), rfl⟩
    · by_cases hc : c = a'
      · subst hc
        have : d = a := hinj (by simp [hd]) (by simp [hne]) (hτ.symm.trans ha')
        subst this
        simp [a', Fin.lt_def] at hcd
      · exact absurd (hinj (by simp [hc]) (by simp [hd]) hτ) hcd.ne
  -- the chords of the level
  obtain ⟨l, hl⟩ := a
  have hl1 : l + 1 < ρs.length := a'.2
  have hjoin := D.join_of_full hU hpU hJ (l := ⟨l, hl⟩) (l' := a') (by simp [a', Fin.lt_def])
    ((hall _).trans (hall _).symm) ha' (fun c _ hc => by
      rcases lt_trichotomy c ⟨l, hl⟩ with h | h | h
      · exact absurd (huniq _ _ h hc).1 h.ne
      · exact .inl h
      · exact .inr (huniq _ _ h hc.symm).2) (D.exists_full hex _)
  have hone : ∀ c : Fin ρs.length, c ≠ ⟨l, hl⟩ → c ≠ a' → ∀ d, d ∈ ρs[(c : ℕ)] ↔
      ∃ q ∈ D.El i, D.vl i q = 1 + D.τ c * Complex.I ∧ H.HasChord (D.ul i) q d :=
    fun c h1 h2 d => by
      have := D.mem_iff_of_full hU hpU hJ (l := c) (fun c' _ hc' => by
        rcases lt_trichotomy c' c with h | h | h
        · exact absurd (huniq _ _ h hc').2 h2
        · exact h
        · exact absurd (huniq _ _ h hc'.symm).1 h1) (D.exists_full hex _) d
      rwa [hall (D.blk c)] at this
  refine ⟨l, hl1, ?_, hjoin.2⟩
  have hlen' : (ρs.take l ++ joinChordSets ρs[l] ρs[l + 1] :: ρs.drop (l + 2)).length =
      ρs.length - 1 := by simp; omega
  let σ : Fin (ρs.take l ++ joinChordSets ρs[l] ρs[l + 1] :: ρs.drop (l + 2)).length →
      Fin ρs.length := fun j => ⟨if (j : ℕ) ≤ l then j else j + 1, by split_ifs <;> omega⟩
  have hσ : StrictMono σ := fun j j' hjj => by
    simp only [σ, Fin.lt_def] at hjj ⊢
    split_ifs <;> omega
  have hσa : ∀ j, σ j ≠ a' := fun j e => by
    simp only [σ, a', Fin.ext_iff] at e
    split_ifs at e <;> omega
  refine D.chordList_eq i (t := D.τ ∘ σ) (fun j j' hjj => (hmono (hσ hjj).le).lt_of_ne fun e =>
    hσa j' (huniq _ _ (hσ hjj) e).2) (fun s => ⟨?_, ?_⟩) fun j d => ?_
  · rintro ⟨j, rfl⟩
    exact ⟨σ j, hall _, rfl⟩
  · rintro ⟨c, -, rfl⟩
    rcases lt_or_ge (c : ℕ) (l + 1) with hc | hc
    · exact ⟨⟨c, by omega⟩, congrArg D.τ (Fin.ext (by simp [σ]; omega))⟩
    · rcases hc.eq_or_lt with hc | hc
      · refine ⟨⟨l, by omega⟩, ?_⟩
        exact ((congrArg D.τ (Fin.ext (by simp [σ]) : σ _ = ⟨l, hl⟩)).trans ha'.symm).trans
          (congrArg D.τ (Fin.ext hc))
      · refine ⟨⟨c - 1, by omega⟩, congrArg D.τ (Fin.ext ?_)⟩
        simp only [σ]
        split_ifs <;> omega
  · rcases lt_trichotomy (j : ℕ) l with hj | hj | hj
    · have hs : (σ j : ℕ) = j := by simp [σ]; omega
      rw [List.getElem_append_left (by simp; omega), List.getElem_take,
        show ρs[(j : ℕ)] = ρs[(σ j : ℕ)] by simp [hs]]
      exact hone _ (fun e => by rw [Fin.ext_iff, hs] at e; simp at e; omega) (hσa j) d
    · have hs : σ j = ⟨l, hl⟩ := Fin.ext (by simp only [σ]; rw [if_pos hj.le]; exact hj)
      have h := hjoin.1 d
      rw [hall (D.blk _)] at h
      simpa [List.getElem_append, hj, hs, a', Nat.min_eq_left hl.le] using h
    · obtain ⟨p, hp⟩ : ∃ p, (j : ℕ) = l + 1 + p := ⟨_, (Nat.add_sub_of_le hj).symm⟩
      have hs : (σ j : ℕ) = l + 2 + p := by simp only [σ]; split_ifs <;> omega
      have h := hone (σ j) (fun e => by rw [Fin.ext_iff, hs] at e; simp at e; omega) (hσa j) d
      simpa [List.getElem_append, List.getElem_cons, hp, hs, show l + 1 + p - l = p + 1 by omega,
        show ¬l + 1 + p < l by omega, Nat.min_eq_left hl.le, Nat.add_assoc] using h

/-- **One branch value at a height.**  With one level, excess one and no height lost, the level
carries the sets of chords, but one of them split or shuffled, unless it carries them unchanged. -/
theorem exists_weakMove (D : LimitLevels H J V x y n ρs e w) (hU : IsOpen U)
    (hpU : H.puncture ∈ U)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver U) (hm : D.m = 1)
    (i : Fin D.m) (hex : D.excess = 1) (hlen : (D.ρl i).length = ρs.length)
    (hne : D.ρl i ≠ ρs) :
    ∃ (l : Fin ρs.length) (D₀ : Finset (Fin (4 * k) × Fin (4 * k))),
      (IsWeakSplitting ρs[(l : ℕ)] D₀ ∨ IsWeakShuffle ρs[(l : ℕ)] D₀) ∧
        D.ρl i = ρs.set l D₀ := by
  classical
  have hall : ∀ j : Fin D.m, j = i := fun j => Fin.ext (by omega)
  have hsum : ∑ j, (D.ρl j).length = ρs.length := by
    rw [Fintype.sum_eq_single i fun j hj => absurd (hall j) hj, hlen]
  have hinj : ∀ a b, D.τ a = D.τ b → a = b := fun a b hab =>
    D.eq_of_length_eq hsum ((hall _).trans (hall _).symm) hab
  have hmono : StrictMono D.τ := Monotone.strictMono_of_injective
    (fun a b hab => D.τ_le a b hab ((hall _).trans (hall _).symm)) fun a b => hinj a b
  have hrange : ∀ s, (∃ l, D.τ l = s) ↔ ∃ l, D.blk l = i ∧ D.τ l = s := fun s =>
    exists_congr fun l => (and_iff_right (hall _)).symm
  -- one height is approached
  obtain ⟨l₀, hl₀⟩ : ∃ l₀, ∀ R > 0, ∃ᶠ j in atTop, ∃ ζ : ℂ, ‖ζ‖ < R ∧ 0 < ζ.im ∧
      {q | q ∉ D.Pm j ∪ D.Pp j ∧ D.v j q = eastPoint (D.τ l₀ + D.c j (D.blk l₀)) ζ}.ncard ≠
        H.genus := by
    by_contra hcon
    simp only [not_exists, not_forall, not_frequently, not_and, not_not, exists_prop] at hcon
    refine hne (D.chordList_eq i hmono hrange fun l d => ?_)
    have := D.mem_iff_of_full hU hpU hJ (l := l) (fun l' _ h => hinj _ _ h) (hcon l) d
    rwa [hall (D.blk l)] at this
  obtain ⟨φ, hφ, hP⟩ := extraction_forall_of_frequently fun p : ℕ => hl₀ _
    (Nat.one_div_pos_of_nat (α := ℝ) (n := p))
  choose b hbR hbi hbne using hP
  have hb : Tendsto b atTop (𝓝 0) :=
    squeeze_zero_norm (fun p => (hbR p).le) tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨R₀, hR₀, hdisc⟩ := D.exists_half_disc l₀
  have hone : ∀ᶠ j in atTop,
      {q | q ∉ D.Pm (φ j) ∪ D.Pp (φ j) ∧
        D.v (φ j) q = eastPoint (D.τ l₀ + D.c (φ j) (D.blk l₀)) (b j)}.ncard + 1 = H.genus ∧
      ∀ a ∈ D.free (φ j), a ≠ eastPoint (D.τ l₀ + D.c (φ j) (D.blk l₀)) (b j) →
        {q | q ∉ D.Pm (φ j) ∪ D.Pp (φ j) ∧ D.v (φ j) q = a}.ncard = H.genus := by
    filter_upwards [hφ.tendsto_atTop.eventually (hdisc.and D.eventually_ramification_eq),
      (tendsto_zero_iff_norm_tendsto_zero.1 hb).eventually (gt_mem_nhds hR₀)] with j hj hbj
    obtain ⟨z₀, hz₀, hcard, hrest⟩ :=
      (isSimpleCurve_of_isCurve (D.isCurve (φ j))).exists_of_ramification_eq_one
        (fun a ha => Ioo_subset_Icc_self (D.free_subset _ ha)) (hj.2.trans hex)
    obtain rfl : eastPoint (D.τ l₀ + D.c (φ j) (D.blk l₀)) (b j) = z₀ :=
      by_contra fun hc => hbne j (hrest _ (hj.1 _ hbj (hbi j)) hc)
    exact ⟨hcard, hrest⟩
  -- the other heights keep their chords
  have hother : ∀ l, l ≠ l₀ → ∀ d, d ∈ ρs[(l : ℕ)] ↔
      ∃ q ∈ D.El i, D.vl i q = 1 + D.τ l * Complex.I ∧ H.HasChord (D.ul i) q d := fun l hl d => by
    obtain ⟨R₁, hR₁, hdisc₁⟩ := D.exists_half_disc l
    have hd : 0 < |D.τ l - D.τ l₀| / 2 :=
      half_pos (abs_pos.2 (sub_ne_zero.2 fun h => hl (hinj _ _ h)))
    have := (D.comp hφ).mem_iff_of_full hU hpU hJ (l := l) (fun l' _ h => hinj _ _ h)
      ⟨min R₁ (|D.τ l - D.τ l₀| / 2), lt_min hR₁ hd, by
        filter_upwards [hφ.tendsto_atTop.eventually hdisc₁, hone,
          (tendsto_zero_iff_norm_tendsto_zero.1 hb).eventually (gt_mem_nhds hd)]
          with j hj h1 hbj ζ hζ hζi
        refine h1.2 _ (hj ζ (hζ.trans_le (min_le_left _ _)) hζi) fun e => ?_
        have e' := congrArg Complex.im e
        simp only [eastPoint_im] at e'
        change D.τ l + D.c (φ j) (D.blk l) + ζ.re = _ at e'
        rw [show D.blk l = D.blk l₀ from (hall _).trans (hall _).symm] at e'
        have h2 := hζ.trans_le (min_le_right _ _)
        have h3 : |(b j).re - ζ.re| < |D.τ l - D.τ l₀| := by
          linarith [abs_sub (b j).re ζ.re, Complex.abs_re_le_norm ζ, Complex.abs_re_le_norm (b j)]
        rw [show (b j).re - ζ.re = D.τ l - D.τ l₀ by linarith] at h3
        exact lt_irrefl _ h3⟩ d
    rw [show (D.comp hφ).blk l = D.blk l from rfl, hall (D.blk l)] at this
    exact this
  -- the chords at the height approached
  set D₀ := Finset.univ.filter fun d => ∃ q ∈ D.El (D.blk l₀),
    D.vl (D.blk l₀) q = 1 + D.τ l₀ * Complex.I ∧ H.HasChord (D.ul (D.blk l₀)) q d with hD₀
  have hlist : D.ρl i = ρs.set l₀ D₀ := by
    refine D.chordList_eq i (t := fun j => D.τ (j.cast (by simp)))
      (fun a a' ha => hmono ((Fin.cast_lt_cast _).2 ha)) (fun s => ?_) fun j d => ?_
    · rw [← hrange]
      exact ⟨fun ⟨j, hj⟩ => ⟨_, hj⟩, fun ⟨l, hl⟩ => ⟨l.cast (by simp), by simpa using hl⟩⟩
    · rw [List.getElem_set]
      split_ifs with hj
      · rw [show j.cast (by simp) = l₀ from Fin.ext hj.symm, hD₀, Finset.mem_filter,
          hall (D.blk l₀)]
        simp
      · exact hother (j.cast (by simp)) (fun e => hj (congrArg Fin.val e).symm) d
  obtain ⟨R', hR', hnear⟩ :=
    exists_near_height D.system.chain.gap D.tendsto_height (D.blk l₀) (D.τ l₀)
  rcases eq_or_weakMove_of_branched ((D.comp hφ).system.limit (D.blk l₀)) hJ hU hpU
      (fun j => isSimpleCurve_of_isCurve (D.isCurve (φ j))) (fun j => D.isTautological (φ j))
      (fun j => D.cover (φ j)) (fun j => D.mem_iff (φ j)) (D.isSimpleCurve _)
      (D.isTautological_level _) (D.stripForm_eq _) (lt_min hR₀ hR') hb
      (by
        filter_upwards [hone, hφ.tendsto_atTop.eventually hdisc] with j h1 hj
        exact ⟨hbi j, h1.1, fun ζ hζ hζi hne => h1.2 _ (hj ζ (hζ.trans_le (min_le_left _ _)) hζi)
          fun e => hne (eastPoint_injective _ e)⟩)
      ((D.tendsto_height l₀).comp hφ.tendsto_atTop)
      (by
        filter_upwards [hφ.tendsto_atTop.eventually hnear] with j hj l' hl'
        exact hinj _ _ (hj l' (hl'.trans_le (min_le_right _ _))).2)
      (D₀ := D₀) (fun d => by simp [hD₀]) with h | h
  · exact absurd (by rw [hlist, h, List.set_getElem_self]) hne
  · exact ⟨l₀, D₀, h, hlist⟩

/-- **The end at east infinity.**  Late curves of index two with one level of weight one tend to
an end at east infinity. -/
theorem exists_eastEnd (D : LimitLevels H J V x y n ρs e w) (hU : IsOpen U)
    (hpU : H.puncture ∈ U)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver U)
    (he : Continuous e) (he' : Function.Injective e) (hi : H.embeddedIndex x y n ρs = 2)
    (hm : D.m = 1) (hd : ∀ i, D.δ i = 0)
    (hw : ∀ i, levelWeight H V (D.z i.castSucc) (D.z i.succ) (D.nl i) (D.ρl i) (D.Pml i)
      (D.Ppl i) (D.vl i) = 1)
    (hcase : ((∑ i, (D.ρl i).length) + 1 = ρs.length ∧ D.excess = 0) ∨
      ((∑ i, (D.ρl i).length) = ρs.length ∧ D.excess = 1)) :
    ∃ (ρ : List (Finset (Fin (4 * k) × Fin (4 * k)))) (v : tautMaps H J x y n ρ) (φ : ℕ → ℕ)
      (τ : ℕ → ℝ), StrictMono φ ∧
      Tendsto (fun j => translate (τ j) (w (φ j))) atTop (𝓝 v.1) ∧
      ((∃ l τ', ρ = ρs.set l τ' ∧
          ((l, τ', H.translates (graph H v.1)) ∈ H.imageJoinEnds J x y n ρs ∨
            (l, τ', H.translates (graph H v.1)) ∈ H.imageShuffleEnds J x y n ρs)) ∨
        ∃ (l : ℕ) (hl : l + 1 < ρs.length),
          ρ = ρs.take l ++ joinChordSets ρs[l] ρs[l + 1] :: ρs.drop (l + 2) ∧
          (l, H.translates (graph H v.1)) ∈ H.imageCollisionEnds J x y n ρs) := by
  obtain ⟨i, hall, hv, hindex, htend⟩ := D.exists_tendsto_of_one_level hm he he' hd
  rw [hw i] at hindex
  rw [Fintype.sum_eq_single i fun j hj => absurd (hall j) hj] at hcase
  refine ⟨D.ρl i, ⟨D.wl i, hv⟩, id, fun j => D.c j i, strictMono_id, htend, ?_⟩
  have hO : H.translates (graph H (D.wl i)) ∈ H.imageModuliSpace J x y n (D.ρl i) :=
    ⟨_, graph_mem_curves hv, rfl⟩
  rcases hcase with ⟨hlen, hex⟩ | ⟨hlen, hex⟩
  · obtain ⟨l, hl, hρ, hcard⟩ := D.exists_collision hU hpU hJ hm i hex hlen
    refine .inr ⟨l, hl, hρ, hl, hcard, ?_, ?_⟩
    · rw [← hρ]; exact hindex
    · rw [← hρ]; exact hO
  · obtain ⟨l, D₀, hmove, hρ⟩ := D.exists_weakMove hU hpU hJ hm i hex hlen fun e => by
      rw [e, hi] at hindex
      norm_num at hindex
    rw [hρ] at hindex hO
    exact .inl ⟨l, D₀, hρ, hmove.imp (fun h => ⟨l.2, h, hindex, hO⟩)
      fun h => ⟨l.2, h, hindex, hO⟩⟩

end LimitLevels

end BorderedFloer.Strips

end
