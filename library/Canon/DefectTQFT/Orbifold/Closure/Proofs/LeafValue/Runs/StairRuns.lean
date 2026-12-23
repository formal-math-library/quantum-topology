/-
The runs of moved stairs.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Runs.RunSlab
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Runs.StairSteps

/-!
# The runs

Outside the middle a diagram in which the runs of stairs are read is seen from the front: the
double points of a run are in windows in its crossings, and the steps of each run make it a run
of a layer below or above the block.

## Main results

* `FurtherProofs.Orbifold.StairPicture.IsRunMove.exists_runSlab`: a slab with its windows.
* `FurtherProofs.Orbifold.StairPicture.IsRunMove.exists_runBelow`, `exists_runAbove`: the runs.
-/

open CategoryTheory MonoidalCategory Set Filter Topology RibbonGraphB RibbonGraphB.Diagram
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum FieldTheoryResults.Orbifold
open scoped ContDiff

universe w v u

noncomputable section

namespace FurtherProofs.Orbifold.StairPicture

variable {C : Type u} [Category.{v} C] {g : ℕ}

/-- A triangle has its coupon in the layer on its side. -/
theorem layerOf_eq_iff (x : RegionIndex g) (i : Fin 2) :
    layerOf x = i ↔ regionAbove x = decide (i = 1) := by
  cases hx : regionAbove x <;> fin_cases i <;> simp [layerOf, hx]

/-- A time of the slab of a run is in a band or beyond the last level. -/
theorem exists_band_of_lt {F : Figure C} {T : C} {sl : Fin g → C}
    {coupon : RegionIndex g → Bool → Arrow C} (P : StairPicture F T sl coupon) (h : Bool)
    (i : Fin 2) {z : ℝ} (h₀ : outward h * P.step h i 0 ≤ outward h * z)
    (h₁ : outward h * z < outward h * P.step h i (regionOrder g).length) :
    ∃ m : Fin (regionOrder g).length, z ∈ P.bandTimes h i m := by
  suffices key : ∀ n ≤ (regionOrder g).length, outward h * z < outward h * P.step h i n →
      ∃ m : Fin (regionOrder g).length, z ∈ P.bandTimes h i m from key _ le_rfl h₁
  intro n hn
  induction n with
  | zero => exact fun h₂ => absurd h₀ h₂.not_ge
  | succ n ih =>
    intro h₂
    by_cases h₃ : outward h * z < outward h * P.step h i n
    · exact ih (by omega) h₃
    · exact ⟨⟨n, hn⟩, (P.bandTimes_eq h i hn).2 ⟨not_lt.1 h₃, h₂.le⟩⟩

variable [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] {A B : Boundary C}
  {D E : Diagram A B} {G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

section Slab

variable {T : C} {sl : Fin g → C} {coupon : RegionIndex g → Bool → Arrow C}
  {P : StairPicture D.figure T sl coupon}

/-- **The slab of a run is seen from the front**, with windows inside its crossings. -/
theorem IsRunMove.exists_runSlab (hM : P.IsRunMove E G) (hn : P.IsNested) (hA : A.IsCentred)
    (hB : B.IsCentred)
    (hann : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 ∈ P.outerTimes →
      D.graph.annular r = false)
    (hsteep : ∀ h i, ∀ n ≤ (regionOrder g).length, IsSteepLevel D (P.step h i n))
    (h : Bool) (i : Fin 2) :
    ∃ W : Finset (ℝ × ℝ),
      IsFrontSlab E (bif h then P.step h i 0 else P.runEnd h i)
        (bif h then P.runEnd h i else P.step h i 0) W ∧
      (∀ n ≤ (regionOrder g).length, ∀ w ∈ W, P.step h i n ∉ Icc w.1 w.2) ∧
      (∀ z, outward h * P.step h i (regionOrder g).length ≤ outward h * z →
        ∀ w ∈ W, z ∉ Icc w.1 w.2) ∧
      ∀ (m : Fin (regionOrder g).length) x, (regionOrder g)[m] = .inl x → layerOf x = i →
        ∀ z ∈ P.bandTimes h i m, ∀ w ∈ W, z ∉ Icc w.1 w.2 := by
  classical
  let own := fun m : Fin (regionOrder g).length =>
    ∃ x, (regionOrder g)[m] = .inl x ∧ layerOf x = i
  have hcross : ∀ m, ¬ own m → ∀ x, (regionOrder g)[m] = .inl x → layerOf x ≠ i :=
    fun m hm x hx he => hm ⟨x, hx, he⟩
  choose w hw using fun m : {m // ¬ own m} =>
    (hM.exists_crossingStep hn hann hsteep h i m.1 (hcross m.1 m.2)).2
  have hwin : ∀ (m : {m // ¬ own m}) (z : ℝ), z ∈ Icc (w m).1 (w m).2 →
      outward h * P.step h i m.1 < outward h * z ∧
        outward h * z < outward h * P.step h i (m.1 + 1) := fun m z hz => by
    obtain ⟨h₁, -, h₂, -⟩ := hw m
    cases h <;> simp [outward] at h₁ h₂ ⊢ <;> constructor <;> linarith [hz.1, hz.2]
  have hlevel : ∀ n ≤ (regionOrder g).length, ∀ (m : {m // ¬ own m}),
      P.step h i n ∉ Icc (w m).1 (w m).2 := fun n hn m hz => by
    obtain ⟨h₁, h₂⟩ := hwin m _ hz
    rcases le_or_gt n m.1 with hle | hgt
    · exact h₁.not_ge (P.step_mono h i hle m.1.2.le)
    · exact h₂.not_ge (P.step_mono h i (Nat.succ_le_of_lt hgt) hn)
  obtain ⟨p, q, hp, hq, h0, hpq, h1, hout, htimes⟩ := P.turn_slab h i
  obtain ⟨-, hdturn, hcturn⟩ := hM.turnStep hn hA hB hann hsteep h i hp hq
  have hbeyond : ∀ z, outward h * P.step h i (regionOrder g).length ≤ outward h * z →
      ∀ m : {m // ¬ own m}, z ∉ Icc (w m).1 (w m).2 := fun z hz m hzw =>
    ((hwin m z hzw).2.trans_le
      ((P.step_mono h i (Nat.succ_le_of_lt m.1.2) le_rfl).trans hz)).false
  refine ⟨Finset.univ.image w, ?_, fun n hn w' hw' => ?_, fun z hz w' hw' => ?_,
    fun m x hx hxi z hz w' hw' hzw => ?_⟩
  rotate_left
  · obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hw'
    exact hlevel n hn m
  · obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hw'
    exact hbeyond z hz m
  · obtain ⟨m', -, rfl⟩ := Finset.mem_image.1 hw'
    obtain ⟨h₁, h₂⟩ := hwin m' z hzw
    obtain ⟨e₁, e₂⟩ := (P.bandTimes_eq h i m.2).1 hz
    rcases lt_trichotomy m m'.1 with hlt | heq | hgt
    · exact h₁.not_ge (e₂.trans (P.step_mono h i (Nat.succ_le_of_lt hlt) m'.1.2.le))
    · exact m'.2 (heq ▸ ⟨x, hx, hxi⟩)
    · exact h₂.not_ge ((P.step_mono h i (Nat.succ_le_of_lt hgt) m.2.le).trans e₁)
  have hloc : ∀ z ∈ Icc (bif h then P.step h i 0 else P.runEnd h i)
      (bif h then P.runEnd h i else P.step h i 0),
      (∃ m : Fin (regionOrder g).length, z ∈ P.bandTimes h i m) ∨ z ∈ Icc p q := fun z hz => by
    by_cases hb : outward h * z < outward h * P.step h i (regionOrder g).length
    · refine Or.inl (P.exists_band_of_lt h i ?_ hb)
      cases h <;> simp [outward] at hz ⊢ <;> linarith [hz.1, hz.2]
    · refine Or.inr ?_
      rw [hp, hq]
      cases h <;> simp [outward] at hz hb ⊢ <;> constructor <;> linarith [hz.1, hz.2]
  have hout' : ∀ z ∈ Icc (bif h then P.step h i 0 else P.runEnd h i)
      (bif h then P.runEnd h i else P.step h i 0), z ∈ P.outerTimes := fun z hz => by
    rcases hloc z hz with ⟨m, hm⟩ | hz'
    exacts [(P.bandTimes_subset h i m.2 hm).1, hout hz']
  have hab : 0 ≤ (bif h then P.step h i 0 else P.runEnd h i) ∧
      (bif h then P.runEnd h i else P.step h i 0) ≤ 1 := by
    obtain ⟨a₀, a₁⟩ := P.level_mem_Ioo h i
    cases h <;> simp [hp, hq] at h0 h1 ⊢ <;> constructor <;> linarith
  refine isFrontSlab_of_shown hA hB hab.1 hab.2
    (fun r s hs hz => hM.annular_eq_false hann hs (hout' _ hz)) (fun c hc => ?_)
    (fun r s hs hz => ?_) (fun r c s hs x hx hz e => ?_) fun r r' s hs s' hs' hz e hne => ?_
  · obtain ⟨x, hx, hz⟩ := hc
    rcases hloc _ hz with ⟨m, hm⟩ | hz'
    · obtain ⟨w', hw', -, hwq⟩ := hM.exists_square c
      obtain ⟨y, hy, hyi⟩ := P.band_coupon h i m hw' (a := ⟨x, hx⟩)
        (by rw [(hwq ⟨x, hx⟩).2]; exact hm)
      subst hyi
      obtain ⟨-, -, -, -, -, -, hup, -⟩ := hM.exists_couponStep hn hann hsteep h y m hy
      exact hup c x hx hm
    · exact absurd hz' (hcturn c x hx)
  · obtain ⟨y, hy, e, ey⟩ := hM.exists_point hs
    have hcov : y.1.2.2 ∈ Ioc 0 (P.cut 1) ∪ Ico (P.cut 2) 1 := by
      rw [ey]
      exact (hout' _ hz.1).imp (fun h' => ⟨hz.2.1, h'.2⟩) fun h' => ⟨h'.1, hz.2.2⟩
    rcases P.covered y hy hcov with ⟨s', h', hs', e'⟩ | ⟨j, right, hj, e'⟩ |
      ⟨h', i', n, hn', hnt, e'⟩ | ⟨h', x, k, t, ht, e'⟩ | ⟨h', i', t, ht, e'⟩
    · exact ⟨_, _, _, _, _, hs', hM.shows (P.thread_shows s' h').1, e.trans (congrArg G e')⟩
    · exact ⟨_, _, _, _, _, hj, hM.shows (P.side_shows j right).1, e.trans (congrArg G e')⟩
    · exact ⟨_, _, _, _, _, hnt, hM.shows (P.runner_shows h' i' n hn').1,
        e.trans (congrArg G e')⟩
    · exact ⟨_, _, _, _, _, ht, hM.shows (P.corner_shows h' x k), e.trans (congrArg G e'.symm)⟩
    · exact ⟨_, _, _, _, _, ht, hM.shows (P.apex_shows h' i'), e.trans (congrArg G e'.symm)⟩
  · have hzx : (E.plaque c x).2.2 = (E.strand r s).2.2 := (congrArg Prod.snd e).symm
    rcases hloc _ hz with ⟨m, hm⟩ | hz'
    · obtain ⟨w', hw', -, hwq⟩ := hM.exists_square c
      obtain ⟨y, hy, hyi⟩ := P.band_coupon h i m hw' (a := ⟨x, hx⟩)
        (by rw [(hwq ⟨x, hx⟩).2, hzx]; exact hm)
      subst hyi
      obtain ⟨-, -, -, -, -, -, -, havoid⟩ := hM.exists_couponStep hn hann hsteep h y m hy
      exact havoid r c s hs x hx hm e
    · exact absurd (hzx ▸ hz') (hcturn c x hx)
  · rcases hloc _ hz with ⟨m, hm⟩ | hz'
    · by_cases ho : own m
      · obtain ⟨x, hx, rfl⟩ := ho
        obtain ⟨-, -, -, -, -, hd, -⟩ := hM.exists_couponStep hn hann hsteep h x m hx
        exact absurd (hd r r' s hs s' hs' e hm) hne
      · exact ⟨w ⟨m, ho⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _),
          (hw ⟨m, ho⟩).2.2.2 r r' s hs s' hs' e hne hm⟩
    · exact absurd (hdturn r r' s hs s' hs' e hz') hne

end Slab

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {d : SpecialOrbifoldDatum k θ} {sl : Fin g → C}
  {P : StairPicture D.figure d.T sl fun x c =>
    Arrow.mk (datumCoupon d (layerPositive x c) (layerExponent x c))}

/-- **The run of a layer below the block.** -/
theorem IsRunMove.exists_runBelow (hM : P.IsRunMove E G) (hn : P.IsNested) (hA : A.IsCentred)
    (hB : B.IsCentred)
    (hann : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 ∈ P.outerTimes →
      D.graph.annular r = false)
    (hsteep : ∀ h i, ∀ n ≤ (regionOrder g).length, IsSteepLevel D (P.step h i n)) (i : Fin 2) :
    ∃ W, IsRunBelow d sl E i (P.runEnd false i) (P.step false i 0) W (P.step false i)
      (runWord d.T i false) (runWord d.T i true) := by
  obtain ⟨W, hslab, hclear, hturn, hband⟩ := hM.exists_runSlab hn hA hB hann hsteep false i
  obtain ⟨p, q, hp, hq, -, hpq, -, -, -⟩ := P.turn_slab false i
  simp only [cond_false] at hp hq hslab
  refine ⟨W, hslab, rfl, hq ▸ hp ▸ hpq, fun n hn' => ?_, fun n _ hn' w hw => hclear n hn' w hw,
    ?_, fun n hn' t ht hti => ?_, fun n hn' hno => ?_⟩
  · simpa [outward] using P.step_lt false i n hn'
  · have h := (hM.turnStep hn hA hB hann hsteep false i rfl rfl).1 W fun z hz w hw => by
      refine hturn z ?_ w hw
      simpa [outward] using hz.2
    simpa only [Bool.false_eq_true, if_false, cond_false] using h
  · obtain rfl := (layerOf_eq_iff t i).2 hti
    obtain ⟨S, hS₁, hS₂, hS₃, hS₄, -⟩ :=
      hM.exists_couponStep hn hann hsteep false t ⟨n, hn'⟩ ht
    refine ⟨S, fun z hz w hw => hband ⟨n, hn'⟩ t ht rfl z ?_ w hw, hS₁, hS₂, hS₃, hS₄.symm⟩
    rw [bandTimes, (P.band_ends false (layerOf t) hn').1, (P.band_ends false (layerOf t) hn').2]
    exact hz
  · exact (hM.exists_crossingStep hn hann hsteep false i ⟨n, hn'⟩ fun x hx hxi =>
      hno ⟨x, hx, (layerOf_eq_iff x i).1 hxi⟩).1

/-- **The run of a layer above the block.** -/
theorem IsRunMove.exists_runAbove (hM : P.IsRunMove E G) (hn : P.IsNested) (hA : A.IsCentred)
    (hB : B.IsCentred)
    (hann : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 ∈ P.outerTimes →
      D.graph.annular r = false)
    (hsteep : ∀ h i, ∀ n ≤ (regionOrder g).length, IsSteepLevel D (P.step h i n)) (i : Fin 2) :
    ∃ W, IsRunAbove d sl E i (P.step true i 0) (P.runEnd true i) W (P.step true i)
      (runWord d.T i false) (runWord d.T i true) := by
  obtain ⟨W, hslab, hclear, hturn, hband⟩ := hM.exists_runSlab hn hA hB hann hsteep true i
  obtain ⟨p, q, hp, hq, -, hpq, -, -, -⟩ := P.turn_slab true i
  simp only [cond_true] at hp hq hslab
  refine ⟨W, hslab, rfl, hq ▸ hp ▸ hpq, fun n hn' => ?_, fun n _ hn' w hw => hclear n hn' w hw,
    ?_, fun n hn' t ht hti => ?_, fun n hn' hno => ?_⟩
  · simpa [outward] using P.step_lt true i n hn'
  · have h := (hM.turnStep hn hA hB hann hsteep true i rfl rfl).1 W fun z hz w hw => by
      refine hturn z ?_ w hw
      simpa [outward] using hz.1
    simpa only [if_true, cond_true] using h
  · obtain rfl := (layerOf_eq_iff t i).2 hti
    obtain ⟨S, hS₁, hS₂, hS₃, hS₄, -⟩ :=
      hM.exists_couponStep hn hann hsteep true t ⟨n, hn'⟩ ht
    refine ⟨S, fun z hz w hw => hband ⟨n, hn'⟩ t ht rfl z ?_ w hw, hS₁, hS₂, hS₃, hS₄.symm⟩
    rw [bandTimes, (P.band_ends true (layerOf t) hn').1, (P.band_ends true (layerOf t) hn').2]
    exact hz
  · exact (hM.exists_crossingStep hn hann hsteep true i ⟨n, hn'⟩ fun x hx hxi =>
      hno ⟨x, hx, (layerOf_eq_iff x i).1 hxi⟩).1

end FurtherProofs.Orbifold.StairPicture

end
