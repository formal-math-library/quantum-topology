/-
The petals of one row placed among those of a larger one, as sheets with legs and caps.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.Stacking.Layered
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalVector

/-!
# Petals as sheets

The net of a row of petals is isotopic to a sheet below the holes, legs at any places on the same
sides of the holes, and caps above the holes within given levels.

## Main results

* `Canon.BHMVPlanar.exists_petalSheet`
-/

noncomputable section

open Set Function Real
open Canon.PlanarMatching (petalSize petalPlace petalNest rowMap)
open Canon.Skein (IsPlanarTangle)
open Canon.Skein.LineKink (Space framed)
open Canon.Skein.Encircling (planarLift)
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

variable {g : ℕ}

/-- An increasing change carrying one increasing family of numbers to another. -/
lemma exists_increasing_map {n : ℕ} {t p : Fin n → ℝ} (ht : StrictMono t) (hp : StrictMono p) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, 0 < deriv f x) ∧ ∀ i, f (t i) = p i := by
  cases n with
  | zero => exact ⟨id, contDiff_id, fun x => by simp, fun i => i.elim0⟩
  | succ n => exact exists_increasing_through n t p ht hp

/-- Between two legs on one side of one hole all places are clear. -/
lemma isClearAt_of_mem_uIcc_legX {a b : Fin g → ℕ} {j : Fin g} {s : Bool} {i : Fin (a j)}
    {i' : Fin (b j)} {t : ℝ} (ht : t ∈ uIcc (legX a j s i) (legX b j s i')) : IsClearAt g t := by
  have hj : (j : ℝ) + 1 ≤ g := by exact_mod_cast j.isLt
  have hc : (3 : ℝ) ≤ petalCentre j ∧ petalCentre j ≤ 3 * g := by
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    simp only [petalCentre]
    constructor <;> linarith
  obtain ⟨⟨a₁, a₂⟩, a₃, a₄⟩ := legX_mem a j i
  obtain ⟨⟨b₁, b₂⟩, b₃, b₄⟩ := legX_mem b j i'
  obtain ⟨hlo, hhi⟩ := ht
  have hcl : |t - petalCentre j| < 6 / 5 ∧ 21 / 20 < |t - petalCentre j| := by
    cases s
    · have h₁ := (lt_min a₁ b₁).trans_le hlo
      have h₂ := hhi.trans_lt (max_lt a₂ b₂)
      exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, lt_abs.2 (.inr (by linarith))⟩
    · have h₁ := (lt_min a₃ b₃).trans_le hlo
      have h₂ := hhi.trans_lt (max_lt a₄ b₄)
      exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, lt_abs.2 (.inl (by linarith))⟩
  obtain ⟨h₁, h₂⟩ := abs_lt.1 hcl.1
  refine ⟨by linarith, by linarith, fun k => ?_⟩
  rcases lt_trichotomy j k with e | rfl | e
  · exact lt_abs.2 (.inr (by linarith [petalCentre_add_three_le e]))
  · exact hcl.2
  · exact lt_abs.2 (.inl (by linarith [petalCentre_add_three_le e]))

/-- A tangle into no points keeps its matching when the upper level is moved above it. -/
lemma isPlanarTangle_changeHigh {n : ℕ} {y : Fin n → ℝ} {lo hi hi' : ℝ} {T : Set (ℝ × ℝ)}
    {Q : PlanarMatching n 0} {c : ℕ} (h : IsPlanarTangle y Fin.elim0 lo hi T Q c)
    (h' : ∀ p ∈ T, p.2 < hi') : IsPlanarTangle y Fin.elim0 lo hi' T Q c := by
  have h₁ := (IsPlanarTangle.axisMirror h).change_low (lo' := -hi') (by
    rintro _ ⟨p, hp, rfl⟩
    exact neg_lt_neg (h' p hp))
  have h₂ := IsPlanarTangle.axisMirror h₁
  rw [neg_neg, neg_neg, PlanarMatching.reflect_reflect, image_image] at h₂
  simpa [axisMirror_axisMirror] using h₂

variable {R : Type*} [CommRing R] {A : Rˣ} {δ : R}

/-- **Petals as a sheet with legs and caps.** The petals closed by a matching are isotopic to the
sheet of the matching below, legs at chosen places on the same sides of the holes, and caps of the
nested matching between two chosen levels, each over the places between its ends. -/
theorem exists_petalSheet {a b : Fin g → ℕ} {ι : Fin (petalSize a) → Fin (petalSize b)}
    (hι : StrictMono ι)
    (hside : ∀ x, ∃ j s, ∃ (i : Fin (a j)) (i' : Fin (b j)),
      x = petalPlace a j s i ∧ ι x = petalPlace b j s i')
    (D : PlanarMatching 0 (petalSize a)) {lo₁ hi₁ : ℝ} (h₁ : 103 / 100 ≤ lo₁) (h₂ : lo₁ < hi₁)
    (h₃ : hi₁ ≤ 3 / 2) :
    ∃ (L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])) (U V : Set (ℝ × ℝ)),
      petalVector A δ a (TL.diagram δ D) =
        SkeinModule.mk (standardHandlebodyOrientation [g]) R A L ∧
      IsUpright L (lifted (fun _ => 1 / 2)
        (U ∪ legSegments (fun r => petalRow b (ι r)) (-(103 / 100)) lo₁ ∪ V)) ∧
      IsSheet (fun r => petalRow b (ι r)) D U ∧
      IsPlanarTangle (fun r => petalRow b (ι r)) Fin.elim0 lo₁ (8 / 5) V
        (petalNest a).reflect 0 ∧
      ∀ q ∈ V, lo₁ ≤ q.2 ∧ q.2 ≤ hi₁ ∧
        ∃ r, q.1 ∈ uIcc (petalRow b (ι r)) (petalRow b (ι (rowMap (petalNest a) r))) := by
  obtain ⟨ξ, hξ, hξ', hξι⟩ := exists_increasing_map (strictMono_petalRow a)
    ((strictMono_petalRow b).comp hι)
  replace hξι : ∀ r, ξ (petalRow a r) = petalRow b (ι r) := hξι
  have hξm := strictMono_of_deriv_pos hξ'
  set u : Fin (petalSize a) → ℝ := fun r => petalRow b (ι r)
  obtain ⟨η, hη, hη', hηv⟩ := exists_increasing_through 3
    ![-(3 / 2), -(103 / 100), 103 / 100, 3 / 2] ![-(3 / 2), -(103 / 100), lo₁, hi₁]
    (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i <;> simp <;> norm_num)
    (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i <;> simp <;> linarith)
  have e0 : η (-(3 / 2)) = -(3 / 2) := by simpa using hηv 0
  have e1 : η (-(103 / 100)) = -(103 / 100) := by simpa using hηv 1
  have e2 : η (103 / 100) = lo₁ := by simpa using hηv 2
  have e3 : η (3 / 2) = hi₁ := by simpa using hηv 3
  have hηm := strictMono_of_deriv_pos hη'
  have hseg : ∀ r, ∀ t ∈ uIcc (petalRow a r) (ξ (petalRow a r)), IsClearAt g t := fun r t ht => by
    obtain ⟨j, s, i, i', rfl, hr⟩ := hside r
    rw [hξι, hr, petalRow_place, petalRow_place] at ht
    exact isClearAt_of_mem_uIcc_legX ht
  have hclear : ∀ r, IsClearAt g (u r) := fun r => by
    have := hseg r _ right_mem_uIcc
    rwa [hξι] at this
  obtain ⟨L₀, hL₀⟩ := exists_link_petalNet a D
  obtain ⟨L₁, hiso₁, hL₁⟩ := exists_squashed (D := D) (E := petalNest a)
    (fun r => petalRow_clear a r) hξ hξ' hseg (show (inSpace L₀).support =
      framed (𝓡 3) (slabMap id) '' planarLift (rowNet (petalRow a) D (petalNest a)) from hL₀)
  set F : ℝ × ℝ → ℝ × ℝ := fun p => (ξ p.1, p.2)
  set S := F '' (capsBelow (lowLevel (petalSize a)) (petalRow a) D ∪
    axisMirror '' capsBelow (highLevel (petalSize a)) (petalRow a) (petalNest a) ∪
    legSegments (petalRow a) (-(103 / 100)) (103 / 100))
  have hl := isCapLevel_lowLevel (petalSize a)
  have hh := isCapLevel_highLevel (petalSize a)
  -- where the points are
  have hcap : ∀ {h : ℝ → ℝ} {E : PlanarMatching 0 (petalSize a)}, IsCapLevel (petalSize a) h →
      ∀ p ∈ capsBelow h (petalRow a) E, p.2 ∈ Ioc (-(3 / 2) : ℝ) (-(103 / 100)) ∧
        ∃ i, ξ p.1 ∈ uIcc (u i) (u (rowMap E i)) := by
    intro h E hhl p hp
    obtain ⟨i, H, e, hH, ⟨hX₁, hX₂⟩, -, -⟩ := mem_capsBelow hp
    refine ⟨e ▸ hhl.level_mem hH, i, ?_⟩
    have g₁ := hξm.monotone hX₁
    have g₂ := hξm.monotone hX₂
    rw [hξm.monotone.map_min, hξι, hξι] at g₁
    rw [hξm.monotone.map_max, hξι, hξι] at g₂
    exact ⟨g₁, g₂⟩
  have hbox : ∀ {i k : Fin (petalSize a)} {X : ℝ}, X ∈ uIcc (u i) (u k) → X ∈ Ioo (0 : ℝ) (3 * g + 6 / 5) :=
    fun {i k X} hX => ⟨(lt_min (hclear i).1 (hclear k).1).trans_le hX.1,
      hX.2.trans_lt (max_lt (hclear i).2.1 (hclear k).2.1)⟩
  obtain ⟨L, hiso, hL⟩ := exists_moved_flat hL₁
    (isEmbeddingFamily_squeezeSnd hη hη' contDiff_const (θ := fun _ => 1)
      fun _ => ⟨zero_le_one, le_rfl⟩) fun s q hq => by
    have happ : squeezeSnd η (fun _ => 1) s q =
        (q.1, q.2 + Real.smoothTransition s * (η q.2 - q.2)) := by simp [squeezeSnd, squeezeFst]
    have hs : Real.smoothTransition s ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
    rw [happ]
    obtain ⟨p, hp, rfl⟩ := hq
    have hp' : ξ p.1 ∈ Ioo (0 : ℝ) (3 * g + 6 / 5) ∧ |p.2| ≤ 3 / 2 ∧
        (IsClearAt g (ξ p.1) ∨ 103 / 100 ≤ |p.2|) := by
      rcases hp with (hp | ⟨p, hp, rfl⟩) | ⟨hp, r, hr⟩
      · obtain ⟨⟨l₁, l₂⟩, i, hi⟩ := hcap hl p hp
        exact ⟨hbox hi, abs_le.2 ⟨l₁.le, by linarith⟩, .inr (le_abs.2 (.inr (by linarith)))⟩
      · obtain ⟨⟨l₁, l₂⟩, i, hi⟩ := hcap hh p hp
        simp only [axisMirror, abs_neg]
        exact ⟨hbox hi, abs_le.2 ⟨l₁.le, by linarith⟩, .inr (le_abs.2 (.inr (by linarith)))⟩
      · rw [hr, hξι]
        exact ⟨⟨(hclear r).1, (hclear r).2.1⟩, abs_le.2 ⟨by linarith [hp.1], by linarith [hp.2]⟩,
          .inl (hclear r)⟩
    obtain ⟨hx, hy, hcl⟩ := hp'
    have hy' : η p.2 ∈ Icc (-(3 / 2) : ℝ) (3 / 2) :=
      ⟨e0 ▸ hηm.monotone (abs_le.1 hy).1, (hηm.monotone (abs_le.1 hy).2).trans (e3 ▸ h₃)⟩
    have hyI := (convex_Icc (-(3 / 2) : ℝ) (3 / 2)).add_smul_sub_mem (abs_le.1 hy) hy' hs
    simp only [smul_eq_mul] at hyI
    refine mem_planarRegion_of_clear hx (abs_le.2 hyI) (hcl.imp_right fun h => ?_)
    rcases le_abs.1 h with h | h
    · have h' : (1 : ℝ) < η p.2 := lt_of_lt_of_le (by linarith) (e2 ▸ hηm.monotone h)
      have := (convex_Ioi (1 : ℝ)).add_smul_sub_mem (show 1 < p.2 by linarith) h' hs
      exact lt_of_lt_of_le this (le_abs_self _)
    · have h' : η p.2 ≤ -(103 / 100) := e1 ▸ hηm.monotone (by linarith)
      have := (convex_Iio (-1 : ℝ)).add_smul_sub_mem (show p.2 < -1 by linarith)
        (show η p.2 < -1 by linarith) hs
      simp only [mem_Iio, smul_eq_mul] at this
      exact lt_abs.2 (.inr (by simp [F]; linarith))
  -- the sheet and the caps
  set G : ℝ × ℝ → ℝ × ℝ := fun p => (ξ p.1, η p.2)
  have himg : ∀ {m k : ℕ} {x : Fin m → ℝ} {x' : Fin k → ℝ} {y : Fin m → ℝ} {y' : Fin k → ℝ}
      {lo hi : ℝ} {T : Set (ℝ × ℝ)} {P : PlanarMatching m k},
      IsPlanarTangle x x' lo hi T P 0 → (∀ i, ξ (x i) = y i) → (∀ i, ξ (x' i) = y' i) →
      IsPlanarTangle y y' (η lo) (η hi) (G '' T) P 0 := fun h hy hy' =>
    h.image ((hξ.continuous.comp continuous_fst).prodMk (hη.continuous.comp continuous_snd))
      (fun p q e => Prod.ext (hξm.injective (congrArg Prod.fst e :))
        (hηm.injective (congrArg Prod.snd e :)))
      (fun i => Prod.ext (hy i) rfl) (fun i => Prod.ext (hy' i) rfl)
      fun p hp => ⟨⟨hηm.monotone hp.1, hηm.monotone hp.2⟩, fun e => hηm.injective e,
        fun e => hηm.injective e⟩
  set U := G '' capsBelow (lowLevel (petalSize a)) (petalRow a) D
  set V := G '' (axisMirror '' capsBelow (highLevel (petalSize a)) (petalRow a) (petalNest a))
  have hUt : IsPlanarTangle Fin.elim0 u (-(3 / 2)) (-(103 / 100)) U D 0 := by
    have h0 := (isPlanarTangle_capsBelow hl.continuous hl.strictMono (strictMono_petalRow a)
      D).change_low (lo' := -(3 / 2)) fun p hp => (hcap hl p hp).1.1
    rw [hl.at_neg_one] at h0
    have := himg (y := Fin.elim0) (y' := u) h0 (fun i => i.elim0) hξι
    rwa [e0, e1] at this
  have hVt : IsPlanarTangle u Fin.elim0 lo₁ hi₁ V (petalNest a).reflect 0 := by
    have h0 := IsPlanarTangle.axisMirror ((isPlanarTangle_capsBelow hh.continuous hh.strictMono
      (strictMono_petalRow a) (petalNest a)).change_low (lo' := -(3 / 2))
      fun p hp => (hcap hh p hp).1.1)
    rw [hh.at_neg_one, neg_neg, neg_neg] at h0
    have := himg (y := u) (y' := Fin.elim0) h0 hξι (fun i => i.elim0)
    rwa [e2, e3] at this
  refine ⟨L, U, V, ?_, ?_, ⟨⟨_, le_rfl, hUt⟩, ?_⟩,
    isPlanarTangle_changeHigh hVt fun p hp => by linarith [(hVt.level_mem hp).2], ?_⟩
  · rw [petalVector_diagram hL₀, SkeinModule.mk_eq_mk_of_isIsotopic hiso₁,
      SkeinModule.mk_eq_mk_of_isIsotopic hiso]
  · refine isUpright_of_flat (hL.trans (congrArg _ (congrArg _ ?_)))
    have e : squeezeSnd η (fun _ => 1) 1 = fun p : ℝ × ℝ => (p.1, η p.2) :=
      funext fun p => by simp [squeezeSnd, squeezeFst, Real.smoothTransition.one_of_one_le]
    rw [e, image_image, image_union, image_union]
    have hlegs : G '' legSegments (petalRow a) (-(103 / 100)) (103 / 100) =
        legSegments u (-(103 / 100)) lo₁ := by
      ext p
      constructor
      · rintro ⟨q, ⟨hq, r, hr⟩, rfl⟩
        exact ⟨⟨e1 ▸ hηm.monotone hq.1, e2 ▸ hηm.monotone hq.2⟩, r, by simp [G, hr, hξι, u]⟩
      · rintro ⟨hp, r, hr⟩
        obtain ⟨t, ht, e⟩ := intermediate_value_Icc (by norm_num : (-(103 / 100) : ℝ) ≤ 103 / 100)
          hη.continuous.continuousOn (e1.symm ▸ e2.symm ▸ hp)
        exact ⟨(petalRow a r, t), ⟨ht, r, rfl⟩, Prod.ext (by simp [G, hξι, hr, u]) e⟩
    rw [hlegs, union_right_comm]
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨-, i, hX₁, hX₂⟩ := hcap hl p hp
    rcases le_total (u i) (u (rowMap D i)) with h | h
    · exact ⟨i, rowMap D i, by simpa [G, h] using hX₁, by simpa [G, h] using hX₂⟩
    · exact ⟨rowMap D i, i, by simpa [G, h] using hX₁, by simpa [G, h] using hX₂⟩
  · intro q hq
    refine ⟨(hVt.level_mem hq).1, (hVt.level_mem hq).2, ?_⟩
    obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := hq
    exact (hcap hh p hp).2

end Canon.BHMVPlanar

end
