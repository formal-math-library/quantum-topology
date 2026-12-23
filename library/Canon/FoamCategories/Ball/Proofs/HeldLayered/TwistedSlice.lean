/-
A slice twisted forwards outside a disc, its ends carried along the rim.
-/
import Canon.FoamCategories.Ball.Proofs.Insertions.Enlarge
import Canon.FoamCategories.Ball.Proofs.Insertions.Fine
import Canon.FoamCategories.Ball.Proofs.Insertions.LevelledTurnExists
import Canon.FoamCategories.Ball.Proofs.Insertions.Surface
import Canon.FoamCategories.Ball.Proofs.Insertions.Twist
import Canon.Lemmas.FloerLinks.Ball.Proofs.Insertions.TurnedArcs
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.Sublink
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.WindowMoves
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.MoveTangle
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.CircledArcs
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.CrossinglessPair

/-!
# Twisted slices

A slice with descending arcs over a disc is moved, nothing changing over the disc but heights, to
one whose legs reach a larger rim in slots of a prescribed order.  Legs cross on the way only where
their order changes, and then the later is the higher.  The surface of the motion is a fine
isotopy window of the disc that carries each end along the rim to itself.

## Main results

* `Canon.Link.DescendingArcs.exists_continuingTwist`: twists that continue the angles of the ends;
* `Canon.LinkCobordism.IsSliceAt.isSteadilyDescendingOver_of_descendingArcs`;
* `Canon.LinkCobordism.IsWindow.exists_rimMotion_near`: ends that stay near their places;
* `FloerLinks.LocalMaps.exists_turnedWindow`: the window of a turn motion;
* `FloerLinks.LocalMaps.exists_twistedSlice`, `exists_twistedSlice_circled`: **the twisted
  slice**, alone and beside a circle.
-/

noncomputable section

open Set Filter Topology Real

namespace Canon

namespace Link.DescendingArcs

variable {L : Link} {c : ℝ × ℝ} {r : ℝ} {m n : ℕ}

/-- The distance of an end from the centre is the radius. -/
theorem sqDist_endParam (A : L.DescendingArcs c r m) (x : Fin m × Bool) :
    L.sqDist c (A.comp x.1) (A.endParam x) = r ^ 2 := by
  obtain ⟨j, β⟩ := x
  cases β
  exacts [A.sqDist_lo j, A.sqDist_hi j]

/-- Every component of a link with a core of descending arcs leaves the disc of the core. -/
theorem IsCore.exists_leaves {r₂ : ℝ} {A₂ : L.DescendingArcs c r₂ m} {a b : Fin m → ℝ}
    (hC : A₂.IsCore r a b) (i : Fin L.numComponents) : ∃ w, r ^ 2 < L.sqDist c i w := by
  by_contra hn
  push Not at hn
  obtain ⟨j, rfl, -⟩ := A₂.cover i 0 ((hn 0).trans (pow_le_pow_left₀ hC.pos.le hC.lt.le 2))
  have := hn (A₂.lo j)
  rw [A₂.sqDist_lo] at this
  exact this.not_gt (pow_lt_pow_left₀ hC.lt hC.pos.le two_ne_zero)

/-- **Descending arcs have twists that continue the angles of their ends**: legs of distinct ends
meet only where the order of their slots differs from that of the ends. -/
theorem exists_continuingTwist (hL : L.IsGeneric) (A : L.DescendingArcs c r m)
    {e : Fin n → PictureEnd} (σ : Fin n ≃ Fin m × Bool) (he : L.IsRimList c r e)
    (hσ : ∀ i, e i = (L.curve (A.comp (σ i).1) (A.endParam (σ i)), (σ i).2))
    (p : Equiv.Perm (Fin n)) :
    ∃ (r₂ r₁ R : ℝ) (A₂ : L.DescendingArcs c r₂ m) (V : Fin L.numComponents → ℝ → ℝ)
      (φ : Fin m × Bool → ℝ), A₂.comp = A.comp ∧ A₂.dir = A.dir ∧ A₂.IsCore r A.lo A.hi ∧
      A₂.IsTwist A.lo A.hi r r₁ R (fun x => (p (σ.symm x) : ℕ)) V φ ∧
      ∀ i l, i ≠ l → ∀ s ∈ A₂.legParams A.lo A.hi (σ i), ∀ u ∈ A₂.legParams A.lo A.hi (σ l),
        L.turnedShadow c V (A.comp (σ i).1) s = L.turnedShadow c V (A.comp (σ l).1) u →
          (i < l ↔ p l < p i) := by
  obtain ⟨θ, hmono, hspan, hθ⟩ := he.2.2
  have hend : ∀ x, L.shadow (A.comp x.1) (A.endParam x) = circlePlanePoint c r (θ (σ.symm x)) := by
    intro x
    have h := hθ (σ.symm x)
    rw [hσ, σ.apply_symm_apply] at h
    exact h
  -- the angle near each end
  set β := fun (x : Fin m × Bool) (s : ℝ) =>
    rayAngle c (θ (σ.symm x) - π) (L.shadow (A.comp x.1) s) with hβ
  have hoff : ∀ x, IsOffRay c (θ (σ.symm x) - π) (L.shadow (A.comp x.1) (A.endParam x)) ∧
      β x (A.endParam x) = θ (σ.symm x) := fun x => by
    simp only [hβ, hend x]
    exact rayAngle_circlePlanePoint A.radius_pos
      ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hβc : ∀ x, ContinuousAt (β x) (A.endParam x) := fun x =>
    (hoff x).1.contDiffAt.continuousAt.comp (L.contDiff_shadow_infty _).continuous.continuousAt
  obtain ⟨g, hg, hgap⟩ : ∃ g > 0, ∀ i l : Fin n,
      (i < l → θ i + 2 * g < θ l) ∧ θ l + 2 * g < θ i + 2 * π := by
    have h : ∀ {x y : ℝ}, x < y → ∀ᶠ g in 𝓝[>] (0 : ℝ), x + 2 * g < y := fun h =>
      nhdsWithin_le_nhds <| ((continuous_const.add (continuous_const.mul continuous_id)).tendsto'
        0 _ (by simp)).eventually (gt_mem_nhds h)
    obtain ⟨g, hlt, hg⟩ := ((eventually_all.2 fun i => eventually_all.2 fun l => by
      by_cases hil : i < l
      · exact ((h (hmono hil)).and (h (hspan i l))).mono fun g hg => ⟨fun _ => hg.1, hg.2⟩
      · exact (h (hspan i l)).mono fun g hg => ⟨fun h' => absurd h' hil, hg⟩ :
      ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ i l : Fin n,
        (i < l → θ i + 2 * g < θ l) ∧ θ l + 2 * g < θ i + 2 * π).and self_mem_nhdsWithin).exists
    exact ⟨g, hg, hlt⟩
  obtain ⟨δ₀, hδ₀, hclose⟩ : ∃ δ₀ > 0, ∀ (x : Fin m × Bool) (s : ℝ),
      |s - A.endParam x| < δ₀ → |β x s - θ (σ.symm x)| < g := by
    have h : ∀ x, ∀ᶠ s in 𝓝 (A.endParam x), |β x s - θ (σ.symm x)| < g := fun x =>
      (hoff x).2 ▸ (hβc x).eventually (eventually_abs_sub_lt _ hg)
    choose ε hε hb using fun x => Metric.eventually_nhds_iff.1 (h x)
    have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x, δ ≤ ε x :=
      eventually_all.2 fun x => nhdsWithin_le_nhds (eventually_le_nhds (hε x))
    obtain ⟨δ₀, hle, hδ₀⟩ := (hsmall.and self_mem_nhdsWithin).exists
    exact ⟨δ₀, hδ₀, fun x s hs => hb x (lt_of_lt_of_le hs (hle x))⟩
  obtain ⟨r₂, A₂, hcomp, hdir, hnear, hC⟩ := A.exists_enlarged hδ₀
  set θ₂ := fun x => β x (A₂.endParam x) with hθ₂
  have hθ₂close : ∀ x, |θ₂ x - θ (σ.symm x)| < g := by
    rintro ⟨j, b⟩
    refine hclose _ _ (abs_lt.2 ?_)
    cases b <;> simp only [endParam, Bool.false_eq_true, if_false, if_true] <;> constructor <;>
      linarith [(hnear j).1, (hnear j).2, hC.lo_lt j, hC.b_lt j]
  have hpinj : Function.Injective fun x => (p (σ.symm x) : ℕ) :=
    Fin.val_injective.comp (p.injective.comp σ.symm.injective)
  obtain ⟨r₁, R, V, φ, hT, hswap⟩ := exists_isTwist_swapped hL A₂ hC hpinj (θ := θ₂) (fun x => by
    have h := circlePlanePoint_rayAngle c (θ (σ.symm x) - π)
      (L.shadow (A.comp x.1) (A₂.endParam x))
    have hd := sqDist_endParam A₂ x
    rw [hcomp] at hd
    rw [show _ + _ = r₂ ^ 2 from hd, Real.sqrt_sq A₂.radius_pos.le] at h
    rw [hcomp]
    exact h) fun x y => by
      have h := (hgap (σ.symm x) (σ.symm y)).2
      linarith [abs_lt.1 (hθ₂close x), abs_lt.1 (hθ₂close y)]
  refine ⟨r₂, r₁, R, A₂, V, φ, hcomp, hdir, hC, hT, fun i l hne s hs u hu he' => ?_⟩
  have key := hswap (σ i) (σ l) (σ.injective.ne hne) s hs u hu (by rwa [hcomp])
  simp only [hT.slot_lt_iff, σ.symm_apply_apply, Fin.val_fin_lt] at key
  refine Iff.trans ?_ key
  have h1 := abs_lt.1 (hθ₂close (σ i))
  have h2 := abs_lt.1 (hθ₂close (σ l))
  simp only [σ.symm_apply_apply] at h1 h2
  refine ⟨fun h => by linarith [(hgap i l).1 h], fun h => ?_⟩
  by_contra h'
  linarith [(hgap l i).1 (lt_of_le_of_ne (not_lt.1 h') (Ne.symm hne))]

/-- **At the start of a levelled turn the arcs reach the rim of the slots in their order**, and
legs that cross are in the order of the arcs. -/
theorem IsLevelledTurn.exists_orderedArcs {r₁ r₂ R : ℝ} {A₂ : L.DescendingArcs c r₂ m}
    {a b : Fin m → ℝ} {V : Fin L.numComponents → ℝ → ℝ} {μ : ℝ → ℝ} {φ : Fin m × Bool → ℝ}
    {G : Fin L.numComponents → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hG : A₂.IsLevelledTurn R V μ G) (hC : A₂.IsCore r a b) (σ : Fin n ≃ Fin m × Bool)
    (p : Equiv.Perm (Fin n))
    (hT : A₂.IsTwist a b r r₁ R (fun x => (p (σ.symm x) : ℕ)) V φ)
    (hswap : ∀ i l, i ≠ l → ∀ s ∈ A₂.legParams a b (σ i), ∀ u ∈ A₂.legParams a b (σ l),
      L.turnedShadow c V (A₂.comp (σ i).1) s = L.turnedShadow c V (A₂.comp (σ l).1) u →
        (i < l ↔ p l < p i)) :
    ∃ (B : hG.startLink.DescendingArcs c r₁ m) (e₁ : Fin n → PictureEnd),
      B.comp = A₂.comp ∧ B.dir = A₂.dir ∧
      (∀ j, B.lo j < a j ∧ a j < b j ∧ b j < B.hi j ∧
        hG.startLink.sqDist c (B.comp j) (a j) = r ^ 2 ∧
        hG.startLink.sqDist c (B.comp j) (b j) = r ^ 2 ∧
        (∀ s ∈ Icc (B.lo j) (a j), hG.startLink.radialSpeed c (B.comp j) s < 0) ∧
        (∀ s ∈ Icc (b j) (B.hi j), 0 < hG.startLink.radialSpeed c (B.comp j) s) ∧
        ∀ s ∈ Icc (B.lo j) (B.hi j),
          hG.startLink.shadow (B.comp j) s ∈ openRoundDisc c r ↔ s ∈ Ioo (a j) (b j)) ∧
      hG.startLink.IsRimList c r₁ e₁ ∧
      (∀ i, e₁ (p i) =
        (hG.startLink.curve (B.comp (σ i).1) (B.endParam (σ i)), (σ i).2)) ∧
      ∀ i l, i ≠ l → ∀ s ∈ B.legParams a b (σ i), ∀ u ∈ B.legParams a b (σ l),
        hG.startLink.shadow (B.comp (σ i).1) s = hG.startLink.shadow (B.comp (σ l).1) u →
          (i < l ↔ p l < p i) ∧ (B.legBelow σ i l = true →
            hG.startLink.curve (B.comp (σ i).1) s 2 < hG.startLink.curve (B.comp (σ l).1) u 2) := by
  -- the arcs over the larger disc
  obtain ⟨B, hBcomp, hBdir, hBmem, he₁⟩ := hG.exists_slotArcs hC (p.symm.trans σ) hT
  have hleg : ∀ x, ∀ s ∈ B.legParams a b x, s ∈ A₂.legParams a b x ∧
      L.sqDist c (A₂.comp x.1) s ≤ R ^ 2 ∧ s ∈ Icc (A₂.lo x.1) (A₂.hi x.1) := by
    rintro ⟨j, β⟩ s hs
    obtain ⟨hlo, hhi⟩ := hBmem j
    have hab := hC.lt_b j
    have hsB : s ∈ Icc (B.lo j) (B.hi j) := by
      cases β <;>
        simp only [legParams, Bool.false_eq_true, if_false, if_true]
          at hs <;> exact ⟨by linarith [hs.1, hlo.2], by linarith [hs.2, hhi.1]⟩
    refine ⟨?_, ?_, ⟨hlo.1.le.trans hsB.1, hsB.2.trans hhi.2.le⟩⟩
    · cases β <;>
        simp only [legParams, Bool.false_eq_true, if_false, if_true]
          at hs ⊢ <;> constructor <;> linarith [hs.1, hs.2, hlo.1, hhi.2]
    · have h : hG.startLink.sqDist c (B.comp j) s ≤ r₁ ^ 2 := B.shadow_mem hsB
      rw [hBcomp, hG.sqDist_startLink] at h
      exact h.trans (pow_le_pow_left₀ (hC.pos.trans hT.lt₁).le hT.lt.le 2)
  refine ⟨B, fun i => (hG.startLink.curve (B.comp ((p.symm.trans σ) i).1)
      (B.endParam ((p.symm.trans σ) i)), ((p.symm.trans σ) i).2),
    hBcomp, hBdir, fun j => ?_, he₁, fun i => by simp, fun i l hne s hs u hu hsh => ?_⟩
  · obtain ⟨hlo, hhi⟩ := hBmem j
    simp only [hBcomp, hG.sqDist_startLink]
    refine ⟨hlo.2, hC.lt_b j, hhi.1, hC.sqDist_a j, hC.sqDist_b j,
      fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
    · rw [hG.radialSpeed_startLink hT.contDiff]
      exact hC.speed_neg j s ⟨hlo.1.le.trans hs.1, hs.2⟩
    · rw [hG.radialSpeed_startLink hT.contDiff]
      exact hC.speed_pos j s ⟨hs.1, hs.2.trans hhi.2.le⟩
    · rw [← hC.mem_iff j s ⟨hlo.1.le.trans hs.1, hs.2.trans hhi.2.le⟩]
      show hG.startLink.sqDist c _ s < _ ↔ L.sqDist c _ s < _
      rw [hG.sqDist_startLink]
  · obtain ⟨hsA, hsR, hsI⟩ := hleg _ s hs
    obtain ⟨huA, huR, huI⟩ := hleg _ u hu
    simp only [hBcomp, hG.shadow_startLink] at hsh
    refine ⟨hswap i l hne s hsA u huA hsh, fun hb => ?_⟩
    rw [hBcomp]
    refine hG.higher _ _ s hsI hsR u huI huR ?_
    simp only [legBelow, legTable,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
    rcases hb with hlt | ⟨hj, hl⟩
    · exact .inl hlt
    refine .inr ⟨hj, ?_⟩
    rw [hBdir, hj] at hl
    have hflags : (σ i).2 ≠ (σ l).2 := fun h => hne (σ.injective (Prod.ext hj h))
    simp only [legParams] at hsA huA
    have hab := hC.lt_b (σ l).1
    rw [hj] at hsA ⊢
    rcases A₂.dir_eq (σ l).1 with hd | hd <;> rw [hd] at hl ⊢
    · have h2 : (σ l).2 = true := by simpa using hl.symm
      have h1 : (σ i).2 = false := by simpa [h2] using hflags
      rw [h1] at hsA; rw [h2] at huA
      simp only [Bool.false_eq_true, if_false, if_true] at hsA huA
      linarith [hsA.2, huA.1]
    · have h2 : (σ l).2 = false := by simpa [show ¬((-1 : ℝ) = 1) by norm_num] using hl.symm
      have h1 : (σ i).2 = true := by simpa [h2] using hflags
      rw [h1] at hsA; rw [h2] at huA
      simp only [Bool.false_eq_true, if_false, if_true] at hsA huA
      linarith [hsA.1, huA.2]

end Link.DescendingArcs

namespace Link

variable {L : Link} {c : ℝ × ℝ} {r : ℝ}

/-- The ends round a rim that a component does not reach are those of the link without it. -/
theorem isRimList_without_iff {i₀ : Fin L.numComponents} (h : ∀ s, L.sqDist c i₀ s ≠ r ^ 2)
    {n : ℕ} {e : Fin n → PictureEnd} :
    (L.without i₀).IsRimList c r e ↔ L.IsRimList c r e := by
  refine ⟨fun he => ⟨fun j => ?_, fun i s hs => ?_, he.2.2⟩,
    fun he => ⟨fun j => ?_, fun i s => he.2.1 (L.withoutIndex i₀ i) s, he.2.2⟩⟩
  · obtain ⟨l, s, hl⟩ := he.1 j
    exact ⟨L.withoutIndex i₀ l, s, hl⟩
  · obtain ⟨l, rfl⟩ := L.exists_withoutIndex fun hi : i = i₀ => h s (hi ▸ hs)
    exact he.2.1 l s hs
  · obtain ⟨i, s, hs, hflag⟩ := he.1 j
    obtain ⟨θ, -, -, hθ⟩ := he.2.2
    obtain ⟨l, rfl⟩ := L.exists_withoutIndex fun hi : i = i₀ => h s (by
      have hsh : L.shadow i s = circlePlanePoint c r (θ j) := by
        rw [← show ((e j).1 0, (e j).1 1) = circlePlanePoint c r (θ j) from hθ j, ← hs]
        rfl
      rw [← hi, sqDist, hsh]
      exact sqDist_circlePlanePoint c r (θ j))
    exact ⟨l, s, hs, hflag⟩

end Link

namespace LinkCobordism

variable {L₀ L₁ L : Link} {T : LinkCobordism L₀ L₁} {t : ℝ} {c : ℝ × ℝ} {r : ℝ}

/-- A slice with descending arcs that leave the disc is a steadily descending tangle over it. -/
theorem IsSliceAt.isSteadilyDescendingOver_of_descendingArcs (hL : T.IsSliceAt t L)
    (hgen : T.IsGenericOver t univ) {m : ℕ} (A : L.DescendingArcs c r m)
    (hleave : ∀ i, ∃ w, L.shadow i w ∉ roundDisc c r) : T.IsSteadilyDescendingOver t c r 0 := by
  have harc : L.IsRimArcs c r A.comp A.lo A.hi := by
    refine ⟨A.lo_lt, fun j u hu => ?_, fun j u hu => A.shadow_mem hu, A.inj, fun i u _ hu => ?_⟩
    · rcases hu with rfl | rfl
      exacts [A.sqDist_lo j, A.sqDist_hi j]
    · obtain ⟨j, hj, k, hk⟩ := A.cover i u hu
      exact ⟨j, k, hj, hk⟩
  refine hL.isSteadilyDescendingOver_of_isRimArcs hgen harc hleave (fun j => (j : ℕ))
    (fun j => decide (A.dir j = -1)) fun j j' s hs u hu hsh hlt => ?_
  rcases lt_trichotomy j j' with h | rfl | h
  · exact .inl (by exact_mod_cast h)
  · refine .inr ⟨rfl, ?_⟩
    have hne : ∀ {a b : ℝ}, a ∈ Icc (A.lo j) (A.hi j) → b ∈ Icc (A.lo j) (A.hi j) →
        L.shadow (A.comp j) a = L.shadow (A.comp j) b →
        A.dir j * a < A.dir j * b → L.curve (A.comp j) a 2 < L.curve (A.comp j) b 2 :=
      fun ha hb he h => A.later_higher j j _ ha _ hb (.inr ⟨rfl, h⟩) he
    have hsu : s ≠ u := fun h => hlt.ne (by rw [h])
    rcases A.dir_eq j with e | e
    · rw [if_neg (by simp [e]; norm_num)]
      refine lt_of_le_of_ne (le_of_not_gt fun h => ?_) hsu
      exact hlt.not_gt (hne hu hs hsh.symm (by rw [e]; linarith))
    · rw [if_pos (by simp [e])]
      refine lt_of_le_of_ne (le_of_not_gt fun h => ?_) hsu.symm
      exact hlt.not_gt (hne hu hs hsh.symm (by rw [e]; linarith))
  · exact absurd (A.later_higher j' j u hu s hs (.inl h) hsh.symm) hlt.not_gt

/-- Ends on a rim whose points stay near places that are apart are carried to the ends over the
same places. -/
theorem IsWindow.exists_rimMotion_near (hw : T.IsWindow c r 0 1) (hT : T.IsFine)
    (hreg : ∀ p ∈ T.carrier, ¬ T.IsCriticalPoint p) {n : ℕ} {e : Fin n → PictureEnd}
    (he : L₀.IsRimList c r e) {δ : ℝ}
    (hapart : ∀ i l, i ≠ l →
      2 * δ ≤ dist ((e i).1 0, (e i).1 1) ((e l).1 0, (e l).1 1))
    (hnear : ∀ p ∈ T.carrier, (p.1 0 - c.1) ^ 2 + (p.1 1 - c.2) ^ 2 = r ^ 2 →
      ∃ i, dist (shadowPoint p) ((e i).1 0, (e i).1 1) < δ)
    (hlast : ∀ i s, L₁.sqDist c i s = r ^ 2 → ∃ l, L₁.shadow i s = ((e l).1 0, (e l).1 1)) :
    ∃ e', L₁.IsRimList c r e' ∧ T.IsRimMotion c r 0 1 e e' ∧
      ∀ i, ((e' i).1 0, (e' i).1 1) = ((e i).1 0, (e i).1 1) := by
  obtain ⟨e', he', hmot, -⟩ := hw.exists_rimMotion_from hT le_rfl zero_le_one le_rfl hT.generic_zero
    hT.generic_one (fun p hp => hreg p hp.1) T.slice_zero T.slice_one he
  refine ⟨e', he', hmot, fun i => ?_⟩
  obtain ⟨-, ξ, hξ, h0, h1, hm⟩ := hmot i
  set Q := fun l => ((e l).1 0, (e l).1 1) with hQ
  have hpos : 0 < δ := by
    obtain ⟨l, hl⟩ := hnear _ (hm 0 (left_mem_Icc.2 zero_le_one)).1
      (hm 0 (left_mem_Icc.2 zero_le_one)).2
    exact dist_nonneg.trans_lt hl
  -- the shadow of the moving end never gets as far as `δ` from its place
  have hd : ∀ τ ∈ Icc (0 : ℝ) 1, dist (shadowPoint (ξ τ, τ)) (Q i) ≠ δ := fun τ hτ hd => by
    obtain ⟨l, hl⟩ := hnear _ (hm τ hτ).1 (hm τ hτ).2
    rcases eq_or_ne i l with rfl | hne
    · exact hl.ne hd
    · have := dist_triangle (Q i) (shadowPoint (ξ τ, τ)) (Q l)
      rw [dist_comm (Q i) (shadowPoint (ξ τ, τ)), hd] at this
      exact (hapart i l hne).not_gt (by linarith)
  have hcont : ContinuousOn (fun τ => dist (shadowPoint (ξ τ, τ)) (Q i)) (Icc 0 1) :=
    continuous_dist.comp_continuousOn
      ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp_continuousOn hξ).prodMk
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp_continuousOn hξ)).prodMk
      continuousOn_const)
  have hlt : dist (shadowPoint (ξ 1, 1)) (Q i) < δ := by
    by_contra hn
    obtain ⟨τ, hτ, hd'⟩ := intermediate_value_Icc zero_le_one hcont
      (show δ ∈ Icc (dist (shadowPoint (ξ 0, 0)) (Q i)) (dist (shadowPoint (ξ 1, 1)) (Q i)) from
        ⟨by simp [shadowPoint, h0, hQ, hpos.le], not_lt.1 hn⟩)
    exact hd τ hτ hd'
  obtain ⟨j, u, hu, -⟩ := he'.1 i
  obtain ⟨l, hl⟩ := hlast j u (by
    have := (hm 1 (right_mem_Icc.2 zero_le_one)).2
    rw [h1, ← hu] at this
    exact this)
  have hsh : shadowPoint (ξ 1, 1) = Q l := by
    rw [h1, ← hu]
    exact hl
  rcases eq_or_ne i l with rfl | hne
  · rw [← h1]
    exact hsh
  · rw [hsh, dist_comm] at hlt
    exact absurd (hapart i l hne) (by linarith [hlt])

end LinkCobordism

end Canon

namespace FloerLinks.LocalMaps

open Canon Canon.LinkCobordism

/-- **The window of a turn motion.**  A turn motion that starts at a link in general position and
ends at a drawn one traces, backwards and shifted a little, a fine window of the disc without
critical points, which carries each end on the rim to the end of the same parameter. -/
theorem exists_turnedWindow {X : Canon.DrawnDiagram} {c : ℝ × ℝ} {r : ℝ} {n : ℕ}
    {e : Fin n → PictureEnd} (hr : 0 < r) (he : X.link.IsRimList c r e)
    {V : Fin X.link.numComponents → ℝ → ℝ} {μ : ℝ → ℝ}
    {G : Fin X.link.numComponents → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hM : X.link.IsTurnMotion c r V μ G) (hfinish : ∀ i, G i 1 = X.link.curve i)
    (hrim : ∀ p : Fin X.link.numComponents × ℝ, X.link.sqDist c p.1 p.2 = r ^ 2 →
      X.link.radialSpeed c p.1 p.2 ≠ 0 ∧
        ∀ q, X.link.shadow p.1 p.2 = X.link.shadow q.1 q.2 → Canon.SameParam p q)
    (hgen₀ : (hM.linkAt 0).IsGeneric) :
    ∃ (T : Canon.LinkCobordism X.link (hM.linkAt 0)) (e' : Fin n → PictureEnd),
      T.IsFine ∧ (∀ q ∈ T.carrier, ¬ T.IsCriticalPoint q) ∧ T.IsWindow c r 0 1 ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, T.IsGenericOver τ (Canon.roundDisc c r)) ∧
      (hM.linkAt 0).IsRimList c r e' ∧ T.IsRimMotion c r 0 1 e e' ∧
      ∀ i j u, X.link.curve j u = (e i).1 → e' i = (G j 0 u, (e i).2) := by
  have hsurf := hM.exists_surface (f := fun τ => 1 - τ) (contDiff_const.sub contDiff_id)
    X.drawing.generic hrim
  rw [sub_self, sub_zero, hM.linkAt_eq hfinish] at hsurf
  obtain ⟨S, hslice, hregS, hgenS, htransS, hinjS⟩ := hsurf
  have hsq : ∀ τ i s, (hM.linkAt τ).sqDist c i s = X.link.sqDist c i s := fun τ i s => by
    show ((G i τ s 0, G i τ s 1).1 - c.1) ^ 2 + ((G i τ s 0, G i τ s 1).2 - c.2) ^ 2 = _
    rw [hM.shadow_eq]
    exact sqDist_turnAbout c _ _
  have hrest : ∀ τ i s, X.link.sqDist c i s = r ^ 2 →
      (hM.linkAt τ).shadow i s = X.link.shadow i s := fun τ i s hd => by
    show (G i τ s 0, G i τ s 1) = _
    rw [hM.shadow_eq, hM.eq_zero i s hd.le, mul_zero, turnAbout_zero]
  have hplace : ∀ i s, X.link.sqDist c i s = r ^ 2 →
      ∃ l, X.link.shadow i s = ((e l).1 0, (e l).1 1) := fun i s hd => by
    obtain ⟨l, hl⟩ := he.2.1 i s hd
    exact ⟨l, by rw [hl]; rfl⟩
  have hrimS : ∀ q ∈ S.carrier, (q.1 0 - c.1) ^ 2 + (q.1 1 - c.2) ^ 2 = r ^ 2 →
      ∃ l, shadowPoint q = ((e l).1 0, (e l).1 1) := fun q hq hqr => by
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 ((hslice q.2 (S.mem_slab q hq)).1.subset
      (show q.1 ∈ {x | (x, q.2) ∈ S.carrier} from hq))
    have hsh : shadowPoint q = (hM.linkAt (1 - q.2)).shadow i s := by
      rw [shadowPoint, ← hs]; rfl
    have hd : X.link.sqDist c i s = r ^ 2 := by
      rw [← hsq (1 - q.2), Canon.Link.sqDist, ← hsh]
      exact hqr
    obtain ⟨l, hl⟩ := hplace i s hd
    exact ⟨l, hsh.trans ((hrest _ i s hd).trans hl)⟩
  obtain ⟨δ, hδ, hapart⟩ : ∃ δ > 0, ∀ i l : Fin n, i ≠ l →
      2 * δ ≤ dist ((e i).1 0, (e i).1 1) ((e l).1 0, (e l).1 1) := by
    have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i l : Fin n, i ≠ l →
        2 * δ ≤ dist ((e i).1 0, (e i).1 1) ((e l).1 0, (e l).1 1) :=
      eventually_all.2 fun i => eventually_all.2 fun l => by
        by_cases h : i = l
        · exact .of_forall fun _ hne => absurd h hne
        have hpos : 0 < dist ((e i).1 0, (e i).1 1) ((e l).1 0, (e l).1 1) :=
          dist_pos.2 fun h' => h (he.injective_shadow hr h')
        exact nhdsWithin_le_nhds (((eventually_le_nhds (half_pos hpos))).mono
          fun _ hx _ => by linarith)
    obtain ⟨δ, h, hδ⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨δ, hδ, h⟩
  set K : Set Canon.SpaceTime := {q | (q.1 0 - c.1) ^ 2 + (q.1 1 - c.2) ^ 2 = r ^ 2 ∧
    ∀ l, δ ≤ dist (shadowPoint q) ((e l).1 0, (e l).1 1)} with hK
  have hKc : IsClosed K := by
    have h : Continuous fun q : Canon.SpaceTime => (q.1 0, q.1 1) := by fun_prop
    have h' : IsClosed
        {q : Canon.SpaceTime | ∀ l, δ ≤ dist (q.1 0, q.1 1) ((e l).1 0, (e l).1 1)} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun l => isClosed_le continuous_const (h.dist continuous_const)
    exact (isClosed_eq (by fun_prop) continuous_const).inter h'
  obtain ⟨T, hfine, hreg, hgen, htrans, hinj, hmiss⟩ := exists_isFine_of_regular_avoiding hKc
    (fun q hq hqK => by
      obtain ⟨l, hl⟩ := hrimS q hq hqK.1
      exact hδ.not_ge ((hqK.2 l).trans_eq (by rw [hl, dist_self])))
    hregS (IsSliceAt.isGenericOver_univ S.slice_zero X.drawing.generic)
    (IsSliceAt.isGenericOver_univ S.slice_one hgen₀) (isClosed_le (by fun_prop) continuous_const)
    hgenS hr htransS hinjS
  have hwin : T.IsWindow c r 0 1 := ⟨hr, zero_lt_one, subset_rfl,
    fun q hq _ _ => hreg q hq, fun q hq _ _ => hreg q hq, htrans, hinj⟩
  obtain ⟨e', he', hmot, hQ⟩ := hwin.exists_rimMotion_near hfine hreg he hapart
    (fun q hq hqr => by
      by_contra hn
      push Not at hn
      exact hmiss q hq ⟨hqr, hn⟩)
    fun i s hd => by
      rw [hsq] at hd
      obtain ⟨l, hl⟩ := hplace i s hd
      exact ⟨l, (hrest 0 i s hd).trans hl⟩
  refine ⟨T, e', hfine, hreg, hwin, hgen, he', hmot, fun i j u hju =>
    Prod.ext ?_ (hmot i).1.symm⟩
  obtain ⟨j', u', hu', -⟩ := he'.1 i
  have hj : X.link.shadow j u = ((e i).1 0, (e i).1 1) := by rw [← hju]; rfl
  have hj' : (hM.linkAt 0).shadow j' u' = ((e i).1 0, (e i).1 1) := by rw [← hQ i, ← hu']; rfl
  obtain ⟨θ, -, -, hθ⟩ := he.2.2
  have hd : X.link.sqDist c j' u' = r ^ 2 := by
    rw [← hsq 0, Canon.Link.sqDist, hj', hθ i]
    exact sqDist_circlePlanePoint c r (θ i)
  rw [hrest 0 j' u' hd, ← hj] at hj'
  rw [← hu']
  exact ((hM.linkAt 0).curve_eq_of_sameParam ((hrim (j', u') hd).2 (j, u) hj')).symm

/-- **The twisted slice.**  A slice with descending arcs over a disc is the first slice of a fine
isotopy window of the disc to one in which the arcs reach a larger rim in slots of the order `p`:
the ends on the smaller rim are carried to themselves, and two legs cross only where their order
changes, then in the order of the arcs. -/
theorem exists_twistedSlice {X : Canon.DrawnDiagram} {c : ℝ × ℝ} {r : ℝ} {m n : ℕ}
    (A : X.link.DescendingArcs c r m) {e : Fin n → PictureEnd} (σ : Fin n ≃ Fin m × Bool)
    (he : X.link.IsRimList c r e)
    (hσ : ∀ i, e i = (X.link.curve (A.comp (σ i).1) (A.endParam (σ i)), (σ i).2))
    (p : Equiv.Perm (Fin n)) :
    ∃ (Y : Canon.DrawnDiagram) (T : Canon.LinkCobordism X.link Y.link) (r₁ : ℝ)
      (B : Y.link.DescendingArcs c r₁ m) (a b : Fin m → ℝ) (e' e₁ : Fin n → PictureEnd),
      r < r₁ ∧ T.IsFine ∧ (∀ q ∈ T.carrier, ¬ T.IsCriticalPoint q) ∧
      T.IsIsotopyWindow c r 0 1 ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, T.IsGenericOver τ (Canon.roundDisc c r)) ∧
      Nonempty (Y.link.DescendingArcs c r m) ∧ B.dir = A.dir ∧
      (∀ j, B.lo j < a j ∧ a j < b j ∧ b j < B.hi j ∧
        Y.link.sqDist c (B.comp j) (a j) = r ^ 2 ∧ Y.link.sqDist c (B.comp j) (b j) = r ^ 2 ∧
        (∀ s ∈ Icc (B.lo j) (a j), Y.link.radialSpeed c (B.comp j) s < 0) ∧
        (∀ s ∈ Icc (b j) (B.hi j), 0 < Y.link.radialSpeed c (B.comp j) s) ∧
        ∀ s ∈ Icc (B.lo j) (B.hi j),
          Y.link.shadow (B.comp j) s ∈ Canon.openRoundDisc c r ↔ s ∈ Ioo (a j) (b j)) ∧
      Y.link.IsRimList c r e' ∧
      (∀ i, e' i = (Y.link.curve (B.comp (σ i).1) (if (σ i).2 then b (σ i).1 else a (σ i).1),
        (σ i).2)) ∧
      T.IsRimMotion c r 0 1 e e' ∧ Y.link.IsRimList c r₁ e₁ ∧
      (∀ i, e₁ (p i) = (Y.link.curve (B.comp (σ i).1) (B.endParam (σ i)), (σ i).2)) ∧
      ∀ i l, i ≠ l → ∀ s ∈ B.legParams a b (σ i), ∀ u ∈ B.legParams a b (σ l),
        Y.link.shadow (B.comp (σ i).1) s = Y.link.shadow (B.comp (σ l).1) u →
          (i < l ↔ p l < p i) ∧ (B.legBelow σ i l = true →
            Y.link.curve (B.comp (σ i).1) s 2 < Y.link.curve (B.comp (σ l).1) u 2) := by
  obtain ⟨r₂, r₁, R, A₂, V, φ, hcomp, hdir, hC, hT₂, hswap⟩ :=
    A.exists_continuingTwist X.drawing.generic σ he hσ p
  obtain ⟨μ, G, hG⟩ := A₂.exists_isLevelledTurn hC (hT₂.lt₁.le.trans hT₂.lt.le) hT₂.lt₂
    hT₂.contDiff hT₂.periodic hT₂.eq_zero
  have hM := hG.isTurnMotion hT₂.contDiff fun i s hd => hT₂.eq_zero i s fun h => hd.not_gt h.1
  have hgen₀ := hG.isGeneric_startLink hC hT₂ X.drawing.generic
  obtain ⟨T, e', hfine, hreg, hwin, hgen, he', hmot, he'σ⟩ :=
    exists_turnedWindow A.radius_pos he hM hG.finish hC.rim_crossed hgen₀
  obtain ⟨A₀⟩ := hG.nonempty_innerArcs hC hT₂
  have hiso : T.IsIsotopyWindow c r 0 1 := by
    refine ⟨hwin, fun q hq => hreg q hq.1,
      IsSliceAt.isSteadilyDescendingOver_of_descendingArcs (T := T) T.slice_zero
        hfine.generic_zero A fun i => ?_,
      IsSliceAt.isSteadilyDescendingOver_of_descendingArcs (T := T) T.slice_one
        hfine.generic_one A₀ fun i => ?_⟩
    · exact (hC.exists_leaves i).imp fun w hw h => hw.not_ge h
    · obtain ⟨w, hw⟩ := hC.exists_leaves i
      exact ⟨w, fun h => hw.not_ge ((hG.sqDist_startLink i w).symm.trans_le h)⟩
  obtain ⟨B, e₁, hBcomp, hBdir, hcore, he₁, he₁σ, hlegs⟩ :=
    hG.exists_orderedArcs hC σ p hT₂ (fun i l hne s hs u hu h => hswap i l hne s hs u hu
      (by rwa [hcomp] at h))
  obtain ⟨D, hD⟩ := hgen₀.exists_isProjectionOf
  obtain ⟨W⟩ := hD.nonempty_drawing
  refine ⟨⟨hG.startLink, D, W⟩, T, r₁, B, A.lo, A.hi, e', e₁, hT₂.lt₁, hfine, hreg, hiso, hgen,
    ⟨A₀⟩, hBdir.trans hdir, hcore, he', fun i => ?_, hmot, he₁, he₁σ, hlegs⟩
  rw [he'σ i (A.comp (σ i).1) (A.endParam (σ i)) (by rw [hσ]), hBcomp, hcomp, hσ]
  rfl

/-- **The twisted slice beside a circle.**  Descending arcs over a disc, beside a circle whose
shadow no other component meets, are the first slice of a fine window of the disc without critical
points to one in which the circle is the same, still met by no other, and the arcs reach a larger
rim in slots of the order `p`, as in `exists_twistedSlice`. -/
theorem exists_twistedSlice_circled {X : Canon.DrawnDiagram} {c : ℝ × ℝ} {r : ℝ} {m n : ℕ}
    (A : X.link.CircledArcs c r m)
    (hfree : ∀ i s u, i ≠ A.circle → X.link.shadow i s ≠ X.link.shadow A.circle u)
    {e : Fin n → PictureEnd} (σ : Fin n ≃ Fin m × Bool)
    (he : (X.link.without A.circle).IsRimList c r e)
    (hσ : ∀ i, e i =
      ((X.link.without A.circle).curve (A.arcs.comp (σ i).1) (A.arcs.endParam (σ i)), (σ i).2))
    (p : Equiv.Perm (Fin n)) :
    ∃ (Y : Canon.DrawnDiagram) (T : Canon.LinkCobordism X.link Y.link) (r₁ : ℝ)
      (B : Y.link.CircledArcs c r₁ m) (a b : Fin m → ℝ) (e' e₁ : Fin n → PictureEnd),
      r < r₁ ∧ T.IsFine ∧ (∀ q ∈ T.carrier, ¬ T.IsCriticalPoint q) ∧ T.IsWindow c r 0 1 ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, T.IsGenericOver τ (Canon.roundDisc c r)) ∧
      Nonempty (Y.link.CircledArcs c r m) ∧
      Y.link.curve B.circle = X.link.curve A.circle ∧
      (∀ i s u, i ≠ B.circle → Y.link.shadow i s ≠ Y.link.shadow B.circle u) ∧
      B.arcs.dir = A.arcs.dir ∧
      (∀ j, B.arcs.lo j < a j ∧ a j < b j ∧ b j < B.arcs.hi j ∧
        (Y.link.without B.circle).sqDist c (B.arcs.comp j) (a j) = r ^ 2 ∧
        (Y.link.without B.circle).sqDist c (B.arcs.comp j) (b j) = r ^ 2 ∧
        (∀ s ∈ Icc (B.arcs.lo j) (a j),
          (Y.link.without B.circle).radialSpeed c (B.arcs.comp j) s < 0) ∧
        (∀ s ∈ Icc (b j) (B.arcs.hi j),
          0 < (Y.link.without B.circle).radialSpeed c (B.arcs.comp j) s) ∧
        ∀ s ∈ Icc (B.arcs.lo j) (B.arcs.hi j),
          (Y.link.without B.circle).shadow (B.arcs.comp j) s ∈ Canon.openRoundDisc c r ↔
            s ∈ Ioo (a j) (b j)) ∧
      (Y.link.without B.circle).IsRimList c r e' ∧
      (∀ i, e' i = ((Y.link.without B.circle).curve (B.arcs.comp (σ i).1)
        (if (σ i).2 then b (σ i).1 else a (σ i).1), (σ i).2)) ∧
      T.IsRimMotion c r 0 1 e e' ∧ (Y.link.without B.circle).IsRimList c r₁ e₁ ∧
      (∀ i, e₁ (p i) = ((Y.link.without B.circle).curve (B.arcs.comp (σ i).1)
        (B.arcs.endParam (σ i)), (σ i).2)) ∧
      ∀ i l, i ≠ l → ∀ s ∈ B.arcs.legParams a b (σ i), ∀ u ∈ B.arcs.legParams a b (σ l),
        (Y.link.without B.circle).shadow (B.arcs.comp (σ i).1) s =
          (Y.link.without B.circle).shadow (B.arcs.comp (σ l).1) u →
          (i < l ↔ p l < p i) ∧ (B.arcs.legBelow σ i l = true →
            (Y.link.without B.circle).curve (B.arcs.comp (σ i).1) s 2 <
              (Y.link.without B.circle).curve (B.arcs.comp (σ l).1) u 2) := by
  set N := X.link.numComponents
  set ι := X.link.withoutIndex A.circle with hι
  have hιinj : Function.Injective ι := X.link.withoutIndex_injective A.circle
  have hιne : ∀ k, ι k ≠ A.circle := X.link.withoutIndex_ne A.circle
  have hall : ∀ i, i = A.circle ∨ ∃ k, ι k = i := fun i =>
    (em (i = A.circle)).imp id X.link.exists_withoutIndex
  obtain ⟨r₂, r₁, R, A₂, V', φ, hcomp, hdir, hC, hT₂, hswap⟩ :=
    A.arcs.exists_continuingTwist X.drawing.generic.sublink σ he hσ p
  obtain ⟨μ, G', hG⟩ := A₂.exists_isLevelledTurn hC (hT₂.lt₁.le.trans hT₂.lt.le) hT₂.lt₂
    hT₂.contDiff hT₂.periodic hT₂.eq_zero
  -- the turn with the circle at rest
  obtain ⟨V, rfl, hVc⟩ : ∃ V : Fin N → ℝ → ℝ, V' = (fun k => V (ι k)) ∧ V A.circle = 0 :=
    ⟨Function.extend ι V' 0, funext fun k => (hιinj.extend_apply _ _ k).symm,
      Function.extend_apply' _ _ _ fun ⟨k, hk⟩ => hιne k hk⟩
  obtain ⟨G, rfl, hGc⟩ : ∃ G : Fin N → ℝ → ℝ → EuclideanSpace ℝ (Fin 3),
      G' = (fun k => G (ι k)) ∧ G A.circle = fun _ => X.link.curve A.circle :=
    ⟨Function.extend ι G' fun i _ => X.link.curve i,
      funext fun k => (hιinj.extend_apply _ _ k).symm,
      Function.extend_apply' _ _ _ fun ⟨k, hk⟩ => hιne k hk⟩
  -- the circle never meets the others
  have hsep : ∀ τ k s u,
      (G (ι k) τ s 0, G (ι k) τ s 1) ≠ (G A.circle τ u 0, G A.circle τ u 1) := fun τ k s u h => by
    rw [hGc] at h
    have hd : X.link.sqDist c (ι k) s = X.link.sqDist c A.circle u :=
      ((sqDist_turnAbout c _ _).symm.trans (congrArg (fun P : ℝ × ℝ =>
        (P.1 - c.1) ^ 2 + (P.2 - c.2) ^ 2) ((hG.shadow_eq k τ s).symm.trans h)))
    have hV : V (ι k) s = 0 := hT₂.eq_zero k s fun hmem =>
      lt_asymm (hmem.1.trans_eq hd) (A.mem_open u)
    have h' := (hG.shadow_eq k τ s).symm.trans h
    rw [hV, mul_zero, turnAbout_zero] at h'
    exact hfree (ι k) s u (hιne k) h'
  have hM : X.link.IsTurnMotion c r V μ G := by
    refine ⟨fun i => ?_, fun i τ => ?_, fun i τ t => ?_, fun i j τ t t' h => ?_, fun i => ?_,
      fun i τ s => ?_, fun i s hd => ?_⟩
    · rcases hall i with rfl | ⟨k, rfl⟩
      · rw [hGc]
        exact (X.link.smooth A.circle).comp contDiff_snd
      · exact hG.contDiff k
    · rcases hall i with rfl | ⟨k, rfl⟩
      · rw [hGc]
        exact X.link.periodic A.circle
      · exact hG.periodic k τ
    · rcases hall i with rfl | ⟨k, rfl⟩
      · rw [hGc]
        exact X.link.deriv_ne_zero A.circle t
      · exact hG.deriv_ne_zero k τ t
    · rcases hall i with rfl | ⟨k, rfl⟩ <;> rcases hall j with rfl | ⟨l, rfl⟩
      · rw [hGc] at h
        exact X.link.eq_imp _ _ t t' h
      · exact absurd (by rw [h]) (hsep τ l t' t)
      · exact absurd (by rw [h]) (hsep τ k t t')
      · exact (hG.eq_imp k l τ t t' h).imp (congrArg ι) id
    · rcases hall i with rfl | ⟨k, rfl⟩
      · rw [hVc]
        exact contDiff_const
      · exact hT₂.contDiff k
    · rcases hall i with rfl | ⟨k, rfl⟩
      · rw [hGc, hVc, Pi.zero_apply, mul_zero, turnAbout_zero]
        rfl
      · exact hG.shadow_eq k τ s
    · rcases hall i with rfl | ⟨k, rfl⟩
      · rw [hVc, Pi.zero_apply]
      · exact hT₂.eq_zero k s fun h => hd.not_gt h.1
  have hfinish : ∀ i, G i 1 = X.link.curve i := fun i => by
    rcases hall i with rfl | ⟨k, rfl⟩
    · rw [hGc]
    · exact hG.finish k
  have hin : ∀ s, X.link.sqDist c A.circle s < r ^ 2 := A.mem_open
  have hrim : ∀ q : Fin N × ℝ, X.link.sqDist c q.1 q.2 = r ^ 2 →
      X.link.radialSpeed c q.1 q.2 ≠ 0 ∧
        ∀ q', X.link.shadow q.1 q.2 = X.link.shadow q'.1 q'.2 → Canon.SameParam q q' := by
    rintro ⟨i, s⟩ hd
    rcases hall i with rfl | ⟨k, rfl⟩
    · exact absurd hd (hin s).ne
    refine ⟨(hC.rim_crossed (k, s) hd).1, ?_⟩
    rintro ⟨i', u⟩ hq
    rcases hall i' with rfl | ⟨l, rfl⟩
    · refine absurd ?_ (hin u).ne
      rw [Canon.Link.sqDist, ← hq]
      exact hd
    · exact ((hC.rim_crossed (k, s) hd).2 (l, u) hq).imp (congrArg ι) id
  -- the link at the start
  set L₀ := hM.linkAt 0 with hL₀
  have hgenB : hG.startLink.IsGeneric :=
    hG.isGeneric_startLink hC hT₂ X.drawing.generic.sublink
  have hsh₀ : ∀ s, L₀.shadow A.circle s = X.link.shadow A.circle s := fun s => by
    show (G A.circle 0 s 0, G A.circle 0 s 1) = _
    rw [hGc]
    rfl
  have hkind : ∀ u v : Fin N × ℝ, L₀.shadow u.1 u.2 = L₀.shadow v.1 v.2 →
      (u.1 = A.circle ∧ v.1 = A.circle) ∨ ∃ k l, ι k = u.1 ∧ ι l = v.1 := by
    rintro ⟨i, s⟩ ⟨j, u⟩ h
    rcases hall i with rfl | ⟨k, rfl⟩ <;> rcases hall j with rfl | ⟨l, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact absurd h.symm (hsep 0 l u s)
    · exact absurd h (hsep 0 k s u)
    · exact .inr ⟨k, l, rfl, rfl⟩
  have hgen₀ : L₀.IsGeneric := by
    refine ⟨fun i t => ?_, fun u v w hu hv hw h₁ h₂ => ?_, fun u v hu hv hne h => ?_⟩
    · rcases hall i with rfl | ⟨k, rfl⟩
      · show deriv (L₀.shadow A.circle) t ≠ 0
        rw [funext hsh₀]
        exact X.drawing.generic.immersed A.circle t
      · exact hgenB.immersed k t
    · obtain ⟨i, s⟩ := u
      obtain ⟨j, x⟩ := v
      obtain ⟨l, y⟩ := w
      rcases hkind _ _ h₁ with ⟨rfl, rfl⟩ | ⟨k, k', rfl, rfl⟩
      · rcases hkind _ _ h₂ with ⟨-, rfl⟩ | ⟨k, -, hk, -⟩
        · rw [hsh₀, hsh₀] at h₁ h₂
          exact X.drawing.generic.double (A.circle, s) (A.circle, x) (A.circle, y) hu hv hw h₁ h₂
        · exact absurd hk (hιne k)
      · rcases hkind _ _ h₂ with ⟨hk, -⟩ | ⟨-, k'', -, rfl⟩
        · exact absurd hk (hιne k)
        · have hP : Function.Injective (Prod.map ι (id : ℝ → ℝ)) :=
            hιinj.prodMap Function.injective_id
          exact (hgenB.double (k, s) (k', x) (k'', y) hu hv hw h₁ h₂).imp (congrArg (Prod.map ι id))
            (Or.imp (congrArg (Prod.map ι id)) (congrArg (Prod.map ι id)))
    · obtain ⟨i, s⟩ := u
      obtain ⟨j, x⟩ := v
      rcases hkind _ _ h with ⟨rfl, rfl⟩ | ⟨k, k', rfl, rfl⟩
      · show Canon.Link.planeCross (deriv (L₀.shadow A.circle) s)
          (deriv (L₀.shadow A.circle) x) ≠ 0
        rw [hsh₀, hsh₀] at h
        rw [funext hsh₀]
        exact X.drawing.generic.transverse (A.circle, s) (A.circle, x) hu hv hne h
      · exact hgenB.transverse (k, s) (k', x) hu hv
          (fun e => hne (congrArg (Prod.map ι id) e)) h
  obtain ⟨T, e', hfine, hreg, hwin, hgen, he', hmot, he'σ⟩ :=
    exists_turnedWindow A.radius_pos ((Canon.Link.isRimList_without_iff fun s => (hin s).ne).1 he)
      hM hfinish hrim hgen₀
  obtain ⟨A₀⟩ := hG.nonempty_innerArcs hC hT₂
  obtain ⟨B, e₁, hBcomp, hBdir, hcore, he₁, he₁σ, hlegs⟩ :=
    hG.exists_orderedArcs hC σ p hT₂ (fun i l hne s hs u hu h => hswap i l hne s hs u hu
      (by rwa [hcomp] at h))
  -- the circle over a disc not smaller
  let circled : ∀ {ρ : ℝ}, r ≤ ρ → (L₀.without A.circle).DescendingArcs c ρ m →
      L₀.CircledArcs c ρ m := fun {ρ} hρ B' =>
    { circle := A.circle, arcs := B', base := A.base, dir := A.dir, pos := 0
      dir_eq := A.dir_eq
      mem_open := fun s => by
        rw [hsh₀]
        exact (hin s).trans_le (pow_le_pow_left₀ A.radius_pos.le hρ 2)
      base_immersed := by
        rw [funext hsh₀]
        exact A.base_immersed
      later_higher := fun s hs u hu hsu h hne => by
        rw [hsh₀, hsh₀] at h
        show G A.circle 0 _ 2 < G A.circle 0 _ 2
        rw [hGc]
        exact A.later_higher s hs u hu hsu h hne
      steady := fun s hs => by
        show _ ∨ 0 < A.dir * deriv (fun t => G A.circle 0 t 2) _
        rw [funext hsh₀, hGc]
        exact A.steady s hs
      below := fun j s _ u h => absurd h (hsep 0 _ s u) }
  obtain ⟨D, hD⟩ := hgen₀.exists_isProjectionOf
  obtain ⟨W⟩ := hD.nonempty_drawing
  refine ⟨⟨L₀, D, W⟩, T, r₁, circled hT₂.lt₁.le B, A.arcs.lo, A.arcs.hi, e', e₁, hT₂.lt₁, hfine,
    hreg, hwin, hgen, ⟨circled le_rfl A₀⟩, congrFun hGc 0, fun i s u hi => ?_, hBdir.trans hdir,
    hcore, (Canon.Link.isRimList_without_iff fun s => ?_).2 he', fun i => ?_, hmot, he₁, he₁σ,
    hlegs⟩
  · obtain ⟨k, rfl⟩ := (hall i).resolve_left hi
    exact hsep 0 k s u
  · show L₀.sqDist c A.circle s ≠ r ^ 2
    rw [Canon.Link.sqDist, hsh₀]
    exact (hin s).ne
  · rw [he'σ i (ι (A.arcs.comp (σ i).1)) (A.arcs.endParam (σ i)) (by rw [hσ]; rfl), hσ]
    show _ = (G (ι (B.comp (σ i).1)) 0 _, _)
    rw [hBcomp, hcomp]
    rfl

end FloerLinks.LocalMaps

end
