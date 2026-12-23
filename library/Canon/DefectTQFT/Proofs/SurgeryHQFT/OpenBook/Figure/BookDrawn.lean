/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Cells
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Colours
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.DrawnBook
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Stages.Layering
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.Map

/-!
# The timed system of a run is drawn by the straight coordinates

A homeomorphism of an open book that moves the tetrahedra of the layering of a closed run over
their windows, and the middles of their faces to the times of the faces, carries the system of
the layering to one drawn by the straight coordinates as the straight picture of the flips.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Layering.exists_partner_upperFace`: the face glued to an upper
  one.
* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.isDrawn_of_isTimed`: the drawn system.
-/

open Set Filter Topology RibbonGraphB
open scoped Manifold ContDiff
open DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
  (Ordered Flip Schedule InSpan IsCovering after after_nil renameTri)

universe w' v'

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Layering

variable {Y : Type} [TopologicalSpace Y] {U : Set Y} {μ : Y → Y} (L : Layering Y U μ)

/-- **An upper face is glued to the next lower face at its triangle**, or, being the last one, to
the first one at the image. -/
theorem exists_partner_upperFace (k : Fin L.flips) (b : Bool) :
    ∃ (m : Fin L.flips) (b' : Bool),
      L.partner (k, upperFace (L.order k) b) = (m, lowerFace (L.order m) b') ∧
      ((k < m ∧ L.pair m b' = L.pair k b ∧
          ∀ q : Fin L.flips, k < q → q < m → L.Keeps q (L.pair k b)) ∨
        (L.pair m b' = L.closing (L.pair k b) ∧
          (∀ q : Fin L.flips, k < q → L.Keeps q (L.pair k b)) ∧
          ∀ q : Fin L.flips, q < m → L.Keeps q (L.pair m b'))) := by
  classical
  have hfirst : ∀ {j : ℕ} {i}, (∃ m : Fin L.flips, j ≤ m.1 ∧ ¬ L.Keeps m i) →
      ∃ (m : Fin L.flips) (b' : Bool), j ≤ m.1 ∧ L.pair m b' = i ∧
        ∀ q : Fin L.flips, j ≤ q.1 → q < m → L.Keeps q i := fun {j i} hex => by
    set s := Finset.univ.filter fun m : Fin L.flips => j ≤ m.1 ∧ ¬ L.Keeps m i
    have hs : s.Nonempty := hex.imp fun m hm => by simpa [s] using hm
    have hm := Finset.min'_mem s hs
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    obtain ⟨b', hb'⟩ := not_forall_not.1 hm.2
    refine ⟨_, b', hm.1, hb', fun q hq hlt => ?_⟩
    by_contra hn
    exact (Finset.min'_le s q (by simpa [s] using ⟨hq, hn⟩)).not_gt hlt
  by_cases hnx : ∃ m : Fin L.flips, k.1 + 1 ≤ m.1 ∧ ¬ L.Keeps m (L.pair k b)
  · obtain ⟨m, b', hkm, he, hkeep⟩ := hfirst hnx
    have hkeep' : ∀ q : Fin L.flips, k < q → q < m → L.Keeps q (L.pair k b) :=
      fun q h₁ h₂ => hkeep q (Nat.succ_le_of_lt h₁) h₂
    exact ⟨m, b', L.partner_upperFace (Fin.lt_def.2 hkm) he hkeep',
      Or.inl ⟨Fin.lt_def.2 hkm, he, hkeep'⟩⟩
  · simp only [not_exists, not_and, not_not] at hnx
    obtain ⟨m, b', -, he, hkeep⟩ := hfirst (j := 0) (i := L.closing (L.pair k b))
      ((L.exists_not_keeps _).imp fun m hm => ⟨Nat.zero_le _, hm⟩)
    have hlast : ∀ q : Fin L.flips, k < q → L.Keeps q (L.pair k b) :=
      fun q h₁ => hnx q (Nat.succ_le_of_lt h₁)
    have hkeep' : ∀ q : Fin L.flips, q < m → L.Keeps q (L.pair m b') := fun q hq =>
      he ▸ hkeep q (Nat.zero_le _) hq
    exact ⟨m, b', L.partner_upperFace_closing he hlast hkeep', Or.inr ⟨he, hlast, hkeep'⟩⟩

theorem isUpperFace_lowerFace (k : Fin L.flips) (b : Bool) :
    L.isUpperFace (k, lowerFace (L.order k) b) = false := by
  cases b <;> simp [isUpperFace, lowerFace, DualModel.isUpper]

theorem isUpperFace_upperFace (k : Fin L.flips) (b : Bool) :
    L.isUpperFace (k, upperFace (L.order k) b) = true := by
  cases b <;> simp [isUpperFace, upperFace, DualModel.isUpper]

end DefectTQFT.SurgeryHQFT.OpenBook.Layering

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

open TetraSystem (faceWeights)

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G}
  {M : Type} [TopologicalSpace M] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [ChartedSpace H M]
  [IsManifold J ∞ M] {o : Manifold.Orientation J M} {g : C(M, X)}
  {n : ℕ} {w W : List (Fin (n - 1) × Bool)} {t : Fin n → G}
  {d : ReshetikhinTuraev.Component w → G} (P : Presentation φ w t d o g)
  {N : ℕ} {T : Fin N → Ordered (Vertex n)} {l : List (Flip (Vertex n) N)}
  (hr : Schedule W T l) (hc : IsCovering T l)
  {μ : page n → page n} (hμ : ∀ p, μ p = pageMonodromy W (hr.isotopy (1, p)))
  {σ : Equiv.Perm (Fin N)}
  (hclose : ∀ i, T (σ i) = renameTri (rename (Braid.strandPerm W)) (after T l i))
  {Cs : Fin (hr.layering hc hμ σ hclose).flips → Set (page n)} {h : ℕ → page n → ℝ}
  (hh : IsHeights (fun k => (hr.layering hc hμ σ hclose).quad k '' innerSquare) Cs h)

/-- An upper face and the face glued to it are one strand, through the seam or not. -/
theorem eventually_partner_upperFace (k : Fin l.length) (b : Bool) (a' : Fin l.length × Fin 4)
    (ha : ((hr.layering hc hμ σ hclose).withHeights hh).partner (k, upperFace l[k.1].order b) =
      a') :
    let L := (hr.layering hc hμ σ hclose).withHeights hh
    let a : Fin l.length × Fin 4 := (k, upperFace l[k.1].order b)
    let Ψ := bookChart P.quot W hr.time
    let c := centres W ∘ hr.time
    sense l[a'.1.1] a'.2 = 1 ∧ ∀ᶠ z in 𝓝 (0 : ℝ × ℝ × ℝ),
      Ψ (laneMap c (faceCorners l[a.1.1] a.2) (z.1, z.2.1, L.faceLevel a + z.2.2)) =
        Ψ (laneMap c (faceCorners l[a'.1.1] a'.2) (z.1, z.2.1, L.faceLevel a' + z.2.2)) := by
  intro L a Ψ c
  have hvalid : ∀ m : Fin l.length, l[m.1].Valid (after T (l.take m.1)) :=
    fun m => hr.valid m.isLt
  obtain ⟨m, b', hm, hcase⟩ := L.exists_partner_upperFace k b
  obtain rfl : a' = (m, lowerFace (L.order m) b') := ha.symm.trans hm
  refine ⟨sense_lowerFace _ _, ?_⟩
  rcases hcase with ⟨hkm, he, hkeep⟩ | ⟨he, hlast, hfirst⟩
  · have htab : l[m.1].lower b' = l[k.1].upper b := by
      have h₁ := after_eq_lower hvalid m b' le_rfl fun q _ _ h₁ h₂ => absurd h₂ h₁.not_gt
      have h₂ := after_eq_upper hvalid k b (Fin.lt_def.1 hkm) m.isLt.le
        fun q hq b'' h₁ h₂ => hkeep ⟨q, hq⟩ h₁ h₂ b''
      rw [← h₁, ← h₂]
      exact congrArg _ he
    refine Eventually.of_forall fun z => ?_
    rw [show L.faceLevel a = _ from L.faceLevel_next hkm he hkeep]
    show Ψ (laneMap c (l[k.1].upper b).1 _) = Ψ (laneMap c (l[m.1].lower b').1 _)
    rw [htab]
  · have hup : after T l (l[k.1].pair b) = l[k.1].upper b := by
      have h₂ := after_eq_upper hvalid k b k.isLt le_rfl fun q hq b'' h₁ _ =>
        hlast ⟨q, hq⟩ h₁ b''
      rwa [List.take_length] at h₂
    have hlow : T (σ (l[k.1].pair b)) = l[m.1].lower b' := by
      have h₁ := after_eq_lower hvalid m b' (Nat.zero_le _) fun q hq b'' _ h₂ =>
        hfirst ⟨q, hq⟩ h₂ b''
      rw [List.take_zero, after_nil] at h₁
      exact (congrArg T he.symm).trans h₁
    have hs := eventually_seam P hr hclose (l[k.1].pair b)
    rw [hup, hlow] at hs
    rw [show L.faceLevel a = 1 from L.faceLevel_last k b hlast,
      show L.faceLevel (m, lowerFace (L.order m) b') = 0 from L.faceLevel_first m b' hfirst]
    exact hs

variable (hW : ∀ z, monodromy W z = monodromy w z) [T2Space M]
  {f : C(page n × Icc (0 : ℝ) 1, M)} (hf : IsBookMap (innerPage n) μ f)
  (hfq : ∀ (y : page n) (s : Icc (0 : ℝ) 1), f (y, s) = P.quot (hr.isotopy (s, y), s))
  {B B' : Set M} {i : M ≃ₜ M} {hi : i '' ∅ = B'} {e : M ≃ₜ M} {he : e '' B' = B}
  {S : Fin l.length → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {δ : Fin l.length → ℝ}
  {τ : Fin l.length × Fin 4 → ℝ × ℝ × ℝ → ℝ} {r : Fin l.length × Fin 4 → ℝ}

omit [T2Space M] in
/-- The levels of the faces are in the spans of their sides of the windows. -/
theorem faceLevel_mem_span
    (hT : ∀ a, ((hr.layering hc hμ σ hclose).withHeights hh).faceLevel a ∈
      bif ((hr.layering hc hμ σ hclose).withHeights hh).isUpperFace a
      then Icc ((((a.1 : ℕ) : ℝ) + 1) / l.length) 1 else Icc (0 : ℝ) ((a.1 : ℕ) / l.length))
    (a : Fin l.length × Fin 4) :
    let L := (hr.layering hc hμ σ hclose).withHeights hh
    if sense l[a.1.1] a.2 = 1 then L.faceLevel a ∈ Icc (0 : ℝ) ((a.1 : ℕ) / l.length)
    else L.faceLevel a ∈ Icc ((((a.1 : ℕ) : ℝ) + 1) / l.length) 1 := by
  intro L
  obtain ⟨k, j⟩ := a
  rcases eq_lowerFace_or_eq_upperFace l[k.1].order j with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · have h := hT (k, lowerFace l[k.1].order b)
    have e : L.isUpperFace (k, lowerFace l[k.1].order b) = false := L.isUpperFace_lowerFace k b
    rw [e, cond_false] at h
    rw [if_pos (sense_lowerFace _ _)]
    exact h
  · have h := hT (k, upperFace l[k.1].order b)
    have e : L.isUpperFace (k, upperFace l[k.1].order b) = true := L.isUpperFace_upperFace k b
    rw [e, cond_true] at h
    rw [sense_upperFace, if_neg (by norm_num)]
    exact h

omit [T2Space M] in
/-- Two faces that follow each other at a triangle have one level. -/
theorem faceLevel_follow (k k' : Fin l.length) (b b' : Bool) (hlt : k.1 < k'.1)
    (e : l[k'.1].pair b' = l[k.1].pair b)
    (h : ∀ m (hm : m < l.length) b'', k.1 < m → m < k'.1 → l[m].pair b'' ≠ l[k.1].pair b) :
    let L := (hr.layering hc hμ σ hclose).withHeights hh
    L.faceLevel (k, upperFace l[k.1].order b) = L.faceLevel (k', lowerFace l[k'.1].order b') :=
  ((hr.layering hc hμ σ hclose).withHeights hh).faceLevel_next (Fin.lt_def.2 hlt) e
    fun m h₁ h₂ b'' => h m m.isLt b'' h₁ h₂

omit [T2Space M] in
include hW hfq in
/-- In the window of a flip a point over its fibre is that of its straight image. -/
theorem bookMap_cellPoint (k : Fin l.length) (hδ : IsStraightening (slope (hr.ratios k)) (δ k) (S k))
    {p : ℝ × ℝ × ℝ} (hp : p ∈ DualModel.openTetrahedron)
    (hin : proj l[k.1].order (hr.ratios k) (fibrePoint l[k.1].order (S k (slot l[k.1].order p))) ∈
      innerSquare) :
    f (hr.quad k (proj l[k.1].order (hr.ratios k)
        (fibrePoint l[k.1].order (S k (slot l[k.1].order p)))),
      projIcc 0 1 zero_le_one (windowTime l.length k.1 (S k (slot l[k.1].order p)))) =
      bookChart P.quot W hr.time (spider ((centres W ∘ hr.time) (((k.1 : ℝ) + 1 / 2) / l.length))
        l[k.1] (S k) l.length k.1 p) := by
  have hq := quot_one P hW
  have hv := hδ.bijOn.mapsTo (slot_mem_solid l[k.1].order fun i => (hp i).le)
  obtain ⟨ht, ht₀, ht₁⟩ := abs_windowTime_sub_le k hv
  have ht' := ht.trans (show (1 : ℝ) / 200 ≤ 1 / 10 by norm_num)
  have hquad := (bookChart_quad hr hq k
    (t := ⟨windowTime l.length k.1 _, ht₀.le, ht₁.le⟩) ht' hin).2
  rw [sum_fibrePoint_smul _ _ hv,
    show centres W (hr.time _) = _ from centres_time_of_window hr k ht',
    ← centres_time_middle hr k] at hquad
  rw [projIcc_of_mem zero_le_one ⟨ht₀.le, ht₁.le⟩, hfq]
  exact hquad

omit [T2Space M] in
include hW hfq in
/-- In the span of a table a point of one of its triangles is that of its strand coordinates. -/
theorem bookMap_tri {p : ℕ} (hp : p ≤ l.length) (i : Fin N) {s : ℝ} (hspan : InSpan l.length p s)
    (hs : s ∈ Icc (0 : ℝ) 1) {u v : ℝ} (q : stdSimplex ℝ (Fin 3))
    (hq' : (q : Fin 3 → ℝ) = faceWeights u v) (hpos : ∀ m, 0 < q m) :
    f (hr.tri p i q, projIcc 0 1 zero_le_one s) =
      bookChart P.quot W hr.time
        (laneMap (centres W ∘ hr.time) (after T (l.take p) i).1 (u, v, s)) := by
  rw [projIcc_of_mem zero_le_one hs, hfq]
  refine (laneChart_tri hr (quot_one P hW) hp (t := ⟨s, hs⟩) hspan i hpos).trans ?_
  rw [show q 0 = faceWeights u v 0 from congrFun hq' 0,
    show q 1 = faceWeights u v 1 from congrFun hq' 1]
  simp [laneChart, laneMap, faceWeights]

omit [T2Space M] in
include hW hfq in
/-- **Next to a face** the book is the coordinates about its strand. -/
theorem bookMap_face
    (hmem : ∀ a : Fin l.length × Fin 4,
      let L := (hr.layering hc hμ σ hclose).withHeights hh
      if sense l[a.1.1] a.2 = 1 then L.faceLevel a ∈ Icc (0 : ℝ) ((a.1 : ℕ) / l.length)
      else L.faceLevel a ∈ Icc ((((a.1 : ℕ) : ℝ) + 1) / l.length) 1)
    (k : Fin l.length) (j : Fin 4) {s u v : ℝ} (q : stdSimplex ℝ (Fin 3))
    (hq' : (q : Fin 3 → ℝ) = faceWeights u v) (hpos : ∀ m, 0 < q m)
    (hs : s ∈ bif ((hr.layering hc hμ σ hclose).withHeights hh).isUpperFace (k, j)
      then Icc (((k : ℕ) + 1 / 2 - MoveBall.rate) / l.length)
        (((hr.layering hc hμ σ hclose).withHeights hh).faceLevel (k, j))
      else Icc (((hr.layering hc hμ σ hclose).withHeights hh).faceLevel (k, j))
        (((k : ℕ) + 1 / 2 + MoveBall.rate) / l.length)) :
    let L := (hr.layering hc hμ σ hclose).withHeights hh
    f (L.tri (L.stageOf (k, j)).1 (L.stageOf (k, j)).2 q, projIcc 0 1 zero_le_one s) =
      bookChart P.quot W hr.time
        (laneMap (centres W ∘ hr.time) (faceCorners l[k.1] j) (u, v, s)) := by
  intro L
  have hvalid : ∀ m : Fin l.length, l[m.1].Valid (after T (l.take m.1)) :=
    fun m => hr.valid m.isLt
  have hF : (0 : ℝ) < l.length := Nat.cast_pos.2 k.pos
  have hrate : MoveBall.rate ≤ 1 / 10 := by norm_num [MoveBall.rate]
  have hlev := hmem (k, j)
  rcases eq_lowerFace_or_eq_upperFace l[k.1].order j with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · have e : L.isUpperFace (k, lowerFace l[k.1].order b) = false := L.isUpperFace_lowerFace k b
    rw [e, cond_false] at hs
    rw [if_pos (sense_lowerFace _ _)] at hlev
    have hhi := (le_div_iff₀ hF).1 hs.2
    obtain ⟨p, hp, hspan, htab, hkeep⟩ := exists_table_lower (idx' := Equiv.refl _) hmem
      (faceLevel_follow hr hc hμ hclose hh) hvalid k b hs.1 (by
        show (l.length : ℝ) * s ≤ (k.1 : ℝ) + 3 / 5
        linarith)
    have hk : (k.1 : ℝ) + 1 ≤ l.length := by exact_mod_cast k.isLt
    have hst : L.stageOf (k, lowerFace l[k.1].order b) = ((k : ℕ), L.pair k b) :=
      L.stageOf_lowerFace k b
    have htri : L.tri p (L.pair k b) = L.tri k (L.pair k b) :=
      (L.stable_of_keeps (i := L.pair k b) hp k.isLt.le
        fun m h₁ h₂ b' => hkeep m m.isLt b' h₁ h₂).1
    rw [hst, ← htri]
    refine (bookMap_tri P hr hW hfq (hp.trans k.isLt.le) (l[k.1].pair b) hspan
      ⟨hlev.1.trans hs.1, hs.2.trans ((div_le_one hF).2 (by linarith))⟩ q hq' hpos).trans ?_
    rw [show after T (l.take p) (l[k.1].pair b) = l[k.1].lower b from htab]
    rfl
  · have e : L.isUpperFace (k, upperFace l[k.1].order b) = true := L.isUpperFace_upperFace k b
    rw [e, cond_true] at hs
    rw [sense_upperFace, if_neg (by norm_num)] at hlev
    have hlo := (div_le_iff₀ hF).1 hs.1
    obtain ⟨p, hkp, hp, hspan, htab, hkeep⟩ := exists_table_upper (idx' := Equiv.refl _) hmem
      (faceLevel_follow hr hc hμ hclose hh) hvalid k b hs.2 (by
        show (k.1 : ℝ) + 2 / 5 ≤ (l.length : ℝ) * s
        linarith)
    have hst : L.stageOf (k, upperFace l[k.1].order b) = ((k : ℕ) + 1, L.pair k b) :=
      L.stageOf_upperFace k b
    have htri : L.tri (k + 1) (L.pair k b) = L.tri p (L.pair k b) :=
      (L.stable_of_keeps (i := L.pair k b) (Nat.succ_le_of_lt hkp) hp
        fun m h₁ h₂ b' => hkeep m m.isLt b' h₁ h₂).1
    rw [hst, htri]
    refine (bookMap_tri P hr hW hfq hp (l[k.1].pair b) hspan
      ⟨(div_nonneg (by linarith [(Nat.cast_nonneg k.1 : (0 : ℝ) ≤ k.1)]) hF.le).trans hs.1,
        hs.2.trans hlev.2⟩ q hq' hpos).trans ?_
    rw [show after T (l.take p) (l[k.1].pair b) = l[k.1].upper b from htab]
    rfl

omit [T2Space M] in
/-- The glued faces are a lower and an upper one of one strand. -/
theorem eventually_partner (hf' : IsBookMap (innerPage n) μ f)
    (a a' : Fin l.length × Fin 4)
    (ha : ((hr.layering hc hμ σ hclose).withHeights hh).partner a = a') :
    let L := (hr.layering hc hμ σ hclose).withHeights hh
    let Ψ := bookChart P.quot W hr.time
    let c := centres W ∘ hr.time
    sense l[a.1.1] a.2 = -sense l[a'.1.1] a'.2 ∧ ∀ᶠ z in 𝓝 (0 : ℝ × ℝ × ℝ),
      Ψ (laneMap c (faceCorners l[a.1.1] a.2) (z.1, z.2.1, L.faceLevel a + z.2.2)) =
        Ψ (laneMap c (faceCorners l[a'.1.1] a'.2) (z.1, z.2.1, L.faceLevel a' + z.2.2)) := by
  intro L Ψ c
  obtain ⟨k, j⟩ := a
  have hup := fun k b a' => eventually_partner_upperFace P hr hc hμ hclose hh k b a'
  rcases eq_lowerFace_or_eq_upperFace l[k.1].order j with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · have hlow : L.IsLower (k, lowerFace l[k.1].order b) := ⟨b, rfl⟩
    have hn : ¬ L.IsLower a' := fun h => (L.partner_spec _).2.2.1 (ha.symm ▸ h) hlow
    obtain ⟨k', j'⟩ := a'
    obtain ⟨b', rfl⟩ : ∃ b', j' = upperFace l[k'.1].order b' :=
      (eq_lowerFace_or_eq_upperFace l[k'.1].order j').resolve_left hn
    obtain ⟨h₁, h₂⟩ := hup k' b' _ (ha ▸ L.partner_partner hf' _)
    refine ⟨?_, h₂.mono fun z hz => hz.symm⟩
    show sense l[k.1] (lowerFace l[k.1].order b) = -sense l[k'.1] (upperFace l[k'.1].order b')
    rw [sense_lowerFace, sense_upperFace, neg_neg]
  · obtain ⟨h₁, h₂⟩ := hup k b a' ha
    refine ⟨?_, h₂⟩
    rw [h₁]
    exact sense_upperFace _ _

include hW hfq in
/-- **The system of a layering carried by a timed homeomorphism is drawn** by the straight
coordinates as the straight picture of the flips. -/
theorem isDrawn_of_isTimed
    (hT : ((hr.layering hc hμ σ hclose).withHeights hh).IsTimed hf S e τ r)
    (hS : ∀ k, IsStraightening (slope (hr.ratios k)) (δ k) (S k)) (hid : ∀ y, i y = y) :
    IsDrawn (((((hr.layering hc hμ σ hclose).withHeights hh).system hf).map i hi).map e he)
      (bookChart P.quot W hr.time) (centres W ∘ hr.time) l S (Equiv.refl (Fin l.length)) τ
      ((hr.layering hc hμ σ hclose).withHeights hh).faceLevel r := by
  have hchart : ∀ k p,
      (((((hr.layering hc hμ σ hclose).withHeights hh).system hf).map i hi).map e he).chart k p =
        e ((((hr.layering hc hμ σ hclose).withHeights hh).system hf).chart k p) := fun k p =>
    (TetraSystem.chart_map _ e he k p).trans
      (congrArg e ((TetraSystem.chart_map _ i hi k p).trans (hid _)))
  have hmem := faceLevel_mem_span hr hc hμ hclose hh hT.level_mem
  refine ⟨fun k => rfl, hT.reach, fun k p hp hne => ?_, fun a s hs => ?_, hT.contDiffAt_time,
    hT.deriv_time, hT.time_near, hT.time_reach, hmem,
    fun k b h => ((hr.layering hc hμ σ hclose).withHeights hh).faceLevel_first k b
      fun m hm b' => h m hm b',
    fun k b h => ((hr.layering hc hμ σ hclose).withHeights hh).faceLevel_last k b
      fun m hm b' => h m m.isLt b' hm,
    faceLevel_follow hr hc hμ hclose hh, fun a a' ha => ?_⟩
  · filter_upwards [hT.middle k p hp hne, DualModel.isOpen_openTetrahedron.mem_nhds
      (piece_subset_openTetrahedron hp)] with x ⟨hin, hx⟩ hxo
    exact (hchart k x).trans
      (hx.trans (bookMap_cellPoint P hr hW hfq k (hS k) hxo hin))
  · have hsmall : ∀ᶠ z in 𝓝 ((0 : ℝ), (0 : ℝ), s), |z.1| < 1 / 6 ∧ |z.2.1| < 1 / 6 :=
      ((continuous_abs.comp continuous_fst).continuousAt.eventually
          (gt_mem_nhds (by norm_num))).and
        ((continuous_abs.comp continuous_snd.fst).continuousAt.eventually
          (gt_mem_nhds (by norm_num)))
    filter_upwards [hT.face a s hs, hT.time_mem a s hs,
      mem_nhdsWithin_of_mem_nhds hsmall] with z hface htime ⟨hu, hv⟩
    have hmem' : faceWeights z.1 z.2.1 ∈ stdSimplex ℝ (Fin 3) :=
      TetraSystem.faceWeights_mem hu hv
    have hpos : ∀ m, 0 < (⟨_, hmem'⟩ : stdSimplex ℝ (Fin 3)) m := fun m => by
      show 0 < faceWeights z.1 z.2.1 m
      obtain ⟨h₁, h₂⟩ := abs_lt.1 hu
      obtain ⟨h₃, h₄⟩ := abs_lt.1 hv
      fin_cases m <;> simp [faceWeights] <;> linarith
    exact (hchart a.1 _).trans ((hface ⟨_, hmem'⟩ rfl).trans
      (bookMap_face P hr hc hμ hclose hh hW hfq hmem a.1 a.2 ⟨_, hmem'⟩ rfl hpos htime))
  · obtain rfl : ((hr.layering hc hμ σ hclose).withHeights hh).partner a = a' :=
      Option.some.inj ha
    exact eventually_partner P hr hc hμ hclose hh hf a _ rfl

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end
