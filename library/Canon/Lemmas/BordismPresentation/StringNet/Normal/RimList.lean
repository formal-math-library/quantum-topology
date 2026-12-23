import Canon.Lemmas.BordismPresentation.StringNet.Cells.Rim
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.StarDisc
import Canon.Lemmas.BordismPresentation.StringNet.Value.Invariants
import Canon.Lemmas.BordismPresentation.StringNet.Value.Legs

/-!
# Legs listed along the rim

A list of legs is listed along the rim when their points follow each other on the rim of the
square from the corner `0`.  Such a list is counterclockwise seen from the centre, so the legs of
a graph in the square have exactly one, a rotation of every list of them.

## Main definitions and results

* `BordismPresentation.StringNets.RimBefore`, `IsRimList`.
* `BordismPresentation.StringNets.ccw_rim_squareCentre`: the rim turns once round the centre.
* `BordismPresentation.StringNets.HasLegs.exists_isRimList`, `isRimList_unique`.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set
open _root_.BordismPresentation.StringNet

universe s v u

/-- The point `z` comes before `w` on the rim. -/
def RimBefore (z w : ℂ) : Prop :=
  ∃ s t : ℝ, 0 ≤ s ∧ s < t ∧ t < 1 ∧ rim s = z ∧ rim t = w

/-- The points of the legs follow each other along the rim. -/
def IsRimList {C : Type u} (L : List (Leg C)) : Prop :=
  L.Pairwise fun x y => RimBefore x.point y.point

theorem RimBefore.asymm {z w : ℂ} (h : RimBefore z w) : ¬ RimBefore w z := by
  obtain ⟨s, t, hs, hst, ht, rfl, rfl⟩ := h
  rintro ⟨a, b, ha, hab, hb, e₁, e₂⟩
  have h₁ := rim_injOn ⟨ha, hab.trans hb⟩ ⟨hs.trans hst.le, ht⟩ e₁
  have h₂ := rim_injOn ⟨ha.trans hab.le, hb⟩ ⟨hs, hst.trans ht⟩ e₂
  linarith

/-- Two times of the rim less than half a round apart turn positively round the centre. -/
theorem cross_rim_pos {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (h : t < s + 1 / 2) (ht : t ≤ 1) :
    0 < cross (rim s - squareCentre) (rim t - squareCentre) := by
  simp only [rim, squareCentre]
  split_ifs <;> simp [cross] <;>
    first
    | nlinarith
    | rcases le_total t (3 / 8) with _ | _ <;> nlinarith

/-- Half a round further the rim is opposite. -/
theorem rim_add_half {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    rim (t + 1 / 2) - squareCentre = -(rim t - squareCentre) := by
  obtain ⟨h0, h1⟩ := ht
  simp only [rim, squareCentre]
  split_ifs <;> apply Complex.ext <;> simp <;> linarith

/-- The sign of the turn between two times of the rim. -/
theorem cross_rim_neg {s t : ℝ} (hs : 0 ≤ s) (h : s + 1 / 2 < t) (ht : t < 1) :
    cross (rim s - squareCentre) (rim t - squareCentre) < 0 := by
  have := cross_rim_pos hs (show s < t - 1 / 2 by linarith) (by linarith) (by linarith)
  rw [show t = t - 1 / 2 + 1 / 2 by ring, rim_add_half ⟨by linarith, by linarith⟩]
  simp only [cross, Complex.neg_re, Complex.neg_im] at this ⊢
  linarith

/-- **The rim turns once round the centre.** -/
theorem ccw_rim_squareCentre {a b c : ℝ} (ha : 0 ≤ a) (hab : a < b) (hbc : b < c) (hc : c < 1) :
    Ccw squareCentre (rim a) (rim b) (rim c) := by
  have h₁ : b < a + 1 / 2 → 0 < cross (rim a - squareCentre) (rim b - squareCentre) :=
    fun h => cross_rim_pos ha hab h (by linarith)
  have h₂ : c < b + 1 / 2 → 0 < cross (rim b - squareCentre) (rim c - squareCentre) :=
    fun h => cross_rim_pos (by linarith) hbc h hc.le
  have h₃ : a + 1 / 2 < c → 0 < cross (rim c - squareCentre) (rim a - squareCentre) := fun h => by
    rw [cross_swap]
    linarith [cross_rim_neg ha h hc]
  rcases le_or_gt (a + 1 / 2) b with h | h
  · exact .inr (.inl ⟨h₂ (by linarith), h₃ (by linarith)⟩)
  rcases le_or_gt (b + 1 / 2) c with h' | h'
  · exact .inr (.inr ⟨h₃ (by linarith), h₁ h⟩)
  · exact .inl ⟨h₁ h, h₂ h'⟩

variable {C : Type u}

/-- A list along the rim is counterclockwise seen from the centre. -/
theorem IsRimList.isCcwList {L : List (Leg C)} (h : IsRimList L) :
    IsCcwList squareCentre Leg.point L := by
  induction L with
  | nil => exact .nil
  | cons x L ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    refine .cons (h2.imp_of_mem fun {y z} hy hz hyz => ?_) (ih h2)
    obtain ⟨a, b, ha, hab, hb, ea, eb⟩ := h1 y hy
    obtain ⟨b', c, hb', hbc, hc, eb', ec⟩ := hyz
    rw [rim_injOn ⟨hb', hbc.trans hc⟩ ⟨ha.trans hab.le, hb⟩ (eb'.trans eb.symm)] at hbc
    rw [← ea, ← eb, ← ec]
    exact ccw_rim_squareCentre ha hab hbc hc

/-- A list along the rim has no repetition. -/
theorem IsRimList.nodup {L : List (Leg C)} (h : IsRimList L) : L.Nodup :=
  List.Pairwise.imp (fun {x y} hxy (e : x = y) => by subst e; exact hxy.asymm hxy) h

/-- Two lists along the rim with the same members are equal. -/
theorem IsRimList.eq {L L' : List (Leg C)} (h : IsRimList L) (h' : IsRimList L')
    (hm : ∀ x, x ∈ L ↔ x ∈ L') : L = L' :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ hxy hyx => absurd hyx hxy.asymm) h h'
    ((List.perm_ext_iff_of_nodup h.nodup h'.nodup).2 hm)

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}
  [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid (modelWithCornersSelf ℝ ℂ))]
  {σ : SurfaceOrientation S} {U : Set S} {h : ℂ → S}

theorem frontier_unitSquare_subset : frontier unitSquare ⊆ unitSquare \ openUnitSquare := by
  intro z hz
  rw [← interior_unitSquare]
  exact ⟨isPiece_unitSquare.frontier_subset hz, hz.2⟩

omit [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid (modelWithCornersSelf ℝ ℂ))] in
/-- The legs of a graph in the square have a list along the rim, a rotation of every other. -/
theorem HasLegs.exists_isRimList {G : GraphData C S} {L : List (Leg C)}
    (H : HasLegs G h unitSquare L) : ∃ L', IsRimList L' ∧ L ~r L' := by
  classical
  have hex : ∀ x ∈ L, ∃ t ∈ Ico (0 : ℝ) 1, rim t = x.point := fun x hx =>
    exists_rim_eq (frontier_unitSquare_subset (H.mem_frontier x hx))
  let time : Leg C → ℝ := fun x => if h : x ∈ L then (hex x h).choose else 0
  have htime : ∀ x ∈ L, time x ∈ Ico (0 : ℝ) 1 ∧ rim (time x) = x.point := fun x hx => by
    simp only [time, dif_pos hx]
    exact (hex x hx).choose_spec
  obtain ⟨L', hp, hs⟩ : ∃ L' : List (Leg C), L'.Perm L ∧
      L'.Pairwise fun x y => time x ≤ time y :=
    ⟨L.mergeSort fun x y => decide (time x ≤ time y), List.mergeSort_perm _ _,
      (List.pairwise_mergeSort (fun a b c => by simpa using le_trans)
        (fun a b => by simpa using le_total (time a) (time b)) L).imp fun h => by simpa using h⟩
  have hL' : IsRimList L' := by
    refine (hs.and (hp.nodup_iff.2 H.nodup.of_map)).imp_of_mem fun {x y} hx hy h => ?_
    obtain ⟨tx, ex⟩ := htime x (hp.mem_iff.1 hx)
    obtain ⟨ty, ey⟩ := htime y (hp.mem_iff.1 hy)
    refine ⟨time x, time y, tx.1, h.1.lt_of_ne fun e => h.2 ?_, ty.2, ex, ey⟩
    exact List.inj_on_of_nodup_map H.nodup (hp.mem_iff.1 hx) (hp.mem_iff.1 hy)
      (by rw [← ex, ← ey, e])
  refine ⟨L', hL', (H.isCcw squareCentre ?_).isRotated_of_mem_iff hL'.isCcwList H.nodup.of_map
    hL'.nodup fun x => hp.mem_iff.symm⟩
  rw [interior_unitSquare]
  constructor <;> constructor <;> norm_num

/-- Two lists along the rim of legs of one graph are equal. -/
theorem isRimList_unique (G : ColouredGraph C σ U) {L L' : List (Leg C)}
    (H : HasLegs G.toGraphData h unitSquare L) (H' : HasLegs G.toGraphData h unitSquare L')
    (hL : IsRimList L) (hL' : IsRimList L') : L = L' :=
  hL.eq hL' fun x => (H.isRotated G (interior_unitSquare ▸
    ⟨squareCentre, by constructor <;> constructor <;> norm_num⟩) H').mem_iff

end BordismPresentation.StringNets
