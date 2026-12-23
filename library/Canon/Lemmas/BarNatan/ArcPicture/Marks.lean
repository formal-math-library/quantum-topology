/-
The marked points of a picture.
-/
import Canon.Lemmas.BarNatan.ArcPicture.Direction

/-!
# The marked points of a picture

The marked points of a circle are the points that it has in common with the arcs.  An isotopy of
pictures keeps their numbers.

## Main results

* `BarNatan.ArcPicture.exists_mark_eq`
* `BarNatan.ArcPicture.IsIsotopy.map_mark`
-/

open Set Metric Topology Homeomorph
open scoped Real

noncomputable section

namespace BarNatan

namespace HoledDisc

variable {ι : Type} (H : HoledDisc ι)

theorem disjoint_inner_range (c : Option ι) : Disjoint H.inner (range (H.circleMap c)) := by
  refine disjoint_left.2 fun z hz hc => ?_
  cases c with
  | none =>
    rw [range_circleMap_none] at hc
    exact (mem_ball.1 hz.1).ne (mem_sphere.1 hc)
  | some i =>
    rw [range_circleMap_some] at hc
    exact hz.2 (mem_iUnion.2 ⟨i, sphere_subset_closedBall hc⟩)

theorem disjoint_range {c c' : Option ι} (h : c ≠ c') :
    Disjoint (range (H.circleMap c)) (range (H.circleMap c')) := by
  have h₀ : ∀ i, Disjoint (range (H.circleMap none)) (range (H.circleMap (some i))) := fun i => by
    rw [range_circleMap_none, range_circleMap_some]
    exact disjoint_left.2 fun z hz hi =>
      (mem_ball.1 (H.closedBall_subset i (sphere_subset_closedBall hi))).ne (mem_sphere.1 hz)
  cases c with
  | none => cases c' with
    | none => exact absurd rfl h
    | some i => exact h₀ i
  | some i => cases c' with
    | none => exact (h₀ i).symm
    | some j =>
      rw [range_circleMap_some, range_circleMap_some]
      exact (H.pairwise_disjoint (fun hij => h (congrArg some hij))).mono sphere_subset_closedBall
        sphere_subset_closedBall

end HoledDisc

/-- The marked points of the circle `c`, in their order. -/
def endOn {ι : Type} {ks : ι → ℕ} {k : ℕ} : (c : Option ι) → Fin (c.elim k ks) → ArcEnd ι ks k
  | none => Sum.inl
  | some i => fun p => Sum.inr ⟨i, p⟩

variable {ι : Type} {ks : ι → ℕ} {k : ℕ}

theorem circle_endOn {c : Option ι} (p : Fin (c.elim k ks)) :
    ArcDiagram.circle (endOn (ks := ks) (k := k) c p) = c := by
  cases c <;> rfl

theorem exists_endOn {x : ArcEnd ι ks k} {c : Option ι} (h : ArcDiagram.circle x = c) :
    ∃ p, endOn c p = x := by
  subst h
  rcases x with q | ⟨i, p⟩
  exacts [⟨q, rfl⟩, ⟨p, rfl⟩]

namespace ArcPicture

variable (P : ArcPicture ι ks k) {P' : ArcPicture ι ks k}

theorem strictMono_angle_endOn (c : Option ι) : StrictMono fun p => P.angle (endOn c p) := by
  cases c with
  | none => exact P.angle_outer
  | some i => exact P.angle_hole i

theorem mark_mem (x : ArcEnd ι ks k) : P.mark x ∈ range (P.circleMap (ArcDiagram.circle x)) :=
  ⟨_, rfl⟩

theorem angle_mem_Ico (x : ArcEnd ι ks k) : P.angle x ∈ Ico 0 (2 * π) :=
  Ioo_subset_Ico_self (P.angle_mem x)

theorem mark_endOn (c : Option ι) (p : Fin (c.elim k ks)) :
    P.mark (endOn c p) = P.point c (P.angle (endOn c p)) := by
  rw [mark, circle_endOn]

theorem mark_injective : Function.Injective P.mark := fun x y h => by
  obtain ⟨c, hx⟩ : ∃ c, ArcDiagram.circle x = c := ⟨_, rfl⟩
  have hy : ArcDiagram.circle y = c := by
    by_contra hne
    exact (P.disjoint_range (hx.trans_ne (Ne.symm hne))).le_bot ⟨P.mark_mem x, h ▸ P.mark_mem y⟩
  obtain ⟨p, rfl⟩ := exists_endOn hx
  obtain ⟨q, rfl⟩ := exists_endOn hy
  rw [mark_endOn, mark_endOn] at h
  exact congrArg _ ((P.strictMono_angle_endOn c).injective
    (P.injOn_point c (P.angle_mem_Ico _) (P.angle_mem_Ico _) h))

theorem exists_mark_eq {A : Set ℂ} (hA : A ∈ P.arcs) {c : Option ι} {z : ℂ} (hz : z ∈ A)
    (hc : z ∈ range (P.circleMap c)) : ∃ x, ArcDiagram.circle x = c ∧ P.mark x = z := by
  have h : ∃ x, P.mark x = z := by
    rcases P.closed_or_ends A hA with h | ⟨x, y, -, h⟩
    · exact absurd hc ((P.disjoint_inner_range c).notMem_of_mem_left (h.2 hz))
    · by_contra hne
      refine (P.disjoint_inner_range c).le_bot ⟨h ⟨hz, ?_⟩, hc⟩
      rintro (rfl | rfl)
      · exact hne ⟨x, rfl⟩
      · exact hne ⟨y, rfl⟩
  obtain ⟨x, rfl⟩ := h
  refine ⟨x, ?_, rfl⟩
  by_contra hne
  exact (P.disjoint_range hne).le_bot ⟨P.mark_mem x, hc⟩

variable {P} {h : ℂ ≃ₜ ℂ}

/-- The end of an isotopy of pictures carries the disc with the holes removed onto that of the other
picture. -/
theorem IsIsotopy.image_surface (hP : P.IsIsotopy P' h) : h '' P.surface = P'.surface := by
  obtain ⟨-, hdisc, hhole, -⟩ := hP
  have hb : ∀ i, h '' ball (P.centre i) (P.radius i) = ball (P'.centre i) (P'.radius i) :=
    fun i => by
      rw [← interior_closedBall _ (P.radius_pos i).ne', h.image_interior, hhole,
        interior_closedBall _ (P'.radius_pos i).ne']
  rw [HoledDisc.surface, image_sdiff h.injective, hdisc, image_iUnion, HoledDisc.surface]
  simp only [hb]

/-- The end of an isotopy of pictures is read on the circles as an increasing function of the angle,
so that it keeps the numbers of the marked points. -/
theorem IsIsotopy.exists_angle_map (hP : P.IsIsotopy P' h) (c : Option ι) :
    ∃ g : ℝ ≃o ℝ, g 0 = 0 ∧ (∀ p, g (P.angle (endOn c p)) = P'.angle (endOn c p)) ∧
      ∀ θ, h (P.point c θ) = P'.point c (g θ) := by
  obtain ⟨hh, hdisc, hhole, hbase, harcs⟩ := hP
  obtain ⟨g, hg₀, hg₁, hgh⟩ := HoledDisc.exists_angle_map (H := P.toHoledDisc)
    (H' := P'.toHoledDisc) (c := c) hh (by
      cases c with
      | none => simpa using hdisc
      | some i => exact hhole i) (hbase c)
  have hg₁ : g (2 * π) = 2 * π := by simpa [hg₀] using hg₁ 0
  have hσ : ∀ p, ∃ q, g (P.angle (endOn c p)) = P'.angle (endOn c q) := fun p => by
    obtain ⟨A, hA, hpA⟩ := P.exists_arc (endOn c p)
    have hp : h (P.mark (endOn c p)) = P'.point c (g (P.angle (endOn c p))) := by
      rw [mark_endOn, hgh]
    obtain ⟨y, hy, hy'⟩ := P'.exists_mark_eq (c := c) (harcs ▸ mem_image_of_mem (h '' ·) hA)
      (mem_image_of_mem h hpA) (hp ▸ ⟨_, rfl⟩)
    obtain ⟨q, rfl⟩ := exists_endOn hy
    have hx := P.angle_mem_Ico (endOn c p)
    have h₁ := g.monotone hx.1
    have h₂ := g.strictMono hx.2
    rw [hg₀] at h₁
    rw [hg₁] at h₂
    refine ⟨q, P'.injOn_point c ⟨h₁, h₂⟩ (P'.angle_mem_Ico _) ?_⟩
    rw [← hp, ← mark_endOn]
    exact hy'.symm
  choose σ hσ using hσ
  have hσm : StrictMono σ := fun p q hpq => by
    have h₁ := g.strictMono (P.strictMono_angle_endOn c hpq)
    simp only [hσ] at h₁
    exact (P'.strictMono_angle_endOn c).lt_iff_lt.1 h₁
  refine ⟨g, hg₀, fun p => ?_, hgh⟩
  rw [hσ, le_antisymm hσm.apply_le hσm.le_apply]

/-- The end of an isotopy of pictures keeps the numbers of the marked points. -/
theorem IsIsotopy.map_mark (hP : P.IsIsotopy P' h) (x : ArcEnd ι ks k) :
    h (P.mark x) = P'.mark x := by
  obtain ⟨g, -, hgm, hgf⟩ := hP.exists_angle_map (ArcDiagram.circle x)
  obtain ⟨p, hp⟩ := exists_endOn (x := x) rfl
  rw [← hp, mark_endOn, mark_endOn, hgf, hgm]

end ArcPicture

end BarNatan
