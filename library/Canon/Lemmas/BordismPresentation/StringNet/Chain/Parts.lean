import Canon.Lemmas.BordismPresentation.StringNet.Chain.Polygon

/-!
# Polygons with other marks on the same sides

A polygon with new marks on the sides of another, every new side inside an old one, is the same
polygon; and a renaming of the corners changes nothing.
-/

namespace BordismPresentation.StringNets

open Set

variable {ι κ : Type*} {s : Set ι} {next : ι → ι} {pos : ι → ℂ} {t : Set κ} {next' : κ → κ}
  {pos' : κ → ℂ}

/-- The corners of `t` cut the sides of the polygon of `s` into pieces: the side of `k` is the
piece between the times `lo k` and `hi k` of the side of `parent k`. -/
structure IsCutting (s : Set ι) (next : ι → ι) (pos : ι → ℂ) (t : Set κ) (next' : κ → κ)
    (pos' : κ → ℂ) (parent : κ → ι) (lo hi : κ → ℝ) : Prop where
  finite : t.Finite
  mapsTo : MapsTo next' t t
  injOn_next : InjOn next' t
  parent_mem : ∀ k ∈ t, parent k ∈ s
  parent_surj : ∀ i ∈ s, ∃ k ∈ t, parent k = i
  lo_nonneg : ∀ k ∈ t, 0 ≤ lo k
  lo_lt : ∀ k ∈ t, lo k < hi k
  hi_le : ∀ k ∈ t, hi k ≤ 1
  injOn : InjOn (fun k => (parent k, lo k)) t
  pos_eq : ∀ k ∈ t, pos' k = sidePoint next pos (parent k) (lo k)
  pos_next : ∀ k ∈ t, pos' (next' k) = sidePoint next pos (parent k) (hi k)

namespace IsCutting

variable {parent : κ → ι} {lo hi : κ → ℝ} (hc : IsCutting s next pos t next' pos' parent lo hi)
include hc

theorem sidePoint_eq_sidePoint {k : κ} (hk : k ∈ t) (u : ℝ) :
    sidePoint next' pos' k u = sidePoint next pos (parent k) (lo k + u * (hi k - lo k)) := by
  rw [sidePoint_eq, hc.pos_eq k hk, hc.pos_next k hk, sidePoint_eq, sidePoint_eq, sidePoint_eq]
  module

theorem sideHeight_eq {k : κ} (hk : k ∈ t) (z : ℂ) :
    sideHeight next' pos' k z = (hi k - lo k) * sideHeight next pos (parent k) z := by
  rw [sideHeight, hc.pos_eq k hk, hc.pos_next k hk]
  simp only [sideHeight, sidePoint_eq, cross, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

theorem lo_mem {k : κ} (hk : k ∈ t) : lo k ∈ Ico (0 : ℝ) 1 :=
  ⟨hc.lo_nonneg k hk, (hc.lo_lt k hk).trans_le (hc.hi_le k hk)⟩

/-- The new marks make a polygon. -/
theorem isPolygon (h : IsPolygon s next pos) : IsPolygon t next' pos' where
  finite := hc.finite
  nonempty := (let ⟨_, hi⟩ := h.nonempty; (hc.parent_surj _ hi).imp fun _ hk => hk.1)
  mapsTo := hc.mapsTo
  injOn_next := hc.injOn_next
  injOn := fun k hk l hl e => by
    rw [hc.pos_eq k hk, hc.pos_eq l hl] at e
    obtain ⟨e1, e2⟩ := h.sidePoint_inj (hc.parent_mem k hk) (hc.parent_mem l hl) (hc.lo_mem hk)
      (hc.lo_mem hl) e
    exact hc.injOn hk hl (Prod.ext e1 e2)
  weak := fun k hk l hl => by
    rw [hc.sideHeight_eq hk, hc.pos_eq l hl]
    exact mul_nonneg (sub_nonneg.2 (hc.lo_lt k hk).le)
      (h.sidePoint_mem (hc.parent_mem l hl) (Ico_subset_Icc_self (hc.lo_mem hl)) _
        (hc.parent_mem k hk))
  strict := fun k hk => by
    obtain ⟨j, hj, hpos⟩ := h.strict _ (hc.parent_mem k hk)
    obtain ⟨l, hl, rfl⟩ := hc.parent_surj j hj
    refine ⟨l, hl, ?_⟩
    rw [hc.sideHeight_eq hk, hc.pos_eq l hl, sideHeight_sidePoint']
    have h1 := h.weak _ (hc.parent_mem k hk) _ (h.mapsTo hj)
    have h2 := hc.lo_mem hl
    exact mul_pos (sub_pos.2 (hc.lo_lt k hk))
      (add_pos_of_pos_of_nonneg (mul_pos (by linarith [h2.2]) hpos) (mul_nonneg h2.1 h1))

theorem polygon_eq : polygon t next' pos' = polygon s next pos := by
  ext z
  refine ⟨fun hz i hi => ?_, fun hz k hk => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := hc.parent_surj i hi
    have := hz k hk
    rw [hc.sideHeight_eq hk] at this
    exact nonneg_of_mul_nonneg_right this (sub_pos.2 (hc.lo_lt k hk))
  · rw [hc.sideHeight_eq hk]
    exact mul_nonneg (sub_nonneg.2 (hc.lo_lt k hk).le) (hz _ (hc.parent_mem k hk))

theorem openPolygon_eq : openPolygon t next' pos' = openPolygon s next pos := by
  ext z
  refine ⟨fun hz i hi => ?_, fun hz k hk => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := hc.parent_surj i hi
    have := hz k hk
    rw [hc.sideHeight_eq hk] at this
    exact pos_of_mul_pos_right this (sub_nonneg.2 (hc.lo_lt k hk).le)
  · rw [hc.sideHeight_eq hk]
    exact mul_pos (sub_pos.2 (hc.lo_lt k hk)) (hz _ (hc.parent_mem k hk))

end IsCutting

/-- Renamed corners are a cutting into whole sides. -/
theorem isCutting_of_bijOn {e : κ → ι} (he : BijOn e t s) (hfin : t.Finite)
    (hmaps : MapsTo next' t t) (hinj : InjOn next' t)
    (hnext : ∀ k ∈ t, e (next' k) = next (e k)) (hpos : ∀ k ∈ t, pos' k = pos (e k)) :
    IsCutting s next pos t next' pos' e (fun _ => 0) fun _ => 1 where
  finite := hfin
  mapsTo := hmaps
  injOn_next := hinj
  parent_mem := fun _ hk => he.mapsTo hk
  parent_surj := fun _ hi => he.surjOn hi
  lo_nonneg := fun _ _ => le_rfl
  lo_lt := fun _ _ => one_pos
  hi_le := fun _ _ => le_rfl
  injOn := fun _ hk _ hl e1 => he.injOn hk hl (Prod.ext_iff.1 e1).1
  pos_eq := fun k hk => by rw [sidePoint_zero, hpos k hk]
  pos_next := fun k hk => by rw [sidePoint_one, hpos _ (hmaps hk), hnext k hk]

end BordismPresentation.StringNets
