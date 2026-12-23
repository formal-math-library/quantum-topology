/-
Surfaces with one dot.
-/
import Canon.Lemmas.BarNatan.EmbeddedLocal.AlignNeck
import Canon.Lemmas.BarNatan.EmbeddedLocal.LineLemma
import Canon.Lemmas.BarNatan.EmbeddedLocal.LinePart
import Canon.Lemmas.BarNatan.EmbeddedLocal.SeveralDots
import Canon.Lemmas.BarNatan.EmbeddedLocal.TwoSheets

/-!
# One dot

A dot on a surface stands for a tube to the component of a point `b`.  Along a line it is replaced
by a sum.  By the line lemma this sum depends only on the component of the dot, and a dot on the
component of `b` is a handle.  A tube between two sheets, together with a handle on the component of
`b`, is the sum of a dot on the one and a dot on the other sheet.

## Main results

* `RefinedNotions.EmbeddedLocal.hasDot`: the sum does not depend on the line.
* `RefinedNotions.EmbeddedLocal.IsBaseLine.expand_eq`: a dot on the component of `b` is a handle.
* `RefinedNotions.EmbeddedLocal.cls_implant_tubedPlanes_add`: a tube between two sheets.
-/

open Set Function FurtherNotions.AnnularCobordism

noncomputable section

namespace RefinedNotions.EmbeddedLocal

variable {Ω U : Set (ℂ × ℝ)} {V : Type*} [AddCommGroup V] {L : TubeTheory Ω V} {b p q : ℂ × ℝ}
  {e f f' g : ℂ × ℝ → ℂ × ℝ} {m m' i k : ℕ}

/-- The sum for a dot is a handle where the line begins and the line sum. -/
theorem expand_cls (f : ℂ × ℝ → ℂ × ℝ) (U : Set (ℂ × ℝ)) (m : ℕ) : expand f U m L.cls =
    L.cls (implant f U (handledPlanes (m + 1) 0)) + L.lineSum f U m :=
  expand_apply f U m L.cls

/-- The first point of a line lies on the component of `b`, inside `Ω`. -/
theorem IsBaseLine.one_mem (hf : IsBaseLine Ω b U m f) :
    f (1, 0) ∈ connectedComponentIn U b ∩ Ω :=
  ⟨hf.base_mem, hf.isWindow.range_subset (mem_range_self _)⟩

/-- The last point of a line lies on the surface, inside `Ω`. -/
theorem IsBaseLine.lastPoint_mem (hf : IsBaseLine Ω b U m f) : f (lastPoint m) ∈ U ∩ Ω := by
  refine ⟨?_, hf.isWindow.range_subset (mem_range_self _)⟩
  rw [← mem_preimage, hf.preimage_eq]
  exact ⟨Fin.last m, by simp [lastPoint]⟩

/-- The handle where a line begins may be put anywhere on the component of `b`. -/
theorem IsBaseLine.cls_handle (hf : IsBaseLine Ω b U m f) (hU : L.IsSurface U)
    (hb : IsPreconnected (connectedComponentIn U b ∩ Ω)) (hg : IsWindow Ω g)
    (hgU : ∀ q, g q ∈ U ↔ q.2 = 0) (hgb : g 0 ∈ connectedComponentIn U b) :
    L.cls (EmbeddedLocal.implant f U (handledPlanes (m + 1) 0)) =
      L.cls (EmbeddedLocal.implant g U handle) := by
  obtain ⟨e, he, he0, heU, hh⟩ := exists_planeWindow_handledPlanes hf.isWindow hf.preimage_eq
    (i := 0) m.succ_pos
  rw [← hh]
  refine L.cls_eq_of_isotopicIn (L.isSurface_implant_handle hU he heU)
    (L.isSurface_implant_handle hU hg hgU) (isotopicIn_implant_handle L.isOpen (L.isSurfaceAt hU) he
      hg heU hgU (hb.subset_connectedComponentIn ?_ (inter_subset_inter_left Ω
        (connectedComponentIn_subset U b)) ⟨hgb, hg.range_subset (mem_range_self 0)⟩))
  rw [he0]
  simpa using hf.one_mem

/-- The line sum depends only on the component on which the line ends. -/
theorem IsBaseLine.lineSum_eq (hf : IsBaseLine Ω b U m f) (hf' : IsBaseLine Ω b U m' f')
    (hΩ : Convex ℝ Ω) (hU : L.IsSurface U) (hb : IsPreconnected (connectedComponentIn U b ∩ Ω))
    (h : f' (lastPoint m') ∈ connectedComponentIn (U ∩ Ω) (f (lastPoint m))) :
    L.lineSum f U m = L.lineSum f' U m' :=
  TubeTheory.lineSum_eq hΩ hU hf.isWindow hf.preimage_eq hf'.isWindow hf'.preimage_eq
    (hb.subset_connectedComponentIn hf.one_mem
      (inter_subset_inter_left Ω (connectedComponentIn_subset U b)) hf'.one_mem)
    (by simpa [lastPoint] using h)

/-- **A dot on the component of `b`** is a handle on this component. -/
theorem IsBaseLine.expand_eq (hf : IsBaseLine Ω b U m f) (hΩ : Convex ℝ Ω) (hU : L.IsSurface U)
    (hb : IsPreconnected (connectedComponentIn U b ∩ Ω))
    (h : f (lastPoint m) ∈ connectedComponentIn U b) (hg : IsWindow Ω g)
    (hgU : ∀ q, g q ∈ U ↔ q.2 = 0) (hgb : g 0 ∈ connectedComponentIn U b) :
    expand f U m L.cls = L.cls (EmbeddedLocal.implant g U handle) := by
  rw [expand_cls, hf.cls_handle hU hb hg hgU hgb, TubeTheory.lineSum_eq_zero hΩ hU hf.isWindow
    hf.preimage_eq, add_zero]
  have h1 := hb.subset_connectedComponentIn ⟨h, hf.lastPoint_mem.2⟩
    (inter_subset_inter_left Ω (connectedComponentIn_subset U b)) hf.one_mem
  simpa [lastPoint] using h1

/-- **One dot.**  The sum that replaces a dot does not depend on the line. -/
theorem hasDot (hΩ : Convex ℝ Ω) (hconn : ∀ ⦃U x⦄, L.IsSurface U → x ∈ U →
    IsPreconnected (connectedComponentIn U x ∩ Ω)) : HasDot L b := by
  intro U m m' f f' hU hf hf' hff
  have hbU : b ∈ U := by
    by_contra h
    exact (connectedComponentIn_eq_empty h).subset hf.base_mem
  obtain ⟨e, he, he0, heU, -⟩ := exists_planeWindow_handledPlanes hf.isWindow hf.preimage_eq
    (i := 0) m.succ_pos
  have heb : e 0 ∈ connectedComponentIn U b := by
    rw [he0]
    simpa using hf.base_mem
  rw [expand_cls, expand_cls, hf.cls_handle hU (hconn hU hbU) he heU heb,
    hf'.cls_handle hU (hconn hU hbU) he heU heb, hf.lineSum_eq hf' hΩ hU (hconn hU hbU)]
  have hx := hf.lastPoint_mem
  exact (hconn hU hx.1).subset_connectedComponentIn ⟨mem_connectedComponentIn hx.1, hx.2⟩
    (inter_subset_inter_left Ω (connectedComponentIn_subset U _)) ⟨hff, hf'.lastPoint_mem.2⟩

/-! ### Tubes -/

namespace TubeTheory

/-- A handle on a later plane of a line, in terms of one where the line begins. -/
theorem cls_handledPlanes_eq_add_sum (hU : L.IsSurface U) (hf : IsWindow Ω f)
    (h : f ⁻¹' U = planes (m + 1)) (hk : k ≤ m) :
    L.cls (implant f U (handledPlanes (m + 1) k)) =
      L.cls (implant f U (handledPlanes (m + 1) 0)) +
        2 • ∑ i ∈ Finset.range k, (L.cls (implant f U (tubedPlanes (m + 1) i)) -
          L.cls (implant f U (handledPlanes (m + 1) i))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h2 := L.cls_tubedPlanes_add_self hU hf h (i := k) (by omega)
    rw [Finset.sum_range_succ, smul_add, ← add_assoc, ← ih (by omega), smul_sub, two_nsmul, h2]
    abel

/-- A tube between the last two planes of a line is a handle where the line begins and the line sums
to the two planes. -/
theorem exists_cls_tubedPlanes_eq (hU : L.IsSurface U) (hf : IsWindow Ω f)
    (h : f ⁻¹' U = planes (m + 2)) :
    ∃ g, IsWindow Ω g ∧ g ⁻¹' U = planes (m + 1) ∧ g (1, 0) = f (1, 0) ∧
      g (m + 1, 0) = f (m + 1, 0) ∧ L.cls (implant f U (tubedPlanes (m + 2) m)) =
        L.cls (implant f U (handledPlanes (m + 2) 0)) + L.lineSum g U m +
          L.lineSum f U (m + 1) := by
  obtain ⟨g, hg, hgU, hgf, hgt, hgh⟩ := exists_partWindow hf h (j := 0) (n := m) (by omega)
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  refine ⟨g, hg, hgU, ?_, ?_, ?_⟩
  · simpa using hgf (1, 0) (by constructor <;> simp <;> linarith)
  · simpa using hgf (m + 1, 0) (by constructor <;> simp <;> linarith)
  · have h1 := cls_handledPlanes_eq_add_sum hU hf h (k := m) (by omega)
    have h2 : L.lineSum g U m = ∑ i ∈ Finset.range m, (L.cls (implant f U (tubedPlanes (m + 2) i)) -
        L.cls (implant f U (handledPlanes (m + 2) i))) :=
      Finset.sum_congr rfl fun i hi => by
        have hi := Finset.mem_range.1 hi
        rw [hgt i hi, hgh i hi.le, zero_add]
    have h3 : L.lineSum f U (m + 1) = L.lineSum g U m +
        (L.cls (implant f U (tubedPlanes (m + 2) m)) -
          L.cls (implant f U (handledPlanes (m + 2) m))) := by
      rw [h2]
      exact Finset.sum_range_succ _ m
    rw [← h2] at h1
    rw [h3, h1, two_nsmul]
    abel

end TubeTheory

theorem tubedPlanes_two : tubedPlanes 2 0 = tube := by
  ext q
  have h1 : ¬∃ j : Fin 2, (j : ℕ) ≠ 0 ∧ (j : ℕ) ≠ 0 + 1 ∧ q.1.re = j + 1 := by
    rintro ⟨j, h0, h1, -⟩
    omega
  rw [tubedPlanes, mem_ofPred_eq, or_iff_right h1, Nat.cast_zero, sub_zero]

/-- **A tube between two sheets**, together with a handle on the component of `b`, is the sum of a
dot on the one and a dot on the other sheet. -/
theorem cls_implant_tubedPlanes_add (hΩ : Convex ℝ Ω) (hU : L.IsSurface U)
    (hb : IsPreconnected (connectedComponentIn U b ∩ Ω)) (he : IsWindow Ω e)
    (heU : e ⁻¹' U = planes 2) (hf : IsBaseLine Ω b U m f) (hfe : f (lastPoint m) = e (1, 0))
    (hf' : IsBaseLine Ω b U m' f') (hfe' : f' (lastPoint m') = e (lastPoint 1))
    (hg : IsWindow Ω g) (hgU : ∀ q, g q ∈ U ↔ q.2 = 0) (hgb : g 0 ∈ connectedComponentIn U b) :
    L.cls (implant e U (tubedPlanes 2 0)) + L.cls (implant g U handle) =
      expand f U m L.cls + expand f' U m' L.cls := by
  obtain ⟨k, G, hG, hGU, hG1, hGl, hGu, hiso⟩ := exists_lineWindow_tube L.isOpen hΩ.isPreconnected
    (L.isClosed hU) (L.isSurfaceAt hU) he heU (y := f (1, 0))
    ⟨connectedComponentIn_subset U b hf.base_mem, hf.one_mem.2⟩
  have hGb : IsBaseLine Ω b U (k + 2) G := by
    refine ⟨hG, hGU, ?_⟩
    rw [connectedComponentIn_eq hf.base_mem]
    exact connectedComponentIn_mono _ inter_subset_left hG1
  obtain ⟨G', hG', hGU', hG1', hGl', hT⟩ := TubeTheory.exists_cls_tubedPlanes_eq hU hG hGU
  have hGb' : IsBaseLine Ω b U (k + 1) G' := ⟨hG', hGU', hG1' ▸ hGb.base_mem⟩
  have h1 : G' (lastPoint (k + 1)) = f (lastPoint m) := by
    rw [hfe, ← hGl]
    push_cast at hGl'
    simpa [lastPoint, add_assoc, one_add_one_eq_two] using hGl'
  have h2 : G (lastPoint (k + 2)) = f' (lastPoint m') := by
    rw [hfe']
    simpa [lastPoint, add_assoc, one_add_one_eq_two, two_add_one_eq_three] using hGu
  have hT' : L.cls (implant e U tube) = L.cls (implant G U (tubedPlanes (k + 3) (k + 1))) :=
    L.cls_eq_of_isotopicIn (tubedPlanes_two ▸ L.isSurface_implant_tubedPlanes hU he heU (by simp))
      (L.isSurface_implant_tubedPlanes hU hG hGU (by omega)) hiso
  rw [tubedPlanes_two, hT', hT, expand_cls, expand_cls, hGb.cls_handle hU hb hg hgU hgb,
    hf.cls_handle hU hb hg hgU hgb, hf'.cls_handle hU hb hg hgU hgb,
    hGb'.lineSum_eq hf hΩ hU hb (h1 ▸ mem_connectedComponentIn hGb'.lastPoint_mem),
    hGb.lineSum_eq hf' hΩ hU hb (h2 ▸ mem_connectedComponentIn hGb.lastPoint_mem)]
  abel

end RefinedNotions.EmbeddedLocal
