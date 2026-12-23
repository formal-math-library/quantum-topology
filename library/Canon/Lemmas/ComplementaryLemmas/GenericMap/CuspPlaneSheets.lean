/-
Sheet data for a line of cusps that crosses a fold plane.
-/
import Canon.Geometry.Manifold.GenericMap.SheetData
import Canon.Lemmas.ComplementaryLemmas.GenericMap.CuspPlaneRegions
import Canon.Lemmas.ComplementaryLemmas.GenericMap.FoldOver
import Mathlib.Analysis.Convex.Contractible

/-!
# Sheet data for a line of cusps that crosses a fold plane

The slab is one chart of a cusp crossed by a fold for the graphic `ComplementaryLemmas.CuspPlane.graphic`.
It carries sheet data for all cusp sheet data `S ⇉ S''` and every pair of sheets `T`: the sheets `S`
lie outside the cusps and `S''` inside, and the pair is added above the plane.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.CuspPlane

open GenericMap

theorem smoothFold_eq (s : Option ℤˣ) : graphic.smoothFold s = {p ∈ sheet s | other s p ≠ 0} := by
  rw [← smooth_eq, ← crossing_two]
  rfl

/-- The slab is a chart of a cusp crossed by a fold. -/
theorem kindIn_slab : graphic.kindIn slab = .cusp 1 := by
  classical
  unfold Graphic3D.kindIn
  rw [if_neg, if_pos]
  · refine ⟨(none : Option ℤˣ), (), rfl, centre, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · show -(1 / 2) < (0 : ℝ)
      norm_num
    · show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1
      norm_num
    · exact ⟨rfl, rfl, show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num⟩
    · refine ⟨?_, ?_, ?_⟩
      · show -(1 / 2) < (0 : ℝ)
        norm_num
      · show (0 : ℝ) = 0 + (1 / 2 - 1 / 2)
        norm_num
      · show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1
        norm_num
  · rintro ⟨p, -⟩
    exact (Finset.notMem_empty _ p.2).elim

variable {S S'' : Type} (c : CuspSheetData S S'') {T : Fin 1 → Type}
  (hT : ∀ k, Nat.card (T k) = 2)

/-- The sheet datum of the slab as one chart of a cusp crossed by a fold. -/
def sheetData : SheetData graphic.locus graphic.kindIn (fun _ : Unit => slab) where
  loc := fun _ => .cusp c T hT
  kind_loc := fun _ => kindIn_slab.symm
  region := fun _ => sideEquiv
  glue := fun _ _ _ => Equiv.refl _
  cocycle := by intros; exact Equiv.ext fun _ => rfl

/-- On which piece of a fold surface a smooth point lies. -/
theorem continuous_piece (s : Option ℤˣ) :
    Continuous fun p : ↥(slab ∩ graphic.smoothFold s) => decide (0 < other s p) :=
  continuous_sign ((continuous_other s).comp continuous_subtype_val) fun p =>
    ((smoothFold_eq s).subset p.2.2).2

/-- The wall of a piece of a fold surface. -/
def wall (b : Bool) : Option ℤˣ → (LocalSheetData.cusp c T hT).Wall
  | none => .inr ⟨0, (b, fun _ => false), rfl⟩
  | some ε => .inl (if ε = 1 then 0 else 1, fun _ => b)

theorem isInclAt_unique {L : LocalSheetData} {w : L.Wall} {r r' : L.Region}
    {e e' : L.Sheets r → L.Sheets r'} (h : L.IsInclAt w e) (h' : L.IsInclAt w e') : e = e' := by
  obtain ⟨rfl, rfl, he⟩ := h
  obtain ⟨_, _, he'⟩ := h'
  exact funext fun s => (he s).trans (he' s).symm

/-- The components of the smooth part of a surface that ends at the cusps are its two pieces. -/
theorem component_eq {ε : ℤˣ} (C : ConnectedComponents ↥(slab ∩ graphic.smoothFold (some ε))) :
    componentSet C = piece ε ((continuous_piece (some ε)).connectedComponentsLift C) := by
  obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe C
  have hsub (b : Bool) : piece ε b ⊆ slab ∩ graphic.smoothFold (some ε) := fun q hq =>
    ⟨⟨lt_of_mem_dom hq.1.1, hq.1.2.2⟩, (smoothFold_eq (some ε)).superset
      ⟨hq.1, (hasSign_iff.1 hq.2).1⟩⟩
  have hmem (q : ↥(slab ∩ graphic.smoothFold (some ε))) : q.1 ∈ piece ε (decide (0 < over q.1)) :=
    ⟨((smoothFold_eq (some ε)).subset q.2.2).1,
      hasSign_iff.2 ⟨((smoothFold_eq (some ε)).subset q.2.2).2, rfl⟩⟩
  ext q
  constructor
  · rintro ⟨h, e⟩
    rw [← e]
    exact hmem ⟨q, h⟩
  · exact fun hq => ⟨hsub _ hq, SelfCrossing.mk_eq_mk_of_mem (isPreconnected_piece ε _) (hsub _) hq
      (hmem p)⟩

/-- The pieces of the fold surfaces and their walls. -/
def arcData : (sheetData c hT).ArcData graphic.smoothFold graphic.sheetIndex where
  wall := fun _ s C => wall c hT ((continuous_piece s).connectedComponentsLift C) s
  lower_side := fun _ s p hp C hC => by
    obtain ⟨hs, h0⟩ := (smoothFold_eq s).subset hp.2
    refine (sideEquiv_eq_beside hs h0 hC).trans ?_
    cases s with
    | none => exact Prod.ext rfl (funext fun _ => rfl)
    | some ε => exact Prod.ext (decide_eq_false (units_ne_neg_self ε).symm) rfl
  upper_side := fun _ s p hp C hC => by
    obtain ⟨hs, h0⟩ := (smoothFold_eq s).subset hp.2
    refine (sideEquiv_eq_beside hs h0 hC).trans ?_
    cases s with
    | none =>
      refine Prod.ext rfl (funext fun k => ?_)
      obtain rfl : k = 0 := Subsingleton.elim _ _
      rfl
    | some ε => exact Prod.ext (decide_eq_true rfl) rfl
  glue_incl := fun _ _ _ _ _ _ _ _ _ _ _ _ he he' s => congrFun (isInclAt_unique he he') s
  wall_injOn := fun _ ⟨s, C⟩ h ⟨s', C'⟩ e => .inl <| by
    rcases s with _ | ε
    · exact h.elim
    rcases s' with _ | ε'
    · exact nomatch e
    have e := Prod.ext_iff.1 (Sum.inl_injective e)
    obtain rfl : ε = ε' := by
      have e : (if ε = 1 then (0 : Fin 2) else 1) = if ε' = 1 then 0 else 1 := e.1
      rcases Int.units_eq_one_or ε with rfl | rfl <;>
        rcases Int.units_eq_one_or ε' with rfl | rfl <;> simp at e ⊢
    have hb := congrFun e.2 0
    have hC := (component_eq C).trans ((congrArg (piece ε) hb).trans (component_eq C').symm)
    obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe C
    obtain ⟨h, e⟩ := hC.subset ⟨p.2, rfl⟩
    exact Sigma.ext rfl (heq_of_eq e)
  wall_branch := fun _ ⟨s, C⟩ ⟨s', C'⟩ p hp h => by
    rcases s with _ | ε
    · trivial
    rcases s' with _ | ε'
    · trivial
    rw [component_eq, component_eq] at h
    obtain ⟨hP, hP', h, hh, hd, hev⟩ := h
    have hn : p ∉ cusps := fun hc =>
      hd (fderiv_eq_zero hc hP hh (hev.mono fun q h hq => h (Or.inl hq)))
    have hcl {ε : ℤˣ} {b : Bool} (h : p ∈ closure (piece ε b)) : p ∈ sheet (some ε) :=
      (closure_sheet (closure_mono (fun q hq => hq.1) h) hp.1).resolve_right hn
    obtain rfl : ε = ε' := eq_of_height_eq (hcl hP).1 ((hcl hP).2.1.symm.trans (hcl hP').2.1)
    rfl

/-- The slab is a normal-coordinate neighbourhood of a cusp crossed by a fold. -/
theorem isModelNbhd : IsModelNbhd graphic.locus
    (fun ε => ⋃ (s) (_ : graphic.sheetIndex s = ε), graphic.sheet s) slab
      [SingularityType.cusp.normalForm 1, foldOver 1 fun u v => u + v] := by
  have hp : centre ∈ cusps :=
    ⟨rfl, rfl, show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num⟩
  have hg : Differentiable ℝ fun u : ℝ × ℝ => u.1 + u.2 := by fun_prop
  have hpl (y : Fin 3 → ℝ) : (y - centre) 0 = (y - centre) 1 + (y - centre) 2 ↔
      y 0 = height (y 2) none (y 1) := by
    show y 0 - 0 = y 1 - 0 + (y 2 - 1 / 2) ↔ _
    rw [sub_zero, sub_zero]
    rfl
  have key {A B : Set (Fin 3 → ℝ)} (h : ∀ y ∈ slab, y ∈ A ↔ y - centre ∈ B) :
      (fun y : Fin 3 → ℝ => y - centre) '' (A ∩ slab) =
        B ∩ (fun y : Fin 3 → ℝ => y - centre) '' slab := by
    rw [inter_comm B, ← image_inter_preimage, inter_comm A]
    congr 1
    ext y
    exact and_congr_right (h y)
  refine ⟨centre, ⟨?_, hp.2.2⟩, _, isFlagChartAt_sub _, sub_self _,
    (contDiff_id.sub contDiff_const).contDiffOn, sub_left_injective.injOn, ?_, fun ε => ?_⟩
  · show -(1 / 2) < (0 : ℝ)
    norm_num
  · refine key fun y hy => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, iUnion_iUnion_eq_or_left,
      iUnion_iUnion_eq_left, mem_union]
    exact (mem_locus_iff hp hy).trans (or_congr_right ((hpl y).symm.trans
      ((FoldOver.graphic_fold (ε := 1) hg).symm ▸ Iff.rfl)))
  · refine key fun y hy => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, iUnion_iUnion_eq_or_left,
      iUnion_iUnion_eq_left, mem_union]
    exact (mem_foldLocus_iff hp hy).trans (or_congr_right ((and_congr_right fun _ =>
      (hpl y).symm).trans ((FoldOver.foldGraphic_fold (ε := 1) hg ε).symm ▸ Iff.rfl)))

/-- The sheet data of the graphic for the cover of the slab by itself. -/
def sheetData3D : SheetData3D graphic (fun _ : Unit => slab) :=
  { toSheetData := sheetData c hT
    isOpen := fun _ => ⟨univ, isOpen_univ, (univ_inter _).symm⟩
    iUnion_eq := iUnion_const _
    no_quintuple := fun e => absurd (e.injective (Subsingleton.elim (e 0) (e 1))) (by decide)
    quadruple := fun e => absurd (e.injective (Subsingleton.elim (e 0) (e 1))) (by decide)
    triple := fun e => absurd (e.injective (Subsingleton.elim (e 0) (e 1))) (by decide)
    double := fun i j h => absurd (Subsingleton.elim i j) h
    contractible := fun _ => convex_slab.contractibleSpace ⟨base (false, fun _ => false),
      (mem_region_iff.1 (base_mem _)).1.1⟩
    model := fun _ => ⟨[SingularityType.cusp.normalForm 1, foldOver 1 fun u v => u + v], by
      rw [kindIn_slab]
      exact ⟨1, 1, 1, 1, by simp⟩, by
      rw [kindIn_slab]
      exact isModelNbhd⟩
    arcs := arcData c hT
    middle := fun _ _ _ h => by
      rw [kindIn_slab] at h
      exact nomatch h }

/-- In all sheet data on the slab the plane cuts each fold surface that ends at the cusps into two
pieces with the same map of the cusp sheet data. -/
theorem isSameCuspArc (D : SheetData3D graphic (fun _ : Unit => slab)) (ε : ℤˣ)
    (C C' : ConnectedComponents ↥(slab ∩ graphic.smoothFold (some ε))) :
    IsSameCuspArc (D.loc ()) (D.arcs.wall () (some ε) C) (D.arcs.wall () (some ε) C') := by
  have hp := crossingPoint_mem ε
  obtain ⟨h, hh, hd, h0⟩ := exists_regular hp
  refine D.arcs.wall_branch () ⟨some ε, C⟩ ⟨some ε, C'⟩ (crossingPoint ε)
    ⟨lt_of_mem_dom hp.1, hp.2.2⟩ ?_
  rw [component_eq, component_eq]
  have hc := mem_closure_piece hp (over_crossingPoint ε) (crossingPoint_time ε)
  exact ⟨hc _, hc _, h, hh, hd, Eventually.of_forall fun q hq => h0 q (hq.elim (·.1) (·.1))⟩

end ComplementaryLemmas.CuspPlane
