/-
Sheet data for a cusp flip.
-/
import Canon.Geometry.Manifold.GenericMap.SheetData
import Canon.Lemmas.ComplementaryLemmas.GenericMap.CuspFlipRegions
import Canon.Lemmas.ComplementaryLemmas.GenericMap.CuspPlaneSheets
import Mathlib.Analysis.Convex.Contractible

/-!
# Sheet data for a cusp flip

The slab is one chart of cusp type for the graphic `ComplementaryLemmas.CuspFlip.graphic`.  It carries
sheet data for all cusp sheet data `S ⇉ S''`: the sheets `S` lie outside the surface and `S''`
inside.  Its four fold surfaces are the parts of two branches, which end at the cusps and are cut in
two by the 2D Morse points.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.CuspFlip

open GenericMap

/-- No two branches of the fold surfaces cross. -/
theorem crossing_two : graphic.crossing 2 = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨_, hg, h⟩ =>
    h (show (0 : Fin 2) ≠ 1 by decide) (isLocalBranchAt_unique (hg 0) (hg 1)).1

theorem smoothFold_eq (c : ℤˣ × ℤˣ) : graphic.smoothFold c = sheet c := by
  have e : graphic.smoothFold c = sheet c \ (closure (graphic.crossing 2) ∪ (⋃ a, arc a) ∪
      (({centre} : Finset (Fin 3 → ℝ)) : Set (Fin 3 → ℝ))) := rfl
  rw [e, crossing_two, closure_empty, empty_union]
  refine sdiff_eq_left.2 (disjoint_left.2 fun p hp h => ?_)
  rcases h with h | h
  · obtain ⟨a, h⟩ := mem_iUnion.1 h
    exact not_mem_sheet_of_mem_arc h hp
  · rw [Finset.coe_singleton] at h
    exact (centre_notMem c (true, 1)).1 (h ▸ hp)

theorem centre_mem_slab : centre ∈ slab :=
  mem_slab_iff.2 (by rw [centre, time_point]; norm_num)

/-- The slab is a chart of cusp type. -/
theorem kindIn_slab : graphic.kindIn slab = .cusp 0 := by
  classical
  unfold Graphic3D.kindIn
  rw [if_neg, if_neg, if_pos]
  · exact Or.inr ⟨⟨centre, Finset.mem_singleton_self _⟩, centre_mem_slab, Or.inr rfl⟩
  · rintro ⟨c, a, -, p, hp, h⟩
    exact not_mem_sheet_of_mem_arc hp.2 h
  · rintro ⟨p, -, h⟩
    exact absurd h (show (2 : Fin 4) ≠ 3 by decide)

variable {S S'' : Type} (w : CuspSheetData S S'')

/-- The sheet datum of the slab as one chart of cusp type. -/
def sheetData : SheetData graphic.locus graphic.kindIn (fun _ : Unit => slab) where
  loc := fun _ => .cusp w (n := 0) Fin.elim0 (fun k => k.elim0)
  kind_loc := fun _ => kindIn_slab.symm
  region := fun _ => sideEquiv.trans (Equiv.prodUnique _ _).symm
  glue := fun _ _ _ => Equiv.refl _
  cocycle := by intros; exact Equiv.ext fun _ => rfl

/-- The fold surfaces are connected. -/
theorem component_eq {c : ℤˣ × ℤˣ} (C : ConnectedComponents ↥(slab ∩ graphic.smoothFold c)) :
    componentSet C = sheet c := by
  obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe C
  have hsub : sheet c ⊆ slab ∩ graphic.smoothFold c := fun q hq =>
    ⟨hq.2, (smoothFold_eq c).superset hq⟩
  ext q
  exact ⟨fun ⟨h, _⟩ => (smoothFold_eq c).subset h.2, fun hq => ⟨hsub hq,
    SelfCrossing.mk_eq_mk_of_mem (isPreconnected_sheet c) hsub hq
      ((smoothFold_eq c).subset p.2.2)⟩⟩

/-- The fold surfaces of different branches meet only in cusps and in the flip. -/
theorem eq_point_of_mem_closure {c c' : ℤˣ × ℤˣ} (hc : c.2 ≠ c'.2) {p : Fin 3 → ℝ}
    (h : p ∈ closure (sheet c)) (h' : p ∈ closure (sheet c')) : point 0 (time p) = p := by
  have key {c : ℤˣ × ℤˣ} (h : p ∈ closure (sheet c)) :
      p ∈ surface ∧ 0 ≤ ((c.2 : ℤ) : ℝ) * cube p :=
    closure_minimal (t := {y ∈ surface | 0 ≤ ((c.2 : ℤ) : ℝ) * cube y})
      (fun y h => ⟨h.1.1, h.1.2.2.le⟩) (isClosed_surface.inter
        (isClosed_le continuous_const (continuous_sign c.2 continuous_cube))) h
  have h0 : cube p = 0 := by
    have h1 := (key h).2
    have h2 := (key h').2
    rcases Int.units_eq_one_or c.2 with e | e <;> rcases Int.units_eq_one_or c'.2 with e' | e' <;>
      rw [e] at h1 hc <;> rw [e'] at h2 hc <;>
      first | exact (hc rfl).elim | (push_cast at h1 h2; linarith)
  obtain ⟨r, hr⟩ := mem_surface_iff.1 (key h).1
  rw [← hr, cube_point] at h0
  have hr0 : r = 0 := by simpa using h0
  rwa [hr0] at hr

/-- Two fold surfaces continue each other only if they belong to one branch of the cusp. -/
theorem eq_of_isContinuationAt {c c' : ℤˣ × ℤˣ} {p : Fin 3 → ℝ}
    (h : IsContinuationAt (sheet c) (sheet c') p) : c.2 = c'.2 := by
  obtain ⟨hP, hP', h, hh, hd, hev⟩ := h
  by_contra hne
  have hp := eq_point_of_mem_closure hne hP hP'
  rw [← hp] at hP hh hd hev
  exact hd (fderiv_eq_zero (hh.of_le (by norm_cast)) hP (hev.mono fun q h hq => h (Or.inl hq)))

/-- The two fold surfaces of a branch continue each other at the 2D Morse points. -/
theorem isContinuationAt_morsePoint (σ σ' ρ : ℤˣ) :
    IsContinuationAt (sheet (σ, ρ)) (sheet (σ', ρ)) (morsePoint ρ) := by
  refine ⟨morsePoint_mem_closure σ ρ, morsePoint_mem_closure σ' ρ, depth,
    contDiff_depth.contDiffAt, fderiv_depth_ne_zero ρ, Eventually.of_forall fun q hq => ?_⟩
  have h {c : ℤˣ × ℤˣ} (h : q ∈ sheet c) : depth q = 0 := sub_eq_zero.2 h.1.1.symm
  exact hq.elim h h

/-- The wall of a fold surface: the surfaces of one branch have the same wall. -/
def wall (c : ℤˣ × ℤˣ) : ((sheetData w).loc ()).Wall :=
  .inl (if c.2 = 1 then 0 else 1, default)

/-- The fold surfaces and their walls. -/
def arcData : (sheetData w).ArcData graphic.smoothFold graphic.sheetIndex where
  wall := fun _ c _ => wall w c
  lower_side := fun _ c p hp C hC => by
    refine Prod.ext ((sideEquiv_eq ((smoothFold_eq c).subset hp.2) hC).trans ?_)
      (Subsingleton.elim _ _)
    exact decide_eq_false (units_ne_neg_self _).symm
  upper_side := fun _ c p hp C hC => by
    refine Prod.ext ((sideEquiv_eq ((smoothFold_eq c).subset hp.2) hC).trans ?_)
      (Subsingleton.elim _ _)
    exact decide_eq_true rfl
  glue_incl := fun _ _ _ _ _ _ _ _ _ _ _ _ he he' s =>
    congrFun (CuspPlane.isInclAt_unique he he') s
  wall_injOn := fun _ ⟨⟨σ, ρ⟩, C⟩ _ ⟨⟨σ', ρ'⟩, C'⟩ e => by
    obtain rfl : ρ = ρ' := by
      have e : (if ρ = 1 then (0 : Fin 2) else 1) = if ρ' = 1 then 0 else 1 :=
        (Prod.ext_iff.1 (Sum.inl_injective e)).1
      rcases Int.units_eq_one_or ρ with rfl | rfl <;>
        rcases Int.units_eq_one_or ρ' with rfl | rfl <;> simp at e ⊢
    rcases eq_or_ne σ σ' with rfl | hσ
    · left
      have hC := (component_eq C).trans (component_eq C').symm
      obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe C
      obtain ⟨h, e⟩ := hC.subset ⟨p.2, rfl⟩
      exact Sigma.ext rfl (heq_of_eq e)
    · right
      refine ⟨morsePoint ρ, morsePoint_mem ρ, ?_⟩
      rw [component_eq, component_eq]
      exact isContinuationAt_morsePoint σ σ' ρ
  wall_branch := fun _ x y p _ h => by
    rw [component_eq x.2, component_eq y.2] at h
    exact congrArg (fun ρ : ℤˣ => if ρ = 1 then (0 : Fin 2) else 1) (eq_of_isContinuationAt h)

/-- The slab is a normal-coordinate neighbourhood of the cusp flip. -/
theorem isModelNbhd : IsModelNbhd graphic.locus
    (fun ε => ⋃ (c) (_ : graphic.sheetIndex c = ε), graphic.sheet c) slab
      [SingularityType.cuspFlip.normalForm (-1, 1)] := by
  have h0 : flipChart centre = 0 := funext fun i => by
    fin_cases i <;> simp [flipChart, centre, point, time]
  have key {A B : Set (Fin 3 → ℝ)} (h : ∀ y ∈ slab, y ∈ A ↔ flipChart y ∈ B) :
      flipChart '' (A ∩ slab) = B ∩ flipChart '' slab := by
    rw [inter_comm B, ← image_inter_preimage, inter_comm A]
    congr 1
    ext y
    exact and_congr_right (h y)
  refine ⟨centre, centre_mem_slab, flipChart, isFlagChartAt_flipChart _, h0,
    contDiff_flipChart.contDiffOn, fun y _ y' _ e => ?_, key fun y hy => ?_,
      fun ε => key fun y hy => ?_⟩
  · have h2 : time y = time y' := congrFun e 2
    have h1 : (y 1 - time y ^ 3) / 27 = (y' 1 - time y' ^ 3) / 27 := congrFun e 1
    have h0 : (y 0 - time y ^ 2) / 3 = (y' 0 - time y' ^ 2) / 3 := congrFun e 0
    rw [h2] at h0 h1
    funext i
    fin_cases i
    · show y 0 = y' 0
      linarith
    · show y 1 = y' 1
      linarith
    · exact sub_left_injective h2
  · simp only [List.mem_singleton, iUnion_iUnion_eq_left]
    exact (mem_locus_iff hy).trans (flipChart_mem y).1
  · simp only [List.mem_singleton, iUnion_iUnion_eq_left]
    exact (mem_foldLocus_iff hy).trans ((flipChart_mem y).2 ε)

/-- The sheet data of the graphic for the cover of the slab by itself. -/
def sheetData3D : SheetData3D graphic (fun _ : Unit => slab) :=
  { toSheetData := sheetData w
    isOpen := fun _ => ⟨univ, isOpen_univ, (univ_inter _).symm⟩
    iUnion_eq := iUnion_const _
    no_quintuple := fun e => absurd (e.injective (Subsingleton.elim (e 0) (e 1))) (by decide)
    quadruple := fun e => absurd (e.injective (Subsingleton.elim (e 0) (e 1))) (by decide)
    triple := fun e => absurd (e.injective (Subsingleton.elim (e 0) (e 1))) (by decide)
    double := fun i j h => absurd (Subsingleton.elim i j) h
    contractible := fun _ => SelfCrossing.convex_slab.contractibleSpace ⟨centre, centre_mem_slab⟩
    model := fun _ => ⟨[SingularityType.cuspFlip.normalForm (-1, 1)], by
      rw [kindIn_slab]
      exact Or.inr (Or.inr ⟨(-1, 1), rfl⟩), by
      rw [kindIn_slab]
      exact isModelNbhd⟩
    arcs := arcData w
    middle := fun _ _ _ h => by
      rw [kindIn_slab] at h
      exact nomatch h }

/-- In a chart of cusp type the walls are the two arcs of the cusp. -/
theorem isBranchWall_of_kind {L : LocalSheetData} (h : L.kind = .cusp 0) (v v' : L.Wall) :
    L.IsBranchWall v ∧ (IsSameCuspArc L v v' → v = v') := by
  cases L with
  | folds F => exact nomatch h
  | swallowtail w => exact nomatch h
  | @cusp _ _ c n T hT =>
    obtain rfl : n = 0 := LocalKind.cusp.inj h
    rcases v with ⟨j, b⟩ | ⟨k, -⟩
    · rcases v' with ⟨j', b'⟩ | ⟨k, -⟩
      · exact ⟨trivial, fun e => congrArg Sum.inl (Prod.ext e (Subsingleton.elim _ _))⟩
      · exact k.elim0
    · exact k.elim0

/-- In all sheet data on the slab two fold surfaces have the same wall if and only if they belong to
one branch of the cusp: the 2D Morse points cut each branch in two. -/
theorem wall_eq_iff (D : SheetData3D graphic (fun _ : Unit => slab)) {c c' : ℤˣ × ℤˣ}
    (C : ConnectedComponents ↥(slab ∩ graphic.smoothFold c))
    (C' : ConnectedComponents ↥(slab ∩ graphic.smoothFold c')) :
    D.arcs.wall () c C = D.arcs.wall () c' C' ↔ c.2 = c'.2 := by
  have hw := isBranchWall_of_kind ((D.kind_loc ()).trans kindIn_slab) (D.arcs.wall () c C)
    (D.arcs.wall () c' C')
  constructor
  · intro e
    rcases D.arcs.wall_injOn () ⟨c, C⟩ hw.1 ⟨c', C'⟩ e with h | ⟨p, -, h⟩
    · exact congrArg (fun x => x.1.2) h
    · rw [component_eq, component_eq] at h
      exact eq_of_isContinuationAt h
  · intro e
    refine hw.2 (D.arcs.wall_branch () ⟨c, C⟩ ⟨c', C'⟩ (morsePoint c.2) (morsePoint_mem _) ?_)
    rw [component_eq, component_eq]
    obtain ⟨σ', ρ'⟩ := c'
    obtain rfl : c.2 = ρ' := e
    exact isContinuationAt_morsePoint c.1 σ' c.2

end ComplementaryLemmas.CuspFlip
