import Canon.CobordismProgram.Wall.Proofs.Planar.EventTimes
import Canon.CobordismProgram.Wall.Proofs.Planar.KnotMaps
import Canon.CobordismProgram.Wall.Proofs.Planar.RegularHeights
import Canon.CobordismProgram.Wall.Proofs.Planar.TimeChanges
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteProd

/-!
# Families of heights aligned to others with the same chain

For two regular heights with one chain, changes of the two times move the events of the first
linearly to those of the second, and the centres of its intervals with them.  Over finitely many
simplices a regular family is so joined to one with the centres of a second family of its chain,
the same signs on the levels as this one and still a height which increases in the last time.

## Main definitions

* `CobordismProgram.Walls.Planar.BoundedHeight.Alignable X Y c`: regular heights with a chain.
* `CobordismProgram.Walls.Planar.BoundedHeight.Alignable.height`: the first one, aligned in part.

## Main results

* `CobordismProgram.Walls.Planar.HeightFamily.exists_joined_aligned`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Filter Canon Canon.Bordism Topology
open CobordismProgram.Chains (Chain total)
open scoped unitInterval

noncomputable section

namespace CobordismProgram.Walls.Planar

variable {q : (Fin 2 → SimplexCategory)ᵒᵖ} {a b : SimplexCategory}

/-- A point between the values of two functions. -/
def blend {ι : Type*} (v : ℝ) (f g : ι → ℝ) (p : ι) : ℝ := (1 - v) * f p + v * g p

/-- Points between increasing functions increase. -/
theorem strictMono_blend {ι : Type*} [Preorder ι] {f g : ι → ℝ} (hf : StrictMono f)
    (hg : StrictMono g) (v : I) : StrictMono (blend v f g) := fun p p' h ↦ by
  have hf' := hf h
  have hg' := hg h
  simp only [blend]
  rcases v.2.1.eq_or_lt with e | e
  · rw [← e]
    linarith
  · exact add_lt_add_of_le_of_lt
      (mul_le_mul_of_nonneg_left hf'.le (sub_nonneg.2 v.2.2)) (mul_lt_mul_of_pos_left hg' e)

namespace BoundedHeight

/-- Two regular heights with a chain. -/
structure Alignable (X Y : BoundedHeight q a) (c : Chain q) : Prop where
  left : X.IsRegular
  right : Y.IsRegular
  chain_left : X.chain = c
  chain_right : Y.chain = c

namespace Alignable

variable {c : Chain q} {X Y : BoundedHeight q a} (A : Alignable X Y c)

/-- The events of the first height. -/
def leftEvents : TopologicalSimplex a.len → Fin ((q.unop 0).len + (total c).length + 1) → ℝ :=
  eventTimes X.isSheetHeight A.left.strictMono_mid fun s ↦
    (X.readHeight_eq_chain s).trans A.chain_left

/-- The events of the second height. -/
def rightEvents : TopologicalSimplex a.len → Fin ((q.unop 0).len + (total c).length + 1) → ℝ :=
  eventTimes Y.isSheetHeight A.right.strictMono_mid fun s ↦
    (Y.readHeight_eq_chain s).trans A.chain_right

/-- The change of the times at a stage. -/
def time (v : ℝ) (s : TopologicalSimplex a.len) : Fin 2 → ℝ → ℝ :=
  ![knotMap (blend v (A.leftEvents s) (A.rightEvents s)) (A.leftEvents s),
    knotMap (blend v (fun j ↦ (X.grid 1).mid j s) fun j ↦ (Y.grid 1).mid j s)
      fun j ↦ (X.grid 1).mid j s]

/-- The centres at a stage. -/
def centre (_ : Alignable X Y c) (v : ℝ) (i : Fin 2) (j : Fin ((q.unop i).len + 1))
    (s : TopologicalSimplex a.len) : ℝ :=
  blend v (fun j ↦ (X.grid i).mid j s) (fun j ↦ (Y.grid i).mid j s) j

/-- The change takes the centres to those of the first height. -/
theorem time_centre (v : I) (s : TopologicalSimplex a.len) (i : Fin 2)
    (j : Fin ((q.unop i).len + 1)) : A.time v s i (A.centre v i j s) = (X.grid i).mid j s := by
  match i, j with
  | 0, j =>
    have e : A.centre v 0 j s = blend v (A.leftEvents s) (A.rightEvents s) (cutEvent c j) := by
      simp only [centre, blend, leftEvents, rightEvents]
      erw [eventTimes_cut, eventTimes_cut]
    rw [e]
    exact (knotMap_knot (strictMono_blend (strictMono_eventTimes ..)
      (strictMono_eventTimes ..) v) _).trans (eventTimes_cut ..)
  | 1, j =>
    simp only [time, centre, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact knotMap_knot
      (strictMono_blend (A.left.strictMono_mid 1 s) (A.right.strictMono_mid 1 s) v) j

/-- The changes are smooth along the line, over parameters and stages. -/
theorem isSmoothAlongFibres_time (i : Fin 2) :
    IsSmoothAlongFibres (fun x : ℝ × (TopologicalSimplex a.len × I) ↦ A.time x.2.2 x.2.1 i x.1)
      univ := by
  have hev := (continuous_eventTimes X.isSheetHeight A.left.strictMono_mid fun s ↦
    (X.readHeight_eq_chain s).trans A.chain_left).comp (continuous_fst (Y := I))
  have hev' := (continuous_eventTimes Y.isSheetHeight A.right.strictMono_mid fun s ↦
    (Y.readHeight_eq_chain s).trans A.chain_right).comp (continuous_fst (Y := I))
  have hblend : ∀ {n : ℕ} {f g : TopologicalSimplex a.len × I → Fin n → ℝ},
      Continuous f → Continuous g → Continuous fun x ↦ blend (x.2 : ℝ) (f x) (g x) :=
    fun hf hg ↦ continuous_pi fun p ↦ by unfold blend; fun_prop
  match i with
  | 0 =>
    exact isSmoothAlongFibres_knotMap (hblend hev hev') hev fun x ↦
      strictMono_blend (strictMono_eventTimes ..) (strictMono_eventTimes ..) x.2
  | 1 =>
    have hm : ∀ Z : BoundedHeight q a,
        Continuous fun x : TopologicalSimplex a.len × I ↦ fun j ↦ (Z.grid 1).mid j x.1 := fun Z ↦
      continuous_pi fun j ↦ ((Z.grid 1).continuous_mid j).comp continuous_fst
    exact isSmoothAlongFibres_knotMap (hblend (hm X) (hm Y)) (hm X) fun x ↦
      strictMono_blend (A.left.strictMono_mid 1 x.1) (A.right.strictMono_mid 1 x.1) x.2

/-- The changes have positive derivatives. -/
theorem deriv_time_pos (v : I) (s : TopologicalSimplex a.len) (i : Fin 2) (t : ℝ) :
    0 < deriv (A.time v s i) t := by
  match i with
  | 0 =>
    exact deriv_knotMap_pos
      (strictMono_blend (strictMono_eventTimes ..) (strictMono_eventTimes ..) v)
      (strictMono_eventTimes ..) t
  | 1 =>
    exact deriv_knotMap_pos
      (strictMono_blend (A.left.strictMono_mid 1 s) (A.right.strictMono_mid 1 s) v)
      (A.left.strictMono_mid 1 s) t

/-- At the first stage the times are not changed. -/
theorem time_zero (s : TopologicalSimplex a.len) (i : Fin 2) (t : ℝ) : A.time 0 s i t = t := by
  have h : ∀ {n : ℕ} (f g : Fin n → ℝ), blend 0 f g = f := fun f g ↦
    funext fun p ↦ by simp [blend]
  match i with
  | 0 =>
    simp only [time, h, Matrix.cons_val_zero]
    exact knotMap_self (strictMono_eventTimes ..) t
  | 1 =>
    simp only [time, h, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact knotMap_self (A.left.strictMono_mid 1 s) t

/-- A radius for which the intervals about the centres of each stage go into the old ones. -/
def IsRadius (r : ℝ) : Prop :=
  ∀ s (v : I) i j,
    A.time v s i (A.centre v i j s - r) ∈ Ioo ((X.grid i).lo j s) ((X.grid i).hi j s) ∧
    A.time v s i (A.centre v i j s + r) ∈ Ioo ((X.grid i).lo j s) ((X.grid i).hi j s)

/-- All small radii are. -/
theorem eventually_isRadius : ∀ᶠ r in 𝓝[>] (0 : ℝ), A.IsRadius r := by
  have key : ∀ i j, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x : TopologicalSimplex a.len × I,
      A.time x.2 x.1 i (A.centre x.2 i j x.1 - r) ∈
          Ioo ((X.grid i).lo j x.1) ((X.grid i).hi j x.1) ∧
        A.time x.2 x.1 i (A.centre x.2 i j x.1 + r) ∈
          Ioo ((X.grid i).lo j x.1) ((X.grid i).hi j x.1) := fun i j ↦ by
    refine eventually_timeChange_mem_Ioo
      (T := fun x : ℝ × (TopologicalSimplex a.len × I) ↦ A.time x.2.2 x.2.1 i x.1)
      (continuousOn_univ.1 (A.isSmoothAlongFibres_time i).continuousOn)
      (((X.grid i).continuous_lo j).comp continuous_fst)
      (((X.grid i).continuous_hi j).comp continuous_fst) ?_ fun x ↦ ?_
    · have h₁ := ((X.grid i).continuous_mid j).comp (continuous_fst (Y := I))
      have h₂ := ((Y.grid i).continuous_mid j).comp (continuous_fst (Y := I))
      simp only [Function.comp_def] at h₁ h₂
      unfold centre blend
      fun_prop
    · change A.time x.2 x.1 i (A.centre x.2 i j x.1) ∈ _
      rw [A.time_centre]
      exact (X.grid i).mid_mem_Ioo j x.1
  filter_upwards [eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ key i j] with r hr s v i j
  exact hr i j (s, v)

variable (v : C(TopologicalSimplex a.len, I)) {r : ℝ} (hr : 0 < r)

/-- The grid at a stage. -/
def grid : IntervalGrid (fun i ↦ (q.unop i).len) a.len :=
  centredGrid (fun i j s ↦ A.centre (v s) i j s)
    (fun i j ↦ by
      have h₁ := (X.grid i).continuous_mid j
      have h₂ := (Y.grid i).continuous_mid j
      unfold centre blend
      fun_prop)
    (fun i s ↦ (strictMono_blend (A.left.strictMono_mid i s) (A.right.strictMono_mid i s)
      (v s)).monotone) hr

/-- The change of both times at a stage. -/
abbrev stageTime : Fin 2 → ℝ × TopologicalSimplex a.len → ℝ :=
  fun i x ↦ A.time (v x.2) x.2 i x.1

/-- The change at a stage is smooth along the line. -/
theorem isSmoothAlongFibres_stageTime (i : Fin 2) :
    IsSmoothAlongFibres (A.stageTime v i) univ :=
  ((A.isSmoothAlongFibres_time i).pullback
    (g := fun s ↦ (s, v s)) (by fun_prop)).mono fun _ _ ↦ mem_univ _

variable {v} (hrad : A.IsRadius r)

include hrad in
/-- The ends of the new intervals go into the old ones. -/
theorem grid_bounds (v : C(TopologicalSimplex a.len, I)) (i : Fin 2)
    (j : Fin ((q.unop i).len + 1)) (s : TopologicalSimplex a.len) :
    (X.grid i).lo j s ≤ A.stageTime v i ((A.grid v hr i).lo j s, s) ∧
      A.stageTime v i ((A.grid v hr i).hi j s, s) ≤ (X.grid i).hi j s :=
  ⟨(hrad s (v s) i j).1.1.le, (hrad s (v s) i j).2.2.le⟩

include hrad in
/-- The changed times of the new box are in the old box. -/
theorem mapsTo_box (v : C(TopologicalSimplex a.len, I)) :
    MapsTo (timeChange (A.stageTime v)) (A.grid v hr).box X.grid.box :=
  mapsTo_timeChange (fun i t s ↦ A.deriv_time_pos (v s) s i t)
    (fun i j s ↦ (A.grid_bounds hr hrad v i j s).1) fun i j s ↦ (A.grid_bounds hr hrad v i j s).2

variable (v) in
/-- **The first height aligned in part.** -/
def height : BoundedHeight q a where
  grid := A.grid v hr
  height z := X.height (timeChange (A.stageTime v) z)
  isSheetHeight := X.isSheetHeight.comp_timeChange (A.isSmoothAlongFibres_stageTime v)
    (fun i t s ↦ A.deriv_time_pos (v s) s i t) (fun i j s ↦ (A.grid_bounds hr hrad v i j s).1)
    fun i j s ↦ (A.grid_bounds hr hrad v i j s).2
  isBounded := isBounded_comp_timeChange X.isBounded
    (fun i t s ↦ A.deriv_time_pos (v s) s i t) (fun i j s ↦ (A.grid_bounds hr hrad v i j s).1)
    fun i j s ↦ (A.grid_bounds hr hrad v i j s).2

/-- The centres of the aligned height. -/
theorem mid_height (i : Fin 2) (j : Fin ((q.unop i).len + 1)) (s : TopologicalSimplex a.len) :
    ((A.height v hr hrad).grid i).mid j s = A.centre (v s) i j s :=
  show (A.grid v hr i).mid j s = _ by
    simp only [grid, IntervalFamily.mid, centredGrid]
    ring

/-- The aligned height is regular. -/
theorem isRegular_height : (A.height v hr hrad).IsRegular where
  strictMono_mid i s := by
    simp only [A.mid_height hr hrad]
    exact strictMono_blend (A.left.strictMono_mid i s) (A.right.strictMono_mid i s) (v s)
  timeSlope_pos z hz :=
    timeSlope_comp_timeChange_pos X.isSheetHeight A.left.timeSlope_pos
      (A.isSmoothAlongFibres_stageTime v) (fun i t s ↦ A.deriv_time_pos (v s) s i t)
      (fun i j s ↦ (A.grid_bounds hr hrad v i j s).1)
      (fun i j s ↦ (A.grid_bounds hr hrad v i j s).2) z hz

/-- At the first stage it refines the first height. -/
theorem height_refines (h : ∀ s, (v s : ℝ) = 0) : (A.height v hr hrad).Refines X where
  lo_le i j s := by
    have := (A.grid_bounds hr hrad v i j s).1
    rwa [stageTime, h, A.time_zero] at this
  hi_le i j s := by
    have := (A.grid_bounds hr hrad v i j s).2
    rwa [stageTime, h, A.time_zero] at this
  eqOn z _ := congrArg X.height
    (Prod.ext (funext fun i ↦ by simp [timeChange, stageTime, h, A.time_zero]) rfl)

/-- At the last stage it has the centres of the second height. -/
theorem mid_height_one (h : ∀ s, (v s : ℝ) = 1) (i : Fin 2) (j : Fin ((q.unop i).len + 1))
    (s : TopologicalSimplex a.len) :
    ((A.height v hr hrad).grid i).mid j s = (Y.grid i).mid j s := by
  rw [A.mid_height hr hrad, centre, blend, h]
  ring

/-- **At the last stage it has the signs of the second height on the levels.** -/
theorem pos_iff_height_one (h : ∀ s, (v s : ℝ) = 1) (s : TopologicalSimplex a.len) {t : ℝ}
    (ht : t ∈ Icc ((Y.grid 0).mid 0 s) ((Y.grid 0).mid (Fin.last _) s))
    (j : Fin ((q.unop 1).len + 1)) :
    0 < levelValues (A.height v hr hrad).grid (A.height v hr hrad).height (t, s) j ↔
      0 < levelValues Y.grid Y.height (t, s) j := by
  have hb : ∀ {n : ℕ} (f g : Fin n → ℝ), blend 1 f g = g := fun f g ↦
    funext fun p ↦ by simp [blend]
  have hφ : StrictMono (A.time (v s) s 0) :=
    strictMono_of_deriv_pos fun t ↦ A.deriv_time_pos (v s) s 0 t
  refine (Iff.trans (pos_iff_of_eventTimes s X.isSheetHeight A.left.strictMono_mid
    (fun s ↦ (X.readHeight_eq_chain s).trans A.chain_left) Y.isSheetHeight A.right.strictMono_mid
    (fun s ↦ (Y.readHeight_eq_chain s).trans A.chain_right) s hφ (fun p ↦ ?_) ht j) ?_).symm
  · simp only [time, h, hb, Matrix.cons_val_zero]
    exact knotMap_knot (strictMono_eventTimes ..) p
  · refine iff_of_eq (congrArg (0 < ·) ?_)
    have e₁ := A.time_centre (v s) s 1 j.rev
    change X.height _ = X.height _
    refine congrArg X.height (Prod.ext (funext (Fin.forall_fin_two.2 ⟨rfl, ?_⟩)) rfl)
    change (X.grid 1).mid j.rev s = A.time (v s) s 1 (((A.height v hr hrad).grid 1).mid j.rev s)
    rw [A.mid_height hr hrad, e₁]

end Alignable

/-- Events of pulled back heights. -/
theorem Same.eventTimes_eq {X : BoundedHeight q b} {X' : BoundedHeight q a} {f : a ⟶ b}
    (h : (X.pull f).Same X') {c : Chain q} (hX : IsSeparated X.grid) (hX' : IsSeparated X'.grid)
    (hc : ∀ s, readHeight X.isSheetHeight s = c) (hc' : ∀ s, readHeight X'.isSheetHeight s = c)
    (s : TopologicalSimplex a.len) :
    eventTimes X'.isSheetHeight hX' hc' s =
      eventTimes X.isSheetHeight hX hc (TopologicalSimplex.map f s) := by
  refine eventTimes_congr (TopologicalSimplex.map f s) X.isSheetHeight hX hc hX' hc'
    (fun i ↦ h.mid_eq 0 i s)
    fun t ht ↦ funext fun j ↦ ?_
  have hmem : levelPoint X'.grid (t, s) j ∈ (X.pull f).grid.box := by
    rw [h.grid_eq]
    exact levelPoint_mem _ (mem_timeSpan _ ht) j
  change X'.height _ = X.height _
  rw [← h.eqOn hmem]
  change X.height _ = X.height _
  refine congrArg X.height (Prod.ext (funext (Fin.forall_fin_two.2 ⟨rfl, ?_⟩)) rfl)
  exact h.mid_eq 1 j.rev s

namespace Alignable

variable {c : Chain q} {X Y : BoundedHeight q b} {X' Y' : BoundedHeight q a} {f : a ⟶ b}
  (A : Alignable X Y c) (A' : Alignable X' Y' c) (hX : (X.pull f).Same X') (hY : (Y.pull f).Same Y')

include hX hY

/-- The centres are natural. -/
theorem centre_map (v : ℝ) (i : Fin 2) (j : Fin ((q.unop i).len + 1))
    (s : TopologicalSimplex a.len) :
    A'.centre v i j s = A.centre v i j (TopologicalSimplex.map f s) := by
  simp only [centre, blend, hX.mid_eq, hY.mid_eq]

/-- The changes of the times are natural. -/
theorem time_map (v : ℝ) (s : TopologicalSimplex a.len) :
    A'.time v s = A.time v (TopologicalSimplex.map f s) := by
  simp only [time, leftEvents, rightEvents, hX.mid_eq, hY.mid_eq,
    hX.eventTimes_eq A.left.strictMono_mid A'.left.strictMono_mid
      (fun s ↦ (X.readHeight_eq_chain s).trans A.chain_left),
    hY.eventTimes_eq A.right.strictMono_mid A'.right.strictMono_mid
      (fun s ↦ (Y.readHeight_eq_chain s).trans A.chain_right)]

/-- Radii pass to faces. -/
theorem IsRadius.map {r : ℝ} (h : A.IsRadius r) : A'.IsRadius r := fun s v i j ↦ by
  rw [A.time_map A' hX hY, A.centre_map A' hX hY, ← hX.grid_eq]
  exact h _ v i j

/-- **The aligned heights are natural.** -/
theorem same_height {v : C(TopologicalSimplex b.len, I)} {r : ℝ} (hr : 0 < r)
    (hrad : A.IsRadius r) (hrad' : A'.IsRadius r) :
    ((A.height v hr hrad).pull f).Same
      (A'.height (v.comp (TopologicalSimplex.map f)) hr hrad') := by
  have hgrid : (A.grid v hr).reindex (fun _ ↦ OrderHom.id) f =
      A'.grid (v.comp (TopologicalSimplex.map f)) hr := by
    funext i
    ext j s
    · change A.centre _ i j _ - r = A'.centre _ i j s - r
      rw [A.centre_map A' hX hY]
      rfl
    · change A.centre _ i j _ + r = A'.centre _ i j s + r
      rw [A.centre_map A' hX hY]
      rfl
  refine ⟨hgrid, fun z hz ↦ ?_⟩
  have hz₀ : z ∈ (A'.grid (v.comp (TopologicalSimplex.map f)) hr).box := by
    rw [← hgrid]
    exact hz
  have hz' : timeChange (A'.stageTime (v.comp (TopologicalSimplex.map f))) z ∈
      (X.pull f).grid.box := by
    rw [hX.grid_eq]
    exact A'.mapsTo_box hr hrad' _ hz₀
  change X.height _ = X'.height _
  rw [← hX.eqOn hz']
  change X.height _ = X.height _
  refine congrArg X.height (Prod.ext (funext fun i ↦ ?_) rfl)
  change A.time _ _ i (z.1 i) = A'.time _ z.2 i (z.1 i)
  rw [A.time_map A' hX hY]
  rfl

end Alignable

end BoundedHeight

namespace HeightFamily

variable {S : SSet.{0}}

/-- **A regular family is joined to one with the centres and signs of another with its chain**,
over finitely many simplices. -/
theorem exists_joined_aligned [S.Finite] (D E : HeightFamily q S)
    (hD : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L), (D.value z).IsRegular)
    (hE : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L), (E.value z).IsRegular)
    {c : Chain q} (hDc : D.HasChain c) (hEc : E.HasChain c) :
    ∃ D' : HeightFamily q S, Relation.EqvGen Joined D D' ∧
      ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L), (D'.value z).IsRegular ∧
        (∀ i j s, ((D'.value z).grid i).mid j s = ((E.value z).grid i).mid j s) ∧
        ∀ s, ∀ t ∈ Icc (((E.value z).grid 0).mid 0 s) (((E.value z).grid 0).mid (Fin.last _) s),
          ∀ j, 0 < levelValues (D'.value z).grid (D'.value z).height (t, s) j ↔
            0 < levelValues (E.value z).grid (E.value z).height (t, s) j := by
  have A : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L),
      BoundedHeight.Alignable (D.value z) (E.value z) c := fun z ↦ ⟨hD z, hE z, hDc z, hEc z⟩
  obtain ⟨r, hrad, hr⟩ := ((eventually_forall_simplices (fun {L} z r ↦ (A (L := L) z).IsRadius r)
    (fun {L L'} f z r h ↦ BoundedHeight.Alignable.IsRadius.map (A (L := L) z)
      (A (L := L') (S.map f z)) (D.same_map f z) (E.same_map f z) h)
    fun {L} z ↦ (A (L := L) z).eventually_isRadius).and self_mem_nhdsWithin).exists
  let H : HeightFamily q (S ⊗ Δ[1]) :=
    { value := fun {L} x ↦ (A (L := L) x.1).height (edgeParam x.2) hr (hrad L x.1)
      same_map := fun {L L'} f x ↦ by
        have h := (A (L := L) x.1).same_height (A (L := L') (S.map f x.1)) (D.same_map f x.1)
          (E.same_map f x.1) (v := edgeParam x.2) hr (hrad L x.1) (hrad L' _)
        rw [← edgeParam_map] at h
        exact h }
  refine ⟨H.comp SSet.ι₁, .trans _ (H.comp SSet.ι₀) _ (.rel _ _ (joined_of_refines fun {L} z ↦ ?_))
    (.rel _ _ ⟨H, fun _ ↦ BoundedHeight.Same.refl _, fun _ ↦ BoundedHeight.Same.refl _⟩),
    fun {L} z ↦ ⟨?_, ?_, ?_⟩⟩
  · exact (A (L := L) z).height_refines hr (hrad L z) (edgeParam_ι₀ z)
  · exact (A (L := L) z).isRegular_height hr (hrad L z)
  · exact (A (L := L) z).mid_height_one hr (hrad L z) (edgeParam_ι₁ z)
  · exact fun s t ht j ↦ (A (L := L) z).pos_iff_height_one hr (hrad L z) (edgeParam_ι₁ z) s ht j

end HeightFamily

end CobordismProgram.Walls.Planar

end
