import Canon.CobordismGeneral.Values.Proofs.CapBoundary.PatchFields
import Canon.CobordismProgram.Wall.Proofs.Halves.HalfTilt

/-!
# Legs: graphs over the time with sliced values

In dimension one finitely many graphs over the time, moving with a stage, carry sliced values
given by a direction of last times and a factor: both vectors are multiples of the velocity of the
graph, along the direction turned by a right angle.  Over a grid of intervals within a fixed range
of times they are families of sliced bordisms, one label for each graph, natural in the simplex of
parameters.

## Main definitions

* `CobordismProgram.Walls.Legs m k`: the graphs with their values.
* `CobordismProgram.Walls.Legs.member`: their families.

## Main results

* `CobordismProgram.Walls.Legs.mem_part_member`, `value_member`: the points and values.
* `CobordismProgram.Walls.Legs.member_mem`: membership among the sliced walls with a condition.
-/

open CategoryTheory Opposite Set Function Canon.Bordism
open CobordismLow (Patches MovingGrid Local.Index)
open CobordismLow.Opens (value fieldBord)
open CobordismGeneral.Slices (slicedType LastTimes)
open CobordismGeneral.Values (patchField)
open scoped unitInterval ContDiff

noncomputable section

namespace CobordismProgram.Walls

/-- A vector of the plane as last times, the first unit vector standing for zero. -/
def nonzeroTimes (b : Fin 2 → ℝ) : LastTimes 1 :=
  if h : b = 0 then ⟨Pi.single 0 1, fun e ↦ by simpa using congrFun e 0⟩ else ⟨b, h⟩

/-- A nonzero vector stands for itself. -/
theorem nonzeroTimes_val {b : Fin 2 → ℝ} (h : b ≠ 0) : (nonzeroTimes b).1 = b := by
  rw [nonzeroTimes, dif_neg h]

/-- The vectors along a line orthogonal to given last times. -/
def lineTuple (b : Fin 2 → ℝ) (r : ℝ) (u : Ambient 1) : Fin 2 → Ambient 1 :=
  ![(-(r * b 1)) • u, (r * b 0) • u]

/-- They are admissible on the line. -/
theorem isAdmissible_lineTuple {b : LastTimes 1} {r : ℝ} (hr : r ≠ 0) {u : Ambient 1} (hu : u ≠ 0) :
    (slicedType 1).IsAdmissible (Submodule.span ℝ {u}) (lineTuple b.1 r u, b) := by
  obtain ⟨b, hb⟩ := b
  have hb' : b 0 ≠ 0 ∨ b 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact hb (funext fun i ↦ by fin_cases i <;> simp [h.1, h.2])
  refine ⟨le_antisymm (Submodule.span_le.2 (range_subset_iff.2 fun i ↦ ?_))
    ((Submodule.span_singleton_le_iff_mem _ _).2 ?_), ?_, fun c hc ↦ ?_⟩
  · fin_cases i <;> exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)
  · rcases hb' with h | h
    · have e := Submodule.smul_mem (Submodule.span ℝ (range (lineTuple b r u))) (r * b 0)⁻¹
        (Submodule.subset_span (mem_range_self (1 : Fin 2)))
      rwa [show (r * b 0)⁻¹ • lineTuple b r u 1 = u from
        inv_smul_smul₀ (mul_ne_zero hr h) u] at e
    · have e := Submodule.smul_mem (Submodule.span ℝ (range (lineTuple b r u))) (-(r * b 1))⁻¹
        (Submodule.subset_span (mem_range_self (0 : Fin 2)))
      rwa [show (-(r * b 1))⁻¹ • lineTuple b r u 0 = u from
        inv_smul_smul₀ (neg_ne_zero.2 (mul_ne_zero hr h)) u] at e
  · change ∑ j : Fin 2, b j • lineTuple b r u j = 0
    simp only [Fin.sum_univ_two, lineTuple, Matrix.cons_val_zero, Matrix.cons_val_one, smul_smul]
    rw [← add_smul, show b 0 * -(r * b 1) + b 1 * (r * b 0) = 0 by ring, zero_smul]
  · change ∑ j : Fin 2, c j • lineTuple b r u j = 0 at hc
    simp only [Fin.sum_univ_two, lineTuple, Matrix.cons_val_zero, Matrix.cons_val_one, smul_smul,
      ← add_smul] at hc
    have h0 : c 1 * b 0 = c 0 * b 1 := by
      have := (smul_eq_zero.1 hc).resolve_right hu
      refine mul_left_cancel₀ hr ?_
      linear_combination this
    rcases hb' with h | h
    · refine ⟨c 0 / b 0, funext fun i ↦ ?_⟩
      fin_cases i
      · simp [h]
      · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
        field_simp
        linear_combination h0
    · refine ⟨c 1 / b 1, funext fun i ↦ ?_⟩
      fin_cases i
      · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul]
        field_simp
        linear_combination -h0
      · simp [h]

/-- The times over which legs run. -/
def legRange : Set ℝ := Ioo (-(1 / 2)) 1

/-- The times and stages of legs. -/
def legStages : Set (ℝ × ℝ) := legRange ×ˢ Icc 0 1

/-- **Graphs over the time with sliced values**, moving with a stage. -/
structure Legs (m k : ℕ) where
  /-- The intervals. -/
  grid : MovingGrid I fun _ : Fin 1 ↦ k
  span_subset : ∀ (s : I) (t : Fin 1 → ℝ), t ∈ grid.span s → t 0 ∈ legRange
  /-- The first position, by the time and the stage. -/
  height : Fin m → ℝ × ℝ → ℝ
  contDiffOn_height : ∀ i, ContDiffOn ℝ ∞ (height i) (legRange ×ˢ univ)
  bounded_height : ∀ i, Bornology.IsBounded (height i '' legStages)
  injective_height : ∀ q ∈ legStages, Injective fun i ↦ height i q
  /-- The last times. -/
  dir : Fin m → ℝ × ℝ → Fin 2 → ℝ
  continuousOn_dir : ∀ i, ContinuousOn (dir i) legStages
  dir_ne_zero : ∀ i, ∀ q ∈ legStages, dir i q ≠ 0
  /-- The factor of the vectors. -/
  scale : Fin m → ℝ × ℝ → ℝ
  continuousOn_scale : ∀ i, ContinuousOn (scale i) legStages
  scale_ne_zero : ∀ i, ∀ q ∈ legStages, scale i q ≠ 0

namespace Legs

variable {m k : ℕ} (L : Legs m k)

/-- The graphs as patches over the stages. -/
abbrev patches : Patches I 1 m where
  num := m
  coords := 1
  label i := i
  dom _ := {q | q.1 ∈ L.grid.span q.2}
  param i q := (fun _ ↦ L.height i (q.1 0, q.2), q.1)
  frame _ _ j := Pi.single j 1

/-- The graph map with a real stage. -/
theorem contDiffOn_param (i : Fin m) :
    ContDiffOn ℝ ∞ (fun q : (Fin 1 → ℝ) × ℝ ↦
      ((fun _ : Fin 1 ↦ L.height i (q.1 0, q.2)), q.1)) {q | q.1 0 ∈ legRange} :=
  (contDiffOn_pi.2 fun _ ↦ (L.contDiffOn_height i).comp
    (((contDiff_apply ℝ ℝ (0 : Fin 1)).comp contDiff_fst).prodMk contDiff_snd).contDiffOn
    fun _ hq ↦ ⟨hq, trivial⟩).prodMk contDiff_fst.contDiffOn

/-- The domain of the times and stages is open. -/
theorem isOpen_dom : IsOpen {q : (Fin 1 → ℝ) × I | q.1 ∈ L.grid.span q.2} := by
  have h : {q : (Fin 1 → ℝ) × I | q.1 ∈ L.grid.span q.2} =
      {q | L.grid.lo 0 0 q.2 < q.1 0} ∩ {q | q.1 0 < L.grid.hi 0 (Fin.last k) q.2} :=
    Set.ext fun q ↦ ⟨fun hq ↦ hq 0, fun hq r ↦ by
      obtain rfl : r = 0 := Subsingleton.elim (α := Fin 1) r 0
      exact hq⟩
  exact h ▸ (isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))

/-- Times of the domain lie among those of legs. -/
theorem mem_legStages {q : (Fin 1 → ℝ) × I} (hq : q.1 ∈ L.grid.span q.2) :
    (q.1 0, (q.2 : ℝ)) ∈ legStages :=
  ⟨L.span_subset _ _ hq, q.2.2⟩

/-- The graphs are smooth along the times. -/
theorem smooth_param (i : Fin m) :
    IsSmoothAlongFibres (L.patches.param i) (L.patches.dom i) := by
  have hU : IsOpen {q : (Fin 1 → ℝ) × ℝ | q.1 0 ∈ legRange} :=
    isOpen_Ioo.preimage ((continuous_apply (0 : Fin 1)).comp continuous_fst)
  have h : IsSmoothAlongFibres
      (fun q : (Fin 1 → ℝ) × I ↦ ((fun _ : Fin 1 ↦ L.height i (q.1 0, (q.2 : ℝ))), q.1))
      {q | q.1 0 ∈ legRange} :=
    IsSmoothAlongFibres.pullback (P := ℝ) (IsSmoothAlongFibres.of_contDiffOn_prod hU
      (L.contDiffOn_param i)) continuous_subtype_val
  exact h.mono fun q hq ↦ L.span_subset q.2 q.1 hq

/-- The derivative of a graph moves the time as given. -/
theorem deriv_snd {i : Fin m} {q : (Fin 1 → ℝ) × I} (hq : q.1 ∈ L.grid.span q.2) (w : Fin 1 → ℝ) :
    (L.patches.deriv i q w).2 = w := by
  have h : HasFDerivAt (fun e ↦ L.patches.param i (e, q.2)) (L.patches.deriv i q) q.1 :=
    ((L.smooth_param i).1 q hq).differentiableAt (by simp) |>.hasFDerivAt
  exact congrArg (fun A : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ) ↦ A w)
    (h.snd.unique (hasFDerivAt_id q.1))

/-- The velocity of a graph. -/
def velocity (i : Fin m) (q : (Fin 1 → ℝ) × I) : Ambient 1 :=
  inclLinear 1 1 (L.patches.deriv i q fun _ ↦ 1)

/-- The velocity moves the time at rate one. -/
theorem velocity_snd {i : Fin m} {q : (Fin 1 → ℝ) × I} (hq : q.1 ∈ L.grid.span q.2) :
    (L.velocity i q).2 = fun _ ↦ 1 := by
  have h := L.deriv_snd (i := i) hq fun _ ↦ 1
  simp [velocity, inclLinear, h]

/-- The first position of the velocity is the derivative of the height. -/
theorem wallCoord_velocity {i : Fin m} {q : (Fin 1 → ℝ) × I} (hq : q.1 ∈ L.grid.span q.2) {d : ℝ}
    (hd : HasDerivAt (fun t ↦ L.height i (t, q.2)) d (q.1 0)) :
    wallCoord (L.velocity i q) = d := by
  have h : HasFDerivAt (fun e ↦ L.patches.param i (e, q.2)) (L.patches.deriv i q) q.1 :=
    ((L.smooth_param i).1 q hq).differentiableAt (by simp) |>.hasFDerivAt
  have h1 : HasFDerivAt (fun e : Fin 1 → ℝ ↦ (L.patches.param i (e, q.2)).1 0)
      ((ContinuousLinearMap.proj 0).comp
        ((ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)).comp (L.patches.deriv i q))) q.1 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt.comp q.1 h.fst
  have h2 := hd.hasFDerivAt.comp q.1
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt
  have e := congrArg (fun A : (Fin 1 → ℝ) →L[ℝ] ℝ ↦ A fun _ ↦ 1) (h1.unique h2)
  simp [velocity, wallCoord, inclLinear] at e ⊢
  exact e

/-- The value at a time and stage of a graph. -/
def patchValue (i : Fin m) (q : (Fin 1 → ℝ) × I) : (slicedType 1).Value :=
  (lineTuple (L.dir i (q.1 0, q.2)) (L.scale i (q.1 0, q.2)) (L.velocity i q),
    nonzeroTimes (L.dir i (q.1 0, q.2)))

/-- The graphs are placed in their grid. -/
theorem isPlaced : L.patches.IsPlaced L.grid where
  isOpen _ := L.isOpen_dom
  smooth := L.smooth_param
  continuousOn_frame _ := continuousOn_const
  inj {s i i' u u'} hu _ h := by
    obtain rfl : u = u' := congrArg Prod.snd h
    exact ⟨L.injective_height _ (L.mem_legStages hu) (congrFun (congrArg Prod.fst h) 0), rfl⟩
  injective_deriv hq w w' h :=
    (L.deriv_snd hq w).symm.trans ((congrArg Prod.snd h).trans (L.deriv_snd hq w'))
  frame_indep _ := Pi.linearIndependent_single_one (Fin 1) ℝ
  mem_span hq := hq
  proper i K hK hKspan := by
    convert hK using 1
    exact Set.ext fun q ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨hKspan q h, h⟩⟩
  bounded i := by
    refine (Bornology.forall_isBounded_image_eval_iff.1 fun j ↦ ?_)
    refine (L.bounded_height i).subset ?_
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨_, L.mem_legStages hq, rfl⟩
  regular hq r j _ w := ⟨w, fun r' _ ↦ congrFun (L.deriv_snd hq w) r'⟩

/-- The velocity is continuous. -/
theorem continuousOn_velocity (i : Fin m) : ContinuousOn (L.velocity i) (L.patches.dom i) :=
  (inclLinear 1 1).continuous.comp_continuousOn
    (((L.smooth_param i).fibreDeriv (L.isPlaced.isOpen i)).continuousOn.clm_apply
      continuousOn_const)

/-- The values depend continuously on times and stages. -/
theorem continuousOn_patchValue (i : Fin m) :
    ContinuousOn (L.patchValue i) (L.patches.dom i) := by
  have hc : Continuous fun q : (Fin 1 → ℝ) × I ↦ (q.1 0, (q.2 : ℝ)) :=
    ((continuous_apply 0).comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  have hb : ContinuousOn (fun q : (Fin 1 → ℝ) × I ↦ L.dir i (q.1 0, q.2)) (L.patches.dom i) :=
    (L.continuousOn_dir i).comp hc.continuousOn fun q hq ↦ L.mem_legStages hq
  have hr : ContinuousOn (fun q : (Fin 1 → ℝ) × I ↦ L.scale i (q.1 0, q.2)) (L.patches.dom i) :=
    (L.continuousOn_scale i).comp hc.continuousOn fun q hq ↦ L.mem_legStages hq
  refine ContinuousOn.prodMk (continuousOn_pi.2 fun j ↦ ?_) ?_
  · fin_cases j
    · exact ((hr.mul ((continuous_apply 1).comp_continuousOn hb)).neg).smul
        (L.continuousOn_velocity i)
    · exact (hr.mul ((continuous_apply 0).comp_continuousOn hb)).smul
        (L.continuousOn_velocity i)
  · exact continuousOn_iff_continuous_domRestrict.2 (continuous_induced_rng.2
      ((continuousOn_iff_continuous_domRestrict.1 hb).congr fun q ↦
        (nonzeroTimes_val (L.dir_ne_zero i _ (L.mem_legStages q.2))).symm))

/-- The values are admissible on the lines of the graphs. -/
theorem isAdmissible_patchValue (i : Fin m) (q : (Fin 1 → ℝ) × I) (hq : q ∈ L.patches.dom i) :
    (slicedType 1).IsAdmissible ((LinearMap.range (L.patches.deriv i q).toLinearMap).map
      (inclLinear 1 1).toLinearMap) (L.patchValue i q) := by
  have hne := L.dir_ne_zero i _ (L.mem_legStages hq)
  have hu : L.velocity i q ≠ 0 := fun e ↦ by
    simpa [L.velocity_snd hq] using congrArg (fun v : Ambient 1 ↦ v.2 0) e
  have hW : (LinearMap.range (L.patches.deriv i q).toLinearMap).map (inclLinear 1 1).toLinearMap =
      Submodule.span ℝ {L.velocity i q} := by
    have hone : Submodule.span ℝ {(fun _ ↦ 1 : Fin 1 → ℝ)} = ⊤ :=
      top_unique fun w _ ↦ Submodule.mem_span_singleton.2 ⟨w 0, funext fun j ↦ by
        simp [Subsingleton.elim j 0]⟩
    rw [LinearMap.range_eq_map, ← hone, Submodule.map_span, Submodule.map_span, image_singleton,
      image_singleton]
    rfl
  rw [hW, patchValue]
  conv => arg 3; arg 1; rw [← nonzeroTimes_val hne]
  exact isAdmissible_lineTuple (L.scale_ne_zero i _ (L.mem_legStages hq)) hu

variable {a b : SimplexCategory}

/-- **The family of the legs** over a map of parameters to the stages. -/
def member (g : C(Canon.TopologicalSimplex a.len, I)) :
    StructuredFamily (fieldStructure (slicedType 1)) m (fun _ : Fin 1 ↦ k) a :=
  patchField L.isPlaced L.continuousOn_patchValue L.isAdmissible_patchValue g

variable (g : C(Canon.TopologicalSimplex a.len, I))

/-- A time of a leg by its coordinate. -/
theorem point_eq_iff (i : Fin m) (u : Fin 1 → ℝ) (s : I) (e : Ambient 1) :
    L.patches.point i (u, s) = e ↔ e = (Pi.single 0 (L.height i (u 0, s)), u) := by
  have h : L.patches.point i (u, s) = (Pi.single 0 (L.height i (u 0, s)), u) := by
    refine Prod.ext (funext fun j ↦ ?_) rfl
    rcases eq_or_ne j 0 with rfl | hj
    · simp [Patches.point, inclLinear]
    · simp [Patches.point, inclLinear, hj]
  rw [h, eq_comm]

/-- **The points of a leg.** -/
theorem mem_part_member {β : Fin m} {p : Point 1 a.len} :
    p ∈ (L.member g).family.part β ↔ p.1.2 ∈ L.grid.span (g p.2) ∧
      p.1.1 = Pi.single 0 (L.height β (p.1.2 0, g p.2)) := by
  change p ∈ L.patches.piece g (fun i ↦ L.patches.label i = β) ↔ _
  rw [Patches.mem_piece_iff]
  constructor
  · rintro ⟨i, u, rfl, hu, he⟩
    rw [point_eq_iff] at he
    obtain ⟨h1, h2⟩ : p.1.1 = _ ∧ p.1.2 = u := ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
    rw [h2]
    exact ⟨hu, h1⟩
  · rintro ⟨hu, he⟩
    exact ⟨β, p.1.2, rfl, hu, (point_eq_iff L β _ _ _).2 (Prod.ext he rfl)⟩

/-- The points of the family of the legs. -/
theorem mem_total_member {p : Point 1 a.len} :
    p ∈ (L.member g).family.total ↔ p.1.2 ∈ L.grid.span (g p.2) ∧
      ∃ i, p.1.1 = Pi.single 0 (L.height i (p.1.2 0, g p.2)) := by
  simp only [BordismFamily.total, mem_iUnion, mem_part_member, exists_and_left]

/-- **The value at a point of a leg.** -/
theorem value_member (p : (L.member g).family.total) {i : Fin m}
    (hi : p.1.1.1 = Pi.single 0 (L.height i (p.1.1.2 0, g p.1.2))) :
    value (L.member g) p = L.patchValue i (p.1.1.2, g p.1.2) :=
  CobordismGeneral.Values.value_patchField _ _ _ g p (i := i) (u := p.1.1.2)
    (((L.mem_total_member g).1 p.2).1) ((point_eq_iff L i _ _ _).2 (Prod.ext hi rfl))

/-- The family is natural in the simplex of parameters. -/
theorem member_comp_map (f : b ⟶ a) :
    L.member (g.comp (Canon.TopologicalSimplex.map f)) =
      (L.member g).reindex some (fun _ ↦ OrderHom.id) f :=
  CobordismGeneral.Values.patchField_comp_map _ _ _ g f

/-- **The legs are sliced walls** where at the wall, off the intervals, the last vector points to
the positive side, and the condition holds everywhere. -/
theorem member_mem {d : Local.Index 1} {l : SimplexCategoryᵒᵖ} {K : ℝ → (Fin 2 → ℝ) → Prop}
    (g : C(Canon.TopologicalSimplex l.unop.len, I))
    {x : ((fieldBord (slicedType 1)).obj d).obj l} {φ : Fin m → Option (Fin _)}
    {γ : ∀ r, Fin ((d.2.unop r).len + 1) →o Fin (k + 1)}
    (hx : x = (L.member g).reindex φ γ (𝟙 _))
    (hwall : ∀ i (t : Fin 1 → ℝ) (s : I), t ∈ L.grid.span s → L.height i (t 0, s) = 0 →
      (∀ j, t 0 ∉ Icc (L.grid.lo 0 j s) (L.grid.hi 0 j s)) ∧
        0 < L.scale i (t 0, s) * L.dir i (t 0, s) 0 * wallCoord (L.velocity i (t, s)))
    (hK : ∀ i (t : Fin 1 → ℝ) (s : I), t ∈ L.grid.span s →
      K (L.height i (t 0, s)) (L.dir i (t 0, s))) :
    (slicedWallSubOn K).Mem x := by
  have hA : IsTransverse (L.member g).family ∧ IsSliceInward (L.member g) ∧
      HasSliceCondition K (L.member g) := by
    refine ⟨fun p hp h0 ↦ ?_, fun q hq ↦ ?_, fun q ↦ ?_⟩
    · obtain ⟨hu, i, hi⟩ := (L.mem_total_member g).1 hp
      have h0' : L.height i (p.1.2 0, g p.2) = 0 := by
        simpa [wallCoord, hi] using h0
      obtain ⟨hoff, hpos⟩ := hwall i _ _ hu h0'
      refine ⟨⟨L.velocity i (p.1.2, g p.2), ?_, right_ne_zero_of_mul hpos.ne'⟩,
        fun r j hj ↦ absurd ?_ (hoff j)⟩
      · change _ ∈ verticalTangent (L.isPlaced.family g).total p
        rw [L.isPlaced.total_family, L.isPlaced.verticalTangent_piece g _ trivial hu
          ((point_eq_iff L i _ _ _).2 (Prod.ext hi rfl))]
        exact Submodule.mem_map_of_mem ⟨_, rfl⟩
      · obtain rfl : r = 0 := Subsingleton.elim (α := Fin 1) r 0
        exact hj
    · obtain ⟨hu, i, hi⟩ := (L.mem_total_member g).1 q.2
      have h0' : L.height i (q.1.1.2 0, g q.1.2) = 0 := by
        simpa [wallCoord, hi] using hq
      have e := L.value_member g q hi
      rw [e]
      change 0 < wallCoord ((_ * L.dir i _ 0) • L.velocity i _)
      have hc : ∀ (c : ℝ) (v : Ambient 1), wallCoord (c • v) = c * wallCoord v :=
        fun _ _ ↦ rfl
      rw [hc]
      exact (hwall i _ _ hu h0').2
    · obtain ⟨hu, i, hi⟩ := (L.mem_total_member g).1 q.2
      rw [L.value_member g q hi]
      change K (wallCoord q.1.1) (nonzeroTimes (L.dir i (q.1.1.2 0, g q.1.2))).1
      rw [nonzeroTimes_val (L.dir_ne_zero i _ (L.mem_legStages
        (q := (q.1.1.2, g q.1.2)) hu))]
      simpa [wallCoord, hi] using hK i _ _ hu
  subst hx
  exact ⟨hA.1.reindex _ _ _, hA.2.1.reindex _ _ _, hA.2.2.reindex _ _ _⟩

end Legs

end CobordismProgram.Walls
