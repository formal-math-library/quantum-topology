/-
A graphic with one cusp flip.
-/
import Canon.Lemmas.ComplementaryLemmas.GenericMap.CuspFlipSlice

/-!
# A graphic with one cusp flip

The surface `ComplementaryLemmas.CuspFlip.surface` over the whole plane, as a movie in `ℝ² × I`: a cusp and
a 2D Morse point of one fold line pass through each other at the time `1/2`.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.CuspFlip

open GenericMap

/-- The slab `ℝ² × I`. -/
abbrev slab : Set (Fin 3 → ℝ) := prism univ (Icc 0 1)

/-- A fold surface: the part of the surface with the signs `c` during the unit of time. -/
def sheet (c : ℤˣ × ℤˣ) : Set (Fin 3 → ℝ) := face c ∩ slab

/-- The parameter at the time `1` of the 2D Morse points (`true`) and of the cusps (`false`). -/
def speed : Bool → ℝ
  | true => 1
  | false => 0

/-- The arc of 2D Morse points or of cusps before or after the flip. -/
def arc (a : Bool × ℤˣ) : Set (Fin 3 → ℝ) :=
  {y ∈ slab | 0 < ((a.2 : ℤ) : ℝ) * time y ∧ point (speed a.1 * time y) (time y) = y}

/-- The labels of the arcs. -/
def label : Bool × ℤˣ → SingularityType.morse2D.Index ⊕ SingularityType.cusp.Index
  | (true, σ) => .inl (-σ, σ)
  | (false, σ) => .inr (-σ)

/-- The point and the time of the flip. -/
def centre : Fin 3 → ℝ := point 0 0

/-- The graphic as a set. -/
def locus : Set (Fin 3 → ℝ) :=
  (⋃ c, sheet c) ∪ (⋃ a, arc a) ∪ (({centre} : Finset (Fin 3 → ℝ)) : Set (Fin 3 → ℝ))

theorem mem_arcs {b : Bool} {y : Fin 3 → ℝ} (hy : y ∈ slab)
    (h : point (speed b * time y) (time y) = y) :
    y ∈ (⋃ a, arc a) ∪ (({centre} : Finset (Fin 3 → ℝ)) : Set (Fin 3 → ℝ)) := by
  rcases eq_or_ne (time y) 0 with h0 | h0
  · rw [h0, mul_zero] at h
    refine Or.inr ?_
    rw [Finset.coe_singleton]
    exact h.symm
  · obtain ⟨σ, hσ⟩ := exists_mul_pos h0
    exact Or.inl (mem_iUnion.2 ⟨(b, σ), hy, hσ, h⟩)

/-- The points of the surface off the four parts lie on the arcs or are the flip. -/
theorem mem_arcs_of_or {y : Fin 3 → ℝ} (hy : y ∈ slab)
    (h : point (time y) (time y) = y ∨ point 0 (time y) = y) :
    y ∈ (⋃ a, arc a) ∪ (({centre} : Finset (Fin 3 → ℝ)) : Set (Fin 3 → ℝ)) := by
  rcases h with h | h
  · exact mem_arcs (b := true) hy (by rwa [speed, one_mul])
  · exact mem_arcs (b := false) hy (by rwa [speed, zero_mul])

theorem mem_locus_iff {y : Fin 3 → ℝ} (hy : y ∈ slab) : y ∈ locus ↔ y ∈ surface := by
  constructor
  · rintro ((h | h) | h)
    · obtain ⟨c, h⟩ := mem_iUnion.1 h
      exact h.1.1
    · obtain ⟨a, h⟩ := mem_iUnion.1 h
      exact mem_surface_iff.2 ⟨_, h.2.2⟩
    · rw [Finset.coe_singleton] at h
      exact h ▸ point_mem_surface 0 0
  · intro h
    rw [locus, union_assoc]
    exact (mem_surface_cases.1 h).imp (fun ⟨c, h⟩ => mem_iUnion.2 ⟨c, h, hy⟩) (mem_arcs_of_or hy)

theorem mem_foldLocus_iff {ε : ℤˣ} {y : Fin 3 → ℝ} (hy : y ∈ slab) :
    y ∈ (⋃ (c) (_ : index c = ε), sheet c) ↔ y ∈ folds ε := by
  simp only [folds, mem_iUnion, sheet, mem_inter_iff, hy, and_true]

theorem isLocalModelAt {p : Fin 3 → ℝ} {F ψ : (Fin 3 → ℝ) → Fin 3 → ℝ} (h : IsModelAt p F ψ) :
    IsLocalModelAt slab locus (fun ε => ⋃ (c) (_ : index c = ε), sheet c) p F := by
  obtain ⟨hψ, hψ0, hev⟩ := h
  refine ⟨ψ, hψ, hψ0, _, hev, ?_, fun ε => ?_⟩
  · ext y
    exact and_congr_left fun hy => and_congr_left fun h => (mem_locus_iff hy).trans h.1
  · ext y
    exact and_congr_left fun hy => and_congr_left fun h => (mem_foldLocus_iff hy).trans (h.2 ε)

/-- All local branches at a point agree. -/
theorem isLocalBranchAt_unique {p : Fin 3 → ℝ} {g g' : ℝ × ℝ → ℝ}
    (h : IsLocalBranchAt sheet p g) (h' : IsLocalBranchAt sheet p g') :
    fderiv ℝ g (p 1, p 2) = fderiv ℝ g' (p 1, p 2) ∧
      ∀ᶠ u in 𝓝 (p 1, p 2), u.2 ∈ Icc (0 : ℝ) 1 → g u = g' u := by
  obtain ⟨-, -, c, hc, -⟩ := id h
  obtain ⟨g₀, hg₀, hev⟩ := exists_graph_face hc.1
  have hp0 : g₀ (p 1, p 2) = p 0 := (hev.self_of_nhds.1 hc.1).symm
  have hpt (f : ℝ × ℝ → ℝ) (hf : Tendsto f (𝓝 (p 1, p 2)) (𝓝 (p 0))) :
      Tendsto (fun u : ℝ × ℝ => ![f u, u.1, u.2]) (𝓝 (p 1, p 2)) (𝓝 p) := by
    refine tendsto_pi_nhds.2 fun i => ?_
    fin_cases i
    exacts [hf, continuous_fst.tendsto (p 1, p 2), continuous_snd.tendsto (p 1, p 2)]
  have key {g : ℝ × ℝ → ℝ} (h : IsLocalBranchAt sheet p g) :
      ∀ᶠ u in 𝓝 (p 1, p 2), u.2 ∈ Icc (0 : ℝ) 1 → g u = g₀ u := by
    obtain ⟨hg, hgp, c', hc', U, hU, hb⟩ := h
    obtain rfl := eq_of_mem_face hc.1 hc'.1
    have h1 := hpt g (hgp ▸ hg.continuousAt)
    have h2 := hpt g₀ (hp0 ▸ hg₀.continuousAt)
    filter_upwards [h1 hU, h2 hU, h1.eventually hev, h2.eventually hev] with u hu hu' h1 h2 ht
    exact h1.1 (hb _ hu _ ⟨⟨h2.2 rfl, mem_univ _, ht⟩, hu'⟩ rfl rfl rfl).1
  have hd {g : ℝ × ℝ → ℝ} (h : IsLocalBranchAt sheet p g) :=
    SelfCrossing.fderiv_eq_of_slab hc.2.2 (h.1.differentiableAt (by simp))
      (hg₀.differentiableAt (by simp)).hasFDerivAt (key h)
  exact ⟨(hd h).trans (hd h').symm, ((key h).and (key h')).mono fun u hu ht =>
    (hu.1 ht).trans (hu.2 ht).symm⟩

theorem mem_slab_iff {y : Fin 3 → ℝ} : y ∈ slab ↔ time y ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := by
  refine (and_iff_right (mem_univ _)).trans ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩
  · linarith [h.1, show time y = y 2 - 1 / 2 from rfl]
  · linarith [h.2, show time y = y 2 - 1 / 2 from rfl]
  · linarith [h.1, show time y = y 2 - 1 / 2 from rfl]
  · linarith [h.2, show time y = y 2 - 1 / 2 from rfl]

theorem continuous_point : Continuous fun u : ℝ × ℝ => point u.1 u.2 := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · show Continuous fun u : ℝ × ℝ => u.1 ^ 2
    fun_prop
  · show Continuous fun u : ℝ × ℝ => 3 * u.2 * u.1 ^ 2 - 2 * u.1 ^ 3
    fun_prop
  · exact continuous_snd.add continuous_const

theorem isPreconnected_sheet (c : ℤˣ × ℤˣ) : IsPreconnected (sheet c) := by
  have e : sheet c = (fun u : ℝ × ℝ => point u.1 u.2) '' ({u | 0 < ((c.1 : ℤ) : ℝ) * (u.1 - u.2)} ∩
      {u | 0 < ((c.2 : ℤ) : ℝ) * u.1} ∩ {u | u.2 ∈ Icc (-(1 / 2) : ℝ) (1 / 2)}) := by
    ext y
    constructor
    · rintro ⟨h, ht⟩
      obtain ⟨r, -, -, e⟩ := exists_param h
      rw [← e, point_mem_face_iff] at h
      exact ⟨(r, time y), ⟨h, mem_slab_iff.1 ht⟩, e⟩
    · rintro ⟨u, h, rfl⟩
      exact ⟨point_mem_face_iff.2 h.1, mem_slab_iff.2 (by rw [time_point]; exact h.2)⟩
  rw [e]
  refine Convex.isPreconnected (((Convex.inter ?_ ?_).inter ?_)) |>.image _
    continuous_point.continuousOn
  · exact (convex_Ioi (0 : ℝ)).linear_preimage
      (((c.1 : ℤ) : ℝ) • (LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ))
  · exact (convex_Ioi (0 : ℝ)).linear_preimage (((c.2 : ℤ) : ℝ) • LinearMap.fst ℝ ℝ ℝ)
  · exact (convex_Icc (-(1 / 2) : ℝ) (1 / 2)).linear_preimage (LinearMap.snd ℝ ℝ ℝ)

theorem isPreconnected_arc (a : Bool × ℤˣ) : IsPreconnected (arc a) := by
  have e : arc a = (fun t : ℝ => point (speed a.1 * t) t) ''
      ({t | 0 < ((a.2 : ℤ) : ℝ) * (t - 0)} ∩ Icc (-(1 / 2) : ℝ) (1 / 2)) := by
    ext y
    constructor
    · rintro ⟨ht, h, e⟩
      exact ⟨time y, ⟨by simpa using h, mem_slab_iff.1 ht⟩, e⟩
    · rintro ⟨t, ⟨h, ht⟩, rfl⟩
      exact ⟨mem_slab_iff.2 (by rwa [time_point]), by simpa using h, by rw [time_point]⟩
  rw [e]
  exact ((convex_halfLine _ _).inter (convex_Icc _ _)).isPreconnected.image _
    (continuous_point.comp ((continuous_const.mul continuous_id).prodMk continuous_id)).continuousOn

theorem closure_sheet {c : ℤˣ × ℤˣ} {y : Fin 3 → ℝ} (hy : y ∈ closure (sheet c)) (h : y ∈ slab) :
    y ∈ sheet c ∪ (⋃ a, arc a) ∪ (({centre} : Finset (Fin 3 → ℝ)) : Set (Fin 3 → ℝ)) := by
  rw [union_assoc]
  exact (closure_face (closure_mono inter_subset_left hy)).imp (⟨·, h⟩) (mem_arcs_of_or h)

theorem closure_arc {a : Bool × ℤˣ} {y : Fin 3 → ℝ} (hy : y ∈ closure (arc a)) (h : y ∈ slab) :
    y ∈ arc a ∪ (({centre} : Finset (Fin 3 → ℝ)) : Set (Fin 3 → ℝ)) := by
  have hcl : closure (arc a) ⊆ {y | 0 ≤ ((a.2 : ℤ) : ℝ) * time y ∧
      point (speed a.1 * time y) (time y) = y} :=
    closure_minimal (fun y h => ⟨h.2.1.le, h.2.2⟩) ((isClosed_le continuous_const
      (continuous_sign a.2 continuous_time)).inter (isClosed_eq (continuous_point.comp
        ((continuous_const.mul continuous_time).prodMk continuous_time)) continuous_id))
  obtain ⟨h1, h2⟩ := hcl hy
  rcases h1.lt_or_eq with h1 | h1
  · exact Or.inl ⟨h, h1, h2⟩
  · have h0 : time y = 0 := (mul_eq_zero.1 h1.symm).resolve_left (cast_ne_zero _)
    rw [h0, mul_zero] at h2
    refine Or.inr ?_
    rw [Finset.coe_singleton]
    exact h2.symm

theorem eq_of_mem_arc {a a' : Bool × ℤˣ} {y : Fin 3 → ℝ} (h : y ∈ arc a) (h' : y ∈ arc a') :
    a = a' := by
  refine Prod.ext ?_ (eq_of_mul_pos h.2.1 h'.2.1)
  have ht : time y ^ 2 ≠ 0 := pow_ne_zero 2 (right_ne_zero_of_mul h.2.1.ne')
  have e : (speed a.1 * time y) ^ 2 = (speed a'.1 * time y) ^ 2 :=
    congrFun (h.2.2.trans h'.2.2.symm) 0
  rw [mul_pow, mul_pow] at e
  have e := mul_right_cancel₀ ht e
  cases h1 : a.1 <;> cases h2 : a'.1 <;> simp [h1, h2, speed] at e ⊢

theorem not_mem_sheet_of_mem_arc {c : ℤˣ × ℤˣ} {a : Bool × ℤˣ} {y : Fin 3 → ℝ} (h : y ∈ arc a)
    (h' : y ∈ sheet c) : False := by
  have h' := h'.1
  rw [← h.2.2, point_mem_face_iff] at h'
  cases h1 : a.1 <;> simp [h1, speed] at h'

theorem exists_graph_sheet {c : ℤˣ × ℤˣ} {p : Fin 3 → ℝ} (hp : p ∈ sheet c) :
    ∃ (n : ℕ) (g : Fin n → ℝ × ℝ → ℝ), (∀ i, ContDiffAt ℝ ∞ (g i) (p 1, p 2)) ∧
      (∀ i j, i ≠ j → g i (p 1, p 2) = g j (p 1, p 2) →
        fderiv ℝ (g i) (p 1, p 2) ≠ fderiv ℝ (g j) (p 1, p 2)) ∧
      ∃ U ∈ 𝓝 p, sheet c ∩ U = (⋃ i, {q | q 0 = g i (q 1, q 2)}) ∩ U ∩ slab := by
  obtain ⟨g, hg, hev⟩ := exists_graph_face hp.1
  refine ⟨1, fun _ => g, fun _ => hg, fun i j h => (h (Subsingleton.elim i j)).elim, _, hev, ?_⟩
  rw [iUnion_const]
  ext q
  exact ⟨fun h => ⟨⟨h.2.1 h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.2.2 h.1.1, h.2⟩, h.1.2⟩⟩

theorem exists_graph_arc {a : Bool × ℤˣ} {p : Fin 3 → ℝ} (hp : p ∈ arc a) :
    ∃ g : ℝ → ℝ × ℝ, ContDiffAt ℝ ∞ g (p 2) ∧
      ∃ U ∈ 𝓝 p, arc a ∩ U = {q | (q 0, q 1) = g (q 2)} ∩ U ∩ slab := by
  set γ : ℝ → ℝ × ℝ := fun t => ((speed a.1 * (t - 1 / 2)) ^ 2,
    3 * (t - 1 / 2) * (speed a.1 * (t - 1 / 2)) ^ 2 - 2 * (speed a.1 * (t - 1 / 2)) ^ 3)
  refine ⟨γ, ContDiff.contDiffAt (by fun_prop), _,
    (continuous_sign a.2 continuous_time).continuousAt.eventually (eventually_gt_nhds hp.2.1), ?_⟩
  ext q
  have h : point (speed a.1 * time q) (time q) = q ↔ (q 0, q 1) = γ (q 2) := by
    refine ⟨fun e => Prod.ext (congrFun e 0).symm (congrFun e 1).symm, fun e => funext fun i => ?_⟩
    fin_cases i
    exacts [(congrArg Prod.fst e).symm, (congrArg Prod.snd e).symm, sub_add_cancel _ _]
  exact ⟨fun h' => ⟨⟨h.1 h'.1.2.2, h'.2⟩, h'.1.1⟩, fun h' => ⟨⟨h'.2, h'.1.2, h.2 h'.1.1⟩, h'.1.2⟩⟩

theorem centre_notMem (c : ℤˣ × ℤˣ) (a : Bool × ℤˣ) : centre ∉ sheet c ∧ centre ∉ arc a := by
  constructor
  · intro h
    have h := h.1
    rw [centre, point_mem_face_iff] at h
    simp at h
  · intro h
    have h := h.2.1
    rw [centre, time_point, mul_zero] at h
    exact lt_irrefl _ h

/-- The picture around an arc. -/
theorem arc_model {a : Bool × ℤˣ} {p : Fin 3 → ℝ} (hp : p ∈ arc a) :
    IsLocalModelAt slab locus (fun ε => ⋃ (c) (_ : index c = ε), sheet c) p
      (Sum.elim SingularityType.morse2D.normalForm SingularityType.cusp.normalForm (label a)) := by
  obtain ⟨b, σ⟩ := a
  obtain ⟨-, h, e⟩ := hp
  rw [← e]
  cases b
  · rw [speed, zero_mul]
    exact isLocalModelAt (isModelAt_cusp h)
  · rw [speed, one_mul]
    exact isLocalModelAt (isModelAt_morse h)

theorem arc_model_of_notMem {a : Bool × ℤˣ} {p : Fin 3 → ℝ} (hp : p ∈ arc a) :
    IsLocalModelAt slab ((⋃ (c) (_ : p ∉ sheet c), sheet c) ∪ (⋃ a, arc a) ∪
      (({centre} : Finset (Fin 3 → ℝ)) : Set (Fin 3 → ℝ)))
        (fun ε => ⋃ (c) (_ : p ∉ sheet c) (_ : index c = ε), sheet c) p
          (Sum.elim SingularityType.morse2D.normalForm SingularityType.cusp.normalForm
            (label a)) := by
  have h (c : ℤˣ × ℤˣ) : p ∉ sheet c := not_mem_sheet_of_mem_arc hp
  simpa only [h, not_false_eq_true, iUnion_true] using! arc_model hp

/-- The picture around the flip. -/
theorem point_model : IsLocalModelAt slab locus (fun ε => ⋃ (c) (_ : index c = ε), sheet c) centre
    (SingularityType.cuspFlip.normalForm (-1, 1)) := by
  refine isLocalModelAt ⟨isFlagChartAt_flipChart _, ?_, Eventually.of_forall flipChart_mem⟩
  funext i
  fin_cases i <;> simp [flipChart, centre, point, time]

/-- The sign of the time at the beginning and at the end. -/
def endSign : Fin 2 → ℤˣ := ![-1, 1]

theorem endSign_mul_pos (j : Fin 2) :
    0 < ((endSign j : ℤ) : ℝ) * (((j : ℕ) : ℝ) - 1 / 2) := by
  fin_cases j <;> norm_num [endSign]

/-- The slices at the beginning and at the end. -/
def ends (j : Fin 2) : Graphic2D (univ : Set (Fin 2 → ℝ)) := slice (endSign_mul_pos j)

theorem eq_lift (j : Fin 2) (y : Fin 2 → ℝ) :
    ![y 0, y 1, ((j : ℕ) : ℝ)] = lift (((j : ℕ) : ℝ) - 1 / 2) y := by
  rw [lift, sub_add_cancel]

theorem lift_mem_slab (j : Fin 2) (y : Fin 2 → ℝ) : lift (((j : ℕ) : ℝ) - 1 / 2) y ∈ slab := by
  rw [← eq_lift]
  refine ⟨mem_univ _, ?_⟩
  show ((j : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1
  fin_cases j <;> simp

theorem lift_mem_arc_iff {b : Bool} {σ : ℤˣ} {j : Fin 2} {y : Fin 2 → ℝ} :
    ![y 0, y 1, ((j : ℕ) : ℝ)] ∈ arc (b, σ) ↔ σ = endSign j ∧
      point (speed b * (((j : ℕ) : ℝ) - 1 / 2)) (((j : ℕ) : ℝ) - 1 / 2) =
        lift (((j : ℕ) : ℝ) - 1 / 2) y := by
  rw [eq_lift, arc, mem_sep_iff, time_lift, and_iff_right (lift_mem_slab j y)]
  exact and_congr_left fun _ => ⟨fun h => eq_of_mul_pos h (endSign_mul_pos j),
    fun h => h ▸ endSign_mul_pos j⟩

/-- The graphic in `ℝ² × I` with one cusp flip. -/
def graphic : Graphic3D (univ : Set (Fin 2 → ℝ)) where
  Sheet := ℤˣ × ℤˣ
  sheet := sheet
  sheetIndex := index
  Arc := Bool × ℤˣ
  arc := arc
  arcLabel := label
  point := {centre}
  pointLabel := fun _ => ⟨2, (-1, 1)⟩
  ends := ends
  subset := by
    rintro y ((hy | hy) | hy)
    · obtain ⟨s, hy⟩ := mem_iUnion.1 hy
      exact hy.2
    · obtain ⟨s, hy⟩ := mem_iUnion.1 hy
      exact hy.1
    · rw [Finset.coe_singleton] at hy
      rw [hy]
      exact mem_slab_iff.2 (by rw [centre, time_point]; norm_num)
  sheet_isPreconnected := isPreconnected_sheet
  arc_isPreconnected := isPreconnected_arc
  sheet_isLocalGraph := fun c p => by
    have h := @exists_graph_sheet c p
    have : p ∈ sheet c \ ⋃ a, arc a → _ := fun hp => h hp.1
    assumption
  arc_isLocalGraph := fun a p => exists_graph_arc
  closure_sheet := fun s y hy => closure_sheet hy.1 hy.2
  closure_arc := fun a y hy => closure_arc hy.1 hy.2
  disjoint_arc := fun a a' h => disjoint_left.2 fun y hy hy' => h (eq_of_mem_arc hy hy')
  disjoint_point := by
    rw [Finset.coe_singleton, disjoint_singleton_right]
    rintro (h | h)
    · obtain ⟨c, h⟩ := mem_iUnion.1 h
      exact (centre_notMem c (true, 1)).1 h
    · obtain ⟨a, h⟩ := mem_iUnion.1 h
      exact (centre_notMem 1 a).2 h
  transverse := fun s s' h p hp => (h (eq_of_mem_face hp.1.1 hp.2.1)).elim
  transverse_branch := fun p g g' h h' e => by
    have ht : Tendsto (fun q : Fin 3 → ℝ => (q 1, q 2)) (𝓝 p) (𝓝 (p 1, p 2)) :=
      ((continuous_apply 1).prodMk (continuous_apply 2)).tendsto p
    refine ⟨_, ht.eventually (isLocalBranchAt_unique h h').2, fun q ⟨hq, hs⟩ => ?_⟩
    obtain ⟨i, hs⟩ := mem_iUnion.1 hs
    rw [hq hs.2.2]
  transverse_arc := fun s a p hp => (not_mem_sheet_of_mem_arc hp.2 hp.1).elim
  no_quadruple := fun p g hg h =>
    h (show (0 : Fin 4) ≠ 1 by decide) (isLocalBranchAt_unique (hg 0) (hg 1)).1
  finite_events := by
    refine finite_empty.subset ?_
    rintro p ⟨g, g', h, h', hne, -⟩
    exact hne (isLocalBranchAt_unique h h').1
  transverse_triple := fun p g hg h =>
    (h (show (0 : Fin 3) ≠ 1 by decide) (isLocalBranchAt_unique (hg 0) (hg 1)).1).elim
  nondegenerate_inversion := fun p g g' h h' hne =>
    (hne (isLocalBranchAt_unique h h').1).elim
  arc_model := fun a p => by
    have h := @arc_model a p
    have h' := @arc_model_of_notMem a p
    have : p ∈ arc a \ ⋃ c, sheet c → _ := fun hp => h hp.1
    assumption
  point_model := fun p => by
    rw [Finset.mem_singleton.1 p.2]
    exact point_model
  point_interior := fun p hp => by
    rw [Finset.mem_singleton.1 hp]
    show (0 + 1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1
    norm_num
  ends_fold := fun j ε => by
    ext y
    simp only [mem_ofPred_eq, mem_iUnion, Graphic2D.foldLocus, eq_lift]
    exact exists_congr fun c => exists_congr fun _ => and_iff_left (lift_mem_slab j y)
  ends_morse := fun j i => by
    ext y
    simp only [mem_ofPred_eq, mem_iUnion, Graphic2D.morseLocus]
    constructor
    · rintro ⟨⟨_ | _, σ⟩, hi, h⟩
      · exact nomatch hi
      · obtain ⟨rfl, e⟩ := lift_mem_arc_iff.1 h
        rw [speed, one_mul, point_self_eq_lift_iff] at e
        exact ⟨Finset.mem_singleton.2 e, Sum.inl_injective hi⟩
    · rintro ⟨h, hi⟩
      refine ⟨(true, endSign j), congrArg Sum.inl hi, lift_mem_arc_iff.2 ⟨rfl, ?_⟩⟩
      rw [speed, one_mul, point_self_eq_lift_iff]
      exact Finset.mem_singleton.1 h
  ends_cusp := fun j i => by
    ext y
    simp only [mem_ofPred_eq, mem_iUnion, Graphic2D.cuspLocus]
    constructor
    · rintro ⟨⟨_ | _, σ⟩, hi, h⟩
      · obtain ⟨rfl, e⟩ := lift_mem_arc_iff.1 h
        rw [speed, zero_mul, point_zero_eq_lift_iff] at e
        exact ⟨Finset.mem_singleton.2 e, Sum.inr_injective hi⟩
      · exact nomatch hi
    · rintro ⟨h, hi⟩
      refine ⟨(false, endSign j), congrArg Sum.inr hi, lift_mem_arc_iff.2 ⟨rfl, ?_⟩⟩
      rw [speed, zero_mul, point_zero_eq_lift_iff]
      exact Finset.mem_singleton.1 h

end ComplementaryLemmas.CuspFlip
