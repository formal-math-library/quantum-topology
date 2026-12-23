import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Form
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Star
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Member.Inflection
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.Coordinates

/-!
# Charts of star families

A family with the form of a birth is a star when in each member the fold takes each level inside
an interval of the last time exactly once, rising.  It then has a chart: the patch and the
critical values along the fold, which form a star fold over the first times of the fold in the
member.  Over these first times the member is the whole strip of the model, with continuous
frames and labels in the coordinates, aligned with the fold, and these data are natural in pieces
which keep the intervals.

## Main definitions

* `CobordismLow.Sites.BirthChart ε σ`: a chart; `foldSet`, `frame`, `tag`, `centre`.
* `CobordismLow.Sites.BirthChart.ofLevels`: charts from forms.
* `CobordismLow.Sites.BirthChart.IsPositive`: the second coordinate is oriented by the frame.

## Main results

* `CobordismLow.Sites.IsPatchOf.mem_of_mem_closure`: patches are closed in the box.
* `CobordismLow.Sites.BirthChart.mem_dom_of_mem_span`: the strip over the fold.
* `CobordismLow.Sites.BirthChart.IsPositive.orientation_pos`.
-/

open CategoryTheory Set Filter Function Canon Canon.Bordism
open CobordismLow.DimensionTwo.Framed (labelType)
open CobordismLow.Opens (value)
open scoped Topology

noncomputable section

namespace CobordismLow.Sites

variable {m m' N : ℕ} {k k' : Fin 2 → ℕ} {a b : SimplexCategory}

/-- A point of the closure of the domain of a patch at a parameter is in it when its times are
over the box. -/
theorem IsPatchOf.mem_of_mem_closure {l : ℕ} {σ : BordismFamily 2 m k l}
    {dom : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex l)}
    {φ : (Fin 2 → ℝ) × Canon.TopologicalSimplex l → (Fin N → ℝ) × (Fin 2 → ℝ)}
    (h : IsPatchOf σ.total univ dom φ) {T : (Fin 2 → ℝ) → Fin 2 → ℝ} (hT : Continuous T)
    {s : Canon.TopologicalSimplex l} (ht : ∀ u, (u, s) ∈ dom → (φ (u, s)).2 = T u)
    {u : Fin 2 → ℝ} (hu : u ∈ closure {v | (v, s) ∈ dom}) (hbox : (T u, s) ∈ σ.intervals.box) :
    (u, s) ∈ dom := by
  obtain ⟨K, hKn, hKI, hK⟩ :=
    local_compact_nhds ((IntervalGrid.isOpen_box σ.intervals).mem_nhds hbox)
  have hC := h.isCompact_inter σ.isBordismFamily_total hK hKI
  have hc : Continuous fun v ↦ (T v, s) := hT.prodMk continuous_const
  have hcl : (u, s) ∈ closure {q | q ∈ dom ∧ ((φ q).2, q.2) ∈ K} := by
    refine mem_closure_iff_nhds.2 fun V hV ↦ ?_
    obtain ⟨v, ⟨hvV, hvK⟩, hvD⟩ := mem_closure_iff_nhds.1 hu _
      (inter_mem ((Continuous.prodMk_left s).continuousAt.preimage_mem_nhds hV)
        (hc.continuousAt.preimage_mem_nhds hKn))
    refine ⟨(v, s), hvV, hvD, ?_⟩
    rw [ht v hvD]
    exact hvK
  exact (hC.isClosed.closure_eq ▸ hcl).1

/-- The orientation of the second coordinate read on a frame: the determinant for `ε = 1`, the
second coordinate of the second vector for `ε = -1`. -/
def orientation (ε : ℝ) (M : Fin 2 → Fin 2 → ℝ) : ℝ :=
  (1 + ε) / 2 * frameDet M + (1 - ε) / 2 * M 1 1

/-- An aligned frame orients the second coordinate. -/
theorem IsAligned.orientation_ne_zero {ε c : ℝ} {M : Fin 2 → Fin 2 → ℝ} {t : ℝ × ℝ}
    (h : IsAligned ε c M t) : orientation ε M ≠ 0 := by
  rcases h.2 with ⟨rfl, -⟩ | ⟨rfl, h₁, -⟩
  · simpa [orientation] using h.1
  · simpa [orientation] using h₁

variable {ε : ℝ} {σ : StructuredFamily (fieldStructure labelType) m k a}

/-- A chart of a star family with the form of a birth of sign `ε`. -/
structure BirthChart (ε : ℝ) (σ : StructuredFamily (fieldStructure labelType) m k a) where
  /-- The number of coordinates. -/
  size : ℕ
  /-- The domain. -/
  dom : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex a.len)
  /-- The patch. -/
  map : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len → (Fin size → ℝ) × (Fin 2 → ℝ)
  /-- The critical values along the fold. -/
  profile : ℝ × Canon.TopologicalSimplex a.len → ℝ
  /-- The sign of the fold. -/
  sign : ε = 1 ∨ ε = -1
  /-- The map is a patch of all members. -/
  isPatch : IsPatchOf σ.family.total univ dom map
  /-- The critical values are smooth along the fibres. -/
  smooth : IsSmoothAlongFibres profile univ
  /-- Their third derivative is positive. -/
  third : ∀ s, HasPositiveThird fun x ↦ profile (x, s)
  /-- The times of the patch are a fold. -/
  times : ∀ q ∈ dom,
    (map q).2 0 = q.1 0 ∧ (map q).2 1 = profile (q.1 0, q.2) + ε * q.1 1 ^ 2
  /-- The frame and the labels are aligned with the fold. -/
  aligned : IsAlignedPatch ε σ dom map profile
  /-- The fold in the domain is a star in the intervals. -/
  star : IsStarFold (gridOf σ.family.intervals) profile fun s ↦ {x | (![x, 0], s) ∈ dom}

/-- A form of the whole family with levels taken once, rising, gives a chart. -/
def BirthChart.ofLevels {dom : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex a.len)}
    {φ : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × (Fin 2 → ℝ)}
    {μ : ℝ × Canon.TopologicalSimplex a.len → ℝ} (hε : ε = 1 ∨ ε = -1)
    (h : IsPatchOf σ.family.total univ dom φ) (hμ : IsSmoothAlongFibres μ univ)
    (hR : ∀ s, HasPositiveThird fun x ↦ μ (x, s))
    (ht : ∀ q ∈ dom, (φ q).2 0 = q.1 0 ∧ (φ q).2 1 = μ (q.1 0, q.2) + ε * q.1 1 ^ 2)
    (hal : IsAlignedPatch ε σ dom φ μ)
    (hlevel : ∀ s j, ∀ v ∈ Ioo ((σ.family.intervals 1).lo j s) ((σ.family.intervals 1).hi j s),
      ∃! x, (![x, 0], s) ∈ dom ∧ μ (x, s) = v)
    (hrise : ∀ s j, ∀ v ∈ Ioo ((σ.family.intervals 1).lo j s) ((σ.family.intervals 1).hi j s),
      ∀ x, (![x, 0], s) ∈ dom → μ (x, s) = v → 0 < deriv (fun x ↦ μ (x, s)) x) :
    BirthChart ε σ where
  size := N
  dom := dom
  map := φ
  profile := μ
  sign := hε
  isPatch := h
  smooth := hμ
  third := hR
  times := ht
  aligned := hal
  star :=
    have hfold : ∀ s x, (![x, 0], s) ∈ dom → (φ (![x, 0], s)).2 = ![x, μ (x, s)] := fun s x hx ↦
      funext (Fin.forall_fin_two.2 ⟨(ht _ hx).1, by simpa using (ht _ hx).2⟩)
    { isOpen := h.isOpen.preimage
        (f := fun z : ℝ × Canon.TopologicalSimplex a.len ↦ ((![z.1, 0] : Fin 2 → ℝ), z.2))
        (by fun_prop)
      subset := fun s x hx ↦ by
        have := h.mem_box hx
        rw [hfold s x hx] at this
        exact this
      closed := fun s x hx ↦ by
        have hμs : Continuous fun y : ℝ ↦ μ (y, s) :=
          (continuousOn_univ.1 hμ.continuousOn).comp (Continuous.prodMk_left s)
        refine h.mem_of_mem_closure (T := fun u ↦ ![u 0, μ (u 0, s) + ε * u 1 ^ 2])
          (continuous_pi (Fin.forall_fin_two.2 ⟨continuous_apply 0,
            (hμs.comp (continuous_apply 0)).add
              (continuous_const.mul ((continuous_apply 1).pow 2))⟩))
          (fun u hu ↦ funext (Fin.forall_fin_two.2 ⟨(ht _ hu).1, (ht _ hu).2⟩)) ?_ ?_
        · exact map_mem_closure (f := fun y : ℝ ↦ (![y, 0] : Fin 2 → ℝ)) (by fun_prop) hx.1
            fun y hy ↦ hy
        · simpa [spanFold, MovingGrid.span, IntervalGrid.box, gridOf] using hx.2
      avoid := fun s x hx j hj ↦ by
        refine (fold_not_surjects_iff (by rcases hε with rfl | rfl <;> norm_num) h hμ ht hx).2
          (by simp) ?_
        have hmem := (h.mem_inter hx).2
        refine σ.family.isBordismFamily_total.submersive _ hmem 0 j ?_
        rw [inclPoint_eq]
        show (φ (![x, 0], s)).2 0 ∈ _
        rw [hfold s x hx]
        exact hj
      exists_level := fun s j v hv ↦ (hlevel s j v hv).exists.imp fun x hx ↦ hx
      unique := fun s j v hv x hx y hy ex ey ↦ (hlevel s j v hv).unique ⟨hx, ex⟩ ⟨hy, ey⟩
      rise := fun s j v hv x hx ex ↦ hrise s j v hv x hx ex }

namespace BirthChart

variable (C : BirthChart ε σ) {s : Canon.TopologicalSimplex a.len}
  {q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len}

/-- The sign does not vanish. -/
theorem ne_zero (C : BirthChart ε σ) : ε ≠ 0 := by
  rcases C.sign with rfl | rfl <;> norm_num

/-- The grid of the family. -/
abbrev grid (_ : BirthChart ε σ) : MovingGrid (Canon.TopologicalSimplex a.len) k :=
  gridOf σ.family.intervals

/-- The first times of the fold in a member. -/
def foldSet (s : Canon.TopologicalSimplex a.len) : Set ℝ := {x | (![x, 0], s) ∈ C.dom}

/-- The fold is a star. -/
theorem isStarFold : IsStarFold C.grid C.profile C.foldSet := C.star

/-- The times of a point of the chart. -/
theorem times_eq (hq : q ∈ C.dom) :
    (C.map q).2 = ![q.1 0, C.profile (q.1 0, q.2) + ε * q.1 1 ^ 2] :=
  funext (Fin.forall_fin_two.2 ⟨(C.times q hq).1, (C.times q hq).2⟩)

/-- The times of the model are continuous. -/
theorem continuous_times : Continuous fun q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len ↦
    (![q.1 0, C.profile (q.1 0, q.2) + ε * q.1 1 ^ 2] : Fin 2 → ℝ) := by
  have h₀ : Continuous fun q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len ↦ q.1 0 :=
    (continuous_apply 0).comp continuous_fst
  have h₁ : Continuous fun q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len ↦ q.1 1 :=
    (continuous_apply 1).comp continuous_fst
  exact continuous_pi (Fin.forall_fin_two.2 ⟨h₀,
    ((continuousOn_univ.1 C.smooth.continuousOn).comp (h₀.prodMk continuous_snd)).add
      (continuous_const.mul (h₁.pow 2))⟩)

/-- **The strip.** Over the first times of the fold the member is all of the model over the box. -/
theorem mem_dom_of_mem_span (hx : q.1 0 ∈ C.foldSet q.2)
    (hbox : (![q.1 0, C.profile (q.1 0, q.2) + ε * q.1 1 ^ 2], q.2) ∈ σ.family.intervals.box) :
    q ∈ C.dom := by
  obtain ⟨u, s⟩ := q
  set f : ℝ → Fin 2 → ℝ := fun t ↦ ![u 0, t * u 1]
  have hf : Continuous f := by fun_prop
  have hseg : Icc (0 : ℝ) 1 ⊆ {t | (f t, s) ∈ C.dom} := by
    refine isPreconnected_Icc.subset_of_closure_inter_subset
      (C.isPatch.isOpen.preimage (hf.prodMk continuous_const)) ⟨0, left_mem_Icc.2 zero_le_one, ?_⟩
      fun t ht ↦ ?_
    · show (f 0, s) ∈ C.dom
      simpa [f, foldSet] using hx
    refine C.isPatch.mem_of_mem_closure
      (T := fun v ↦ ![v 0, C.profile (v 0, s) + ε * v 1 ^ 2])
      (C.continuous_times.comp (Continuous.prodMk_left s))
      (fun v hv ↦ C.times_eq hv) (map_mem_closure hf ht.1 fun _ h ↦ h) ?_
    have h₀ := C.isStarFold.subset s hx
    intro r
    fin_cases r
    · simpa [f] using hbox 0
    · have ha : (gridOf σ.family.intervals).lo 1 0 s < C.profile (u 0, s) ∧
          C.profile (u 0, s) < (gridOf σ.family.intervals).hi 1 (Fin.last _) s := by
        simpa [spanFold] using h₀ 1
      have hb : (σ.family.intervals 1).lo 0 s < C.profile (u 0, s) + ε * u 1 ^ 2 ∧
          C.profile (u 0, s) + ε * u 1 ^ 2 < (σ.family.intervals 1).hi (Fin.last _) s := by
        simpa using hbox 1
      have ht₁ : t ^ 2 ≤ 1 := pow_le_one₀ ht.2.1 ht.2.2
      have ht₀ := sq_nonneg t
      simp only [gridOf, ContinuousMap.coe_mk] at ha
      show C.profile (u 0, s) + ε * (t * u 1) ^ 2 ∈ Ioo _ _
      rw [mul_pow, mul_left_comm]
      exact (convex_Ioo _ _).add_smul_mem (x := C.profile (u 0, s)) ha
        (y := ε * u 1 ^ 2) hb ⟨ht₀, ht₁⟩
  have h₁ := hseg (right_mem_Icc.2 zero_le_one)
  simpa [f, show ![u 0, u 1] = u from funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)] using h₁

/-- The coordinates of the frame at a point of the chart. -/
def frame : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len → Fin 2 → Fin 2 → ℝ :=
  coordinateFrame σ C.map

/-- The label at a point of the chart. -/
def tag (q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len) : ℝ × ℝ :=
  (coordinateValue σ C.map q).2

/-- The frames are continuous. -/
theorem continuousOn_frame : ContinuousOn C.frame C.dom := C.isPatch.continuousOn_frame

/-- The labels are continuous. -/
theorem continuousOn_tag : ContinuousOn C.tag C.dom :=
  C.isPatch.continuousOn_coordinateTag 0

/-- Frames and labels are aligned with the fold. -/
theorem isAligned (hq : q ∈ C.dom) :
    IsAligned ε (iteratedDeriv 2 (fun x ↦ C.profile (x, q.2)) (q.1 0)) (C.frame q) (C.tag q) := by
  obtain ⟨M, hM, hA⟩ := C.aligned q hq (C.isPatch.mem_inter hq).2
  have hframe : C.frame q = M := funext fun j ↦ by
    refine C.isPatch.injective_fibreDeriv q hq
      ((LeftInverse.injective projLinear_inclLinear) ?_)
    exact (C.isPatch.fibreDeriv_frame hq j).trans (hM j)
  rw [hframe, tag, C.isPatch.coordinateValue_eq hq]
  exact hA

/-- The level halfway up the first interval of the last time. -/
abbrev baseLevel : C(Canon.TopologicalSimplex a.len, ℝ) := lowerLevel C.grid (1 / 2)

/-- The point of the fold at the base level. -/
def centre (s : Canon.TopologicalSimplex a.len) : ℝ :=
  levelPoint C.profile C.foldSet C.baseLevel s

/-- The centre is on the fold. -/
theorem centre_mem (s : Canon.TopologicalSimplex a.len) : (![C.centre s, 0], s) ∈ C.dom :=
  (C.isStarFold.levelPoint_spec (isLevel_lowerLevel (by norm_num) (by norm_num)) s).1

/-- The centre moves continuously. -/
theorem continuous_centre : Continuous C.centre :=
  C.isStarFold.continuous_levelPoint C.smooth (isLevel_lowerLevel (by norm_num) (by norm_num))
    C.baseLevel.continuous

/-- The orientation of the second coordinate moves continuously. -/
theorem continuousOn_orientation :
    ContinuousOn (fun q ↦ orientation ε (C.frame q)) C.dom := by
  have h : Continuous fun M : Fin 2 → Fin 2 → ℝ ↦ orientation ε M := by
    unfold orientation frameDet
    fun_prop
  exact h.comp_continuousOn C.continuousOn_frame

/-- The second coordinate is oriented by the frames at the centres. -/
def IsPositive : Prop := ∀ s, 0 < orientation ε (C.frame (![C.centre s, 0], s))

/-- In a positive chart the second coordinate is oriented by the frames along the strip. -/
theorem IsPositive.orientation_pos {C : BirthChart ε σ} (h : C.IsPositive) (hq : q ∈ C.dom)
    (hx : q.1 0 ∈ C.foldSet q.2) : 0 < orientation ε (C.frame q) := by
  obtain ⟨u, s⟩ := q
  obtain ⟨p, p', -, hI, -, -, -⟩ := C.isStarFold.exists_eq_Ioo C.smooth s
  have hne : ∀ v, (v, s) ∈ C.dom → orientation ε (C.frame (v, s)) ≠ 0 := fun v hv ↦
    (C.isAligned hv).orientation_ne_zero
  have hpath : ∀ f : ℝ → Fin 2 → ℝ, Continuous f → (∀ t ∈ Icc (0 : ℝ) 1, (f t, s) ∈ C.dom) →
      0 < orientation ε (C.frame (f 0, s)) → 0 < orientation ε (C.frame (f 1, s)) := by
    intro f hf hmem h0
    by_contra! hle
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc' zero_le_one
      (C.continuousOn_orientation.comp (hf.prodMk continuous_const).continuousOn hmem)
      ⟨hle, h0.le⟩
    exact hne _ (hmem t ht) he
  have hfold : 0 < orientation ε (C.frame (![u 0, 0], s)) := by
    have := hpath (fun t ↦ ![C.centre s + t * (u 0 - C.centre s), 0]) (by fun_prop)
      (fun t ht ↦ ?_) (by simpa using h s)
    · simpa using this
    · show C.centre s + t * (u 0 - C.centre s) ∈ C.foldSet s
      have hc : C.centre s ∈ C.foldSet s := C.centre_mem s
      rw [hI] at hc hx ⊢
      exact (convex_Ioo p p').add_smul_sub_mem hc hx ht
  have := hpath (fun t ↦ ![u 0, t * u 1]) (by fun_prop) (fun t ht ↦ ?_) (by simpa using hfold)
  · simpa [show ![u 0, u 1] = u from funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)] using this
  refine C.mem_dom_of_mem_span (q := (![u 0, t * u 1], s)) (by simpa using hx) fun r ↦ ?_
  have h₁ := C.isPatch.mem_box hq r
  rw [C.times_eq hq] at h₁
  fin_cases r
  · simpa using h₁
  · have h₀ : C.profile (u 0, s) ∈ Ioo ((σ.family.intervals 1).lo 0 s)
        ((σ.family.intervals 1).hi (Fin.last _) s) := by
      simpa [spanFold, gridOf] using C.isStarFold.subset s hx 1
    show C.profile (u 0, s) + ε * (t * u 1) ^ 2 ∈ Ioo _ _
    rw [mul_pow, mul_left_comm]
    exact (convex_Ioo _ _).add_smul_mem h₀ (y := ε * u 1 ^ 2) (by simpa using h₁)
      ⟨sq_nonneg t, pow_le_one₀ ht.1 ht.2⟩

end BirthChart

end CobordismLow.Sites
