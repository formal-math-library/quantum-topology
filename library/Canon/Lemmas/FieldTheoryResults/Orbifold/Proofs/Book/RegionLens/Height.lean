/-
The height of the lenses over the page.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.BookSystem
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.BookDrawn
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.Region

/-!
# The height of the lenses

Over the first triangles the root of the profile of a region, read by its decomposition, is a
continuous function on the page: it is zero on the boundary of the region, so zero continues it.
On every first triangle a sum of such heights is positive or zero throughout.

## Main results

* `FieldTheoryResults.Orbifold.exists_of_cover`: maps on a space covered by triangles.
* `FieldTheoryResults.Orbifold.exists_regionHeight`: the height.
-/

open Set Function Topology
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
  (bookSchedule bookFlips bookWord rowTable slots anticlockwise after turnover)

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))

/-- The straight point of a point of a triangle of the row. -/
def rowPoint (i : Fin (4 * (n + 1))) (q : stdSimplex ℝ (Fin 3)) : ℂ :=
  point (position (slots n)) (fun i => (rowTable n i).1) i q

/-- The straight points depend continuously on the weights. -/
theorem continuous_rowPoint (i : Fin (4 * (n + 1))) : Continuous (rowPoint i) := by
  unfold rowPoint point
  exact continuous_finsetSum _ fun l _ =>
    ((continuous_apply l).comp continuous_subtype_val).smul continuous_const

/-- The straight points of a region are those of the row. -/
theorem regionPoint_eq_rowPoint {g a : ℕ} (h : a + g ≤ n) (x : RegionIndex g) :
    regionPoint h x = rowPoint (regionTri h x) :=
  rfl

/-- The triangle of the row is that of the first stage, turned anticlockwise. -/
theorem rowPoint_eq_stage (i : Fin (4 * (n + 1))) (q : stdSimplex ℝ (Fin 3)) :
    rowPoint i q = point (position (slots n))
      (fun i => anticlockwise (after (rowTable n) ((bookFlips w).take 0) i)) i
      (stdSimplex.map (turnover (after (rowTable n) ((bookFlips w).take 0) i).2) q) := by
  have hw : ∀ l, (stdSimplex.map (turnover (rowTable n i).2) q : stdSimplex ℝ (Fin 3))
      (turnover (rowTable n i).2 l) = q l := fun l => by
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    simp [Finset.sum_filter, (turnover (rowTable n i).2).injective.eq_iff]
  show _ = point _ (fun i => anticlockwise (rowTable n i)) i
    (stdSimplex.map (turnover (rowTable n i).2) q)
  unfold rowPoint point
  conv_rhs => rw [← Equiv.sum_comp (turnover (rowTable n i).2)]
  exact Finset.sum_congr rfl fun l _ => by rw [hw]; simp only [Stages.anticlockwise_turnover]

/-- The first stage triangulates the straight model at the slots. -/
theorem triangulates_first : Triangulates (slots n)
    fun i => anticlockwise (after (rowTable n) ((bookFlips w).take 0) i) := by
  have h := (bookSchedule w).isStage_start (Nat.zero_le (bookFlips w).length)
  rwa [(bookSchedule w).depth_zero, show centres (bookWord w) 0 = slots n from
    funext fun k => Braid.strand_zero _ k] at h

/-- One point of the page has one straight point. -/
theorem rowPoint_eq_of_tri_eq {i i' : Fin (4 * (n + 1))} {q q' : stdSimplex ℝ (Fin 3)}
    (e : (bookSchedule w).tri 0 i q = (bookSchedule w).tri 0 i' q') :
    rowPoint i q = rowPoint i' q' := by
  set hr := bookSchedule w
  have e' := congrArg (fun p => hr.motion 0 (1, p)) e
  simp only [hr.motion_tri (Nat.zero_le _), stage_eq_iff] at e'
  rw [rowPoint_eq_stage w, rowPoint_eq_stage w]
  exact point_eq_of_weight_eq _ e'.1

include w in
/-- An open point of a first triangle is a point of that triangle alone. -/
theorem eq_of_rowPoint_eq {i i' : Fin (4 * (n + 1))} {q q' : stdSimplex ℝ (Fin 3)}
    (hq : ∀ l, 0 < q l) (e : rowPoint i q = rowPoint i' q') : i = i' ∧ q = q' := by
  set hr := bookSchedule w
  set tri := fun i => anticlockwise (after (rowTable n) ((bookFlips w).take 0) i)
  set σ := fun i => turnover (after (rowTable n) ((bookFlips w).take 0) i).2
  rw [rowPoint_eq_stage w, rowPoint_eq_stage w] at e
  refine hr.tri_eq (Nat.zero_le _) hq ?_
  refine ((hr.isFixedIsotopy_motion 0).bijective 1).1 ?_
  show hr.motion 0 (1, _) = hr.motion 0 (1, _)
  rw [hr.motion_tri (Nat.zero_le _), hr.motion_tri (Nat.zero_le _), stage_eq_iff]
  refine ⟨(triangulates_first w).isPositive.weight_eq e, fun k hk => ?_⟩
  have hb : IsBound tri i (stdSimplex.map (σ i) q) := Or.inr ⟨k, hk.1⟩
  rw [isBound_iff_notMem (hr.isStage_start (Nat.zero_le _)), ← hr.motion_tri (Nat.zero_le _)] at hb
  exact absurd (hr.tri_mem (Nat.zero_le _) i hq) hb

/-- **Maps on a space covered by triangles.** -/
theorem exists_of_cover {Y Z ι : Type*} [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z]
    [Fintype ι] (τ : ι → C(stdSimplex ℝ (Fin 3), Y)) (hτ : ∀ p, ∃ i q, τ i q = p)
    (F : ι → C(stdSimplex ℝ (Fin 3), Z))
    (hF : ∀ i i' q q', τ i q = τ i' q' → F i q = F i' q') :
    ∃ ρ : C(Y, Z), ∀ i q, ρ (τ i q) = F i q := by
  let c : C((Σ _ : ι, stdSimplex ℝ (Fin 3)), Y) :=
    ⟨fun z => τ z.1 z.2, continuous_sigma fun i => map_continuous (τ i)⟩
  have hc : IsQuotientMap c := IsQuotientMap.of_surjective_continuous (fun p => by
    obtain ⟨i, q, e⟩ := hτ p
    exact ⟨⟨i, q⟩, e⟩) c.continuous
  let G : C((Σ _ : ι, stdSimplex ℝ (Fin 3)), Z) :=
    ⟨fun z => F z.1 z.2, continuous_sigma fun i => map_continuous (F i)⟩
  have hfac : FactorsThrough G c := fun z z' e => hF _ _ _ _ e
  exact ⟨hc.lift G hfac, fun i q => DFunLike.congr_fun (hc.lift_comp G hfac) ⟨i, q⟩⟩

/-- The triangles of a region are distinct. -/
theorem regionTri_injective {g a : ℕ} (h : a + g ≤ n) : Injective (regionTri h) := by
  rintro (⟨k, b⟩ | ⟨k, b⟩) (⟨k', b'⟩ | ⟨k', b'⟩) e <;>
    simp [regionTri, Fin.ext_iff] at e ⊢ <;> omega

variable {g a : ℕ} {h : a + g ≤ n} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)}
  {K : ℝ × ℝ × ℝ → ℂ}

include w in
/-- Outside the triangles of a region its inside is not met. -/
theorem rowPoint_notMem_regionInside {i : Fin (4 * (n + 1))} (hi : i ∉ range (regionTri h))
    (q : stdSimplex ℝ (Fin 3)) : rowPoint i q ∉ regionInside h := by
  intro hz
  obtain ⟨r, hr, hr'⟩ := mem_closure_iff.1 (Layering.dense_pos_simplex q) _
    (isOpen_interior.preimage (continuous_rowPoint i)) hz.1
  obtain ⟨x, q', e⟩ := mem_iUnion.1 (interior_subset (s := regionSet h) hr)
  exact hi ⟨x, ((eq_of_rowPoint_eq w hr' (q' := q') (i' := regionTri h x) e.symm).1).symm⟩

/-- **The height of a region**: on its triangles the root of the profile, zero on the others. -/
theorem exists_regionHeight (hδ : IsRegionPattern g δ) (hK : IsRegionChart h δ K) :
    ∃ ρ : C(page n, ℝ),
      (∀ x q, ρ ((bookSchedule w).tri 0 (regionTri h x) q) = Real.sqrt (planeProfile g (δ x q))) ∧
      (∀ i q, i ∉ range (regionTri h) → ρ ((bookSchedule w).tri 0 i q) = 0) ∧
      (∀ p, 0 ≤ ρ p) ∧ ∀ i, (∀ q : stdSimplex ℝ (Fin 3), (∀ l, 0 < q l) →
          0 < ρ ((bookSchedule w).tri 0 i q)) ∨
        ∀ q, ρ ((bookSchedule w).tri 0 i q) = 0 := by
  classical
  have hprof : Continuous (planeProfile g) :=
    (Canon.HandlebodyProfile.contDiff_profile g).continuous.comp (by fun_prop)
  let F : Fin (4 * (n + 1)) → C(stdSimplex ℝ (Fin 3), ℝ) := fun i =>
    if hi : i ∈ range (regionTri h) then
      ⟨fun q => Real.sqrt (planeProfile g (δ hi.choose q)),
        Real.continuous_sqrt.comp (hprof.comp (map_continuous _))⟩
    else 0
  have hFx : ∀ x q, F (regionTri h x) q = Real.sqrt (planeProfile g (δ x q)) := fun x q => by
    simp only [F, dif_pos (mem_range_self x)]
    rw [ContinuousMap.coe_mk, regionTri_injective h (mem_range_self x).choose_spec]
  have hFn : ∀ i q, i ∉ range (regionTri h) → F i q = 0 := fun i q hi => by
    simp only [F, dif_neg hi, ContinuousMap.zero_apply]
  have hzero : ∀ x q i q', i ∉ range (regionTri h) →
      rowPoint (regionTri h x) q = rowPoint i q' → planeProfile g (δ x q) ≤ 0 :=
    fun x q i q' hi e => not_lt.1 fun hpos => rowPoint_notMem_regionInside w hi q'
      (e ▸ (hK.profile_pos_iff x q).1 hpos)
  obtain ⟨ρ, hρ⟩ := exists_of_cover ((bookSchedule w).tri 0)
    (fun p => (bookSchedule w).exists_tri_eq (Nat.zero_le _) p) F fun i i' q q' e => by
    have e' := rowPoint_eq_of_tri_eq w e
    by_cases hi : i ∈ range (regionTri h) <;> by_cases hi' : i' ∈ range (regionTri h)
    · obtain ⟨x, rfl⟩ := hi
      obtain ⟨x', rfl⟩ := hi'
      rw [hFx, hFx, hK.profile_eq x x' q q' e']
    · obtain ⟨x, rfl⟩ := hi
      rw [hFx, hFn _ _ hi', Real.sqrt_eq_zero'.2 (hzero x q i' q' hi' e')]
    · obtain ⟨x, rfl⟩ := hi'
      rw [hFx, hFn _ _ hi, Real.sqrt_eq_zero'.2 (hzero x q' i q hi e'.symm)]
    · rw [hFn _ _ hi, hFn _ _ hi']
  refine ⟨ρ, fun x q => (hρ _ q).trans (hFx x q), fun i q hi => (hρ i q).trans (hFn i q hi),
    fun p => ?_, fun i => ?_⟩
  · obtain ⟨i, q, rfl⟩ := (bookSchedule w).exists_tri_eq (Nat.zero_le _) p
    rw [hρ]
    by_cases hi : i ∈ range (regionTri h)
    · obtain ⟨x, rfl⟩ := hi
      rw [hFx]
      exact Real.sqrt_nonneg _
    · rw [hFn _ _ hi]
  · by_cases hi : i ∈ range (regionTri h)
    · obtain ⟨x, rfl⟩ := hi
      exact Or.inl fun q hq => by
        rw [hρ, hFx]
        exact Real.sqrt_pos.2 (hδ.pos x q hq)
    · exact Or.inr fun q => (hρ i q).trans (hFn i q hi)

end FieldTheoryResults.Orbifold

end
