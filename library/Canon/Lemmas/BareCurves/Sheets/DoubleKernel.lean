/-
Lemmas only: Green's functions of the doubles of the domains of bare maps.
-/
import Canon.Lemmas.BareCurves.Sheets.DoubleMap
import Canon.Lemmas.BareCurves.Sheets.MapKernel

/-!
# Green's functions of doubles

The windows of the domain of a map stay away from its boundary.  The windows of its double do not,
so that Green's functions of the double see a neighbourhood of the boundary, too.

## Main definition

* `BareCurves.Sheets.doubleKernel a κ v p z`: the inverse of Green's function of the double with the
  pole `z`, with the weight `κ` for the poles.

## Main result

* `BareCurves.Sheets.isStable_doubleKernel`: this function depends continuously on the map.
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves.Sheets

open Double

variable {X : Type} [TopologicalSpace X] {L : Set X} {a κ : X → ℝ}

/-- The inverse of Green's function of the double of the domain of `v`, in the window that `a` cuts
out, with the pole `z`.  The poles have the weight `κ`. -/
def doubleKernel (a κ : X → ℝ) (v : BareMap L) (p z : v.carrier) : ℝ :=
  let A : Unbordered (Double v.carrier) → ℝ := fun x => a (v.toFun (fold x))
  open Classical in if IsWindow A then κ (v.toFun z) * (green A (upper z) (upper p))⁻¹ else 0

/-- Inverses of Green's functions lie in the unit interval. -/
theorem abs_inv_green_le {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    (A : S → ℝ) (q p : S) : |(green A q p)⁻¹| ≤ 1 := by
  rw [green]
  split_ifs with h
  · have h1 := h.choose_spec
    rcases eq_or_ne p q with rfl | hp
    · simp [h1.self]
    · have h2 := (h1.off p hp).one_le
      rw [abs_of_nonneg (inv_nonneg.2 (zero_le_one.trans h2))]
      exact inv_le_one_of_one_le₀ h2
  · simp

variable (ha : IsWeight a κ)

include ha

theorem IsWeight.abs_doubleKernel_le (v : BareMap L) (p z : v.carrier) :
    |doubleKernel a κ v p z| ≤ 1 := by
  have h := ha.mem_Icc (v.toFun z)
  rw [doubleKernel]
  split_ifs
  · rw [abs_mul, abs_of_nonneg h.1]
    exact mul_le_one₀ h.2 (abs_nonneg _) (abs_inv_green_le _ _ _)
  · simp

theorem IsWeight.continuous_doubleKernel (v : BareMap L) :
    Continuous fun x : v.carrier × v.carrier => doubleKernel a κ v x.1 x.2 := by
  by_cases hA : IsWindow fun x : Unbordered (Double v.carrier) => a (v.toFun (fold x))
  · simp only [doubleKernel, hA, if_true]
    refine continuous_iff_continuousAt.2 fun x => ?_
    rcases lt_or_ge (a (v.toFun x.2)) (-1) with h | h
    · have h1 : univ ×ˢ {q : Unbordered (Double v.carrier) | a (v.toFun (fold q)) < -1} ∈
          𝓝 (upper x.1, upper x.2) :=
        (isOpen_univ.prod (isOpen_lt hA.continuous continuous_const)).mem_nhds ⟨mem_univ _, h⟩
      have h2 : Continuous fun x : v.carrier × v.carrier => (upper x.1, upper x.2) :=
        (isClosedEmbedding_upper.continuous.comp continuous_fst).prodMk
          (isClosedEmbedding_upper.continuous.comp continuous_snd)
      exact (ha.continuous.comp (v.continuous_toFun.comp continuous_snd)).continuousAt.mul
        (((continuousOn_inv_green hA).continuousAt h1).comp (f := fun x : v.carrier × v.carrier =>
          (upper x.1, upper x.2)) h2.continuousAt)
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      have hcont : Continuous fun x : v.carrier × v.carrier => a (v.toFun x.2) :=
        ha.continuous_left.comp (v.continuous_toFun.comp continuous_snd)
      filter_upwards [(isOpen_lt continuous_const hcont).mem_nhds
        (show -2 < a (v.toFun x.2) by linarith)] with y hy
      rw [not_not.1 fun h1 => (ha.le _ h1).not_gt hy, zero_mul]
  · simpa [doubleKernel, hA] using continuous_const

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ, E) ∞ X] {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J : ℝ → EndoField E X}

/-- **Green's functions of the doubles** depend continuously on the map. -/
theorem isStable_doubleKernel
    (hwin : ∀ t (u : BareMap L) P, (nearly (σ t) (J t) u P).NeBot →
      IsWindow fun x : Unbordered (Double u.carrier) => a (u.toFun (fold x))) :
    IsStable σ J fun _ => doubleKernel a κ (L := L) := by
  refine ⟨fun _ => ha.continuous_doubleKernel, fun t u P => ⟨1, .of_forall fun q =>
    ha.abs_doubleKernel_le q.2.1⟩, fun t u P O hO hPO ε hε => ?_⟩
  rcases (nearly (σ t) (J t) u P).eq_or_neBot with h0 | h0
  · simp [h0]
  have hA := hwin t u P h0
  classical
  let P' : Finset (Unbordered (Double u.carrier)) := P.image upper ∪ P.image lower
  have hP {p : u.carrier} (hp : p ∈ P) : (upper p : Unbordered (Double u.carrier)) ∈ P' ∧
      (lower p : Unbordered (Double u.carrier)) ∈ P' :=
    ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)⟩
  obtain ⟨W, hW, hPW, δ, hδ, h1⟩ := hA.exists_forall_forall_abs_sub_le (P := P')
    (hO.preimage continuous_fold) (fun p hp => by
      obtain hp | hp := Finset.mem_union.1 hp <;> obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hp <;>
        exact hPO hs) (half_pos hε)
  have hW' : IsOpen (upper ⁻¹' W ∩ lower ⁻¹' W) :=
    (hW.preimage isClosedEmbedding_upper.continuous).inter
      (hW.preimage isClosedEmbedding_lower.continuous)
  have hPW' : ↑P ⊆ upper ⁻¹' W ∩ lower ⁻¹' W := fun p hp => ⟨hPW (hP hp).1, hPW (hP hp).2⟩
  have hWW : fold ⁻¹' (upper ⁻¹' W ∩ lower ⁻¹' W) ⊆ W := fun p hp => by
    obtain ⟨s, rfl⟩ | ⟨s, rfl⟩ := upper_or_lower p
    exacts [hp.1, hp.2]
  have hwin' : ∀ᶠ q in nearly (σ t) (J t) u P,
      IsWindow fun x : Unbordered (Double q.1.carrier) => a (q.1.toFun (fold x)) := by
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with q hq
    exact hwin t q.1 ∅ (neBot_nearly hq)
  filter_upwards [tendsto_snd.eventually hwin', eventually_isNear ha.continuous_left hW' hPW' hδ,
    eventually_isNear ha.continuous hO hPO (half_pos hε)] with q hq h2 h3 p hp z hz
  simp only [doubleKernel, hA, hq, if_true]
  have h4 := ha.mem_Icc (u.toFun z)
  have h5 : |κ (q.2.1.toFun (q.2.2 z)) - κ (u.toFun z)| ≤ ε / 2 := h3.abs_sub_le z hz
  refine (abs_mul_sub_mul_le h4.1 (abs_inv_green_le _ _ _)).trans ((add_le_add h5 ?_).trans_eq
    (add_halves ε))
  by_cases h6 : κ (u.toFun z) = 0
  · rw [h6, zero_mul]
    exact (half_pos hε).le
  · have h7 := (h1 (h2.double.mono hWW le_rfl) hq (upper z) hz (ha.le _ h6) (upper p) hp).1
    rw [doubleMap_upper, doubleMap_upper] at h7
    exact (mul_le_of_le_one_left (abs_nonneg _) h4.2).trans h7

end BareCurves.Sheets
