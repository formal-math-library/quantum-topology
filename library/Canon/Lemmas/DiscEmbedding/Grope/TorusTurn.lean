/-
Turned tori, as data, and what they change.
-/
import Canon.Lemmas.DiscEmbedding.Good.CollarPhase
import Canon.Lemmas.DiscEmbedding.Grope.DualToriCircles
import Canon.Lemmas.DiscEmbedding.Grope.StoreyCollar

/-!
# Turned tori

Turning the fibres of the tori of tubed discs by phases which are `1` on the tubes leaves the
discs, the stages and the null lines on the tori; only the sockets turn. A socket near whose line
the phase is `1` keeps its germ, and what was built on it.

## Main definitions and results

* `DiscEmbedding.TubedDiscs.IsTorusPhase`: the phases.
* `DiscEmbedding.TubedDiscs.turn`: the turned tubed discs.
* `DiscEmbedding.TubedDiscs.stage_turn`: their stages are the same.
* `DiscEmbedding.IsStorey.congr`: a storey is one on framed circles with the same germs.
-/

open Set Metric Complex Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

universe u

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

namespace TubedDiscs

variable {ι : Type*} (T : TubedDiscs J M ι)

/-- A phase by which a torus may be turned: `1` where it is tubed in. -/
structure IsTorusPhase (e : ℂ → ℂ) : Prop where
  /-- It is smooth. -/
  contDiff : ContDiff ℝ ∞ e
  /-- It does not vanish. -/
  ne_zero : ∀ z, e z ≠ 0
  /-- It is periodic. -/
  periodic : ∀ z, ∀ l ∈ gaussLattice, e (z + l) = e z
  /-- It is `1` on the tubes. -/
  eq_one : ∀ a : ℂ, ‖a‖ ≤ T.tubeRadius → e a = 1

/-- The constant phase `1`. -/
theorem isTorusPhase_one : T.IsTorusPhase fun _ => 1 :=
  ⟨contDiff_const, fun _ => one_ne_zero, fun _ _ _ => rfl, fun _ _ => rfl⟩

variable (e : (ι × ℂ) × (ι × ℂ) → ℂ → ℂ) (he : ∀ pq, T.IsTorusPhase (e pq))

/-- The tubed discs with the tori turned by `e`. -/
def turn : TubedDiscs J M ι :=
  { T with
    torus := fun pq p => T.torus pq (p.1, e pq p.1 * p.2)
    isTube_torus := fun pq h =>
      (T.isTube_torus pq h).phase (he pq).contDiff (he pq).ne_zero (he pq).periodic
    torus_eq := fun pq h a b ha hb => by simp [(he pq).eq_one a ha, T.torus_eq pq h a b ha hb]
    torus_mem := fun pq h z hz => T.torus_mem pq h z (by simpa using hz)
    torus_mem_tube := fun pq h pq' h' z a t ht ha heq =>
      T.torus_mem_tube pq h pq' h' z a t ht ha (by simpa using heq)
    torus_disjoint := fun pq h pq' h' hne z z' => by
      simpa using T.torus_disjoint pq h pq' h' hne z z' }

/-- The turned torus. -/
theorem turn_torus (pq : (ι × ℂ) × (ι × ℂ)) (p : ℂ × ℂ) :
    (T.turn e he).torus pq p = T.torus pq (p.1, e pq p.1 * p.2) := rfl

/-- The discs are the same. -/
theorem turn_toPlumbedDiscs : (T.turn e he).toPlumbedDiscs = T.toPlumbedDiscs := rfl

/-- The tubes are the same. -/
theorem tube_turn (pq : (ι × ℂ) × (ι × ℂ)) : (T.turn e he).tube pq = T.tube pq := rfl

/-- The punctured tori are the same. -/
theorem punctured_turn (pq : (ι × ℂ) × (ι × ℂ)) :
    (T.turn e he).punctured pq = T.punctured pq := by
  simp [punctured, turn]

/-- The stages are the same. -/
theorem stage_turn (i : ι) : (T.turn e he).stage i = T.stage i := by
  rw [stage, stage]
  simp only [tube_turn, punctured_turn]
  rfl

/-- The lines of the sockets are the same. -/
theorem socket_turn_core (s : Bool) (pq : {pq // pq ∈ T.pairs}) (x : ℂ) :
    (T.turn e he).socket s pq (x, 0) = T.socket s pq (x, 0) := by
  simp [socket, gridCircle, turn]

/-- A socket turned by phases equal at its torus is the same. -/
theorem socket_turn_congr {e' : (ι × ℂ) × (ι × ℂ) → ℂ → ℂ} (he' : ∀ pq, T.IsTorusPhase (e' pq))
    (s : Bool) (pq : {pq // pq ∈ T.pairs}) (h : e pq.1 = e' pq.1) :
    (T.turn e he).socket s pq = (T.turn e' he').socket s pq := by
  funext p
  simp [socket, gridCircle, turn, h]

/-- A socket near whose line the phase is `1` keeps its germ. -/
theorem exists_socket_turn_eq (s : Bool) (pq : {pq // pq ∈ T.pairs})
    (h : ∀ x t : ℝ, |t| ≤ 1 / 8 →
      e pq.1 ((1 + I) / 2 + (if s then 1 else I) * (x + t * I)) = 1) :
    ∃ δ > (0 : ℝ), ∀ z w : ℂ, |z.im| < δ →
      (T.turn e he).socket s pq (z, w) = T.socket s pq (z, w) := by
  obtain ⟨δ, hδ, hsmall⟩ := Metric.eventually_nhds_iff.1
    ((((OpenPartialHomeomorph.contDiff_univBall (n := 0) (c := (0 : ℝ))
      (r := 1 / 4)).continuous.tendsto' 0 0
        (OpenPartialHomeomorph.univBall_apply_zero _ _)).eventually
      (ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < 1 / 8 by norm_num))))
  refine ⟨δ, hδ, fun z w hz => ?_⟩
  have h1 := hsmall (y := z.im) (by simpa [Real.dist_eq] using hz)
  rw [Real.dist_eq, sub_zero] at h1
  simp only [socket, gridCircle, turn_torus, h _ _ h1.le, one_mul]

end TubedDiscs

/-- A disc leaves a framed circle with the same germ along the same collar. -/
theorem PlumbedDiscs.HasCollar.congr {ι : Type*} {D : PlumbedDiscs J M ι} {i : ι}
    {C C' : ℂ × ℂ → M} (h : D.HasCollar i C) {δ : ℝ} (hδ : 0 < δ)
    (he : ∀ z w : ℂ, |z.im| < δ → ‖w‖ < δ → C' (z, w) = C (z, w)) : D.HasCollar i C' := by
  obtain ⟨η, hη, h⟩ := h
  refine ⟨min η (δ / 2), lt_min hη (half_pos hδ), fun s ρ v hρ hv => ?_⟩
  rw [lt_min_iff] at hρ hv
  have h1 := Complex.abs_re_le_norm v
  have h2 := Complex.abs_im_le_norm v
  rw [h s ρ v hρ.1 hv.1, he _ _ (show |v.re| < δ by linarith)]
  calc ‖(⟨ρ, v.im⟩ : ℂ)‖ ≤ |ρ| + |v.im| := Complex.norm_le_abs_re_add_abs_im _
    _ < δ := by linarith

/-- A storey is one on framed circles with the same germs. -/
theorem IsStorey.congr {X : Set M} {κ : Type u} {C C' : κ → ℂ × ℂ → M} {n : ℕ}
    {P : Set (Σ ι : Type u, PlumbedDiscs J M ι)} {S : Set M} (h : IsStorey J X C n P S)
    (he : ∀ k, ∃ δ > (0 : ℝ), ∀ z w : ℂ, |z.im| < δ → ‖w‖ < δ → C' k (z, w) = C k (z, w)) :
    IsStorey J X C' n P S := by
  cases h with
  | caps D hX hC hD =>
    refine .caps D hX (fun k => ?_) hD
    obtain ⟨δ, hδ, h⟩ := he k
    exact (hC k).congr hδ h
  | stage T hX hC hoff hself hA hB =>
    refine .stage T hX (fun k => ?_) hoff hself hA hB
    obtain ⟨δ, hδ, h⟩ := he k
    exact (hC k).congr hδ h

end DiscEmbedding
