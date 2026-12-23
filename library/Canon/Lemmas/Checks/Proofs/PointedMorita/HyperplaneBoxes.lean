import Canon.FactorizationHomology.ConstructibleAlgebra
import Canon.Lemmas.Checks.PointedMorita.Morphisms
import Canon.Lemmas.Checks.Proofs.PointedMorita.GridAlgebras
import Canon.Lemmas.Topology.StratifiedExamples
import Canon.Lemmas.Topology.StratifiedModels

/-!
# Open boxes in Euclidean space

## Main results

* `Topology.exists_homeomorph_box`: an open box is homeomorphic to Euclidean space, coordinate by
  coordinate.
* `Topology.exists_homeomorph_cone`: the open cone over two points is the line.
-/

universe u v

open NNReal TopologicalSpace

noncomputable section

namespace Topology

/-- Homeomorphic spaces have homeomorphic open cones. -/
def OpenCone.congr {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : OpenCone X ≃ₜ OpenCone Y where
  toFun := Quotient.lift (Sum.elim (fun _ => apex) fun z => mk z.1 (e z.2)) fun a b h => by
    rcases h with rfl | ⟨ha, hb⟩
    · rfl
    · rcases a with _ | ⟨t, x⟩ <;> rcases b with _ | ⟨t', x'⟩ <;> simp_all
  invFun := Quotient.lift (Sum.elim (fun _ => apex) fun z => mk z.1 (e.symm z.2)) fun a b h => by
    rcases h with rfl | ⟨ha, hb⟩
    · rfl
    · rcases a with _ | ⟨t, x⟩ <;> rcases b with _ | ⟨t', x'⟩ <;> simp_all
  left_inv c := by
    rcases eq_apex_or_eq_mk c with rfl | ⟨t, x, -, rfl⟩
    exacts [rfl, congrArg (mk t) (e.symm_apply_apply x)]
  right_inv c := by
    rcases eq_apex_or_eq_mk c with rfl | ⟨t, x, -, rfl⟩
    exacts [rfl, congrArg (mk t) (e.apply_symm_apply x)]
  continuous_toFun := continuous_iff.2 (continuous_mk.comp (continuous_id.prodMap e.continuous))
  continuous_invFun :=
    continuous_iff.2 (continuous_mk.comp (continuous_id.prodMap e.symm.continuous))

/-- The cone over two points is the line, with the cone point at the origin. -/
theorem exists_homeomorph_cone (p : ℕ) : ∃ e : ℝ ≃ₜ OpenCone (ULift.{u} Bool), e 0 = OpenCone.apex ∧
    ∀ t, coneLevel p (fun _ => 0) (e t) = if t = 0 then p else p + 1 := by
  let e := coneBoolHomeomorph.symm.trans (OpenCone.congr Homeomorph.ulift.{u}.symm)
  have h₀ : e 0 = OpenCone.apex := by
    have : coneBoolHomeomorph.symm 0 = OpenCone.apex :=
      coneBoolHomeomorph.symm_apply_apply OpenCone.apex
    exact congrArg (OpenCone.congr Homeomorph.ulift.{u}.symm) this
  refine ⟨e, h₀, fun t => ?_⟩
  split_ifs with ht
  · rw [ht, h₀]
    rfl
  · rcases OpenCone.eq_apex_or_eq_mk (e t) with h | ⟨r, b, hr, h⟩
    · exact absurd (e.injective (h.trans h₀.symm)) ht
    · rw [h]
      exact if_neg hr.ne'

/-- An open box is homeomorphic to Euclidean space, coordinate by coordinate, so that a given point
goes to the origin. -/
theorem exists_homeomorph_box {n : ℕ} {lo hi : Fin n → ℝ} {U : Opens (ULift.{u} (Fin n → ℝ))}
    (hU : ∀ x, x ∈ U ↔ ∀ d, lo d < x.down d ∧ x.down d < hi d) {x : ULift.{u} (Fin n → ℝ)}
    (hx : x ∈ U) : ∃ φ : U ≃ₜ (Fin n → ℝ), ∀ y d, φ y d = 0 ↔ y.1.down d = x.down d := by
  have h : ∀ d, 0 < (hi d - lo d) / 2 := fun d => by linarith [((hU x).1 hx d).1, ((hU x).1 hx d).2]
  let H := OpenPartialHomeomorph.pi fun d =>
    (OpenPartialHomeomorph.univBall ((lo d + hi d) / 2) ((hi d - lo d) / 2)).symm
  have hs : ∀ y, y ∈ U ↔ y.down ∈ H.source := fun y => by
    refine (hU y).trans ((forall_congr' fun d => ?_).trans Set.mem_univ_pi.symm)
    change _ ↔ y.down d ∈ (OpenPartialHomeomorph.univBall _ _).target
    rw [OpenPartialHomeomorph.univBall_target _ (h d), Real.ball_eq_Ioo]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have ht : H.target = Set.univ := (Set.pi_congr rfl fun d _ =>
    OpenPartialHomeomorph.univBall_source _ _).trans (Set.pi_univ _)
  let φ : U ≃ₜ (Fin n → ℝ) := ((Homeomorph.ulift.subtype hs).trans
    (H.toHomeomorphSourceTarget.trans (Homeomorph.setCongr ht))).trans
      ((Homeomorph.Set.univ _).trans (Homeomorph.subRight (H x.down)))
  exact ⟨φ, fun y d => sub_eq_zero.trans ⟨fun h => (OpenPartialHomeomorph.univBall _ _).symm.injOn
    ((hs _).1 y.2 d trivial) ((hs _).1 hx d trivial) h, fun h => congrArg _ h⟩⟩

end Topology
