import Canon.Lemmas.Checks.TangentialTypes.Classification
import Canon.Lemmas.CobordismProgram.StrictLifts.FrameSpace
import Canon.Topology.Homotopy.SerreFibration
import Mathlib.Topology.Homotopy.Equiv

/-!
# The frames of a tangential structure are a Serre fibration that replaces it

Let `θ : X → BO(d)` be a tangential structure.  The isomorphisms from the plane of a point of `X` to
planes of `ℝ^∞` deform to the identity of this plane, by the planes between the two.  So the
points of `X` with these identities form a homotopy equivalence of `X` with the space of frames.
It is a map over `BO(d)`, and the map from the space of frames to `BO(d)` is a Serre fibration: when
the second plane moves, the isomorphism moves with it.

## Main results

* `CobordismProgram.Topological.isSerreFibration_frames`
* `CobordismProgram.Topological.framesHomotopyEquiv`
-/

open Bundle CobordismProgram.Theta Checks.TangentialTypes FurtherTheorems.TangentialFibration TopCat
open scoped unitInterval

noncomputable section

namespace CobordismProgram.Topological

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, infiniteGrassmannian d))

/-- The point of `X` of a frame. -/
def ofFrames : C(FrameSpace θ, X) :=
  ⟨fun e ↦ e.1.1, by fun_prop⟩

/-- A frame is given by the vectors to which it sends those of the plane of its point. -/
theorem frameOf_eq (e : FrameSpace θ) {V : infiniteGrassmannian d}
    (f : (θ e.1.1).1 ≃ₗ[ℝ] V.1) (h : ∀ w, (f w : ℕ →₀ ℝ) = frameEquiv θ e w) :
    frameOf θ e.1.1 (θ e.1.1) V rfl f = e := by
  obtain rfl : V = frames θ e := Subtype.ext (by
    have h : V.1.subtype ∘ₗ f.toLinearMap =
        (frames θ e).1.subtype ∘ₗ (frameEquiv θ e).toLinearMap := LinearMap.ext h
    have := congrArg LinearMap.range h
    rwa [LinearEquiv.range_comp, LinearEquiv.range_comp, Submodule.range_subtype,
      Submodule.range_subtype] at this)
  exact Subtype.ext (Prod.ext rfl (Prod.ext rfl (funext fun m ↦
    (congrArg DFunLike.coe (h _)).trans (frameEquiv_projColumn θ e m))))

/-- Frames deform to the identities of the planes of their points. -/
theorem toFrames_comp_homotopic :
    ((toFrames θ).comp (ofFrames θ)).Homotopic (.id (FrameSpace θ)) := by
  obtain ⟨P, l, hl, hlc⟩ := exists_blend (Y := I × FrameSpace θ) (W := fun y ↦ θ y.2.1.1)
    (V := fun y ↦ frames θ y.2) (by fun_prop) (by fun_prop) (fun y ↦ frameEquiv θ y.2)
    (fun m n ↦ by
      simp only [frameEquiv_projColumn]
      fun_prop)
    (t := fun y ↦ y.1) (s := fun y ↦ y.1 * (1 - y.1)) (by fun_prop) (by fun_prop) fun y ↦ by
      by_cases h : (y.1 * (1 - y.1) : ℝ) = 0
      · exact .inr ⟨h, (mul_eq_zero.1 h).imp_right fun h ↦ .inl (sub_eq_zero.1 h).symm⟩
      · exact .inl h
  refine ⟨{
    toFun := fun y ↦ frameOf θ y.2.1.1 (θ y.2.1.1) (P y) rfl (l y)
    continuous_toFun := continuous_frameOf (by fun_prop) (fun _ ↦ rfl) P.continuous l fun m n ↦ ?_
    map_zero_left := fun e ↦ ?_
    map_one_left := fun e ↦ ?_ }⟩
  · exact (continuous_framePoint continuous_snd (hlc m) (fun y ↦ Subtype.prop _) n).congr fun y ↦
      congrArg (fun w : (θ y.2.1.1).1 ↦ (w : ℕ →₀ ℝ) n) ((frameEquiv θ y.2).symm_apply_apply _)
  · have h (w v : ℕ →₀ ℝ) : blend (0 : I) ((0 : I) * (1 - (0 : I))) w v = w := by simp [blend]
    refine frameOf_eq θ (toFrames θ e.1.1) (l (0, e)) fun w ↦ ((hl (0, e) w).trans (h _ _)).trans ?_
    rw [frameEquiv_toFrames]
    rfl
  · exact frameOf_eq θ e (l (1, e)) fun w ↦ (hl (1, e) w).trans (by simp [blend])

/-- **The space of frames of a tangential structure is homotopy equivalent to its space**, by a map
over `BO(d)`. -/
def framesHomotopyEquiv : ContinuousMap.HomotopyEquiv X (FrameSpace θ) where
  toFun := toFrames θ
  invFun := ofFrames θ
  left_inv := .refl _
  right_inv := toFrames_comp_homotopic θ

/-- The planes of a homotopy of maps of a compact space to `BO(d)` are isomorphic to those at its
start, by the identity at the start. -/
theorem exists_transport {K : Type} [TopologicalSpace K] [CompactSpace K]
    (H : C(K × I, infiniteGrassmannian d)) :
    ∃ M : ∀ y : K × I, (H y).1 ≃ₗ[ℝ] (H (y.1, 0)).1,
      (∀ c, M (c, 0) = .refl ℝ _) ∧ ∀ m n, Continuous fun y ↦
        (M y ⟨projColumn (H y) m, (projColumn_spec _ m).1⟩ : ℕ →₀ ℝ) n := by
  let r : C(K × I, K × I) := ⟨fun y ↦ (y.1, 0), by fun_prop⟩
  obtain ⟨e, he, he'⟩ := isomorphic_of_homotopic (θ₀ := H) (θ₁ := H.comp r)
    ⟨{ toFun := fun y ↦ H (y.2.1, σ y.1 * y.2.2)
       continuous_toFun := by fun_prop
       map_zero_left := fun y ↦ by simp
       map_one_left := fun y ↦ by simp [r] }⟩
  refine ⟨fun y ↦ (e y).trans (e (y.1, 0)).symm, fun c ↦ (e (c, 0)).self_trans_symm, fun m n ↦ ?_⟩
  have h₁ : Continuous fun y ↦ (⟨y, ⟨projColumn (H y) m, (projColumn_spec _ m).1⟩⟩ :
      TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre H)) :=
    continuous_induced_rng.2 (continuous_id.prodMk
      (continuous_pi fun k ↦ (continuous_projColumn m k).comp H.continuous))
  have h₂ : Continuous fun y : K × I ↦
      (⟨r y, e y ⟨projColumn (H y) m, (projColumn_spec _ m).1⟩⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre (H.comp r))) := by
    have h := (TangentialFibre.continuous_vec (H.comp r)).comp (he.comp h₁)
    exact continuous_induced_rng.2 (r.continuous.prodMk h)
  exact (continuous_apply n).comp ((TangentialFibre.continuous_vec H).comp (he'.comp h₂))

/-- **The frames of a tangential structure are a Serre fibration** over `BO(d)`: the point of `X`
stays, and its isomorphism is composed with those of the moving plane. -/
theorem isSerreFibration_frames (θ : C(X, infiniteGrassmannian d)) :
    (frames θ).IsSerreFibration := fun n g H hH ↦ by
  obtain ⟨M, hM, hMc⟩ := exists_transport H
  let j (y : (Fin n → I) × I) : (frames θ (g y.1)).1 ≃ₗ[ℝ] (H (y.1, 0)).1 :=
    .ofEq _ _ (congrArg Subtype.val (hH y.1).symm)
  let f (y : (Fin n → I) × I) : (θ (g y.1).1.1).1 ≃ₗ[ℝ] (H y).1 :=
    ((frameEquiv θ (g y.1)).trans (j y)).trans (M y).symm
  refine ⟨⟨fun y ↦ frameOf θ (g y.1).1.1 (θ (g y.1).1.1) (H y) rfl (f y),
    continuous_frameOf (by fun_prop) (fun _ ↦ rfl) H.continuous f fun m n ↦ ?_⟩, fun c ↦ ?_,
    ContinuousMap.ext fun _ ↦ rfl⟩
  · exact continuous_framePoint (g.continuous.comp continuous_fst) (hMc m)
      (fun y ↦ hH y.1 ▸ Subtype.prop _) n
  · refine frameOf_eq θ (g c) (f (c, 0)) fun w ↦ ?_
    change ((M (c, 0)).symm (j (c, 0) (frameEquiv θ (g c) w)) : ℕ →₀ ℝ) = _
    rw [hM]
    rfl

end CobordismProgram.Topological
