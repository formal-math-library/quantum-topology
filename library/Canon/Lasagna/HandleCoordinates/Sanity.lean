/-
Tests for the coordinates of the handle cores.
-/
import Canon.Lasagna.HandleCoordinates
import Canon.Kirby.TwoHandlebody.Sanity
import Canon.Lemmas.Lasagna.HandleClass.Coordinates
import Canon.Lemmas.Lasagna.TwoHandle.Cores
import Mathlib.Tactic

/-!
# Tests for handle coordinates

* They are unique.
* A core directed like the component is a unit vector, one directed against it its negative,
  and a pair of opposite cores is zero.
* With a handle, the negated coordinates are not handle coordinates.
* Every framed link has a 2-handlebody with handle coordinates, in which a core directed like
  the component has the coordinate `1` and one directed against it `-1`.
* Maps of the 0-handle that collapse it have no handle coordinates.
-/

namespace Lasagna.HandleCoordinatesSanity

open scoped Manifold ContDiff
open AlgebraicTopology

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W] {o : Manifold.Orientation I W} {m : ℕ}
  {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W} {T : Knot.Tube L}
  {κ κ' : (singularHomologyB ℤ 2).obj (TopCat.of W) ≃ₗ[ℤ] (Fin m → ℤ)}

/-- A single core directed like the component is a unit vector. -/
theorem single_core (h : IsHandleCoordinates o g η T κ) (i : Fin m)
    (F : Filling o (OrientedFramedLink.empty I W) (fun _ : Fin 1 => cable T (Pi.single i 1, 0)))
    (x : (singularHomologyB ℤ 2).obj (TopCat.of W)) (hF : IsCoreFilling g η T F)
    (hx : F.HasClass x) : κ x = Pi.single i 1 :=
  (h.2.2 _ F x hF hx).trans (funext fun j => by rcases eq_or_ne j i with rfl | e <;> simp [*])

/-- A pair of opposite cores is zero. -/
theorem pair_core (h : IsHandleCoordinates o g η T κ) (i : Fin m)
    (F : Filling o (OrientedFramedLink.empty I W)
      (fun _ : Fin 1 => cable T (Pi.single i 1, Pi.single i 1)))
    (x : (singularHomologyB ℤ 2).obj (TopCat.of W)) (hF : IsCoreFilling g η T F)
    (hx : F.HasClass x) : x = 0 :=
  κ.map_eq_zero_iff.1 ((h.2.2 _ F x hF hx).trans (funext fun j => sub_self _))

/-- Handle coordinates are unique. -/
theorem coordinates_unique (h : IsHandleCoordinates o g η T κ)
    (h' : IsHandleCoordinates o g η T κ') : κ = κ' := by
  have key : κ.symm.toLinearMap = κ'.symm.toLinearMap := by
    refine (Pi.basisFun ℤ (Fin m)).ext fun i => ?_
    obtain ⟨F, hF, x, hx⟩ := h.2.1 (Pi.single i 1, 0)
    simp only [Pi.basisFun_apply, LinearEquiv.coe_coe]
    conv_lhs => rw [← single_core h i F x hF hx]
    conv_rhs => rw [← single_core h' i F x hF hx]
    simp
  exact LinearEquiv.symm_bijective.injective (LinearEquiv.toLinearMap_injective key)

/-- **Non-example.**  The negated coordinates are not handle coordinates if there is a handle. -/
theorem not_neg (h : IsHandleCoordinates o g η T κ) (i : Fin m) :
    ¬ IsHandleCoordinates o g η T (κ.trans (LinearEquiv.neg ℤ)) := fun h' => by
  obtain ⟨F, hF, x, hx⟩ := h.2.1 (Pi.single i 1, 0)
  have e := single_core h' i F x hF hx
  rw [LinearEquiv.trans_apply, single_core h i F x hF hx] at e
  simpa using congrFun e i

/-- **Non-example.**  A constant map of the 0-handle has no handle coordinates, as no ball of a
filling shrinks it. -/
theorem not_isHandleCoordinates_const (p : W) :
    ¬ IsHandleCoordinates o (fun _ => p) η T κ := fun h => by
  obtain ⟨F, ⟨-, r, -, hb, -⟩, -⟩ := h.2.1 (0, 0)
  obtain ⟨U, -, hU, -, hinj, -⟩ := (F.ball 0).exists_open'
  have hv : ‖EuclideanSpace.single (0 : Fin 4) (1 : ℝ)‖ = 1 := by simp
  have h0 := Metric.mem_closedBall_self (x := (0 : EuclideanSpace ℝ (Fin 4))) zero_le_one
  have h1 : EuclideanSpace.single (0 : Fin 4) (1 : ℝ) ∈ Metric.closedBall 0 1 :=
    mem_closedBall_zero_iff.2 hv.le
  have e := hinj (hU h0) (hU h1) ((hb 0 h0).trans (hb _ h1).symm)
  simp [← e] at hv

/-- **Example.**  For every framed link there are a 2-handlebody and handle coordinates on it: a
core capped off is the unit vector if it is directed like the component and minus it if it is
directed against it. -/
theorem exists_isHandleCoordinates {n : ℕ}
    (M : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) ∞ W) (_ : T2Space W) (o : Manifold.Orientation (𝓡∂ 4) W)
      (T : Knot.Tube M.toLink) (g : EuclideanSpace ℝ (Fin 4) → W) (η : Fin n → ℂ × ℂ → W)
      (κ : (singularHomologyB ℤ 2).obj (TopCat.of W) ≃ₗ[ℤ] (Fin n → ℤ)),
      IsHandleMaps o T g η ∧ (∀ i, (T.corePair i).sphereLinkingNumber 0 1 = M.framing i) ∧
        IsHandleCoordinates o g η T κ ∧
        (∀ (i : Fin n)
          (F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W)
            (fun _ : Fin 1 => cable T (Pi.single i 1, 0))) x,
          IsCoreFilling g η T F → F.HasClass x → κ x = Pi.single i 1) ∧
        ∀ (i : Fin n)
          (F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W)
            (fun _ : Fin 1 => cable T (0, Pi.single i 1))) x,
          IsCoreFilling g η T F → F.HasClass x → κ x = -Pi.single i 1 := by
  obtain ⟨W, i₁, i₂, i₃, o, hW⟩ := Kirby.exists_isTwoHandlebody M
  obtain ⟨hs, -, ht2, -⟩ := hW.compact_finrank
  obtain ⟨-, T, hT, φ, g, η, hd⟩ := hW
  have h : IsHandleMaps o T g η := ⟨φ, hd⟩
  obtain ⟨κ, hκ, -⟩ := h.exists_isHandleCoordinates
  refine ⟨W, i₁, i₂, hs, ht2, o, T, g, η, κ, h, hT, hκ,
    fun i F x hF hx => single_core hκ i F x hF hx,
    fun i F x hF hx => (hκ.2.2 _ F x hF hx).trans (funext fun j => ?_)⟩
  rcases eq_or_ne j i with rfl | e <;> simp [*]

end

end Lasagna.HandleCoordinatesSanity
