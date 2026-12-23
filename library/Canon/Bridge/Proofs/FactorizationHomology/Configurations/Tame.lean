/-
Families of embeddings of planes with continuous derivatives, and rotations of one plane.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.Planting
import Canon.FactorizationHomology.Coefficient

/-!
# Tame families of embeddings and whiskered turns

A family of embeddings of planes is tame when its maps and their derivatives depend continuously
on the parameter and the point.  Rotating one of the planes between two fixed embeddings is such a
family.

## Main definitions

* `FactorizationHomology.Bridge.IsTame`
* `FactorizationHomology.Bridge.turnPlane`
-/

universe u

open CategoryTheory Set Topology
open scoped unitInterval ContDiff

noncomputable section

namespace FactorizationHomology.Bridge

open Disk2Op

variable {l m n : ℕ} {T : Type*} [TopologicalSpace T]

/-- A family of embeddings of planes with continuous derivatives and a fixed index map. -/
structure IsTame (H : T → PlanesEmbedding m n) : Prop where
  index_eq : ∀ t t' i, (H t).index i = (H t').index i
  continuous_map : ∀ i, Continuous fun q : T × ℂ => complexMap (H q.1) i q.2
  continuous_fderiv : ∀ i, Continuous fun q : T × ℂ => fderiv ℝ (complexMap (H q.1) i) q.2

theorem complexMap_comp (f : PlanesEmbedding l m) (g : PlanesEmbedding m n) (i : Fin l) :
    complexMap (f.comp g) i = complexMap g (f.index i) ∘ complexMap f i :=
  funext fun z => by simp [complexMap, PlanesEmbedding.comp]

theorem complexMap_ofComplex (g : Fin m → ℂ → ℂ) (hg : ∀ i, IsPlaneEmbedding (g i))
    (ha : ∀ i i', i < i' → ∀ z w, g i z ≠ g i' w) : complexMap (ofComplex g hg ha) = g :=
  funext₂ fun i z => by simp [complexMap, ofComplex]

theorem isTame_const (f : PlanesEmbedding m n) : IsTame fun _ : T => f where
  index_eq _ _ _ := rfl
  continuous_map i := (isPlaneEmbedding_complexMap f i).contDiff.continuous.comp continuous_snd
  continuous_fderiv i :=
    ((isPlaneEmbedding_complexMap f i).contDiff.continuous_fderiv (by simp)).comp continuous_snd

theorem continuous_comp_family {X : Type*} [TopologicalSpace X] {G : T → ℂ → X}
    {F : T → ℂ → ℂ} (hG : Continuous fun q : T × ℂ => G q.1 q.2)
    (hF : Continuous fun q : T × ℂ => F q.1 q.2) :
    Continuous fun q : T × ℂ => G q.1 (F q.1 q.2) :=
  hG.comp (continuous_fst.prodMk hF)

theorem IsTame.comp {F : T → PlanesEmbedding l m} {G : T → PlanesEmbedding m n} (hF : IsTame F)
    (hG : IsTame G) : IsTame fun t => (F t).comp (G t) := by
  refine ⟨fun t t' i => ?_, fun i => ?_, fun i => ?_⟩
  · show (G t).index ((F t).index i) = (G t').index ((F t').index i)
    rw [hF.index_eq t t', hG.index_eq t t']
  all_goals rcases isEmpty_or_nonempty T with hT | ⟨⟨t₀⟩⟩
  · exact continuous_of_const fun q => isEmptyElim q.1
  · have e : ∀ q : T × ℂ, complexMap ((F q.1).comp (G q.1)) i q.2 =
        complexMap (G q.1) ((F t₀).index i) (complexMap (F q.1) i q.2) := fun q => by
      rw [complexMap_comp, hF.index_eq q.1 t₀, Function.comp_apply]
    simp only [e]
    exact continuous_comp_family (G := fun t => complexMap (G t) ((F t₀).index i))
      (F := fun t => complexMap (F t) i) (hG.continuous_map _) (hF.continuous_map i)
  · exact continuous_of_const fun q => isEmptyElim q.1
  · have e : ∀ q : T × ℂ, fderiv ℝ (complexMap ((F q.1).comp (G q.1)) i) q.2 =
        (fderiv ℝ (complexMap (G q.1) ((F t₀).index i)) (complexMap (F q.1) i q.2)).comp
          (fderiv ℝ (complexMap (F q.1) i) q.2) := fun q => by
      rw [complexMap_comp, hF.index_eq q.1 t₀]
      exact fderiv_comp q.2 ((isPlaneEmbedding_complexMap _ _).differentiable _)
        ((isPlaneEmbedding_complexMap _ _).differentiable _)
    simp only [e]
    exact (continuous_comp_family (G := fun t => fderiv ℝ (complexMap (G t) ((F t₀).index i)))
      (F := fun t => complexMap (F t) i) (hG.continuous_fderiv _)
      (hF.continuous_map i)).clm_comp (hF.continuous_fderiv i)

theorem IsTame.comp_right {T' : Type*} [TopologicalSpace T'] {H : T → PlanesEmbedding m n}
    (hH : IsTame H) {φ : T' → T} (hφ : Continuous φ) : IsTame fun t => H (φ t) where
  index_eq _ _ := hH.index_eq _ _
  continuous_map i :=
    Continuous.comp (g := fun q : T × ℂ => complexMap (H q.1) i q.2)
      (f := fun q : T' × ℂ => (φ q.1, q.2)) (hH.continuous_map i)
      ((hφ.comp continuous_fst).prodMk continuous_snd)
  continuous_fderiv i :=
    Continuous.comp (g := fun q : T × ℂ => fderiv ℝ (complexMap (H q.1) i) q.2)
      (f := fun q : T' × ℂ => (φ q.1, q.2)) (hH.continuous_fderiv i)
      ((hφ.comp continuous_fst).prodMk continuous_snd)

theorem coords_rot (θ : ℝ) (z : ℂ) :
    planeCoords.symm (PlaneMap.rot θ (planeCoords z)) = Complex.exp (θ * Complex.I) * z := by
  refine (LinearIsometryEquiv.symm_apply_eq _).2 (PiLp.ext fun i => ?_)
  fin_cases i <;>
    simp [planeCoords, PlaneMap.rot, Complex.orthonormalBasisOneI_repr_apply, Complex.exp_re,
      Complex.exp_im]
  ring

/-- Each plane is kept, and the plane `i` is turned by the angle `θ`. -/
def turnPlane (i : Fin l) (θ : ℝ) : PlanesEmbedding l l where
  index := id
  map j := if j = i then PlaneMap.rot θ else id
  smooth j := by
    split_ifs
    exacts [PlaneMap.contDiff_rot θ, contDiff_id]
  injective j := by
    split_ifs
    exacts [PlaneMap.injective_rot θ, Function.injective_id]
  positive j p := by
    split_ifs
    exacts [(PlaneMap.det_fderiv_rot θ p).symm ▸ one_pos, PlaneMap.det_fderiv_id_pos p]
  apart _ _ h hi := absurd hi h.ne

@[simp]
theorem turnPlane_index (i j : Fin l) (θ : ℝ) : (turnPlane i θ).index j = j :=
  rfl

theorem complexMap_turnPlane (i j : Fin l) (θ : ℝ) :
    complexMap (turnPlane i θ) j =
      fun z => (if j = i then Complex.exp (θ * Complex.I) else 1) * z := by
  funext z
  simp only [complexMap, Function.comp_apply, turnPlane]
  split_ifs with h
  · exact coords_rot θ z
  · simp

theorem isTame_turnPlane (i : Fin l) {θ : T → ℝ} (hθ : Continuous θ) :
    IsTame fun t => turnPlane i (θ t) := by
  have hw : ∀ j, Continuous fun t => if j = i then Complex.exp (θ t * Complex.I) else 1 := by
    intro j
    split_ifs <;> fun_prop
  refine ⟨fun _ _ _ => rfl, fun j => ?_, fun j => ?_⟩
  · simp only [complexMap_turnPlane]
    exact ((hw j).comp continuous_fst).mul continuous_snd
  · simp only [complexMap_turnPlane]
    have h : ∀ (w z : ℂ), fderiv ℝ (fun x => w * x) z = w • ContinuousLinearMap.id ℝ ℂ :=
      fun w z => ((hasFDerivAt_id z).const_mul w).fderiv
    simp only [h]
    exact ((hw j).comp continuous_fst).smul continuous_const

/-- The embedding that turns the plane `i` by `2πt` between two fixed embeddings. -/
def whiskeredTurn (f : PlanesEmbedding m l) (i : Fin l) (g : PlanesEmbedding l n) (t : I) :
    PlanesEmbedding m n :=
  f.comp ((turnPlane i (2 * Real.pi * t)).comp g)

theorem isTame_whiskeredTurn (f : PlanesEmbedding m l) (i : Fin l) (g : PlanesEmbedding l n) :
    IsTame (whiskeredTurn f i g) :=
  (isTame_const f).comp ((isTame_turnPlane i (by fun_prop)).comp (isTame_const g))

theorem complexMap_whiskeredTurn (f : PlanesEmbedding m l) (i : Fin l) (g : PlanesEmbedding l n)
    (t : I) (j : Fin m) (z : ℂ) :
    complexMap (whiskeredTurn f i g t) j z = complexMap g (f.index j)
      ((if f.index j = i then Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) else 1) *
        complexMap f j z) := by
  simp [whiskeredTurn, complexMap_comp, complexMap_turnPlane]

theorem whiskeredTurn_zero (f : PlanesEmbedding m l) (i : Fin l) (g : PlanesEmbedding l n) :
    whiskeredTurn f i g 0 = whiskeredTurn f i g 1 := by
  have h : ∀ j, (turnPlane i (2 * Real.pi * (0 : I) : ℝ)).map j =
      (turnPlane i (2 * Real.pi * (1 : I) : ℝ)).map j := fun j => by
    simp [turnPlane, PlaneMap.rot_zero, PlaneMap.rot_two_pi]
  exact congrArg (fun e => f.comp (PlanesEmbedding.comp e g))
    (PlanesEmbedding.ext' rfl (funext h))

end FactorizationHomology.Bridge

end
