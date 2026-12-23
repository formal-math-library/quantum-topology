import Canon.CobordismProgram.Submanifolds.Proofs.Family
import Canon.Lemmas.CobordismProgram.Theta.InfiniteGrassmannian
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The kind of values of a tangential structure

A `θ`-structure at a tangent space `W` is a point `x` of `X` with a linear isomorphism of the plane
`θ x` with `W`.  It is stored as the images `b m` of the projections of the unit vectors of `ℝ^∞`
onto `θ x`, so that linear maps act on it from the left and continuously.

## Main definitions

* `CobordismProgram.Submanifolds.thetaKind θ E`: this kind of values.
* `CobordismProgram.Submanifolds.leftInverseOn G P`: for a linear map `G` injective on the range
  of the projection `P` and zero on its kernel, the continuous left inverse on that range.

## Main results

* `CobordismProgram.Submanifolds.isThetaValue_comp`: linear maps between different spaces, as
  in stabilisation.
-/

open Set Topology

noncomputable section

namespace CobordismProgram.Submanifolds

open Theta

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d))
variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E']

/-- The linear map `ℝ^∞ → E` with given values on the unit vectors. -/
def columnsMap (b : ℕ → E) : (ℕ →₀ ℝ) →ₗ[ℝ] E :=
  Finsupp.linearCombination ℝ b

/-- A `θ`-structure at the tangent space `W`: the linear map with columns `b` kills the orthogonal
of the plane of `x` and maps that plane isomorphically onto `W`. -/
def IsThetaValue (W : Submodule ℝ E) (y : X × (ℕ → E)) : Prop :=
  (∀ m, columnsMap y.2 (projColumn (θ y.1) m) = y.2 m) ∧
    (θ y.1).1.map (columnsMap y.2) = W ∧ ∀ w ∈ (θ y.1).1, columnsMap y.2 w = 0 → w = 0

variable {θ}

/-- The columns of a value lie in its tangent space. -/
theorem IsThetaValue.mem {W : Submodule ℝ E} {y : X × (ℕ → E)} (h : IsThetaValue θ W y) (m : ℕ) :
    y.2 m ∈ W := by
  rw [← h.1 m, ← h.2.1]
  exact Submodule.mem_map_of_mem (projColumn_spec _ m).1

/-- The tangent space of a value has dimension `d`. -/
theorem IsThetaValue.finrank_eq {W : Submodule ℝ E} {y : X × (ℕ → E)} (h : IsThetaValue θ W y) :
    Module.finrank ℝ W = d := by
  have hfin := Theta.finiteDimensional (θ y.1)
  let g : (θ y.1).1 →ₗ[ℝ] E := (columnsMap y.2).domRestrict (θ y.1).1
  have hg : Function.Injective g := fun w w' hw => by
    refine Subtype.ext (sub_eq_zero.1 (h.2.2 _ ((θ y.1).1.sub_mem w.2 w'.2) ?_))
    rw [map_sub]
    exact sub_eq_zero.2 hw
  rw [← h.2.1, ← LinearMap.range_domRestrict]
  exact (LinearMap.finrank_range_of_inj hg).trans (Theta.finrank_eq (θ y.1))

/-- A linear map injective on the tangent space carries a value to one at the image space. -/
theorem isThetaValue_comp {W : Submodule ℝ E} {y : X × (ℕ → E)} (h : IsThetaValue θ W y)
    {L : E →L[ℝ] E'} (hL : InjOn L W) :
    IsThetaValue θ (W.map L.toLinearMap) (y.1, fun m => L (y.2 m)) := by
  have hcomp : columnsMap (fun m => L (y.2 m)) = L.toLinearMap.comp (columnsMap y.2) :=
    Finsupp.lhom_ext fun m c => by simp [columnsMap]
  refine ⟨fun m => ?_, ?_, fun w hw h0 => h.2.2 w hw ?_⟩
  · change columnsMap (fun m => L (y.2 m)) _ = L (y.2 m)
    rw [hcomp, LinearMap.comp_apply, h.1 m]
    rfl
  · change (θ y.1).1.map (columnsMap fun m => L (y.2 m)) = _
    rw [hcomp, Submodule.map_comp, h.2.1]
  · change columnsMap (fun m => L (y.2 m)) w = 0 at h0
    rw [hcomp, LinearMap.comp_apply] at h0
    exact hL (h.2.1 ▸ Submodule.mem_map_of_mem hw) W.zero_mem (h0.trans (map_zero L).symm)

variable (θ E)

/-- The kind of the values of `θ`-structures on submanifolds of `E`. -/
def thetaKind : FieldKind E where
  Value := X × (ℕ → E)
  topology := instTopologicalSpaceProd
  IsAdmissible W y := IsThetaValue θ W y
  map L y := (y.1, fun m => L (y.2 m))
  map_id _ := rfl
  map_comp _ _ _ := rfl
  map_congr h hLL' := Prod.ext rfl (funext fun m => hLL' (h.mem m))
  isAdmissible_map h hL := isThetaValue_comp h hL
  continuous_map := (continuous_fst.comp continuous_snd).prodMk (continuous_pi fun m =>
    isBoundedBilinearMap_apply.continuous.comp (continuous_fst.prodMk
      ((continuous_apply m).comp (continuous_snd.comp continuous_snd))))

/-! ### Left inverses of bundle maps -/

variable {θ E}
variable {V V' : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']

open ContinuousLinearMap

/-- For `G` injective on the range of the projection `P` and zero on its kernel, a left inverse
of `G` on that range: `(G* G + 1 - P)⁻¹ G*`. -/
def leftInverseOn (G : V →L[ℝ] V') (P : V →L[ℝ] V) : V' →L[ℝ] V :=
  Ring.inverse ((adjoint G).comp G + (1 - P)) ∘L adjoint G

variable {G : V →L[ℝ] V'} {P : V →L[ℝ] V}

/-- The operator `G* G + 1 - P` is invertible. -/
theorem isUnit_adjoint_comp_add (hP : IsStarProjection P)
    (hinj : ∀ u, G u = 0 → P u = 0) : IsUnit ((adjoint G).comp G + (1 - P)) := by
  have hker : ∀ u, ((adjoint G).comp G + (1 - P)) u = 0 → u = 0 := fun u hu => by
    have hsub : inner ℝ ((1 - P) u) u = inner ℝ ((1 - P) u) ((1 - P) u) := by
      have hs : IsStarProjection (1 - P) := hP.one_sub
      conv_rhs => rw [← ContinuousLinearMap.adjoint_inner_left (1 - P)]
      congr 1
      rw [← ContinuousLinearMap.star_eq_adjoint, hs.isSelfAdjoint.star_eq]
      exact (congrArg (fun T : V →L[ℝ] V => T u) hs.isIdempotentElem.eq).symm
    have h0 : inner ℝ (G u) (G u) + inner ℝ ((1 - P) u) ((1 - P) u) = 0 := by
      rw [← hsub, ← ContinuousLinearMap.adjoint_inner_left G, ← inner_add_left]
      change inner ℝ (((adjoint G).comp G + (1 - P)) u) u = 0
      rw [hu, inner_zero_left]
    have h1 := real_inner_self_nonneg (x := G u)
    have h2 := real_inner_self_nonneg (x := (1 - P) u)
    have hGu : G u = 0 := inner_self_eq_zero (𝕜 := ℝ).1 (by linarith)
    have hPu : (1 - P) u = 0 := inner_self_eq_zero (𝕜 := ℝ).1 (by linarith)
    have := hinj u hGu
    change u - P u = 0 at hPu
    rwa [this, sub_zero] at hPu
  have hbij : Function.Injective ⇑((adjoint G).comp G + (1 - P) : V →L[ℝ] V) :=
    (injective_iff_map_eq_zero _).2 hker
  exact ContinuousLinearMap.isUnit_iff_bijective.2 ⟨hbij, (LinearMap.injective_iff_surjective
    (f := (((adjoint G).comp G + (1 - P) : V →L[ℝ] V) : V →ₗ[ℝ] V))).1 hbij⟩

/-- The left inverse undoes `G`, up to the projection. -/
theorem leftInverseOn_apply (hP : IsStarProjection P) (hGP : G ∘L P = G)
    (hinj : ∀ u, G u = 0 → P u = 0) (u : V) : leftInverseOn G P (G u) = P u := by
  have hu : ((adjoint G).comp G + (1 - P)) (P u) = adjoint G (G u) := by
    change adjoint G (G (P u)) + (P u - P (P u)) = _
    rw [show P (P u) = P u from congrArg (fun T : V →L[ℝ] V => T u) hP.isIdempotentElem.eq,
      sub_self, add_zero]
    exact congrArg (fun T : V →L[ℝ] V' => adjoint G (T u)) hGP
  change Ring.inverse ((adjoint G).comp G + (1 - P)) (adjoint G (G u)) = _
  rw [← hu]
  exact congrArg (fun T : V →L[ℝ] V => T (P u))
    (Ring.inverse_mul_cancel _ (isUnit_adjoint_comp_add hP hinj))

/-- The left inverse is continuous where it is defined. -/
theorem continuousOn_leftInverseOn :
    ContinuousOn (fun q : (V →L[ℝ] V') × (V →L[ℝ] V) => leftInverseOn q.1 q.2)
      {q | IsStarProjection q.2 ∧ q.1 ∘L q.2 = q.1 ∧ ∀ u, q.1 u = 0 → q.2 u = 0} := by
  have hadj : Continuous fun q : (V →L[ℝ] V') × (V →L[ℝ] V) => adjoint q.1 :=
    (LinearIsometryEquiv.continuous adjoint).comp continuous_fst
  intro q hq
  refine ContinuousWithinAt.clm_comp ?_ hadj.continuousWithinAt
  obtain ⟨T, hT⟩ := isUnit_adjoint_comp_add hq.1 hq.2.2
  refine ContinuousAt.continuousWithinAt (ContinuousAt.comp
    (g := Ring.inverse) (hT ▸ NormedRing.inverse_continuousAt T) ?_)
  exact ((hadj.clm_comp continuous_fst).add (continuous_const.sub continuous_snd)).continuousAt

end CobordismProgram.Submanifolds
