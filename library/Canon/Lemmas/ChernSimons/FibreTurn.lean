/-
Families of classifying maps that turn the fibres along the parameter.
-/
import Canon.ChernSimons.Classical.Prequantum
import Canon.Lemmas.Gauge.CurvatureEquivariant

/-!
# Turning a classifying map along the fibres

If a central curve `g` of the group starts at `1`, the maps `q ↦ F q · g t` are classifying maps
of the connection of `F` for every `t`, and the map `(t, q) ↦ F q · g t` has the component `g'`
along the parameter.  So it classifies the constant path only slice by slice: it is a classifying
family of it only if `g' (0) = 0`.

## Main results

* `PrincipalBundle.fibreTurn_mem_connectionMaps`: the slices are classifying maps.
* `ChernSimons.SurfaceBundle.IsClassifyingFamily.mfderiv_turn_eq_zero`: the velocity of a turn
  in a classifying family is zero.
-/

open Bundle MulOpposite Manifold
open scoped Manifold ContDiff

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]

/-- The adjoint action of a central element is the identity. -/
theorem LieGroup.adjoint_apply_of_mem_center {g : G} (hg : g ∈ Subgroup.center G)
    (v : GroupLieAlgebra I G) : LieGroup.adjoint I G g v = v := by
  unfold LieGroup.adjoint
  rw [show (fun x : G => g * x * g⁻¹) = id from funext fun x => by
    rw [← Subgroup.mem_center_iff.1 hg x, mul_inv_cancel_right, id_eq], mfderiv_id]
  rfl

namespace PrincipalBundle

variable {EM HM EP HP EQ HQ : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} {M : Type} [TopologicalSpace M]
  [ChartedSpace HM M] [IsManifold IM ∞ M] [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} G M}
  [ChartedSpace HP P.E] [IsManifold IP ∞ P.E] [NormedAddCommGroup EQ] [NormedSpace ℝ EQ]
  [TopologicalSpace HQ] {IQ : ModelWithCorners ℝ EQ HQ} {N : Type} [TopologicalSpace N]
  {Q : PrincipalBundle.{0} G N} [ChartedSpace HQ Q.E]

/-- A classifying map followed by the action of a central element is a classifying map. -/
theorem fibreTurn_mem_connectionMaps {hP : P.IsSmooth IM I IP}
    {Θ : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G} (hΘ : P.IsConnection I IP hP Θ)
    {A : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G} {F : Q.E → P.E}
    (hF : F ∈ connectionMaps Θ A) {c : G} (hc : c ∈ Subgroup.center G) :
    (fun q => op c • F q) ∈ connectionMaps Θ A := by
  have hr : ContMDiff IP IP ∞ fun p : P.E => op c • p :=
    hP.contMDiff_smul.comp (contMDiff_id.prodMk contMDiff_const)
  refine ⟨hr.comp hF.1, fun g q => ?_, fun q => ContinuousLinearMap.ext fun v => ?_⟩
  · show op c • F (op g • q) = op g • op c • F q
    rw [hF.2.1 g q, smul_smul, smul_smul, ← op_mul, ← op_mul, Subgroup.mem_center_iff.1 hc g]
  · have h := mfderiv_comp_apply q (g := fun p : P.E => op c • p) (f := F)
      (hr.mdifferentiableAt (by simp)) (hF.1.mdifferentiableAt (by simp)) v
    show Θ (op c • F q) (mfderiv IQ IP ((fun p : P.E => op c • p) ∘ F) q v) = A q v
    rw [h, hΘ.equivariant, LieGroup.adjoint_apply_of_mem_center (inv_mem hc)]
    exact DFunLike.congr_fun (hF.2.2 q) v

end PrincipalBundle

namespace ChernSimons

variable [FiniteDimensional ℝ E] [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : UniversalData I G ξ lam}
  {P : SurfaceBundle I G}

/-- A classifying family of the constant path at `A` that turns a classifying map by a curve of
the group through `1` has velocity zero there: its pullback has no component along the
parameter. -/
theorem SurfaceBundle.IsClassifyingFamily.mfderiv_turn_eq_zero {A : P.Connection}
    {F : P.bundle.E → D.bundle.E} {g : ℝ → G} (hg : MDifferentiableAt 𝓘(ℝ, ℝ) I g 0)
    (h0 : g 0 = 1)
    (hK : P.IsClassifyingFamily D (fun _ => A) fun z => op (g z.1) • F z.2) (q : P.bundle.E) :
    (mfderiv 𝓘(ℝ, ℝ) I g 0 (1 : ℝ) : E) = 0 := by
  set K : ℝ × P.bundle.E → D.bundle.E := fun z => op (g z.1) • F z.2 with hKdef
  have hi : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod P.IQ) (fun t : ℝ => (t, q)) 0 :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have hs : MDifferentiableAt I D.IP (fun a : G => op a • F q) 1 :=
    (D.isSmooth.contMDiff_smul.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt
      (by simp)
  have h1 := mfderiv_comp_apply (0 : ℝ) (g := K) (f := fun t : ℝ => (t, q))
    (hK.1.mdifferentiableAt (by simp)) hi (1 : ℝ)
  have h2 := mfderiv_comp_apply_of_eq (g := fun a : G => op a • F q) (f := g) (0 : ℝ) hs hg h0
    (1 : ℝ)
  have hP := DFunLike.congr_fun (hK.2.2 ((0 : ℝ), q))
    (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod P.IQ) (fun t : ℝ => (t, q)) 0 (1 : ℝ))
  have hsnd := mfderiv_comp_apply (0 : ℝ) (g := (Prod.snd : ℝ × P.bundle.E → P.bundle.E))
    (f := fun t : ℝ => (t, q)) mdifferentiableAt_snd hi (1 : ℝ)
  rw [show (Prod.snd : ℝ × P.bundle.E → P.bundle.E) ∘ (fun t : ℝ => (t, q)) = fun _ => q from rfl,
    mfderiv_const] at hsnd
  have hv : D.connection (F q) (mfderiv I D.IP (fun a : G => op a • F q) 1
      (mfderiv 𝓘(ℝ, ℝ) I g 0 (1 : ℝ))) = 0 := by
    have e : K ((0 : ℝ), q) = F q := by simp [hKdef, h0]
    have hp : D.connection (K ((0 : ℝ), q)) (mfderiv 𝓘(ℝ, ℝ) D.IP
        (K ∘ fun t : ℝ => (t, q)) 0 (1 : ℝ)) = 0 := by
      rw [h1]
      refine hP.trans ?_
      exact (congrArg (A.1 q) hsnd.symm).trans (map_zero _)
    rw [show ((fun a : G => op a • F q) ∘ g) = K ∘ fun t : ℝ => (t, q) from rfl] at h2
    rw [h2] at hp
    convert hp using 2
    rw [e]
  exact (D.isConnection.vertical _ _).symm.trans hv

end ChernSimons
