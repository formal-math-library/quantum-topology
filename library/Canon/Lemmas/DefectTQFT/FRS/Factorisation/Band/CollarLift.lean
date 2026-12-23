/-
The lines of a collar carried by an identification of open parts of two surfaces.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.Collar
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapQuotient.Changes
import Canon.Lemmas.Manifold.ImplantFamily
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.LocalDiffeomorphAt

/-!
# Lifts of collars

An injective local diffeomorphism of an open part of a surface carries the lines of a collar which
stay in the part to the other surface.  Read over the bottom of any collar there they form a local
diffeomorphism, so that collars can be assembled from lines.

## Main definitions

* `DefectTQFT.FRS.BoundaryCollar.foot`: the foot of the line through a point.
* `DefectTQFT.FRS.BoundaryCollar.lift`: the carried lines, with their depths changed.

## Main results

* `DefectTQFT.FRS.BoundaryCollar.isLocalDiffeomorphAt_lift`: they form a local diffeomorphism.
-/

open Set Filter Function Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace DefectTQFT.FRS.BoundaryCollar

variable {X Y : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y]

variable (c : BoundaryCollar Y) [Nonempty c.base.carrier]

/-- The foot of the line through a point of the collar. -/
def foot (x : Y) : c.base.carrier := (invFun c.map x).2

theorem foot_map (p : EuclideanHalfSpace 1 × c.base.carrier) : c.foot (c.map p) = p.2 :=
  congrArg Prod.snd (leftInverse_invFun c.injective p)

theorem foot_point (t : ℝ) (m : c.base.carrier) : c.foot (c.point t m) = m :=
  c.foot_map _

theorem point_zero_foot {x : Y} (hx : x ∈ (𝓡∂ 2).boundary Y) :
    c.point 0 (c.foot x) = x := by
  obtain ⟨m, rfl⟩ := c.mem_boundary_iff.1 hx
  rw [c.foot_point]

theorem contMDiffAt_foot (p : EuclideanHalfSpace 1 × c.base.carrier) :
    ContMDiffAt (𝓡∂ 2) (𝓡 1) ∞ c.foot (c.map p) := by
  have hp := c.isLocalDiffeomorph p
  refine (contMDiff_snd.contMDiffAt.comp (c.map p)
    hp.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [hp.localInverse.open_source.mem_nhds hp.localInverse_mem_source] with y hy
  conv_lhs => rw [← hp.localInverse_right_inv hy, c.foot_map]
  rfl

omit [Nonempty c.base.carrier] in
theorem contMDiff_point_zero : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ (c.point 0) :=
  c.isLocalDiffeomorph.contMDiff.comp
    ((contMDiff_const (c := (halfLineMk 0 : EuclideanHalfSpace 1))).prodMk contMDiff_id)

variable [Nonempty Y] (c₀ : BoundaryCollar X)

/-- The lines of `c` carried by `Ψ` from the part `Ω` and read over the bottom of `c₀`, with their
depths changed by `σ`. -/
def lift (σ : ℝ → ℝ) (Ψ : Y → X) (Ω : Set Y) (p : EuclideanHalfSpace 1 × c₀.base.carrier) : X :=
  Ψ (c.map (halfLineMap σ p.1, c.foot (invFunOn Ψ Ω (c₀.point 0 p.2))))

/-- **Carried lines form a local diffeomorphism** where they stay in the part. -/
theorem isLocalDiffeomorphAt_lift {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (hσd : ∀ t, 0 < deriv σ t)
    (hσ0 : σ 0 = 0) {Ψ : Y → X} {Ω : Set Y} (hΩ : IsOpen Ω)
    (hΨ : ∀ z ∈ Ω, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ Ψ z) (hinj : InjOn Ψ Ω)
    {p : EuclideanHalfSpace 1 × c₀.base.carrier} (hm : c₀.point 0 p.2 ∈ Ψ '' Ω)
    (hp : c.map (halfLineMap σ p.1, c.foot (invFunOn Ψ Ω (c₀.point 0 p.2))) ∈ Ω) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ (c.lift c₀ σ Ψ Ω) p := by
  have : Nonempty c₀.base.carrier := ⟨p.2⟩
  have hopen : IsOpen (Ψ '' Ω) := isOpen_image_of_forall_isLocalDiffeomorphAt hΩ hΨ
  have hbd : ∀ z ∈ Ω, (z ∈ (𝓡∂ 2).boundary Y ↔ Ψ z ∈ (𝓡∂ 2).boundary X) := fun z hz =>
    IsLocalDiffeomorphAt.isBoundaryPoint_iff (by simp) (hΨ z hz)
  -- the bottoms correspond smoothly both ways
  have hbottom : IsLocalDiffeomorphAt (𝓡 1) (𝓡 1) ∞
      (fun m => c.foot (invFunOn Ψ Ω (c₀.point 0 m))) p.2 := by
    refine isLocalDiffeomorphAt_of_inverseOn (g := fun n => c₀.foot (Ψ (c.point 0 n)))
      (U := c₀.point 0 ⁻¹' (Ψ '' Ω)) (V := c.point 0 ⁻¹' Ω)
      (hopen.preimage c₀.contMDiff_point_zero.continuous)
      (hΩ.preimage c.contMDiff_point_zero.continuous) (fun m hmU => ?_) (fun n hn => ?_) hm
    · set z := invFunOn Ψ Ω (c₀.point 0 m) with hz
      have hzΩ : z ∈ Ω := invFunOn_mem hmU
      have hze : Ψ z = c₀.point 0 m := invFunOn_eq hmU
      have hzb : z ∈ (𝓡∂ 2).boundary Y :=
        (hbd z hzΩ).2 (hze.symm ▸ c₀.mem_boundary_iff.2 ⟨m, rfl⟩)
      have hfoot : c.point 0 (c.foot z) = z := c.point_zero_foot hzb
      refine ⟨show c.point 0 (c.foot z) ∈ Ω by rwa [hfoot],
        show c₀.foot (Ψ (c.point 0 (c.foot z))) = m by rw [hfoot, hze, c₀.foot_point],
        ContMDiffAt.comp (I' := 𝓡∂ 2) m (g := c.foot) (f := invFunOn Ψ Ω ∘ c₀.point 0) ?_ ?_⟩
      · show ContMDiffAt (𝓡∂ 2) (𝓡 1) ∞ c.foot z
        rw [← hfoot]
        exact c.contMDiffAt_foot _
      · refine ContMDiffAt.comp (I' := 𝓡∂ 2) m ?_ c₀.contMDiff_point_zero.contMDiffAt
        rw [← hze]
        exact (isLocalDiffeomorphAt_invFunOn hΩ hinj hzΩ (hΨ z hzΩ)).contMDiffAt
    · have hb : Ψ (c.point 0 n) ∈ (𝓡∂ 2).boundary X :=
        (hbd _ hn).1 (c.mem_boundary_iff.2 ⟨n, rfl⟩)
      have hfoot : c₀.point 0 (c₀.foot (Ψ (c.point 0 n))) = Ψ (c.point 0 n) :=
        c₀.point_zero_foot hb
      refine ⟨⟨_, hn, hfoot.symm⟩, ?_,
        ContMDiffAt.comp (I' := 𝓡∂ 2) n (g := c₀.foot) (f := Ψ ∘ c.point 0) ?_ ?_⟩
      · show c.foot (invFunOn Ψ Ω (c₀.point 0 (c₀.foot (Ψ (c.point 0 n))))) = n
        rw [hfoot, hinj.leftInvOn_invFunOn hn, c.foot_point]
      · show ContMDiffAt (𝓡∂ 2) (𝓡 1) ∞ c₀.foot (Ψ (c.point 0 n))
        rw [← hfoot]
        exact c₀.contMDiffAt_foot _
      · exact (hΨ _ hn).contMDiffAt.comp n c.contMDiff_point_zero.contMDiffAt
  exact IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _
    (((isLocalDiffeomorph_halfLineMap_of_deriv_pos hσ hσd hσ0) p.1).prodMap hbottom)
    (c.isLocalDiffeomorph _)) (hΨ _ hp)

end DefectTQFT.FRS.BoundaryCollar

end
