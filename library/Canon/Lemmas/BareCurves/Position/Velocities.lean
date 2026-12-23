/-
Velocities of families of maps in charts.
-/
import Canon.Lemmas.BareCurves.Position.Fields

/-!
# Velocities of families of maps in charts

A family of maps of a surface that moves freely at given points does so in charts: when the
parameter and the points move, their values and their derivatives in given directions take all
velocities.  The derivatives do so up to derivatives in other directions, since the surface moves,
too.

## Main definition

* `BareCurves.HasJetVelocity`: the velocities of a value and of a derivative.

## Main results

* `BareCurves.exists_fderiv_familyInChart_eq`: the velocity of a family that moves with a field.
* `BareCurves.IsMapFamily.exists_hasJetVelocity`: **maps that move freely** have all velocities.
-/

open Manifold Manifold.BoundaryChartChange Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- The derivative of a directional derivative. -/
theorem fderiv_fderiv_apply {V A B : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {F : V × A → B} {z₀ : V} {a₀ : A} (hF : ContDiffAt ℝ ∞ F (z₀, a₀)) {α : A → A}
    (hα : DifferentiableAt ℝ α a₀) (v : V) (k : A) :
    fderiv ℝ (fun a => fderiv ℝ F (z₀, a) (v, α a)) a₀ k =
      fderiv ℝ (fun x => fderiv ℝ F x (0, k)) (z₀, a₀) (v, α a₀) +
        fderiv ℝ F (z₀, a₀) (0, fderiv ℝ α a₀ k) := by
  have h1 := ((hF.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := by norm_cast
  have h3 := hF.isSymmSndFDerivAt (by simpa [minSmoothness_of_isRCLikeNormedField] using h2)
  have h4 := (h1.comp a₀ (hasFDerivAt_prodMk_right z₀ a₀)).clm_apply
    ((hasFDerivAt_const v a₀).prodMk hα.hasFDerivAt)
  have h5 := h1.clm_apply (hasFDerivAt_const ((0 : V), k) (z₀, a₀))
  have h6 : fderiv ℝ (fun a => fderiv ℝ F (z₀, a) (v, α a)) a₀ = _ := h4.fderiv
  rw [h6, h5.fderiv]
  simp [h3.eq (0, k), add_comm]

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] {V B : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup B] [NormedSpace ℝ B] {c : X → B} {w : V → S → X} {U : Set V} {z₀ : V} {p : S}

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The derivative of a field along a map in the coordinates `c`. -/
theorem exists_mfderiv_coordinatesDeriv [IsManifold 𝓘(ℝ, E) ∞ X] {u : S → X}
    (hu : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E) ∞ u p)
    (hc : ∀ᶠ x in 𝓝 (u p), ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, B) ∞ c x) (k : EuclideanSpace ℝ (Fin 2)) :
    ∃ Φ : E → B, ∀ ξ : S → E, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨u q, ξ q⟩ : TangentBundle 𝓘(ℝ, E) X)) p →
        MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, B) (fun q => coordinatesDeriv c (u q) (ξ q)) p ∧
          (mfderiv (𝓡∂ 2) 𝓘(ℝ, B) (fun q => coordinatesDeriv c (u q) (ξ q)) p k : B) =
            coordinatesDeriv c (u p) (alongDeriv u ξ p k) + Φ (ξ p) := by
  set ψ := extChartAt 𝓘(ℝ, E) (u p)
  have hx := mem_extChartAt_source (I := 𝓘(ℝ, E)) (u p)
  let G (y : E) : B := c (ψ.symm y)
  have hG : ContDiffAt ℝ ∞ G (ψ (u p)) :=
    (ContMDiffAt.comp_of_eq hc.self_of_nhds ((contMDiffOn_extChartAt_symm (u p)).contMDiffAt
      (extChartAt_target_mem_nhds (u p))) (extChartAt_to_inv (u p))).contDiffAt
  have h1 : ∀ᶠ q in 𝓝 p, ∀ e : E, coordinatesDeriv c (u q) e =
      fderiv ℝ G (ψ (u q)) (tangentCoordChange 𝓘(ℝ, E) (u q) (u p) (u q) e) := by
    have h2 : ∀ᶠ x in 𝓝 (u p), ContDiffAt ℝ 1 G (ψ x) :=
      (continuousAt_extChartAt (I := 𝓘(ℝ, E)) (u p)).eventually
        ((hG.of_le (by simp)).eventually (by simp))
    filter_upwards [hu.continuousAt.eventually h2, hu.continuousAt.eventually
      (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (u p))] with q h2 h3 e
    have h4 : c =ᶠ[𝓝 (u q)] G ∘ ψ := by
      filter_upwards [(isOpen_extChartAt_source (u p)).mem_nhds h3] with x hx
      exact congrArg c (ψ.left_inv hx).symm
    have h5 := h3
    rw [extChartAt_source] at h5
    have h6 := (((h2.differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt.comp (u q)
      (mdifferentiableAt_extChartAt h5).hasMFDerivAt).congr_of_eventuallyEq h4).mfderiv
    rw [Manifold.mfderiv_extChartAt_eq_tangentCoordChange h5] at h6
    exact congrArg (fun L : E →L[ℝ] B => L e) h6
  have h2 : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, E →L[ℝ] B) (fun q => fderiv ℝ G (ψ (u q))) p :=
    ((hG.fderiv_right (m := ∞) (by simp)).contMDiffAt.comp p
      (contMDiffAt_extChartAt.comp p hu)).mdifferentiableAt (by simp)
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] E →L[ℝ] B :=
    mfderiv (𝓡∂ 2) 𝓘(ℝ, E →L[ℝ] B) (fun q => fderiv ℝ G (ψ (u q))) p
  refine ⟨D k, fun ξ hξ => ?_⟩
  have h3 := (hasMFDerivAt_clm_apply h2.hasMFDerivAt
    ((contMDiffAt_field_iff.1 hξ).2.mdifferentiableAt (by simp)).hasMFDerivAt).congr_of_eventuallyEq
      (h1.mono fun q hq => hq (ξ q))
  refine ⟨h3.mdifferentiableAt, (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] B => L k)
    h3.mfderiv).trans (congrArg₂ (· + ·) ?_ (congrArg (D k) (tangentCoordChange_self hx)))⟩
  rw [h1.self_of_nhds, tangentCoordChange_self hx]
  rfl

section Velocity

variable [IsManifold 𝓘(ℝ, E) ∞ X] (hU : IsOpen U) (hz : z₀ ∈ U)
  (hw : ContMDiffOn (𝓘(ℝ, V).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun q : V × S => w q.1 q.2) (U ×ˢ univ))
  (hc : ∀ᶠ x in 𝓝 (w z₀ p), ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, B) ∞ c x)
  {η : S → EuclideanSpace ℝ (Fin 2)}
  (hη : ContMDiff (𝓡∂ 2) (𝓡∂ 2).tangent ∞ fun p => (⟨p, η p⟩ : TangentBundle (𝓡∂ 2) S))

include hη in
omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- Vector fields of the surface in coordinates. -/
theorem exists_pointField (hηb : ∀ p ∈ (𝓡∂ 2).boundary S, η p 0 = 0) (p : S) :
    ∃ α : directions p → directions p, ContDiffAt ℝ ∞ α (pointCoord p p) ∧
      ∀ᶠ a in 𝓝 (pointCoord p p), let q := pointOf p a
        tangentCoordChange (𝓡∂ 2) p q q (α a) = η q := by
  have h0 : pointOf p (pointCoord p p) = p := pointOf_pointCoord (mem_extChartAt_source p) id
  let b (q : S) : EuclideanSpace ℝ (Fin 2) := tangentCoordChange (𝓡∂ 2) q p q (η q)
  have hb : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ b p :=
    (Bundle.contMDiffAt_totalSpace.1 (hη p)).2
  refine ⟨fun a => (directions p).orthogonalProjectionOnto (b (pointOf p a)), ?_, ?_⟩
  · have h1 := ContMDiffAt.comp_of_eq hb (eventually_hasMFDerivAt_pointOf p).self_of_nhds.1 h0
    exact (directions p).orthogonalProjectionOnto.contDiff.contDiffAt.comp _ h1.contDiffAt
  · filter_upwards [eventually_coe_mem_target p] with a ha q
    have hq : q ∈ (extChartAt (𝓡∂ 2) p).source := (extChartAt (𝓡∂ 2) p).map_target ha
    have hq' : q ∈ (chartAt (EuclideanHalfSpace 2) p).source := extChartAt_source (I := 𝓡∂ 2) p ▸ hq
    have h1 : b q ∈ directions p := fun hp => by
      have h2 : extChartAt (𝓡∂ 2) p q = a := (extChartAt (𝓡∂ 2) p).right_inv ha
      have h3 : q ∈ (𝓡∂ 2).boundary S := (mem_boundary_iff_chart_eq_zero hq').2
        ((congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h2).trans (a.2 hp))
      exact tangentCoordChange_apply_zero_eq_zero (mem_chart_source _ q) hq' h3 (hηb q h3)
    have h2 : (directions p).orthogonalProjectionOnto (b q) = ⟨b q, h1⟩ :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (⟨_, h1⟩ : directions p)
    rw [h2, tangentCoordChange_comp ⟨⟨mem_extChartAt_source q, hq⟩, mem_extChartAt_source q⟩,
      tangentCoordChange_self (mem_extChartAt_source q)]

include hU hz hw hη

section

include hc

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The velocity of a family of maps in coordinates. -/
theorem contMDiffAt_coordinatesDeriv_velocity (v : V) :
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, B) ∞ (fun q => coordinatesDeriv c (w z₀ q)
      (familyVelocity E w z₀ v q + curveDeriv (w z₀) q (η q))) p := by
  let W (q : V × S) : X := w q.1 q.2
  have hW (q : S) : ContMDiffAt (𝓘(ℝ, V).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ W (z₀, q) :=
    hw.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hz, trivial⟩)
  let Φ (q : S) : TangentBundle (𝓘(ℝ, V).prod (𝓡∂ 2)) (V × S) :=
    (equivTangentBundleProd 𝓘(ℝ, V) V (𝓡∂ 2) S).symm (⟨z₀, v⟩, ⟨q, η q⟩)
  have hΦ : ContMDiff (𝓡∂ 2) (𝓘(ℝ, V).prod (𝓡∂ 2)).tangent ∞ Φ :=
    contMDiff_equivTangentBundleProd_symm.comp (contMDiff_const.prodMk hη)
  have h1 : ContMDiffAt (𝓘(ℝ, V).prod (𝓡∂ 2)) 𝓘(ℝ, B) ∞ (c ∘ W) (z₀, p) :=
    ContMDiffAt.comp (z₀, p) hc.self_of_nhds (hW p)
  refine ((contMDiffAt_mfderiv (v := Φ p) h1).comp p (hΦ p)).congr_of_eventuallyEq ?_
  have h2 : ContinuousAt (fun q => w z₀ q) p :=
    ContinuousAt.comp (g := W) (f := fun q => (z₀, q)) (hW p).continuousAt (by fun_prop)
  filter_upwards [h2.eventually hc] with q hq
  have h3 := mfderiv_comp (z₀, q) (hq.mdifferentiableAt (by simp))
    ((hW q).mdifferentiableAt (by simp))
  have h4 : MDifferentiableAt (𝓘(ℝ, V).prod (𝓡∂ 2)) 𝓘(ℝ, E) W (z₀, q) :=
    (hW q).mdifferentiableAt (by simp)
  exact ((congrArg (fun L : V × EuclideanSpace ℝ (Fin 2) →L[ℝ] B => L (v, η q)) h3).trans
    (congrArg (coordinatesDeriv (E := E) c (w z₀ q)) (mfderiv_prod_eq_add_apply h4))).symm

end

/-- The velocity of a family of maps is a smooth field. -/
theorem contMDiffAt_familyVelocity (v : V) : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E).tangent ∞
    (fun q => (⟨w z₀ q, familyVelocity E w z₀ v q + curveDeriv (E := E) (w z₀) q (η q)⟩ :
      TangentBundle 𝓘(ℝ, E) X)) p := by
  have h1 : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E) ∞ (w z₀) p :=
    (hw.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hz, trivial⟩)).comp p
      (contMDiffAt_const.prodMk contMDiffAt_id)
  have h2 := (isOpen_extChartAt_source (I := 𝓘(ℝ, E)) (w z₀ p)).eventually_mem
    (mem_extChartAt_source _)
  refine contMDiffAt_field_iff.2 ⟨h1, (contMDiffAt_coordinatesDeriv_velocity (p := p)
    (c := extChartAt 𝓘(ℝ, E) (w z₀ p)) hU hz hw (h2.mono fun x hx => ?_) hη
      v).congr_of_eventuallyEq ?_⟩
  · exact contMDiffAt_extChartAt' (extChartAt_source (I := 𝓘(ℝ, E)) (w z₀ p) ▸ hx)
  · filter_upwards [h1.continuousAt.eventually h2] with q hq
    rw [extChartAt_source] at hq
    exact (congrArg (fun L : E →L[ℝ] E => L _)
      (Manifold.mfderiv_extChartAt_eq_tangentCoordChange hq)).symm

include hc

/-- **Velocities in charts.** A family of maps that moves with the jet of a field `ξ` at the point
`p`, up to a tangent vector field of the surface, does so in charts. -/
theorem exists_fderiv_familyInChart_eq (hηb : ∀ p ∈ (𝓡∂ 2).boundary S, η p 0 = 0) {v : V}
    {ξ : S → E} (hξ : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨w z₀ q, ξ q⟩ : TangentBundle 𝓘(ℝ, E) X)) p) {k : directions p}
    (h0 : familyVelocity E w z₀ v p + curveDeriv (w z₀) p (η p) = ξ p)
    (h1 : alongDeriv (w z₀) (fun q => familyVelocity E w z₀ v q + curveDeriv (w z₀) q (η q)) p k =
      alongDeriv (w z₀) ξ p k) :
    ∃ α β : directions p,
      fderiv ℝ (familyInChart c w p) (z₀, pointCoord p p) (v, α) =
        coordinatesDeriv c (w z₀ p) (ξ p) ∧
      fderiv ℝ (fun x => fderiv ℝ (familyInChart c w p) x (0, k)) (z₀, pointCoord p p) (v, α) +
        fderiv ℝ (familyInChart c w p) (z₀, pointCoord p p) (0, β) =
          mfderiv (𝓡∂ 2) 𝓘(ℝ, B) (fun q => coordinatesDeriv c (w z₀ q) (ξ q)) p
            (k : EuclideanSpace ℝ (Fin 2)) := by
  have h2 : pointOf p (pointCoord p p) = p := pointOf_pointCoord (mem_extChartAt_source p) id
  obtain ⟨α, hα, hαη⟩ := exists_pointField hη hηb p
  have h3 := eventually_familyInChart hU hz hw hc
  have h4 : ContinuousAt (fun a : directions p => (z₀, a)) (pointCoord p p) := by fun_prop
  let g (q : S) : B := coordinatesDeriv c (w z₀ q)
    (familyVelocity E w z₀ v q + curveDeriv (w z₀) q (η q))
  have h5 : (fun a => fderiv ℝ (familyInChart c w p) (z₀, a) (v, α a)) =ᶠ[𝓝 (pointCoord p p)]
      g ∘ pointOf p := by
    filter_upwards [h4.eventually h3, hαη] with a h5 h6
    rw [h5.2, h6]
    rfl
  refine ⟨α (pointCoord p p), fderiv ℝ α (pointCoord p p) k, ?_, ?_⟩
  · rw [← h0]
    exact h5.self_of_nhds.trans (congrArg g h2)
  · rw [← fderiv_fderiv_apply h3.self_of_nhds.1 (hα.differentiableAt (by simp)), h5.fderiv_eq]
    have h6 : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E) ∞ (w z₀) p := (contMDiffAt_field_iff.1 hξ).1
    obtain ⟨Φ, hΦ⟩ := exists_mfderiv_coordinatesDeriv h6 hc k
    obtain ⟨h7, h8⟩ := hΦ _ (contMDiffAt_familyVelocity hU hz hw hη v)
    have h9 : ∀ q, q = p → (mfderiv (𝓡∂ 2) 𝓘(ℝ, B) g q (tangentCoordChange (𝓡∂ 2) p q q k) : B) =
        mfderiv (𝓡∂ 2) 𝓘(ℝ, B) g p (k : EuclideanSpace ℝ (Fin 2)) := by
      rintro q rfl
      exact congrArg (fun x : EuclideanSpace ℝ (Fin 2) => (mfderiv (𝓡∂ 2) 𝓘(ℝ, B) g q x : B))
        (tangentCoordChange_self (mem_extChartAt_source q))
    have h10 := (h2.symm ▸ h7 : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, B) g _).hasMFDerivAt.comp _
      (eventually_hasMFDerivAt_pointOf p).self_of_nhds.2
    rw [← mfderiv_eq_fderiv]
    refine (congrArg (fun L : directions p →L[ℝ] B => L k) h10.mfderiv).trans
      ((h9 _ h2).trans (h8.trans ?_))
    rw [(hΦ ξ hξ).2, h0, h1]

end Velocity

/-- When the parameter `z` moves by `v` and the point `p` moves in the surface, the values of the
maps in the coordinates `c` move by `e₀`, and the derivatives in the direction `k` by `e₁`, up to
derivatives in other directions. -/
def HasJetVelocity (c : X → B) (w : V → S → X) (z v : V) (p : S) (k : directions p) (e₀ e₁ : B) :
    Prop :=
  let F := familyInChart c w p
  let x := (z, pointCoord p p)
  ∃ α β : directions p, fderiv ℝ F x (v, α) = e₀ ∧
    fderiv ℝ (fun x => fderiv ℝ F x (0, k)) x (v, α) + fderiv ℝ F x (0, β) = e₁

variable [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X} {J : V → EndoField E X}

/-- **Maps that move freely** have velocities with all jets in charts. -/
theorem IsMapFamily.exists_hasJetVelocity [T2Space S] {c : OpenPartialHomeomorph X E}
    (h : IsMapFamily J i U w) {z : V} (hz : z ∈ U)
    {Q : Set S} (hQ : Q.Finite) (hv : HasVelocities (E := E) i w z Q)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X) (hcQ : ∀ q ∈ Q, w z q ∈ c.source)
    (k : ∀ q, directions q) {p : S} (hp : p ∈ Q) (hk : k p ≠ 0) {T : Submodule ℝ E}
    (hT : ∀ᶠ q in 𝓝 p, q ∈ (𝓡∂ 2).boundary S →
      ∀ e ∈ T, ∃ m, i m = w z q ∧ ∃ a, chartField c e (w z q) = threefoldDeriv i m a) {e₀ e₁ : E}
    (h₀ : e₀ ∈ T) (h₁ : e₁ ∈ T) :
    ∃ v, HasJetVelocity c w z v p (k p) e₀ e₁ ∧
      ∀ q ∈ Q, q ≠ p → HasJetVelocity c w z v q (k q) 0 0 := by
  have hw : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (w z) := fun q =>
    (h.contMDiffOn.contMDiffAt ((h.isOpen.prod isOpen_univ).mem_nhds ⟨hz, trivial⟩)).comp q
      (contMDiffAt_const.prodMk contMDiffAt_id)
  obtain ⟨ξ, hξ, hξb, hξ0, h2, h3⟩ := exists_field_jet hw (h.mapsTo z hz) hc (hcQ p hp) hT h₀ h₁
    (fun h => hk (Subtype.ext h)) ((hQ.sdiff (t := {p})).isClosed.isOpen_compl.mem_nhds
      fun h => h.2 rfl)
  obtain ⟨v, η, hη, hηb, h4⟩ := hv ξ (fun q => k q) hξ fun q hq => ⟨(k q).2 hq, hξb q hq⟩
  have h5 (q : S) (hq : q ∈ Q) := exists_fderiv_familyInChart_eq (p := q) h.isOpen hz h.contMDiffOn
    ((c.open_source.eventually_mem (hcQ q hq)).mono fun x => contMDiffAt_of_mem_maximalAtlas hc)
    hη hηb (hξ q) (h4 q hq).1 (h4 q hq).2
  refine ⟨v, ?_, fun q hq hqp => ?_⟩
  · rw [← h2, ← h3]
    exact h5 p hp
  · have h6 : ∀ᶠ r in 𝓝 q, ξ r = 0 := hξ0 q fun h => h ⟨hq, hqp⟩
    have h7 : (fun r => coordinatesDeriv c (w z r) (ξ r)) =ᶠ[𝓝 q] fun _ => 0 :=
      h6.mono fun r hr => (congrArg _ hr).trans (map_zero _)
    obtain ⟨α, β, h8, h9⟩ := h5 q hq
    exact ⟨α, β, h8.trans h7.self_of_nhds, h9.trans (congrArg
      (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => L (k q)) (h7.mfderiv_eq.trans mfderiv_const))⟩

end BareCurves
