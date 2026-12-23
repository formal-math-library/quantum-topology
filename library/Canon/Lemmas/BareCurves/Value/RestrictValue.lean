/-
Values of curves restrict to open parts of a symplectic manifold.
-/
import Canon.Lemmas.BareCurves.Nodes
import Canon.Lemmas.BareCurves.SmoothLimits
import Canon.Lemmas.BareCurves.Value.OpenValue

/-!
# Values of curves in open parts

A value of curves of a symplectic manifold is a function of curves that satisfies the relations at
the nodes. The curves in an open part of the manifold satisfy the same relations.

## Main definitions

* `BareCurves.IsOpenPart.pushBand`, `BareCurves.IsOpenPart.pushHole`: smoothings of nodes in an open
  part, as smoothings in the whole manifold.

## Main result

* `BareCurves.IsCurveValue.comp_push`: values restrict.
-/

open AlgebraicTopology Filter Function Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {X' : Type} [TopologicalSpace X']
  [ChartedSpace E' X'] [IsManifold 𝓘(ℝ, E') ∞ X'] {M' : Type} [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
  {o' : Orientation (𝓡 3) M'} {o : Orientation (𝓡 3) M} {i' : M' → X'} {i : M → X}
  {closes' : C(Circle, OrientedFrameBundle o') → Prop}
  {closes : C(Circle, OrientedFrameBundle o) → Prop} {φ : X' → X} {ψ : M' → M}

/-- Three vectors and the image of three-space are independent. -/
theorem linearIndependent_threefold_iff {a b v : E} {L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] E} :
    LinearIndependent ℝ ![a, b, L (EuclideanSpace.single 0 1), L (EuclideanSpace.single 1 1),
      L (EuclideanSpace.single 2 1), v] ↔
      ∀ (s t r : ℝ) (η : EuclideanSpace ℝ (Fin 3)), s • a + t • b + L η + r • v = 0 →
        s = 0 ∧ t = 0 ∧ r = 0 ∧ η = 0 := by
  have h1 (η : EuclideanSpace ℝ (Fin 3)) : L η = η 0 • L (EuclideanSpace.single 0 1) +
      η 1 • L (EuclideanSpace.single 1 1) + η 2 • L (EuclideanSpace.single 2 1) := by
    rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
    congr 1
    ext k
    fin_cases k <;> simp
  rw [Fintype.linearIndependent_iff]
  refine ⟨fun h s t r η h2 => ?_, fun h g h2 => ?_⟩
  · have h3 := h ![s, t, η 0, η 1, η 2, r] (by
      rw [← h2, h1 η]
      simp [Fin.sum_univ_six, add_assoc])
    refine ⟨h3 0, h3 1, h3 5, ?_⟩
    ext k
    fin_cases k
    exacts [h3 2, h3 3, h3 4]
  · obtain ⟨h3, h4, h5, h6⟩ := h (g 0) (g 1) (g 5) !₂[g 2, g 3, g 4] (by
      rw [← h2, h1]
      simp [Fin.sum_univ_six, add_assoc])
    have h7 (k : Fin 3) := congrFun (congrArg WithLp.ofLp h6) k
    intro k
    fin_cases k
    exacts [h3, h4, h7 0, h7 1, h7 2, h5]

/-- Maps that preserve the orientation preserve the signs of frames. -/
theorem HasFrameSign.map {m : M'} {x y z : EuclideanSpace ℝ (Fin 3)} {c : ℤˣ}
    (h : HasFrameSign o' m x y z c) (hψ : o'.PreservesAt o ψ m) :
    HasFrameSign o (ψ m) (mfderiv (𝓡 3) (𝓡 3) ψ m x) (mfderiv (𝓡 3) (𝓡 3) ψ m y)
      (mfderiv (𝓡 3) (𝓡 3) ψ m z) c := by
  obtain ⟨b, hb, h⟩ := h
  obtain ⟨A, hA, hA'⟩ := hψ
  let B : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := A
  refine ⟨(b.map B).reindex (finCongr rfl), ?_, ?_⟩
  · rw [Module.Basis.orientation_reindex, Module.Basis.orientation_map, hb]
    exact hA'
  · have h1 : (![mfderiv (𝓡 3) (𝓡 3) ψ m x, mfderiv (𝓡 3) (𝓡 3) ψ m y,
        mfderiv (𝓡 3) (𝓡 3) ψ m z] : Fin 3 → EuclideanSpace ℝ (Fin 3)) = B ∘ ![x, y, z] := by
      ext k : 1
      fin_cases k
      exacts [(hA x).symm, (hA y).symm, (hA z).symm]
    rw [h1, Module.Basis.det_reindex, Module.Basis.det_map]
    convert h using 3
    ext k : 1
    simp

namespace IsOpenPart

section

variable {σ' : SymplecticForm 𝓘(ℝ, E') X'} {J' : EndoField E' X'} {σ : SymplecticForm 𝓘(ℝ, E) X}
  {J : EndoField E X} (h : IsOpenPart closes' σ' J' i' closes σ J i φ ψ)

include h

theorem mem_range_iff (x : X') : φ x ∈ range i ↔ x ∈ range i' := by
  refine ⟨fun ⟨m, hm⟩ => ?_, fun ⟨m, hm⟩ => ⟨ψ m, (h.comm m).symm.trans (congrArg φ hm)⟩⟩
  obtain ⟨m', h1, -⟩ := h.exists_eq x m hm.symm
  exact ⟨m', h1⟩

theorem isClean_push {u : BareMap (range i')} (hu : IsClean E' u) : IsClean E (h.push u) :=
  ⟨h.isLocalDiffeomorph.contMDiff.comp hu.1, h.injective.comp hu.2.1, fun p v w hvw =>
    hu.2.2.1 p ((h.isLocalDiffeomorph.isInvertible_mfderiv _).injective
      ((h.mfderiv_push hu.1 p v).symm.trans (hvw.trans (h.mfderiv_push hu.1 p w)))),
    fun p hp hp' => hu.2.2.2 p hp ((h.mem_range_iff _).1 hp')⟩

/-- The differential of a map to an open part. -/
theorem mfderiv_comp_apply {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] {K : ModelWithCorners ℝ F H} [TopologicalSpace N] [ChartedSpace H N]
    {f : N → X'} {p : N} (hf : MDifferentiableAt K 𝓘(ℝ, E') f p) (v : TangentSpace K p) :
    (show E from mfderiv K 𝓘(ℝ, E) (φ ∘ f) p v) =
      mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ (f p) (mfderiv K 𝓘(ℝ, E') f p v) :=
  DFunLike.congr_fun (mfderiv_comp p (h.isLocalDiffeomorph.mdifferentiable (by simp) _) hf) v

theorem isEdgeHolomorphic_comp {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] {f : S → X'} (hf : IsEdgeHolomorphic J' f) :
    IsEdgeHolomorphic J (φ ∘ f) := by
  refine ⟨h.isLocalDiffeomorph.contMDiff.comp hf.1, fun p hp => ?_⟩
  have h1 := hf.1.mdifferentiable (by simp) p
  refine (h.mfderiv_comp_apply h1 _).trans (Eq.trans ?_ (congrArg (fun v : E => J (φ (f p)) v)
    (h.mfderiv_comp_apply h1 _).symm))
  exact (congrArg (fun v : E' => (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ (f p) v : E)) (hf.2 p hp)).trans
    (h.structure_eq _ _)

theorem velocity_comp {c : ℝ → X'} {t : ℝ} (hc : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E') c t) :
    velocity E (φ ∘ c) t = mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ (c t) (velocity E' c t) :=
  h.mfderiv_comp_apply hc _

end

variable {σ' : ℝ → SymplecticForm 𝓘(ℝ, E') X'} {J' : ℝ → EndoField E' X'}
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J : ℝ → EndoField E X}

/-- Coordinates in an open part are coordinates in the whole manifold. -/
theorem isFlatChart_extend
    (h : ∀ t, IsOpenPart closes' (σ' t) (J' t) i' closes (σ t) (J t) i φ ψ)
    {χ : ℝ → X' → Fin 3 → ℂ} {U : Set (ℝ × X')} (hχ : IsFlatChart J' i' χ U) :
    IsFlatChart J i (fun t => extend φ (χ t) 0) (Prod.map id φ '' U) := by
  have h0 (t x) : extend φ (χ t) 0 (φ x) = χ t x := (h 0).injective.extend_apply _ _ _
  have h1 (t x) (hx : (t, x) ∈ U) : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, Fin 3 → ℂ) ∞
      (fun q : ℝ × X => extend φ (χ q.1) 0 q.2) (t, φ x) := by
    have h2 := (h 0).isLocalDiffeomorph x
    have h3 : h2.localInverse (φ x) = x := h2.localInverse_left_inv h2.localInverse_mem_target
    have h4 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E')) 𝓘(ℝ, Fin 3 → ℂ) ∞
        (fun q : ℝ × X' => χ q.1 q.2) (t, h2.localInverse (φ x)) :=
      hχ.contMDiffOn.contMDiffAt (hχ.isOpen.mem_nhds (h3.symm ▸ hx))
    refine (ContMDiffAt.comp (t, φ x) (f := fun q : ℝ × X => (q.1, h2.localInverse q.2)) h4
      (contMDiffAt_fst.prodMk (h2.localInverse_contMDiffAt.comp (t, φ x)
        contMDiffAt_snd))).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually h2.localInverse_eventuallyEq_right] with q hq
    exact (congrArg (extend φ (χ q.1) 0) hq).symm.trans (h0 _ _)
  have h2 (t x) (hx : (t, x) ∈ U) (v : TangentSpace 𝓘(ℝ, E') x) : (show Fin 3 → ℂ from
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (extend φ (χ t) 0) (φ x)
        (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x v)) =
      mfderiv 𝓘(ℝ, E') 𝓘(ℝ, Fin 3 → ℂ) (χ t) x v := by
    have h3 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (extend φ (χ t) 0) (φ x) :=
      ((h1 t x hx).comp (φ x) (f := fun y => (t, y)) (contMDiffAt_const.prodMk
        contMDiffAt_id)).mdifferentiableAt (by simp)
    have h4 := mfderiv_comp x h3 ((h 0).isLocalDiffeomorph.mdifferentiable (by simp) x)
    have h5 : extend φ (χ t) 0 ∘ φ = χ t := funext (h0 t)
    exact (DFunLike.congr_fun h4 v).symm.trans (congrArg (fun f : X' → Fin 3 → ℂ =>
      (show Fin 3 → ℂ from mfderiv 𝓘(ℝ, E') 𝓘(ℝ, Fin 3 → ℂ) f x v)) h5)
  have h3 (x : X') := ((h 0).isLocalDiffeomorph.isInvertible_mfderiv x).bijective.surjective
  refine ⟨(IsOpenMap.id.prodMap (h 0).isOpenEmbedding.isOpenMap) _ hχ.isOpen, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨⟨t, x⟩, hx, rfl⟩
    exact (h1 t x hx).contMDiffWithinAt
  · rintro _ _ ⟨⟨t, x⟩, hx, ⟨⟩⟩ _ ⟨⟨_, y⟩, hy, ⟨⟩⟩ hxy
    exact congrArg φ (hχ.injOn t hx hy ((h0 t x).symm.trans (hxy.trans (h0 t y))))
  · rintro _ ⟨⟨t, x⟩, hx, rfl⟩
    refine ((h 0).mem_range_iff x).trans ((hχ.mem_range_iff _ hx).trans ?_)
    simp only [Prod.map_fst, Prod.map_snd, id_eq, h0]
  · rintro _ ⟨⟨t, x⟩, hx, rfl⟩ v w hvw
    obtain ⟨v, rfl⟩ := h3 x v
    obtain ⟨w, rfl⟩ := h3 x w
    exact congrArg _ (hχ.injective_mfderiv _ hx ((h2 t x hx v).symm.trans
      (hvw.trans (h2 t x hx w))))
  · rintro _ ⟨⟨t, x⟩, hx, rfl⟩ v
    obtain ⟨v, rfl⟩ := h3 x v
    refine (congrArg (fun w : E => (show Fin 3 → ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ)
      (extend φ (χ t) 0) (φ x) w)) ((h t).structure_eq x v).symm).trans ((h2 t x hx _).trans
        ((hχ.mfderiv_structure _ hx v).trans (congrArg (Complex.I • ·) (h2 t x hx v).symm)))

/-- A band in an open part, as a band in the whole manifold. -/
def pushBand (h : ∀ t, IsOpenPart closes' (σ' t) (J' t) i' closes (σ t) (J t) i φ ψ) {t₀ : ℝ}
    {u : BareMap (range i')} (B : Band J' i' t₀ u) : Band J i t₀ ((h 0).push u) where
  time := B.time
  curve r := (h 0).push (B.curve r)
  chart t := extend φ (B.chart t) 0
  region := Prod.map id φ '' B.region
  radius := B.radius
  left := B.left
  right := B.right
  path r := φ ∘ B.path r
  map := B.map
  radius_pos := B.radius_pos
  time_zero := B.time_zero
  contDiffOn_time := B.contDiffOn_time
  isFlatChart := isFlatChart_extend (fun r => h (B.time r)) B.isFlatChart
  isEdgeDisc_left := B.isEdgeDisc_left
  isEdgeDisc_right := B.isEdgeDisc_right
  disjoint := B.disjoint
  path_zero := congrArg (φ ∘ ·) B.path_zero
  eventually_contMDiffAt_path x hx hx' := (B.eventually_contMDiffAt_path x hx hx').mono
    fun _ => (h 0).isLocalDiffeomorph.contMDiff.contMDiffAt.comp _
  path_left r hr a ha har := by
    obtain ⟨h1, h2⟩ := B.path_left r hr a ha har
    exact ⟨⟨_, h1, rfl⟩, ((h 0).injective.extend_apply _ _ _).trans h2⟩
  path_right r hr a ha har := by
    obtain ⟨h1, h2⟩ := B.path_right r hr a ha har
    exact ⟨⟨_, h1, rfl⟩, ((h 0).injective.extend_apply _ _ _).trans h2⟩
  isClean r hr := (h 0).isClean_push (B.isClean r hr)
  isEdgeHolomorphic r hr := (h (B.time r)).isEdgeHolomorphic_comp (B.isEdgeHolomorphic r hr)
  contMDiffOn_map := B.contMDiffOn_map
  preservesAt_map := B.preservesAt_map
  map_mem_boundary_iff := B.map_mem_boundary_iff
  curve_map r hr x hx := congrArg φ (B.curve_map r hr x hx)
  surjOn_map := B.surjOn_map
  map_eq_map_iff := B.map_eq_map_iff

/-- A hole in an open part, as a hole in the whole manifold. -/
def pushHole (h : ∀ t, IsOpenPart closes' (σ' t) (J' t) i' closes (σ t) (J t) i φ ψ) {t₀ : ℝ}
    {u : BareMap (range i')} (B : Hole J' i' t₀ u) : Hole J i t₀ ((h 0).push u) where
  time := B.time
  curve r := (h 0).push (B.curve r)
  chart t := extend φ (B.chart t) 0
  region := Prod.map id φ '' B.region
  radius := B.radius
  disc := B.disc
  path r := φ ∘ B.path r
  map := B.map
  radius_pos := B.radius_pos
  time_zero := B.time_zero
  contDiffOn_time := B.contDiffOn_time
  isFlatChart := isFlatChart_extend (fun r => h (B.time r)) B.isFlatChart
  isOpenEmbedding_disc := B.isOpenEmbedding_disc
  contMDiffOn_disc := B.contMDiffOn_disc
  disc_mem_interior := B.disc_mem_interior
  path_zero := congrArg (φ ∘ ·) B.path_zero
  eventually_contMDiffAt_path x hx := (B.eventually_contMDiffAt_path x hx).mono
    fun _ => (h 0).isLocalDiffeomorph.contMDiff.contMDiffAt.comp _
  path_disc r hr a ha har := by
    obtain ⟨h1, h2⟩ := B.path_disc r hr a ha har
    exact ⟨⟨_, h1, rfl⟩, ((h 0).injective.extend_apply _ _ _).trans h2⟩
  isClean r hr := (h 0).isClean_push (B.isClean r hr)
  isEdgeHolomorphic r hr := (h (B.time r)).isEdgeHolomorphic_comp (B.isEdgeHolomorphic r hr)
  contMDiffOn_map := B.contMDiffOn_map
  preservesAt_map := B.preservesAt_map
  map_mem_boundary_iff := B.map_mem_boundary_iff
  curve_map r hr x hx := congrArg φ (B.curve_map r hr x hx)
  bijOn_map := B.bijOn_map

/-- Motions in an open part are motions in the whole manifold. -/
theorem isEdgeMotion_push
    (h : ∀ t, IsOpenPart closes' (σ' t) (J' t) i' closes (σ t) (J t) i φ ψ) {t₀ : ℝ}
    {u : BareMap (range i')} {w : ℝ → u.carrier → X'} (hw : IsEdgeMotion J' t₀ u w) :
    IsEdgeMotion J t₀ ((h 0).push u) fun t => φ ∘ w t := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  have hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E') ∞ u.toFun :=
    h2 ▸ h1.comp (contMDiff_const.prodMk contMDiff_id)
  refine ⟨(h 0).isLocalDiffeomorph.contMDiff.comp h1, congrArg (φ ∘ ·) h2, fun p v v' hv => ?_,
    h4.mono fun t ⟨v, e, h5, h6, h7⟩ => ⟨(h 0).push v, e, (h t).isEdgeHolomorphic_comp h5, h6,
      congrArg (φ ∘ ·) h7⟩⟩
  exact h3 p (((h 0).isLocalDiffeomorph.isInvertible_mfderiv _).injective
    (((h 0).mfderiv_push hu p v).symm.trans (hv.trans ((h 0).mfderiv_push hu p v'))))

section

variable {σ' : SymplecticForm 𝓘(ℝ, E') X'} {J' : EndoField E' X'} {σ : SymplecticForm 𝓘(ℝ, E) X}
  {J : EndoField E X} (h : IsOpenPart closes' σ' J' i' closes σ J i φ ψ) {t₀ : ℝ}
  {u : BareMap (range i')} {w : ℝ → u.carrier → X'}
  (hw : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E') ∞ fun q : ℝ × u.carrier => w q.1 q.2)
  (hw0 : w t₀ = u.toFun)

include h hw hw0

/-- Velocities in an open part. -/
theorem velocity_push (p : u.carrier) : velocity E (fun t => φ (w t p)) t₀ =
    mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ (u.toFun p) (velocity E' (fun t => w t p) t₀) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E') (fun t => w t p) t₀ :=
    (hw.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp) t₀
  exact (h.velocity_comp h1).trans (congrArg (fun x => (show E from mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x
    (velocity E' (fun t => w t p) t₀))) (congrFun hw0 p))

theorem isHyperbolic_push (hh : IsHyperbolic E' t₀ u w) :
    IsHyperbolic E t₀ (h.push u) fun t => φ ∘ w t := by
  have hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E') ∞ u.toFun :=
    hw0 ▸ hw.comp (contMDiff_const.prodMk contMDiff_id)
  obtain ⟨h1, p, hp, q, hq, hpq, h2, h3⟩ := hh
  refine ⟨fun x hx hx' => h1 x hx ((h.mem_range_iff _).1 hx'), p, hp, q, hq, hpq,
    fun x y => h.injective.eq_iff.trans (h2 x y), ?_⟩
  let D : X' → E' →L[ℝ] E := fun x => mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x
  have hD : Injective (D (u.toFun p)) :=
    (h.isLocalDiffeomorph.isInvertible_mfderiv (u.toFun p)).injective
  have h4 : D (u.toFun q) = D (u.toFun p) := congrArg D ((h2 p q).2 (.inr rfl)).symm
  have h5 (v : Fin 3 → E) (hv : v = D (u.toFun p) ∘ _) : LinearIndependent ℝ v :=
    hv ▸ h3.map' (D (u.toFun p)).toLinearMap (LinearMap.ker_eq_bot.2 hD)
  refine h5 _ (funext fun k => ?_)
  fin_cases k
  · exact h.mfderiv_push hu p _
  · exact (h.mfderiv_push hu q _).trans (DFunLike.congr_fun h4 _)
  · refine (congrArg₂ (· - ·) (h.velocity_push hw hw0 p) ((h.velocity_push hw hw0 q).trans
      (DFunLike.congr_fun h4 _))).trans ?_
    exact (map_sub (D (u.toFun p)) _ _).symm

theorem isElliptic_push (he : IsElliptic E' t₀ u w) :
    IsElliptic E t₀ (h.push u) fun t => φ ∘ w t := by
  have hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E') ∞ u.toFun :=
    hw0 ▸ hw.comp (contMDiff_const.prodMk contMDiff_id)
  obtain ⟨h1, p, hp, h2, h3⟩ := he
  refine ⟨h.injective.comp h1, p, hp, fun q hq => (h.mem_range_iff _).trans (h2 q hq),
    fun m hm => ?_⟩
  obtain ⟨m, hm', rfl⟩ := h.exists_eq _ _ hm.symm
  let D : X' → E' →L[ℝ] E := fun x => mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x
  have hD : Injective (D (u.toFun p)) :=
    (h.isLocalDiffeomorph.isInvertible_mfderiv (u.toFun p)).injective
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] E := mfderiv (𝓡 3) 𝓘(ℝ, E) i (ψ m)
  let L' : EuclideanSpace ℝ (Fin 3) →L[ℝ] E' := mfderiv (𝓡 3) 𝓘(ℝ, E') i' m
  have h4 := (linearIndependent_threefold_iff (L := L'.toLinearMap)).1 (h3 m hm')
  refine (linearIndependent_threefold_iff (L := L.toLinearMap)).2 fun s t r η h5 => ?_
  obtain ⟨A, hA, -⟩ := h.preserves m
  let B : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := A
  have h6 : L η = D (u.toFun p) (L' (B.symm η)) :=
    (congrArg L ((B.apply_symm_apply η).symm.trans (hA (B.symm η)))).trans
      ((h.threefoldDeriv_eq m _).trans (DFunLike.congr_fun (congrArg D hm') _))
  have h7 := h4 s t r (B.symm η) (hD ?_)
  · exact ⟨h7.1, h7.2.1, h7.2.2.1, B.symm.map_eq_zero_iff.1 h7.2.2.2⟩
  · rw [map_zero, map_add, map_add, map_add, map_smul, map_smul, map_smul]
    have h8 {a b c d a' b' c' d' : E} (h1 : a' = a) (h2 : b' = b) (h3 : c' = c) (h4 : d' = d)
        (h5 : s • a' + t • b' + c' + r • d' = 0) : s • a + t • b + c + r • d = 0 := by
      rwa [h1, h2, h3, h4] at h5
    exact h8 (h.mfderiv_push hu p _) (h.mfderiv_push hu p _) h6 (h.velocity_push hw hw0 p) h5

theorem hasBandSign_push {c : ℤˣ} (hc : HasBandSign E' i' o' t₀ u w c) :
    HasBandSign E i o t₀ (h.push u) (fun t => φ ∘ w t) c := by
  have hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E') ∞ u.toFun :=
    hw0 ▸ hw.comp (contMDiff_const.prodMk contMDiff_id)
  obtain ⟨p, hp, q, hq, hpq, m, x, y, z, h1, h2, h3, h4, h5, h6⟩ := hc
  let D : X' → E' →L[ℝ] E := fun x => mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x
  have h7 (v) {v'} (hv : threefoldDeriv (E := E') i' m v = v') {r : X'} (hr : i' m = r) :
      threefoldDeriv (E := E) i (ψ m) (mfderiv (𝓡 3) (𝓡 3) ψ m v) = D r v' :=
    (h.threefoldDeriv_eq m v).trans (hr ▸ congrArg (D (i' m)) hv)
  refine ⟨p, hp, q, hq, hpq, ψ m, _, _, _, (h.comm m).symm.trans (congrArg φ h1),
    (h.comm m).symm.trans (congrArg φ h2), (h7 x h3 h1).trans (h.mfderiv_push hu p _).symm,
    (h7 y h4 h2).trans (h.mfderiv_push hu q _).symm, (h7 z h5 h1).trans ?_, h6.map (h.preserves m)⟩
  rw [map_sub]
  exact congrArg₂ (fun v v' : E => v - v') (h.velocity_push hw hw0 p).symm
    ((DFunLike.congr_fun (congrArg D (h1.symm.trans h2)) _).trans (h.velocity_push hw hw0 q).symm)

theorem hasHoleSign_push {c : ℤˣ} (hc : HasHoleSign J' i' o' t₀ u w c) :
    HasHoleSign J i o t₀ (h.push u) (fun t => φ ∘ w t) c := by
  have hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E') ∞ u.toFun :=
    hw0 ▸ hw.comp (contMDiff_const.prodMk contMDiff_id)
  obtain ⟨p, hp, m, x, y, x', z, h1, h2, h3, h4⟩ := hc
  let D : X' → E' →L[ℝ] E := fun x => mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x
  have h5 (v v') : D (u.toFun p) (threefoldDeriv (E := E') i' m v +
      (show E' from J' (i' m) (threefoldDeriv (E := E') i' m v'))) =
      threefoldDeriv (E := E) i (ψ m) (mfderiv (𝓡 3) (𝓡 3) ψ m v) + (show E from
        J (i (ψ m)) (threefoldDeriv (E := E) i (ψ m) (mfderiv (𝓡 3) (𝓡 3) ψ m v'))) := by
    rw [map_add, ← h1]
    refine congrArg₂ (fun v v' : E => v + v') (h.threefoldDeriv_eq m v).symm
      ((h.structure_eq _ _).trans ?_)
    rw [h.threefoldDeriv_eq m v']
    exact congrArg (fun x => (show E from J x (D (i' m) (threefoldDeriv (E := E') i' m v'))))
      (h.comm m)
  refine ⟨p, hp, ψ m, _, _, _, _, (h.comm m).symm.trans (congrArg φ h1),
    (h.mfderiv_push hu p _).trans ((congrArg (D (u.toFun p)) h2).trans (h5 x y)),
    (h.velocity_push hw hw0 p).trans ((congrArg (D (u.toFun p)) h3).trans (h5 x' z)),
    h4.map (h.preserves m)⟩

end

/-- Structures of an open part that are changed off the threefold extend to the whole manifold. -/
theorem exists_structure (h : ∀ t, IsOpenPart closes' (σ' t) (J' t) i' closes (σ t) (J t) i φ ψ)
    {J₁ : ℝ → EndoField E' X'} (hJ₁ : ∀ t m, J₁ t (i' m) = J' t (i' m)) :
    ∃ J₂ : ℝ → EndoField E X, (∀ t m, J₂ t (i m) = J t (i m)) ∧
      ∀ t, IsOpenPart closes' (σ' t) (J₁ t) i' closes (σ t) (J₂ t) i φ ψ := by
  let D (x : X') : E' ≃L[ℝ] E :=
    ((h 0).isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)
  let A (t : ℝ) (x : X') : E →L[ℝ] E := (D x).toContinuousLinearMap.comp
    ((show E' →L[ℝ] E' from J₁ t x).comp (D x).symm.toContinuousLinearMap)
  let J₂ (t : ℝ) : EndoField E X := extend φ (A t) (J t)
  have h1 (t x) : J₂ t (φ x) = A t x := (h 0).injective.extend_apply _ _ _
  have h2 (t x) (v : E') : (show E from J₂ t (φ x) (D x v)) = D x (J₁ t x v) := by
    rw [h1]
    exact congrArg (fun v => D x (J₁ t x v)) ((D x).symm_apply_apply v)
  refine ⟨J₂, fun t m => ?_, fun t => { h t with structure_eq := fun x v => (h2 t x v).symm }⟩
  by_cases hm : ∃ x, φ x = i m
  · obtain ⟨x, hx⟩ := hm
    obtain ⟨m', rfl, -⟩ := (h 0).exists_eq x m hx
    rw [← hx]
    refine ContinuousLinearMap.ext fun w => ?_
    obtain ⟨v, rfl⟩ := (D (i' m')).surjective w
    refine (h2 t _ v).trans ?_
    rw [hJ₁]
    exact (h t).structure_eq _ v
  · exact extend_apply' _ _ _ hm

end IsOpenPart

/-- **Values restrict to open parts**: a value of curves of a symplectic manifold is a value of the
curves in an open part. -/
theorem IsCurveValue.comp_push {V : Type*} [AddCommGroup V]
    {σ' : ℝ → SymplecticForm 𝓘(ℝ, E') X'} {J' : ℝ → EndoField E' X'}
    {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J : ℝ → EndoField E X}
    (h : ∀ t, IsOpenPart closes' (σ' t) (J' t) i' closes (σ t) (J t) i φ ψ)
    {T : ℝ × BareMap (range i) → V} (hT : IsCurveValue J i o T) :
    IsCurveValue J' i' o' fun q => T (q.1, (h q.1).push q.2) where
  clean t u hu hu' l hl hl' hc := by
    have h1 : TendsC1 (𝓡∂ 2) 𝓘(ℝ, E) l (fun q => φ ∘ (q.2.1.toFun ∘ q.2.2)) (φ ∘ u.toFun)
        univ := by
      refine hc.comp_left isOpen_univ (hl'.mono fun q hq => ?_)
        (hu.1.mdifferentiable (by simp)).mdifferentiableOn
        ((h 0).isLocalDiffeomorph.contMDiff.of_le (by simp))
      obtain ⟨⟨Φ, hΦ⟩, -⟩ := hq.2
      exact ((hq.1.1.comp (hΦ ▸ Φ.contMDiff)).mdifferentiable (by simp)).mdifferentiableOn
    let G (q : ℝ × Σ v : BareMap (range i'), u.carrier → v.carrier) :
        ℝ × Σ v : BareMap (range i), ((h t).push u).carrier → v.carrier :=
      (q.1, ⟨(h q.1).push q.2.1, q.2.2⟩)
    refine hT.clean t ((h t).push u) ((h t).isClean_push hu) ((h t).isEdgeHolomorphic_comp hu')
      (l.map G) hl (hl'.mono fun q hq => ⟨(h q.1).isEdgeHolomorphic_comp hq.1, hq.2⟩)
      fun ξ hξ => ?_
    exact (tendsto_map'_iff.2 (h1 ξ hξ)).mono_left (prod_map_left G l _).le
  band t₀ u w c hw hh hc := by
    obtain ⟨y, hy⟩ := hT.band t₀ ((h t₀).push u) (fun t => φ ∘ w t) c
      (IsOpenPart.isEdgeMotion_push h hw) ((h t₀).isHyperbolic_push hw.1 hw.2.1 hh)
      ((h t₀).hasBandSign_push hw.1 hw.2.1 hc)
    refine ⟨y, fun J₁ hJ₁ B => ?_⟩
    obtain ⟨J₂, hJ₂, h'⟩ := IsOpenPart.exists_structure h hJ₁
    obtain ⟨x, h1, h2⟩ := hy J₂ hJ₂ (IsOpenPart.pushBand h' B)
    exact ⟨x, h1, h2.mono fun t ht v e hv he hve => ht ((h t).push v) e
      ((h t).isEdgeHolomorphic_comp hv) he (congrArg (φ ∘ ·) hve)⟩
  hole t₀ u w c hw hh hc := by
    obtain ⟨y, hy⟩ := hT.hole t₀ ((h t₀).push u) (fun t => φ ∘ w t) c
      (IsOpenPart.isEdgeMotion_push h hw) ((h t₀).isElliptic_push hw.1 hw.2.1 hh)
      ((h t₀).hasHoleSign_push hw.1 hw.2.1 hc)
    refine ⟨y, fun J₁ hJ₁ B => ?_⟩
    obtain ⟨J₂, hJ₂, h'⟩ := IsOpenPart.exists_structure h hJ₁
    obtain ⟨x, h1, h2⟩ := hy J₂ hJ₂ (IsOpenPart.pushHole h' B)
    exact ⟨x, h1, h2.mono fun t ht v e hv he hve => ht ((h t).push v) e
      ((h t).isEdgeHolomorphic_comp hv) he (congrArg (φ ∘ ·) hve)⟩

end BareCurves
