import Canon.Geometry.Manifold.Bordism.HQFTBridge.OddRow
import Canon.Geometry.Manifold.Bordism.HQFTBridge.EndsInjective

open Set Topology Module Manifold Canon.Models.Annulus
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Bordism.HQFTBridge

variable {n : ℕ}

/-- AN ADMISSIBLE FRAME EXISTS: let `ι : Y → W` be a map into a manifold over the Cobordism
carrier's model `(𝓡 n).prod (𝓡∂ 1)` whose derivative at `y` is injective and tangent to the
boundary (the last chart coordinate of every vector `dι_y u` is `0`). Then for every basis `e` of
`T_y Y` there is a basis `c` of `T_{ι y} W` whose first `n` vectors are `dι_y (e i)` and whose
last vector has negative last coordinate (an outward vector): the frame that the target's
condition `IsBoundaryOrientation` quantifies over. The frame is `dι_y ∘ e` followed by
`(0, -1)`. Hypotheses: injectivity and tangency of `dι_y`, named.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem exists_boundaryFrame {W Y : Type*} [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) W]
    [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y] (ι : Y → W) (y : Y)
    (hinj : Function.Injective (mfderiv (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) ι y))
    (htan : ∀ u, WithLp.ofLp (Prod.snd (mfderiv (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) ι y u)) 0 = 0)
    (e : Basis (Fin n) ℝ (TangentSpace (𝓡 n) y)) :
    ∃ c : Basis (Fin (n + 1)) ℝ (TangentSpace ((𝓡 n).prod (𝓡∂ 1)) (ι y)),
      (∀ i, c i.castSucc = mfderiv (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) ι y (e i)) ∧
        WithLp.ofLp (Prod.snd (c (Fin.last n))) 0 < 0 := by
  set D := mfderiv (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) ι y with hD
  let x : TangentSpace ((𝓡 n).prod (𝓡∂ 1)) (ι y) :=
    ((0 : EuclideanSpace ℝ (Fin n)), EuclideanSpace.single (0 : Fin 1) (-1 : ℝ))
  have hx : WithLp.ofLp (Prod.snd x) 0 = -1 := by
    show WithLp.ofLp (EuclideanSpace.single (0 : Fin 1) (-1 : ℝ)) 0 = -1
    simp
  let v : Fin n → TangentSpace ((𝓡 n).prod (𝓡∂ 1)) (ι y) := fun i => D (e i)
  have hli : LinearIndependent ℝ v :=
    e.linearIndependent.map' D.toLinearMap (LinearMap.ker_eq_bot.2 hinj)
  have hspan : x ∉ Submodule.span ℝ (range v) := by
    intro hmem
    have hall : ∀ z ∈ Submodule.span ℝ (range v), WithLp.ofLp (Prod.snd z) 0 = 0 := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨i, rfl⟩ := hz
        exact htan (e i)
      | zero =>
        show WithLp.ofLp ((0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)).2) 0 = 0
        simp
      | add a b _ _ ha hb =>
        have hab : WithLp.ofLp (Prod.snd (a + b)) 0 =
            WithLp.ofLp (Prod.snd a) 0 + WithLp.ofLp (Prod.snd b) 0 := rfl
        rw [hab, ha, hb, add_zero]
      | smul r a _ ha =>
        have hra : WithLp.ofLp (Prod.snd (r • a)) 0 = r * WithLp.ofLp (Prod.snd a) 0 := rfl
        rw [hra, ha, mul_zero]
    have h0 := hall x hmem
    rw [hx] at h0
    norm_num at h0
  have hli' := hli.finSnoc hspan
  have hcard : Fintype.card (Fin (n + 1)) =
      Module.finrank ℝ (TangentSpace ((𝓡 n).prod (𝓡∂ 1)) (ι y)) := by
    show _ = Module.finrank ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1))
    simp [Module.finrank_prod]
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hli' hcard, fun i => ?_, ?_⟩
  · rw [coe_basisOfLinearIndependentOfCardEqFinrank, Fin.snoc_castSucc]
  · rw [coe_basisOfLinearIndependentOfCardEqFinrank, Fin.snoc_last, hx]
    norm_num

/-- AT MOST ONE BOUNDARY ORIENTATION: if `σ` and `σ'` both satisfy the target's condition
`IsBoundaryOrientation` for one orientation `o` of `W` and one end `ι`, then they agree at every
point `y` where `dι_y` is injective and tangent to the boundary. Proof: an admissible frame
`(c, e)` exists at `y` (`exists_boundaryFrame`), and `e` is positive for `σ y` iff `c` is positive
for `o` iff `e` is positive for `σ' y`; a basis is positive for exactly one of an orientation
and its opposite. Hypotheses: those named.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem isBoundaryOrientation_unique {W Y : Type*} [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) W]
    [IsManifold ((𝓡 n).prod (𝓡∂ 1)) 1 W] [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
    {o : TangentOrientation ((𝓡 n).prod (𝓡∂ 1)) W (n + 1)} {ι : Y → W}
    {σ σ' : ∀ y : Y, Orientation ℝ (TangentSpace (𝓡 n) y) (Fin n)}
    (h : o.IsBoundaryOrientation ι σ) (h' : o.IsBoundaryOrientation ι σ') (y : Y)
    (hinj : Function.Injective (mfderiv (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) ι y))
    (htan : ∀ u, WithLp.ofLp (Prod.snd (mfderiv (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) ι y u)) 0 = 0) :
    σ y = σ' y := by
  let e : Basis (Fin n) ℝ (TangentSpace (𝓡 n) y) := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  obtain ⟨c, hc, hneg⟩ := exists_boundaryFrame ι y hinj htan e
  have hiff : e.orientation = σ y ↔ e.orientation = σ' y :=
    (h y c e hc hneg).symm.trans (h' y c e hc hneg)
  have := Module.Finite.of_basis e
  have hr := (Module.finrank_eq_card_basis e).symm
  rcases Orientation.eq_or_eq_neg e.orientation (σ y) hr with h1 | h1
  · exact h1.symm.trans (hiff.1 h1)
  · have hne : e.orientation ≠ σ y := fun h2 =>
      Module.Ray.ne_neg_self (σ y) (h2.symm.trans h1)
    rcases Orientation.eq_or_eq_neg e.orientation (σ' y) hr with h3 | h3
    · exact absurd (hiff.2 h3) hne
    · exact neg_injective (h1.symm.trans h3)

/-- The outgoing end of an HQFT cobordism `W`, read into the re-charted total space
(`toRecharted n W.W ∘ W.incl₁`), has at every point an injective derivative (the ends are
immersions: `EndsAreImmersionsEverywhere`; the re-charting is a linear isomorphism) that is
tangent to the boundary (the first coordinate of HQFT's model, which the re-charting puts last,
vanishes along the boundary: `mfderiv_apply_zero_of_mem_boundary`). No hypothesis.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem mfderiv_incl₁_rechart_injective_tangent (W : HQFT.Cobordism.{u} n) (y : W.base₁.M) :
    Function.Injective (mfderiv (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) (toRecharted n W.W ∘ W.incl₁) y) ∧
      ∀ u, WithLp.ofLp (Prod.snd
        (mfderiv (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) (toRecharted n W.W ∘ W.incl₁) y u)) 0 = 0 := by
  have hf := (W.contMDiff₁ y).mdifferentiableAt (by simp)
  have hb : W.incl₁ y ∈ (𝓡∂ (n + 1)).boundary W.W := by
    rw [← W.range_union]
    exact Or.inr ⟨y, rfl⟩
  rw [mfderiv_toRecharted_comp hf]
  refine ⟨(rechartCLE n).injective.comp
    (injective_mfderiv_of_isImmersion (by simp) (EndsAreImmersionsEverywhere n W).2 y),
    fun u => ?_⟩
  have h0 := mfderiv_apply_zero_of_mem_boundary hf hb u
  simp at h0
  exact h0

/-- The incoming end of an HQFT cobordism `W`, read into the re-charted total space
(`toRecharted n W.W ∘ W.incl₀`), has at every point an injective derivative tangent to the
boundary: as `mfderiv_incl₁_rechart_injective_tangent`. No hypothesis.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem mfderiv_incl₀_rechart_injective_tangent (W : HQFT.Cobordism.{u} n) (y : W.base₀.M) :
    Function.Injective (mfderiv (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) (toRecharted n W.W ∘ W.incl₀) y) ∧
      ∀ u, WithLp.ofLp (Prod.snd
        (mfderiv (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) (toRecharted n W.W ∘ W.incl₀) y u)) 0 = 0 := by
  have hf := (W.contMDiff₀ y).mdifferentiableAt (by simp)
  have hb : W.incl₀ y ∈ (𝓡∂ (n + 1)).boundary W.W := by
    rw [← W.range_union]
    exact Or.inl ⟨y, rfl⟩
  rw [mfderiv_toRecharted_comp hf]
  refine ⟨(rechartCLE n).injective.comp
    (injective_mfderiv_of_isImmersion (by simp) (EndsAreImmersionsEverywhere n W).1 y),
    fun u => ?_⟩
  have h0 := mfderiv_apply_zero_of_mem_boundary hf hb u
  simp at h0
  exact h0

/-- THE SIGN, FORCED BY THE TARGET'S OWN CONDITION, OUTGOING END: on the annulus
`oddRowAnnulus` (`n = 1`), with the re-charted orientation of the total space, the outgoing circle
with its base's orientation REVERSED (the sign `(-1)^1`) satisfies the Cobordism carrier's boundary
condition `IsBoundaryOrientation` (outward normal last), and the same circle with its base's
orientation UNSIGNED does not. The statement names the target's condition and the base with base
points forgotten, not `forgetEnd`. The failure is by meaning: at the point `0` of the circle the
derivative of the end is injective and tangent to the boundary, so an admissible frame exists and
an end admits one boundary orientation there, while an orientation of a non-empty manifold is not
its own reversal.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem oddRow_boundary_sign_out :
    (toRechartedTangentOrientation oddRowAnnulus.orientation).IsBoundaryOrientation
        (Y := forgetBasepoints oddRowAnnulus.base₁)
        (toRecharted 1 oddRowAnnulus.W ∘ oddRowAnnulus.incl₁)
        (forgetBasepoints oddRowAnnulus.base₁).orientation.neg.toFun ∧
      ¬ (toRechartedTangentOrientation oddRowAnnulus.orientation).IsBoundaryOrientation
        (Y := forgetBasepoints oddRowAnnulus.base₁)
        (toRecharted 1 oddRowAnnulus.W ∘ oddRowAnnulus.incl₁)
        (forgetBasepoints oddRowAnnulus.base₁).orientation.toFun := by
  have hσ : (forgetEnd oddRowAnnulus.base₁).orientation =
      (forgetBasepoints oddRowAnnulus.base₁).orientation.neg :=
    forgetEnd_orientation_of_odd _ odd_one
  have hs := isBoundaryOrientation_incl₁ oddRowAnnulus
  rw [hσ] at hs
  refine ⟨hs, fun hu => ?_⟩
  have hd := mfderiv_incl₁_rechart_injective_tangent oddRowAnnulus (0 : Circ)
  have heq := isBoundaryOrientation_unique hs hu (0 : Circ) hd.1 hd.2
  exact Module.Ray.ne_neg_self _ heq.symm

/-- THE SIGN, FORCED BY THE TARGET'S OWN CONDITION, INCOMING END: on the annulus
`oddRowAnnulus` (`n = 1`), the incoming circle with its base's orientation REVERSED satisfies the
Cobordism carrier's incoming condition (`IsBoundaryOrientation` with the opposite of the end's
orientation, as the field `isBoundaryOrientation_in` asks), and the same circle with its base's
orientation UNSIGNED does not. The statement does not name `forgetEnd`. The failure is by meaning,
at the point `0` of the circle, as for the outgoing end.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem oddRow_boundary_sign_in :
    (toRechartedTangentOrientation oddRowAnnulus.orientation).IsBoundaryOrientation
        (Y := forgetBasepoints oddRowAnnulus.base₀)
        (toRecharted 1 oddRowAnnulus.W ∘ oddRowAnnulus.incl₀)
        (fun y => -(forgetBasepoints oddRowAnnulus.base₀).orientation.neg.toFun y) ∧
      ¬ (toRechartedTangentOrientation oddRowAnnulus.orientation).IsBoundaryOrientation
        (Y := forgetBasepoints oddRowAnnulus.base₀)
        (toRecharted 1 oddRowAnnulus.W ∘ oddRowAnnulus.incl₀)
        (fun y => -(forgetBasepoints oddRowAnnulus.base₀).orientation.toFun y) := by
  have hσ : (forgetEnd oddRowAnnulus.base₀).orientation =
      (forgetBasepoints oddRowAnnulus.base₀).orientation.neg :=
    forgetEnd_orientation_of_odd _ odd_one
  have hs := isBoundaryOrientation_incl₀ oddRowAnnulus
  rw [hσ] at hs
  refine ⟨hs, fun hu => ?_⟩
  have hd := mfderiv_incl₀_rechart_injective_tangent oddRowAnnulus (0 : Circ)
  have h2 := isBoundaryOrientation_unique hs hu (0 : Circ) hd.1 hd.2
  have heq : (forgetBasepoints oddRowAnnulus.base₀).orientation.neg.toFun (0 : Circ) =
      (forgetBasepoints oddRowAnnulus.base₀).orientation.toFun (0 : Circ) :=
    neg_injective h2
  exact Module.Ray.ne_neg_self _ heq.symm

end Bordism.HQFTBridge
