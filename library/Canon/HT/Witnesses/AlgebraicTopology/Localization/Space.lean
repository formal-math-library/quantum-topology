import Canon.AlgebraicTopology.Localization.Space
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

namespace HT.Witnesses.AlgebraicTopology.Localization.Space

open Real unitInterval
open scoped Topology Topology.Homotopy

/-- The deck group `2πℤ` of `Circle.exp : ℝ → S¹` is infinite cyclic. -/
noncomputable def zmultiplesTwoPiEquivInt : AddSubgroup.zmultiples (2 * π) ≃+ ℤ :=
  ((AddMonoidHom.ofInjective (f := zmultiplesHom ℝ (2 * π)) fun m n h => by
      simpa [zmultiplesHom_apply, Real.pi_ne_zero] using h).trans
    (AddEquiv.addSubgroupCongr (AddSubgroup.range_zmultiplesHom (2 * π)))).symm

/-- `π₁(S¹, 1) ≅ ℤ`, via the monodromy of the universal cover `Circle.exp : ℝ → S¹`. -/
noncomputable def homotopyGroupOneCircleEquiv : π_ 1 Circle 1 ≃* Multiplicative ℤ :=
  HomotopyGroup.pi1MulEquivFundamentalGroup.trans
    ((Circle.isAddQuotientCoveringMap_exp.fundamentalGroupEquiv
      (⟨0, Circle.exp_zero⟩ : Circle.exp ⁻¹' {1})).trans
      (MulOpposite.opMulEquiv.symm.trans (AddEquiv.toMultiplicative zmultiplesTwoPiEquivInt)))

/-- `π₀(S¹)` is trivial: the circle is path connected. -/
theorem subsingleton_homotopyGroup_zero_circle : Subsingleton (π_ 0 Circle 1) :=
  (HomotopyGroup.pi0EquivZerothHomotopy (x := (1 : Circle))).subsingleton_congr.mpr
    ⟨fun a b => Quotient.inductionOn₂ a b fun a b =>
      Quotient.sound (PathConnectedSpace.joined a b)⟩

/-- The path in the cube that fixes the coordinate `i` of `y` and shrinks the others to `0`. -/
def collapse {N : Type} [DecidableEq N] (y : I^N) (i : N) : C(I, I^N) where
  toFun s m := if m = i then y m else ⟨(y m : ℝ) * (σ s : ℝ), mul_mem (y m).2 (σ s).2⟩
  continuous_toFun := continuous_pi fun m => by
    split_ifs
    · exact continuous_const
    · exact (continuous_const.mul (continuous_subtype_val.comp continuous_symm)).subtype_mk _

theorem collapse_zero {N : Type} [DecidableEq N] (y : I^N) (i : N) : collapse y i 0 = y := by
  funext m
  simp only [collapse, ContinuousMap.coe_mk, symm_zero]
  split_ifs
  · rfl
  · exact Subtype.ext (by simp)

theorem collapse_one_apply_ne {N : Type} [DecidableEq N] (y : I^N) {i m : N} (h : m ≠ i) :
    collapse y i 1 m = 0 := by
  simp only [collapse, ContinuousMap.coe_mk, symm_one, if_neg h]
  exact Subtype.ext (by simp)

theorem collapse_mem_boundary {N : Type} [DecidableEq N] (y : I^N) (i : N)
    (hi : y i = 0 ∨ y i = 1) (s : I) : collapse y i s ∈ Cube.boundary N :=
  ⟨i, by simpa [collapse] using hi⟩

/-- A map `F : I^N → ℝ` whose composite with `Circle.exp` is `1` on the boundary takes the same
value at both ends of a path in the boundary (path lifting is unique). -/
theorem eq_of_path_in_boundary {N : Type} (F : C(I^N, ℝ))
    (hF : ∀ y ∈ Cube.boundary N, Circle.exp (F y) = 1) (γ : C(I, I^N))
    (hγ : ∀ s, γ s ∈ Cube.boundary N) : F (γ 0) = F (γ 1) := by
  have h := (Circle.isCoveringMap_exp.eq_liftPath_iff'
    (γ := ContinuousMap.const I (1 : Circle)) (e := F (γ 0)) (Γ := F.comp γ)
    (by simpa using (hF _ (hγ 0)).symm)).mpr
    ⟨funext fun s => by simpa using hF _ (hγ s), rfl⟩
  have h' := h.trans (Circle.isCoveringMap_exp.liftPath_const _)
  exact (congrArg (fun Γ : C(I, ℝ) => Γ 1) h').symm

/-- With at least two coordinates, such an `F` is constant on the boundary of the cube. -/
theorem eq_zero_of_mem_boundary {j : ℕ} (F : C(I^(Fin (j + 2)), ℝ))
    (hF : ∀ y ∈ Cube.boundary (Fin (j + 2)), Circle.exp (F y) = 1) (y : I^(Fin (j + 2)))
    (hy : y ∈ Cube.boundary (Fin (j + 2))) : F y = F 0 := by
  obtain ⟨i, hi⟩ := hy
  obtain ⟨k, hk⟩ := exists_ne i
  let z := collapse y i 1
  have h1 : F y = F z := by
    have := eq_of_path_in_boundary F hF (collapse y i) (collapse_mem_boundary y i hi)
    rwa [collapse_zero] at this
  have hz : z k = 0 := collapse_one_apply_ne y hk
  have h2 : F z = F (collapse z k 1) := by
    have := eq_of_path_in_boundary F hF (collapse z k) (collapse_mem_boundary z k (.inl hz))
    rwa [collapse_zero] at this
  have h3 : collapse z k 1 = 0 := by
    funext m
    by_cases hm : m = k
    · subst hm
      simp [collapse, hz]
    · exact collapse_one_apply_ne z hm
  rw [h1, h2, h3]

/-- The cube `I^N ⊆ ℝ^N` shrunk towards the corner `0`: `(t, y) ↦ t • y`. -/
def shrink (N : Type) : C(I × I^N, I^N) where
  toFun ty m := ⟨(ty.1 : ℝ) * (ty.2 m : ℝ), mul_mem ty.1.2 (ty.2 m).2⟩
  continuous_toFun := continuous_pi fun m =>
    ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp ((continuous_apply m).comp continuous_snd))).subtype_mk _

/-- Every `j`-cube in `S¹`, `j ≥ 2`, is homotopic rel the boundary to the constant cube. -/
theorem homotopic_const_circle {j : ℕ} (p : Ω^ (Fin (j + 2)) Circle 1) :
    GenLoop.Homotopic p GenLoop.const := by
  have h0 : (0 : I^(Fin (j + 2))) ∈ Cube.boundary (Fin (j + 2)) := ⟨0, .inl rfl⟩
  have hshrink0 : ∀ y, shrink (Fin (j + 2)) (0, y) = 0 := fun y => by
    funext m
    exact Subtype.ext (by simp [shrink])
  have hshrink1 : ∀ y, shrink (Fin (j + 2)) (1, y) = y := fun y => by
    funext m
    exact Subtype.ext (by simp [shrink])
  let H : C(I × I^(Fin (j + 2)), Circle) := p.1.comp (shrink _)
  have H_0 : ∀ y, H (0, y) = Circle.exp ((ContinuousMap.const _ (0 : ℝ)) y) := fun y => by
    simp only [H, ContinuousMap.comp_apply, hshrink0, ContinuousMap.const_apply,
      Circle.exp_zero]
    exact p.2 0 h0
  let L := Circle.isCoveringMap_exp.liftHomotopy H _ H_0
  let F : C(I^(Fin (j + 2)), ℝ) := L.comp ((ContinuousMap.const _ 1).prodMk (.id _))
  have hF : ∀ y, Circle.exp (F y) = p y := fun y =>
    (congr_fun (Circle.isCoveringMap_exp.liftHomotopy_lifts H _ H_0) (1, y)).trans
      (by simp [H, hshrink1])
  have hFb : ∀ y ∈ Cube.boundary (Fin (j + 2)), Circle.exp (F y) = 1 := fun y hy => by
    rw [hF]
    exact p.2 y hy
  have hc := eq_zero_of_mem_boundary F hFb
  exact ⟨{
    toFun := fun ty => Circle.exp ((1 - (ty.1 : ℝ)) * F ty.2 + (ty.1 : ℝ) * F 0)
    continuous_toFun := by fun_prop
    map_zero_left := fun y => by simp [hF]
    map_one_left := fun y => by simp [hFb 0 h0, GenLoop.const]
    prop' := fun t y hy => by
      simp only [ContinuousMap.coe_mk]
      rw [hc y hy, ← add_mul, sub_add_cancel, one_mul, hF]
      exact (p.2 0 h0).trans (p.2 y hy).symm }⟩

/-- `π_j(S¹)` is trivial for `j ≠ 1`. -/
theorem subsingleton_homotopyGroup_circle (j : ℕ) (hj : j ≠ 0 + 1) :
    Subsingleton (π_ j Circle 1) := by
  match j, hj with
  | 0, _ => exact subsingleton_homotopyGroup_zero_circle
  | j + 2, _ =>
    exact ⟨fun a b => Quotient.inductionOn₂ a b fun p q =>
      (Quotient.sound (homotopic_const_circle p)).trans
        (Quotient.sound (homotopic_const_circle q)).symm⟩

/-- The path space `PS¹ = {(b, ω) | ω 0 = 1, ω 1 = b}` of the circle. -/
abbrev PathSpaceCircle : Type :=
  {p : Circle × C(I, Circle) // p.2 0 = 1 ∧ p.2 1 = ContinuousMap.id Circle p.1}

/-- The path-space fibration `PS¹ → S¹`, `(b, ω) ↦ b = ω 1`. -/
noncomputable def pathFibrationCircle : C(PathSpaceCircle, Circle) :=
  ⟨fun p => p.1.1, continuous_fst.comp continuous_subtype_val⟩

/-- The path-space fibration `PS¹ → S¹` over `S¹ = K(ℤ, 1)`, with `k = id`: the universal
principal `K(ℤ, 1)`-fibration (`n = 0`), with fibre `ΩS¹ ≃ ℤ = K(ℤ, 0)`.
Original citation: May, Ponto, More Concise Algebraic Topology, p. 50.
See more: Warner, arXiv:2007.02467, §5, 'principal refinement of order n' (principal fibrations are
pullbacks of `PK → K`); Friedl, Algebraic Topology I–VI, §120.1, example (2) (`S¹ = K(ℤ, 1)`);
Ronan, Nilpotent Groups, Spaces and G-Spaces, Definition 2.3.6. -/
noncomputable def principalFibrationCircle :
    ContinuousMap.PrincipalFibration 0 pathFibrationCircle where
  G := ℤ
  K := Circle
  k₀ := 1
  homotopyGroupEquiv := homotopyGroupOneCircleEquiv
  subsingleton_homotopyGroup := subsingleton_homotopyGroup_circle
  k := ContinuousMap.id Circle
  equiv := Homeomorph.refl _
  fst_equiv := fun _ => rfl

/-- The stages `Y₀ = S¹`, `Y_{i+1} = PS¹`. -/
def circleStage : ℕ → Type
  | 0 => Circle
  | _ + 1 => PathSpaceCircle

/-- The topologies of the stages. -/
noncomputable instance circleStageTop : ∀ i, TopologicalSpace (circleStage i)
  | 0 => inferInstanceAs (TopologicalSpace Circle)
  | _ + 1 => inferInstanceAs (TopologicalSpace PathSpaceCircle)

/-- The maps `q₀ = PS¹ → S¹` and `q_{i+1} = id`. -/
noncomputable def circleProj : ∀ i, C(circleStage (i + 1), circleStage i)
  | 0 => pathFibrationCircle
  | _ + 1 => ContinuousMap.id PathSpaceCircle

/-- The composites `PS¹ → Y_i`. -/
noncomputable def circleLift : ∀ i, C(PathSpaceCircle, circleStage i)
  | 0 => pathFibrationCircle
  | _ + 1 => ContinuousMap.id PathSpaceCircle

/-- The path-space fibration `PS¹ → S¹` refined by itself: a principal refinement of length `1`
whose only stage is the principal `K(ℤ, 1)`-fibration `principalFibrationCircle`.
Original citation: May, Ponto, More Concise Algebraic Topology, p. 50.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §5, definition before
Proposition 16; Ronan, Nilpotent Groups, Spaces and G-Spaces, Definition 2.3.6. -/
noncomputable def principalRefinementCircle :
    ContinuousMap.PrincipalRefinement 0 pathFibrationCircle where
  length := 1
  stage := circleStage
  proj := circleProj
  principal
    | 0, _ => principalFibrationCircle
    | _ + 1, h => absurd h (by omega)
  lift := circleLift
  equivTop := Homeomorph.refl PathSpaceCircle
  equivBot := Homeomorph.refl Circle
  lift_length := fun _ => rfl
  lift_zero := fun _ => rfl
  proj_lift
    | 0, _, _ => rfl
    | _ + 1, h, _ => absurd h (by omega)

/-- Obstruction: a principal fibration at level `n + 1` with `G ≠ 0` (the source's notion, with
`K = K(G, n + 2)`) yields a space with `π_{n+2} ≠ 0`, which Mathlib/Canon do not have. -/
theorem nontrivial_homotopyGroup_of_principalFibration {n : ℕ} {E B : Type}
    [TopologicalSpace E] [TopologicalSpace B] {q : C(E, B)}
    (P : ContinuousMap.PrincipalFibration (n + 1) q) [Nontrivial P.G] :
    ∃ (K : Type) (_ : TopologicalSpace K) (k₀ : K), Nontrivial (π_ (n + 2) K k₀) :=
  ⟨P.K, P.topologicalSpace, P.k₀, P.homotopyGroupEquiv.toEquiv.nontrivial⟩

end HT.Witnesses.AlgebraicTopology.Localization.Space
