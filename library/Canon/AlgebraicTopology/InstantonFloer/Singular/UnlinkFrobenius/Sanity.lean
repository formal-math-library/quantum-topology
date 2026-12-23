import Canon.AlgebraicTopology.InstantonFloer.Singular.UnlinkFrobenius
import Canon.Lemmas.InstantonFloer.CirclePoint
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.TensorProduct.Basic

open Set TensorProduct DualNumber
open scoped Manifold ContDiff

namespace InstantonFloer

section Generator

variable {G : Type*} [AddCommGroup G]

/-- The preferred generator `u₀` lies in grading `0 mod 4`. -/
theorem PreferredGenerator.u₀_mem_grading_zero (P : PreferredGenerator G) :
    P.u₀ ∈ P.grading 0 := by
  rw [PreferredGenerator.grading, if_pos rfl]
  exact AddSubgroup.mem_zmultiples _

/-- `u₀` generates `I^♯(U₀)`. -/
theorem PreferredGenerator.zmultiples_eq_top (P : PreferredGenerator G) :
    AddSubgroup.zmultiples P.u₀ = ⊤ :=
  eq_top_iff.2 fun x _ => AddSubgroup.mem_zmultiples_iff.2 (P.bijective_zsmul.2 x)

/-- A finite group such as `ℤ/3` has no preferred generator: `I^♯(U₀)` is `ℤ`, not a quotient. -/
theorem isEmpty_preferredGenerator_zmod_three : IsEmpty (PreferredGenerator (ZMod 3)) := by
  refine ⟨fun P => ?_⟩
  have h3 : ((3 : ℤ) : ZMod 3) = 0 := by decide
  have h : ((3 : ℤ) • P.u₀ : ZMod 3) = (0 : ℤ) • P.u₀ := by
    rw [zsmul_eq_mul, zero_smul, h3, zero_mul]
  exact absurd (P.bijective_zsmul.1 h) (by decide)

/-- Every endomorphism of degree `2 mod 4` of `I^♯(U₀)` vanishes (so `σ = 0` on `I^♯(U₀)`). -/
theorem PreferredGenerator.eq_zero_of_degree_two (P : PreferredGenerator G) (f : G →+ G)
    (hf : ∀ k x, x ∈ P.grading k → f x ∈ P.grading (k + 2)) : f = 0 := by
  ext x
  have hx : x ∈ P.grading 0 := by
    rw [PreferredGenerator.grading, if_pos rfl, P.zmultiples_eq_top]
    trivial
  have h := hf 0 x hx
  rw [PreferredGenerator.grading, if_neg (by decide), AddSubgroup.mem_bot] at h
  simpa only [AddMonoidHom.zero_apply] using h

/-- Agreement with Mathlib: a preferred generator is the same as an isomorphism `ℤ ≃+ G`, `P ↦ e`
with `e 1 = u₀` (`e = AddEquiv.ofBijective (zmultiplesHom G u₀) _`). -/
noncomputable def PreferredGenerator.equivAddEquiv : PreferredGenerator G ≃ (ℤ ≃+ G) where
  toFun P := AddEquiv.ofBijective (zmultiplesHom G P.u₀) P.bijective_zsmul
  invFun e := ⟨e 1, by
    have h : (fun n : ℤ => n • e 1) = e := funext fun n => by
      rw [← map_zsmul, smul_eq_mul, mul_one]
    rw [h]
    exact e.bijective⟩
  left_inv P := by
    rcases P with ⟨u, hu⟩
    dsimp only
    congr 1
    exact one_smul ℤ u
  right_inv e := AddEquiv.ext fun n => by
    show n • e 1 = e n
    rw [← map_zsmul, smul_eq_mul, mul_one]

/-- The equivalence sends `P` to the isomorphism with `e 1 = u₀`. -/
theorem PreferredGenerator.equivAddEquiv_apply_one (P : PreferredGenerator G) :
    PreferredGenerator.equivAddEquiv P 1 = P.u₀ :=
  one_smul ℤ P.u₀

/-- The model `I^♯(U₀) = ℤ` with `u₀ = 1`: `n ↦ n • 1 = n` is the identity of `ℤ`. -/
def PreferredGenerator.int : PreferredGenerator ℤ where
  u₀ := 1
  bijective_zsmul := by
    have h : (fun n : ℤ => n • (1 : ℤ)) = id := funext fun n => by
      rw [smul_eq_mul, mul_one, id]
    rw [h]
    exact Function.bijective_id

/-- The model's generator is `1`. -/
theorem PreferredGenerator.int_u₀ : PreferredGenerator.int.u₀ = 1 := rfl

/-- On the model `I^♯(U₀) = ℤ`, `u₀ = 1`, the grading puts all of `ℤ` in degree `0` and nothing in
degree `2`: the grading is neither constantly `⊥` nor constantly `⊤`.
Catalogue: qt-def-preferred-generator-of-i-u0. -/
theorem PreferredGenerator.grading_int_test :
    PreferredGenerator.grading PreferredGenerator.int 0 = ⊤ ∧
      PreferredGenerator.grading PreferredGenerator.int 2 = ⊥ := by
  refine ⟨?_, ?_⟩
  · rw [PreferredGenerator.grading, if_pos rfl]
    exact PreferredGenerator.int.zmultiples_eq_top
  · rw [PreferredGenerator.grading, if_neg (by decide)]

end Generator

section Basepoint

variable {I : SingularFloerData}

/-- `σ` changes sign with the `I^♮`-orientation of `S`. -/
theorem basepointOperator_neg {J : SingularInstantonFunctorW I} {F : NaturalData}
    {L : INatOrientationData} (Φ : ReducedInstantonFunctorHat J F L) {X : OrientedBasedLink}
    {p : X.link} (S : TorusStabilizedCylinder L X p) :
    basepointOperator Φ { S with iOrientation := -S.iOrientation } = -basepointOperator Φ S :=
  Φ.map_neg S.toOrientedBasedLinkCobordism

/-- `σ` lifts the map of `S` in the functor to projective groups: up to sign, `σ` is the cobordism
map `J.naturalMap F S` of the torus-stabilised cylinder (it fails for `σ := 0` and `σ := 𝟙`). -/
theorem quotient_map_basepointOperator {J : SingularInstantonFunctorW I} {F : NaturalData}
    {L : INatOrientationData} (Φ : ReducedInstantonFunctorHat J F L) {X : OrientedBasedLink}
    {p : X.link} (S : TorusStabilizedCylinder L X p) :
    (CategoryTheory.Quotient.functor signRel).map (basepointOperator Φ S) =
      J.naturalMap F S.toBasedLinkCobordism :=
  Φ.map_lift S.toOrientedBasedLinkCobordism

/-- The hole: `(1, 1)` is not on the torus with a hole. -/
theorem one_one_not_mem_torusWithHole : ((1 : Circle), (1 : Circle)) ∉ torusWithHole := by
  simp only [torusWithHole, one_div, mem_ofPred_eq, Circle.coe_one, sub_self, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, inv_nonpos, not_le, Nat.ofNat_pos]

/-- `(-1, 1)` is on the torus with a hole. -/
theorem exp_pi_one_mem_torusWithHole : (Circle.exp Real.pi, (1 : Circle)) ∈ torusWithHole := by
  simp only [torusWithHole, one_div, mem_ofPred_eq, Circle.coe_exp, Complex.exp_pi_mul_I,
    Circle.coe_one, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero]
  rw [show (-1 - 1 : ℂ) = -2 by norm_num only, norm_neg, Complex.norm_ofNat]
  norm_num only

/-- **An equivalent description.** On the torus `S¹ × S¹` the squared distance from `(1, 1)` is
`4 - 2 Re x₁ - 2 Re x₂`, so the torus with a hole is the part `Re x₁ + Re x₂ ≤ 15/8`. -/
theorem mem_torusWithHole_iff_re (x : Circle × Circle) :
    x ∈ torusWithHole ↔ (x.1 : ℂ).re + (x.2 : ℂ).re ≤ 15 / 8 := by
  show 1 / 4 ≤ ‖(x.1 : ℂ) - 1‖ ^ 2 + ‖(x.2 : ℂ) - 1‖ ^ 2 ↔ _
  rw [norm_sq_coe_sub_one, norm_sq_coe_sub_one]
  constructor <;> intro h <;> linarith

/-- The rim of the hole belongs to the torus with a hole: the point `(7/8 + (√15/8) i, 1)`,
at distance exactly `1/2` from `(1, 1)`, is on it. -/
theorem circleHalfAway_one_mem_torusWithHole :
    (circleHalfAway, (1 : Circle)) ∈ torusWithHole := by
  rw [mem_torusWithHole_iff_re, re_circleHalfAway, Circle.coe_one, Complex.one_re]
  norm_num

/-- The hole has radius `1/2`: the point `(31/32 + (3√7/32) i, 1)`, at distance `1/4` from
`(1, 1)`, is in the hole. -/
theorem circleQuarterAway_one_not_mem_torusWithHole :
    (circleQuarterAway, (1 : Circle)) ∉ torusWithHole := by
  rw [mem_torusWithHole_iff_re, re_circleQuarterAway, Circle.coe_one, Complex.one_re]
  norm_num

/-- Both circles count: `(1, -1)` is on the torus with a hole. -/
theorem one_exp_pi_mem_torusWithHole : ((1 : Circle), Circle.exp Real.pi) ∈ torusWithHole := by
  rw [mem_torusWithHole_iff_re, re_exp_pi, Circle.coe_one, Complex.one_re]
  norm_num

/-- The torus with a hole is unchanged by the exchange of the two circles. -/
theorem swap_mem_torusWithHole_iff (x : Circle × Circle) :
    x.swap ∈ torusWithHole ↔ x ∈ torusWithHole := by
  rw [mem_torusWithHole_iff_re, mem_torusWithHole_iff_re, Prod.fst_swap, Prod.snd_swap, add_comm]

/-- The torus with a hole is closed in the torus: the open disc has been removed. -/
theorem isClosed_torusWithHole : IsClosed torusWithHole := by
  have hc : Continuous fun z : Circle => (z : ℂ) := continuous_subtype_val
  exact isClosed_le continuous_const
    ((((hc.comp continuous_fst).sub continuous_const).norm.pow 2).add
      (((hc.comp continuous_snd).sub continuous_const).norm.pow 2))

/-- The hole is a neighbourhood of `(1, 1)`: the torus with a hole misses an open set around
that point, so it is not dense in the torus. -/
theorem one_one_not_mem_closure_torusWithHole :
    ((1 : Circle), (1 : Circle)) ∉ closure torusWithHole := by
  rw [isClosed_torusWithHole.closure_eq]
  exact one_one_not_mem_torusWithHole

/-- The handle: `(0, 1/4, 1/2, 0)`, off the flat disc `x₂ = 0`, is on the standard model. -/
theorem handle_mem_standardTorusPiece :
    (!₂[0, 1 / 4, 1 / 2, 0] : EuclideanSpace ℝ (Fin 4)) ∈ standardTorusPiece := by
  refine ⟨?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;>
    simp only [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_one,
      Real.norm_eq_abs, sq_abs, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    norm_num only

/-- The hole: the centre `(1/2, 0, 0, 0)` of a removed disc of the flat disc is not on the model. -/
theorem hole_not_mem_standardTorusPiece :
    (!₂[1 / 2, 0, 0, 0] : EuclideanSpace ℝ (Fin 4)) ∉ standardTorusPiece := by
  rintro ⟨-, -, ⟨-, h⟩ | ⟨-, h⟩⟩ <;>
    simp only [Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one] at h <;>
    norm_num only [abs_of_pos] at h

/-- The boundary circle of the model is on the sphere: `(1, 0, 0, 0)` is on the model. -/
theorem boundary_mem_standardTorusPiece :
    (!₂[1, 0, 0, 0] : EuclideanSpace ℝ (Fin 4)) ∈ standardTorusPiece := by
  refine ⟨?_, ?_, Or.inl ⟨?_, ?_⟩⟩ <;>
    simp only [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_one,
      Real.norm_eq_abs, sq_abs, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val,
      Matrix.cons_val_zero, Matrix.cons_val_one, abs_one] <;>
    norm_num only

/-- In the ball the surface of a torus-stabilised cylinder is not the flat trace of `K × [0, 1]`:
some point of `S ∩ ball` has `x₂ ≠ 0` in the standard chart. -/
theorem TorusStabilizedCylinder.exists_mem_surface_ne_zero {L : INatOrientationData}
    {X : OrientedBasedLink} {p : X.link} (S : TorusStabilizedCylinder L X p) :
    ∃ x : S.ball, (x : S.W) ∈ S.surface ∧ (S.ballHomeo x : EuclideanSpace ℝ (Fin 4)) 2 ≠ 0 := by
  have h := handle_mem_standardTorusPiece
  refine ⟨S.ballHomeo.symm ⟨_, h.1⟩, ?_, ?_⟩
  · rw [S.mem_surface_iff, Homeomorph.apply_symm_apply]
    exact h
  · rw [Homeomorph.apply_symm_apply]
    simp only [Fin.isValue, Matrix.cons_val]
    norm_num only

end Basepoint

section PantsCobordism

/-- Off the flat trace: `(0, -1/4, 1/2, 0)` (`x₂ ≠ 0`) is on the standard saddle. -/
theorem mem_standardSaddle :
    (!₂[0, -1 / 4, 1 / 2, 0] : EuclideanSpace ℝ (Fin 4)) ∈ standardSaddle := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_one,
      Real.norm_eq_abs, sq_abs, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    norm_num only

/-- The saddle is not the product: `(0, 1/2, 0, 0)`, on the flat trace `x₂ = x₃ = 0` of `K × [0, 1]`
through the centre, is not on the standard saddle. -/
theorem not_mem_standardSaddle :
    (!₂[0, 1 / 2, 0, 0] : EuclideanSpace ℝ (Fin 4)) ∉ standardSaddle := by
  rintro ⟨-, -, h⟩
  simp only [Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  norm_num only at h

variable {L : INatOrientationData} {X₁ X₂ : OrientedBasedLink}

/-- In the ball the surface of a saddle cobordism is not the flat trace of `K × [0, 1]`: some point
of `S ∩ ball` has `x₂ ≠ 0` in the standard chart. -/
theorem BandSaddleCobordism.exists_mem_surface_ne_zero (S : BandSaddleCobordism L X₁ X₂) :
    ∃ x : S.ball, (x : S.W) ∈ S.surface ∧ (S.ballHomeo x : EuclideanSpace ℝ (Fin 4)) 2 ≠ 0 := by
  have h := mem_standardSaddle
  refine ⟨S.ballHomeo.symm ⟨_, h.1⟩, ?_, ?_⟩
  · rw [S.mem_surface_iff, Homeomorph.apply_symm_apply]
    exact h
  · rw [Homeomorph.apply_symm_apply]
    simp only [Fin.isValue, Matrix.cons_val]
    norm_num only

/-- The surface does not fill the ball: some point of the ball is off `S`. -/
theorem BandSaddleCobordism.exists_not_mem_surface (S : BandSaddleCobordism L X₁ X₂) :
    ∃ x : S.ball, (x : S.W) ∉ S.surface := by
  have h := not_mem_standardSaddle
  have h1 : (!₂[0, 1 / 2, 0, 0] : EuclideanSpace ℝ (Fin 4)) ∈ Metric.closedBall 0 1 := by
    simp only [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_one,
      Real.norm_eq_abs, sq_abs, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num only
  refine ⟨S.ballHomeo.symm ⟨_, h1⟩, ?_⟩
  rw [S.mem_surface_iff, Homeomorph.apply_symm_apply]
  exact h

/-- The saddle is not a death: `S ∩ ball` reaches below height `1/2` (the point `(0, -1/4, 1/2, 0)`
of the standard saddle, at height `7/16`). -/
theorem BandSaddleCobordism.exists_mem_surface_ball_lt_half (S : BandSaddleCobordism L X₁ X₂) :
    ∃ x : S.ball, (x : S.W) ∈ S.surface ∧ ((S.cyl x).2 : ℝ) < 1 / 2 := by
  have h := mem_standardSaddle
  refine ⟨S.ballHomeo.symm ⟨_, h.1⟩, ?_, ?_⟩
  · rw [S.mem_surface_iff, Homeomorph.apply_symm_apply]
    exact h
  · rw [S.height_eq, Homeomorph.apply_symm_apply]
    simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    norm_num only

/-- The saddle is not a birth: `S ∩ ball` reaches above height `1/2` (the point `(1/2, 1/4, 0, 0)`
of the standard saddle, at height `9/16`). -/
theorem BandSaddleCobordism.exists_mem_surface_ball_gt_half (S : BandSaddleCobordism L X₁ X₂) :
    ∃ x : S.ball, (x : S.W) ∈ S.surface ∧ 1 / 2 < ((S.cyl x).2 : ℝ) := by
  have h : (!₂[1 / 2, 1 / 4, 0, 0] : EuclideanSpace ℝ (Fin 4)) ∈ standardSaddle := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_one,
        Real.norm_eq_abs, sq_abs, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      norm_num only
  refine ⟨S.ballHomeo.symm ⟨_, h.1⟩, ?_, ?_⟩
  · rw [S.mem_surface_iff, Homeomorph.apply_symm_apply]
    exact h
  · rw [S.height_eq, Homeomorph.apply_symm_apply]
    simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    norm_num only

/-- A split pants raises the number of components. -/
theorem SplitPants.card_lt (P : SplitPants L X₁ X₂) :
    Nat.card (ConnectedComponents X₁.link) < Nat.card (ConnectedComponents X₂.link) := by
  rw [P.card_connectedComponents]
  exact Nat.lt_succ_self _

/-- A link has no split pants to itself (the cylinder is not one). -/
theorem SplitPants.isEmpty_self (X : OrientedBasedLink) : IsEmpty (SplitPants L X X) :=
  ⟨fun P => Nat.succ_ne_self _ P.card_connectedComponents.symm⟩

/-- A split pants `K₁ → K₂` is not a merge pants `K₁ → K₂`. -/
theorem SplitPants.isEmpty_mergePants (P : SplitPants L X₁ X₂) : IsEmpty (MergePants L X₁ X₂) :=
  ⟨fun Q => by
    have h₁ := P.card_connectedComponents
    have h₂ := Q.card_connectedComponents
    omega⟩

/-- A merge pants lowers the number of components. -/
theorem MergePants.card_lt (Q : MergePants L X₂ X₁) :
    Nat.card (ConnectedComponents X₁.link) < Nat.card (ConnectedComponents X₂.link) := by
  rw [Q.card_connectedComponents]
  exact Nat.lt_succ_self _

/-- A link has no merge pants to itself (the cylinder is not one). -/
theorem MergePants.isEmpty_self (X : OrientedBasedLink) : IsEmpty (MergePants L X X) :=
  ⟨fun Q => Nat.succ_ne_self _ Q.card_connectedComponents.symm⟩

/-- A merge pants `K₂ → K₁` is not a split pants `K₂ → K₁`. -/
theorem MergePants.isEmpty_splitPants (Q : MergePants L X₂ X₁) : IsEmpty (SplitPants L X₂ X₁) :=
  ⟨fun P => by
    have h₁ := P.card_connectedComponents
    have h₂ := Q.card_connectedComponents
    omega⟩

variable {I : SingularFloerData} {J : SingularInstantonFunctorW I} {F : NaturalData}
  {V : Type} [AddCommGroup V]

/-- `Φ₂ ∘ Δ = I^♮(Π) ∘ Φ₁`: `Δ` is the map of the split pants read through `Φ₁`, `Φ₂`. -/
theorem comp_pantsComultiplication (Φ : ReducedInstantonFunctorHat J F L)
    (P : SplitPants L X₁ X₂) (Φ₁ : V ≃ₗ[ℤ] (J.naturalObj F X₁.1).as)
    (Φ₂ : V ⊗[ℤ] V ≃ₗ[ℤ] (J.naturalObj F X₂.1).as) :
    Φ₂.toLinearMap ∘ₗ pantsComultiplication Φ P Φ₁ Φ₂ =
      (Φ.map P.toOrientedBasedLinkCobordism).hom.toIntLinearMap ∘ₗ Φ₁.toLinearMap :=
  LinearMap.ext fun x => by
    simp only [pantsComultiplication, LinearEquiv.comp_symm_assoc, LinearMap.coe_comp,
      LinearEquiv.coe_coe, Function.comp_apply]

/-- Agreement with Mathlib: `Δ` is `I^♮(Π)` transported by `LinearEquiv.arrowCongr Φ₁⁻¹ Φ₂⁻¹`. -/
theorem pantsComultiplication_eq_arrowCongr (Φ : ReducedInstantonFunctorHat J F L)
    (P : SplitPants L X₁ X₂) (Φ₁ : V ≃ₗ[ℤ] (J.naturalObj F X₁.1).as)
    (Φ₂ : V ⊗[ℤ] V ≃ₗ[ℤ] (J.naturalObj F X₂.1).as) :
    pantsComultiplication Φ P Φ₁ Φ₂ = LinearEquiv.arrowCongr Φ₁.symm Φ₂.symm
      (Φ.map P.toOrientedBasedLinkCobordism).hom.toIntLinearMap :=
  LinearMap.ext fun _ => rfl

/-- `Δ` changes sign with the `I^♮`-orientation of `Π`. -/
theorem pantsComultiplication_neg (Φ : ReducedInstantonFunctorHat J F L)
    (P : SplitPants L X₁ X₂) (Φ₁ : V ≃ₗ[ℤ] (J.naturalObj F X₁.1).as)
    (Φ₂ : V ⊗[ℤ] V ≃ₗ[ℤ] (J.naturalObj F X₂.1).as) :
    pantsComultiplication Φ { P with iOrientation := -P.iOrientation } Φ₁ Φ₂ =
      -pantsComultiplication Φ P Φ₁ Φ₂ := by
  have h := Φ.map_neg P.toOrientedBasedLinkCobordism
  refine LinearMap.ext fun x => ?_
  simp only [pantsComultiplication, LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.comp_apply, LinearMap.neg_apply]
  rw [← map_neg Φ₂.symm]
  exact congrArg Φ₂.symm (congrArg (fun h => h.hom (Φ₁ x)) h)

/-- `Δ` lifts the projective map of `Π`: `Φ₂ ∘ Δ ∘ Φ₁⁻¹` is, up to sign, the cobordism map
`J.naturalMap F Π` (it fails for `Δ := 0`). -/
theorem quotient_map_pantsComultiplication (Φ : ReducedInstantonFunctorHat J F L)
    (P : SplitPants L X₁ X₂) (Φ₁ : V ≃ₗ[ℤ] (J.naturalObj F X₁.1).as)
    (Φ₂ : V ⊗[ℤ] V ≃ₗ[ℤ] (J.naturalObj F X₂.1).as) :
    (CategoryTheory.Quotient.functor signRel).map (AddCommGrpCat.ofHom
      (Φ₂.toLinearMap ∘ₗ pantsComultiplication Φ P Φ₁ Φ₂ ∘ₗ Φ₁.symm.toLinearMap).toAddMonoidHom) =
      J.naturalMap F P.toBasedLinkCobordism := by
  rw [← Φ.map_lift P.toOrientedBasedLinkCobordism]
  congr 1
  ext x
  simp only [pantsComultiplication, AddCommGrpCat.hom_ofHom, LinearMap.toAddMonoidHom_coe,
    LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, LinearEquiv.apply_symm_apply]
  rfl

/-- `Φ₁ ∘ ∇ = I^♮(q) ∘ Φ₂`: `∇` is the map of the merge pants read through `Φ₁`, `Φ₂`. -/
theorem comp_pantsMultiplication (Φ : ReducedInstantonFunctorHat J F L)
    (Q : MergePants L X₂ X₁) (Φ₁ : V ≃ₗ[ℤ] (J.naturalObj F X₁.1).as)
    (Φ₂ : V ⊗[ℤ] V ≃ₗ[ℤ] (J.naturalObj F X₂.1).as) :
    Φ₁.toLinearMap ∘ₗ pantsMultiplication Φ Q Φ₁ Φ₂ =
      (Φ.map Q.toOrientedBasedLinkCobordism).hom.toIntLinearMap ∘ₗ Φ₂.toLinearMap :=
  LinearMap.ext fun x => by
    simp only [pantsMultiplication, LinearEquiv.comp_symm_assoc, LinearMap.coe_comp,
      LinearEquiv.coe_coe, Function.comp_apply]

/-- Agreement with Mathlib: `∇` is `I^♮(q)` transported by `LinearEquiv.arrowCongr Φ₂⁻¹ Φ₁⁻¹`. -/
theorem pantsMultiplication_eq_arrowCongr (Φ : ReducedInstantonFunctorHat J F L)
    (Q : MergePants L X₂ X₁) (Φ₁ : V ≃ₗ[ℤ] (J.naturalObj F X₁.1).as)
    (Φ₂ : V ⊗[ℤ] V ≃ₗ[ℤ] (J.naturalObj F X₂.1).as) :
    pantsMultiplication Φ Q Φ₁ Φ₂ = LinearEquiv.arrowCongr Φ₂.symm Φ₁.symm
      (Φ.map Q.toOrientedBasedLinkCobordism).hom.toIntLinearMap :=
  LinearMap.ext fun _ => rfl

/-- `∇` changes sign with the `I^♮`-orientation of `q`. -/
theorem pantsMultiplication_neg (Φ : ReducedInstantonFunctorHat J F L)
    (Q : MergePants L X₂ X₁) (Φ₁ : V ≃ₗ[ℤ] (J.naturalObj F X₁.1).as)
    (Φ₂ : V ⊗[ℤ] V ≃ₗ[ℤ] (J.naturalObj F X₂.1).as) :
    pantsMultiplication Φ { Q with iOrientation := -Q.iOrientation } Φ₁ Φ₂ =
      -pantsMultiplication Φ Q Φ₁ Φ₂ := by
  have h := Φ.map_neg Q.toOrientedBasedLinkCobordism
  refine LinearMap.ext fun x => ?_
  simp only [pantsMultiplication, LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.comp_apply, LinearMap.neg_apply]
  rw [← map_neg Φ₁.symm]
  exact congrArg Φ₁.symm (congrArg (fun h => h.hom (Φ₂ x)) h)

/-- `∇` lifts the projective map of `q`: `Φ₁ ∘ ∇ ∘ Φ₂⁻¹` is, up to sign, the cobordism map
`J.naturalMap F q` (it fails for `∇ := 0`). -/
theorem quotient_map_pantsMultiplication (Φ : ReducedInstantonFunctorHat J F L)
    (Q : MergePants L X₂ X₁) (Φ₁ : V ≃ₗ[ℤ] (J.naturalObj F X₁.1).as)
    (Φ₂ : V ⊗[ℤ] V ≃ₗ[ℤ] (J.naturalObj F X₂.1).as) :
    (CategoryTheory.Quotient.functor signRel).map (AddCommGrpCat.ofHom
      (Φ₁.toLinearMap ∘ₗ pantsMultiplication Φ Q Φ₁ Φ₂ ∘ₗ Φ₂.symm.toLinearMap).toAddMonoidHom) =
      J.naturalMap F Q.toBasedLinkCobordism := by
  rw [← Φ.map_lift Q.toOrientedBasedLinkCobordism]
  congr 1
  ext x
  simp only [pantsMultiplication, AddCommGrpCat.hom_ofHom, LinearMap.toAddMonoidHom_coe,
    LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, LinearEquiv.apply_symm_apply]
  rfl

end PantsCobordism

section Gluing

variable {Y Y₁' Y₀' : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [TopologicalSpace Y₁'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₁']
  [IsManifold (𝓡 3) ∞ Y₁'] [TopologicalSpace Y₀'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₀']
  [IsManifold (𝓡 3) ∞ Y₀'] {o₁ : HQFT.ManifoldOrientation (𝓡 3) (Y₁' ⊕ Y)}
  {o₀ : HQFT.ManifoldOrientation (𝓡 3) (Y₀' ⊕ Y)} {o₁' : HQFT.ManifoldOrientation (𝓡 3) Y₁'}
  {o₀' : HQFT.ManifoldOrientation (𝓡 3) Y₀'} {c : OrientedCobordism 3 o₁ o₀}
  {c' : OrientedCobordism 3 o₁' o₀'} {g : C(c.W, c'.W)} {S : Set c.W} {S' : Set c'.W}
  {Q : SO3Bundle ↥Sᶜ} {Q' : SO3Bundle ↥S'ᶜ}

/-- The gluing map identifies the incoming copy `incl(inl(inr y))` of `Y` with the outgoing copy
`incl(inr(inr y))`. -/
theorem OrientedCobordism.IsSelfGluing.apply_inl_inr_eq (h : c.IsSelfGluing c' g S S' Q Q')
    (y : Y) : g (c.incl (.inl (.inr y))) = g (c.incl (.inr (.inr y))) :=
  (h.2.2.2.2.2.2.1 _ _).2 (Or.inr ⟨y, Or.inl ⟨rfl, rfl⟩⟩)

/-- Gluing along the empty 3-manifold identifies nothing. -/
theorem OrientedCobordism.IsSelfGluing.injective_of_isEmpty [IsEmpty Y]
    (h : c.IsSelfGluing c' g S S' Q Q') : Function.Injective g := fun a b hab =>
  ((h.2.2.2.2.2.2.1 a b).1 hab).elim id fun ⟨y, _⟩ => isEmptyElim y

/-- The gluing map carries `S` into `S*`. -/
theorem OrientedCobordism.IsSelfGluing.mapsTo_surface (h : c.IsSelfGluing c' g S S' Q Q') :
    MapsTo g S S' := by
  rw [h.2.2.2.2.2.2.2.2.2.2.1]
  exact mapsTo_image g S

/-- The pullback of `φ* = 0` is `φ = 0`. -/
theorem selfGluingPhi_bot {W W' : Type} [TopologicalSpace W] [TopologicalSpace W']
    (g : C(W, W')) : selfGluingPhi g ⊥ = ⊥ :=
  AddSubgroup.map_bot _

open AlgebraicTopology in
/-- Pulling back along the identity `W → W` changes nothing: `φ = φ*` (excludes a `φ` that is
constantly `⊥` or `⊤`). -/
theorem selfGluingPhi_id {W : Type} [TopologicalSpace W]
    (φ : AddSubgroup (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of W) →+ ZMod 2)) :
    selfGluingPhi (ContinuousMap.id W) φ = φ := by
  have h : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom (ContinuousMap.id W)) = CategoryTheory.CategoryStruct.id _ := by
    rw [TopCat.ofHom_id, CategoryTheory.Functor.map_id]
  have hc : ∀ f : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of W) →+ ZMod 2,
      f.comp (LinearMap.id (R := ℤ)).toAddMonoidHom = f :=
    fun _ => AddMonoidHom.ext fun _ => rfl
  ext x
  simp only [selfGluingPhi, Cobordism.restrictPhi, AddSubgroup.mem_map, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk, h, ModuleCat.hom_id, hc, exists_eq_right]

end Gluing

section TorusProduct

/-- The arc is the product arc `x × [0, 1]` and misses the ball, whose interior holds `(p, 1/2)`:
so there is no torus-stabilised cylinder at the basepoint itself.
Catalogue: qt-con-degree-2-basepoint-operator-on-instanton-homology. -/
theorem isEmpty_torusStabilizedCylinder_basepoint (L : INatOrientationData)
    (X : OrientedBasedLink) :
    IsEmpty (TorusStabilizedCylinder L X ⟨X.basepoint, X.basepoint_mem⟩) := by
  refine ⟨fun S => ?_⟩
  let t : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have h1 : S.cyl.symm (X.basepoint, ⟨1 / 2, by norm_num, by norm_num⟩) = S.arc t := by
    rw [← S.cyl.symm_apply_apply (S.arc t), S.cyl_arc t]
  have h2 := interior_subset S.mem_interior_ball
  change S.cyl.symm (X.basepoint, ⟨1 / 2, by norm_num, by norm_num⟩) ∈ S.ball at h2
  rw [h1] at h2
  exact Set.disjoint_left.1 S.disjoint_range_arc h2 ⟨t, rfl⟩

/-- In the ball the surface leaves the product `K × [0, 1]`: the handle point
`(0, 1/4, 1/2, 0)` of the standard model is on the surface and off the product.
Catalogue: qt-con-degree-2-basepoint-operator-on-instanton-homology. -/
theorem TorusStabilizedCylinder.exists_mem_surface_not_mem_product {L : INatOrientationData}
    {X : OrientedBasedLink} {p : X.link} (S : TorusStabilizedCylinder L X p) :
    ∃ x : S.ball, (x : S.W) ∈ S.surface ∧ S.cyl x ∉ X.link ×ˢ univ := by
  have h := handle_mem_standardTorusPiece
  refine ⟨S.ballHomeo.symm ⟨_, h.1⟩, ?_, ?_⟩
  · rw [S.mem_surface_iff, Homeomorph.apply_symm_apply]
    exact h
  · rw [S.mem_product_iff, Homeomorph.apply_symm_apply]
    simp only [Fin.isValue, Matrix.cons_val]
    norm_num only
    exact fun h => h.1

end TorusProduct

end InstantonFloer
