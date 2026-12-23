/-
Tests for spin topological quantum field theories on bordisms with p₁-structure.
-/
import Canon.Bordism.SpinExtendedTQFT.Sanity
import Canon.Bordism.SpinP1Bordism.Sanity
import Canon.Bordism.SpinP1TQFT
import Canon.Lemmas.SpinTQFT.P1.Weights

/-!
# Tests for spin topological quantum field theories on bordisms with p₁-structure

* Examples: a spin theory on surfaces with Lagrangian subspaces and bordisms with weights, in which
  the weights do not matter, is a theory here: that of `n` colours, with `n` dimensions for every
  connected surface and the number `n` for every closed connected manifold, and that of cohomology,
  which has odd vectors.
* The numbers can see the p₁-structure: a spin theory in which a weight `n` acts by `exp (l n)` and
  a function `F` that obeys the exchange rule give a theory whose numbers are `exp (l F)` times the
  old ones.
* Every theory: the empty surface has an even line; dimensions multiply under disjoint union, and
  the even and the odd dimension are those of a graded tensor product; a surface and the reversed
  one have the same even and odd dimension; every product cylinder gives the identity; homotopies of
  the p₁-structure do not change the maps.
* Numbers of closed manifolds: a closed connected manifold with a spin structure and a p₁-structure
  has one number in every theory; a closed bordism multiplies vectors of the empty surface by its
  number, the empty cylinder has number one, and numbers multiply under gluing along the empty
  surface.
* The sign rule of Koszul: the exchange of two odd vectors changes the sign; a theory whose
  symmetries are the plain flips has no odd vectors, and the rule determines the grading.
* What is not a theory: planes, or zero spaces, on all surfaces; equal dimensions two for a surface
  and its sum with itself; the number zero for every closed bordism.
-/

noncomputable section

namespace BordismB.SpinP1TQFTSanity

open scoped Manifold ContDiff TensorProduct
open Module Manifold Manifold.OrientedFrameBundle SpinExtendedTQFTSanity

/-! ### Examples -/

/-- Where weights do not matter, the scalars of bordisms with p₁-structure may all be one. -/
def oneScalars : P1Scalars 1 where
  c _ _ _ := 1
  v _ _ _ _ := 1
  c_ne_zero _ _ _ := one_ne_zero
  v_ne_zero _ _ _ _ := one_ne_zero
  congr _ _ _ := rfl
  gluing _ := by rw [one_zpow, one_mul, one_mul]
  cylinder _ _ := rfl
  sum _ _ _ _ _ _ := by rw [one_mul, one_mul]
  sumAssoc _ _ _ _ _ _ := one_mul _
  emptySum _ _ := one_mul 1
  sumEmpty _ _ := one_mul 1
  sumComm _ _ _ _ := one_mul 1

/-- A Lagrangian subspace for every surface. -/
def lagrangian (S : ClosedOrientedManifold 2) : S.Lagr :=
  ⟨_, (SpinBordismSanity.exists_isLagrangianB S).choose_spec⟩

/-- A spin theory on surfaces with Lagrangian subspaces and bordisms with weights in which the
weights do not matter is a theory on bordisms with p₁-structure, which it forgets. -/
def forgetting (Z : SpinExtendedTQFT) (h : Z.IsWeightScalar 1) : SpinP1TQFT :=
  oneScalars.theory h lagrangian

/-- It has the numbers of the given theory. -/
theorem closedValue_forgetting (Z : SpinExtendedTQFT) (h : Z.IsWeightScalar 1)
    (X : SpinP1Bordism SpinP1Surface.empty SpinP1Surface.empty) :
    (forgetting Z h).closedValue X = Z.closedValue X.toSpinBordism 0 :=
  (oneScalars.closedValue_theory h lagrangian X).trans (one_mul (Z.closedValue X.toSpinBordism 0))

theorem isWeightScalar_colours (n : ℕ) : (SpinExtendedTQFTSanity.colours n).IsWeightScalar 1 :=
  fun _ _ _ k => by
    rw [one_zpow, one_smul]
    rfl

/-- The theory of `n` colours. -/
def colours (n : ℕ) : SpinP1TQFT :=
  forgetting _ (isWeightScalar_colours n)

/-- There are theories. -/
theorem nonempty_spinP1TQFT : Nonempty SpinP1TQFT :=
  ⟨colours 1⟩

/-- The theory of `n` colours has `n` dimensions for every connected surface. -/
theorem finrank_colours (n : ℕ) (S : SpinP1Surface) [ConnectedSpace S.manifold.carrier] :
    finrank ℂ ((colours n).space S) = n :=
  SpinExtendedTQFTSanity.finrank_colours n (S.ext (lagrangian S.manifold))

/-- Spaces need not be lines: two colours have a plane for the 2-sphere. -/
theorem exists_finrank_eq_two :
    ∃ (Z : SpinP1TQFT) (S : SpinP1Surface), finrank ℂ (Z.space S) = 2 :=
  have : ConnectedSpace SpinP1BordismSanity.sphere.manifold.carrier := connectedSpace_sphere 2
  ⟨colours 2, SpinP1BordismSanity.sphere, finrank_colours 2 _⟩

/-- The number of a closed connected manifold in the theory of `n` colours is `n`. -/
theorem closedValue_colours (n : ℕ)
    (X : SpinP1Bordism SpinP1Surface.empty SpinP1Surface.empty) [ConnectedSpace X.bordism.carrier] :
    (colours n).closedValue X = n :=
  have : ConnectedSpace X.toSpinBordism.toBordismB.carrier := ‹ConnectedSpace X.bordism.carrier›
  (closedValue_forgetting _ _ X).trans (SpinExtendedTQFTSanity.closedValue_colours n _ 0)

/-- The numbers need not be one: the 3-sphere with the p₁-structure of its quaternion framing has
the number `2` for two colours. -/
theorem exists_closedValue_sphere_eq_two (p₀ : OrientedFrameBundle (sphereOrientation 3)) :
    have := connectedSpace_sphere 3
    ∃ (Z : SpinP1TQFT) (σ : SpinStructureB (sphereOrientation 3) p₀)
      (X : SpinP1Bordism SpinP1Surface.empty SpinP1Surface.empty),
      X.IsClosedManifold σ (P1Lift.ofFraming isFraming_quatFrame) ∧ Z.closedValue X = 2 := by
  intro hS
  obtain ⟨σ, X, hX⟩ := SpinP1BordismSanity.exists_isClosedManifold_sphereThree p₀
  have : ConnectedSpace X.bordism.carrier := hX.1
  exact ⟨colours 2, σ, X, hX, by rw [closedValue_colours]; norm_num⟩

/-- The theory of cohomology: the exterior algebra of two copies of the complex cohomology of a
surface, graded by the parity of the degree. -/
def cohomology : SpinP1TQFT :=
  forgetting SpinExtendedTQFTSanity.cohomology fun _ _ _ k => by
    rw [one_zpow, one_smul]
    rfl

/-- **There are theories with odd vectors**: in that of cohomology every surface with points has
some. -/
theorem exists_odd_cohomology (S : SpinP1Surface) [Nonempty S.manifold.carrier] :
    ∃ x : cohomology.space S, x ≠ 0 ∧ cohomology.parity S x = -x :=
  SpinExtendedTQFTSanity.exists_odd_cohomology (S.ext (lagrangian S.manifold))

/-- **Theories that see the p₁-structure.** Let `F` be a function on closed bordisms with
p₁-structure that obeys the exchange rule, as minus a third of the Hirzebruch defect does by the
signature theorem. For every spin theory on extended surfaces in which a weight `n` acts by `exp (l
n)` there is a theory on bordisms with p₁-structure whose numbers are `exp (l F)` times those for
the weight zero. -/
theorem exists_theory_of_isExchangeInvariant
    {F : ∀ {M N : P1Surface}, P1Cobordism M N → ℝ} (hF : P1Cobordism.IsExchangeInvariant @F)
    (l : ℂ) (Z : SpinExtendedTQFT) (hZ : Z.IsWeightScalar (Complex.exp l)) :
    ∃ Y : SpinP1TQFT, ∀ X : SpinP1Bordism SpinP1Surface.empty SpinP1Surface.empty,
      Y.closedValue X = Complex.exp (l * F X.toP1Cobordism) * Z.closedValue X.toSpinBordism 0 := by
  obtain ⟨C, hC⟩ := P1Cobordism.exists_p1Scalars hF l
  exact ⟨C.theory hZ lagrangian, fun X => (C.closedValue_theory hZ lagrangian X).trans
    (congrArg (· * Z.closedValue X.toSpinBordism 0) (hC X.toP1Cobordism))⟩

/-- So two closed connected manifolds have different numbers in some theory if the difference of the
values of such a function, for the defect a third of an integer, is no integer. -/
theorem exists_closedValue_ne
    {F : ∀ {M N : P1Surface}, P1Cobordism M N → ℝ} (hF : P1Cobordism.IsExchangeInvariant @F)
    (X X' : SpinP1Bordism SpinP1Surface.empty SpinP1Surface.empty)
    [ConnectedSpace X.bordism.carrier] [ConnectedSpace X'.bordism.carrier]
    (h : ∀ n : ℤ, F X.toP1Cobordism - F X'.toP1Cobordism ≠ n) :
    ∃ Z : SpinP1TQFT, Z.closedValue X ≠ Z.closedValue X' := by
  obtain ⟨Y, hY⟩ := exists_theory_of_isExchangeInvariant hF (2 * Real.pi * Complex.I)
    (SpinExtendedTQFTSanity.colours 1)
    (by rw [Complex.exp_two_pi_mul_I]; exact isWeightScalar_colours 1)
  refine ⟨Y, fun e => ?_⟩
  have : ConnectedSpace X.toSpinBordism.toBordismB.carrier := ‹ConnectedSpace X.bordism.carrier›
  have : ConnectedSpace X'.toSpinBordism.toBordismB.carrier := ‹ConnectedSpace X'.bordism.carrier›
  have e' := (hY X).symm.trans (e.trans (hY X'))
  rw [SpinExtendedTQFTSanity.closedValue_colours 1 X.toSpinBordism,
    SpinExtendedTQFTSanity.closedValue_colours 1 X'.toSpinBordism, Nat.cast_one, mul_one, mul_one,
    Complex.exp_eq_exp_iff_exists_int] at e'
  obtain ⟨n, hn⟩ := e'
  have hn' : (F X.toP1Cobordism : ℂ) = F X'.toP1Cobordism + n :=
    mul_left_cancel₀ Complex.two_pi_I_ne_zero (hn.trans (by ring))
  exact h n (sub_eq_iff_eq_add'.2 (by exact_mod_cast hn'))

variable (Z : SpinP1TQFT)

/-! ### Every theory -/

/-- The empty surface has a line. -/
theorem finrank_empty : finrank ℂ (Z.space SpinP1Surface.empty) = 1 :=
  Z.unit.finrank_eq.trans (finrank_self ℂ)

/-- The line of the empty surface has no odd vector. -/
theorem eq_zero_of_odd_empty {x : Z.space SpinP1Surface.empty}
    (hx : Z.parity SpinP1Surface.empty x = -x) : x = 0 := by
  rw [Z.parity_empty] at hx
  have h2 : (2 : ℂ) • x = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.1 hx
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- Dimensions multiply under disjoint union. -/
theorem finrank_sum {S S' : SpinP1Surface} {σ α} (h : S.IsSum S' σ α) :
    finrank ℂ (Z.space ⟨S.manifold.sum S'.manifold, α, σ⟩) =
      finrank ℂ (Z.space S) * finrank ℂ (Z.space S') :=
  (Z.tensor S S' σ α h).finrank_eq.symm.trans finrank_tensorProduct

/-- **The graded law for disjoint unions**: the even part of the space of `S ⊔ S'` has the
dimension of the products of two even and of two odd vectors, the odd part that of the products of
vectors of different degrees. -/
theorem finrank_parts_sum {S S' : SpinP1Surface} {σ α} (h : S.IsSum S' σ α) :
    let d := fun (T : SpinP1Surface) (a : ZMod 2) =>
      finrank ℂ (Module.End.involutionGrading (Z.parity T) a)
    d ⟨S.manifold.sum S'.manifold, α, σ⟩ 0 = d S 0 * d S' 0 + d S 1 * d S' 1 ∧
      d ⟨S.manifold.sum S'.manifold, α, σ⟩ 1 = d S 0 * d S' 1 + d S 1 * d S' 0 := by
  set U : SpinP1Surface := ⟨S.manifold.sum S'.manifold, α, σ⟩ with hU
  have := Z.finiteDimensional S
  have := Z.finiteDimensional S'
  have := Z.finiteDimensional U
  let e := Z.tensor S S' σ α h
  have hd : finrank ℂ (Z.space U) = finrank ℂ (Z.space S) * finrank ℂ (Z.space S') :=
    finrank_sum Z h
  have ht : LinearMap.trace ℂ _ (Z.parity U) =
      LinearMap.trace ℂ _ (Z.parity S) * LinearMap.trace ℂ _ (Z.parity S') := by
    rw [← LinearMap.trace_tensorProduct', ← LinearMap.trace_conj' _ e]
    refine congrArg _ (LinearMap.ext fun v => ?_)
    obtain ⟨w, rfl⟩ := e.surjective v
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => exact (Z.tensor_parity S S' σ α h x y).symm
    | add a b ha hb => simp only [map_add, ha, hb]
  obtain ⟨a0, a1⟩ := finrank_involutionGrading (Z.parity_parity U)
  obtain ⟨b0, b1⟩ := finrank_involutionGrading (Z.parity_parity S)
  obtain ⟨c0, c1⟩ := finrank_involutionGrading (Z.parity_parity S')
  rw [hd, ht] at a0 a1
  push_cast at a0 a1
  constructor
  · refine Nat.cast_injective (R := ℂ) ?_
    push_cast
    linear_combination a0 / 2 -
      (b0 * 2 * (finrank ℂ (Module.End.involutionGrading (Z.parity S') 0) : ℂ) +
        (finrank ℂ (Z.space S) + LinearMap.trace ℂ _ (Z.parity S)) * c0) / 4 -
      (b1 * 2 * (finrank ℂ (Module.End.involutionGrading (Z.parity S') 1) : ℂ) +
        (finrank ℂ (Z.space S) - LinearMap.trace ℂ _ (Z.parity S)) * c1) / 4
  · refine Nat.cast_injective (R := ℂ) ?_
    push_cast
    linear_combination a1 / 2 -
      (b0 * 2 * (finrank ℂ (Module.End.involutionGrading (Z.parity S') 1) : ℂ) +
        (finrank ℂ (Z.space S) + LinearMap.trace ℂ _ (Z.parity S)) * c1) / 4 -
      (b1 * 2 * (finrank ℂ (Module.End.involutionGrading (Z.parity S') 0) : ℂ) +
        (finrank ℂ (Z.space S) - LinearMap.trace ℂ _ (Z.parity S)) * c0) / 4

/-- **Duality respects the parts**: the reversed surface, with the p₁-structure whose line is turned
around and some spin structure, has even and odd parts of the same dimensions. -/
theorem finrank_parts_reverse (S : SpinP1Surface) : ∃ σbar, ∀ a : ZMod 2,
    finrank ℂ (Module.End.involutionGrading
        (Z.parity ⟨S.manifold.reverse, S.p1Structure.reverse, σbar⟩) a) =
      finrank ℂ (Module.End.involutionGrading (Z.parity S) a) := by
  obtain ⟨σbar, αbar, σ, α, h, W, hW, hb⟩ := Z.isPerfPair_pairing S
  obtain rfl : αbar = S.p1Structure.reverse := P1Lift.ext_toFun (funext fun y => LinearMap.ext
    fun u => SpinP1BordismSanity.toFun_of_isEvaluation h hW y u)
  refine ⟨σbar, ?_⟩
  let T : SpinP1Surface := ⟨S.manifold.reverse, S.p1Structure.reverse, σbar⟩
  have := Z.finiteDimensional S
  have := Z.finiteDimensional T
  let e := LinearEquiv.ofBijective _ hb.bijective_left
  have he : ∀ y x, e (Z.parity T y) x = e y (Z.parity S x) := fun y x => by
    have key : ∀ y x, e (Z.parity T y) (Z.parity S x) = e y x := fun y x => by
      show Z.unit (Z.map _ (Z.tensor T S σ α h (Z.parity T y ⊗ₜ[ℂ] Z.parity S x))) =
        Z.unit (Z.map _ (Z.tensor T S σ α h (y ⊗ₜ[ℂ] x)))
      rw [Z.tensor_parity, Z.map_parity, Z.parity_empty]
    rw [← key (Z.parity T y) x, Z.parity_parity]
  have hd : finrank ℂ (Z.space T) = finrank ℂ (Z.space S) :=
    e.finrank_eq.trans Subspace.dual_finrank_eq
  have ht : LinearMap.trace ℂ _ (Z.parity T) = LinearMap.trace ℂ _ (Z.parity S) := by
    refine ((LinearMap.trace_conj' _ e).symm.trans (congrArg _ ?_)).trans
      (LinearMap.trace_transpose' (Z.parity S))
    refine LinearMap.ext fun v => LinearMap.ext fun x => ?_
    obtain ⟨y, rfl⟩ := e.surjective v
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    exact he y x
  obtain ⟨a0, a1⟩ := finrank_involutionGrading (Z.parity_parity T)
  obtain ⟨b0, b1⟩ := finrank_involutionGrading (Z.parity_parity S)
  rw [hd, ht] at a0 a1
  intro a
  refine Nat.cast_injective (R := ℂ) (mul_left_cancel₀ (two_ne_zero' ℂ) ?_)
  rcases (by clear * -; revert a; decide : a = 0 ∨ a = 1) with rfl | rfl
  · exact a0.trans b0.symm
  · exact a1.trans b1.symm

/-- Every product cylinder gives the identity. -/
theorem map_of_isMappingCylinder {S : SpinP1Surface} {W : SpinP1Bordism S S}
    (hW : W.IsMappingCylinder (Diffeomorph.refl _ _ _) (preserves_refl S.manifold)) :
    Z.map W = LinearMap.id := by
  obtain ⟨W', hW', h⟩ := Z.map_cylinder S
  rw [← h]
  exact Z.map_congr _ _ (SpinP1BordismSanity.equiv_of_isMappingCylinder hW hW')

/-- A homotopy of the p₁-structure relative to the ends does not change the map. -/
theorem map_eq_of_homotopic {S T : SpinP1Surface} (W : SpinP1Bordism S T)
    {β : P1Lift W.bordism.orientation 0} (h : W.p1Structure.Homotopic β) (h₀ h₁) :
    Z.map W = Z.map ⟨W.bordism, β, h₀, h₁, W.spin, W.spin_inCollar, W.spin_outCollar⟩ :=
  Z.map_congr _ _ (SpinP1BordismSanity.equiv_of_homotopic W h h₀ h₁)

/-- A closed bordism multiplies the vectors of the empty surface by its number. -/
theorem map_closed_apply (X : SpinP1Bordism SpinP1Surface.empty SpinP1Surface.empty)
    (x : Z.space SpinP1Surface.empty) : Z.map X x = Z.closedValue X • x := by
  have hx : x = Z.unit x • Z.unit.symm 1 := by
    rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
  refine Z.unit.injective ?_
  conv_lhs => rw [hx, map_smul, map_smul]
  rw [map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  rfl

/-- The empty cylinder has the number one. -/
theorem closedValue_eq_one_of_isMappingCylinder
    {X : SpinP1Bordism SpinP1Surface.empty SpinP1Surface.empty}
    (hX : X.IsMappingCylinder (Diffeomorph.refl _ _ _) (preserves_refl _)) :
    Z.closedValue X = 1 := by
  show Z.unit (Z.map X (Z.unit.symm 1)) = 1
  rw [map_of_isMappingCylinder Z hX, LinearMap.id_apply, LinearEquiv.apply_symm_apply]

/-- Numbers multiply under gluing along the empty surface. -/
theorem closedValue_mul (X₁ X₂ X : SpinP1Bordism SpinP1Surface.empty SpinP1Surface.empty) {j₁ j₂}
    (h : X₁.IsGluing X₂ X j₁ j₂) :
    Z.closedValue X = Z.closedValue X₁ * Z.closedValue X₂ := by
  show Z.unit (Z.map X (Z.unit.symm 1)) = _
  rw [Z.map_gluing X₁ X₂ X j₁ j₂ h, LinearMap.comp_apply, map_closed_apply Z X₁, map_smul,
    map_smul, smul_eq_mul]
  rfl

/-- A closed manifold with a spin structure and a p₁-structure has one number in every theory. -/
theorem closedValue_eq_of_isClosedManifold {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] [ConnectedSpace M]
    {o : Manifold.Orientation (𝓡 3) M} {p₀ : OrientedFrameBundle o} {σ : SpinStructureB o p₀}
    {α : P1Lift o 0} {X X' : SpinP1Bordism SpinP1Surface.empty SpinP1Surface.empty}
    (h : X.IsClosedManifold σ α) (h' : X'.IsClosedManifold σ α) :
    Z.closedValue X = Z.closedValue X' :=
  congrArg (fun f => Z.unit (f (Z.unit.symm 1)))
    (Z.map_congr X X' (SpinP1BordismSanity.equiv_of_isClosedManifold h h'))

/-! ### The sign rule -/

/-- The exchange of two odd vectors changes the sign. -/
theorem exchange_of_odd {S S' : SpinP1Surface} {σ α} (h : S.IsSum S' σ α) {σ' α'}
    (h' : S'.IsSum S σ' α') {W : SpinP1Bordism ⟨_, α, σ⟩ ⟨_, α', σ'⟩}
    (hW : W.IsMappingCylinder (ClosedOrientedManifold.sumComm S.manifold S'.manifold)
      (ClosedOrientedManifold.preserves_sumComm S.manifold S'.manifold)) {x : Z.space S}
    {y : Z.space S'} (hx : Z.parity S x = -x) (hy : Z.parity S' y = -y) :
    Z.map W (Z.tensor S S' σ α h (x ⊗ₜ[ℂ] y)) = -Z.tensor S' S σ' α' h' (y ⊗ₜ[ℂ] x) := by
  obtain ⟨W', hW', hs⟩ := Z.map_braiding S S' σ α h σ' α' h'
  rw [Z.map_congr W W' (SpinP1BordismSanity.equiv_of_isMappingCylinder hW hW'),
    hs 1 1 x y (by simpa [Module.End.involutionGrading, ZMod.val_one] using hx)
      (by simpa [Module.End.involutionGrading, ZMod.val_one] using hy)]
  norm_num [ZMod.val_one]

/-- **Odd vectors anticommute**: in the theory of cohomology there is a vector `x ≠ 0` of the
2-sphere for which the exchange of two copies of the sphere sends `x ⊗ x` to `-(x ⊗ x)`. -/
theorem exists_exchange_eq_neg : ∃ (Z : SpinP1TQFT) (S : SpinP1Surface) (x : Z.space S) (σ : _)
    (α : _) (h : S.IsSum S σ α), x ≠ 0 ∧ Z.parity S x = -x ∧
      ∀ W : SpinP1Bordism ⟨S.manifold.sum S.manifold, α, σ⟩ ⟨S.manifold.sum S.manifold, α, σ⟩,
        W.IsMappingCylinder (ClosedOrientedManifold.sumComm S.manifold S.manifold)
            (ClosedOrientedManifold.preserves_sumComm S.manifold S.manifold) →
          Z.map W (Z.tensor S S σ α h (x ⊗ₜ[ℂ] x)) = -Z.tensor S S σ α h (x ⊗ₜ[ℂ] x) := by
  have : Nonempty SpinP1BordismSanity.sphere.manifold.carrier :=
    (connectedSpace_sphere 2).toNonempty
  obtain ⟨x, hx, hp⟩ := exists_odd_cohomology SpinP1BordismSanity.sphere
  obtain ⟨⟨σ, α⟩, h, -⟩ := SpinP1BordismSanity.existsUnique_isSum SpinP1BordismSanity.sphere
    SpinP1BordismSanity.sphere
  exact ⟨cohomology, _, x, σ, α, h, hx, hp, fun W hW => exchange_of_odd cohomology h h hW hp hp⟩

/-- A theory whose symmetries on every sum of a surface with itself are
the plain flips has no odd vectors. -/
theorem parity_eq_id_of_flip (S : SpinP1Surface)
    (hflip : ∀ σ α (h : S.IsSum S σ α) (W : SpinP1Bordism ⟨_, α, σ⟩ ⟨_, α, σ⟩),
      W.IsMappingCylinder (ClosedOrientedManifold.sumComm S.manifold S.manifold)
          (ClosedOrientedManifold.preserves_sumComm S.manifold S.manifold) →
        ∀ x : Z.space S, Z.map W (Z.tensor S S σ α h (x ⊗ₜ[ℂ] x)) = Z.tensor S S σ α h (x ⊗ₜ[ℂ] x))
    (x : Z.space S) : Z.parity S x = x := by
  obtain ⟨⟨σ, α⟩, h, -⟩ := SpinP1BordismSanity.existsUnique_isSum S S
  obtain ⟨W, hW, hs⟩ := Z.map_braiding S S σ α h σ α h
  have hodd : x - Z.parity S x ∈ Module.End.involutionGrading (Z.parity S) 1 := by
    simp [Module.End.involutionGrading, Z.parity_parity, ZMod.val_one]
  set y := x - Z.parity S x with hy
  have e : Z.tensor S S σ α h (y ⊗ₜ[ℂ] y) = (-1 : ℂ) • Z.tensor S S σ α h (y ⊗ₜ[ℂ] y) := by
    refine ((hflip σ α h W hW y).symm.trans (hs 1 1 y y hodd hodd)).trans ?_
    norm_num [ZMod.val_one]
  rw [← map_smul] at e
  have e' : y ⊗ₜ[ℂ] y = 0 := by
    have e₁ := (Z.tensor S S σ α h).injective e
    have e₂ : (2 : ℂ) • (y ⊗ₜ[ℂ] y) = 0 := by
      rw [two_smul]
      refine eq_neg_iff_add_eq_zero.1 (e₁.trans ?_)
      rw [neg_one_smul]
    exact (smul_eq_zero.1 e₂).resolve_left two_ne_zero
  have hy0 : y = 0 := by
    by_contra hne
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℂ hne
    have := congrArg (TensorProduct.lift (LinearMap.mul ℂ ℂ ∘ₗ f |>.compl₂ f)) e'
    simp at this
    exact hf this
  exact (sub_eq_zero.1 hy0).symm

/-- **The grading is determined by the rest of the theory**: an involution of the space of a surface
for which the exchange of two copies of the surface obeys the sign rule is the parity. -/
theorem eq_parity_of_signRule (S : SpinP1Surface) (T : Z.space S →ₗ[ℂ] Z.space S)
    (hT : ∀ x, T (T x) = x)
    (hs : ∀ σ α (h : S.IsSum S σ α) (W : SpinP1Bordism ⟨_, α, σ⟩ ⟨_, α, σ⟩),
      W.IsMappingCylinder (ClosedOrientedManifold.sumComm S.manifold S.manifold)
          (ClosedOrientedManifold.preserves_sumComm S.manifold S.manifold) →
        ∀ (a b : ZMod 2) (x y : Z.space S), x ∈ Module.End.involutionGrading T a →
          y ∈ Module.End.involutionGrading T b →
            Z.map W (Z.tensor S S σ α h (x ⊗ₜ[ℂ] y)) =
              (-1 : ℂ) ^ (a.val * b.val) • Z.tensor S S σ α h (y ⊗ₜ[ℂ] x)) :
    T = Z.parity S := by
  obtain ⟨⟨σ, α⟩, h, -⟩ := SpinP1BordismSanity.existsUnique_isSum S S
  obtain ⟨W, hW, hb⟩ := Z.map_braiding S S σ α h σ α h
  refine eq_of_signRule (Z.parity_parity S) hT (τ := (Z.tensor S S σ α h).symm.toLinearMap ∘ₗ
    Z.map W ∘ₗ (Z.tensor S S σ α h).toLinearMap) (fun a b x y hx hy => ?_) fun a b x y hx hy => ?_
  · exact (LinearEquiv.symm_apply_eq _).2 ((hb a b x y hx hy).trans (map_smul _ _ _).symm)
  · exact (LinearEquiv.symm_apply_eq _).2 ((hs σ α h W hW a b x y hx hy).trans
      (map_smul _ _ _).symm)

/-! ### What is not a theory -/

/-- Planes on all surfaces make no theory: the empty surface has a line. -/
theorem not_exists_theory_finrank_eq_two :
    ¬ ∃ Z : SpinP1TQFT, ∀ S : SpinP1Surface, finrank ℂ (Z.space S) = 2 := fun ⟨Z, h⟩ => by
  have := (h SpinP1Surface.empty).symm.trans (finrank_empty Z)
  omega

/-- Zero spaces on all surfaces make no theory. -/
theorem not_exists_theory_subsingleton :
    ¬ ∃ Z : SpinP1TQFT, ∀ S : SpinP1Surface, Subsingleton (Z.space S) := fun ⟨Z, h⟩ =>
  one_ne_zero (α := ℂ) ((Z.unit.toEquiv.subsingleton_congr.1 (h _)).elim 1 0)

/-- A surface and its sum with itself cannot both have planes. -/
theorem not_exists_theory_finrank_sum_eq {S : SpinP1Surface} {σ α} (h : S.IsSum S σ α) :
    ¬ ∃ Z : SpinP1TQFT, finrank ℂ (Z.space S) = 2 ∧
      finrank ℂ (Z.space ⟨S.manifold.sum S.manifold, α, σ⟩) = 2 := by
  rintro ⟨Z, h₁, h₂⟩
  rw [finrank_sum Z h, h₁] at h₂
  omega

/-- The number zero on every closed bordism makes no theory: the empty cylinder has number one. -/
theorem not_exists_theory_closedValue_eq_zero :
    ¬ ∃ Z : SpinP1TQFT, ∀ X, Z.closedValue X = 0 := by
  rintro ⟨Z, h⟩
  obtain ⟨X, hX⟩ := SpinP1BordismSanity.exists_cylinder SpinP1Surface.empty (preserves_refl _)
  exact one_ne_zero ((closedValue_eq_one_of_isMappingCylinder Z hX).symm.trans (h X))

end BordismB.SpinP1TQFTSanity

end
