/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ConjugationTwisting.PushforwardFromOne
import Canon.Lemmas.LowDimensionalTopology.FHT.Conclusion
import Canon.Lemmas.KTheory.FHT.FinitePontryagin
import Canon.Lemmas.KTheory.FHT.PontryaginExists
import Canon.Lemmas.KTheory.FHT.PontryaginRing
import Canon.Lemmas.KTheory.FHT.TripleProducts
import Canon.Lemmas.KTheory.PlaneSpinors
import Canon.Lemmas.KTheory.PushForward.Opposite
import Canon.Lemmas.KTheory.Spinors.SizeOne
import Canon.Lemmas.FurtherNotions.MultiplicationIso.Cyclic
import Canon.Lemmas.FurtherNotions.MultiplicationIso.TripleProducts
import Canon.Lemmas.FurtherNotions.MultiplicationIso.Untwisted
import Canon.Lemmas.QuantisationTheory.SurfaceCorrespondence.SignsDisc
import Canon.Lemmas.Verlinde.Numbers

/-!
# Tests for `Canon.KTheory.ConjugationTwisting.PontryaginProduct`

The tube: the projection on the Lie algebra is the identity there and orthogonal, and the tubes of
small radius are open embeddings.

Triple products: every isomorphism over the multiplication of a simply connected group is compatible
with them, and for a discrete commutative group this is the cocycle law.

The product: two classes have exactly one, for every compact group; it is biadditive, changes its
sign with the orientation and takes the push-forwards of two representations to that of their tensor
product. For a finite group it is the convolution of the ranks, and for the trivial group the product
of integers. There is none in other degrees than the dimension, and none through an isomorphism that
is not compatible with triple products. For the twistings of a simply connected group of a shifted
level it is associative and commutative, does not depend on the isomorphism over the multiplication
and has the push-forward of the trivial representation as unit.
-/

noncomputable section

open Topology KTheory ConjugationTwisting CompactOperatorBundle
open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace KTheory.PontryaginProductTests

/-- Opposite spinors and the opposite class give the same product with the Thom class. -/
theorem isThomImage_opposite {G V X Y H P : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V] {q : V → ℝ}
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [TopologicalSpace Y] [MulAction G Y]
    [ContinuousSMul G Y] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G X H P}
    {f : EquivariantMap G Y X} {S : SpinorModule G V q} {x : equivariantK0 (τ.pullback f).action}
    {z : equivariantK0 (τ.pullback (compFst (V := V) f)).action} (h : τ.IsThomImage f S x z) :
    τ.IsThomImage f S.opposite (-x) z := by
  have h := Pairing.IsProduct.neg_left (Pairing.IsProduct.neg_right h)
  rw [neg_neg, ← S.thomClass_opposite] at h
  exact h

/-! ### Triple products -/

section associative

variable {G H P : Type} [TopologicalSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] [TopologicalSpace P]

/-- **On a compact, simply connected group every isomorphism over the multiplication is compatible
with triple products.** -/
theorem isAssociative_of_simplyConnectedSpace [Group G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SimplyConnectedSpace G] [LocallyPathConnectedSpace G] [MulAction G P]
    {τ : CompactOperatorBundle G (Conjugation G) H P} (μ : MultiplicationIso τ) :
    μ.IsAssociative :=
  μ.isAssociative

/-- Without a twisting the product of scalars is compatible with triple products. -/
theorem isAssociative_untwisted (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    (FurtherNotions.MultiplicationIso.untwisted G).IsAssociative := by
  refine ⟨fun _ _ _ => 1, fun _ => continuous_const, fun p q r => ?_, fun p q r u v w => ?_,
    fun _ _ _ _ => rfl⟩
  · exact (act_one _ _).trans
      (Prod.ext (congrArg Conjugation.mk (mul_assoc p.1.out q.1.out r.1.out)) rfl)
  · exact (mul_one _).trans ((mul_assoc _ _ _).trans (one_mul _).symm)

variable [CommGroup G] [IsTopologicalGroup G] [DiscreteTopology G] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) H P}

/-- **On a discrete commutative group the condition is the cocycle law** for the lines `K_{x,y}`:
the characters `k x y` by which the product of frames over `x` and `y` compares the tensor product
of two representations with that over `x y`. -/
theorem isAssociative_iff_cocycle {μ : MultiplicationIso τ} {p : G → P}
    {π : G → G →* unitary (H →L[ℂ] H)} {w : G → G → unitary (H →L[ℂ] H)}
    {k : G → G → G → UnitAddCircle} (hp : ∀ x, τ.proj (p x) = Conjugation.mk x)
    (hπ : ∀ g x, g • p x = τ.act (p x) (π x g))
    (hw : ∀ x y, μ.frame (p x) (p y) = τ.act (p (x * y)) (w x y))
    (hk : ∀ x y g, (w x y : H →L[ℂ] H) * (μ.left (π x g) * μ.right (π y g)) =
      (AddCircle.toCircle (k x y g) : ℂ) • ((π (x * y) g : H →L[ℂ] H) * w x y)) :
    μ.IsAssociative ↔ ∀ x y z g, k x y g + k (x * y) z g = k y z g + k x (y * z) g :=
  FurtherNotions.MultiplicationIso.HasLines.exists_invariant_iff ⟨p, π, w, hp, hπ, hw, hk⟩

end associative

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

/-! ### The tube and the product -/

section tube

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)} {d : ℕ}

/-- The projection is the identity on the Lie algebra. -/
theorem lieProjection_out (X : AdjointSpace G) : lieProjection G X.out = X :=
  FurtherNotions.PontryaginProduct.lieProjection_out X

/-- The difference of a matrix and its projection is orthogonal to the Lie algebra: it has
`Re tr (Bᴴ (A - π A)) = 0` for the `B` in the Lie algebra. -/
theorem re_trace_lieProjection (A : MatrixConj G) (B : AdjointSpace G) :
    (Matrix.trace (B.out.outᴴ * (A.out - (lieProjection G A).out.out))).re = 0 := by
  have h := Submodule.starProjection_inner_eq_zero (entries A) (entries B.out)
    (Submodule.mem_map_of_mem (f := (entries (G := G)).toLinearMap) B.2)
  rw [real_inner_comm, PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_comm] at h
  rw [Matrix.trace, Complex.re_sum, ← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.inner, mul_comm]
  rfl

/-- **The tubes of small radius are open embeddings.** -/
theorem eventually_isOpenEmbedding_mulTube [CompactSpace G] :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), IsOpenEmbedding (mulTube (G := G) (d := d) δ).1 := by
  obtain ⟨δ₀, hδ₀, h⟩ :=
    FurtherNotions.PontryaginProduct.exists_isOpenEmbedding_mulTube (G := G) (d := d)
  filter_upwards [Ioc_mem_nhdsGT hδ₀] with δ hδ using h δ hδ.1 hδ.2

variable [CompactSpace G] {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) H P} {μ : MultiplicationIso τ}
  {S : SpinOrientation G d} {a a' b b' y y' : τ.TwistedKDegree d}

/-- **Two classes have exactly one Pontryagin product**, for every compact group and every
isomorphism over the multiplication that is compatible with triple products. -/
theorem existsUnique_isPontryaginProduct (hμ : μ.IsAssociative)
    (hd : d = Module.finrank ℝ (AdjointSpace G)) (S : SpinOrientation G d)
    (a b : τ.TwistedKDegree d) : ∃! y, IsPontryaginProduct τ μ S a b y :=
  ConjugationTwisting.existsUnique_isPontryaginProduct hμ hd S a b

/-- **The product is additive in the first factor.** -/
theorem isPontryaginProduct_add_left (h : IsPontryaginProduct τ μ S a b y)
    (h' : IsPontryaginProduct τ μ S a' b y') : IsPontryaginProduct τ μ S (a + a') b (y + y') := by
  have hμ := h.1
  have hd := h.2.1
  rw [FurtherNotions.PontryaginProduct.isPontryaginProduct_iff hμ hd] at *
  exact h.add_left h'

/-- **The product is additive in the second factor.** -/
theorem isPontryaginProduct_add_right (h : IsPontryaginProduct τ μ S a b y)
    (h' : IsPontryaginProduct τ μ S a b' y') : IsPontryaginProduct τ μ S a (b + b') (y + y') := by
  have hμ := h.1
  have hd := h.2.1
  rw [FurtherNotions.PontryaginProduct.isPontryaginProduct_iff hμ hd] at *
  exact h.add_right h'

/-- **Opposite spinors of the Lie algebra give the opposite product.** -/
theorem isPontryaginProduct_opposite (h : IsPontryaginProduct τ μ S a b y) :
    IsPontryaginProduct τ μ ⟨S.lie.opposite, S.matrices⟩ a b (-y) := by
  have hμ := h.1
  have hd := h.2.1
  rw [FurtherNotions.PontryaginProduct.isPontryaginProduct_iff hμ hd] at *
  exact h.elim fun π h => h.elim fun j h => h.elim fun hj h => h.elim fun hX h =>
    h.elim fun ab h => h.elim fun abB h => h.elim fun yB h => h.elim fun z h =>
      ⟨π, j, hj, hX, ab, abB, -yB, z, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
        Pairing.IsProduct.neg_left h.2.2.2.2.2.1, isThomImage_opposite h.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2⟩

/-- **The push-forward from the identity takes tensor products to Pontryagin products**, for every
compact group. -/
theorem isPontryaginProduct_tensor (hμ : μ.IsAssociative)
    (hd : d = Module.finrank ℝ (AdjointSpace G)) {k l m : ℕ} {V : G →* Matrix (Fin k) (Fin k) ℂ}
    {W : G →* Matrix (Fin l) (Fin l) ℂ} {U : G →* Matrix (Fin m) (Fin m) ℂ}
    (ha : IsPushforwardFromOne μ S V a) (hb : IsPushforwardFromOne μ S W b)
    (hy : IsPushforwardFromOne μ S U y)
    (h : ∀ g, (U g).trace = (V g).trace * (W g).trace) : IsPontryaginProduct τ μ S a b y :=
  isPontryaginProduct_of_isPushforwardFromOne hμ hd ha hb hy h

end tube

/-! ### Finite groups -/

section finite

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [Fintype G] {P : Type*} [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) ℂ P} {μ : MultiplicationIso τ}
  {S : SpinOrientation G 0} {a b y : τ.TwistedKDegree 0}

/-- **The product of a finite group is the convolution of the ranks**, up to the sign of the
spinors: at `h` it has the sum of the products of the rank of `a` at `g` and that of `b` at `g⁻¹ h`.
-/
theorem rankAt_isPontryaginProduct (h : IsPontryaginProduct τ μ S a b y) (k : Fin (2 ^ S.lie.m))
    {r s : G → ℂ} (ha : ∀ p, (τ.suspension 0).rankAt p a.1 = r p.1.1.1.out)
    (hb : ∀ p, (τ.suspension 0).rankAt p b.1 = s p.1.1.1.out)
    (p : τ.PullbackFrames (EquivariantMap.fst :
      EquivariantMap G (Suspended G (Conjugation G) 0) (Conjugation G))) :
    (τ.suspension 0).rankAt p y.1 =
      (if S.lie.even k then 1 else -1) * ∑ g, r g * s (g⁻¹ * p.1.1.1.out) :=
  h.rankAt_eq_of_finite k ha hb p

end finite

section trivialGroup

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [Subsingleton G] {d : ℕ} {P : Type*} [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) ℂ P} {μ : MultiplicationIso τ}
  {S : SpinOrientation G d} {a b y z : τ.TwistedKDegree d}

/-- **The products of the trivial group are those of the integers**: two classes have as product the
one class whose rank is the product of their ranks, up to the sign of the spinors. -/
theorem eq_iff_rankAt_eq_mul (h : IsPontryaginProduct τ μ S a b y) (k : Fin (2 ^ S.lie.m)) :
    z = y ↔ ∀ p, (τ.suspension d).rankAt p z.1 = (if S.lie.even k then 1 else -1) *
      ((τ.suspension d).rankAt p a.1 * (τ.suspension d).rankAt p b.1) := by
  have := Fintype.ofFinite G
  have := QuantisationTheory.SurfaceCorrespondence.subsingleton_adjointSpace_of_finite (G := G)
  have hd : d = Module.finrank ℝ (AdjointSpace G) := h.2.1
  have hd : d = 0 := hd.trans Module.finrank_zero_of_subsingleton
  subst hd
  have : Subsingleton (Suspended G (Conjugation G) 0) := ⟨fun x y => Prod.ext
    (Subsingleton.elim (α := G) _ _) (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _)⟩
  have hr : ∀ (x : τ.TwistedKDegree 0) p q,
      (τ.suspension 0).rankAt p x.1 = (τ.suspension 0).rankAt q x.1 := fun x p q =>
    DFunLike.congr_fun (rankAt_eq_of_proj_eq (Subsingleton.elim _ _)) x.1
  have hy : ∀ p, (τ.suspension 0).rankAt p y.1 = (if S.lie.even k then 1 else -1) *
      ((τ.suspension 0).rankAt p a.1 * (τ.suspension 0).rankAt p b.1) := fun p =>
    (h.rankAt_eq_of_finite k (r := fun _ => (τ.suspension 0).rankAt p a.1)
      (s := fun _ => (τ.suspension 0).rankAt p b.1) (fun q => hr a q p) (fun q => hr b q p) p).trans
        (congrArg _ (Fintype.sum_subsingleton _ (1 : G)))
  refine ⟨fun e => e ▸ hy, fun hz => Subtype.ext (sub_eq_zero.1 ?_)⟩
  have : Finite (Suspended G (Conjugation G) 0) := inferInstance
  have : DiscreteTopology (Suspended G (Conjugation G) 0) := inferInstance
  refine (τ.suspension 0).eq_zero_of_rankAt ?_ fun p => ?_
  · exact (map_sub _ _ _).trans ((congrArg₂ (· - ·) z.2 y.2).trans (sub_zero _))
  · exact (map_sub _ _ _).trans (sub_eq_zero.2 ((hz p).trans (hy p).symm))

end trivialGroup

/-! ### Pairs of classes without a product -/

section signs

open QuantisationTheory.SurfaceCorrespondence

/-- **Non-example.**  Some isomorphism over the multiplication of the group of two signs is not
compatible with triple products, and gives no products. -/
theorem exists_forall_not_isPontryaginProduct :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (_ : Nontrivial H) (P : Type) (_ : TopologicalSpace P) (_ : MulAction signMatrices P)
      (τ : CompactOperatorBundle signMatrices (Conjugation signMatrices) H P)
      (μ : MultiplicationIso τ),
      ∀ (S : SpinOrientation signMatrices 0) (a b y : τ.TwistedKDegree 0),
        ¬ IsPontryaginProduct τ μ S a b y := by
  classical
  let _ : CommGroup signMatrices := { (inferInstance : Group signMatrices) with
    mul_comm := by
      rintro ⟨a, rfl | rfl⟩ ⟨b, rfl | rfl⟩ <;> exact Subtype.ext (by simp) }
  have hsq : minusOne * minusOne = 1 := Subtype.ext (by simp [minusOne])
  have htwo : ((1 / 2 : ℝ) : UnitAddCircle) + ((1 / 2 : ℝ) : UnitAddCircle) = 0 := by
    rw [← AddCircle.coe_add, add_halves]
    exact AddCircle.coe_period 1
  have hne : ((1 / 2 : ℝ) : UnitAddCircle) ≠ 0 := fun h => by
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff 1).1 h
    rw [zsmul_one, eq_div_iff two_ne_zero] at hm
    have : m * 2 = 1 := by exact_mod_cast hm
    omega
  have hcases : ∀ g : signMatrices, g = 1 ∨ g = minusOne := by
    rintro ⟨g, rfl | rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  -- the line over `(1, -1)` is the sign, the other ones are trivial
  let k : signMatrices → signMatrices → signMatrices → UnitAddCircle := fun x y g =>
    if x = 1 ∧ y = minusOne ∧ g = minusOne then ((1 / 2 : ℝ) : UnitAddCircle) else 0
  obtain ⟨H, _, _, _, _, P, _, _, τ, μ, hμ⟩ :=
    FurtherNotions.MultiplicationIso.exists_hasLines (k := k) fun x y g h => by
      by_cases hxy : x = 1 ∧ y = minusOne
      · rcases hcases g with rfl | rfl <;> rcases hcases h with rfl | rfl <;>
          simp [k, hxy, hsq, htwo, minusOne_ne_one.symm, -one_div]
      · simp [k, ← and_assoc, hxy]
  refine ⟨H, _, _, _, _, P, _, _, τ, μ, fun S a b y h => hne ?_⟩
  have h := hμ.exists_invariant_iff.1 h.1 1 1 minusOne minusOne
  simpa [k, minusOne_ne_one.symm, -one_div] using h

/-- The plane `𝔤 × ℝ²` of the group of two signs, which has no Lie algebra, as `ℂ`. -/
def signPlane : ThomSpace signMatrices 2 ≃L[ℝ] ℂ where
  toFun v := ⟨WithTrivialAction.out v.2 0, WithTrivialAction.out v.2 1⟩
  map_add' _ _ := rfl
  map_smul' c v := by
    apply Complex.ext
    · change c * WithTrivialAction.out v.2 0 = _
      simp [Complex.real_smul]
    · change c * WithTrivialAction.out v.2 1 = _
      simp [Complex.real_smul]
  invFun z := (0, WithTrivialAction.mk (WithLp.toLp 2 ![z.re, z.im]))
  left_inv v := Prod.ext (Subsingleton.elim _ _) (WithLp.ofLp_injective 2 (funext fun i => by
    fin_cases i <;> rfl))
  right_inv _ := rfl
  continuous_toFun := by
    have h : Continuous fun v : ThomSpace signMatrices 2 => WithTrivialAction.out v.2 :=
      continuous_snd
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (((PiLp.continuous_apply 2 _ 0).comp h).prodMk ((PiLp.continuous_apply 2 _ 1).comp h))
  continuous_invFun := continuous_const.prodMk ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => by fin_cases i; exacts [Complex.continuous_re, Complex.continuous_im]))

/-- **The degree is the dimension of the group.**  The group of two signs has orientation data in
degree `-2` also, but no products there. -/
theorem exists_forall_not_isPontryaginProduct_two :
    ∃ S : SpinOrientation signMatrices 2,
      ∀ a b y, ¬ IsPontryaginProduct (trivialTwisting signMatrices (Conjugation signMatrices) ℂ)
        (FurtherNotions.MultiplicationIso.untwisted signMatrices) S a b y := by
  refine ⟨⟨planeSpinors signPlane (fun g v => Prod.ext (Subsingleton.elim _ _) rfl) fun v => ?_,
    Spinors.discreteOrientation.matrices⟩, fun a b y h => ?_⟩
  · have h : v.1 = 0 := Subsingleton.elim _ _
    change MatrixConj.form v.1.out + ‖WithTrivialAction.out v.2‖ ^ 2 = _
    rw [h, EuclideanSpace.norm_sq_eq]
    change (∑ _i : Fin 1, ∑ _j : Fin 1, Complex.normSq 0) +
      ∑ i : Fin 2, ‖WithTrivialAction.out v.2 i‖ ^ 2 =
        Complex.normSq ⟨WithTrivialAction.out v.2 0, WithTrivialAction.out v.2 1⟩
    simp [Complex.normSq_apply, pow_two]
  · have h := h.2.1
    rw [Module.finrank_zero_of_subsingleton] at h
    exact two_ne_zero h

end signs

/-! ### Simply connected groups -/

section simplyConnected

open Module LieAlgebra LieAlgebra.IsKilling QuantumGroup

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {L : Type} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L]
  [FiniteDimensional ℂ L] {φ : L →ₗ[ℂ] Matrix n n ℂ} {H : LieSubalgebra ℂ L}
  [H.IsCartanSubalgebra] [LieModule.IsTriangularizable ℂ H L] {b : (rootSystem H).Base} {r : ℕ}
  {N : Fin r → ℕ} {C : ∀ j, CartanDatum (Fin (N j))} {e : (Σ j, Fin (N j)) ≃ ↥b.support}
  {k : Fin r → ℕ} {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [Nontrivial K] {P : Type} [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) K P}

omit [IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- On a simply connected group the isomorphism over the multiplication is compatible with triple
products, so the product is the one through any tube. -/
theorem isPontryaginProduct_iff_isTubeProduct
    (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ) {μ : MultiplicationIso τ}
    {S : SpinOrientation G (finrank ℂ L)} {u v w : τ.TwistedKDegree (finrank ℂ L)} :
    IsPontryaginProduct τ μ S u v w ↔ IsTubeProduct τ μ S u v w := by
  have := simplyConnectedSpace_group hG.simplyConnectedSpace
  have := locallyPathConnectedSpace_group (G := G)
  exact FurtherNotions.PontryaginProduct.isPontryaginProduct_iff
    μ.isAssociative (Spinors.finrank_adjointSubspace hG).symm

/-- **Products through an isomorphism over the multiplication are associative.** -/
theorem isPontryaginProduct_assoc (h : IsAdaptedDecomposition G φ H b C e)
    (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ)
    (hτ : HasLevel φ H C e τ fun j => (k j : ℤ) + (C j).dualCoxeterNumber)
    (μ : MultiplicationIso τ) (S : SpinOrientation G (finrank ℂ L))
    {u v w uv vw : τ.TwistedKDegree (finrank ℂ L)} (huv : IsPontryaginProduct τ μ S u v uv)
    (hvw : IsPontryaginProduct τ μ S v w vw) (x : τ.TwistedKDegree (finrank ℂ L)) :
    IsPontryaginProduct τ μ S uv w x ↔ IsPontryaginProduct τ μ S u vw x := by
  obtain ⟨hex, Φ, hΦ, -⟩ := LowDimensionalTopology.FHT.exists_ringEquiv_of_hasLevel h hG hτ μ S
  rw [isPontryaginProduct_iff_isTubeProduct hG] at *
  obtain ⟨u, rfl⟩ := Φ.surjective u
  obtain ⟨v, rfl⟩ := Φ.surjective v
  obtain ⟨w, rfl⟩ := Φ.surjective w
  obtain rfl := (hex _ _).unique huv (hΦ u v)
  obtain rfl := (hex _ _).unique hvw (hΦ v w)
  have h₁ := hΦ (u * v) w
  have h₂ := hΦ u (v * w)
  rw [← mul_assoc] at h₂
  rw [isPontryaginProduct_iff_isTubeProduct hG]
  exact ⟨fun hx => (hex _ _).unique hx h₁ ▸ h₂, fun hx => (hex _ _).unique hx h₂ ▸ h₁⟩

/-- **The Pontryagin product is commutative.** -/
theorem isPontryaginProduct_comm (h : IsAdaptedDecomposition G φ H b C e)
    (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ)
    (hτ : HasLevel φ H C e τ fun j => (k j : ℤ) + (C j).dualCoxeterNumber)
    (μ : MultiplicationIso τ) (S : SpinOrientation G (finrank ℂ L))
    (u v w : τ.TwistedKDegree (finrank ℂ L)) :
    IsPontryaginProduct τ μ S u v w ↔ IsPontryaginProduct τ μ S v u w := by
  obtain ⟨hex, Φ, hΦ, -⟩ := LowDimensionalTopology.FHT.exists_ringEquiv_of_hasLevel h hG hτ μ S
  rw [isPontryaginProduct_iff_isTubeProduct hG,
    isPontryaginProduct_iff_isTubeProduct hG]
  obtain ⟨u, rfl⟩ := Φ.surjective u
  obtain ⟨v, rfl⟩ := Φ.surjective v
  have h₂ := hΦ v u
  rw [mul_comm] at h₂
  exact ⟨fun hw => (hex _ _).unique hw (hΦ u v) ▸ h₂, fun hw => (hex _ _).unique hw h₂ ▸ hΦ u v⟩

omit [CompactSpace G] in
/-- Each weight of the level is the highest weight of a representation. -/
theorem exists_highestWeight (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ)
    (x : ∀ j, {x // x ∈ Verlinde.levelWeights (C j) (k j)}) :
    ∃ (m : ℕ) (V : G →* Matrix (Fin m) (Fin m) ℂ)
      (V' : matrixSubmonoid G →* Matrix (Fin m) (Fin m) ℂ) (lam : Dual ℂ H), Continuous V ∧
      (∀ j i, lam ((rootSystem H).coroot (e ⟨j, i⟩ : H.root)) = ((x j).1 i : ℂ)) ∧
      (∀ (g : G) (u : matrixSubmonoid G), (u : Matrix n n ℂ) = toMatrix G g → V' u = V g) ∧
      IsHighestWeightRepresentation H b φ V' lam := by
  obtain ⟨ω, hω⟩ := exists_weightHom H e
  have hx : ∀ j i, 0 ≤ (x j).1 i := fun j i => by
    have hm : (x j).1 ∈ (Verlinde.levelWeights (C j) (k j) : Set (Fin (N j) → ℤ)) := (x j).2
    rw [Verlinde.LevelWeights.coe_eq] at hm
    exact hm.2.2.1 i
  obtain ⟨m, ρ, hm, hρ, hirr, v, hv, hpos, hwt⟩ := exists_irreducible_highest_matrix H
    (IsAdaptedDecomposition.isDominantWeight (hω fun p => (x p.1).1 p.2) hx)
  obtain ⟨V', hV'⟩ := hG.exists_isHighestWeightRepresentation hm ρ hρ hirr hv hpos hwt
  let f : G →* matrixSubmonoid G :=
    ((Matrix.unitaryGroup n ℂ).subtype.comp G.subtype).codRestrict _
      fun g => Submonoid.mem_map.2 ⟨g, g.2, rfl⟩
  have hf : Continuous f := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  exact ⟨m, V'.comp f, V', _, hV'.continuous.comp hf, fun j i => hω _ ⟨j, i⟩,
    fun g u hu => congrArg V' (Subtype.ext hu), hV'⟩

/-- **The product does not depend on the isomorphism over the multiplication.** -/
theorem isPontryaginProduct_iff (hC : ∀ j, (C j).IsSimple) (h : IsAdaptedDecomposition G φ H b C e)
    (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ)
    (hτ : HasLevel φ H C e τ fun j => (k j : ℤ) + (C j).dualCoxeterNumber)
    (μ μ' : MultiplicationIso τ) (S : SpinOrientation G (finrank ℂ L))
    (u v w : τ.TwistedKDegree (finrank ℂ L)) :
    IsPontryaginProduct τ μ S u v w ↔ IsPontryaginProduct τ μ' S u v w := by
  obtain ⟨hex, Φ, hΦ, hc⟩ := LowDimensionalTopology.FHT.exists_ringEquiv_of_hasLevel h hG hτ μ S
  obtain ⟨hex', Φ', hΦ', hc'⟩ := LowDimensionalTopology.FHT.exists_ringEquiv_of_hasLevel h hG hτ μ' S
  have heq : ∀ a, Φ a = Φ' a := fun a => by
    have ha : a ∈ AddSubgroup.closure (Set.range (Verlinde.levelClass C k)) :=
      Verlinde.closure_range_levelClass hC ▸ AddSubgroup.mem_top a
    induction ha using AddSubgroup.closure_induction with
    | mem a ha =>
      obtain ⟨x, rfl⟩ := ha
      obtain ⟨m, V, V', lam, -, hlam, hV, hV'⟩ := exists_highestWeight (b := b) (e := e) hG x
      exact (hc' x m V V' lam hlam hV hV' _).1 ((hc x m V V' lam hlam hV hV' _).2 rfl)
    | zero => rw [map_zero, map_zero]
    | add a a' _ _ ha ha' => rw [map_add, map_add, ha, ha']
    | neg a _ ha => rw [map_neg, map_neg, ha]
  rw [isPontryaginProduct_iff_isTubeProduct hG,
    isPontryaginProduct_iff_isTubeProduct hG]
  obtain ⟨u, rfl⟩ := Φ.surjective u
  obtain ⟨v, rfl⟩ := Φ.surjective v
  have h' := hΦ' u v
  rw [← heq, ← heq, ← heq] at h'
  exact ⟨fun hw => (hex _ _).unique hw (hΦ u v) ▸ h', fun hw => (hex' _ _).unique hw h' ▸ hΦ u v⟩

/-- **The push-forward of the trivial representation is the unit for the Pontryagin product.** -/
theorem isPontryaginProduct_one (hC : ∀ j, (C j).IsSimple) (h : IsAdaptedDecomposition G φ H b C e)
    (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ)
    (hτ : HasLevel φ H C e τ fun j => (k j : ℤ) + (C j).dualCoxeterNumber)
    (μ : MultiplicationIso τ) (S : SpinOrientation G (finrank ℂ L))
    {x : τ.TwistedKDegree (finrank ℂ L)}
    (hx : IsPushforwardFromOne μ S (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) x)
    (y : τ.TwistedKDegree (finrank ℂ L)) : IsPontryaginProduct τ μ S x y y := by
  have := simplyConnectedSpace_group hG.simplyConnectedSpace
  have := locallyPathConnectedSpace_group (G := G)
  have hchar : ∀ χ : G →* Circle, Continuous χ → χ = 1 := fun _ hχ => monoidHom_circle_eq_one hχ
  obtain ⟨-, Φ, -, hc⟩ := LowDimensionalTopology.FHT.exists_ringEquiv_of_hasLevel h hG hτ μ S
  obtain ⟨a, rfl⟩ := Φ.surjective y
  have ha : a ∈ AddSubgroup.closure (Set.range (Verlinde.levelClass C k)) :=
    Verlinde.closure_range_levelClass hC ▸ AddSubgroup.mem_top a
  induction ha using AddSubgroup.closure_induction with
  | mem a ha =>
    obtain ⟨z, rfl⟩ := ha
    obtain ⟨m, V, V', lam, -, hlam, hV, hV'⟩ := exists_highestWeight (b := b) (e := e) hG z
    have hy := (isPushforwardFromOne_iff hchar μ).2 ((hc z m V V' lam hlam hV hV' _).2 rfl)
    exact isPontryaginProduct_tensor μ.isAssociative (Spinors.finrank_adjointSubspace hG).symm
      hx hy hy fun g => by simp
  | zero =>
    rw [map_zero, isPontryaginProduct_iff_isTubeProduct hG]
    exact isTubeProduct_zero_right x
  | add a a' _ _ ha ha' =>
    rw [map_add]
    exact isPontryaginProduct_add_right ha ha'
  | neg a _ ha =>
    rw [isPontryaginProduct_iff_isTubeProduct hG] at *
    rw [map_neg]
    exact ha.neg_right

end simplyConnected

end KTheory.PontryaginProductTests

end
