/-
The complex of a rank two Frobenius system as the total complex of a cube of tensor powers.
-/
import Canon.Khovanov.RankTwoFrobenius
import Canon.Lemmas.Checks.Khovanov.TensorCube
import Canon.Lemmas.Frobenius.Basic

/-!
# The complex of a rank two Frobenius system is the total complex of its cube

Khovanov's "Link homology and Frobenius extensions" builds, from a Frobenius system `(R, A, ε, Δ)`,
a complex `F(D)` of `R`-modules: in place `i` stands the sum of the tensor powers of `A` at the
smoothings with the 1-smoothing at `i + n₋` crossings, and the differential is the sum of the maps
of the edges with signs.  For `A = R[X] / (X² - h X - t)` the library defines the complex
`KhovanovB.rankTwoComplex` by its matrix on smoothings with circles labelled `1` or `X`.  The two
complexes are isomorphic, by the basis of these tensors.

## Main definitions

* `Checks.TensorCube.cubeComplex`: the total complex of the cube of tensor powers of an algebra.
* `Checks.TensorCube.IsRankTwoBasis`: a basis `1`, `X` of an algebra with the products and
  coproducts of the rank two system.

## Main results

* `Checks.TensorCube.d_chainBasis`: in such a basis the differential has the matrix
  `KhovanovB.rankTwoIncidence`.
* `Checks.TensorCube.cubeComplexIso`: the complex is isomorphic to `KhovanovB.rankTwoComplex`.
* `Checks.TensorCube.nonempty_cubeComplex_iso`: the case of the rank two algebra itself.
* `Checks.TensorCube.isRankTwoBasis_map`: each Frobenius algebra isomorphic to the rank two algebra
  has such a basis.
-/

open Diagram KhovanovB TensorProduct DirectSum Module CategoryTheory
open scoped QuadraticAlgebra

noncomputable section

namespace Checks.TensorCube

universe u

/-- An edge of the cube raises the height by one. -/
theorem height_update {D : PD} {s : D.State} {c : D.Crossing} (hc : s c = false) {r r' : ℤ}
    (hr : r + 1 = r') (hs : ((Finset.univ.filter fun c => s c = true).card : ℤ) = r) :
    ((Finset.univ.filter fun k => Function.update s c true k = true).card : ℤ) = r' := by
  rw [← hr, ← hs]
  exact CubeDegree.height_of_update (x := (⟨s, fun _ => true⟩ : Σ s : D.State, D.Circle s → Bool))
    (y := ⟨Function.update s c true, fun _ => true⟩) hc rfl

/-- The height of an enhanced state is the number of its crossings with the 1-smoothing. -/
theorem card_eq_height {D : PD} (x : EnhancedState D) :
    ((Finset.univ.filter fun c => x.state c = true).card : ℤ) = x.height :=
  rfl

/-- The enhanced states of height `r` are pairs of a smoothing and a labelling of its circles. -/
def enhancedEquiv (D : PD) (r : ℤ) : (Σ s : {s : D.State //
    ((Finset.univ.filter fun c => s c = true).card : ℤ) = r}, D.Circle s.1 → Bool) ≃
      {x : EnhancedState D // x.height = r} where
  toFun p := ⟨⟨p.1.1, p.2⟩, (card_eq_height ⟨p.1.1, p.2⟩).symm.trans p.1.2⟩
  invFun x := ⟨⟨x.1.state, (card_eq_height x.1).trans x.2⟩, x.1.label⟩
  left_inv _ := rfl
  right_inv _ := rfl

section Complex

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] (D : PD)

/-- The chains of height `r`: the direct sum, over the smoothings with the 1-smoothing at `r`
crossings, of the tensor powers of `A` over the circles. -/
abbrev Chains (r : ℤ) : Type u :=
  ⨁ s : {s : D.State // ((Finset.univ.filter fun c => s c = true).card : ℤ) = r},
    ⨂[R] _ : D.Circle s.1, A

variable {R A} (Δ : A →ₗ[R] A ⊗[R] A)

/-- The differential of the cube: on the summand of a smoothing the sum of the maps of the edges
that leave it, with their signs. -/
def d (σ : D.State → D.Crossing → ℤ) {r r' : ℤ} (hr : r + 1 = r') :
    Chains R A D r →ₗ[R] Chains R A D r' :=
  DirectSum.toModule R _ _ fun s => ∑ c, if hc : s.1 c = false then
    (σ s.1 c : R) • (DirectSum.lof R _ _ ⟨Function.update s.1 c true, height_update hc hr s.2⟩ ∘ₗ
      edgeMap Δ D s.1 c) else 0

/-- The complex `F(D)` of an algebra `A` with a map `Δ`: the total complex of the cube of tensor
powers, with the vertices that have the 1-smoothing at `i + n₋` crossings in place `i`.  The squares
of the cube are to anticommute with the signs `σ`. -/
def cubeComplex (o : D.Orientation) (σ : D.State → D.Crossing → ℤ)
    (hd : ∀ {r r' r'' : ℤ} (hr : r + 1 = r') (hr' : r' + 1 = r''),
      d D Δ σ hr' ∘ₗ d D Δ σ hr = 0) : CochainComplex (ModuleCat.{u} R) ℤ :=
  CochainComplex.of
    (fun i => ModuleCat.of R (Chains R A D
      (i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)))
    (fun _ => ModuleCat.ofHom (d D Δ σ (add_right_comm ..)))
    fun _ => ModuleCat.hom_ext (hd (add_right_comm ..) (add_right_comm ..))

end Complex

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] {D : PD} {Δ : A →ₗ[R] A ⊗[R] A}
  {b : Basis Bool R A} {h t : R}

/-- The basis `b` of the algebra `A` with the map `Δ` has the structure constants of the rank two
system with parameters `h` and `t`, for `1` the label `false` and `X` the label `true`. -/
structure IsRankTwoBasis (Δ : A →ₗ[R] A ⊗[R] A) (b : Basis Bool R A) (h t : R) : Prop where
  /-- The products of the basis vectors. -/
  mul : ∀ u v w, b.repr (b u * b v) w = rankTwoMulCoeff h t u v w
  /-- The coproducts of the basis vectors. -/
  comul : ∀ u v w, (b.tensorProduct b).repr (Δ (b u)) (v, w) = rankTwoComulCoeff h t u v w

variable (D b) in
/-- The enhanced states of height `r` are a basis of the chains: an enhanced state stands for the
tensor of the labels of its circles. -/
def chainBasis (r : ℤ) : Basis {x : EnhancedState D // x.height = r} R (Chains R A D r) :=
  (DFinsupp.basis fun _ => Basis.piTensorProduct fun _ => b).reindex (enhancedEquiv D r)

/-- The basis vector of an enhanced state is the tensor of its labels, in the summand of its
smoothing. -/
theorem chainBasis_apply (r : ℤ) (x : {x : EnhancedState D // x.height = r}) :
    chainBasis D b r x = DirectSum.lof R _ (fun s : {s : D.State //
        ((Finset.univ.filter fun c => s c = true).card : ℤ) = r} => ⨂[R] _ : D.Circle s.1, A)
      ⟨x.1.state, (card_eq_height x.1).trans x.2⟩ (marking b x.1) := by
  rw [chainBasis, Basis.reindex_apply, Basis.apply_eq_iff]
  refine ((sigmaFinsuppLequivDFinsupp R).symm_apply_eq).2 ?_
  refine Eq.trans ?_ (sigmaFinsuppEquivDFinsupp_single _ _).symm
  refine (DFinsupp.mapRange_single (hf := fun _ => map_zero _)).trans (congrArg _ ?_)
  exact (congrArg _ (Basis.piTensorProduct_apply _ _).symm).trans (Basis.repr_self _ _)

/-- The map of an edge has the matrix of the cube on enhanced states. -/
theorem edgeMap_marking_eq_sum (H : IsRankTwoBasis Δ b h t) {s : D.State} {c : D.Crossing}
    (hc : s c = false) (ℓ : D.Circle s → Bool) :
    edgeMap Δ D s c (marking b ⟨s, ℓ⟩) =
      ∑ ℓ' : D.Circle (Function.update s c true) → Bool,
        rankTwoEdgeCoeff h t D c ⟨s, ℓ⟩ ⟨Function.update s c true, ℓ'⟩ •
          marking b ⟨Function.update s c true, ℓ'⟩ := by
  refine edgeMap_marking _ hc ℓ fun ℓ' => ?_
  rw [H.mul, H.comul, rankTwoEdgeCoeff]
  by_cases hℓ : ∀ z : D.Edge, D.circleOf s z ≠ D.dartCircle s (c, 0) →
      D.circleOf s z ≠ D.dartCircle s (c, 2) → ℓ' (D.circleOf _ z) = ℓ (D.circleOf s z)
  · rw [if_pos hℓ, if_pos ⟨hc, rfl, (label_condition_iff c _ _ ℓ ℓ').2 hℓ⟩]
    by_cases he : D.dartCircle s (c, 0) = D.dartCircle s (c, 2)
    · rw [if_neg fun h => h.1 he, if_pos ⟨he, ((mergeOrSplit hc).split he).1⟩, if_pos he]
    · rw [if_pos ⟨he, ((mergeOrSplit hc).merge he).2.1⟩, if_neg he]
  · rw [if_neg hℓ, if_neg fun h => hℓ ((label_condition_iff c _ _ ℓ ℓ').1 h.2.2)]

/-- **The differential in the basis of enhanced states** has the matrix
`KhovanovB.rankTwoIncidence`. -/
theorem d_chainBasis (H : IsRankTwoBasis Δ b h t) {σ : D.State → D.Crossing → ℤ}
    (hσ : IsSignAssignment D σ) {r r' : ℤ} (hr : r + 1 = r')
    (x : {x : EnhancedState D // x.height = r}) :
    d D Δ σ hr (chainBasis D b r x) =
      ∑ y, rankTwoIncidence h t D σ hσ x.1 y.1 • chainBasis D b r' y := by
  obtain ⟨⟨s, ℓ⟩, hx⟩ := x
  rw [chainBasis_apply, d]
  refine (DirectSum.toModule_lof ..).trans ?_
  simp only [rankTwoIncidence, Finset.sum_smul, LinearMap.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : s c = false
  · rw [dif_pos hc, LinearMap.smul_apply, LinearMap.comp_apply, edgeMap_marking_eq_sum H hc,
      map_sum, Finset.smul_sum]
    refine Finset.sum_of_injOn (fun ℓ' => ⟨⟨Function.update s c true, ℓ'⟩,
        (card_eq_height _).symm.trans (height_update hc hr ((card_eq_height ⟨s, ℓ⟩).trans hx))⟩)
      (fun ℓ₁ _ ℓ₂ _ h => ?_) (fun _ _ => Finset.mem_univ _) (fun y _ hy => ?_) fun ℓ' _ => ?_
    · simpa using h
    · obtain ⟨⟨s', ℓ'⟩, hy'⟩ := y
      rw [rankTwoEdgeCoeff, if_neg, mul_zero, zero_smul]
      rintro ⟨-, h, -⟩
      change s' = _ at h
      subst h
      exact hy ⟨ℓ', Finset.mem_coe.2 (Finset.mem_univ _), rfl⟩
    · rw [chainBasis_apply, map_smul, mul_smul]
  · rw [dif_neg hc, LinearMap.zero_apply]
    refine (Finset.sum_eq_zero fun y _ => ?_).symm
    rw [rankTwoEdgeCoeff, if_neg fun h => hc h.1, mul_zero, zero_smul]

/-- In coordinates the differential is the multiplication with the matrix of the cube. -/
theorem equivFun_d (H : IsRankTwoBasis Δ b h t) {σ : D.State → D.Crossing → ℤ}
    (hσ : IsSignAssignment D σ) {r r' : ℤ} (hr : r + 1 = r') (y : Chains R A D r) :
    (chainBasis D b r').equivFun (d D Δ σ hr y) = Matrix.vecMul ((chainBasis D b r).equivFun y)
      (Matrix.of fun (x : {x : EnhancedState D // x.height = r})
        (y : {y : EnhancedState D // y.height = r'}) => rankTwoIncidence h t D σ hσ x.1 y.1) := by
  refine LinearMap.congr_fun (g := (Matrix.vecMulLinear _).comp
    (chainBasis D b r).equivFun.toLinearMap) (f := (chainBasis D b r').equivFun.toLinearMap.comp
      (d D Δ σ hr)) ((chainBasis D b r).ext fun x => funext fun y => ?_) y
  simp [d_chainBasis H hσ hr x, Finsupp.single_apply, Matrix.vecMul, dotProduct]

/-- The differential squares to zero. -/
theorem d_comp_d (H : IsRankTwoBasis Δ b h t) {σ : D.State → D.Crossing → ℤ}
    (hσ : IsSignAssignment D σ) {r r' r'' : ℤ} (hr : r + 1 = r') (hr' : r' + 1 = r'') :
    d D Δ σ hr' ∘ₗ d D Δ σ hr = 0 := by
  refine LinearMap.ext fun y => (chainBasis D b r'').equivFun.injective ?_
  rw [LinearMap.comp_apply, equivFun_d H hσ, equivFun_d H hσ,
    vecMul_vecMul_rankTwoIncidence h t hσ hr]
  simp

/-- **The complex of a rank two Frobenius system** is the total complex of the cube of tensor
powers. -/
def cubeComplexIso (H : IsRankTwoBasis Δ b h t) (o : D.Orientation)
    {σ : D.State → D.Crossing → ℤ} (hσ : IsSignAssignment D σ) :
    cubeComplex D Δ o σ (d_comp_d H hσ) ≅ rankTwoComplex h t D o σ hσ :=
  HomologicalComplex.Hom.isoOfComponents (fun i => (chainBasis D b _).equivFun.toModuleIso)
    fun i j hij => by
      obtain rfl : i + 1 = j := hij
      simp only [cubeComplex, rankTwoComplex, CochainComplex.of_d]
      exact ModuleCat.hom_ext <| LinearMap.ext fun y =>
        (equivFun_d H hσ (add_right_comm ..) y).symm

variable (h t)

/-- The basis `1`, `X` of the rank two algebra, with the labels `false` and `true`. -/
def labelBasis : Basis Bool R (QuadraticAlgebra R t h) :=
  (QuadraticAlgebra.basis t h).reindex finTwoEquiv

/-- The coefficients of an element of the rank two algebra. -/
theorem labelBasis_repr (z : QuadraticAlgebra R t h) (u : Bool) :
    (labelBasis h t).repr z u = if u then z.im else z.re := by
  rw [labelBasis, Basis.repr_reindex_apply, QuadraticAlgebra.basis_repr_apply]
  cases u <;> rfl

/-- The label `false` stands for `1` and `true` for `X`. -/
theorem labelBasis_apply (u : Bool) : labelBasis h t u = if u then ω else 1 := by
  refine (labelBasis h t).repr.injective (Finsupp.ext fun v => ?_)
  rw [Basis.repr_self, labelBasis_repr]
  cases u <;> cases v <;> simp

/-- The basis `1`, `X` of the algebra `R[X] / (X² - h X - t)` has these structure constants. -/
theorem isRankTwoBasis_labelBasis : IsRankTwoBasis (rankTwoComul h t) (labelBasis h t) h t where
  mul u v w := by
    rw [labelBasis_repr, labelBasis_apply, labelBasis_apply]
    cases u <;> cases v <;> cases w <;> simp [rankTwoMulCoeff]
  comul u v w := by
    rw [labelBasis_apply]
    cases u <;> cases v <;> cases w <;>
      simp [rankTwoComulCoeff, rankTwoComul_one, rankTwoComul_omega, labelBasis_repr]

variable {h t}

/-- **The complex `KhovanovB.rankTwoComplex` is the total complex of the cube** that has, at each
smoothing, the tensor power of `A = R[X] / (X² - h X - t)` over its circles, and on the edges the
product and the coproduct of `A`. -/
theorem nonempty_cubeComplex_iso (o : D.Orientation) {σ : D.State → D.Crossing → ℤ}
    (hσ : IsSignAssignment D σ) :
    Nonempty (cubeComplex D (rankTwoComul h t) o σ (d_comp_d (isRankTwoBasis_labelBasis h t) hσ) ≅
      rankTwoComplex h t D o σ hσ) :=
  ⟨cubeComplexIso (isRankTwoBasis_labelBasis h t) o hσ⟩

/-- An isomorphism of Frobenius algebras carries the basis `1`, `X` to such a basis. -/
theorem isRankTwoBasis_map {F : CommFrobAlgCat.{u, u} R} (e : rankTwoFrobenius h t ≅ F) :
    ∃ b : Basis Bool R F, b false = 1 ∧ b true = e.hom (ω : QuadraticAlgebra R t h) ∧
      IsRankTwoBasis (Coalgebra.comul (R := R) (A := F)) b h t := by
  let f : (rankTwoFrobenius h t).carrier →ₐc[R] F.carrier := e.hom
  let L : QuadraticAlgebra R t h ≃ₗ[R] F.carrier :=
    LinearEquiv.ofBijective f.toCoalgHom.toLinearMap (FrobeniusAlgebra.bialgHom_bijective f)
  have hmul : ∀ x y, L (x * y) = L x * L y := map_mul f
  have hcomul : ∀ x, Coalgebra.comul (R := R) (L x) =
      TensorProduct.map L.toLinearMap L.toLinearMap (rankTwoComul h t x) := fun x =>
    (CoalgHomClass.map_comp_comul_apply (A := (rankTwoFrobenius h t).carrier) f x).symm
  have H := isRankTwoBasis_labelBasis h t
  refine ⟨(labelBasis h t).map L, ?_, ?_, fun u v w => ?_, fun u v w => ?_⟩
  · rw [Basis.map_apply, labelBasis_apply]
    exact map_one f
  · rw [Basis.map_apply, labelBasis_apply]
    rfl
  · rw [Basis.map_apply, Basis.map_apply, ← hmul, Basis.map_repr, LinearEquiv.trans_apply,
      LinearEquiv.symm_apply_apply, H.mul]
  · rw [Basis.map_apply, hcomul, ← H.comul]
    induction rankTwoComul h t (labelBasis h t u) using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [Basis.map_repr]
    | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]

end Checks.TensorCube
