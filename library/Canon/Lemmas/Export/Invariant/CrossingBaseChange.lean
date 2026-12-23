import Canon.Lemmas.QuantumGroup.RestrictedBraidingBijective
import Canon.Lemmas.QuantumGroup.RestrictedHexagon

/-!
# The product formula for the R-matrix at a weight-lattice root of the parameter

`RestrictedUq.braiding` is written with a root of the parameter of the order of the Cartan
determinant. The same product formula makes sense for any units as values of its diagonal factor.
The exchange of the factors after that formula commutes with base change; so its invertibility
descends to a domain from a field in which the parameter has such a root.

## Main results

* `Export.isBaseChangeAlong_crossingMap`: the formula commutes with base change.
* `Export.crossingMap_eq_braiding`: at a root of the order of the determinant it is the braiding.
* `Export.bijective_crossingMap`: it is bijective on base changes of lattice modules.
-/

noncomputable section

open TensorProduct Module QuantumGroup QuantumGroup.RestrictedUq

namespace Export

variable {I : Type*} {C : CartanDatum I}

/-- The product formula for the R-matrix with diagonal factor `χ` and parameters `v`, followed by
the exchange of the factors. -/
def crossingMap {B : Type*} [CommRing B] {ζ : Bˣ} {V W : Type*} [AddCommGroup V] [Module B V]
    [AddCommGroup W] [Module B W] (χ : (I → ℤ) → (I → ℤ) → B) (v : I → Bˣ)
    (ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V)
    (σ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B W) (w : List I) :
    V ⊗[B] W →ₗ[B] W ⊗[B] V :=
  (TensorProduct.comm B V W).toLinearMap ∘ₗ
    Module.endTensorEndAlgHom (R := B) (S := B) (A := B)
      (rMatrixFormula χ v (fun i n => ρ (E (RootDatum.rootLattice C) B ζ i n))
        (fun i n => ρ (F (RootDatum.rootLattice C) B ζ i n)) (weightProj ρ)
        (fun i n => σ (E (RootDatum.rootLattice C) B ζ i n))
        (fun i n => σ (F (RootDatum.rootLattice C) B ζ i n)) (weightProj σ) w)

/-- At `ζ = s ^ D` and with the powers of `s` as diagonal factor the crossing is the braiding. -/
theorem crossingMap_eq_braiding [Fintype I] [DecidableEq I] {B : Type*} [CommRing B] (s : Bˣ)
    {V W : Type*} [AddCommGroup V] [Module B V] [AddCommGroup W] [Module B W]
    (ρ : RestrictedUq (RootDatum.rootLattice C) B (s ^ C.index) →ₐ[B] Module.End B V)
    (σ : RestrictedUq (RootDatum.rootLattice C) B (s ^ C.index) →ₐ[B] Module.End B W)
    {w : List I} (hw : C.IsLongestWord w) :
    crossingMap (fun x y => ((s ^ C.scaledWeightForm x y : Bˣ) : B))
        (fun i => (s ^ C.index) ^ C.d i) ρ σ w = braiding C s ρ σ w := by
  show _ = _ ∘ₗ Module.endTensorEndAlgHom (rMatrix C s ρ σ w)
  rw [rMatrix_eq_rMatrixAlong s ρ σ hw, rMatrixAlong_eq_rMatrix]
  rfl

section BaseChange

variable {B₀ B : Type*} [CommRing B₀] [CommRing B] {φ : B₀ →+* B} {ζ₀ : B₀ˣ} {ζ : Bˣ}
  {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {V₀ V W₀ W : Type*} [AddCommGroup V₀] [Module B₀ V₀] [AddCommGroup V] [Module B V]
  [AddCommGroup W₀] [Module B₀ W₀] [AddCommGroup W] [Module B W]
  {ρ₀ : RestrictedUq (RootDatum.rootLattice C) B₀ ζ₀ →ₐ[B₀] Module.End B₀ V₀}
  {ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V}
  {σ₀ : RestrictedUq (RootDatum.rootLattice C) B₀ ζ₀ →ₐ[B₀] Module.End B₀ W₀}
  {σ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B W}
  {b₀ : Basis ι B₀ V₀} {b : Basis ι B V} {c₀ : Basis ι' B₀ W₀} {c : Basis ι' B W}

/-- The crossing of two base changes is a base change of the crossing. -/
theorem isBaseChangeAlong_crossingMap (hζ : Units.map (φ : B₀ →* B) ζ₀ = ζ)
    (hρ : ∀ u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C),
      LinearMap.toMatrixAlgEquiv b (ρ (ofLusztigForm _ B ζ u)) =
        (LinearMap.toMatrixAlgEquiv b₀ (ρ₀ (ofLusztigForm _ B₀ ζ₀ u))).map φ)
    (hσ : ∀ u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C),
      LinearMap.toMatrixAlgEquiv c (σ (ofLusztigForm _ B ζ u)) =
        (LinearMap.toMatrixAlgEquiv c₀ (σ₀ (ofLusztigForm _ B₀ ζ₀ u))).map φ)
    (hρ₀ : IsTypeOne ρ₀) (hσ₀ : IsTypeOne σ₀) {N : ℕ}
    (hNρ : ∀ i t, N ≤ t → ρ₀ (E (RootDatum.rootLattice C) B₀ ζ₀ i t) = 0 ∧
      ρ₀ (F (RootDatum.rootLattice C) B₀ ζ₀ i t) = 0)
    (hNσ : ∀ i t, N ≤ t → σ₀ (E (RootDatum.rootLattice C) B₀ ζ₀ i t) = 0 ∧
      σ₀ (F (RootDatum.rootLattice C) B₀ ζ₀ i t) = 0)
    (hfρ : (Function.support (weightProj ρ₀)).Finite)
    (hfσ : (Function.support (weightProj σ₀)).Finite)
    {χ₀ : (I → ℤ) → (I → ℤ) → B₀} {χ : (I → ℤ) → (I → ℤ) → B} {v₀ : I → B₀ˣ} {v : I → Bˣ}
    (hχ : ∀ x y, φ (χ₀ x y) = χ x y) (hv : ∀ i, Units.map (φ : B₀ →* B) (v₀ i) = v i)
    (w : List I) :
    LinearMap.IsBaseChangeAlong φ (b₀.tensorProduct c₀) (c₀.tensorProduct b₀)
      (b.tensorProduct c) (c.tensorProduct b) (crossingMap χ₀ v₀ ρ₀ σ₀ w)
      (crossingMap χ v ρ σ w) := by
  have hsemi : ∀ (a : B₀) (M : Matrix ι ι B₀), φ.mapMatrix (a • M) = φ a • φ.mapMatrix M := by
    intro a M; ext i j; simp
  have hsemi' : ∀ (a : B₀) (M : Matrix ι' ι' B₀),
      φ.mapMatrix (a • M) = φ a • φ.mapMatrix M := by
    intro a M; ext i j; simp
  have hE : ∀ i n, LinearMap.toMatrixAlgEquiv b (ρ (E (RootDatum.rootLattice C) B ζ i n)) =
      φ.mapMatrix (LinearMap.toMatrixAlgEquiv b₀ (ρ₀ (E (RootDatum.rootLattice C) B₀ ζ₀ i n))) :=
    fun i n => hρ ⟨_, Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, n, rfl⟩))⟩
  have hF : ∀ i n, LinearMap.toMatrixAlgEquiv b (ρ (F (RootDatum.rootLattice C) B ζ i n)) =
      φ.mapMatrix (LinearMap.toMatrixAlgEquiv b₀ (ρ₀ (F (RootDatum.rootLattice C) B₀ ζ₀ i n))) :=
    fun i n => hρ ⟨_, Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, n, rfl⟩))⟩
  have hE' : ∀ i n, LinearMap.toMatrixAlgEquiv c (σ (E (RootDatum.rootLattice C) B ζ i n)) =
      φ.mapMatrix (LinearMap.toMatrixAlgEquiv c₀ (σ₀ (E (RootDatum.rootLattice C) B₀ ζ₀ i n))) :=
    fun i n => hσ ⟨_, Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, n, rfl⟩))⟩
  have hF' : ∀ i n, LinearMap.toMatrixAlgEquiv c (σ (F (RootDatum.rootLattice C) B ζ i n)) =
      φ.mapMatrix (LinearMap.toMatrixAlgEquiv c₀ (σ₀ (F (RootDatum.rootLattice C) B₀ ζ₀ i n))) :=
    fun i n => hσ ⟨_, Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, n, rfl⟩))⟩
  have hP : ∀ x, LinearMap.toMatrixAlgEquiv b (weightProj ρ x) =
      φ.mapMatrix (LinearMap.toMatrixAlgEquiv b₀ (weightProj ρ₀ x)) :=
    toMatrixAlgEquiv_weightProj_of_baseChange hζ hρ hρ₀
  have hP' : ∀ x, LinearMap.toMatrixAlgEquiv c (weightProj σ x) =
      φ.mapMatrix (LinearMap.toMatrixAlgEquiv c₀ (weightProj σ₀ x)) :=
    toMatrixAlgEquiv_weightProj_of_baseChange hζ hσ hσ₀
  have key := ringHom_map_rMatrix (φ := φ) φ.mapMatrix hsemi φ.mapMatrix hsemi'
    (mapMatrixTensor φ) (mapMatrixTensor_tmul φ) χ₀ v₀
    (fun i n => LinearMap.toMatrixAlgEquiv b₀ (ρ₀ (E (RootDatum.rootLattice C) B₀ ζ₀ i n)))
    (fun i n => LinearMap.toMatrixAlgEquiv b₀ (ρ₀ (F (RootDatum.rootLattice C) B₀ ζ₀ i n)))
    (fun μ => LinearMap.toMatrixAlgEquiv b₀ (weightProj ρ₀ μ))
    (fun i n => LinearMap.toMatrixAlgEquiv c₀ (σ₀ (E (RootDatum.rootLattice C) B₀ ζ₀ i n)))
    (fun i n => LinearMap.toMatrixAlgEquiv c₀ (σ₀ (F (RootDatum.rootLattice C) B₀ ζ₀ i n)))
    (fun μ => LinearMap.toMatrixAlgEquiv c₀ (weightProj σ₀ μ)) N
    (fun i n hn => by rw [(hNρ i n hn).1, map_zero])
    (fun i n hn => by rw [(hNρ i n hn).2, map_zero])
    (fun i n hn => by rw [(hNσ i n hn).1, map_zero])
    (fun i n hn => by rw [(hNσ i n hn).2, map_zero])
    (hfρ.subset fun x hx h0 => hx
      (show LinearMap.toMatrixAlgEquiv b₀ (weightProj ρ₀ x) = 0 by rw [h0, map_zero]))
    (hfσ.subset fun x hx h0 => hx
      (show LinearMap.toMatrixAlgEquiv c₀ (weightProj σ₀ x) = 0 by rw [h0, map_zero])) w
  simp only [← map_rMatrix, hχ, hv, ← hE, ← hF, ← hP, ← hE', ← hF', ← hP'] at key
  refine (LinearMap.isBaseChangeAlong_comm φ b₀ c₀ b c).comp ?_
  change LinearMap.toMatrixAlgEquiv (b.tensorProduct c) _ =
    (LinearMap.toMatrixAlgEquiv (b₀.tensorProduct c₀) _).map φ
  rw [toMatrixAlgEquiv_endTensorEndAlgHom, toMatrixAlgEquiv_endTensorEndAlgHom,
    ← kroneckerAlgEquiv_mapMatrixTensor]
  exact congrArg _ key.symm

end BaseChange

section Bijective

variable [Fintype I] [DecidableEq I] {B₀ K : Type*} [CommRing B₀] [CommRing K] [IsDomain K]
  {φ : B₀ →+* K} {ζ₀ : B₀ˣ} {s : Kˣ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {V₀ : Type*} [AddCommGroup V₀] [Module B₀ V₀]
  {ρ₀ : RestrictedUq (RootDatum.rootLattice C) B₀ ζ₀ →ₐ[B₀] Module.End B₀ V₀}

/-- Lusztig's braid elements are invertible on a module that embeds, by a base change, in one at a
power of a unit of infinite order. -/
theorem braidElt_mul_braidElt_inv (hφ : Function.Injective φ)
    (hζ : Units.map (φ : B₀ →* K) ζ₀ = s ^ C.index)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (hρ₀ : IsTypeOne ρ₀) (b₀ : Basis ι B₀ V₀)
    {N : ℕ} (hN : ∀ i t, N ≤ t → ρ₀ (E (RootDatum.rootLattice C) B₀ ζ₀ i t) = 0 ∧
      ρ₀ (F (RootDatum.rootLattice C) B₀ ζ₀ i t) = 0)
    (hf : (Function.support (weightProj ρ₀)).Finite) (i : I) :
    braidElt (ζ₀ ^ C.d i) (fun n => ρ₀ (E (RootDatum.rootLattice C) B₀ ζ₀ i n))
        (fun n => ρ₀ (F (RootDatum.rootLattice C) B₀ ζ₀ i n)) (coordProj (weightProj ρ₀) i) *
      braidElt (ζ₀ ^ C.d i)⁻¹ (fun n => ρ₀ (F (RootDatum.rootLattice C) B₀ ζ₀ i n))
        (fun n => ρ₀ (E (RootDatum.rootLattice C) B₀ ζ₀ i n))
        (fun n => coordProj (weightProj ρ₀) i (-n)) = 1 ∧
    braidElt (ζ₀ ^ C.d i)⁻¹ (fun n => ρ₀ (F (RootDatum.rootLattice C) B₀ ζ₀ i n))
        (fun n => ρ₀ (E (RootDatum.rootLattice C) B₀ ζ₀ i n))
        (fun n => coordProj (weightProj ρ₀) i (-n)) *
      braidElt (ζ₀ ^ C.d i) (fun n => ρ₀ (E (RootDatum.rootLattice C) B₀ ζ₀ i n))
        (fun n => ρ₀ (F (RootDatum.rootLattice C) B₀ ζ₀ i n))
        (coordProj (weightProj ρ₀) i) = 1 := by
  have hb := toMatrixAlgEquiv_baseChangeRep (RootDatum.rootLattice C) φ hζ ρ₀ b₀
  let e : Module.End K (ι → K) ≃ₐ[K] Matrix ι ι K :=
    LinearMap.toMatrixAlgEquiv (Pi.basisFun K ι)
  let Φ : Module.End B₀ V₀ →+* Module.End K (ι → K) :=
    (e.symm : Matrix ι ι K →+* Module.End K (ι → K)).comp
      (φ.mapMatrix.comp (LinearMap.toMatrixAlgEquiv b₀ : Module.End B₀ V₀ →+* Matrix ι ι B₀))
  have hΦ : ∀ (a : B₀) (f : Module.End B₀ V₀), Φ (a • f) = φ a • Φ f := by
    intro a f
    show e.symm ((LinearMap.toMatrixAlgEquiv b₀ (a • f)).map φ) =
      φ a • e.symm ((LinearMap.toMatrixAlgEquiv b₀ f).map φ)
    rw [← map_smul, map_smul]
    congr 1
    ext j j'
    simp
  have hΦinj : Function.Injective Φ := fun x y h =>
    (LinearMap.toMatrixAlgEquiv b₀).injective (Matrix.map_injective hφ (e.symm.injective h))
  have hu : ∀ u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C),
      Φ (ρ₀ (ofLusztigForm _ B₀ ζ₀ u)) =
        baseChangeRep (RootDatum.rootLattice C) φ hζ ρ₀ b₀ (ofLusztigForm _ K (s ^ C.index) u) :=
    fun u => e.symm_apply_eq.2 (hb u).symm
  have hE : ∀ n, Φ (ρ₀ (E (RootDatum.rootLattice C) B₀ ζ₀ i n)) =
      baseChangeRep (RootDatum.rootLattice C) φ hζ ρ₀ b₀
        (E (RootDatum.rootLattice C) K (s ^ C.index) i n) :=
    fun n => hu ⟨_, Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, n, rfl⟩))⟩
  have hF : ∀ n, Φ (ρ₀ (F (RootDatum.rootLattice C) B₀ ζ₀ i n)) =
      baseChangeRep (RootDatum.rootLattice C) φ hζ ρ₀ b₀
        (F (RootDatum.rootLattice C) K (s ^ C.index) i n) :=
    fun n => hu ⟨_, Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, n, rfl⟩))⟩
  have hP : ∀ μ, Φ (weightProj ρ₀ μ) =
      weightProj (baseChangeRep (RootDatum.rootLattice C) φ hζ ρ₀ b₀) μ := fun μ =>
    e.symm_apply_eq.2 (toMatrixAlgEquiv_weightProj_of_baseChange hζ hb hρ₀ μ).symm
  have hv : Units.map (φ : B₀ →* K) (ζ₀ ^ C.d i) = qRoot C s i := by
    rw [map_pow, hζ, qRoot]
  have h1 := ringHom_map_braidElt Φ hΦ (ζ₀ ^ C.d i)
    (fun n => ρ₀ (E (RootDatum.rootLattice C) B₀ ζ₀ i n))
    (fun n => ρ₀ (F (RootDatum.rootLattice C) B₀ ζ₀ i n)) (coordProj (weightProj ρ₀) i) N
    (fun n hn => (hN i n hn).1) (fun n hn => (hN i n hn).2)
  have h2 := ringHom_map_braidElt Φ hΦ (ζ₀ ^ C.d i)⁻¹
    (fun n => ρ₀ (F (RootDatum.rootLattice C) B₀ ζ₀ i n))
    (fun n => ρ₀ (E (RootDatum.rootLattice C) B₀ ζ₀ i n))
    (fun n => coordProj (weightProj ρ₀) i (-n)) N
    (fun n hn => (hN i n hn).2) (fun n hn => (hN i n hn).1)
  simp only [hE, hF, ringHom_map_coordProj Φ _ hf, hP, map_inv, hv] at h1 h2
  have key := braidElt_mul_braidElt_inv_of_isDomain hq (isTypeOne_of_baseChange hζ hb hρ₀)
    (Pi.basisFun K ι) i
  refine ⟨hΦinj ?_, hΦinj ?_⟩
  · rw [map_mul, h1, h2, map_one]
    exact key.1
  · rw [map_mul, h1, h2, map_one]
    exact key.2

/-- The crossing of a lattice module with itself, with units as values of the diagonal factor, is
bijective, with an inverse over the ring of the lattice. -/
theorem bijective_crossingMap (hφ : Function.Injective φ)
    (hζ : Units.map (φ : B₀ →* K) ζ₀ = s ^ C.index)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (hρ₀ : IsTypeOne ρ₀) (b₀ : Basis ι B₀ V₀)
    {N : ℕ} (hN : ∀ i t, N ≤ t → ρ₀ (E (RootDatum.rootLattice C) B₀ ζ₀ i t) = 0 ∧
      ρ₀ (F (RootDatum.rootLattice C) B₀ ζ₀ i t) = 0)
    (hf : (Function.support (weightProj ρ₀)).Finite) (χ : (I → ℤ) → (I → ℤ) → B₀ˣ)
    (w : List I) :
    Function.Bijective
      (crossingMap (fun x y => (χ x y : B₀)) (fun i => ζ₀ ^ C.d i) ρ₀ ρ₀ w) := by
  refine (TensorProduct.comm B₀ V₀ V₀).bijective.comp ((Module.End.isUnit_iff _).1
    (IsUnit.map _ (isUnit_rMatrixFormula _ (fun x y => ((χ x y)⁻¹ : B₀ˣ).val) _ _ _ _ _ _ _
      (fun x y => (χ x y).mul_inv) hρ₀.weightProj_mul_self
      (fun _ _ h => hρ₀.weightProj_mul_of_ne h) hf (hρ₀.finsum_weightProj hf)
      hρ₀.weightProj_mul_self (fun _ _ h => hρ₀.weightProj_mul_of_ne h) hf
      (hρ₀.finsum_weightProj hf) (fun i => by rw [E_zero, map_one])
      (fun i => by rw [F_zero, map_one]) (fun i => by rw [E_zero, map_one])
      (fun i => by rw [F_zero, map_one]) (fun i t u => by rw [← map_mul, E_mul_E, map_smul])
      (fun i t u => by rw [← map_mul, E_mul_E, map_smul]) N
      (fun i t ht => (hN i t ht).1) (fun i t ht => (hN i t ht).2)
      (fun i t ht => (hN i t ht).1) (fun i t ht => (hN i t ht).2)
      (fun i => (braidElt_mul_braidElt_inv hφ hζ hq hρ₀ b₀ hN hf i).1)
      (fun i => (braidElt_mul_braidElt_inv hφ hζ hq hρ₀ b₀ hN hf i).2)
      (fun i => (braidElt_mul_braidElt_inv hφ hζ hq hρ₀ b₀ hN hf i).1)
      (fun i => (braidElt_mul_braidElt_inv hφ hζ hq hρ₀ b₀ hN hf i).2) w)))

end Bijective

end Export
