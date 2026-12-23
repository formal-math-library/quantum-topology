/-
The R-matrix of Rep_q(G) on objects that are free of finite rank.
-/
import Canon.QuantumGroup.LusztigRepBraiding
import Canon.Lemmas.QuantumGroup.LusztigRep.QuasiAction
import Canon.Lemmas.QuantumGroup.QuasiRFamily.Exists
import Canon.Lemmas.QuantumGroup.QuasiRFamily.Unique

/-!
# The R-matrix of `Rep_q(G)`

For the data `D` of a form `B` and a root of `q`, the R-matrix of two objects `V`, `W` of
`Rep_q(G)` is `R = Θ Π`: with `Π` the multiplication of the tensors of vectors of degrees `x`,
`y` by `q^(-B (x, y))` and `Θ` the quasi-R-matrix, each leg acting on the factor in its place.
The exchange of the factors after `R` is the braiding `V ⊗ W → W ⊗ V` that is the inverse of
Lusztig's braiding `W ⊗ V → V ⊗ W`.

* `ChainFactorization.rMatrix D V W`: the R-matrix.
* `ChainFactorization.twistSqInv D V`: the inverse square of the twist of this braiding.
-/

open TensorProduct QuantumGroup

universe u

noncomputable section

namespace ChainFactorization

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ}

section CommRing

variable {k : Type u} [CommRing k] {q : kˣ}

variable (G q) in
open Classical in
/-- The quasi-R-matrix of `G` at `q`, the only family with the property
`RestrictedUq.IsQuasiRMatrix`. -/
def quasiFamily : (I →₀ ℤ) → RestrictedUq (RootDatum.rootLattice G.cartan) k q ⊗[k]
    RestrictedUq (RootDatum.rootLattice G.cartan) k q :=
  (RestrictedUq.exists_isQuasiRMatrix (B := k) (ζ := q) G.isFiniteType).choose

open Classical in
theorem isQuasiRMatrix_quasiFamily :
    RestrictedUq.IsQuasiRMatrix G.cartan k q (quasiFamily G q) :=
  (RestrictedUq.exists_isQuasiRMatrix (B := k) (ζ := q) G.isFiniteType).choose_spec

/-- The action of the tensor square of the quantum group of the root lattice on `V ⊗ W`:
`a ⊗ b` sends `v ⊗ w` to `(a v) ⊗ (b w)`. -/
def legAction (V W : LusztigRep G k q) :
    RestrictedUq (RootDatum.rootLattice G.cartan) k q ⊗[k]
        RestrictedUq (RootDatum.rootLattice G.cartan) k q →ₐ[k]
      Module.End k (V.V ⊗[k] W.V) :=
  Module.endTensorEndAlgHom.comp
    (Algebra.TensorProduct.map (V.ρ.comp (RestrictedUq.ofRootLattice G.latticeDatum k q))
      (W.ρ.comp (RestrictedUq.ofRootLattice G.latticeDatum k q)))

/-- The two actions of the tensor square differ by the exchange of the factors. -/
theorem legAction_eq_conj (V W : LusztigRep G k q)
    (t : RestrictedUq (RootDatum.rootLattice G.cartan) k q ⊗[k]
      RestrictedUq (RootDatum.rootLattice G.cartan) k q) :
    legAction V W t = (TensorProduct.comm k W.V V.V).conjAlgEquiv k
      (LusztigRep.flipAction W V t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => exact TensorProduct.ext' fun v w => rfl
  | add s t hs ht => rw [map_add, map_add, map_add, hs, ht]

/-- The action of the quasi-R-matrix on `V ⊗ W`, each leg on the factor in its place. -/
def quasiOperator (V W : FreeLusztigRep G k q) : Module.End k (V.obj.V ⊗[k] W.obj.V) :=
  ∑ᶠ ν, legAction V.obj W.obj (quasiFamily G q ν)

/-- The action of the quasi-R-matrix is the one with exchanged legs on `W ⊗ V`, conjugated by
the exchange of the factors. -/
theorem quasiOperator_eq_conj (V W : FreeLusztigRep G k q) :
    quasiOperator V W = (TensorProduct.comm k W.obj.V V.obj.V).conjAlgEquiv k
      (∑ᶠ ν, LusztigRep.flipAction W.obj V.obj (quasiFamily G q ν)) := by
  rw [quasiOperator]
  refine Eq.trans (finsum_congr fun ν => legAction_eq_conj _ _ _) ?_
  exact ((((TensorProduct.comm k W.obj.V V.obj.V).conjAlgEquiv k).toLinearEquiv.toAddEquiv
    ).map_finsum _).symm

/-- The operator that multiplies the tensors of vectors of degrees `x`, `y` by `c x y`. -/
def diagonalOperator (c : Λ → Λ → kˣ) (V W : FreeLusztigRep G k q) :
    Module.End k (V.obj.V ⊗[k] W.obj.V) :=
  ∑ᶠ p : Λ × Λ, ((c p.1 p.2 : kˣ) : k) • TensorProduct.map (V.obj.proj p.1) (W.obj.proj p.2)

theorem diagonalOperator_tmul (c : Λ → Λ → kˣ) (V W : FreeLusztigRep G k q) {x y : Λ}
    {v : V.obj.V} {w : W.obj.V} (hv : v ∈ V.obj.weight x) (hw : w ∈ W.obj.weight y) :
    diagonalOperator c V W (v ⊗ₜ[k] w) = ((c x y : kˣ) : k) • (v ⊗ₜ[k] w) := by
  classical
  obtain ⟨S, hS⟩ := V.obj.exists_finset_weight
  obtain ⟨T, hT⟩ := W.obj.exists_finset_weight
  have hz : ∀ (Z : FreeLusztigRep G k q) (U : Finset Λ), (⨆ z ∈ U, Z.obj.weight z = ⊤) →
      ∀ z ∉ U, Z.obj.proj z = 0 := fun Z U hU z hzU =>
    Z.obj.linearMap_ext_of_finset hU fun z' hz' u hu =>
      Z.obj.proj_of_mem_of_ne hu fun e => hzU (e ▸ hz')
  rw [diagonalOperator, finsum_eq_sum_of_support_subset _ (s := insert x S ×ˢ insert y T)
    fun p hp => ?_, LinearMap.sum_apply, Finset.sum_eq_single (x, y)]
  · simp [V.obj.proj_of_mem hv, W.obj.proj_of_mem hw]
  · rintro ⟨a, b⟩ - hab
    rw [LinearMap.smul_apply, TensorProduct.map_tmul]
    by_cases ha : x = a
    · rw [W.obj.proj_of_mem_of_ne hw fun hb => hab (by rw [ha, hb]), TensorProduct.tmul_zero,
        smul_zero]
    · rw [V.obj.proj_of_mem_of_ne hv ha, TensorProduct.zero_tmul, smul_zero]
  · intro h
    simp at h
  · rw [Finset.mem_coe, Finset.mem_product]
    by_contra hcon
    refine hp ?_
    rcases not_and_or.1 hcon with h | h
    · dsimp only
      rw [hz V S hS p.1 fun hh => h (Finset.mem_insert_of_mem hh)]
      simp
    · dsimp only
      rw [hz W T hT p.2 fun hh => h (Finset.mem_insert_of_mem hh)]
      simp

/-- Two linear maps on a tensor product that agree on homogeneous tensors are equal. -/
theorem tensor_ext_homogeneous {M : Type*} [AddCommGroup M] [Module k M]
    {V W : FreeLusztigRep G k q} {f g : V.obj.V ⊗[k] W.obj.V →ₗ[k] M}
    (h : ∀ x, ∀ v ∈ V.obj.weight x, ∀ y, ∀ w ∈ W.obj.weight y, f (v ⊗ₜ[k] w) = g (v ⊗ₜ[k] w)) :
    f = g :=
  TensorProduct.ext (V.obj.linearMap_ext fun x v hv =>
    W.obj.linearMap_ext fun y w hw => h x v hv y w hw)

theorem isUnit_diagonalOperator (c : Λ → Λ → kˣ) (V W : FreeLusztigRep G k q) :
    IsUnit (diagonalOperator c V W) := by
  refine ⟨⟨diagonalOperator c V W, diagonalOperator (fun x y => (c x y)⁻¹) V W, ?_, ?_⟩, rfl⟩ <;>
    refine tensor_ext_homogeneous fun x v hv y w hw => ?_ <;>
    simp [Module.End.mul_apply, diagonalOperator_tmul _ V W hv hw, ← mul_smul]

/-- With exchanged legs the quasi-R-matrix fixes a homogeneous tensor up to tensors whose first
factor has a higher degree, and therefore is invertible. -/
theorem isUnit_finsum_flipAction (V W : FreeLusztigRep G k q) :
    IsUnit (∑ᶠ ν, LusztigRep.flipAction V.obj W.obj (quasiFamily G q ν)) := by
  classical
  have hΘ := isQuasiRMatrix_quasiFamily (G := G) (k := k) (q := q)
  have : Module.Finite k V.obj.V := V.property.1
  have : Module.Finite k W.obj.V := W.property.1
  obtain ⟨S, hS⟩ := V.obj.exists_finset_weight
  set f := ∑ᶠ ν, LusztigRep.flipAction V.obj W.obj (quasiFamily G q ν)
  let higher : Λ → Λ → Prop := fun y x =>
    ∃ ν : I →₀ ℤ, 0 ≤ ν ∧ ν ≠ 0 ∧ x + Finsupp.linearCombination ℤ G.root ν = y
  have : IsTrans Λ higher := ⟨by
    rintro a b c ⟨ν, h0, h1, rfl⟩ ⟨ν', h0', h1', rfl⟩
    refine ⟨ν' + ν, add_nonneg h0' h0, fun h => h1 ?_, by rw [map_add]; abel⟩
    exact le_antisymm (h ▸ le_add_of_nonneg_left h0') h0⟩
  have : Std.Irrefl higher := ⟨by
    rintro a ⟨ν, -, h1, h⟩
    rw [add_eq_left] at h
    exact h1 (G.linearCombination_root_injective (h.trans (map_zero _).symm))⟩
  have : IsStrictOrder Λ higher := { }
  suffices h : Function.Surjective f from
    (Module.End.isUnit_iff f).2 ⟨OrzechProperty.injective_of_surjective_endomorphism f h, h⟩
  suffices h : ∀ x, ∀ v ∈ V.obj.weight x, ∀ w, v ⊗ₜ[k] w ∈ LinearMap.range f by
    rw [← LinearMap.range_eq_top, Submodule.eq_top_iff']
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | add a b ha hb => exact add_mem ha hb
    | tmul v w =>
      have hv : v ∈ ⨆ x, V.obj.weight x := V.obj.iSup_weight ▸ Submodule.mem_top
      induction hv using Submodule.iSup_induction' with
      | mem x v hv => exact h x v hv w
      | zero => rw [TensorProduct.zero_tmul]; exact zero_mem _
      | add v v' _ _ h h' => rw [TensorProduct.add_tmul]; exact add_mem h h'
  suffices h : ∀ x ∈ (S : Set Λ), ∀ v ∈ V.obj.weight x, ∀ w, v ⊗ₜ[k] w ∈ LinearMap.range f by
    intro x v hv w
    by_cases hx : x ∈ S
    · exact h x hx v hv w
    · have h0 : v = 0 := by
        rw [← V.obj.proj_of_mem hv, show V.obj.proj x = 0 from
          V.obj.linearMap_ext_of_finset hS fun z hz u hu =>
            V.obj.proj_of_mem_of_ne hu fun e => hx (e ▸ hz), LinearMap.zero_apply]
      simp [h0]
  intro x hx
  refine (S.finite_toSet.wellFoundedOn (r := higher)).induction
    (P := fun x => ∀ v ∈ V.obj.weight x, ∀ w, v ⊗ₜ[k] w ∈ LinearMap.range f) hx
    fun x _ ih v hv w => ?_
  have hw : w ∈ ⨆ y, W.obj.weight y := W.obj.iSup_weight ▸ Submodule.mem_top
  induction hw using Submodule.iSup_induction' with
  | zero => rw [TensorProduct.tmul_zero]; exact zero_mem _
  | add w w' _ _ h h' => rw [TensorProduct.tmul_add]; exact add_mem h h'
  | mem y w hw =>
    set term := fun ν =>
      LusztigRep.flipAction V.obj W.obj (quasiFamily G q ν) (v ⊗ₜ[k] w)
    have hfin : (Function.support term).Finite :=
      (FreeLusztigRep.finite_setOf_flipAction_ne_zero V W hΘ).subset fun ν hν h0 => hν (by
        change LusztigRep.flipAction V.obj W.obj (quasiFamily G q ν) (v ⊗ₜ[k] w) = 0
        rw [h0, LinearMap.zero_apply])
    have hrest : ∀ ν, ν ≠ 0 → term ν ∈ LinearMap.range f := by
      intro ν hν
      by_cases hpos : 0 ≤ ν
      · obtain ⟨Θ₀, -, hd⟩ := id hΘ
        obtain ⟨n, a, b, hab, -, h2⟩ := hd ν
        have h2' : quasiFamily G q ν = ∑ s, RestrictedUq.ofLusztigForm _ k q (a s) ⊗ₜ[k]
            RestrictedUq.ofLusztigForm _ k q (b s) := h2
        have h3 : term ν = ∑ s,
            V.obj.ρ (RestrictedUq.ofRootLattice G.latticeDatum k q
                (RestrictedUq.ofLusztigForm _ k q (b s))) v ⊗ₜ[k]
              W.obj.ρ (RestrictedUq.ofRootLattice G.latticeDatum k q
                (RestrictedUq.ofLusztigForm _ k q (a s))) w := by
          change LusztigRep.flipAction V.obj W.obj (quasiFamily G q ν) (v ⊗ₜ[k] w) = _
          rw [h2', map_sum, LinearMap.sum_apply]
          rfl
        rw [h3]
        refine sum_mem fun s _ => ?_
        have hb := (V.obj.ofRootLattice_pos_apply hv (b s) (hab s).2.2.1 (hab s).2.2.2).1
        by_cases hxS : x + Finsupp.linearCombination ℤ G.root ν ∈ S
        · exact ih _ hxS ⟨ν, hpos, hν, rfl⟩ _ hb _
        · have h0 : V.obj.proj (x + Finsupp.linearCombination ℤ G.root ν) = 0 :=
            V.obj.linearMap_ext_of_finset hS fun z hz u hu =>
              V.obj.proj_of_mem_of_ne hu fun e => hxS (e ▸ hz)
          rw [← V.obj.proj_of_mem hb, h0, LinearMap.zero_apply, TensorProduct.zero_tmul]
          exact zero_mem _
      · change LusztigRep.flipAction V.obj W.obj (quasiFamily G q ν) (v ⊗ₜ[k] w) ∈ _
        rw [hΘ.eq_zero hpos, map_zero, LinearMap.zero_apply]
        exact zero_mem _
    have hsum : f (v ⊗ₜ[k] w) = ∑ ν ∈ insert 0 hfin.toFinset, term ν :=
      (FreeLusztigRep.finsum_flipAction_apply V W hΘ _).trans
        (finsum_eq_sum_of_support_subset _ fun ν hν =>
          Finset.mem_coe.2 (Finset.mem_insert_of_mem (hfin.mem_toFinset.2 hν)))
    have h0 : term 0 = v ⊗ₜ[k] w := by
      simp [term, hΘ.zero]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_insert_self 0 _), h0] at hsum
    rw [eq_sub_of_add_eq hsum.symm]
    exact sub_mem ⟨_, rfl⟩ (sum_mem fun ν hν => hrest ν (Finset.ne_of_mem_erase hν))

theorem isUnit_quasiOperator (V W : FreeLusztigRep G k q) : IsUnit (quasiOperator V W) :=
  quasiOperator_eq_conj V W ▸ (isUnit_finsum_flipAction W V).map
    ((TensorProduct.comm k W.obj.V V.obj.V).conjAlgEquiv k)

variable (D : RibbonDatum G k q)

/-- **The R-matrix** of two objects of `Rep_q(G)` that are free of finite rank: the operator `R`
on `V ⊗ W` with `R (v ⊗ w) = ∑ Θ_ν (q^(-B (x, y)) v ⊗ w)` for `v`, `w` of degrees `x`, `y`, the
first leg of `Θ_ν`, in `U⁻`, acting on `v` and the second, in `U⁺`, on `w`.  The library's tensor
product is the opposite of Lusztig's, so the source's braiding, which is `R` after the exchange
for his coproduct, is here `R` followed by the exchange.

See more: ganev-jordan-safronov p.18
See more: ganev-jordan-safronov p.30
Convention: `R(v ⊗ w) = q^(-(μ, ν)) Θ(v ⊗ w)` literally, `Θ` the unique quasi-R-matrix in `U⁻ ⊗ U⁺`; the library's coproduct is the opposite of Lusztig's, so the exchange after `R`, not before it, is the morphism of `Rep_q(G)`, and the source's braiding is read as that exchange after `R`. -/
def rMatrix (V W : FreeLusztigRep G k q) : Module.End k (V.obj.V ⊗[k] W.obj.V) :=
  quasiOperator V W * diagonalOperator (fun x y => (D.bicharacter x y)⁻¹) V W

theorem isUnit_rMatrix (V W : FreeLusztigRep G k q) : IsUnit (rMatrix D V W) :=
  (isUnit_quasiOperator V W).mul (isUnit_diagonalOperator _ V W)

/-- The inverse of the R-matrix. -/
def rMatrixInv (V W : FreeLusztigRep G k q) : Module.End k (V.obj.V ⊗[k] W.obj.V) :=
  ((isUnit_rMatrix D V W).unit⁻¹ : (Module.End k (V.obj.V ⊗[k] W.obj.V))ˣ)

/-- The R-matrix of `W` and `V` with the factors exchanged, an operator on `V ⊗ W`. -/
def rMatrixOp (V W : FreeLusztigRep G k q) : Module.End k (V.obj.V ⊗[k] W.obj.V) :=
  (TensorProduct.comm k W.obj.V V.obj.V).toLinearMap ∘ₗ rMatrix D W V ∘ₗ
    (TensorProduct.comm k V.obj.V W.obj.V).toLinearMap

/-- The inverse of `rMatrixOp`. -/
def rMatrixOpInv (V W : FreeLusztigRep G k q) : Module.End k (V.obj.V ⊗[k] W.obj.V) :=
  (TensorProduct.comm k W.obj.V V.obj.V).toLinearMap ∘ₗ rMatrixInv D W V ∘ₗ
    (TensorProduct.comm k V.obj.V W.obj.V).toLinearMap

@[simp]
theorem rMatrix_mul_rMatrixInv (V W : FreeLusztigRep G k q) :
    rMatrix D V W * rMatrixInv D V W = 1 :=
  (isUnit_rMatrix D V W).mul_val_inv

@[simp]
theorem rMatrixInv_mul_rMatrix (V W : FreeLusztigRep G k q) :
    rMatrixInv D V W * rMatrix D V W = 1 :=
  (isUnit_rMatrix D V W).val_inv_mul

/-- The Drinfeld morphism of `V`, read in `V` through the double dual:
`f (d v) = ev (c (v ⊗ f))`. -/
def drinfeldOperator (V : FreeLusztigRep G k q) : Module.End k V.obj.V :=
  haveI : Module.Finite k V.obj.V := V.property.1
  haveI : Module.Free k V.obj.V := V.property.2
  (Module.evalEquiv k V.obj.V).symm.toLinearMap ∘ₗ
    TensorProduct.curry (contractLeft k V.obj.V ∘ₗ
      (TensorProduct.comm k V.obj.V (Module.Dual k V.obj.V)).toLinearMap ∘ₗ
      rMatrix D V ⟨V.obj.dual, Module.dual_finite, Module.dual_free⟩)

/-- The inverse square `θ⁻²` of the twist on `V`: the twist followed by the Drinfeld morphism
multiplies degree `x` by `± q^B (x, 2ρ)`, and the sign disappears in the square.  For this
braiding, with `q^(-B)` on weights, the twist is `± q^(-B (λ, λ + 2ρ))` at highest weight `λ`.

See more: ganev-jordan-safronov p.19
Convention: given by the Drinfeld morphism of the braiding of `rMatrix` and `K_2ρ`, so independent of the sign `(-1)^φ`; that braiding, the source's `q^(-(μ, ν)) Θ`, has twist `± q^(-(λ, λ + 2ρ))`, so `θ⁻²` is `q^(2(λ, λ + 2ρ))` at highest weight `λ`. -/
def twistSqInv (V : FreeLusztigRep G k q) : Module.End k V.obj.V :=
  (∑ᶠ x : Λ, (((D.bicharacter x G.twoRho)⁻¹ : kˣ) : k) • V.obj.proj x) * drinfeldOperator D V *
    ((∑ᶠ x : Λ, (((D.bicharacter x G.twoRho)⁻¹ : kˣ) : k) • V.obj.proj x) * drinfeldOperator D V)

end CommRing

end ChainFactorization

end
