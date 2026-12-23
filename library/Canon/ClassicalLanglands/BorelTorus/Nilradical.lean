import Canon.ClassicalLanglands.AdjointComodule
import Canon.ClassicalLanglands.BorelTorus
import Mathlib.Algebra.Category.CommHopfAlgCat
import Mathlib.RingTheory.Flat.Basic

/-!
# The Lie algebra of the unipotent radical of a parabolic subgroup

Let `Q` be a parabolic subgroup of `G = Spec H` with unipotent radical `N`. The conjugation on `G`
by a subgroup `M` of `Q`, such as a Levi subgroup, preserves `N`, so `n = Lie N ⊆ Lie G` is stable
under `M`. The case in use is that of a Borel subgroup `B` and its maximal torus `T`.

## Main definitions

* `HopfAlgebra.BorelTorus.IsParabolicRadical`: a parabolic subgroup and its unipotent radical.
* `HopfAlgebra.BorelTorus.radicalLie`: the subspace `n` of `Lie G`.
* `HopfAlgebra.BorelTorus.radicalComodule`: `n` as a representation of `M`.
-/

noncomputable section

open TensorProduct WithConv Coalgebra

universe u v

namespace FDComod

variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A] [Coalgebra k A]

/-- The coaction on a subspace `W` with `coact W ⊆ W ⊗ A`. -/
def subCoact (M : FDComod k A) (W : Submodule k M)
    (h : ∀ w ∈ W, M.coact w ∈ LinearMap.range (W.subtype.rTensor A)) :
    W →ₗ[k] W ⊗[k] A :=
  (LinearEquiv.ofInjective (W.subtype.rTensor A)
      (Module.Flat.rTensor_preserves_injective_linearMap _ W.injective_subtype)).symm.toLinearMap ∘ₗ
    (M.coact ∘ₗ W.subtype).codRestrict _ fun w => h w w.2

theorem rTensor_subtype_subCoact (M : FDComod k A) (W : Submodule k M)
    (h : ∀ w ∈ W, M.coact w ∈ LinearMap.range (W.subtype.rTensor A)) (w : W) :
    W.subtype.rTensor A (subCoact M W h w) = M.coact w := by
  simp [subCoact]
  rfl

/-- A subspace `W` of a representation `M` with `coact W ⊆ W ⊗ A`, as a representation. -/
def subrep (M : FDComod k A) (W : Submodule k M)
    (h : ∀ w ∈ W, M.coact w ∈ LinearMap.range (W.subtype.rTensor A)) : FDComod k A where
  carrier := W
  coact := subCoact M W h
  coassoc := by
    refine LinearMap.ext fun w =>
      Module.Flat.rTensor_preserves_injective_linearMap (M := A ⊗[k] A) _ W.injective_subtype ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    have e1 : ∀ z : W ⊗[k] A,
        W.subtype.rTensor (A ⊗[k] A)
            (TensorProduct.assoc k W A A ((subCoact M W h).rTensor A z)) =
          TensorProduct.assoc k M A A (M.coact.rTensor A (W.subtype.rTensor A z)) := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x a =>
        simp only [LinearMap.rTensor_tmul, Submodule.subtype_apply,
          ← rTensor_subtype_subCoact M W h x]
        induction subCoact M W h x using TensorProduct.induction_on with
        | zero => simp
        | add y z hy hz => simp only [map_add, TensorProduct.add_tmul, hy, hz]
        | tmul y b => simp
    rw [e1, rTensor_subtype_subCoact, M.coassoc_apply, ← LinearMap.comp_apply (W.subtype.rTensor _),
      LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply,
      rTensor_subtype_subCoact]
  counit := by
    refine LinearMap.ext fun w =>
      Module.Flat.rTensor_preserves_injective_linearMap (M := k) _ W.injective_subtype ?_
    simp only [LinearMap.comp_apply]
    rw [← LinearMap.comp_apply (W.subtype.rTensor _),
      LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply,
      rTensor_subtype_subCoact, M.counit_apply]
    simp

theorem rTensor_subtype_sub_coact (M : FDComod k A) (W : Submodule k M)
    (h : ∀ w ∈ W, M.coact w ∈ LinearMap.range (W.subtype.rTensor A)) (w : W) :
    W.subtype.rTensor A ((M.subrep W h).coact w) = M.coact w :=
  rTensor_subtype_subCoact M W h w

end FDComod

namespace HopfAlgebra.BorelTorus

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (P : BorelTorus k H X)

/-- The Lie algebra `n` of `N` inside `Lie G`: the point derivations that kill the ideal of `N`. The
closed subgroup `N` is the unipotent radical of `B` unless another one is given. -/
def radicalLie (N : Ideal H := P.radical) : Submodule k (PointDerivation k H) :=
  ⨅ a ∈ N, LinearMap.ker
    ((LinearMap.applyₗ a : (H →ₗ[k] k) →ₗ[k] k) ∘ₗ PointDerivation.toForm k H)

theorem mem_radicalLie {N : Ideal H} {ξ : PointDerivation k H} :
    ξ ∈ P.radicalLie N ↔ ∀ a ∈ N, PointDerivation.toForm k H ξ a = 0 := by
  simp [radicalLie]

theorem radicalLie_le_borelLie : P.radicalLie ≤ P.borelLie := fun _ hξ =>
  P.mem_borelLie.mpr fun a ha => P.mem_radicalLie.mp hξ a (P.isUnipotentRadical.1.1 ha)

/-- The ideal `Q` cuts out a parabolic subgroup of `G`, a smooth connected closed subgroup that
contains `B`, and `N` cuts out its unipotent radical, its largest smooth connected normal subgroup
all of whose points are unipotent. -/
def IsParabolicRadical (Q N : Ideal H) : Prop :=
  Q ≤ P.borel ∧ IsOppositeBorelPair.IsSmoothConnected k Q ∧ IsLeast {I : Ideal H | Q ≤ I ∧
    IsOppositeBorelPair.IsSmoothConnected k I ∧
    (∀ (R : Type u) [CommRing R] [Algebra k R] (g h : (WithConv (H →ₐ[k] R))ˣ),
      (∀ a ∈ Q, g.val.ofConv a = 0) → (∀ a ∈ I, h.val.ofConv a = 0) →
        ∀ a ∈ I, (g * h * g⁻¹).val.ofConv a = 0) ∧
    ∀ h : H →ₐ[k] k, (∀ a ∈ I, h a = 0) → IsUnipotentPoint k h} N

/-- A Borel subgroup is parabolic. -/
theorem isParabolicRadical : P.IsParabolicRadical P.borel P.radical :=
  ⟨le_rfl, P.isBorel.1.1, P.isUnipotentRadical⟩

variable {P} {A : Type u} [CommRing A] [HopfAlgebra k A] {M : H →ₐc[k] A} {Q N : Ideal H}

/-- Conjugation by a subgroup `M` of a parabolic subgroup preserves the ideal of the radical. -/
theorem IsParabolicRadical.map_conjugationAlgHom_eq_zero (hQ : P.IsParabolicRadical Q N)
    (hM : Q ≤ RingHom.ker (M : H →ₐ[k] A)) {a : H} (ha : a ∈ N) :
    Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k N) (M : H →ₐ[k] A)
      (conjugationAlgHom k H a) = 0 := by
  let φ := Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k N) (M : H →ₐ[k] A)
  have h := hQ.2.2.1.2.2.1 _
    (Points.ofAlgHom k H (φ.comp Algebra.TensorProduct.includeRight))
    (Points.ofAlgHom k H (φ.comp Algebra.TensorProduct.includeLeft))
    (fun b hb => by
      have hb' : M b = 0 := hM hb
      simp [φ, Points.val_ofAlgHom, hb'])
    (fun b hb => by
      simp [φ, Points.val_ofAlgHom, Ideal.Quotient.eq_zero_iff_mem.mpr hb])
    a ha
  rw [← comp_conjugationAlgHom] at h
  simpa [φ, Points.val_ofAlgHom] using h

variable [Algebra.FiniteType k H]

/-- `n` is stable under the adjoint action of `M`. -/
theorem IsParabolicRadical.coact_mem (hQ : P.IsParabolicRadical Q N)
    (hM : Q ≤ RingHom.ker (M : H →ₐ[k] A)) (ξ : PointDerivation k H) (hξ : ξ ∈ P.radicalLie N) :
    ((adjointComodule k H).restrict M.toCoalgHom).coact ξ ∈
      LinearMap.range ((P.radicalLie N).subtype.rTensor A) := by
  classical
  let π : H →ₐ[k] A := M
  let z := π.toLinearMap.lTensor (PointDerivation k H) (adjointCoact k H ξ)
  have h1 : ∀ a ∈ N, evalTensor k H A z a = 0 := by
    intro a ha
    have e : ∀ w : PointDerivation k H ⊗[k] H,
        evalTensor k H _ (π.toLinearMap.lTensor (PointDerivation k H) w) a =
          π (evalTensor k H H w a) := by
      intro w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
      | tmul η b => simp
    let ξ' : (H ⧸ N) →ₗ[k] k :=
      (Submodule.liftQ (N.restrictScalars k) (PointDerivation.toForm k H ξ)
        fun b hb => P.mem_radicalLie.mp hξ b hb) ∘ₗ
          (Submodule.Quotient.restrictScalarsEquiv k N).symm.toLinearMap
    have e2 : ∀ w : H ⊗[k] H,
        π (TensorProduct.lid k H ((PointDerivation.toForm k H ξ).rTensor H w)) =
          TensorProduct.lid k A (ξ'.rTensor A
            (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k N) π w)) := by
      intro w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x y =>
        simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul,
          Algebra.TensorProduct.map_tmul]
        rfl
    rw [e, evalTensor_adjointCoact, conjugatedForm_apply, e2,
      hQ.map_conjugationAlgHom_eq_zero hM ha]
    simp
  let b := Module.Basis.ofVectorSpace k A
  have key : ∀ (w : PointDerivation k H ⊗[k] A) i (f : H),
      b.repr (evalTensor k H _ w f) i =
        PointDerivation.toForm k H (TensorProduct.equivFinsuppOfBasisRight b w i) f := by
    intro w i f
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | tmul η c => simp [mul_comm]
  show z ∈ _
  rw [← (TensorProduct.equivFinsuppOfBasisRight b).symm_apply_apply z,
    TensorProduct.equivFinsuppOfBasisRight_symm_apply]
  refine Submodule.sum_mem _ fun i _ => ?_
  exact ⟨⟨_, P.mem_radicalLie.mpr fun a ha =>
    (key z i a).symm.trans (by rw [h1 a ha]; simp)⟩ ⊗ₜ[k] b i, rfl⟩

variable (P) in
/-- `n` is stable under the adjoint action of `T`. -/
theorem radicalLie_coact_mem (ξ : PointDerivation k H) (hξ : ξ ∈ P.radicalLie) :
    ((adjointComodule k H).restrict P.torus.toCoalgHom).coact ξ ∈
      LinearMap.range (P.radicalLie.subtype.rTensor (AddMonoidAlgebra k X)) :=
  P.isParabolicRadical.coact_mem P.borel_le_ker_torus ξ hξ

variable (P) in
/-- The torus `T` with its inclusion into `G`. -/
abbrev torusOver : CategoryTheory.Under (CommHopfAlgCat.of k H) where
  left := ⟨⟨⟩⟩
  right := .of k (AddMonoidAlgebra k X)
  hom := CommHopfAlgCat.ofHom P.torus

variable (P) in
/-- The Lie algebra `n` of the unipotent radical `N` of a parabolic subgroup `Q` of `G`, as the
representation by conjugation of a group `M` over `Q`, such as a Levi subgroup: the restriction to
`M` of the adjoint representation of `G`, on the subspace `n` of the tangent vectors killing the
ideal of `N`. By default `Q` is the Borel subgroup `B` and `M` its torus `T`; for a connected
reductive group this is the sum of the root lines of the positive roots. The line bundle `R` on
`Bun_T`, whose square is the determinant bundle, is formed from it.

See more: glc-i-construction-functor p.11
Convention: `M` may be any affine group with a homomorphism to the parabolic subgroup `Q`, in the source it is a Levi subgroup; `Q` contains the chosen Borel subgroup `B`, and unless given `Q` is `B` and `M` is the torus `T`. `G` may be any affine algebraic group over an algebraically closed field; in the source it is connected and reductive, in characteristic zero. -/
def radicalComodule (Q : Ideal H := P.borel) (N : Ideal H := P.radical)
    (M : CategoryTheory.Under (CommHopfAlgCat.of k H) := P.torusOver)
    (hQ : P.IsParabolicRadical Q N := by exact HopfAlgebra.BorelTorus.isParabolicRadical _)
    (hM : Q ≤ RingHom.ker (M.hom.hom : H →ₐ[k] M.right) := by
      exact HopfAlgebra.BorelTorus.borel_le_ker_torus _) :
    FDComod k M.right :=
  ((adjointComodule k H).restrict M.hom.hom.toCoalgHom).subrep (P.radicalLie N) (hQ.coact_mem hM)

end HopfAlgebra.BorelTorus

end
