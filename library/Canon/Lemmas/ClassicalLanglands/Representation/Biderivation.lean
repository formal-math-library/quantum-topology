import Canon.Comodule.Forgetful
import Canon.Comodule.Symmetric
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Adjoint
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.CompleteReducibility
import Canon.Lemmas.ClassicalLanglands.Representation.HighestWeight.HomComodule
import Canon.Lemmas.Comodule.Simple
import Canon.Lemmas.Lie.CentralSplitting
import Canon.Lemmas.SatakeTheory.PinnedDerivations

/-!
# Endomorphisms of tensor products that are derivations in both factors

Let `ω` be an endomorphism of the tensor product of any two representations of a group that is
natural, symmetric and satisfies the Leibniz rule, as the Casimir element does. Its trace over the
first factor, with any endomorphism of this factor, is the action of a vector of the Lie algebra.
For a reductive group such that `ω` is not zero on irreducible representations of dimension at least
two, every vector of the derived algebra is found again from its action on the adjoint
representation by such a trace.

## Main definition

* `FDComod.IsBiderivation`.

## Main results

* `FDComod.IsBiderivation.exists_trace_eq`: traces over the first factor.
* `FDComod.IsBiderivation.exists_hom_trace_eq`: the adjoint representation.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory HopfAlgebra
open scoped TensorProduct

/-- Tensors are known by their entries in the first factor. -/
theorem TensorProduct.eq_zero_of_forall_lid_rTensor {k W V : Type*} [Field k]
    [AddCommGroup W] [Module k W] [AddCommGroup V] [Module k V] {t : W ⊗[k] V}
    (ht : ∀ η : Module.Dual k W, TensorProduct.lid k V (η.rTensor V t) = 0) : t = 0 := by
  let e := Module.Free.chooseBasis k W
  have key (i) (t : W ⊗[k] V) : TensorProduct.equivFinsuppOfBasisLeft e t i =
      TensorProduct.lid k V ((e.coord i).rTensor V t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul m a => simp [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul, Finsupp.mapRange_apply]
    | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  exact (TensorProduct.equivFinsuppOfBasisLeft e).injective (Finsupp.ext fun i ↦ by
    rw [key, ht, map_zero, Finsupp.zero_apply])

namespace FDComod

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] LieAlgebra.toModule

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- Endomorphisms of the tensor products of two representations that are natural, symmetric and
satisfy the Leibniz rule in the second factor, hence in both. -/
structure IsBiderivation (ω : ∀ V W : FDComod k H, V ⊗ W ⟶ V ⊗ W) : Prop where
  /-- Naturality in both factors. -/
  naturality {V V' W W' : FDComod k H} (f : V ⟶ V') (g : W ⟶ W') :
    (f ⊗ₘ g) ≫ ω V' W' = ω V W ≫ (f ⊗ₘ g)
  /-- Symmetry. -/
  braiding (V W : FDComod k H) : (β_ V W).hom ≫ ω W V = ω V W ≫ (β_ V W).hom
  /-- The Leibniz rule. -/
  leibniz (V W W' : FDComod k H) :
    (α_ V W W').hom ≫ ω V (W ⊗ W') = ω V W ▷ W' ≫ (α_ V W W').hom +
      (α_ V W W').hom ≫ V ◁ (β_ W W').hom ≫ (α_ V W' W).inv ≫ ω V W' ▷ W ≫
        (α_ V W' W).hom ≫ V ◁ (β_ W' W).hom

variable {ω : ∀ V W : FDComod k H, V ⊗ W ⟶ V ⊗ W}

/-- The endomorphism of the second factor given by a functional and a vector of the first. -/
def entry (ω : ∀ V W : FDComod k H, V ⊗ W ⟶ V ⊗ W) (W : FDComod k H) (η : Module.Dual k W) (w : W)
    (V : FDComod k H) : V →ₗ[k] V :=
  (TensorProduct.lid k V).toLinearMap ∘ₗ η.rTensor V ∘ₗ Hom.toLinearMap (ω W V) ∘ₗ
    TensorProduct.mk k W V w

/-- Vectors are known by their traces. -/
theorem eq_of_trace_eq {ξ ξ' : PointDerivation k H} (hξ : ∀ (V : FDComod k H) (b : V →ₗ[k] V),
    LinearMap.trace k V (b ∘ₗ V.lieAction ξ) = LinearMap.trace k V (b ∘ₗ V.lieAction ξ')) :
    ξ = ξ' := SatakeTheory.eq_of_differential_eq fun V ↦ LinearMap.ext fun v ↦
  Module.eval_apply_injective k (LinearMap.ext fun η ↦ by
    have h1 (f : V →ₗ[k] V) : LinearMap.trace k V (η.smulRight v ∘ₗ f) = η (f v) :=
      (LinearMap.trace_smulRight (η ∘ₗ f) v)
    exact (h1 _).symm.trans ((hξ V (η.smulRight v)).trans (h1 _)))

/-- The trace of a product with an endomorphism of rank one in the first factor. -/
theorem trace_entry (W : FDComod k H) (η : Module.Dual k W) (w : W) (V : FDComod k H)
    (b : V →ₗ[k] V) : LinearMap.trace k V (b ∘ₗ entry ω W η w V) =
      LinearMap.trace k (W ⊗[k] V)
        (TensorProduct.map (η.smulRight w) b ∘ₗ Hom.toLinearMap (ω W V)) := by
  have h1 (M : W ⊗[k] V →ₗ[k] W ⊗[k] V) : LinearMap.trace k V (b ∘ₗ
      (TensorProduct.lid k V).toLinearMap ∘ₗ η.rTensor V ∘ₗ M ∘ₗ TensorProduct.mk k W V w) =
        LinearMap.trace k (W ⊗[k] V) (TensorProduct.map (η.smulRight w) b ∘ₗ M) := by
    obtain ⟨t, rfl⟩ := (homTensorHomEquiv k W V W V).surjective M
    rw [homTensorHomEquiv_apply]
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]
    | tmul f g =>
      have h2 : b ∘ₗ (TensorProduct.lid k V).toLinearMap ∘ₗ η.rTensor V ∘ₗ
          TensorProduct.map f g ∘ₗ TensorProduct.mk k W V w = η (f w) • (b ∘ₗ g) :=
        LinearMap.ext fun v ↦ by simp
      have h3 : η.smulRight w ∘ₗ f = (η ∘ₗ f).smulRight w := rfl
      rw [TensorProduct.homTensorHomMap_apply, h2, map_smul, smul_eq_mul,
        ← TensorProduct.map_comp, LinearMap.trace_tensorProduct', h3, LinearMap.trace_smulRight]
      rfl
  exact h1 _

/-- The vector of a commutator. -/
theorem trace_lie_eq {W : FDComod k H} {a : W →ₗ[k] W} {ξ : PointDerivation k H}
    (hξ : ∀ (V : FDComod k H) (b : V →ₗ[k] V), LinearMap.trace k V (b ∘ₗ V.lieAction ξ) =
      LinearMap.trace k (W ⊗[k] V) (TensorProduct.map a b ∘ₗ Hom.toLinearMap (ω W V)))
    (x : PointDerivation k H) (V : FDComod k H) (b : V →ₗ[k] V) :
    LinearMap.trace k V (b ∘ₗ V.lieAction ⁅x, ξ⁆) = LinearMap.trace k (W ⊗[k] V)
      (TensorProduct.map (W.lieAction x ∘ₗ a - a ∘ₗ W.lieAction x) b ∘ₗ
        Hom.toLinearMap (ω W V)) := by
  let M : Module.End k (W ⊗[k] V) := Hom.toLinearMap (ω W V)
  let A : Module.End k (W ⊗[k] V) := TensorProduct.map a b
  let X : Module.End k (W ⊗[k] V) := (W.lieAction x).rTensor V
  let Y : Module.End k (W ⊗[k] V) := (V.lieAction x).lTensor W
  have hL : M * (X + Y) = (X + Y) * M := by
    rw [show X + Y = (W ⊗ V : FDComod k H).lieAction x from (lieAction_tensorObj W V x).symm]
    exact LinearMap.ext (lieAction_comm_of_mem_homSubmodule _ _ (ω W V).2 x)
  have h1 : TensorProduct.map (W.lieAction x ∘ₗ a - a ∘ₗ W.lieAction x) b = X * A - A * X :=
    TensorProduct.ext' fun w v ↦ by
      simp [X, A, TensorProduct.sub_tmul]
  have h2 : TensorProduct.map a (b ∘ₗ V.lieAction x - V.lieAction x ∘ₗ b) = A * Y - Y * A :=
    TensorProduct.ext' fun w v ↦ by
      simp [Y, A, TensorProduct.tmul_sub]
  have h3 := hξ V (b ∘ₗ V.lieAction x - V.lieAction x ∘ₗ b)
  rw [h2] at h3
  rw [h1]
  change _ = LinearMap.trace k (W ⊗[k] V) ((X * A - A * X) * M)
  change _ = LinearMap.trace k (W ⊗[k] V) ((A * Y - Y * A) * M) at h3
  have h4 : (X * A - A * X) * M =
      (A * Y - Y * A) * M + ((X + Y) * (A * M) - (A * M) * (X + Y)) := by
    rw [mul_assoc A M, hL]
    simp only [sub_mul, add_mul, mul_add, mul_assoc]
    abel
  rw [h4, map_add, map_sub, LinearMap.trace_mul_comm k (X + Y), sub_self, add_zero, ← h3,
    LieHom.map_lie, Ring.lie_def]
  change LinearMap.trace k V (b * (V.lieAction x * V.lieAction ξ - V.lieAction ξ * V.lieAction x)) =
    LinearMap.trace k V ((b * V.lieAction x - V.lieAction x * b) * V.lieAction ξ)
  rw [mul_sub, sub_mul, map_sub, map_sub, ← mul_assoc, ← mul_assoc,
    LinearMap.trace_mul_cycle k b (V.lieAction ξ) (V.lieAction x)]

namespace IsBiderivation

variable (h : IsBiderivation ω)
include h

/-- Matrix entries in the first factor are natural. -/
theorem entry_comm (W : FDComod k H) (η : Module.Dual k W) (w : W) {V V' : FDComod k H}
    (f : V ⟶ V') (v : V) :
    entry ω W η w V' (Hom.toLinearMap f v) = Hom.toLinearMap f (entry ω W η w V v) := by
  have h1 : Hom.toLinearMap (ω W V') (w ⊗ₜ[k] Hom.toLinearMap f v) =
      (Hom.toLinearMap f).lTensor W (Hom.toLinearMap (ω W V) (w ⊗ₜ[k] v)) :=
    LinearMap.congr_fun (congrArg Hom.toLinearMap (h.naturality (𝟙 W) f)) (w ⊗ₜ[k] v)
  have h2 (t : W ⊗[k] V) : TensorProduct.lid k V' (η.rTensor V' ((Hom.toLinearMap f).lTensor W t)) =
      Hom.toLinearMap f (TensorProduct.lid k V (η.rTensor V t)) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  exact (congrArg (fun t ↦ TensorProduct.lid k V' (η.rTensor V' t)) h1).trans (h2 _)

/-- Matrix entries in the first factor are derivations. -/
theorem entry_tmul (W : FDComod k H) (η : Module.Dual k W) (w : W) (V V' : FDComod k H)
    (v : V) (v' : V') : entry ω W η w (V ⊗ V') (v ⊗ₜ[k] v') =
      entry ω W η w V v ⊗ₜ[k] v' + v ⊗ₜ[k] entry ω W η w V' v' := by
  have h1 : Hom.toLinearMap (ω W (V ⊗ V')) (w ⊗ₜ[k] (v ⊗ₜ[k] v')) =
      TensorProduct.assoc k W V V' (Hom.toLinearMap (ω W V) (w ⊗ₜ[k] v) ⊗ₜ[k] v') +
      (TensorProduct.comm k V' V).toLinearMap.lTensor W
        (TensorProduct.assoc k W V' V (Hom.toLinearMap (ω W V') (w ⊗ₜ[k] v') ⊗ₜ[k] v)) :=
    LinearMap.congr_fun (congrArg Hom.toLinearMap (h.leibniz W V V')) ((w ⊗ₜ[k] v) ⊗ₜ[k] v')
  have h2 (t : W ⊗[k] V) : TensorProduct.lid k (V ⊗[k] V') (η.rTensor (V ⊗[k] V')
      (TensorProduct.assoc k W V V' (t ⊗ₜ[k] v'))) =
        TensorProduct.lid k V (η.rTensor V t) ⊗ₜ[k] v' := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [TensorProduct.smul_tmul']
    | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
  have h3 (t : W ⊗[k] V') : TensorProduct.lid k (V ⊗[k] V') (η.rTensor (V ⊗[k] V')
      ((TensorProduct.comm k V' V).toLinearMap.lTensor W
        (TensorProduct.assoc k W V' V (t ⊗ₜ[k] v)))) =
        v ⊗ₜ[k] TensorProduct.lid k V' (η.rTensor V' t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp
    | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add, hx, hy]
  refine (congrArg (fun t ↦ TensorProduct.lid k (V ⊗[k] V') (η.rTensor (V ⊗[k] V') t)) h1).trans ?_
  rw [map_add, map_add, h2, h3]
  rfl

/-- Matrix entries in the first factor are the actions of vectors of the Lie algebra. -/
theorem exists_lieAction_eq_entry (W : FDComod k H) (η : Module.Dual k W) (w : W) :
    ∃ ξ : PointDerivation k H, ∀ V : FDComod k H, V.lieAction ξ = entry ω W η w V := by
  let N : (forgetModule : FDComod k H ⥤ ModuleCat k) ⟶ forgetModule :=
    { app := fun V ↦ ModuleCat.ofHom (entry ω W η w V)
      naturality := fun V V' f ↦ ModuleCat.hom_ext (LinearMap.ext fun v ↦ h.entry_comm W η w f v) }
  let _ : (forgetModule : FDComod k H ⥤ ModuleCat k).Braided :=
    { braided := fun V V' ↦ ModuleCat.hom_ext (TensorProduct.ext' fun v v' ↦ rfl) }
  have _ (V : FDComod k H) : Module.Finite k ((forgetModule : FDComod k H ⥤ ModuleCat k).obj V) :=
    V.isFinite
  have hunit : entry ω W η w (𝟙_ (FDComod k H)) (1 : k) = 0 := by
    have h1 := h.entry_comm W η w (λ_ (𝟙_ (FDComod k H))).hom ((1 : k) ⊗ₜ[k] (1 : k))
    rw [h.entry_tmul] at h1
    have h2 : entry ω W η w (𝟙_ (FDComod k H)) ((1 : k) • (1 : k)) =
        entry ω W η w (𝟙_ (FDComod k H)) (1 : k) • (1 : k) +
          (1 : k) • entry ω W η w (𝟙_ (FDComod k H)) (1 : k) := h1
    rw [one_smul, one_smul, smul_eq_mul, mul_one] at h2
    exact left_eq_add.1 h2
  have hN : (forgetModule : FDComod k H ⥤ ModuleCat k).IsMonoidalDerivation N :=
    ⟨hunit, fun V V' v v' ↦ h.entry_tmul W η w V V' v v'⟩
  obtain ⟨ξ, hξ, -⟩ := SatakeTheory.existsUnique_pointDerivation (S := 𝟭 (FDComod k H)) forgetModule
    (Functor.leftUnitor _) N hN
  refine ⟨ξ, fun V ↦ LinearMap.ext fun v ↦ ?_⟩
  exact (hξ V v).symm

/-- **The trace over the first factor** is the action of a vector of the Lie algebra. -/
theorem exists_trace_eq (W : FDComod k H) (a : W →ₗ[k] W) :
    ∃ ξ : PointDerivation k H, ∀ (V : FDComod k H) (b : V →ₗ[k] V),
      LinearMap.trace k V (b ∘ₗ V.lieAction ξ) =
        LinearMap.trace k (W ⊗[k] V) (TensorProduct.map a b ∘ₗ Hom.toLinearMap (ω W V)) := by
  obtain ⟨t, rfl⟩ := (dualTensorHomEquiv k W W).surjective a
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, fun V b ↦ by simp⟩
  | add x y hx hy =>
    obtain ⟨ξ, hξ⟩ := hx
    obtain ⟨ξ', hξ'⟩ := hy
    refine ⟨ξ + ξ', fun V b ↦ ?_⟩
    simp only [map_add, LinearMap.comp_add, TensorProduct.map_add_left, LinearMap.add_comp, hξ, hξ']
  | tmul η w =>
    obtain ⟨ξ, hξ⟩ := h.exists_lieAction_eq_entry W η w
    exact ⟨ξ, fun V b ↦ hξ V ▸ trace_entry W η w V b⟩

/-- The trace of a symmetric family. -/
theorem trace_swap (V : FDComod k H) (a b : V →ₗ[k] V) :
    LinearMap.trace k (V ⊗[k] V) (TensorProduct.map a b ∘ₗ Hom.toLinearMap (ω V V)) =
      LinearMap.trace k (V ⊗[k] V) (TensorProduct.map b a ∘ₗ Hom.toLinearMap (ω V V)) := by
  let c := TensorProduct.comm k V V
  have h1 (t) : Hom.toLinearMap (ω V V) (c t) = c (Hom.toLinearMap (ω V V) t) :=
    LinearMap.congr_fun (congrArg Hom.toLinearMap (h.braiding V V)) t
  have h2 : TensorProduct.map a b ∘ₗ Hom.toLinearMap (ω V V) =
      c.conj (TensorProduct.map b a ∘ₗ Hom.toLinearMap (ω V V)) := LinearMap.ext fun t ↦ by
    obtain ⟨t, rfl⟩ := c.surjective t
    rw [LinearEquiv.conj_apply_apply, c.symm_apply_apply, LinearMap.comp_apply, h1,
      LinearMap.comp_apply]
    exact LinearMap.congr_fun (TensorProduct.map_comp_comm_eq a b) _
  rw [h2, LinearMap.trace_conj']

variable [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]

/-- **Every vector of the derived algebra is a trace over the adjoint representation**: for an
endomorphism `z` of the adjoint representation the partial trace of `z ξ ⊗ 1` with `ω` is `ξ`. -/
theorem exists_hom_trace_eq (hH : IsReductive k H)
    (hne : ∀ V : FDComod k H, Simple V → 1 < Module.finrank k V → ω V V ≠ 0) :
    ∃ z : adjointComodule k H ⟶ adjointComodule k H,
      ∀ ξ ∈ LieAlgebra.derivedSeries k (PointDerivation k H) 1, ∀ (V : FDComod k H) (b : V →ₗ[k] V),
        LinearMap.trace k V (b ∘ₗ V.lieAction ξ) =
          LinearMap.trace k (adjointComodule k H ⊗[k] V) (TensorProduct.map
            (Hom.toLinearMap z ∘ₗ (adjointComodule k H).lieAction ξ) b ∘ₗ
              Hom.toLinearMap (ω (adjointComodule k H) V)) := by
  let g := PointDerivation k H
  let J := adjointComodule k H
  let D := LieAlgebra.derivedSeries k g 1
  have hJ (x y : g) : J.lieAction x y = ⁅x, y⁆ := lieAction_adjointComodule x y
  have had (x : g) : LieAlgebra.ad k g x = (J.lieAction x : g →ₗ[k] g) :=
    LinearMap.ext fun y ↦ (hJ x y).symm
  have := LieAlgebra.hasTrivialRadical_derivedSeries_of_radical_eq_center hH.radical_eq_center
  have hcompl := LieAlgebra.isCompl_center_derivedSeries_of_radical_eq_center hH.radical_eq_center
  -- the trace over the adjoint representation
  choose Φ hΦ using fun x : g ↦ h.exists_trace_eq J (J.lieAction x)
  let Ψ : g →ₗ[k] g :=
    { toFun := Φ
      map_add' := fun x y ↦ eq_of_trace_eq fun V b ↦ by
        simp only [hΦ, map_add, LinearMap.comp_add, TensorProduct.map_add_left, LinearMap.add_comp]
      map_smul' := fun c x ↦ eq_of_trace_eq fun V b ↦ by
        simp only [hΦ, map_smul, LinearMap.comp_smul, TensorProduct.map_smul_left,
          LinearMap.smul_comp, RingHom.id_apply] }
  have hlie (x y : g) : Ψ ⁅x, y⁆ = ⁅x, Ψ y⁆ := eq_of_trace_eq fun V b ↦ by
    refine (hΦ ⁅x, y⁆ V b).trans (Eq.trans ?_ (trace_lie_eq (hΦ y) x V b).symm)
    rw [LieHom.map_lie]
    rfl
  -- vectors that go to zero are orthogonal to all traces
  have hκ {x : g} (hx : Ψ x = 0) {a : J →ₗ[k] J} {ξ : g} (hξ : ∀ (V : FDComod k H) (b : V →ₗ[k] V),
      LinearMap.trace k V (b ∘ₗ V.lieAction ξ) =
        LinearMap.trace k (J ⊗[k] V) (TensorProduct.map a b ∘ₗ Hom.toLinearMap (ω J V))) :
      killingForm k g x ξ = 0 := by
    have h1 := hξ J (J.lieAction x)
    rw [h.trace_swap, ← hΦ, show Φ x = 0 from hx, map_zero, LinearMap.comp_zero, map_zero] at h1
    rw [killingForm_apply_apply, had, had]
    exact h1
  let I : LieSubmodule k g g :=
    { toSubmodule := LinearMap.ker Ψ ⊓ D.toSubmodule
      lie_mem := fun {y x} hx ↦ ⟨LinearMap.mem_ker.2 (by
        rw [hlie, LinearMap.mem_ker.1 hx.1, lie_zero]), D.lie_mem hx.2⟩ }
  -- the traces commute with these vectors
  have hcomm {x : g} (hx : x ∈ I) {a : J →ₗ[k] J} {ξ : g}
      (hξ : ∀ (V : FDComod k H) (b : V →ₗ[k] V), LinearMap.trace k V (b ∘ₗ V.lieAction ξ) =
        LinearMap.trace k (J ⊗[k] V) (TensorProduct.map a b ∘ₗ Hom.toLinearMap (ω J V))) :
      ⁅ξ, x⁆ = 0 := by
    have hmem : ⁅ξ, x⁆ ∈ D := D.lie_mem hx.2
    have h1 (y : g) : killingForm k g ⁅ξ, x⁆ y = 0 := by
      rw [← lie_skew, map_neg, LinearMap.neg_apply, LieModule.traceForm_apply_lie_apply, ← lie_skew,
        map_neg, neg_neg]
      exact hκ (LinearMap.mem_ker.1 hx.1) (trace_lie_eq hξ y)
    refine congrArg Subtype.val ((LieAlgebra.IsKilling.killingForm_nondegenerate k D).1
      ⟨⁅ξ, x⁆, hmem⟩ fun s ↦ ?_)
    rw [LieIdeal.killingForm_eq]
    exact h1 s
  have hzero {x : g} (hx : x ∈ I) (w : J) : Hom.toLinearMap (ω J J) (w ⊗ₜ[k] (x : J)) = 0 :=
    TensorProduct.eq_zero_of_forall_lid_rTensor fun η ↦ by
      obtain ⟨ξ, hξ⟩ := h.exists_lieAction_eq_entry J η w
      refine (LinearMap.congr_fun (hξ J) x).symm.trans ((hJ ξ x).trans ?_)
      exact hcomm hx fun V b ↦ hξ V ▸ trace_entry J η w V b
  have hI : I = ⊥ := by
    refine (eq_bot_or_exists_atom_le I).resolve_right fun ⟨S, hS, hSI⟩ ↦ ?_
    have hst (φ : H →ₗ[k] k) (v : J) (hv : v ∈ S.toSubmodule) : act φ J v ∈ S.toSubmodule :=
      act_mem_of_forall_lieAction (M := J) (W := S.toSubmodule)
        (fun ξ v hv ↦ (hJ ξ v).symm ▸ S.lie_mem hv) φ hv
    let V := ofStable J S.toSubmodule hst
    let ι := ofStableι J S.toSubmodule hst
    have hι : Function.Injective (Hom.toLinearMap ι) := Subtype.val_injective
    have hact (φ : H →ₗ[k] k) (v : V) : Hom.toLinearMap ι (act φ V v) =
        act φ J (Hom.toLinearMap ι v) := LinearMap.congr_fun (act_comm φ ι) v
    have hnt : Nontrivial S.toSubmodule := Submodule.nontrivial_iff_ne_bot.2
      ((LieSubmodule.toSubmodule_eq_bot S).not.2 hS.1)
    have : Nontrivial V := hnt
    have hV : Simple V := simple_of_forall_act_stable V fun W hW ↦ by
      let W' : LieSubmodule k g g :=
        { toSubmodule := W.map (Hom.toLinearMap ι)
          lie_mem := fun {y x} hx ↦ by
            obtain ⟨w, hw, rfl⟩ := hx
            refine ⟨act (PointDerivation.toForm k H y) V w, hW _ w hw, ?_⟩
            exact (hact _ w).trans (hJ y _) }
      have hle : W' ≤ S := fun x hx ↦ by
        obtain ⟨w, -, rfl⟩ := hx
        exact w.2
      refine (hS.le_iff.1 hle).imp (fun h0 ↦ ?_) fun h1 ↦ ?_
      · refine eq_bot_iff.2 fun w hw ↦ ?_
        have h2 : (Hom.toLinearMap ι w : g) ∈ (⊥ : LieSubmodule k g g) := h0.le ⟨w, hw, rfl⟩
        have h3 : (Hom.toLinearMap ι w : g) = 0 :=
          (LieSubmodule.mem_bot (R := k) (L := g) (M := g) _).1 h2
        exact hι (h3.trans (map_zero (Hom.toLinearMap ι)).symm)
      · refine eq_top_iff.2 fun v _ ↦ ?_
        have h2 : (Hom.toLinearMap ι v : g) ∈ S := v.2
        obtain ⟨w, hw, hwv⟩ := h1.ge h2
        exact hι hwv ▸ hw
    have hrank : 1 < Module.finrank k V := by
      by_contra hr
      have hr1 : Module.finrank k V = 1 :=
        le_antisymm (not_lt.1 hr) (Module.finrank_pos (R := k) (M := V))
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      have h1 (x : g) : ∃ c : k, V.lieAction x v = c • v := by
        obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hr1 hv (V.lieAction x v)
        exact ⟨c, hc.symm⟩
      have h2 (x y : g) : V.lieAction ⁅x, y⁆ v = 0 := by
        obtain ⟨c, hc⟩ := h1 x
        obtain ⟨d, hd⟩ := h1 y
        rw [LieHom.map_lie, Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply,
          Module.End.mul_apply, hc, hd, map_smul, map_smul, hc, hd, smul_comm, sub_self]
      have h3 : D.toSubmodule ≤ LinearMap.ker ((LinearMap.applyₗ v).comp
          (V.lieAction : g →ₗ[k] Module.End k V)) := by
        refine (LieAlgebra.coe_derivedSeries_one_eq k g).le.trans (Submodule.span_le.2 ?_)
        rintro - ⟨x, y, rfl⟩
        exact h2 x y
      let u : g := Hom.toLinearMap ι v
      have hu : u ∈ D := (hSI v.2).2
      have h4 (x : g) (hx : x ∈ D) : ⁅x, u⁆ = 0 :=
        (hJ x u).symm.trans ((hact _ v).symm.trans
          ((congrArg (Hom.toLinearMap ι) (LinearMap.mem_ker.1 (h3 hx))).trans (map_zero _)))
      have h5 : u ∈ LieAlgebra.center k g := (LieModule.mem_maxTrivSubmodule k g g u).2 fun x ↦ by
        obtain ⟨c, hc, d, hd, rfl⟩ := LieSubmodule.mem_sup _ _ x |>.1
          (hcompl.sup_eq_top ▸ LieSubmodule.mem_top x)
        rw [add_lie, h4 d hd, add_zero, ← lie_skew,
          (LieModule.mem_maxTrivSubmodule k g g c).1 hc u, neg_zero]
      have h6 : u = 0 := (LieSubmodule.mem_bot (R := k) (L := g) (M := g) _).1
        (hcompl.inf_eq_bot.le ⟨h5, hu⟩)
      exact hv (hι (h6.trans (map_zero (Hom.toLinearMap ι)).symm))
    refine hne V hV hrank (hom_ext (TensorProduct.ext' fun v w ↦ ?_))
    have h1 : TensorProduct.map (Hom.toLinearMap ι) (Hom.toLinearMap ι)
        (Hom.toLinearMap (ω V V) (v ⊗ₜ[k] w)) = 0 :=
      (LinearMap.congr_fun (congrArg Hom.toLinearMap (h.naturality ι ι)) (v ⊗ₜ[k] w)).symm.trans
        (hzero (hSI w.2) _)
    exact TensorProduct.map_injective_of_flat_flat _ _ hι hι (h1.trans (map_zero _).symm)
  -- so the trace is invertible on the derived algebra
  have hmem (x : g) (hx : x ∈ D) : Ψ x ∈ D := by
    have h1 : D.toSubmodule ≤ D.toSubmodule.comap Ψ := by
      refine (LieAlgebra.coe_derivedSeries_one_eq k g).le.trans (Submodule.span_le.2 ?_)
      rintro - ⟨x, y, rfl⟩
      have h2 : ⁅x, Ψ y⁆ ∈ D :=
        (LieAlgebra.coe_derivedSeries_one_eq k g).ge (Submodule.subset_span ⟨x, Ψ y, rfl⟩)
      rw [← hlie] at h2
      exact h2
    exact h1 hx
  let Ψ' : D →ₗ[k] D := Ψ.restrict hmem
  have hΨ' : Function.Injective Ψ' := (injective_iff_map_eq_zero _).2 fun x hx ↦ by
    have h1 : (x : g) ∈ I := ⟨congrArg Subtype.val hx, x.2⟩
    rw [hI] at h1
    exact Subtype.ext ((LieSubmodule.mem_bot (R := k) (L := g) (M := g) _).1 h1)
  let E := LinearEquiv.ofInjectiveEndo Ψ' hΨ'
  obtain ⟨π, χ, hπ⟩ := LieAlgebra.exists_isCentralSplitting hH.radical_eq_center
  let z : g →ₗ[k] g := D.toSubmodule.subtype ∘ₗ E.symm.toLinearMap ∘ₗ (π : g →ₗ[k] D)
  have hE (d : D) : Ψ (E.symm d) = d := congrArg Subtype.val (E.apply_symm_apply d)
  have hz (x y : g) : z ⁅x, y⁆ = ⁅x, z y⁆ := by
    have h1 : Ψ' (E.symm (π ⁅x, y⁆)) = Ψ' ⟨⁅x, (E.symm (π y) : g)⁆, D.lie_mem (E.symm (π y)).2⟩ :=
      Subtype.ext ((hE _).trans ((hπ.section_lie x y).trans
        ((congrArg (fun t : g ↦ ⁅x, t⁆) (hE (π y)).symm).trans (hlie x _).symm)))
    exact congrArg Subtype.val (hΨ' h1)
  have hz' (x y : g) : z ⁅x, y⁆ = ⁅z x, y⁆ := by
    rw [← lie_skew, map_neg, hz, lie_skew]
  have hzΨ (x : g) (hx : x ∈ D) : Ψ (z x) = x :=
    (hE _).trans (congrArg Subtype.val (hπ.apply_section ⟨x, hx⟩))
  refine ⟨⟨z, mem_homSubmodule_of_forall_lieAction (M := J) (N := J) fun ξ v ↦
    (congrArg z (hJ ξ v)).trans ((hz ξ v).trans (hJ ξ (z v)).symm)⟩, fun ξ hξ V b ↦ ?_⟩
  have h1 : z ∘ₗ (J.lieAction ξ : g →ₗ[k] g) = (J.lieAction (z ξ) : g →ₗ[k] g) :=
    LinearMap.ext fun y ↦ (congrArg z (hJ ξ y)).trans ((hz' ξ y).trans (hJ (z ξ) y).symm)
  refine Eq.trans ?_ (congrArg (fun a : J →ₗ[k] J ↦ LinearMap.trace k (J ⊗[k] V)
    (TensorProduct.map a b ∘ₗ Hom.toLinearMap (ω J V))) h1).symm
  refine Eq.trans ?_ (hΦ (z ξ) V b)
  exact congrArg (fun x ↦ LinearMap.trace k V (b ∘ₗ V.lieAction x)) (hzΨ ξ hξ).symm

end IsBiderivation
end FDComod
