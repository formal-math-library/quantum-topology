import Canon.Lemmas.Export.Invariant.CrossingBaseChange
import Canon.Lemmas.Tilting.Ribbon.LatticeHom
import Canon.Lemmas.Tilting.Ribbon.Naturality
import Canon.YangBaxter.SiteOperator

/-!
# The braid relation of the crossing at a weight-lattice root of the parameter

Over a field at a parameter of infinite order the braiding satisfies the braid relation: this is
a hexagon identity and naturality in the first module. The relation descends along injective
homomorphisms and passes to every base change.

## Main results

* `Export.braid_braiding`: the braid relation over a field.
* `Export.braid_of_isBaseChangeAlong`, `Export.braid_descend`: its transport along base changes.
-/

noncomputable section

open TensorProduct Module QuantumGroup QuantumGroup.RestrictedUq

namespace Export

section Field

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {K : Type*} [Field K]
  [Algebra ℚ K] {s : Kˣ} {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Type*} [AddCommGroup V]
  [Module K V] {ρ : RestrictedUq (RootDatum.rootLattice C) K (s ^ C.index) →ₐ[K] Module.End K V}

/-- The braid relation of the braiding of a module with itself, at a parameter of infinite
order. -/
theorem braid_braiding (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (hρ : IsTypeOne ρ)
    (b : Basis ι K V) {w : List I} (hw : C.IsLongestWord w) :
    LinearMap.rTensor V (braiding C s ρ ρ w) ∘ₗ YangBaxter.lTensorAssoc K V (braiding C s ρ ρ w) ∘ₗ
        LinearMap.rTensor V (braiding C s ρ ρ w) =
      YangBaxter.lTensorAssoc K V (braiding C s ρ ρ w) ∘ₗ
        LinearMap.rTensor V (braiding C s ρ ρ w) ∘ₗ
          YangBaxter.lTensorAssoc K V (braiding C s ρ ρ w) := by
  have : Module.Finite K V := Module.Finite.of_basis b
  have hex := braiding_tensorRep_left_of_isDomain hq hρ hρ hρ b b b hw
  have hnat := braiding_naturality C s (isTypeOne_tensorRep hρ hρ) hρ (isTypeOne_tensorRep hρ hρ)
    hρ w (isRepHom_braiding_of_field hq hρ hρ b b hw)
    (g := LinearMap.id) (fun _ => rfl)
  rw [hex] at hnat
  refine LinearMap.ext fun x => (TensorProduct.assoc K V V V).injective ?_
  have h := LinearMap.congr_fun hnat x
  simpa [YangBaxter.lTensorAssoc, LinearMap.rTensor, LinearMap.lTensor] using h

end Field

section Transport

variable {B₀ B : Type*} [CommRing B₀] [CommRing B] {φ : B₀ →+* B} {ι : Type*} [Fintype ι]
  [DecidableEq ι] {V₀ V : Type*} [AddCommGroup V₀] [Module B₀ V₀] [AddCommGroup V] [Module B V]
  {b₀ : Basis ι B₀ V₀} {b : Basis ι B V} {c₀ : Module.End B₀ (V₀ ⊗[B₀] V₀)}
  {c : Module.End B (V ⊗[B] V)}

/-- An operator on the first two factors of a cube is carried to a base change. -/
private theorem isBaseChangeAlong_rTensor
    (h : LinearMap.IsBaseChangeAlong φ (b₀.tensorProduct b₀) (b₀.tensorProduct b₀)
      (b.tensorProduct b) (b.tensorProduct b) c₀ c) :
    LinearMap.IsBaseChangeAlong φ ((b₀.tensorProduct b₀).tensorProduct b₀)
      ((b₀.tensorProduct b₀).tensorProduct b₀) ((b.tensorProduct b).tensorProduct b)
      ((b.tensorProduct b).tensorProduct b) (LinearMap.rTensor V₀ c₀) (LinearMap.rTensor V c) :=
  h.tensorMap (LinearMap.isBaseChangeAlong_id φ b₀ b)

/-- An operator on the last two factors of a cube is carried to a base change. -/
private theorem isBaseChangeAlong_lTensorAssoc
    (h : LinearMap.IsBaseChangeAlong φ (b₀.tensorProduct b₀) (b₀.tensorProduct b₀)
      (b.tensorProduct b) (b.tensorProduct b) c₀ c) :
    LinearMap.IsBaseChangeAlong φ ((b₀.tensorProduct b₀).tensorProduct b₀)
      ((b₀.tensorProduct b₀).tensorProduct b₀) ((b.tensorProduct b).tensorProduct b)
      ((b.tensorProduct b).tensorProduct b) (YangBaxter.lTensorAssoc B₀ V₀ c₀)
      (YangBaxter.lTensorAssoc B V c) :=
  (LinearMap.isBaseChangeAlong_assoc_symm φ b₀ b₀ b₀ b b b).comp
    (((LinearMap.isBaseChangeAlong_id φ b₀ b).tensorMap h).comp
      (LinearMap.isBaseChangeAlong_assoc φ b₀ b₀ b₀ b b b))

/-- The braid relation passes to base changes. -/
theorem braid_of_isBaseChangeAlong
    (h : LinearMap.IsBaseChangeAlong φ (b₀.tensorProduct b₀) (b₀.tensorProduct b₀)
      (b.tensorProduct b) (b.tensorProduct b) c₀ c)
    (hc : LinearMap.rTensor V₀ c₀ ∘ₗ YangBaxter.lTensorAssoc B₀ V₀ c₀ ∘ₗ
        LinearMap.rTensor V₀ c₀ =
      YangBaxter.lTensorAssoc B₀ V₀ c₀ ∘ₗ LinearMap.rTensor V₀ c₀ ∘ₗ
        YangBaxter.lTensorAssoc B₀ V₀ c₀) :
    LinearMap.rTensor V c ∘ₗ YangBaxter.lTensorAssoc B V c ∘ₗ LinearMap.rTensor V c =
      YangBaxter.lTensorAssoc B V c ∘ₗ LinearMap.rTensor V c ∘ₗ
        YangBaxter.lTensorAssoc B V c := by
  have hr := isBaseChangeAlong_rTensor h
  have hl := isBaseChangeAlong_lTensorAssoc h
  refine (hr.comp (hl.comp hr)).eq ?_
  rw [hc]
  exact hl.comp (hr.comp hl)

/-- The braid relation descends along injective homomorphisms. -/
theorem braid_descend (hφ : Function.Injective φ)
    (h : LinearMap.IsBaseChangeAlong φ (b₀.tensorProduct b₀) (b₀.tensorProduct b₀)
      (b.tensorProduct b) (b.tensorProduct b) c₀ c)
    (hc : LinearMap.rTensor V c ∘ₗ YangBaxter.lTensorAssoc B V c ∘ₗ LinearMap.rTensor V c =
      YangBaxter.lTensorAssoc B V c ∘ₗ LinearMap.rTensor V c ∘ₗ YangBaxter.lTensorAssoc B V c) :
    LinearMap.rTensor V₀ c₀ ∘ₗ YangBaxter.lTensorAssoc B₀ V₀ c₀ ∘ₗ LinearMap.rTensor V₀ c₀ =
      YangBaxter.lTensorAssoc B₀ V₀ c₀ ∘ₗ LinearMap.rTensor V₀ c₀ ∘ₗ
        YangBaxter.lTensorAssoc B₀ V₀ c₀ := by
  have hr := isBaseChangeAlong_rTensor h
  have hl := isBaseChangeAlong_lTensorAssoc h
  refine (hr.comp (hl.comp hr)).eq_of_injective hφ ?_
  rw [hc]
  exact hl.comp (hr.comp hl)

end Transport

end Export
