/-
Frobenius reciprocity for a Lie algebra written as the sum of two subalgebras.
-/
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Frobenius reciprocity for a decomposed Lie algebra

Let a Lie algebra `L` over a field be the sum of the image of a homomorphism `j : A → L` and of a
subalgebra `P`, and let `χ` be a character of `P`.  The module induced from `χ` is then induced
from the character of the preimage of `P` in `A`, as a module over `A`.  The proof does not use
the Poincaré–Birkhoff–Witt theorem: the action of `L` on the smaller induced module is the
equivariant extension of its value on the generator.

## Main results

* `LieAlgebra.exists_induced_of_sup_eq_top`: there is an `L`-module with a generator of character
  `χ` which maps equivariantly to every `A`-module with a vector of that character.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra

open UniversalEnvelopingAlgebra

universe u v w

variable {k : Type u} [Field k] {A : Type v} [LieRing A] [LieAlgebra k A]
  {L : Type w} [LieRing L] [LieAlgebra k L]

namespace Reciprocity

variable (j : A →ₗ⁅k⁆ L) (P : LieSubalgebra k L) (χ : L →ₗ[k] k)

/-- The left ideal of the enveloping algebra of `A` belonging to the character on the preimage of
`P`. -/
def relations : Submodule (UniversalEnvelopingAlgebra k A) (UniversalEnvelopingAlgebra k A) :=
  Submodule.span _ {u | ∃ b : A, j b ∈ P ∧ u = ι k b - algebraMap k _ (χ (j b))}

/-- The module over `A` induced from the character on the preimage of `P`. -/
abbrev Space : Type _ := UniversalEnvelopingAlgebra k A ⧸ relations j P χ

/-- The generator of the induced module. -/
def generator : Space j P χ := Submodule.Quotient.mk 1

/-- The action of `A` on the induced module. -/
def act : A →ₗ⁅k⁆ Module.End k (Space j P χ) :=
  ((Algebra.lsmul k k (Space j P χ)).toLieHom).comp (ι k)

/-- The action is multiplication by the element of the enveloping algebra. -/
theorem act_apply (a : A) (v : Space j P χ) : act j P χ a v = ι k a • v := rfl

/-- A preimage of `P` acts on the generator by the character. -/
theorem act_generator {b : A} (hb : j b ∈ P) :
    act j P χ b (generator j P χ) = χ (j b) • generator j P χ := by
  rw [act_apply, generator, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
    Submodule.Quotient.eq, smul_eq_mul, mul_one]
  refine Submodule.subset_span ⟨b, hb, ?_⟩
  rw [Algebra.algebraMap_eq_smul_one]

/-- Induction along the generator: a subspace stable under `A` which contains the generator is
everything. -/
theorem induction {p : Space j P χ → Prop} (hgen : p (generator j P χ))
    (hadd : ∀ v w, p v → p w → p (v + w)) (hsmul : ∀ (c : k) v, p v → p (c • v))
    (hact : ∀ a v, p v → p (act j P χ a v)) (v : Space j P χ) : p v := by
  let S : Submodule k (Space j P χ) :=
    { carrier := {v | p v}
      add_mem' := fun ha hb => hadd _ _ ha hb
      zero_mem' := by simpa only [zero_smul, Set.mem_ofPred_eq] using hsmul 0 _ hgen
      smul_mem' := fun c v hv => hsmul c v hv }
  suffices hu : ∀ u : UniversalEnvelopingAlgebra k A, ∀ w ∈ S, u • w ∈ S by
    induction v using Submodule.Quotient.induction_on with
    | _ u =>
      have := hu u _ hgen
      rwa [generator, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one] at this
  intro u
  obtain ⟨t, rfl⟩ : ∃ t, UniversalEnvelopingAlgebra.mkAlgHom k A t = u :=
    Quotient.exists_rep u
  induction t using TensorAlgebra.induction with
  | algebraMap c =>
    intro w hw
    rw [AlgHom.commutes, algebraMap_smul]
    exact S.smul_mem c hw
  | ι a => exact fun w hw => hact a w hw
  | mul x y hx hy =>
    intro w hw
    rw [map_mul, mul_smul]
    exact hx _ (hy w hw)
  | add x y hx hy =>
    intro w hw
    rw [map_add, add_smul]
    exact S.add_mem (hx w hw) (hy w hw)

/-- The action of `A` on linear maps from `L` into the induced module. -/
def homAct : A →ₗ⁅k⁆ Module.End k (L →ₗ[k] Space j P χ) where
  toFun a :=
    { toFun := fun F => (act j P χ a).comp F - F.comp (LieAlgebra.ad k L (j a))
      map_add' := fun F G => by
        ext x
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply, map_add]
        abel
      map_smul' := fun c F => by
        ext x
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, map_smul,
          RingHom.id_apply, smul_sub] }
  map_add' a b := by
    ext F x
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply, LinearMap.comp_apply,
      map_add, LinearMap.add_apply]
    abel
  map_smul' c a := by
    ext F x
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply, LinearMap.comp_apply,
      map_smul, LinearMap.smul_apply, RingHom.id_apply, smul_sub]
  map_lie' {a b} := by
    ext F x
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply, LinearMap.comp_apply,
      LieRing.of_associative_ring_bracket, LieHom.map_lie, Module.End.mul_apply, map_sub,
      LieAlgebra.ad_apply]
    abel

/-- The value of the action on linear maps. -/
theorem homAct_apply (a : A) (F : L →ₗ[k] Space j P χ) (x : L) :
    homAct j P χ a F x = act j P χ a (F x) - F ⁅j a, x⁆ := rfl

variable (s : L →ₗ[k] A)

/-- The action of `L` on the generator, by a splitting `s`. -/
def start : L →ₗ[k] Space j P χ :=
  ((LinearMap.applyₗ (generator j P χ)).comp
      (act j P χ : A →ₗ[k] Module.End k (Space j P χ))).comp s +
    (χ.comp (LinearMap.id - (j : A →ₗ[k] L).comp s)).smulRight (generator j P χ)

/-- The value of the initial map through the splitting. -/
theorem start_apply (x : L) :
    start j P χ s x =
      act j P χ (s x) (generator j P χ) + χ (x - j (s x)) • generator j P χ := rfl

variable {j P χ s}

/-- The action on the generator does not depend on the decomposition. -/
theorem start_add (hs : ∀ x, x - j (s x) ∈ P) (a : A) {p : L} (hp : p ∈ P) :
    start j P χ s (j a + p) =
      act j P χ a (generator j P χ) + χ p • generator j P χ := by
  have hd : j (s (j a + p) - a) ∈ P := by
    have := P.sub_mem hp (hs (j a + p))
    rwa [show p - (j a + p - j (s (j a + p))) = j (s (j a + p) - a) by
      rw [map_sub]; abel] at this
  have h := act_generator j P χ hd
  rw [map_sub, LinearMap.sub_apply, sub_eq_iff_eq_add] at h
  rw [start_apply, h]
  simp only [map_sub, map_add]
  module

/-- On the image of `A` the initial map is the action. -/
theorem start_map (hs : ∀ x, x - j (s x) ∈ P) (a : A) :
    start j P χ s (j a) = act j P χ a (generator j P χ) := by
  simpa only [add_zero, map_zero, zero_smul] using start_add hs a P.zero_mem

/-- On `P` the initial map is the character. -/
theorem start_mem (hs : ∀ x, x - j (s x) ∈ P) {p : L} (hp : p ∈ P) :
    start j P χ s p = χ p • generator j P χ := by
  simpa only [map_zero, zero_add, LinearMap.zero_apply] using start_add hs (0 : A) hp

/-- The initial value is a vector of the character for the preimage of `P`. -/
theorem homAct_start (hs : ∀ x, x - j (s x) ∈ P) (hχ : ∀ p ∈ P, ∀ q ∈ P, χ ⁅p, q⁆ = 0)
    {b : A} (hb : j b ∈ P) :
    homAct j P χ b (start j P χ s) = χ (j b) • start j P χ s := by
  ext x
  obtain ⟨a, p, hp, rfl⟩ : ∃ a p, p ∈ P ∧ x = j a + p :=
    ⟨s x, x - j (s x), hs x, by abel⟩
  have hab : act j P χ b (act j P χ a (generator j P χ)) =
      act j P χ a (act j P χ b (generator j P χ)) +
        act j P χ ⁅b, a⁆ (generator j P χ) := by
    rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, LinearMap.sub_apply,
      Module.End.mul_apply, Module.End.mul_apply]
    abel
  rw [homAct_apply, LinearMap.smul_apply, start_add hs a hp, lie_add, ← LieHom.map_lie,
    start_add hs ⁅b, a⁆ (P.lie_mem hb hp), hχ _ hb _ hp, zero_smul, add_zero, map_add, map_smul,
    hab, act_generator j P χ hb, map_smul]
  module

/-- The action of `L` on the induced module. -/
def extend (hs : ∀ x, x - j (s x) ∈ P) (hχ : ∀ p ∈ P, ∀ q ∈ P, χ ⁅p, q⁆ = 0) :
    Space j P χ →ₗ[k] L →ₗ[k] Space j P χ :=
  ((relations j P χ).restrictScalars k).liftQ
    ((LinearMap.applyₗ (start j P χ s)).comp (lift k (homAct j P χ)).toLinearMap)
    (by
      intro u hu
      rw [Submodule.restrictScalars_mem] at hu
      rw [LinearMap.mem_ker]
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.applyₗ_apply_apply]
      induction hu using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨b, hb, rfl⟩ := hu
        rw [map_sub, lift_ι_apply, AlgHom.commutes, LinearMap.sub_apply,
          Module.algebraMap_end_apply, homAct_start hs hχ hb, sub_self]
      | zero => rw [map_zero, LinearMap.zero_apply]
      | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
      | smul c x _ hx => rw [smul_eq_mul, map_mul, Module.End.mul_apply, hx, map_zero])
    ∘ₗ ((Submodule.Quotient.restrictScalarsEquiv k (relations j P χ)).symm :
      Space j P χ →ₗ[k] _)

variable (hs : ∀ x, x - j (s x) ∈ P) (hχ : ∀ p ∈ P, ∀ q ∈ P, χ ⁅p, q⁆ = 0)

/-- The extended action on a class of the enveloping algebra. -/
theorem extend_mk (u : UniversalEnvelopingAlgebra k A) :
    extend hs hχ (Submodule.Quotient.mk u) = lift k (homAct j P χ) u (start j P χ s) :=
  rfl

/-- The extended action on the generator is the initial map. -/
theorem extend_generator : extend hs hχ (generator j P χ) = start j P χ s := by
  rw [generator, extend_mk, map_one, Module.End.one_apply]

/-- The extended action commutes with `A`. -/
theorem extend_act (a : A) (v : Space j P χ) :
    extend hs hχ (act j P χ a v) = homAct j P χ a (extend hs hχ v) := by
  induction v using Submodule.Quotient.induction_on with
  | _ u => rw [act_apply, ← Submodule.Quotient.mk_smul, smul_eq_mul, extend_mk, extend_mk,
      map_mul, Module.End.mul_apply, lift_ι_apply]

/-- The extended action on a shifted vector. -/
theorem extend_act_apply (a : A) (v : Space j P χ) (x : L) :
    extend hs hχ (act j P χ a v) x =
      act j P χ a (extend hs hχ v x) + extend hs hχ v ⁅x, j a⁆ := by
  rw [extend_act, homAct_apply, ← lie_skew, map_neg, sub_neg_eq_add]

/-- The extended action restricts to that of `A`. -/
theorem extend_map (a : A) (v : Space j P χ) : extend hs hχ v (j a) = act j P χ a v := by
  induction v using induction j P χ generalizing a with
  | hgen => rw [extend_generator, start_map hs]
  | hadd v w hv hw => rw [map_add, LinearMap.add_apply, hv, hw, map_add]
  | hsmul c v hv => rw [map_smul, LinearMap.smul_apply, hv, map_smul]
  | hact b v hv =>
    rw [extend_act_apply, hv, ← LieHom.map_lie, hv, LieHom.map_lie,
      LieRing.of_associative_ring_bracket, LinearMap.sub_apply, Module.End.mul_apply,
      Module.End.mul_apply]
    abel

/-- The bracket relation of the extended action. -/
theorem extend_lie (x y : L) (v : Space j P χ) :
    extend hs hχ v ⁅x, y⁆ =
      extend hs hχ (extend hs hχ v y) x - extend hs hχ (extend hs hχ v x) y := by
  induction v using induction j P χ generalizing x y with
  | hgen =>
    obtain ⟨a, p, hp, rfl⟩ : ∃ a p, p ∈ P ∧ x = j a + p :=
      ⟨s x, x - j (s x), hs x, by abel⟩
    obtain ⟨b, q, hq, rfl⟩ : ∃ b q, q ∈ P ∧ y = j b + q :=
      ⟨s y, y - j (s y), hs y, by abel⟩
    simp only [extend_generator, start_map hs, start_mem hs hp, start_mem hs hq, map_add,
      map_smul, LinearMap.add_apply, LinearMap.smul_apply, extend_map, lie_add, add_lie,
      extend_act_apply, start_mem hs (P.lie_mem hp hq), hχ _ hp _ hq, zero_smul]
    rw [← lie_skew (j a) q, map_neg, ← LieHom.map_lie, start_map hs, LieHom.map_lie,
      LieRing.of_associative_ring_bracket, LinearMap.sub_apply, Module.End.mul_apply,
      Module.End.mul_apply]
    module
  | hadd v w hv hw =>
    simp only [map_add, LinearMap.add_apply, hv, hw]
    abel
  | hsmul c v hv =>
    simp only [map_smul, LinearMap.smul_apply, hv, smul_sub]
  | hact a v hv =>
    simp only [extend_act_apply, map_add, LinearMap.add_apply]
    rw [lie_lie, map_sub, hv x y, hv x ⁅y, j a⁆, hv y ⁅x, j a⁆, map_sub]
    abel

end Reciprocity

open Reciprocity in
/-- If `L` is the sum of the image of `j : A → L` and a subalgebra `P` with character `χ`, there
is an `L`-module `V` generated over `A` by a vector of character `χ` such that every `A`-module
vector of that character on the preimage of `P` is the image of the generator under a map
commuting with `A`. -/
theorem exists_induced_of_sup_eq_top (j : A →ₗ⁅k⁆ L) (P : LieSubalgebra k L) (χ : L →ₗ[k] k)
    (htop : ∀ x, ∃ a, x - j a ∈ P) (hχ : ∀ p ∈ P, ∀ q ∈ P, χ ⁅p, q⁆ = 0) :
    ∃ (V : Type (max u v)) (_ : AddCommGroup V) (_ : Module k V)
      (ρ : L →ₗ⁅k⁆ Module.End k V) (v₀ : V),
      (∀ p ∈ P, ρ p v₀ = χ p • v₀) ∧
      (∀ S : Submodule k V, v₀ ∈ S → (∀ a, ∀ v ∈ S, ρ (j a) v ∈ S) → S = ⊤) ∧
      ∀ (N : Type*) [AddCommGroup N] [Module k N] (σ : A →ₗ⁅k⁆ Module.End k N) (φ : N),
        (∀ b, j b ∈ P → σ b φ = χ (j b) • φ) →
        ∃ Φ : V →ₗ[k] N, Φ v₀ = φ ∧ ∀ a v, Φ (ρ (j a) v) = σ a (Φ v) := by
  obtain ⟨s₀, hs₀⟩ := ((j : A →ₗ[k] L).coprod P.toSubmodule.subtype).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 fun x => by
      obtain ⟨a, ha⟩ := htop x
      exact ⟨(a, ⟨_, ha⟩), add_sub_cancel _ _⟩)
  let s : L →ₗ[k] A := (LinearMap.fst k A P.toSubmodule).comp s₀
  have hs : ∀ x, x - j (s x) ∈ P := fun x => by
    have h : j (s₀ x).1 + ((s₀ x).2 : L) = x := LinearMap.congr_fun hs₀ x
    rw [show x - j (s x) = ((s₀ x).2 : L) from sub_eq_of_eq_add' h.symm]
    exact (s₀ x).2.2
  let ρ : L →ₗ⁅k⁆ Module.End k (Space j P χ) :=
    { toLinearMap := (extend hs hχ).flip
      map_lie' := fun {x y} => LinearMap.ext fun v => extend_lie hs hχ x y v }
  refine ⟨Space j P χ, inferInstance, inferInstance, ρ, generator j P χ, ?_, ?_, ?_⟩
  · intro p hp
    show extend hs hχ (generator j P χ) p = _
    rw [extend_generator, start_mem hs hp]
  · intro S hS hstab
    refine (Submodule.eq_top_iff').2 fun v => ?_
    induction v using induction j P χ with
    | hgen => exact hS
    | hadd v w hv hw => exact S.add_mem hv hw
    | hsmul c v hv => exact S.smul_mem c hv
    | hact a v hv =>
      rw [← extend_map hs hχ]
      exact hstab a v hv
  · intro N _ _ σ φ hφ
    let F : UniversalEnvelopingAlgebra k A →ₗ[k] N :=
      (LinearMap.applyₗ φ).comp (lift k σ).toLinearMap
    have hF : ∀ u ∈ relations j P χ, F u = 0 := by
      intro u hu
      simp only [F, LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.applyₗ_apply_apply]
      induction hu using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨b, hb, rfl⟩ := hu
        rw [map_sub, lift_ι_apply, AlgHom.commutes, LinearMap.sub_apply,
          Module.algebraMap_end_apply, hφ b hb, sub_self]
      | zero => rw [map_zero, LinearMap.zero_apply]
      | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
      | smul c x _ hx => rw [smul_eq_mul, map_mul, Module.End.mul_apply, hx, map_zero]
    let Φ : Space j P χ →ₗ[k] N := ((relations j P χ).restrictScalars k).liftQ F
      (fun u hu => hF u hu) ∘ₗ
        ((Submodule.Quotient.restrictScalarsEquiv k (relations j P χ)).symm :
          Space j P χ →ₗ[k] _)
    have hmk : ∀ u, Φ (Submodule.Quotient.mk u) = lift k σ u φ := fun u => rfl
    refine ⟨Φ, ?_, fun a v => ?_⟩
    · rw [generator, hmk, map_one, Module.End.one_apply]
    · show Φ (extend hs hχ v (j a)) = _
      rw [extend_map]
      induction v using Submodule.Quotient.induction_on with
      | _ u => rw [act_apply, ← Submodule.Quotient.mk_smul, smul_eq_mul, hmk, hmk, map_mul,
          Module.End.mul_apply, lift_ι_apply]

end LieAlgebra
