/-
The quotient of a quotient covering map by the kernel of a surjection of its group.
-/
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.ContinuousMap.Basic

/-!
# The quotient of a regular covering by the kernel of a surjection of its group

Let `p : E → X` be a quotient covering map for a group `G` in Mathlib's sense
(`IsQuotientCoveringMap`), and let `k : G →* H` be a surjective homomorphism.  The orbit space
`Y` of the kernel of `k` acting on `E` carries an action of `H`: the element `k g` sends the
class of `e` to the class of `g • e`.  The map `q : Y → X` induced by `p` is a quotient
covering map for `H`, and the quotient map `r : E → Y` is equivariant along `k`
(`IsQuotientCoveringMap.exists_quotient_of_surjective`).
-/

open Topology

universe u

namespace IsQuotientCoveringMap

section KerQuotient

variable {E G H : Type*} [Group G] [MulAction G E] [Group H] (k : G →* H)

/-- The translation by an element `g` of `G`, on the orbit space of the kernel of a
homomorphism `k` from `G`: the class of `e` is sent to the class of `g • e`. -/
def kerQuotientMap (g : G) :
    Quotient (MulAction.orbitRel k.ker E) → Quotient (MulAction.orbitRel k.ker E) :=
  Quotient.map' (g • ·) (by
    rintro a b ⟨n, rfl⟩
    refine ⟨⟨g * n * g⁻¹, (MonoidHom.normal_ker k).conj_mem n n.2 g⟩, ?_⟩
    change (g * (n : G) * g⁻¹) • g • b = g • (n : G) • b
    rw [smul_smul, smul_smul, inv_mul_cancel_right])

/-- The translation by `g` on the orbit space of the kernel sends the class of `e` to the class
of `g • e`. -/
theorem kerQuotientMap_mk (g : G) (e : E) :
    kerQuotientMap k g (Quotient.mk (MulAction.orbitRel k.ker E) e) =
      Quotient.mk (MulAction.orbitRel k.ker E) (g • e) :=
  rfl

/-- Two elements of `G` with the same image under `k` translate a point of `E` to the same
class in the orbit space of the kernel of `k`. -/
theorem mk_smul_eq_of_map_eq {g g' : G} (h : k g = k g') (e : E) :
    Quotient.mk (MulAction.orbitRel k.ker E) (g • e) =
      Quotient.mk (MulAction.orbitRel k.ker E) (g' • e) := by
  refine Quotient.sound ⟨⟨g * g'⁻¹, ?_⟩, ?_⟩
  · rw [MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]
  · change (g * g'⁻¹) • g' • e = g • e
    rw [smul_smul, inv_mul_cancel_right]

/-- The translations by two elements of `G` with the same image under `k` agree on the orbit
space of the kernel of `k`. -/
theorem kerQuotientMap_eq_of_map_eq {g g' : G} (h : k g = k g') :
    (kerQuotientMap k g : Quotient (MulAction.orbitRel k.ker E) → _) = kerQuotientMap k g' := by
  funext y
  induction y using Quotient.inductionOn with
  | _ e => exact mk_smul_eq_of_map_eq k h e

/-- The action of `H` on the orbit space of the kernel of a surjective homomorphism
`k : G →* H`: the element `k g` sends the class of `e` to the class of `g • e`. -/
@[reducible]
noncomputable def kerQuotientMulAction (hk : Function.Surjective k) :
    MulAction H (Quotient (MulAction.orbitRel k.ker E)) where
  smul h y := kerQuotientMap k (Function.surjInv hk h) y
  one_smul y := by
    change kerQuotientMap k (Function.surjInv hk 1) y = y
    rw [kerQuotientMap_eq_of_map_eq k
      (show k (Function.surjInv hk 1) = k 1 by rw [Function.surjInv_eq hk, map_one])]
    induction y using Quotient.inductionOn with
    | _ e => rw [kerQuotientMap_mk, one_smul]
  mul_smul h₁ h₂ y := by
    change kerQuotientMap k (Function.surjInv hk (h₁ * h₂)) y =
      kerQuotientMap k (Function.surjInv hk h₁) (kerQuotientMap k (Function.surjInv hk h₂) y)
    rw [kerQuotientMap_eq_of_map_eq k
      (show k (Function.surjInv hk (h₁ * h₂)) =
          k (Function.surjInv hk h₁ * Function.surjInv hk h₂) by
        rw [map_mul, Function.surjInv_eq hk, Function.surjInv_eq hk, Function.surjInv_eq hk])]
    induction y using Quotient.inductionOn with
    | _ e => rw [kerQuotientMap_mk, kerQuotientMap_mk, kerQuotientMap_mk, mul_smul]

/-- For the action of `H` on the orbit space of the kernel of `k`, the element `k g` sends the
class of `e` to the class of `g • e`. -/
theorem kerQuotient_map_smul_mk (hk : Function.Surjective k) (g : G) (e : E) :
    letI := kerQuotientMulAction (E := E) k hk
    k g • Quotient.mk (MulAction.orbitRel k.ker E) e =
      Quotient.mk (MulAction.orbitRel k.ker E) (g • e) :=
  mk_smul_eq_of_map_eq k (Function.surjInv_eq hk (k g)) e

end KerQuotient

/-- **The quotient of a regular covering by the kernel of a surjection of its group.**
For a quotient covering map `p : E → X` with group `G` and a surjective homomorphism
`k : G → H`, the orbit space `Y` of the kernel of `k` carries an action of `H` for which the
induced map `q : Y → X` is a quotient covering map, and the quotient map `r : E → Y` is
equivariant along `k`. -/
theorem exists_quotient_of_surjective {E : Type u} {X G : Type*} [TopologicalSpace E]
    [TopologicalSpace X] [Group G] [MulAction G E] {p : E → X} (hp : IsQuotientCoveringMap p G)
    {H : Type*} [Group H] (k : G →* H) (hk : Function.Surjective k) :
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : MulAction H Y) (r : C(E, Y)) (q : Y → X),
      IsQuotientCoveringMap q H ∧ (∀ e, q (r e) = p e) ∧ (∀ g e, r (g • e) = k g • r e) ∧
        Function.Surjective r := by
  have := hp.toContinuousConstSMul
  have : ContinuousConstSMul k.ker E := ⟨fun n => continuous_const_smul (n : G)⟩
  let _ : MulAction H (Quotient (MulAction.orbitRel k.ker E)) := kerQuotientMulAction k hk
  let r : C(E, Quotient (MulAction.orbitRel k.ker E)) :=
    ⟨Quotient.mk (MulAction.orbitRel k.ker E), continuous_quotient_mk'⟩
  have hsmul : ∀ (g : G) (e : E), k g • r e = r (g • e) := kerQuotient_map_smul_mk k hk
  have hrsurj : Function.Surjective r := Quotient.mk_surjective
  have hropen : IsOpenMap r := isOpenMap_quotient_mk'_mul
  have hwd : ∀ a b : E, MulAction.orbitRel k.ker E a b → p a = p b := by
    rintro a b ⟨n, rfl⟩
    exact hp.map_smul (n : G)
  let q : Quotient (MulAction.orbitRel k.ker E) → X := Quotient.lift p hwd
  have hqr : ∀ e, q (r e) = p e := fun _ => rfl
  have hqcont : Continuous q := hp.continuous.quotient_lift hwd
  refine ⟨Quotient (MulAction.orbitRel k.ker E), inferInstance, inferInstance, r, q,
    ?_, hqr, fun g e => (hsmul g e).symm, hrsurj⟩
  refine
    { toIsQuotientMap := IsQuotientMap.of_comp r.continuous hqcont
        (show IsQuotientMap (q ∘ r) from hp.toIsQuotientMap)
      continuous_const_smul := fun h => ?_
      apply_eq_iff_mem_orbit := fun {y₁ y₂} => ?_
      disjoint := fun y => ?_ }
  · obtain ⟨g, rfl⟩ := hk h
    have hcont : Continuous (kerQuotientMap (E := E) k g) :=
      (continuous_const_smul g).quotient_map' _
    have heq : (fun y : Quotient (MulAction.orbitRel k.ker E) => k g • y) =
        kerQuotientMap k g := by
      funext y
      obtain ⟨e, rfl⟩ := hrsurj y
      exact hsmul g e
    rw [heq]
    exact hcont
  · obtain ⟨e₁, rfl⟩ := hrsurj y₁
    obtain ⟨e₂, rfl⟩ := hrsurj y₂
    rw [hqr, hqr, hp.apply_eq_iff_mem_orbit]
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨k g, hsmul g e₂⟩
    · rintro ⟨h, hh⟩
      obtain ⟨g, rfl⟩ := hk h
      have hh' : r (g • e₂) = r e₁ := by rw [← hsmul]; exact hh
      obtain ⟨n, hn⟩ := Quotient.exact hh'
      have hn' : (n : G) • e₁ = g • e₂ := hn
      exact ⟨(n : G)⁻¹ * g, by
        change ((n : G)⁻¹ * g) • e₂ = e₁
        rw [mul_smul, ← hn', inv_smul_smul]⟩
  · obtain ⟨e, rfl⟩ := hrsurj y
    obtain ⟨U, hU, hdisj⟩ := hp.disjoint e
    refine ⟨r '' U, hropen.image_mem_nhds hU, fun h hh => ?_⟩
    obtain ⟨_, ⟨_, ⟨u', hu', rfl⟩, rfl⟩, ⟨u, hu, huu'⟩⟩ := hh
    obtain ⟨g, rfl⟩ := hk h
    have huu'' : r u = r (g • u') := by rw [huu', ← hsmul]
    obtain ⟨n, hn⟩ := Quotient.exact huu''
    have hn' : (n : G) • g • u' = u := hn
    have hone : (n : G) * g = 1 :=
      hdisj ((n : G) * g) ⟨u, ⟨u', hu', by
        change ((n : G) * g) • u' = u
        rw [← hn', mul_smul]⟩, hu⟩
    have hg : g = (n : G)⁻¹ := eq_inv_of_mul_eq_one_right hone
    rw [hg, map_inv, MonoidHom.mem_ker.mp n.2, inv_one]

end IsQuotientCoveringMap
