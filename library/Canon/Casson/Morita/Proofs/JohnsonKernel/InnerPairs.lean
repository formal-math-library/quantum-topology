/-
The inner automorphisms behind the first handle in the subgroups of the standard curves.
-/
import Canon.Casson.Morita.Proofs.JohnsonKernel.CurveGroups
import Canon.Casson.Morita.Proofs.JohnsonKernel.InnerImage
import Canon.Casson.Morita.Proofs.JohnsonKernel.InnerValue
import Canon.Casson.Morita.Proofs.JohnsonKernel.PushBracket

/-!
# The pushes behind the first handle

The first exchange carries the pushes along the second handle that act trivially on the classes to
those along the first, so their images lie in the subgroup of the curve `a 1`.  Where the twists of
blocks die, the push of the second handle over all those behind it is a product of brackets, so the
inner automorphism behind of the class of a standard curve lies in the subgroup of the same curve.

## Main results

* `FiniteTypeFoundations.JohnsonKernel.exists_exchange_conj_pushBracket`: the brackets are carried.
* `FiniteTypeFoundations.JohnsonKernel.map_tail_mem_curveSubgroup`: the pushes acting trivially.
* `FiniteTypeFoundations.JohnsonKernel.map_tail_handlePush_mul_alpha`: the push as brackets.
* `FiniteTypeFoundations.JohnsonKernel.innerHom_mem_curveSubgroup`: the standard classes.
-/

noncomputable section

open scoped commutatorElement

namespace FiniteTypeFoundations.JohnsonKernel

open Surface.Johnson (wordStabilizer genA genB)
open MoritaCore (Vec cl omega blockTwist)
open TripleSystem (Curve)

variable {n : ℕ}

/-- The classes of the carried pushes are those of the pushes, one handle further. -/
theorem pushVec_exchange_inv_conj_tail {u : wordStabilizer (n + 2)} (hu : u ∈ pushGroup n) :
    pushVec ((exchange (0 : Fin (n + 2)))⁻¹ * tail (n + 2) u * exchange 0) =
      withHandle 0 0 (pushVec u) := by
  obtain ⟨-, ⟨c, hc⟩, -⟩ := homologyHom_pushGroup hu
  refine pushVec_eq (p := c) (q := 1) ?_
  rw [homologyHom_mul_apply, homologyHom_mul_apply, classB, ← withHandle_zero_zero (n := n + 1),
    homologyHom_exchange]
  show homologyHom (n + 3) _ (homologyHom (n + 3) _ (withHandle 0 0 (classB (n + 1)))) = _
  rw [homologyHom_tail, hc]
  exact homologyHom_inv_eq (homologyHom_exchange _ _ _ _ _)

/-- **The brackets along the second handle are the conjugates of brackets along the first.** -/
theorem exists_exchange_conj_pushBracket {u v : wordStabilizer (n + 2)} (hu : u ∈ pushGroup n)
    (hv : v ∈ pushGroup n) :
    ∃ u₂ ∈ pushGroup (n + 1), ∃ v₂ ∈ pushGroup (n + 1),
      pushVec u₂ = withHandle 0 0 (pushVec u) ∧ pushVec v₂ = withHandle 0 0 (pushVec v) ∧
      tail (n + 2) (pushBracket u v) =
        exchange 0 * pushBracket u₂ v₂ * (exchange 0)⁻¹ := by
  refine ⟨_, exchange_inv_conj_tail_mem hu, _, exchange_inv_conj_tail_mem hv,
    pushVec_exchange_inv_conj_tail hu, pushVec_exchange_inv_conj_tail hv, ?_⟩
  set f : wordStabilizer (n + 2) →* wordStabilizer (n + 3) :=
    (MulAut.conj (exchange (0 : Fin (n + 2)))⁻¹).toMonoidHom.comp (tail (n + 2))
  have hf : ∀ w, (exchange (0 : Fin (n + 2)))⁻¹ * tail (n + 2) w * exchange 0 = f w :=
    fun w => by simp [f]
  have h : f (pushBracket u v) = pushBracket (f u) (f v) := by
    rw [pushBracket, map_mul, map_zpow, map_commutatorElement, pushBracket, ← hf u, ← hf v,
      pushVec_exchange_inv_conj_tail hu, pushVec_exchange_inv_conj_tail hv, omega_withHandle,
      ← hf (alpha 0), exchange_inv_conj_tail_alpha]
    simp
  rw [hf, hf, ← h, ← hf]
  group

/-- The product of the brackets of the inverse pushes is a push acting trivially on the
classes. -/
theorem handleBrackets_prod_mem :
    (handleBrackets n).prod ∈ pushGroup n ⊓ (homologyHom (n + 2)).ker := by
  refine Subgroup.list_prod_mem _ fun x hx => ?_
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx
  exact ⟨pushBracket_mem (inv_mem (pushGen_mem (.inr k))) (inv_mem (pushGen_mem (.inl k))),
    homologyHom_pushBracket (inv_mem (pushGen_mem (.inr k))) (inv_mem (pushGen_mem (.inl k)))⟩

variable {G : Type*} [Group G] (π : wordStabilizer (n + 3) →* G)

/-- The images of the pushes along the second handle acting trivially are in the subgroup of
`a 1`. -/
theorem map_tail_mem_curveSubgroup {θ : wordStabilizer (n + 2)}
    (hθ : θ ∈ pushGroup n ⊓ (homologyHom (n + 2)).ker) :
    π (tail (n + 2) θ) ∈ curveSubgroup π ((1 : Fin (n + 3)), false) := by
  have e : curveLift (((1 : Fin (n + 3)), false) : Curve (n + 3)) = exchange (0 : Fin (n + 2)) := by
    simp [curveLift, handleLift, ← shift_eq]
  rw [mem_curveSubgroup, e, ← map_inv, ← map_mul, ← map_mul]
  refine Subgroup.mem_map_of_mem π ⟨exchange_inv_conj_tail_mem hθ.1, MonoidHom.mem_ker.2 ?_⟩
  have h1 : homologyHom (n + 3) (tail (n + 2) θ) = 1 := LinearEquiv.ext fun x => by
    obtain ⟨p, q, v, rfl⟩ := exists_withHandle x
    rw [homologyHom_tail, MonoidHom.mem_ker.1 hθ.2]
    rfl
  rw [map_mul, map_mul, map_inv, h1, mul_one, inv_mul_cancel]

variable (hπ : ∀ p h hph, π (blockTwist p h hph) = 1)

include hπ in
/-- **The push of the second handle over those behind it** is a product of brackets, up to the
twist of the second handle. -/
theorem map_tail_handlePush_mul_alpha :
    π (tail (n + 2) (handlePush (n + 1) * alpha 0)) =
      π (tail (n + 2) (handleBrackets n).prod) :=
  map_handlePush_mul_alpha (π.comp (tail (n + 2))) fun p h hph => by
    simp [tail_exchange_blockTwist.2, hπ]

variable (ι : Multiplicative (Vec (n + 2)) →* G)
  (hι : ∀ θ w, Realises θ w → π (tail (n + 2) θ) = ι (Multiplicative.ofAdd (cl w)))

include hι in
/-- The homomorphism of the classes is carried by the elements behind. -/
theorem conj_tail_innerHom (φ : wordStabilizer (n + 2)) (v : Vec (n + 2)) :
    π (tail (n + 2) φ) * ι (Multiplicative.ofAdd v) * (π (tail (n + 2) φ))⁻¹ =
      ι (Multiplicative.ofAdd (homologyHom (n + 2) φ v)) := by
  obtain ⟨w, rfl⟩ := MoritaCore.exists_cl_eq v
  obtain ⟨θ, -, hθ⟩ : w ∈ realisedWords (⊤ : Subgroup (wordStabilizer (n + 2))) :=
    realisedWords_top (n + 1) ▸ trivial
  rw [← hι θ w hθ, ← map_inv, ← map_mul, ← map_mul, ← map_inv, ← map_mul, ← map_mul,
    hι _ _ (hθ.conj φ), homologyHom_apply, MoritaCore.cl_apply]

variable (hJ : π (flip (n + 2)) ∈ Subgroup.normalizer (pushKernel π : Set G))

include hπ hι hJ in
/-- **The standard classes behind go to the subgroups of their curves.** -/
theorem innerHom_mem_curveSubgroup (c : Curve (n + 2)) :
    ι (Multiplicative.ofAdd (curveClass c)) ∈ curveSubgroup π (c.1.succ, c.2) := by
  have step : ∀ {φ : wordStabilizer (n + 2)} {c c' : Curve (n + 2)} {d' : Curve (n + 3)},
      Carries π (tail (n + 2) φ) (c.1.succ, c.2) d' →
      d' = (c'.1.succ, c'.2) →
      (homologyHom (n + 2) φ (curveClass c) = curveClass c' ∨
        homologyHom (n + 2) φ (curveClass c) = -curveClass c') →
      ι (Multiplicative.ofAdd (curveClass c)) ∈ curveSubgroup π (c.1.succ, c.2) →
      ι (Multiplicative.ofAdd (curveClass c')) ∈ curveSubgroup π (c'.1.succ, c'.2) := by
    rintro φ c c' _ h rfl e hc
    have h' := h.conj_mem hc
    rw [conj_tail_innerHom π ι hι] at h'
    rcases e with e | e <;> rw [e] at h'
    · exact h'
    · rwa [ofAdd_neg, map_inv, inv_mem_iff] at h'
  obtain ⟨k, b⟩ := c
  have hfalse : ι (Multiplicative.ofAdd (curveClass (k, false))) ∈
      curveSubgroup π (k.succ, false) := by
    induction k using Fin.induction with
    | zero =>
      have h := hι _ _ (realises_handlePush (n + 1))
      rw [map_tail_handlePush_mul_alpha π hπ, MoritaCore.cl_inv, ofAdd_neg, map_inv,
        show cl (genA (0 : Fin (n + 2))) = curveClass (0, false) from MoritaCore.cl_of _] at h
      rw [← inv_mem_iff, ← h]
      simpa using map_tail_mem_curveSubgroup π ((handleBrackets_prod_mem (n := n)))
    | succ k ih =>
      refine step (φ := exchange k) (c := (k.castSucc, false)) (c' := (k.succ, false))
        (d' := (k.succ.succ, false)) ?_ rfl (Or.inl ?_) ih
      · have h := (moves_exchange (π := π) hπ k.succ (k.castSucc.succ, false)).1
        rw [← tail_exchange k] at h
        simpa [Fin.castSucc_succ] using h
      · simpa using homologyHom_exchange_curveClass k (k.castSucc, false)
  cases b
  · exact hfalse
  · refine step (φ := turn k) (c := (k, false)) (c' := (k, true)) (d' := (k.succ, true)) ?_ rfl
      ?_ hfalse
    · have h := (moves_turn (π := π) hJ k.succ (k.succ, false)).1
      rw [← tail_turn k] at h
      simpa using h
    · simpa using homologyHom_turn_curveClass k (k, false)

end FiniteTypeFoundations.JohnsonKernel

end
