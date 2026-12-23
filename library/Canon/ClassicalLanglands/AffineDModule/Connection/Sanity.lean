import Canon.ClassicalLanglands.AffineDModule.Connection

/-!
# Tests for integrable connections on affine spaces

The connections on the free module of rank one are the `d + a` with `a` a closed one-form.
-/

noncomputable section

open CategoryTheory

universe u

namespace AffineDModule

open MvPolynomial (pderiv)

variable {k : Type u} [CommRing k] {σ : Type}

/-- The partial derivatives make `k[X_i]` a module with integrable connection. -/
theorem exists_connection_pderiv :
    ∃ c : Connection (ModuleCat.of (MvPolynomial σ k) (MvPolynomial σ k)),
      ∀ i (p : MvPolynomial σ k), c.del i p = pderiv i p :=
  ⟨{ del := fun i => (pderiv i).toLinearMap.toAddMonoidHom
     leibniz := fun i p m => by
       show pderiv i (p * m) = pderiv i p * m + p * pderiv i m
       rw [MvPolynomial.pderiv_mul]
     comm := pderiv_comm }, fun _ _ => rfl⟩

/-- On the free module of rank one a connection is `∂_i + a_i`, with `a_i` its value on `1`. -/
theorem connection_rankOne_apply
    (c : Connection (ModuleCat.of (MvPolynomial σ k) (MvPolynomial σ k))) (i : σ)
    (p : MvPolynomial σ k) :
    (show MvPolynomial σ k from c.del i p) =
      pderiv i p + p * (show MvPolynomial σ k from c.del i (1 : MvPolynomial σ k)) := by
  have h := c.leibniz i p (1 : MvPolynomial σ k)
  simp only [smul_eq_mul, mul_one] at h
  exact h

/-- The integrable connections on the free module of rank one are the `d + a` with `da = 0`. -/
theorem exists_connection_rankOne_iff (a : σ → MvPolynomial σ k) :
    (∃ c : Connection (ModuleCat.of (MvPolynomial σ k) (MvPolynomial σ k)),
        ∀ i, c.del i (1 : MvPolynomial σ k) = a i) ↔
      ∀ i j, pderiv i (a j) = pderiv j (a i) := by
  constructor
  · rintro ⟨c, hc⟩ i j
    have h := c.comm i j (1 : MvPolynomial σ k)
    rw [hc i, hc j] at h
    have hi := connection_rankOne_apply c i (a j)
    have hj := connection_rankOne_apply c j (a i)
    rw [hc i] at hi
    rw [hc j] at hj
    have h' : pderiv i (a j) + a j * a i = pderiv j (a i) + a i * a j :=
      hi.symm.trans (h.trans hj)
    rwa [mul_comm (a j), add_left_inj] at h'
  · intro h
    refine ⟨{ del := fun i => (pderiv i).toLinearMap.toAddMonoidHom + AddMonoidHom.mulLeft (a i)
              leibniz := fun i p m => ?_
              comm := fun i j m => ?_ }, fun i => ?_⟩
    · show pderiv i (p * m) + a i * (p * m) = pderiv i p * m + p * (pderiv i m + a i * m)
      rw [MvPolynomial.pderiv_mul]; ring
    · show pderiv i (pderiv j m + a j * m) + a i * (pderiv j m + a j * m) =
        pderiv j (pderiv i m + a i * m) + a j * (pderiv i m + a i * m)
      simp only [map_add, MvPolynomial.pderiv_mul, h i j, pderiv_comm i j m]
      ring
    · show pderiv i (1 : MvPolynomial σ k) + a i * 1 = a i
      simp

/-- A connection is linear over the constants. -/
theorem connection_del_C_smul {N : ModuleCat.{u} (MvPolynomial σ k)} (c : Connection N) (i : σ)
    (r : k) (m : N) :
    c.del i ((MvPolynomial.C r : MvPolynomial σ k) • m) =
      (MvPolynomial.C r : MvPolynomial σ k) • c.del i m := by
  rw [c.leibniz, MvPolynomial.pderiv_C, zero_smul, zero_add]

/-- Two connections on one module differ by an endomorphism over the functions. -/
theorem connection_sub_smul {N : ModuleCat.{u} (MvPolynomial σ k)} (c c' : Connection N) (i : σ)
    (p : MvPolynomial σ k) (m : N) :
    c.del i (p • m) - c'.del i (p • m) = p • (c.del i m - c'.del i m) := by
  rw [c.leibniz, c'.leibniz, smul_sub, add_sub_add_left_eq_sub]

/-- A connection must satisfy the Leibniz rule: the zero operator is none. -/
theorem not_connection_zero [Nontrivial k] {τ : Type} (j : τ)
    (c : Connection (ModuleCat.of (MvPolynomial τ k) (MvPolynomial τ k))) : c.del j ≠ 0 := by
  intro h
  have h' := c.leibniz j (MvPolynomial.X j) (1 : MvPolynomial τ k)
  simp [h] at h'

/-- A curved connection is none: on the plane, `∂_0 + y` and `∂_1` do not commute. -/
theorem not_connection_of_curvature [Nontrivial k]
    (c : Connection (ModuleCat.of (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k)))
    (h₀ : c.del 0 (1 : MvPolynomial (Fin 2) k) = (MvPolynomial.X 1 : MvPolynomial (Fin 2) k))
    (h₁ : c.del 1 (1 : MvPolynomial (Fin 2) k) = (0 : MvPolynomial (Fin 2) k)) : False := by
  have h := c.comm 1 0 (1 : MvPolynomial (Fin 2) k)
  have e : c.del 1 (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) = (1 : MvPolynomial (Fin 2) k) := by
    have h' := c.leibniz 1 (MvPolynomial.X 1) (1 : MvPolynomial (Fin 2) k)
    rw [h₁] at h'
    simpa using h'
  rw [h₀, h₁, e, map_zero] at h
  exact one_ne_zero (α := MvPolynomial (Fin 2) k) h

/-- A connection on the line for which `1` is horizontal sends the coordinate to `1`. -/
theorem connection_del_coordinate {k : Type u} [CommRing k]
    (c : Connection (ModuleCat.of (MvPolynomial (Fin 1) k) (MvPolynomial (Fin 1) k)))
    (h : c.del 0 (1 : MvPolynomial (Fin 1) k) = (0 : MvPolynomial (Fin 1) k)) :
    c.del 0 (MvPolynomial.X 0 : MvPolynomial (Fin 1) k) = (1 : MvPolynomial (Fin 1) k) := by
  have e := c.leibniz 0 (MvPolynomial.X 0) (1 : MvPolynomial (Fin 1) k)
  rw [h] at e
  simpa using e

/-- On the point there is exactly one connection on every module. -/
theorem connection_point (N : ModuleCat.{u} (MvPolynomial Empty k)) :
    Nonempty (Connection N) ∧ ∀ c c' : Connection N, c.del = c'.del :=
  ⟨⟨⟨fun i => i.elim, fun i => i.elim, fun i => i.elim⟩⟩, fun _ _ => funext fun i => i.elim⟩

end AffineDModule

end
