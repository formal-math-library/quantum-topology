import Canon.Jacobi.FullOpenSpace
import Canon.Jacobi.Union

/-!
# The universal property of the space of all open Jacobi diagrams

A linear map out of `Jacobi.FullOpenSpace R` is given by a function on graphs that respects the
renaming of vertices and legs, AS and IHX. The space receives the spaces `Jacobi.Space R L` of
diagrams whose legs are named by a finite set `L`, by forgetting the names, and a linear map out
of it is also given by linear maps on the spaces of diagrams with `m` named legs that do not
depend on the names.

## Main definitions

* `Jacobi.FullOpenSpace.lift`: the linear map given by a function on graphs.
* `Jacobi.FullOpenSpace.cls R D`: the class of a graph on any finite sets of vertices and legs.
* `Jacobi.FullOpenSpace.ofSpace R L`: the map that forgets the names of the legs.
* `Jacobi.FullOpenSpace.liftSpace`: the linear map given by linear maps on the spaces of diagrams
  with named legs.
-/

noncomputable section

namespace Jacobi

open Finsupp

namespace FullOpenSpace

variable (R : Type*) [CommRing R]

theorem mk_surjective : Function.Surjective (mk R) := Submodule.mkQ_surjective _

theorem mk_eq_zero_of_mem {x : Gen →₀ R} (hx : x ∈ relators R) : mk R x = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span hx)

variable {R}

theorem of_rename (n m : ℕ) (D : Diagram (Fin n) (Fin m)) (f : Equiv.Perm (Fin n))
    (g : Equiv.Perm (Fin m)) : of R n m ((D.relabel f).relabelLegs g) = of R n m D := by
  rw [of, of, ← sub_eq_zero, ← map_sub]
  exact mk_eq_zero_of_mem R (Or.inl (Or.inl ⟨n, m, D, f, g, rfl⟩))

theorem of_swap_slots (n m : ℕ) (D : Diagram (Fin n) (Fin m)) (v : Fin n) {i j : Fin 3}
    (hij : i ≠ j) :
    of R n m (D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))) = - of R n m D := by
  rw [of, of, eq_neg_iff_add_eq_zero, ← map_add]
  exact mk_eq_zero_of_mem R (Or.inl (Or.inr ⟨n, m, D, v, i, j, hij, rfl⟩))

theorem of_ihx (n m : ℕ) (D : Diagram (Fin n) (Fin m)) {v w : Fin n} (hvw : v ≠ w)
    (h : D.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) :
    of R n m D = of R n m (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1))))
      + of R n m (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))) := by
  rw [of, of, of, ← sub_eq_zero, ← sub_sub, ← map_sub, ← map_sub]
  exact mk_eq_zero_of_mem R (Or.inr ⟨n, m, D, v, w, hvw, h, rfl⟩)

section lift

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- A linear map out of the space of open diagrams is given by a function on diagrams that
respects renaming, AS and IHX. -/
def lift (f : ∀ n m, Diagram (Fin n) (Fin m) → M)
    (hren : ∀ n m D (e : Equiv.Perm (Fin n)) (g : Equiv.Perm (Fin m)),
      f n m ((D.relabel e).relabelLegs g) = f n m D)
    (has : ∀ n m D (v : Fin n) (i j : Fin 3), i ≠ j →
      f n m (D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))) = - f n m D)
    (hihx : ∀ n m D (v w : Fin n), v ≠ w → D.pair (Sum.inl (v, 0)) = Sum.inl (w, 0) →
      f n m D = f n m (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1))))
        + f n m (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2))))) :
    FullOpenSpace R →ₗ[R] M :=
  Submodule.liftQ (Submodule.span R (relators R))
    (Finsupp.lift M R Gen fun x => f x.1 x.2.1 x.2.2) <| by
    rw [Submodule.span_le]
    rintro x ((⟨n, m, D, e, g, rfl⟩ | ⟨n, m, D, v, i, j, hij, rfl⟩) | ⟨n, m, D, v, w, hvw, h, rfl⟩)
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, Finsupp.lift_apply,
        Finsupp.sum_single_index, zero_smul, one_smul, hren, sub_self]
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_add, Finsupp.lift_apply,
        Finsupp.sum_single_index, zero_smul, one_smul, has n m D v i j hij, neg_add_cancel]
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, Finsupp.lift_apply,
        Finsupp.sum_single_index, zero_smul, one_smul]
      rw [hihx n m D v w hvw h, add_sub_cancel_left, sub_self]

@[simp]
theorem lift_of (f : ∀ n m, Diagram (Fin n) (Fin m) → M) (hren) (has) (hihx) (n m : ℕ)
    (D : Diagram (Fin n) (Fin m)) : lift f hren has hihx (of R n m D) = f n m D := by
  change (Finsupp.lift M R Gen fun x => f x.1 x.2.1 x.2.2) (single ⟨n, m, D⟩ 1) = f n m D
  simp

end lift

theorem induction_on {P : FullOpenSpace R → Prop} (x : FullOpenSpace R) (h0 : P 0)
    (hof : ∀ n m D, P (of R n m D)) (hadd : ∀ x y, P x → P y → P (x + y))
    (hsmul : ∀ (r : R) x, P x → P (r • x)) : P x := by
  obtain ⟨y, rfl⟩ := mk_surjective R x
  induction y using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact h0
  | add x y hx hy => rw [map_add]; exact hadd _ _ hx hy
  | single a r =>
    have := hsmul r _ (hof a.1 a.2.1 a.2.2)
    rwa [of, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one] at this

/-- Two linear maps out of the space of open diagrams that agree on all diagrams are equal. -/
theorem hom_ext {M : Type*} [AddCommGroup M] [Module R M] {f g : FullOpenSpace R →ₗ[R] M}
    (h : ∀ n m D, f (of R n m D) = g (of R n m D)) : f = g := by
  ext x
  induction x using induction_on with
  | h0 => simp
  | hof n m D => exact h n m D
  | hadd x y hx hy => simp [hx, hy]
  | hsmul r x hx => simp [hx]

variable (R)

/-- The class in the space of open diagrams of a graph on any finite sets of trivalent vertices
and of legs. -/
def cls {V L : Type*} [Fintype V] [Fintype L] (D : Diagram V L) : FullOpenSpace R :=
  of R (Fintype.card V) (Fintype.card L)
    ((D.relabel (Fintype.equivFin V)).relabelLegs (Fintype.equivFin L))

/-- The map from the space of diagrams with `m` named legs that forgets the names of the
legs. -/
def ofNamed (m : ℕ) : Space R (Fin m) →ₗ[R] FullOpenSpace R :=
  Space.lift (fun n D => of R n m D)
    (fun n D f => by
      have h := of_rename (R := R) n m D f (Equiv.refl _)
      rwa [Diagram.relabelLegs, Diagram.legEquiv, Equiv.sumCongr_refl, Diagram.map_refl] at h)
    (fun n D v i j hij => of_swap_slots n m D v hij)
    (fun n D v w hvw h => of_ihx n m D hvw h)

/-- The map from the space of diagrams whose legs are named by a finite set `L` to the space of
open diagrams: the names of the legs are forgotten. -/
def ofSpace (L : Type*) [Fintype L] [DecidableEq L] : Space R L →ₗ[R] FullOpenSpace R :=
  (ofNamed R (Fintype.card L)).comp (Space.relabelLegs R (Fintype.equivFin L))

section liftSpace

variable {R} {M : Type*} [AddCommGroup M] [Module R M]

/-- A linear map out of the space of open diagrams is given by linear maps on the spaces of
diagrams with `m` named legs, for every `m`, that do not change when the legs are renamed. -/
def liftSpace (f : ∀ m, Space R (Fin m) →ₗ[R] M)
    (hf : ∀ m (σ : Equiv.Perm (Fin m)) (x : Space R (Fin m)),
      f m (Space.relabelLegs R σ x) = f m x) : FullOpenSpace R →ₗ[R] M :=
  lift (fun n m D => f m (Space.of R n D))
    (fun n m D e g => by
      rw [← Space.relabelLegs_of, hf, Space.of_relabel])
    (fun n m D v i j hij => by rw [Space.of_swap_slots _ _ _ hij, map_neg])
    (fun n m D v w hvw h => by rw [Space.of_ihx _ _ hvw h, map_add])

end liftSpace

end FullOpenSpace

end Jacobi

end
