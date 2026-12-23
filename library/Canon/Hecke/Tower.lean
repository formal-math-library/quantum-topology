import Canon.Lemmas.Hecke.Basic
import Mathlib.Algebra.Colimit.DirectLimit

/-!
# The tower of type A Hecke algebras and its inductive limit

`HeckeAlgebraB.incl` is the standard map `H_m → H_n` for `m ≤ n`, which sends each generator to
the generator with the same index; `HeckeAlgebraB.Limit` is the direct limit of the resulting
directed system of algebras, with canonical maps `HeckeAlgebraB.toLimit`.
-/

namespace HeckeAlgebraB

variable {R : Type*} [CommRing R] (a b : R) {n : ℕ}

/-- The universal property of the presentation: elements `f i` of an `R`-algebra that satisfy
the defining relations determine an algebra map out of the Hecke algebra. -/
def lift {A : Type*} [Semiring A] [Algebra R A] (f : Fin (n - 1) → A)
    (hq : ∀ i, f i * f i = a • f i + algebraMap R A b)
    (hb : ∀ i j : Fin (n - 1), j.val = Nat.succ i.val → f i * f j * f i = f j * f i * f j)
    (hc : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val → f i * f j = f j * f i) :
    HeckeAlgebraB R a b n →ₐ[R] A :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R f, by
    rintro x y (⟨i, rfl, rfl⟩ | ⟨i, j, h, rfl, rfl⟩ | ⟨i, j, h, rfl, rfl⟩)
    · simp [hq i]
    · simp [hb i j h]
    · simp [hc i j h]⟩

/-- The map given by the universal property sends each generator where it was told to. -/
theorem lift_T {A : Type*} [Semiring A] [Algebra R A] (f : Fin (n - 1) → A) (hq) (hb) (hc)
    (i : Fin (n - 1)) : lift a b f hq hb hc (T a b i) = f i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply f i)

/-- The standard map from the Hecke algebra on `m` strands to the one on `n ≥ m` strands: the
algebra map sending the generator `T i` to the generator `T i` with the same index.

Convention: defined for all `m ≤ n`, where the source names the one-step inclusions; for `m ≤ 1` the algebra on `m` strands is the ground ring, with no generator, and the map is the structure map of the algebra on `n` strands.

See more: birman-brendle-braids-survey p.48 -/
def incl {m n : ℕ} (h : m ≤ n) : HeckeAlgebraB R a b m →ₐ[R] HeckeAlgebraB R a b n :=
  lift a b (fun i => T a b (Fin.castLE (Nat.sub_le_sub_right h 1) i))
    (fun _ => T_mul_self a b _)
    (fun _ _ hij => T_braid a b _ _ hij)
    (fun _ _ hij => T_comm a b _ _ hij)

instance instDirectedSystem :
    DirectedSystem (HeckeAlgebraB R a b) (fun _ _ h => ⇑(incl a b h)) where
  map_self n x := by
    have : incl a b (le_refl n) = AlgHom.id R _ :=
      algHom_ext a b fun i => by simp [incl, lift_T]
    rw [this]
    rfl
  map_map k j i hij hjk x := by
    have : (incl a b hjk).comp (incl a b hij) = incl a b (hij.trans hjk) :=
      algHom_ext a b fun i => by simp [incl, lift_T]
    exact congrArg (fun f => f x) this

/-- Abbreviation for the inductive limit of the tower of Hecke algebras along the standard maps
`HeckeAlgebraB.incl`: Mathlib's direct limit of this directed system of algebras, a ring and an
`R`-algebra.  The tower is indexed from `n = 0`; the algebras on zero and on one strand have no
generators, so starting the tower at one strand gives the same limit. -/
abbrev Limit (R : Type*) [CommRing R] (a b : R) : Type _ :=
  DirectLimit (HeckeAlgebraB R a b) (fun _ _ h => incl a b h)

/-- The canonical algebra map from the Hecke algebra on `n` strands to the inductive limit of
the tower: Mathlib's `DirectLimit.Algebra.of` for this directed system. -/
noncomputable def toLimit (n : ℕ) : HeckeAlgebraB R a b n →ₐ[R] Limit R a b :=
  DirectLimit.Algebra.of (HeckeAlgebraB R a b) (fun _ _ h => incl a b h) n

end HeckeAlgebraB
