import Canon.Cluster.SeedTorus
import Canon.Lemmas.Cluster.SplitTorusPoints
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# The seed X-torus and the seed A-torus: tests

The points of the two tori with values in an algebra `S` over the base ring are the families of
units of `S` indexed by `J` and by `I`, multiplied pointwise; the members of the family of a
point are the values of the coordinate functions. So over a finite ring with `q - 1` units the
X-torus has `(q - 1) ^ |J|` points and the A-torus `(q - 1) ^ |I|`. Both are commutative group
schemes. For the seed of the quiver `0 → 1 → 2` with the frozen index `2` the X-torus has `16`
points and the A-torus `64` points with values in the integers modulo `5`, so the two tori are
not isomorphic; a seed with `J` empty has the trivial X-torus.
-/

namespace Cluster.SeedTorusSanity

open AlgebraicGeometry CategoryTheory MonObj Seed

/-! ### Points -/

/-- The points of the seed X-torus with values in an algebra `S` over the base ring are the
families of units of `S` indexed by `J`, and the group structure of the torus multiplies them
pointwise. The member of index `j` is the value at the point of the coordinate `X_j`, the
character of the basis vector `e_j`. -/
theorem exists_xTorus_points_mulEquiv {I : Type} [Finite I] (i : Seed I) (R S : Type) [CommRing R]
    [CommRing S] [Algebra R S] [DecidableEq i.J] :
    ∃ e : ((Spec (.of S)).asOver (Spec (.of R)) ⟶ (i.xTorus R).X) ≃* (i.J → Sˣ),
      ∀ p j, (e p j : S) = ((Spec.mapMulEquiv (R := R) (S := AddMonoidAlgebra R (i.J → ℤ))
        (T := S)).symm p).ofConv (AddMonoidAlgebra.single (Pi.single j 1) 1) := by
  cases nonempty_fintype i.J
  exact ⟨splitTorusPointsMulEquiv R S i.J, fun p j => splitTorusPointsMulEquiv_apply R S i.J p j⟩

/-- The points of the seed A-torus with values in an algebra `S` over the base ring are the
families of units of `S` indexed by `I`, multiplied pointwise; the member of index `k` is the
value at the point of the coordinate `A_k`. -/
theorem exists_aTorus_points_mulEquiv {I : Type} [Finite I] [DecidableEq I] (i : Seed I)
    (R S : Type) [CommRing R] [CommRing S] [Algebra R S] :
    ∃ e : ((Spec (.of S)).asOver (Spec (.of R)) ⟶ (i.aTorus R).X) ≃* (I → Sˣ),
      ∀ p k, (e p k : S) = ((Spec.mapMulEquiv (R := R) (S := AddMonoidAlgebra R (I → ℤ))
        (T := S)).symm p).ofConv (AddMonoidAlgebra.single (Pi.single k 1) 1) := by
  cases nonempty_fintype I
  exact ⟨splitTorusPointsMulEquiv R S I, fun p k => splitTorusPointsMulEquiv_apply R S I p k⟩

/-- The seed X-torus has `(q - 1) ^ |J|` points with values in a finite ring with `q - 1`
units. -/
theorem natCard_xTorus_points {I : Type} [Finite I] (i : Seed I) (R S : Type) [CommRing R]
    [CommRing S] [Algebra R S] [Finite S] :
    Nat.card ((Spec (.of S)).asOver (Spec (.of R)) ⟶ (i.xTorus R).X) =
      Nat.card Sˣ ^ Nat.card i.J := by
  classical
  cases nonempty_fintype i.J
  exact natCard_splitTorus_points R S i.J

/-- The seed A-torus has `(q - 1) ^ |I|` points with values in a finite ring with `q - 1`
units. -/
theorem natCard_aTorus_points {I : Type} [Finite I] (i : Seed I) (R S : Type) [CommRing R]
    [CommRing S] [Algebra R S] [Finite S] :
    Nat.card ((Spec (.of S)).asOver (Spec (.of R)) ⟶ (i.aTorus R).X) =
      Nat.card Sˣ ^ Nat.card I := by
  classical
  cases nonempty_fintype I
  exact natCard_splitTorus_points R S I

/-! ### Group structure -/

/-- The seed X-torus is a commutative group scheme. -/
theorem isCommMonObj_xTorus {I : Type} [Finite I] (i : Seed I) (R : Type) [CommRing R] :
    IsCommMonObj (i.xTorus R).X := by
  unfold xTorus
  infer_instance

/-- The seed A-torus is a commutative group scheme. -/
theorem isCommMonObj_aTorus {I : Type} [Finite I] (i : Seed I) (R : Type) [CommRing R] :
    IsCommMonObj (i.aTorus R).X := by
  unfold aTorus
  infer_instance

/-! ### Examples -/

/-- The seed of the quiver `0 → 1 → 2` with the symmetrizer `1`, in which the index `2` is
frozen. -/
def chain : Seed (Fin 3) where
  J := {0, 1}
  ε := !![0, 1, 0; -1, 0, 1; 0, -1, 0]
  d := fun _ => 1
  d_pos := fun _ => one_pos
  skew := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp

/-- The integers modulo `5` have four units. -/
theorem natCard_units_zmod_five : Nat.card (ZMod 5)ˣ = 4 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]

/-- The seed X-torus of the quiver `0 → 1 → 2` with `2` frozen has rank two: it has `16` points
with values in the integers modulo `5`. -/
theorem natCard_xTorus_chain_points :
    Nat.card ((Spec (.of (ZMod 5))).asOver (Spec (.of ℤ)) ⟶ (chain.xTorus ℤ).X) = 16 := by
  rw [natCard_xTorus_points, natCard_units_zmod_five]
  have h : Nat.card chain.J = 2 := by
    rw [Nat.card_coe_set_eq]
    exact Set.ncard_pair (by decide)
  rw [h]
  norm_num

/-- The seed A-torus of the quiver `0 → 1 → 2` has rank three, whichever indices are frozen: it
has `64` points with values in the integers modulo `5`. -/
theorem natCard_aTorus_chain_points :
    Nat.card ((Spec (.of (ZMod 5))).asOver (Spec (.of ℤ)) ⟶ (chain.aTorus ℤ).X) = 64 := by
  rw [natCard_aTorus_points, natCard_units_zmod_five, Nat.card_fin]
  norm_num

/-- Non-example: the seed X-torus and the seed A-torus of a seed with a frozen index are not
isomorphic over the base. -/
theorem isEmpty_xTorus_chain_iso_aTorus :
    IsEmpty ((chain.xTorus ℤ).X ≅ (chain.aTorus ℤ).X) := by
  refine ⟨fun φ => ?_⟩
  have h := Nat.card_congr (Iso.homCongr (Iso.refl ((Spec (.of (ZMod 5))).asOver (Spec (.of ℤ)))) φ)
  rw [natCard_xTorus_chain_points, natCard_aTorus_chain_points] at h
  exact absurd h (by decide)

/-- A seed all of whose indices are frozen has the trivial seed X-torus: it has exactly one point
with values in any finite algebra over the base, while its A-torus is the full torus. -/
theorem natCard_xTorus_points_of_J_eq_empty {I : Type} [Finite I] (i : Seed I) (h : i.J = ∅)
    (R S : Type) [CommRing R] [CommRing S] [Algebra R S] [Finite S] :
    Nat.card ((Spec (.of S)).asOver (Spec (.of R)) ⟶ (i.xTorus R).X) = 1 := by
  rw [natCard_xTorus_points, h]
  simp

/-- A seed without frozen indices has seed tori with the same numbers of points. -/
theorem natCard_xTorus_points_of_J_eq_univ {I : Type} [Finite I] (i : Seed I)
    (h : i.J = Set.univ) (R S : Type) [CommRing R] [CommRing S] [Algebra R S] [Finite S] :
    Nat.card ((Spec (.of S)).asOver (Spec (.of R)) ⟶ (i.xTorus R).X) =
      Nat.card ((Spec (.of S)).asOver (Spec (.of R)) ⟶ (i.aTorus R).X) := by
  rw [natCard_xTorus_points, natCard_aTorus_points, h,
    Nat.card_congr (Equiv.Set.univ I)]

/-! ### The two tori of a seed -/

/-- The two tori of a seed have `(q - 1) ^ |J|` and `(q - 1) ^ |I|` points with values in a
finite ring with `q - 1` units: the first is the X-torus and the second the A-torus. -/
theorem natCard_tori_points {I : Type} [Finite I] (i : Seed I) (R S : Type) [CommRing R]
    [CommRing S] [Algebra R S] [Finite S] :
    Nat.card ((Spec (.of S)).asOver (Spec (.of R)) ⟶ (i.tori R).1.X) =
        Nat.card Sˣ ^ Nat.card i.J ∧
      Nat.card ((Spec (.of S)).asOver (Spec (.of R)) ⟶ (i.tori R).2.X) =
        Nat.card Sˣ ^ Nat.card I :=
  ⟨natCard_xTorus_points i R S, natCard_aTorus_points i R S⟩

/-- For the quiver `0 → 1 → 2` with `2` frozen the first of the two tori has `16` points with
values in the integers modulo `5` and the second has `64`: the frozen index gives a coordinate of
the A-torus only. -/
theorem natCard_tori_chain_points :
    Nat.card ((Spec (.of (ZMod 5))).asOver (Spec (.of ℤ)) ⟶ (chain.tori ℤ).1.X) = 16 ∧
      Nat.card ((Spec (.of (ZMod 5))).asOver (Spec (.of ℤ)) ⟶ (chain.tori ℤ).2.X) = 64 :=
  ⟨natCard_xTorus_chain_points, natCard_aTorus_chain_points⟩

/-- Both tori of a seed are commutative group schemes. -/
theorem isCommMonObj_tori {I : Type} [Finite I] (i : Seed I) (R : Type) [CommRing R] :
    IsCommMonObj (i.tori R).1.X ∧ IsCommMonObj (i.tori R).2.X :=
  ⟨isCommMonObj_xTorus i R, isCommMonObj_aTorus i R⟩

end Cluster.SeedTorusSanity
