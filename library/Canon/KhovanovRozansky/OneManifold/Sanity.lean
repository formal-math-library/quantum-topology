import Canon.KhovanovRozansky.OneManifold
import Canon.KhovanovRozansky.Resolution.Sanity
import Canon.Lemmas.KhovanovRozansky.TensorListPerm
import Canon.Lemmas.KhovanovRozansky.CobordismCount
import Canon.Models.CobordismObjects

/-!
# Tests for the factorization of a one-manifold with boundary

The factorization `C(N)` does not depend, up to isomorphism, on the order in which the arcs of
`N` are taken.  For one arc from `j` to `i` it is the factorization `L^i_j` of the arc, with its
two basis elements and its two maps; for one circle it is the factorization `A⟨1⟩`, all of whose
basis elements are odd, and not the factorization `A` with the same basis in even parity; for the
empty manifold it is the polynomial ring in even parity.  A further circle tensors `C(N)` with
`A⟨1⟩`, and `C(N)` is free of rank `2 ^ a * n ^ c` for `a` arcs and `c` circles, the rank of the
factorization of `N` built from free factorizations with matrices.
-/

namespace KhovanovRozansky

namespace OneManifold

open CategoryTheory MatrixFactorization CobordismObjects TensorProduct

section

variable {I : Type} [Fintype I] {s : I → ℤˣ} {hs : IsBalanced s}

/-- Property. The factorization `C(N)` does not depend on the order of the arcs: for every list
`l` in which each boundary point of sign `-1` occurs once, it is isomorphic to the tensor product
of the factors of the components of `N` with the arcs taken along `l`. -/
theorem nonempty_factorizationB_iso_tensorList (N : OneManifold I s hs) (n : ℕ)
    {l : List {i // s i = -1}} (hl : l.Nodup) (hl' : ∀ t, t ∈ l) :
    Nonempty (N.factorizationB n
      ≅ (tensorList n (N.componentFactors n l)).ofEq (N.sum_componentFactors n hl hl')) := by
  have hp : (Finset.univ : Finset {i // s i = -1}).toList.Perm l :=
    (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hl).2 fun t =>
      ⟨fun _ => hl' t, fun _ => Finset.mem_toList.2 (Finset.mem_univ t)⟩
  exact ((FactorIso.ofEq _ _).trans
    (factorIso_tensorList_of_perm ((hp.map _).append_right _))).nonempty_iso _

/-- Property. The factorization `C(N)` is free of rank `2 ^ a * n ^ c` over the polynomial ring,
for a one-manifold `N` with `a` arcs and `c` circles: every arc contributes two basis elements
and every circle `n`. -/
theorem natCard_gen_factorizationB (N : OneManifold I s hs) (n : ℕ) :
    Nat.card (N.factorizationB n).Gen = 2 ^ Fintype.card {i // s i = -1} * n ^ N.circles := by
  refine (natCard_gen_tensorList _).trans ?_
  rw [componentFactors, List.map_append, List.prod_append, List.map_map, List.map_replicate,
    List.prod_replicate]
  congr 1
  · refine (List.prod_eq_pow_card _ 2 fun x hx => ?_).trans ?_
    · obtain ⟨t, -, rfl⟩ := List.mem_map.1 hx
      exact natCard_gen_arcFactorization n _ _
    · rw [List.length_map, Finset.length_toList, Finset.card_univ]
  · exact congrArg (· ^ N.circles) (natCard_gen_loopFactor I n)

/-- Property. The factorization `C(N)` has the rank of the factorization of `N` that is built
from free factorizations given by matrices: the two have equally many basis elements. -/
theorem card_factorization_eq_natCard_gen_factorizationB (N : OneManifold I s hs) (n : ℕ) :
    Fintype.card (N.factorization ℚ n).ι = Nat.card (N.factorizationB n).Gen := by
  rw [natCard_gen_factorizationB]
  refine (FreeFactorization.card_tensorList _ _ _).trans ?_
  rw [Finset.prod_map_toList, Fintype.prod_sum_type]
  congr 1
  · exact (Finset.prod_congr rfl fun t _ => (Fintype.card_fin 2 : _)).trans (by simp)
  · exact (Finset.prod_congr rfl fun j _ => (Fintype.card_fin n : _)).trans (by simp)

/-- Property. One more circle tensors the factorization with `A⟨1⟩`: the factorization of `N`
with a further circle is isomorphic to the tensor product of `C(N)` and the factorization of a
circle. -/
theorem nonempty_factorizationB_succ_circles_iso (N : OneManifold I s hs) (n : ℕ) :
    Nonempty (OneManifold.factorizationB (I := I) (s := s) (hs := hs)
        ⟨N.arc, N.circles + 1⟩ n
      ≅ ((N.factorizationB n).tensor (loopFactor I n)).ofEq (add_zero _)) := by
  have h₁ : FactorIso
      (⟨_, tensorList n (componentFactors (I := I) (s := s) (hs := hs) ⟨N.arc, N.circles + 1⟩ n
        Finset.univ.toList)⟩ : Σ w : MvPolynomial I ℚ, GradedFactorization I n w)
      ⟨_, (tensorList n (N.componentFactors n Finset.univ.toList)).tensor
        (tensorList n [⟨0, loopFactor I n⟩])⟩ := by
    have e : componentFactors (I := I) (s := s) (hs := hs) ⟨N.arc, N.circles + 1⟩ n
          Finset.univ.toList
        = N.componentFactors n Finset.univ.toList ++ [⟨0, loopFactor I n⟩] := by
      show _ ++ List.replicate (N.circles + 1) _ = (_ ++ List.replicate N.circles _) ++ [_]
      rw [List.replicate_succ', List.append_assoc]
      rfl
    rw [e]
    exact factorIso_tensorList_append _ _
  have h₂ : FactorIso
      (⟨_, (tensorList n (N.componentFactors n Finset.univ.toList)).tensor
        (tensorList n [⟨0, loopFactor I n⟩])⟩ :
          Σ w : MvPolynomial I ℚ, GradedFactorization I n w)
      ⟨_, (N.factorizationB n).tensor (loopFactor I n)⟩ :=
    FactorIso.tensor (P := ⟨_, tensorList n (N.componentFactors n Finset.univ.toList)⟩)
      (P' := ⟨_, N.factorizationB n⟩) (Q := ⟨_, tensorList n [⟨0, loopFactor I n⟩]⟩)
      (Q' := ⟨0, loopFactor I n⟩) (FactorIso.ofEq _ _).symm
      (factorIso_tensorList_singleton _)
  exact ((FactorIso.ofEq _ _).trans (h₁.trans h₂)).nonempty_iso _

end

/-- Value. For the two-point set with `s(true) = 1`, `s(false) = -1` the potential is
`x_true ^ (n + 1) - x_false ^ (n + 1)`. -/
theorem signedPotential_sBool (n : ℕ) :
    signedPotential n sBool
      = (MvPolynomial.X true : MvPolynomial Bool ℚ) ^ (n + 1) - MvPolynomial.X false ^ (n + 1) := by
  simp [signedPotential, sBool, sub_eq_add_neg]

/-- Value. For the empty set the potential is zero. -/
theorem signedPotential_sEmpty (n : ℕ) : signedPotential n sEmpty = 0 := by
  simp [signedPotential]

/-- The only boundary point of sign `-1` of the two-point set is `false`. -/
theorem toList_univ_sBool :
    (Finset.univ : Finset {i // sBool i = -1}).toList = [⟨false, by decide⟩] := by
  have h : (Finset.univ : Finset {i // sBool i = -1}) = {⟨false, by decide⟩} := by decide
  rw [h, Finset.toList_singleton]

/-- The empty set has no boundary point of sign `-1`. -/
theorem toList_univ_sEmpty : (Finset.univ : Finset {i // sEmpty i = -1}).toList = [] := by
  rw [Finset.univ_eq_empty, Finset.toList_empty]

/-- Value. For the arc from the point `false` to the point `true` the factorization `C(N)` is
the tensor product of the factorization `L^true_false` of the arc with the unit, the polynomial
ring in even parity and degree `0`, which closes the tensor product of a list. -/
theorem factorizationB_stripObj_eq (n : ℕ) :
    stripObj.factorizationB n
      = ((arcFactorizationB n true false).tensor (GradedFactorization.tensorUnit Bool n)).ofEq
        ((add_zero _).trans (signedPotential_sBool n).symm) :=
  stripObj.factorizationB_eq_of_toList_eq n toList_univ_sBool

/-- Example. For the arc from the point `false` to the point `true` the factorization `C(N)` is
isomorphic to the factorization `L^true_false` of the arc, a factorization of
`x_true ^ (n + 1) - x_false ^ (n + 1)`. -/
theorem nonempty_factorizationB_stripObj_iso (n : ℕ) :
    Nonempty (stripObj.factorizationB n
      ≅ (arcFactorizationB n true false).ofEq (signedPotential_sBool n).symm) := by
  rw [factorizationB_stripObj_eq]
  exact ((FactorIso.ofEq _ _).trans
    (factorIso_tensor_unit ⟨_, arcFactorizationB n true false⟩)).nonempty_iso _

/-- Example. For the arc from `false` to `true` the factorization `C(N)` has the form
`R → R{1 - n} → R`: an even basis element `g₀` of degree `0` and an odd one `g₁` of degree
`1 - n`, and no others; the differential takes `g₀` to `π g₁`, where
`π = ∑ₖ x_true ^ k x_false ^ (n - k)`, and `g₁` to `(x_true - x_false) g₀`. -/
theorem factorizationB_stripObj_form (n : ℕ) :
    ∃ g₀ g₁ : (stripObj.factorizationB n).Gen,
      (∀ g, g = g₀ ∨ g = g₁) ∧
      (stripObj.factorizationB n).parity g₀ = 0 ∧ (stripObj.factorizationB n).parity g₁ = 1 ∧
      (stripObj.factorizationB n).deg g₀ = 0 ∧ (stripObj.factorizationB n).deg g₁ = 1 - n ∧
      (stripObj.factorizationB n).d ((stripObj.factorizationB n).basis g₀)
        = (∑ k ∈ Finset.range (n + 1),
            (MvPolynomial.X true : MvPolynomial Bool ℚ) ^ k * MvPolynomial.X false ^ (n - k))
          • (stripObj.factorizationB n).basis g₁ ∧
      (stripObj.factorizationB n).d ((stripObj.factorizationB n).basis g₁)
        = (MvPolynomial.X true - MvPolynomial.X false : MvPolynomial Bool ℚ)
          • (stripObj.factorizationB n).basis g₀ := by
  rw [factorizationB_stripObj_eq]
  obtain ⟨g₀, g₁, hall, hp0, hp1, hd0, hd1, h0, h1⟩ := arcFactorization_form n true false
  refine ⟨(g₀, ()), (g₁, ()), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨g, ⟨⟩⟩
    rcases hall g with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · exact (congrArg (· + (0 : ZMod 2)) hp0).trans (add_zero _)
  · exact (congrArg (· + (0 : ZMod 2)) hp1).trans (add_zero _)
  · exact (congrArg (· + (0 : ℤ)) hd0).trans (add_zero _)
  · exact (congrArg (· + (0 : ℤ)) hd1).trans (add_zero _)
  · exact GradedFactorization.tensor_tensorUnit_d_basis _ h0 ()
  · exact GradedFactorization.tensor_tensorUnit_d_basis _ h1 ()

/-- Value. For one circle, with no boundary points, the factorization `C(N)` is the tensor
product of the factorization `A⟨1⟩` of a circle with the unit. -/
theorem factorizationB_circleObj_eq (n : ℕ) :
    circleObj.factorizationB n
      = ((circleFactorizationB n).tensor (GradedFactorization.tensorUnit Empty n)).ofEq
        ((add_zero _).trans (signedPotential_sEmpty n).symm) :=
  circleObj.factorizationB_eq_of_toList_eq n toList_univ_sEmpty

/-- Example. For one circle, with no boundary points, the factorization `C(N)` is isomorphic to
the factorization `A⟨1⟩` of a circle, a factorization of zero over `ℚ`. -/
theorem nonempty_factorizationB_circleObj_iso (n : ℕ) :
    Nonempty (circleObj.factorizationB n
      ≅ (circleFactorizationB n).ofEq (signedPotential_sEmpty n).symm) := by
  rw [factorizationB_circleObj_eq]
  exact ((FactorIso.ofEq _ _).trans
    (factorIso_tensor_unit ⟨_, circleFactorizationB n⟩)).nonempty_iso _

/-- Example. For one circle the basis elements of `C(N)` are all odd: the circle contributes the
shifted factorization `A⟨1⟩`. -/
theorem factorizationB_circleObj_parity (n : ℕ) (g : (circleObj.factorizationB n).Gen) :
    (circleObj.factorizationB n).parity g = 1 := by
  revert g
  rw [factorizationB_circleObj_eq]
  rintro ⟨i, ⟨⟩⟩
  exact add_zero _

/-- A factorization isomorphic to another one after the same change of the potential along an
equality is isomorphic to it. -/
theorem nonempty_iso_of_ofEq_iso {ι : Type} {n : ℕ} {w w' : MvPolynomial ι ℚ} (h : w = w')
    {X Y : GradedFactorization ι n w} (e : X.ofEq h ≅ Y.ofEq h) : Nonempty (X ≅ Y) := by
  subst h
  exact ⟨e⟩

/-- Non-example. For `n ≥ 1` the factorization `C(N)` of one circle is not the factorization `A`
with the same basis in even parity, the shift of `A⟨1⟩`: the circle contributes `A⟨1⟩`, and not
`A` itself. -/
theorem not_nonempty_factorizationB_circleObj_iso_shift (n : ℕ) (hn : 1 ≤ n) :
    ¬ Nonempty (circleObj.factorizationB n
      ≅ (circleFactorizationB n).shift.ofEq (signedPotential_sEmpty n).symm) := by
  rintro ⟨e⟩
  obtain ⟨e'⟩ := nonempty_factorizationB_circleObj_iso n
  obtain ⟨f⟩ := nonempty_iso_of_ofEq_iso _ (e'.symm ≪≫ e)
  exact not_nonempty_circleFactorization_iso_shift n hn ⟨(toHmfAll Empty n 0).mapIso f⟩

/-- Example. For the empty one-manifold the factorization `C(N)` is the unit of the tensor
product, the ring `ℚ` in even parity and degree `0`. -/
theorem nonempty_factorizationB_empty_iso (n : ℕ) :
    Nonempty (OneManifold.factorizationB (I := Empty) (s := sEmpty) (hs := sEmpty_balanced)
        ⟨circleObj.arc, 0⟩ n
      ≅ (GradedFactorization.tensorUnit Empty n).ofEq (signedPotential_sEmpty n).symm) := by
  rw [OneManifold.factorizationB_eq_of_toList_eq (I := Empty) (s := sEmpty)
    (hs := sEmpty_balanced) ⟨circleObj.arc, 0⟩ n toList_univ_sEmpty]
  exact ⟨Iso.refl _⟩

end OneManifold

end KhovanovRozansky
