/-
Root vectors of the Hopf algebras `U(D, λ)`.
-/
import Canon.Lemmas.FurtherTheorems.PointedHopf.RootVectorPreimage
import Canon.FurtherTheorems.PointedHopf.Linked
import Canon.QuantumGroup.DeConciniKacSpecialization
import Canon.QuantumGroup.RootVector
import Canon.RootSystem.ReducedWord

/-!
# Root vectors

For a reduced word of the longest element of the Weyl group, quantum groups have Lusztig's root
vectors.  The positive parts of `U(D, λ)` and of a quantum group with the same Cartan matrix differ
by a linear isomorphism that keeps products up to nonzero scalars, and this yields root vectors in
`U(D, λ)`.

## Main definitions

* `FurtherTheorems.PointedHopf.rootVector`: the root vectors.
-/

noncomputable section

open scoped TensorProduct
open GarsideBaxter.FiniteGeneration.Pointed (freePiece twist)
open QuantumGroup (Uq RootDatum.rootLattice genericParameter)
open QuantumGroup.Uq (deConciniKacFormBase deConciniKacSpecialization)

namespace FurtherTheorems.PointedHopf

variable {θ : ℕ} {Γ k : Type*} [CommGroup Γ] [Field k]

namespace FiniteCartanDatum

variable (D : FiniteCartanDatum θ Γ k)

/-- The scalars of the linear isomorphism from the positive part of `U(D, λ)` to that of the quantum
group at `ζ`: `χ_j(g_i) ζ ^ (- d_i a_ij)` for `i ≤ j`, and one for `i > j`. -/
def cocycle (ζ : kˣ) (i j : Fin θ) : k :=
  if i ≤ j then (D.χ j (D.g i) * ζ ^ (-D.pairing i j) : kˣ) else 1

variable (w : List (Fin θ)) (r : Fin w.length)

/-- The element `x` of the free algebra on `x_1, …, x_θ` gives the root vector at the position `r`
of the word `w`: it has the degree of the root `β`, and the linear isomorphism `twist` carries it to
the value at `v = ζ` of Lusztig's root vector `E_β = T_(w_0) ⋯ T_(w_(r-1)) (E_(w_r))` of the quantum
group over `k(v)`.  Here `ζ` is the scalar of odd order with `χ_i(g_i) = ζ ^ (2 d_i)` on the
component of the root.  A multiple `p(v) E_β` with `p(ζ) = 1` is a polynomial in the `E_i`, `F_i`
and `K_μ` over `k[v, v⁻¹]`; the value is its class modulo `v - ζ`. -/
def IsRootVector (x : FreeAlgebra k (Fin θ)) : Prop :=
  x ∈ freePiece k (D.wordRoot w r) ∧ ∃ ζ : kˣ, Odd (orderOf ζ) ∧
    (∀ i, D.component i = D.component (w.get r) → D.χ i (D.g i) = ζ ^ (2 * D.d i)) ∧
    ∃ (p : Polynomial k) (y : deConciniKacFormBase k (RootDatum.rootLattice D.toCartanDatum)),
      p.eval (ζ : k) = 1 ∧ algebraMap _ (RatFunc k) p •
        Uq.posRootVector (RatFunc k) (genericParameter k) D.toCartanDatum w r = y ∧
      FreeAlgebra.lift k (deConciniKacSpecialization.E k D.toCartanDatum ζ)
        (twist (D.cocycle ζ) x) = deConciniKacSpecialization.mk k D.toCartanDatum ζ y

/-- The group element `g_β = ∏ g_i ^ n_i` for `β = ∑ n_i α_i` in the root lattice. -/
def groupAt (β : Fin θ →₀ ℤ) : Γ := ∏ i, D.g i ^ β i

/-- The character `χ_β = ∏ χ_i ^ n_i` for `β = ∑ n_i α_i` in the root lattice. -/
def characterAt (β : Fin θ →₀ ℤ) : Γ →* kˣ := ∏ i, D.χ i ^ β i

variable {D}

/-- The scalars `χ_i(g_i)` are the diagonal entries of a braiding of finite Cartan type. -/
theorem isOddCartanType [h : D.HasOddOrders] :
    IsOddCartanType D.toCartanDatum fun i => D.χ i (D.g i) where
  semisimple := D.isSemisimple
  edge i j := by rw [← D.cartan_condition, ← D.cartan_condition, mul_comm]
  ne_one := D.ne_one
  odd := h.odd
  coprime := h.coprime_three

variable (D) [D.HasOddOrders]

/-- The common order `N_J` of the scalars `χ_i(g_i)` for the vertices `i` of a component `J` of the
Dynkin diagram. -/
def componentOrder : D.Component → ℕ :=
  Quot.lift (fun i => orderOf (D.χ i (D.g i))) fun _ _ h =>
    D.isOddCartanType.orderOf_eq (component_eq_component_iff.2 (Quot.sound h))

/-- The order `N_β` for the root `β` at the position `r` of the word `w`: the one of the component
of `β`, which contains the letter at this position. -/
def rootOrder : ℕ := D.componentOrder (D.component (w.get r))

/-- The group element `g_β ^ N_β` for the root `β` at the position `r` of the word `w`. -/
def powerGroup : Γ := D.groupAt (D.wordRoot w r) ^ D.rootOrder w r

variable {D w} (h3 : ∀ i j m, D.cartan i j = -2 → m ≠ i → m ≠ j → D.component m = D.component i →
  orderOf (D.χ i (D.g i)) ≠ 3)
include h3

/-- The order three occurs at a double bond only if its ends have no further neighbour. -/
theorem isCartanType : IsCartanType D.toCartanDatum fun i => D.χ i (D.g i) where
  toIsOddCartanType := isOddCartanType
  isolated i j hi hij m hmi hmj := by
    have hc : D.component i = D.component j :=
      QuantumGroup.CartanDatum.component_eq_of_cartan_ne_zero (by rw [hij]; decide)
    refine ⟨of_not_not fun h => h3 i j m hij hmi hmj ?_ hi,
      of_not_not fun h => h3 i j m hij hmi hmj ?_ hi⟩
    · exact (QuantumGroup.CartanDatum.component_eq_of_cartan_ne_zero h).symm
    · exact (QuantumGroup.CartanDatum.component_eq_of_cartan_ne_zero h).symm.trans hc.symm

/-- Root vectors exist for the reduced words of the longest element of the Weyl group. -/
theorem exists_isRootVector (hw : D.IsLongestWord w) : ∃ x, D.IsRootVector w r x := by
  obtain ⟨ζ, hodd, hζ, hx⟩ := (isCartanType h3).exists_lift_E_twist_eq hw r
  obtain ⟨x, hx, e⟩ := hx (D.cocycle ζ) fun i j => by
    rw [cocycle]
    split_ifs
    exacts [Units.ne_zero _, one_ne_zero]
  exact ⟨x, hx, ζ, hodd, hζ, ((isCartanType h3).eq_posRootVector_iff hw r hodd hζ).1 e⟩

end FiniteCartanDatum

variable {D : FiniteCartanDatum θ Γ k} [D.HasOddOrders]
  (h3 : ∀ i j m, D.cartan i j = -2 → m ≠ i → m ≠ j → D.component m = D.component i →
    orderOf (D.χ i (D.g i)) ≠ 3)
  (lam : D.LinkingParameters) {w : List (Fin θ)} (hw : D.IsLongestWord w)

/-- The **root vector** `x_β` of `U(D, λ)` for the root `β = s_(w_0) ⋯ s_(w_(r-1)) (α_(w_r))` at the
position `r` of a reduced word `w` of the longest element of the Weyl group: the element that
corresponds to Lusztig's root vector of a quantum group.  For `β = α_i` it is `x_i`; in general the
source describes it as an iterated braided commutator of the `x_i`.

See more: mpsw-cohomology-finite-dimensional p.7
Convention: normalised so that the linear isomorphism with the positive part of the quantum group carries it to Lusztig's root vector; the source fixes it up to a nonzero scalar; `h3` excludes the order three on the components of type `B_n` and `C_n` with `n ≥ 3` and `F_4`, where the statement, read literally, fails: there no elements of the degrees of the roots make `u(D, λ, μ)` finite-dimensional. -/
def rootVector (r : Fin w.length) : LinkedHopfAlgebra lam :=
  FreeAlgebra.lift k (LinkedHopfAlgebra.x lam) (D.exists_isRootVector r h3 hw).choose

/-- The power `x_β ^ N_β` of a root vector. -/
def rootPower (r : Fin w.length) : LinkedHopfAlgebra lam :=
  rootVector h3 lam hw r ^ D.rootOrder w r

/-- The ordered monomial `∏ (x_β ^ N_β) ^ b_β` in the powers of the root vectors. -/
def powerMonomial (b : Fin w.length → ℕ) : LinkedHopfAlgebra lam :=
  (List.ofFn fun r => rootPower h3 lam hw r ^ b r).prod

/-- The elements `u_β` of the group algebra solve the recursion for the parameters `μ_β`.  Write
`z_β = x_β ^ N_β` and `h_β = g_β ^ N_β`.  If the coproduct of `z_β` is
`z_β ⊗ 1 + h_β ⊗ z_β + ∑ t_bc z^b h^c ⊗ z^c`, where `b` and `c` are not zero and the degrees of
`z^b` and `z^c` have the sum `β`, then `u_β = μ_β (1 - h_β) + ∑ t_bc μ_b u^c`, with
`μ_b = -∏ (-μ_α) ^ b_α`. The degree of `z_α` counts as `α`. -/
def IsRootValue (μ : Fin w.length → k) (u : Fin w.length → MonoidAlgebra k Γ) : Prop :=
  ∀ r, ∃ t : (Fin w.length → ℕ) × (Fin w.length → ℕ) →₀ k,
    (∀ p ∈ t.support, p.1 ≠ 0 ∧ p.2 ≠ 0 ∧
      ∑ s, (p.1 s + p.2 s) • D.wordRoot w s = D.wordRoot w r) ∧
    Coalgebra.comul (R := k) (rootPower h3 lam hw r) =
      rootPower h3 lam hw r ⊗ₜ 1 +
        LinkedHopfAlgebra.group lam (D.powerGroup w r) ⊗ₜ rootPower h3 lam hw r +
        t.sum (fun p c => c • ((powerMonomial h3 lam hw p.1 *
          LinkedHopfAlgebra.group lam (∏ s, D.powerGroup w s ^ p.2 s)) ⊗ₜ
            powerMonomial h3 lam hw p.2)) ∧
    u r = μ r • (1 - MonoidAlgebra.of k Γ (D.powerGroup w r)) +
      t.sum fun p c => (c * -∏ s, (-μ s) ^ p.1 s) • ∏ s, u s ^ p.2 s

end FurtherTheorems.PointedHopf

end
