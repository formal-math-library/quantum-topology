/-
The isomorphism between the 2-Kac–Moody algebra of Rouquier and the 2-category of Khovanov and
Lauda.
-/
import Canon.Bicategory.Isomorphism
import Canon.KacMoody.TwoCategory
import Canon.KacMoody.Grading
import Canon.KacMoody.CompletedShift
import Canon.KacMoody.DividedPower.Letter
import Canon.QuantumGroup.CartanDatum
import Canon.QuantumGroup.Sl2Dot
import Mathlib.CategoryTheory.Idempotents.Biproducts
import Mathlib.CategoryTheory.Preadditive.Mat
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# The two definitions of the Kac–Moody 2-category agree

The statement of Brundan's theorem: for parameters `Q i j` and bubble parameters `c lam i` that
are compatible with each other, the 2-Kac–Moody algebra `KacMoody.A` of Rouquier and the
2-category `KacMoody.U` of Khovanov and Lauda are isomorphic as graded `k`-linear 2-categories,
by a strict 2-functor that is the identity on objects and on the generating 1-morphisms and
that matches the dots, the crossings, and the unit and counit of the duality in which `F_i` is
right dual to `E_i`.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Idempotents
  CategoryTheory.Limits

namespace KacMoody

/-- **Brundan's isomorphism theorem.**  Let `k` be a field, `C` a Cartan datum on `I` with
Cartan matrix `a i j` and pairing `i · j`, and let `X` be an abelian group of weights with simple
roots `α i` and simple coroots `h i`, so that `⟨h i, α j⟩ = a i j`.  Let `Q i j` be polynomials in
`u = X 0` and `v = X 1` with `Q i i = 0` and `Q i j (u, v) = Q j i (v, u)`, such that for `i ≠ j`
the polynomial `Q i j` is homogeneous of degree `-2 (i · j)` when `u` has degree `i · i` and `v`
has degree `j · j`, and its coefficient of `u ^ (-a i j)` is the unit `t i j`; put `t i i = 1`.
Let `c lam i` be units with `c (lam + α j) i = t i j * c lam i`.

Then there is an isomorphism of 2-categories `Φ` from the 2-Kac–Moody algebra `A` of Rouquier
to the 2-category `U` of Khovanov and Lauda with the bubble parameters `c`, a strict 2-functor
that is bijective on objects, on 1-morphisms and on 2-morphisms, which is `k`-linear on
2-morphisms and preserves and reflects the degrees of 2-morphisms.  It sends each weight to
itself, the generating 1-morphisms `E_i 1_λ` and `F_i 1_λ` to the generating 1-morphisms of the
same name, and the dots, the crossings, and the units and counits of the duality in which `F_i`
is right dual to `E_i` to the generators of the same name.  Moreover, in `A` each
`F_i 1_{λ + α_i}`, read as a 1-morphism from `λ + α_i` to `λ`, is also left dual to `E_i 1_λ`,
by a unit and a counit that are homogeneous of opposite degrees.
Since `Φ` is bijective and compatible with all the operations, its inverse carries each
defining relation of `U` to an equality that holds in `A`.

Catalogue: qt-thm-newst-083
Convention: the 2-categories are taken without formal direct sums and shifts; a linear isomorphism of these that keeps degrees induces one of the graded additive 2-categories obtained by adjoining them; equality with a generator is heterogeneous equality; the simple roots and coroots pair to the Cartan matrix.
First proved or stated (we believe): Brundan (2016), On the definition of Kac-Moody 2-category. -/
theorem exists_strictPseudofunctor_bijective
    {I : Type u} {X : Type v} [AddCommGroup X] (C : QuantumGroup.CartanDatum I)
    (α : I → X) (h : I → X →+ ℤ) (hα : ∀ i j, h i (α j) = C.cartan i j)
    (k : Type w) [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
    (hQ₀ : ∀ i, Q i i = 0)
    (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
    (hQ : ∀ i j, i ≠ j →
      MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j] (Q i j)
        (-(2 * C.pairing i j)))
    (t : I → I → kˣ)
    (ht : ∀ i j, i ≠ j →
      MvPolynomial.coeff (Finsupp.single (0 : Fin 2) (-C.cartan i j).toNat) (Q i j) = (t i j : k))
    (ht₁ : ∀ i, t i i = 1)
    (c : X → I → kˣ) (hc : ∀ lam i j, c (lam + α j) i = t i j * c lam i) :
    haveI : Fact (IsBubbleCompatible α h Q c) := ⟨isBubbleCompatible_of_scalars hα ht ht₁ hc⟩
    ∃ Φ : StrictPseudofunctor (A k α h Q) (U k α h Q c),
      Φ.IsIsomorphism ∧
      (∀ (a b : A k α h Q) (f g : a ⟶ b) (r : k) (η θ : f ⟶ g),
        Φ.map₂ (r • η + θ) = r • Φ.map₂ η + Φ.map₂ θ) ∧
      (∀ (a b : A k α h Q) (f g : a ⟶ b) (n : ℤ) (η : f ⟶ g),
        η ∈ (A.grading k α h Q C hα hQ₀ hQ).deg f g n ↔
          Φ.map₂ η ∈ (U.grading k α h Q c C hα hQ₀ hQ).deg (Φ.map f) (Φ.map g) n) ∧
      (∀ lam : X, Φ.obj (A.obj k α h Q lam) = U.obj k α h Q c lam) ∧
      (∀ (i : I) (lam : X),
        HEq (Φ.map (A.E k α h Q i lam (lam + α i) rfl)) (U.E k α h Q c i lam (lam + α i) rfl) ∧
        HEq (Φ.map (A.F k α h Q i lam (lam - α i) rfl)) (U.F k α h Q c i lam (lam - α i) rfl) ∧
        HEq (Φ.map₂ (A.dot k α h Q i lam)) (U.dot k α h Q c i lam) ∧
        HEq (Φ.map₂ (A.unit k α h Q i lam)) (U.unit k α h Q c i lam) ∧
        HEq (Φ.map₂ (A.counit k α h Q i lam)) (U.counit k α h Q c i lam)) ∧
      (∀ (i j : I) (lam : X),
        HEq (Φ.map₂ (A.cross k α h Q i j lam)) (U.cross k α h Q c i j lam)) ∧
      ∀ (i : I) (lam : X),
        ∃ (adj : Bicategory.Adjunction
            (A.F k α h Q i (lam + α i) lam (add_sub_cancel_right lam (α i)))
            (A.E k α h Q i lam (lam + α i) rfl)) (n : ℤ),
          adj.unit ∈ (A.grading k α h Q C hα hQ₀ hQ).deg _ _ n ∧
          adj.counit ∈ (A.grading k α h Q C hα hQ₀ hQ).deg _ _ (-n) := sorry

open QuantumGroup in
/-- **Lauda, Corollary 9.12.**  Let `k` be a field and let `U` be the 2-category of Khovanov and
Lauda for `sl₂` over `k`: one vertex, weights `ℤ` with simple root `2` and simple coroot the
identity, all bubble parameters `1`, and the grading for the Cartan matrix `(2)` with symmetrizer
`1`; its idempotent completion `U̇` has, from the weight `n` to the weight `m`, the idempotent
completion of the additive closure of the category of shifted 1-morphisms, with the grading shifts
`P ↦ P{s}` (`U.completedShift`) applied to the divided powers (`U.dividedPower`).
There is a map `f` from Lusztig's canonical basis `Ḃ` of `U̇(sl₂)` to the 1-morphisms of `U̇`,
without shift, such that: for `n ≤ b - a` the element `E^(a) F^(b) 1_n` goes to the 1-morphism
`E^(a) F^(b) 1_n` from `n` to `n + 2a - 2b`; for `n > b - a` the element `F^(b) E^(a) 1_n` goes to
the 1-morphism `F^(b) E^(a) 1_n`; for `n = b - a` these two 1-morphisms are isomorphic; the
1-morphisms `f x` are indecomposable; and every indecomposable 1-morphism of `U̇` is isomorphic
to `(f x){s}` for exactly one element `x` of `Ḃ` (and some shift `s`). So `f` is a bijection from
`Ḃ` onto representatives, without shift, of the indecomposable 1-morphisms up to isomorphism and
grading shift.

Catalogue: qt-cor-categorification-of-lusztig-s-canonical-basis
First proved or stated (we believe): Lauda (2010), A categorification of quantum sl(2). -/
theorem exists_canonicalBasis_indecomposable (k : Type w) [Field k] :
    let C : CartanDatum (Fin 1) := ⟨fun _ _ => 2, fun _ => 1, fun _ => rfl,
      fun i j hij => absurd (Subsingleton.elim i j) hij, fun _ => Nat.one_pos, fun _ _ => rfl⟩
    haveI hα : ∀ i j : Fin 1,
        (fun _ : Fin 1 => AddMonoidHom.id ℤ) i ((fun _ : Fin 1 => (2 : ℤ)) j) = C.cartan i j :=
      fun _ _ => rfl
    haveI hQ0 : ∀ i : Fin 1, (fun _ _ : Fin 1 => (0 : MvPolynomial (Fin 2) k)) i i = 0 :=
      fun _ => rfl
    haveI hQ : ∀ i j : Fin 1, i ≠ j →
        MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
          ((fun _ _ : Fin 1 => (0 : MvPolynomial (Fin 2) k)) i j) (-(2 * C.pairing i j)) :=
      fun i j hij => absurd (Subsingleton.elim i j) hij
    letI := U.grading k (fun _ : Fin 1 => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0)
      (fun _ _ => 1) C hα hQ0 hQ
    haveI := fun (n m : ℤ) => hasBinaryBiproducts_of_finite_biproducts
      (Karoubi (Mat_ ((Shifted.mk (U.obj k (fun _ : Fin 1 => (2 : ℤ))
        (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0) (fun _ _ => 1) n) :
          Shifted (U k (fun _ : Fin 1 => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0)
            (fun _ _ => 1))) ⟶ Shifted.mk (U.obj k (fun _ : Fin 1 => (2 : ℤ))
              (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0) (fun _ _ => 1) m))))
    haveI hEF : ∀ (a b : ℕ) (n : ℤ),
        n + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ)) [(1, 0, a), (-1, 0, b)] = n + 2 * a - 2 * b :=
      fun a b n => by simp [Udot.wtDiv]; ring
    haveI hFE : ∀ (a b : ℕ) (n : ℤ),
        n + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ)) [(-1, 0, b), (1, 0, a)] = n + 2 * a - 2 * b :=
      fun a b n => by simp [Udot.wtDiv]; ring
    ∃ f : Sl2Dot.canonicalBasis → Σ n m : ℤ,
        Karoubi (Mat_ ((Shifted.mk (U.obj k (fun _ : Fin 1 => (2 : ℤ))
          (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0) (fun _ _ => 1) n) :
            Shifted (U k (fun _ : Fin 1 => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0)
              (fun _ _ => 1))) ⟶ Shifted.mk (U.obj k (fun _ : Fin 1 => (2 : ℤ))
                (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0) (fun _ _ => 1) m))),
      (∀ (x : Sl2Dot.canonicalBasis) (a b : ℕ) (n : ℤ), n ≤ (b : ℤ) - a →
          (x : Sl2Dot.integralForm) = Sl2Dot.divEF a b n →
        f x = ⟨n, n + 2 * a - 2 * b,
          U.dividedPower k (fun _ : Fin 1 => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0)
            (fun _ _ => 1) C hα hQ0 hQ [(1, 0, a), (-1, 0, b)] n (n + 2 * a - 2 * b)
            (hEF a b n)⟩) ∧
      (∀ (x : Sl2Dot.canonicalBasis) (a b : ℕ) (n : ℤ), (b : ℤ) - a < n →
          (x : Sl2Dot.integralForm) = Sl2Dot.divFE a b n →
        f x = ⟨n, n + 2 * a - 2 * b,
          U.dividedPower k (fun _ : Fin 1 => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0)
            (fun _ _ => 1) C hα hQ0 hQ [(-1, 0, b), (1, 0, a)] n (n + 2 * a - 2 * b)
            (hFE a b n)⟩) ∧
      (∀ a b : ℕ,
        Nonempty
          (U.dividedPower k (fun _ : Fin 1 => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
              (fun _ _ => 0) (fun _ _ => 1) C hα hQ0 hQ [(1, 0, a), (-1, 0, b)] ((b : ℤ) - a)
              ((b : ℤ) - a + 2 * a - 2 * b) (hEF a b ((b : ℤ) - a)) ≅
            U.dividedPower k (fun _ : Fin 1 => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ)
              (fun _ _ => 0) (fun _ _ => 1) C hα hQ0 hQ [(-1, 0, b), (1, 0, a)] ((b : ℤ) - a)
              ((b : ℤ) - a + 2 * a - 2 * b) (hFE a b ((b : ℤ) - a)))) ∧
      (∀ x : Sl2Dot.canonicalBasis, Indecomposable (f x).2.2) ∧
      ∀ (n m : ℤ) (P : Karoubi (Mat_ ((Shifted.mk (U.obj k (fun _ : Fin 1 => (2 : ℤ))
          (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0) (fun _ _ => 1) n) :
            Shifted (U k (fun _ : Fin 1 => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0)
              (fun _ _ => 1))) ⟶ Shifted.mk (U.obj k (fun _ : Fin 1 => (2 : ℤ))
                (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0) (fun _ _ => 1) m)))),
        Indecomposable P → ∃! x : Sl2Dot.canonicalBasis, ∃ (s : ℤ) (R : _),
          f x = ⟨n, m, R⟩ ∧ Nonempty (P ≅ (U.completedShift k (fun _ : Fin 1 => (2 : ℤ))
            (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0) (fun _ _ => 1) C hα hQ0 hQ n m s).obj R) := sorry

end KacMoody
