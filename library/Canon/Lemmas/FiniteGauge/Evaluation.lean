/-
The characteristic class of a principal bundle evaluated on the fundamental class of a
triangulation.
-/
import Canon.FiniteGauge.CharClass
import Canon.Lemmas.FiniteGauge.CharClass
import Canon.Lemmas.FiniteGauge.Colouring
import Canon.Lemmas.FiniteGauge.ColouringExistence
import Canon.Lemmas.GroupCohomology.Cocycle
import Canon.Triangulation.FundamentalClass
import Canon.AlgebraicTopology.SingularCohomology.Kronecker
import Canon.Lemmas.SingularCohomology.Kronecker
import Canon.Lemmas.Triangulation.KroneckerFundamentalClass

/-!
# Evaluating the characteristic class on the fundamental class of a triangulation

* `FiniteGauge.PrincipalBundleB.toMul_kronecker_charClass_fundamentalClass`: for a principal
  bundle over a triangulated space and a group cocycle `ω` of degree `n`, the characteristic
  class pairs with the fundamental class to the product over the `n`-simplices of `ω` at the
  colours of the edges `01`, `12`, …, `(n-1)n`, raised to the signs, for the flat colouring of
  any choice of points over the vertices; `…₃` is the case of a function of three arguments.
* `FiniteGauge.finite_isoClass_of_triangulation`,
  `FiniteGauge.PrincipalBundleB.finite_aut_of_triangulation`: over a triangulated space a finite
  group has finitely many classes of bundles, each with finitely many automorphisms.
* `FiniteGauge.dijkgraafWitten_eq_finsum_isoClass`: the Dijkgraaf–Witten state sum is the sum
  over the classes of bundles of the characteristic class evaluated on the fundamental class,
  divided by the number of automorphisms.
-/

universe u v w

open CategoryTheory Simplicial Opposite MulOpposite AlgebraicTopology

namespace FiniteGauge

namespace PrincipalBundleB

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X] {A : Type w} [CommGroup A]

/-- The evaluation of the characteristic class of a principal bundle over a triangulated space
on the fundamental class of an orientation of the triangulation, in every degree `n`: the
product over the `n`-simplices of the values of the cocycle at the colours of the edges `01`,
`12`, …, `(n-1)n`, raised to the signs of the simplices, for the flat colouring given by any
choice of points over the vertices. -/
theorem toMul_kronecker_charClass_fundamentalClass (T : TriangulationB X) {n : ℕ}
    (o : T.Orientation n) (P : PrincipalBundleB Γ X) {ω : (Fin n → Γ) → A}
    (hω : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut A) ω)
    (t : ∀ i, P.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)}) :
    Additive.toMul (singularCohomologyB.kronecker ℤ X (Additive A) n (P.charClass ω)
        (T.fundamentalClass o)) =
      ∏ s : T.Simplex n,
        ω (fun i => P.colouring T t (s.edge i.castSucc i.succ Fin.castSucc_lt_succ)) ^
          ((o.sign s : ℤˣ) : ℤ) := by
  obtain ⟨S, -, hval⟩ := P.exists_section_edgeValue_eq_colouring T t
  rw [P.charClass_eq_mk hω S, TriangulationB.kronecker_mk_fundamentalClass, toMul_sum]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [toMul_zsmul]
  simp only [← hval s _ _ Fin.castSucc_lt_succ]
  rfl

/-- The evaluation of the characteristic class of a principal bundle over a triangulated space
on the fundamental class of an orientation of dimension three, for a group `3`-cocycle given as
a function of three arguments: the product over the tetrahedra of the values of the cocycle at
the colours of the edges `01`, `12`, `23`, raised to the signs of the tetrahedra. -/
theorem toMul_kronecker_charClass_fundamentalClass₃ (T : TriangulationB X) (o : T.Orientation 3)
    (P : PrincipalBundleB Γ X) {ω : Γ → Γ → Γ → A} (hω : groupCohomology.IsMulCocycle₃B ω)
    (t : ∀ i, P.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)}) :
    Additive.toMul (singularCohomologyB.kronecker ℤ X (Additive A) 3
        (P.charClass fun g : Fin 3 → Γ => ω (g 0) (g 1) (g 2)) (T.fundamentalClass o)) =
      ∏ s : T.Simplex 3,
        ω (P.colouring T t (s.edge 0 1 (by decide))) (P.colouring T t (s.edge 1 2 (by decide)))
          (P.colouring T t (s.edge 2 3 (by decide))) ^ ((o.sign s : ℤˣ) : ℤ) :=
  P.toMul_kronecker_charClass_fundamentalClass T o hω.isMulCocycleOf t

end PrincipalBundleB

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X]

/-- Over a triangulated space there are finitely many isomorphism classes of principal bundles
with a given finite group. -/
theorem finite_isoClass_of_triangulation [Finite Γ] (T : TriangulationB X) :
    Finite (Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X))) :=
  finite_isoClass_of_framed (fun i => T.toHomeomorph (T.complex.vertex i))
    (fun P t => P.colouring T t) (PrincipalBundleB.exists_colouring_eq T)
    fun P Q t t' h => P.exists_hom_of_colouring_eq T Q t t' h

/-- A principal bundle with finite group over a triangulated space has finitely many
automorphisms. -/
theorem PrincipalBundleB.finite_aut_of_triangulation [Finite Γ] (T : TriangulationB X)
    (P : PrincipalBundleB Γ X) : Finite (Aut P) :=
  P.finite_aut_of_joined (fun i => T.toHomeomorph (T.complex.vertex i)) T.exists_joined_vertex

/-- The Dijkgraaf–Witten state sum of an oriented triangulation is the sum, over the
isomorphism classes of principal bundles, of the characteristic class of the bundle evaluated
on the fundamental class and divided by the number of automorphisms.  The summand is any
function `Z` on classes with these values. -/
theorem dijkgraafWitten_eq_finsum_isoClass [Finite Γ] (T : TriangulationB X)
    (o : T.Orientation 3) {ω : Γ → Γ → Γ → Circle} (hω : groupCohomology.IsMulCocycle₃B ω)
    (Z : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X)) → ℂ)
    (hZ : ∀ P : PrincipalBundleB Γ X, Z (Quotient.mk (isIsomorphicSetoid _) P) =
      ((Additive.toMul (singularCohomologyB.kronecker ℤ X (Additive Circle) 3
        (P.charClass fun g : Fin 3 → Γ => ω (g 0) (g 1) (g 2)) (T.fundamentalClass o)) :
          Circle) : ℂ) / (Nat.card (Aut P) : ℂ)) :
    T.dijkgraafWitten o ω = ∑ᶠ q, Z q := by
  rw [finsum_isoClass_eq_finsum_framed_div (fun i => T.toHomeomorph (T.complex.vertex i))
    T.exists_joined_vertex ℂ (fun P t => P.colouring T t)
    (fun f t t' h => PrincipalBundleB.colouring_eq_of_hom T f t t' h)
    (PrincipalBundleB.exists_colouring_eq T)
    (fun P Q t t' h => P.exists_hom_of_colouring_eq T Q t t' h) Z
    (fun g : T.FlatColouring Γ => ((∏ᶠ s : T.Simplex 3,
      ω (g (s.edge 0 1 (by decide))) (g (s.edge 1 2 (by decide))) (g (s.edge 2 3 (by decide))) ^
        ((o.sign s : ℤˣ) : ℤ) : Circle) : ℂ))
    (fun P t => by
      rw [hZ P, P.toMul_kronecker_charClass_fundamentalClass₃ T o hω t,
        finprod_eq_prod_of_fintype])]
  rw [TriangulationB.dijkgraafWitten, Nat.card_fin, inv_pow, div_eq_inv_mul]


end FiniteGauge
