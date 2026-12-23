/-
The planar algebra BMW is the tower of Birman–Murakami–Wenzl algebras: the parts put together.
-/
import Canon.Lemmas.BMWPlanar.Assembly
import Canon.Lemmas.BMWPlanar.Family
import Canon.Lemmas.BMWPlanar.Descent
import Canon.Lemmas.BMWPlanar.ClosedForm
import Canon.Lemmas.BMWPlanar.ClosedRelations
import Canon.Lemmas.LinkPoly.KauffmanAddLoop

/-!
# The planar algebra BMW is the tower of Birman–Murakami–Wenzl algebras

The four parts of the proof of Example 2.4 of Jones's Planar algebras I are put together over
the complex numbers (`PlanarAlgebraB.BMW.presented_bijective_bmwAlgebra_of_parts`):

* surjective algebra maps from the Birman–Murakami–Wenzl algebras to the algebras of the planar
  algebra (`PlanarAlgebraB.BMW.exists_algHom_surjective`);
* algebra maps back, found over the ring of Laurent polynomials in the two parameters and
  brought to all complex parameters (`PlanarAlgebraB.BMW.exists_algHom_presented_of_generic`);
* Kauffman's invariant of regular isotopy (`Skein.KauffmanSphere.isKauffmanLambda_value`);
* the linear forms on closed networks and on tangles with one string that it gives
  (`PlanarAlgebraB.BMW.exists_closedForms`), which compute the partition function.

The result is a lemma, so that the tests of the relations of BMW can use it: with the value of
a closed string added, the relations (i) to (v) present algebras of dimension
`1 · 3 · 5 ⋯ (2 n - 1)`, with a one-dimensional space of closed networks.
-/

namespace PlanarAlgebraB

namespace BMW

/-- **The planar algebra BMW is the tower of Birman–Murakami–Wenzl algebras.**  For non-zero
complex numbers `a` and `x`, the algebras of the planar algebra with labels `R`, `Q`, the
relations (i) to (v) of BMW and the value `(a + a⁻¹) / x - 1` of a closed string are the
Birman–Murakami–Wenzl algebras, by the one homomorphism that takes the placed boxes to the
generators and their inverses; they have dimension at most `1 · 3 · 5 ⋯ (2 n - 1)`; the quotient
maps present a planar algebra when `a + a⁻¹ ≠ x`, with one-dimensional spaces of closed
networks; and the partition function of a non-empty closed network is the value of a closed
string times Kauffman's invariant of regular isotopy of its link diagram. -/
theorem presented_insert_loop_bijective_bmwAlgebra (a x : ℂˣ)
    (S : Set (Σ j : ℕ, MonoidAlgebra ℂ (TangleB Label false j j)))
    (hS : S = insert ⟨0, MonoidAlgebra.of ℂ _ (TangleB.closeRight (1 : TangleB Label false 1 1)) -
      algebraMap ℂ _ (((a : ℂ) + ((a⁻¹ : ℂˣ) : ℂ)) / x - 1)⟩ (relations a x)) :
    (∀ n : ℕ,
      (∃! φ : Presented ℂ S n →ₐ[ℂ] BMWAlgebraB ℂ a x n, ∀ i : Fin (n - 1),
        φ (Presented.mk ℂ S n (MonoidAlgebra.of ℂ _ (place Label.R n i))) =
            (if (i : ℕ) % 2 = 0 then BMWAlgebraB.g a x i else (BMWAlgebraB.g a x i)⁻¹ :
              (BMWAlgebraB ℂ a x n)ˣ) ∧
          φ (Presented.mk ℂ S n (MonoidAlgebra.of ℂ _ (place Label.Q n i))) =
            (if (i : ℕ) % 2 = 0 then (BMWAlgebraB.g a x i)⁻¹ else BMWAlgebraB.g a x i :
              (BMWAlgebraB ℂ a x n)ˣ)) ∧
      (∀ φ : Presented ℂ S n →ₐ[ℂ] BMWAlgebraB ℂ a x n, (∀ i : Fin (n - 1),
        φ (Presented.mk ℂ S n (MonoidAlgebra.of ℂ _ (place Label.R n i))) =
            (if (i : ℕ) % 2 = 0 then BMWAlgebraB.g a x i else (BMWAlgebraB.g a x i)⁻¹ :
              (BMWAlgebraB ℂ a x n)ˣ) ∧
          φ (Presented.mk ℂ S n (MonoidAlgebra.of ℂ _ (place Label.Q n i))) =
            (if (i : ℕ) % 2 = 0 then (BMWAlgebraB.g a x i)⁻¹ else BMWAlgebraB.g a x i :
              (BMWAlgebraB ℂ a x n)ˣ)) → Function.Bijective φ) ∧
      Module.Finite ℂ (Presented ℂ S n) ∧
      Module.finrank ℂ (Presented ℂ S n) ≤ Nat.doubleFactorial (2 * n - 1)) ∧
    ∃ Φ : Presentation ℂ Label (fun k => Presented ℂ S k) (Presented.incl ℂ S),
      (∀ k : ℕ, Φ.toFun k = Presented.mk ℂ S k) ∧
      ((a : ℂ) + ((a⁻¹ : ℂˣ) : ℂ) ≠ x → Φ.IsPlanar) ∧
      Module.finrank ℂ (Presented ℂ S 0) = 1 ∧
      Module.finrank ℂ (Φ.straight 1 1) = 1 ∧
      ∃ Λ : Diagram.PD → ℂ, LinkPoly.IsKauffmanLambda a (x : ℂ) Λ ∧
        ∀ (s : Bool) (T : TangleB Label s 0 0), T ≠ 1 → ∀ D ∈ linkDiagrams T,
          Φ.partitionFunction s (MonoidAlgebra.of ℂ _ T) =
            (((a : ℂ) + ((a⁻¹ : ℂˣ) : ℂ)) / x - 1) * Λ D := by
  have hδ : (x : ℂ) * (BMWAlgebraB.delta a x + 1) = (a : ℂ) + ((a⁻¹ : ℂˣ) : ℂ) := by
    unfold BMWAlgebraB.delta
    rw [sub_add_cancel, mul_comm, mul_assoc, Units.inv_mul, mul_one]
  obtain ⟨hZ, hZ'⟩ := exists_closedForms (a := a) (x := x)
    (LinkPoly.KauffmanDescent.value (-1) a (x : ℂ) (BMWAlgebraB.delta a x)) (value_step a x)
    (value_diagramOfWord_relation a x) (value_loop a x) (value_circle a x) (value_around a x)
  refine presented_bijective_bmwAlgebra_of_parts a x
    (fun n => (exists_algHom_surjective a x n).imp fun ψ h => ⟨h.1, fun i => (h.2 i).1⟩)
    (fun n => ?_) (LinkPoly.KauffmanDescent.value (-1) a (x : ℂ) (BMWAlgebraB.delta a x))
    (Skein.KauffmanSphere.isKauffmanLambda_value a (x : ℂ) _ hδ) hZ hZ' S hS
  obtain ⟨ψ, hsurj, hψ⟩ := exists_algHom_surjective BMWAlgebraB.genericA BMWAlgebraB.genericX n
  obtain ⟨⟨Z, hZg⟩, -⟩ := exists_closedForms (a := BMWAlgebraB.genericA)
    (x := BMWAlgebraB.genericX)
    (LinkPoly.KauffmanDescent.value (-1) BMWAlgebraB.genericA
      (BMWAlgebraB.genericX : BMWAlgebraB.GenericRing)
      (BMWAlgebraB.delta BMWAlgebraB.genericA BMWAlgebraB.genericX))
    (value_step _ _) (value_diagramOfWord_relation _ _) (value_loop _ _) (value_circle _ _)
    (value_around _ _)
  refine exists_algHom_presented_of_generic ψ hsurj hψ Z ?_ a x
  have h1 := hZg [] (valid_nil 0)
  rwa [mk_of_ofWord_nil, if_pos rfl] at h1

/-- With the value of a closed string added to the relations (i) to (v) of BMW, the algebra on
`n` strings of the planar algebra is isomorphic to the Birman–Murakami–Wenzl algebra on `n`
strands, by an isomorphism of algebras that takes the placed boxes to the generators and their
inverses. -/
theorem exists_algEquiv_presented_insert_loop (a x : ℂˣ)
    (S : Set (Σ j : ℕ, MonoidAlgebra ℂ (TangleB Label false j j)))
    (hS : S = insert ⟨0, MonoidAlgebra.of ℂ _ (TangleB.closeRight (1 : TangleB Label false 1 1)) -
      algebraMap ℂ _ (((a : ℂ) + ((a⁻¹ : ℂˣ) : ℂ)) / x - 1)⟩ (relations a x)) (n : ℕ) :
    ∃ e : Presented ℂ S n ≃ₐ[ℂ] BMWAlgebraB ℂ a x n, ∀ i : Fin (n - 1),
      e (Presented.mk ℂ S n (MonoidAlgebra.of ℂ _ (place Label.R n i))) =
          (if (i : ℕ) % 2 = 0 then BMWAlgebraB.g a x i else (BMWAlgebraB.g a x i)⁻¹ :
            (BMWAlgebraB ℂ a x n)ˣ) ∧
        e (Presented.mk ℂ S n (MonoidAlgebra.of ℂ _ (place Label.Q n i))) =
          (if (i : ℕ) % 2 = 0 then (BMWAlgebraB.g a x i)⁻¹ else BMWAlgebraB.g a x i :
            (BMWAlgebraB ℂ a x n)ˣ) := by
  obtain ⟨⟨φ, hφ, -⟩, hb, -, -⟩ := (presented_insert_loop_bijective_bmwAlgebra a x S hS).1 n
  exact ⟨AlgEquiv.ofBijective φ (hb φ hφ), hφ⟩

/-- With the value of a closed string added to the relations (i) to (v) of BMW, the algebra on
`n` strings of the planar algebra has dimension exactly `1 · 3 · 5 ⋯ (2 n - 1)`: the bound of
the source is attained. -/
theorem finrank_presented_insert_loop (a x : ℂˣ)
    (S : Set (Σ j : ℕ, MonoidAlgebra ℂ (TangleB Label false j j)))
    (hS : S = insert ⟨0, MonoidAlgebra.of ℂ _ (TangleB.closeRight (1 : TangleB Label false 1 1)) -
      algebraMap ℂ _ (((a : ℂ) + ((a⁻¹ : ℂˣ) : ℂ)) / x - 1)⟩ (relations a x)) (n : ℕ) :
    Module.finrank ℂ (Presented ℂ S n) = Nat.doubleFactorial (2 * n - 1) := by
  obtain ⟨e, -⟩ := exists_algEquiv_presented_insert_loop a x S hS n
  rw [← BMWAlgebraB.finrank_eq a x n]
  exact e.toLinearEquiv.finrank_eq

/-- With the value of a closed string added to the relations (i) to (v) of BMW, the closed
networks form a space of dimension one. -/
theorem finrank_presented_insert_loop_zero (a x : ℂˣ)
    (S : Set (Σ j : ℕ, MonoidAlgebra ℂ (TangleB Label false j j)))
    (hS : S = insert ⟨0, MonoidAlgebra.of ℂ _ (TangleB.closeRight (1 : TangleB Label false 1 1)) -
      algebraMap ℂ _ (((a : ℂ) + ((a⁻¹ : ℂˣ) : ℂ)) / x - 1)⟩ (relations a x)) :
    Module.finrank ℂ (Presented ℂ S 0) = 1 :=
  finrank_presented_insert_loop a x S hS 0

/-- With the value of a closed string added to the relations (i) to (v) of BMW, no algebra of
the planar algebra is zero: the relations do not collapse it. -/
theorem nontrivial_presented_insert_loop (a x : ℂˣ)
    (S : Set (Σ j : ℕ, MonoidAlgebra ℂ (TangleB Label false j j)))
    (hS : S = insert ⟨0, MonoidAlgebra.of ℂ _ (TangleB.closeRight (1 : TangleB Label false 1 1)) -
      algebraMap ℂ _ (((a : ℂ) + ((a⁻¹ : ℂˣ) : ℂ)) / x - 1)⟩ (relations a x)) (n : ℕ) :
    Nontrivial (Presented ℂ S n) := by
  refine Module.nontrivial_of_finrank_pos (R := ℂ) ?_
  rw [finrank_presented_insert_loop a x S hS n]
  exact Nat.doubleFactorial_pos _

/-- With the value of a closed string added to the relations (i) to (v) of BMW, every closed
network is a multiple of the empty network. -/
theorem exists_algebraMap_eq_presented_insert_loop_zero (a x : ℂˣ)
    (S : Set (Σ j : ℕ, MonoidAlgebra ℂ (TangleB Label false j j)))
    (hS : S = insert ⟨0, MonoidAlgebra.of ℂ _ (TangleB.closeRight (1 : TangleB Label false 1 1)) -
      algebraMap ℂ _ (((a : ℂ) + ((a⁻¹ : ℂˣ) : ℂ)) / x - 1)⟩ (relations a x))
    (X : Presented ℂ S 0) : ∃ c : ℂ, algebraMap ℂ (Presented ℂ S 0) c = X := by
  obtain ⟨e, -⟩ := exists_algEquiv_presented_insert_loop a x S hS 0
  obtain ⟨c, hc⟩ := BMWAlgebraB.exists_algebraMap_eq_of_le_one a x (Nat.zero_le 1) (e X)
  exact ⟨c, e.injective (by rw [AlgEquiv.commutes, hc])⟩

end BMW

end PlanarAlgebraB
