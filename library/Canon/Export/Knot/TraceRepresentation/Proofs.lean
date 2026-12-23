import Canon.Export.Knot.TraceRepresentation.Statements
import Canon.Bridge.Proofs.Export.Knot.TraceAlgebra

/-!
# Representations with a given trace of degree two: proof
-/

namespace Export

/-- An algebra with a trace of degree two has a two by two representation with that trace.

Route: `Export.exists_algHom_of_cayleyHamilton`, which divides out the ideal of the elements
orthogonal to the whole algebra and reads the matrix off two rows and two columns at an idempotent
of trace one, `Canon.CharacterVariety.IsDegreeTwoTrace.corner_eq_smul` giving that its
corner is the scalars; with double roots only, the representation is half the trace. The
determinant follows from the traces of a matrix and its square. Departure: only the existence of
the constant term of the quadratic identity is used. -/
theorem exists_monoidHom_trace_eq_proved {k : Type*} [Field k] [IsAlgClosed k] [NeZero (2 : k)]
    {A : Type*} [Ring A] [Algebra k A] (t : A →ₗ[k] k) (h1 : t 1 = 2)
    (hcomm : ∀ x y, t (x * y) = t (y * x))
    (hch : ∀ x, x * x - t x • x + ((t x ^ 2 - t (x * x)) / 2) • (1 : A) = 0) :
    ∃ ρ : A →ₐ[k] Matrix (Fin 2) (Fin 2) k, (∀ x, (ρ x).trace = t x) ∧
      ∀ x, x * x = t x • x - 1 → (ρ x).det = 1 :=
  exists_algHom_of_cayleyHamilton t h1 hcomm fun x =>
    ⟨(t x ^ 2 - t (x * x)) / 2, by linear_combination (norm := module) hch x⟩

end Export
