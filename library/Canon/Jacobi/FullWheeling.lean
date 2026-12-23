import Canon.Jacobi.CompletedDiffOp
import Canon.Jacobi.FullSymmetrization
import Canon.Jacobi.FullWheels
import Canon.Lemmas.Jacobi.FullSymmetrization
import Canon.Lemmas.Jacobi.FullWheels

/-!
# The Wheeling map of Bar-Natan, Le and Thurston

The wheels element `Ω` is a strutless element of the completed algebra `B` of all open Jacobi
diagrams, so it acts on `B` as a diagrammatic differential operator `∂_Ω`. The symmetrization map
`χ` attaches the legs of an open diagram to an oriented interval in all orders and takes the
average; closing the interval gives a diagram on the oriented circle. The Wheeling map is
`Υ = χ ∘ ∂_Ω`, from `B` to the completed space `A` of Jacobi diagrams on the circle. Components
of open diagrams without legs are kept: they arise when `∂_Ω` glues all the legs of a diagram.

## Main definitions

* `Jacobi.FullOpenSpace.completedSymmetrization k closed`: the symmetrization map `χ` on the
  completed algebra, term by term.
* `Jacobi.FullOpenSpace.wheeling k`: the Wheeling map `Υ = χ ∘ ∂_Ω`.
-/

noncomputable section

namespace Jacobi

namespace FullOpenSpace

open GradedCompletion

variable (k : Type*) [Field k] [CharZero k]

/-- The symmetrization map `χ` on the completed algebra of open diagrams, with values in the
completed space of chord diagrams on one skeleton component: it is applied to the term of each
degree, and it keeps the degree. -/
def completedSymmetrization (closed : Unit → Bool) :
    Completed k →ₗ[k] SupportSpace.Completed k closed :=
  LinearMap.codRestrict _
    (LinearMap.pi fun d => symmetrization k closed ∘ₗ component (degreePart k) d)
    fun x d => symmetrization_mem_degreePart (component_mem d x)

/-- The **Wheeling map** `Υ = χ ∘ ∂_Ω : B → A` of Bar-Natan, Le and Thurston, over a field `k` of
characteristic zero. Here `B` is the completed algebra of all open Jacobi diagrams
(`Jacobi.FullOpenSpace.Completed`) and `A` is the completed space of Jacobi diagrams on an
oriented circle (`Jacobi.SupportSpace.Completed` for one closed component). The wheels element
`Ω` (`Jacobi.FullOpenSpace.wheels`) is strutless, and `∂_Ω` is its diagrammatic differential
operator (`Jacobi.FullOpenSpace.completedDiffOp`): a term of `Ω` is glued to a diagram `D` by
joining each of its legs to a distinct leg of `D`, in all possible ways. The symmetrization map
`χ` (`Jacobi.FullOpenSpace.symmetrization`, applied to the term of each degree) then sends a
diagram to the average, over all orders of its legs, of the diagrams in which the legs are
attached in that order to the oriented interval; the interval is closed up to the circle.

See more: bar-natan-le-thurston-wheels p.5
See more: bar-natan-le-thurston-wheels p.4
Convention: the legs are attached to the circle cut at a point, which is the source's identification of `A` with the space of the interval. Components without legs are kept, beside the circle: they arise when all legs of a diagram are glued. Degree completions are sequences of homogeneous terms. -/
def wheeling : Completed k →ₗ[k] SupportSpace.Completed k (fun _ : Unit => true) :=
  completedSymmetrization k (fun _ : Unit => true) ∘ₗ
    completedDiffOp k ⟨wheels k, wheels_mem_strutlessSeries k⟩

end FullOpenSpace

end Jacobi

end
