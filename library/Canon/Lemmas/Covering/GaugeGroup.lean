/-
Gauge transformations of path transports compose.
-/
import Canon.Lemmas.Covering.TransportCochain

/-!
# The composition of gauge transformations of path transports

The gauge transformations of the path transports on a space `X` with values in a group `G` are
the functions from `X` to `G`; they act from the right, the constant function `1` acting
trivially and two transformations in succession acting as their pointwise product.

* `PathTransport.gauge_one`: the constant function `1` leaves every path transport unchanged.
* `PathTransport.gauge_gauge`: the transform by `h` and then by `k` is the transform by `h * k`.
-/

namespace PathTransport

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G] (τ : PathTransport X G)

/-- The gauge transformation by the constant function `1` leaves a path transport unchanged. -/
theorem gauge_one : τ.gauge (fun _ => 1) = τ :=
  ext' fun γ => by
    rw [gauge_toFun]
    group

/-- The gauge transform of a path transport by `h` and then by `k` is its transform by the
pointwise product `h * k`. -/
theorem gauge_gauge (h k : X → G) : (τ.gauge h).gauge k = τ.gauge fun x => h x * k x :=
  ext' fun γ => by
    simp only [gauge_toFun]
    group

end PathTransport
