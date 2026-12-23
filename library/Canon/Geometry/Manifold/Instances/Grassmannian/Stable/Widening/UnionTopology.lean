import Canon.Geometry.Manifold.Instances.Grassmannian.Stable
import Canon.Geometry.Manifold.Instances.Grassmannian.StableTopology.DirectLimit

namespace BO

/-- The topology of the union: a subset `U` of `BO n = G_n(ℝ^∞)` is open if and only if, for
every `k`, its trace `Grassmannian.toBO ⁻¹' U` on the finite Grassmannian `G_n(ℝᵏ)` is open. So
the topology on `BO n` is the union (weak, direct limit) topology used by Hatcher.
Original citation: Hatcher, Vector Bundles and K-Theory.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, §4.5; Sutherland, 18.785
Number theory I, Lecture 25.
Catalogue: ht-def-infinite-grassmannian. -/
theorem isOpen_iff_toBO {n : ℕ} (U : Set (BO n)) :
    IsOpen U ↔ ∀ k, IsOpen (Grassmannian.toBO (n := n) (k := k) ⁻¹' U) :=
  (Grassmannian.isSeqColimit_toBO n).isOpen_iff U

end BO
