import Canon.Lemmas.Cluster.MutationClass.EllipticE7.Part0
import Canon.Lemmas.Cluster.MutationClass.EllipticE7.Part1

/-!
# The certified class of `E₇^(1,1)`
-/

namespace Cluster.MutationClass.EllipticE7

/-- The representatives of the class of `E₇^(1,1)` are closed under mutation. -/
theorem certified : Certified 9 quivers quivers :=
  (certified0.node certified1)

end Cluster.MutationClass.EllipticE7
