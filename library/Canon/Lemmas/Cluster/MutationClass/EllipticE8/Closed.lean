import Canon.Lemmas.Cluster.MutationClass.EllipticE8.Part0
import Canon.Lemmas.Cluster.MutationClass.EllipticE8.Part1
import Canon.Lemmas.Cluster.MutationClass.EllipticE8.Part2
import Canon.Lemmas.Cluster.MutationClass.EllipticE8.Part3
import Canon.Lemmas.Cluster.MutationClass.EllipticE8.Part4
import Canon.Lemmas.Cluster.MutationClass.EllipticE8.Part5
import Canon.Lemmas.Cluster.MutationClass.EllipticE8.Part6
import Canon.Lemmas.Cluster.MutationClass.EllipticE8.Part7

/-!
# The certified class of `E₈^(1,1)`
-/

namespace Cluster.MutationClass.EllipticE8

/-- The representatives of the class of `E₈^(1,1)` are closed under mutation. -/
theorem certified : Certified 10 quivers quivers :=
  (((certified0.node certified1).node (certified2.node certified3)).node ((certified4.node certified5).node (certified6.node certified7)))

end Cluster.MutationClass.EllipticE8
