import Canon.Lemmas.AlgebraicTopology.CochainCup
import Canon.Lemmas.ComplementaryLemmas.LinearSphere.UniversalCocycle
import Canon.Lemmas.ComplementaryLemmas.LinearSphereRing
import Canon.Lemmas.ComplementaryLemmas.MultiCocycle.Product
import Canon.Lemmas.StableMappingClass.GroupCompletion.WeakEquivalence

/-!
# The universal cocycles are multiplicative

The product of linear combinations of points of two spheres pulls the universal cocycle back to the
cup product of the universal cocycles, up to a coboundary.

## Main results

* `ComplementaryLemmas.LinearSphere.isCoboundary_universal_product`
-/

open AlgebraicTopology CategoryTheory HigherCat MonoidalCategory CartesianMonoidalCategory Opposite
  Simplicial

noncomputable section

namespace ComplementaryLemmas.LinearSphere

open MultiCocycle

variable {R : Type} [CommRing R] {n m k N : ℕ}

/-- The linear combination of a product of multicocycles is the product of the linear
combinations. -/
theorem product_point (h : n + m = k) (c : MultiCocycle R (Fin (N + 1)) n)
    (d : MultiCocycle R (Fin (N + 1)) m) (t : stdSimplex ℝ (Fin (N + 1))) :
    LinearSphereRing.product h (point c t) (point d t) = point (mul h c d) t := by
  ext x
  rw [coeff_point]
  exact congrArg₂ (· * ·) (coeff_point c t _) (coeff_point d t _)

/-- The product of singular simplices in the spaces of linear combinations. -/
def productMap (h : n + m = k) :
    TopCat.toSSet.obj (TopCat.of (LinearSphere R n)) ⊗
      TopCat.toSSet.obj (TopCat.of (LinearSphere R m)) ⟶
        TopCat.toSSet.obj (TopCat.of (LinearSphere R k)) where
  app j := ↾fun p => (TopCat.toSSetObjEquiv _ j).symm ⟨fun t => LinearSphereRing.product h
    (TopCat.toSSetObjEquiv _ j p.1 t) (TopCat.toSSetObjEquiv _ j p.2 t),
      LinearSphereRing.continuous_product h (map_continuous _) (map_continuous _)⟩

/-- The coboundary of the cup product of a cochain and a cocycle. -/
theorem coboundary_cochainCupAux (h : n + m = k) {S : SSet.{0}} (φ : S _⦋n⦌ → R) {ψ : S _⦋m⦌ → R}
    (hψ : SSet.coboundary ψ = 0) : SSet.coboundary (cochainCupAux (LinearMap.mul R R) n m k φ ψ) =
      cochainCupAux (LinearMap.mul R R) (n + 1) m (k + 1) (SSet.coboundary φ) ψ := by
  subst h
  funext s
  refine (cochainCupAux_leibniz (LinearMap.mul R R) n m φ ψ s).trans ?_
  change _ + (-1 : ℤ) ^ n • cochainCupAux (LinearMap.mul R R) n (m + 1) (n + m + 1) φ
    (SSet.coboundary ψ) s = _
  rw [hψ, map_zero, Pi.zero_apply, smul_zero, add_zero]
  rfl

/-- The product pulls the universal cocycle back to the cup product of the universal cocycles, up to
a coboundary. -/
theorem isCoboundary_universal_product (h : n + m = k) : StableMappingClass.IsCoboundary
    (SSet.pullCochain (productMap (R := R) h) (universal R k) -
      cochainCupAux (LinearMap.mul R R) n m k (SSet.pullCochain (fst _ _) (universal R n))
        (SSet.pullCochain (snd _ _) (universal R m))) := by
  have hU (l : ℕ) {X : SSet} (f : X ⟶ TopCat.toSSet.obj (TopCat.of (LinearSphere R l))) :
      SSet.coboundary (SSet.pullCochain f (universal R l)) = 0 := by
    rw [SSet.coboundary_pullCochain, coboundary_universal, SSet.pullCochain_zero]
  refine StableMappingClass.isCoboundary_of_pull
    (isWeakEquivalence_tensorHom_of_anodyneExtensions (anodyneExtensions_ofCocycles R n)
      (anodyneExtensions_ofCocycles R m)) ?_ ?_
  · refine (_root_.map_sub (SSet.coboundaryHom (A := R) _ k) _ _).trans (sub_eq_zero.2 ?_)
    refine (hU _ _).trans ((coboundary_cochainCupAux h _ (hU _ _)).trans ?_).symm
    rw [hU, map_zero, LinearMap.zero_apply]
  · subst h
    refine Eq.mpr (congrArg _ (funext fun p => sub_eq_zero.2 ?_))
      (StableMappingClass.isCoboundary_zero (A := R))
    obtain ⟨c, d⟩ := p
    have hu (l : ℕ) (c : (space R l) _⦋l⦌) : universal R l ((ofCocycles R l).app _ c) = steps c :=
      (congrArg _ (ofCocycles_app c)).trans (universal_pointMap c)
    have hp : (productMap (R := R) rfl).app (op ⦋n + m⦌) ((ofCocycles R n).app _ c,
        (ofCocycles R m).app _ d) = (ofCocycles R (n + m)).app (op ⦋n + m⦌) (mul rfl c d) := by
      refine Eq.trans ?_ (ofCocycles_app _).symm
      refine (congrArg₂ (fun x y => (productMap (R := R) rfl).app (op ⦋n + m⦌) (x, y))
        (ofCocycles_app c) (ofCocycles_app d)).trans ?_
      exact congrArg (TopCat.toSSetObjEquiv _ _).symm
        (ContinuousMap.ext fun t => product_point rfl c d t)
    have hg {X Y : SSet} (g : X ⟶ Y) {l N : ℕ} (f : ⦋l⦌ ⟶ ⦋N⦌) (c : X _⦋N⦌) :
        g.app _ (X.map f.op c) = Y.map f.op (g.app _ c) := NatTrans.naturality_apply g f.op c
    exact (congrArg (universal R (n + m)) hp).trans ((hu (n + m) (mul rfl c d)).trans
      ((steps_mul c d).trans (congrArg₂ (· * ·)
        ((hu n _).symm.trans (congrArg (universal R n) (hg (ofCocycles R n) _ c)))
        ((hu m _).symm.trans (congrArg (universal R m) (hg (ofCocycles R m) _ d))))))

end ComplementaryLemmas.LinearSphere
