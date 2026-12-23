import Canon.Lemmas.Jacobi.FullOpenSpace
import Mathlib.LinearAlgebra.BilinearMap

/-!
# The product of open Jacobi diagrams

The disjoint union of two uni-trivalent graphs is a uni-trivalent graph, and its class in the
space `Jacobi.FullOpenSpace` of all open Jacobi diagrams depends only on the classes of the two
graphs. This gives the product of Bar-Natan, Le and Thurston on open diagrams.

## Main definitions

* `Jacobi.FullOpenSpace.mulHom R`: the product, as a bilinear map;
  `Jacobi.FullOpenSpace.unionNamed_of_of` gives the disjoint union of two graphs with named legs.
-/

noncomputable section

namespace Jacobi

namespace Diagram

variable {V W L M V' W' L' M' : Type*}

/-- The bijection of the half-edges of a disjoint union given by renamings of the trivalent
vertices and of the legs of both summands is the one given by the renamings of the disjoint
unions. -/
theorem sumMapEquiv_sumCongr (f : V ≃ V') (g : L ≃ L') (f' : W ≃ W') (g' : M ≃ M') :
    sumMapEquiv (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g)
        (Equiv.sumCongr (Equiv.prodCongr f' (Equiv.refl (Fin 3))) g') =
      Equiv.sumCongr (Equiv.prodCongr (Equiv.sumCongr f f') (Equiv.refl (Fin 3)))
        (Equiv.sumCongr g g') := by
  ext z; rcases z with ⟨v | w, i⟩ | l | m <;> rfl

end Diagram

namespace FullOpenSpace

variable (R : Type*) [CommRing R]

/-- The disjoint union of graphs with `a` and with `b` named legs, as a bilinear map to the space
of open diagrams: the names of the legs are forgotten. -/
def unionNamed (a b : ℕ) : Space R (Fin a) →ₗ[R] Space R (Fin b) →ₗ[R] FullOpenSpace R :=
  (Space.union R).compr₂ (ofSpace R (Fin a ⊕ Fin b))

variable {R}

theorem unionNamed_of_of (a b n n' : ℕ) (D : Diagram (Fin n) (Fin a))
    (E : Diagram (Fin n') (Fin b)) :
    unionNamed R a b (Space.of R n D) (Space.of R n' E) = cls R (D.sum E) := by
  rw [unionNamed, LinearMap.compr₂_apply, Space.union_of_of, ofSpace_cls]

/-- The class of a disjoint union does not depend on the names of the vertices and of the legs
of the two graphs. -/
theorem cls_sum_rename {V W L M V' W' L' M' : Type*} [Fintype V] [Fintype W] [Fintype L]
    [Fintype M] [Fintype V'] [Fintype W'] [Fintype L'] [Fintype M'] (D : Diagram V L)
    (E : Diagram W M) (f : V ≃ V') (g : L ≃ L') (f' : W ≃ W') (g' : M ≃ M') :
    cls R (((D.relabel f).relabelLegs g).sum ((E.relabel f').relabelLegs g')) =
      cls R (D.sum E) := by
  rw [Diagram.relabelLegs_relabel_eq_map, Diagram.relabelLegs_relabel_eq_map, Diagram.sum_map,
    Diagram.sumMapEquiv_sumCongr, cls_map]

theorem unionNamed_relabelLegs_left (a b : ℕ) (σ : Equiv.Perm (Fin a)) (x : Space R (Fin a))
    (y : Space R (Fin b)) :
    unionNamed R a b (Space.relabelLegs R σ x) y = unionNamed R a b x y := by
  induction x using Space.induction_on with
  | h0 => simp
  | hadd x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | hsmul r x hx => simp only [map_smul, LinearMap.smul_apply, hx]
  | hof n D =>
    induction y using Space.induction_on with
    | h0 => simp
    | hadd y y' hy hy' => simp only [map_add, hy, hy']
    | hsmul r y hy => simp only [map_smul, hy]
    | hof n' E =>
      rw [Space.relabelLegs_of, unionNamed_of_of, unionNamed_of_of]
      have h := cls_sum_rename (R := R) D E (Equiv.refl _) σ (Equiv.refl _) (Equiv.refl _)
      rwa [Diagram.relabel_refl, Diagram.relabel_refl, Diagram.relabelLegs_refl] at h

theorem unionNamed_relabelLegs_right (a b : ℕ) (σ : Equiv.Perm (Fin b)) (x : Space R (Fin a))
    (y : Space R (Fin b)) :
    unionNamed R a b x (Space.relabelLegs R σ y) = unionNamed R a b x y := by
  induction x using Space.induction_on with
  | h0 => simp
  | hadd x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | hsmul r x hx => simp only [map_smul, LinearMap.smul_apply, hx]
  | hof n D =>
    induction y using Space.induction_on with
    | h0 => simp
    | hadd y y' hy hy' => simp only [map_add, hy, hy']
    | hsmul r y hy => simp only [map_smul, hy]
    | hof n' E =>
      rw [Space.relabelLegs_of, unionNamed_of_of, unionNamed_of_of]
      have h := cls_sum_rename (R := R) D E (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) σ
      rwa [Diagram.relabel_refl, Diagram.relabel_refl, Diagram.relabelLegs_refl] at h

variable (R)

/-- The **product of open Jacobi diagrams** of Bar-Natan, Le and Thurston, as a bilinear map on
the space of all open Jacobi diagrams (`Jacobi.FullOpenSpace`): the product of the classes of two
graphs is the class of their disjoint union, and the map is the bilinear extension of this rule.
The graphs are taken with their legs named by `Fin a` and `Fin b`; the class of the disjoint
union does not depend on these names, so the map is defined on the classes. The product is
commutative and associative, and the class of the empty graph is its unit.

See more: bar-natan-le-thurston-wheels p.8
Convention: given on the finite combinations of diagrams, before the completion for the degree; it adds degrees, so it extends to the formal sums of the completion. A component of a diagram need not have a leg. Any commutative ring of coefficients. -/
def mulHom : FullOpenSpace R →ₗ[R] FullOpenSpace R →ₗ[R] FullOpenSpace R :=
  liftSpace
    (fun a => (liftSpace (fun b => (unionNamed R a b).flip)
      (fun b σ y => LinearMap.ext fun x => unionNamed_relabelLegs_right a b σ x y)).flip)
    (fun a σ x => hom_ext fun n' b E => by
      rw [LinearMap.flip_apply, LinearMap.flip_apply, liftSpace_of, LinearMap.flip_apply,
        LinearMap.flip_apply, unionNamed_relabelLegs_left])

end FullOpenSpace

end Jacobi

end
