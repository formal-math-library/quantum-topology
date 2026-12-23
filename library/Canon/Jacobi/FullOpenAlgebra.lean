import Canon.Jacobi.FullOpenProduct
import Canon.RingTheory.GradedCompletion

/-!
# The algebra `B` of all open Jacobi diagrams

The disjoint union of graphs (`Jacobi.FullOpenSpace.mulHom`) makes the space
`Jacobi.FullOpenSpace` of all open Jacobi diagrams a commutative algebra, graded by the degree,
half the number of vertices. Its completion for the degree is the algebra `B` of Bar-Natan, Le
and Thurston.

## Main definitions

* the ring and algebra structures on `Jacobi.FullOpenSpace R`, with
  `Jacobi.FullOpenSpace.cls_mul_cls`;
* `Jacobi.FullOpenSpace.degreePart R d`: the span of the diagrams of degree `d`;
* `Jacobi.FullOpenSpace.Completed R`: the completed algebra `B`.
-/

noncomputable section

namespace Jacobi

namespace Diagram

variable {V W L M V' W' L' M' : Type*}

/-- The disjoint union with the graph without vertices and legs is a renaming of the graph. -/
theorem nil_sum [IsEmpty V] [IsEmpty L] (E : Diagram W M) :
    (nil V L).sum E = E.map (Equiv.sumCongr
      (Equiv.prodCongr (Equiv.emptySum V W).symm (Equiv.refl (Fin 3)))
      (Equiv.emptySum L M).symm) := by
  have he : ∀ y : HalfEdge W M, Equiv.sumCongr
      (Equiv.prodCongr (Equiv.emptySum V W).symm (Equiv.refl (Fin 3)))
      (Equiv.emptySum L M).symm y = sumEquiv V W L M (Sum.inr y) := by
    intro y; rcases y with ⟨w, i⟩ | m <;> rfl
  ext z
  obtain ⟨z, rfl⟩ := (sumEquiv V W L M).surjective z
  rcases z with x | y
  · rcases x with ⟨v, _⟩ | l
    · exact isEmptyElim v
    · exact isEmptyElim l
  · rw [sum_pair_inr, ← he y, ← he (E.pair y), map_pair_apply]

end Diagram

namespace FullOpenSpace

variable {R : Type*} [CommRing R]

theorem mulHom_of_of (n a n' b : ℕ) (D : Diagram (Fin n) (Fin a)) (E : Diagram (Fin n') (Fin b)) :
    mulHom R (of R n a D) (of R n' b E) = cls R (D.sum E) := by
  rw [mulHom, liftSpace_of, LinearMap.flip_apply, liftSpace_of, LinearMap.flip_apply,
    unionNamed_of_of]

theorem mulHom_cls_cls {V W L M : Type*} [Fintype V] [Fintype W] [Fintype L] [Fintype M]
    (D : Diagram V L) (E : Diagram W M) : mulHom R (cls R D) (cls R E) = cls R (D.sum E) := by
  have h := mulHom_of_of (R := R) _ _ _ _
    ((D.relabel (Fintype.equivFin V)).relabelLegs (Fintype.equivFin L))
    ((E.relabel (Fintype.equivFin W)).relabelLegs (Fintype.equivFin M))
  rwa [cls_sum_rename] at h

theorem mulHom_comm (x y : FullOpenSpace R) : mulHom R x y = mulHom R y x := by
  have h : mulHom R = (mulHom R).flip := by
    refine hom_ext fun n a D => hom_ext fun n' b E => ?_
    rw [LinearMap.flip_apply, mulHom_of_of, mulHom_of_of, Diagram.sum_comm E D]
    exact cls_map _ _ _
  exact LinearMap.congr_fun (LinearMap.congr_fun h x) y

theorem mulHom_assoc (x y z : FullOpenSpace R) :
    mulHom R (mulHom R x y) z = mulHom R x (mulHom R y z) := by
  induction x using induction_on with
  | h0 => simp
  | hadd x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | hsmul r x hx => simp only [map_smul, LinearMap.smul_apply, hx]
  | hof n a D =>
    induction y using induction_on with
    | h0 => simp
    | hadd y y' hy hy' => simp only [map_add, LinearMap.add_apply, hy, hy']
    | hsmul r y hy => simp only [map_smul, LinearMap.smul_apply, hy]
    | hof n' b E =>
      induction z using induction_on with
      | h0 => simp
      | hadd z z' hz hz' => simp only [map_add, hz, hz']
      | hsmul r z hz => simp only [map_smul, hz]
      | hof n'' c F =>
        rw [mulHom_of_of, mulHom_of_of, ← cls_fin n'' c F, mulHom_cls_cls, ← cls_fin n a D,
          mulHom_cls_cls, Diagram.sum_assoc D E F]
        exact (cls_map _ _ _).symm

theorem mulHom_nil (x : FullOpenSpace R) :
    mulHom R (of R 0 0 (Diagram.nil (Fin 0) (Fin 0))) x = x := by
  induction x using induction_on with
  | h0 => simp
  | hadd x x' hx hx' => simp only [map_add, hx, hx']
  | hsmul r x hx => simp only [map_smul, hx]
  | hof n m D => rw [mulHom_of_of, Diagram.nil_sum, cls_map, cls_fin]

variable (R)

/-- The ring structure on the space of all open Jacobi diagrams in which the product of two
diagrams is their disjoint union: the product is bilinear, the product of the classes of two
graphs is the class of their disjoint union (`Jacobi.FullOpenSpace.cls_mul_cls`), and the unit is
the class of the empty graph. The product is commutative and associative, because the disjoint
union is so up to a renaming of the vertices and of the legs. -/
instance instCommRing : CommRing (FullOpenSpace R) :=
  { (inferInstance : AddCommGroup (FullOpenSpace R)) with
    mul := fun x y => mulHom R x y
    one := of R 0 0 (Diagram.nil (Fin 0) (Fin 0))
    left_distrib := fun x y z => map_add (mulHom R x) y z
    right_distrib := fun x y z => LinearMap.map_add₂ (mulHom R) x y z
    zero_mul := fun x => LinearMap.map_zero₂ (mulHom R) x
    mul_zero := fun x => map_zero (mulHom R x)
    mul_assoc := mulHom_assoc
    one_mul := mulHom_nil
    mul_one := fun x => (mulHom_comm x _).trans (mulHom_nil x)
    mul_comm := mulHom_comm }

variable {R}

theorem mul_def (x y : FullOpenSpace R) : x * y = mulHom R x y := rfl

theorem one_def : (1 : FullOpenSpace R) = of R 0 0 (Diagram.nil (Fin 0) (Fin 0)) := rfl

variable (R)

instance instAlgebra : Algebra R (FullOpenSpace R) :=
  Algebra.ofModule (fun r x y => by rw [mul_def, mul_def, map_smul, LinearMap.smul_apply])
    (fun r x y => by rw [mul_def, mul_def, map_smul])

variable {R}

/-- The product of the classes of two graphs is the class of their disjoint union. -/
theorem cls_mul_cls {V W L M : Type*} [Fintype V] [Fintype W] [Fintype L] [Fintype M]
    (D : Diagram V L) (E : Diagram W M) : cls R D * cls R E = cls R (D.sum E) :=
  mulHom_cls_cls D E

variable (R)

/-- The part of degree `d` of the space of all open Jacobi diagrams: the span of the classes of
the graphs with `2 * d` vertices, the trivalent and the univalent ones together, so that the
degree of a graph is half the number of its vertices. -/
def degreePart (d : ℕ) : Submodule R (FullOpenSpace R) :=
  Submodule.span R {x | ∃ (n m : ℕ) (D : Diagram (Fin n) (Fin m)), n + m = 2 * d ∧ x = of R n m D}

instance degreePart.gradedMonoid : SetLike.GradedMonoid (degreePart R) where
  one_mem := Submodule.subset_span ⟨0, 0, Diagram.nil (Fin 0) (Fin 0), by omega, rfl⟩
  mul_mem i j x y hx hy := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n, a, D, hD, rfl⟩ := hx
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨n', b, E, hE, rfl⟩ := hy
        rw [mul_def, mulHom_of_of]
        refine Submodule.subset_span ⟨_, _, _, ?_, rfl⟩
        simp only [Fintype.card_sum, Fintype.card_fin]
        omega
      | zero => rw [mul_zero]; exact zero_mem _
      | add y y' _ _ hy hy' => rw [mul_add]; exact add_mem hy hy'
      | smul r y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hy
    | zero => rw [zero_mul]; exact zero_mem _
    | add x x' _ _ hx hx' => rw [add_mul]; exact add_mem hx hx'
    | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx

/-- The algebra `B` of open Jacobi diagrams over `R`: the completion, for the degree, of the space
of all finite vertex-oriented uni-trivalent graphs, all of whose legs carry the same label,
modulo the relations AS and IHX (`Jacobi.FullOpenSpace`), with the product in which the product
of two diagrams is their disjoint union, extended bilinearly and to the completion. An element
is a formal sum `x₀ + x₁ + x₂ + ⋯` in which `x_d` is a combination of diagrams of degree `d`,
half the number of vertices; it is written as the power series `∑ x_d T ^ d` with coefficients in
the algebra of open diagrams, so that sums and products are those of power series. The product is
commutative, and the unit is the class of the empty diagram.

See more: bar-natan-le-thurston-wheels p.8
See more: bar-natan-le-thurston-wheels p.7
Convention: a component of a diagram need not have a leg. No skeleton, so STU is empty. The degree is half the number of vertices; the completion is the product of the parts of each degree, written as power series in a variable `T` over the uncompleted algebra. Any commutative ring of coefficients. -/
abbrev Completed : Subalgebra R (PowerSeries (FullOpenSpace R)) :=
  GradedCompletion (degreePart R)

end FullOpenSpace

end Jacobi

end
