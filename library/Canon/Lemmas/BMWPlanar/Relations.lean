/-
The relations of the planar algebra BMW together with the value of a closed string.
-/
import Canon.PlanarAlgebra.BMW
import Canon.PlanarAlgebra.Presented
import Canon.BMW.Algebra

/-!
# The relations of BMW with the value of a closed string

The relations (i) to (v) of the planar algebra BMW give the value of a closed string only beside
another string.  The planar algebra whose algebras are those of Birman, Murakami and Wenzl is
presented by these relations and the relation that a closed string is `(a + a⁻¹) / x - 1` times
the empty network.  This file names that set of relations and gives the form in which a relation
of the list is used: inside an annular tangle, in the algebras of the planar algebra.
-/

namespace PlanarAlgebraB

namespace BMW

variable {K : Type*} [CommRing K] (a x : Kˣ)

/-- The relations (i) to (v) of BMW together with the value of a closed string: a closed string
is `(a + a⁻¹) / x - 1` times the empty network. -/
def relationsWithLoop : Set (Σ j : ℕ, MonoidAlgebra K (TangleB Label false j j)) :=
  insert ⟨0, MonoidAlgebra.of K _ (TangleB.closeRight (1 : TangleB Label false 1 1)) -
    algebraMap K _ (BMWAlgebraB.delta a x)⟩ (relations a x)

theorem mem_relationsWithLoop_of_mem {p : ℕ × List (K × List (Slice Label))}
    (hp : p ∈ relationList a x) :
    (⟨p.1, combination p.1 p.2⟩ : Σ j : ℕ, MonoidAlgebra K (TangleB Label false j j)) ∈
      relationsWithLoop a x :=
  Set.mem_insert_of_mem _ ⟨p, hp, rfl⟩

variable {a x}

theorem mk_single_eq_smul_mk_of (S : Set (Σ j : ℕ, MonoidAlgebra K (TangleB Label false j j)))
    (k : ℕ) (T : TangleB Label false k k) (c : K) :
    Presented.mk K S k (MonoidAlgebra.single T c) =
      c • Presented.mk K S k (MonoidAlgebra.of K _ T) := by
  rw [← map_smul, MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

/-- A relation put into the hole of an annular tangle vanishes in the planar algebra. -/
theorem mk_act_relation_eq_zero {S : Set (Σ j : ℕ, MonoidAlgebra K (TangleB Label false j j))}
    {j k : ℕ} {r : MonoidAlgebra K (TangleB Label false j j)}
    (hr : (⟨j, r⟩ : Σ j : ℕ, MonoidAlgebra K (TangleB Label false j j)) ∈ S)
    (A : AnnularTangle Label j k) :
    Presented.mk K S k (MonoidAlgebra.mapDomain A.act r) = 0 :=
  (Presented.mk_eq_zero_iff K _ _ _).2 (Submodule.subset_span ⟨j, r, A, hr, rfl⟩)

/-- A relation between two lists of slices, inside an annular tangle. -/
theorem mk_act_eq_smul {S : Set (Σ j : ℕ, MonoidAlgebra K (TangleB Label false j j))}
    {j k : ℕ} {c : K} {w₁ w₂ : List (Slice Label)} (h₁ : Valid false j w₁ j)
    (h₂ : Valid false j w₂ j)
    (hr : (⟨j, combination j [(1, w₁), (-c, w₂)]⟩ :
      Σ j : ℕ, MonoidAlgebra K (TangleB Label false j j)) ∈ S) (A : AnnularTangle Label j k) :
    Presented.mk K S k (MonoidAlgebra.of K _ (A.act (TangleB.ofWord w₁ h₁))) =
      c • Presented.mk K S k (MonoidAlgebra.of K _ (A.act (TangleB.ofWord w₂ h₂))) := by
  have h := mk_act_relation_eq_zero hr A
  simp only [combination, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, dif_pos h₁,
    dif_pos h₂, add_zero, MonoidAlgebra.mapDomain_add, MonoidAlgebra.mapDomain_single, map_add,
    mk_single_eq_smul_mk_of, one_smul, neg_smul] at h
  exact add_neg_eq_zero.1 h

end BMW

end PlanarAlgebraB
