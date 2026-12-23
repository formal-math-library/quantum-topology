/-
The mapping cylinder of the exchange of two copies of a closed manifold.
-/
import Canon.Bordism.Unoriented.TwoMappingCylinder
import Canon.Bordism.Unoriented.TwoClass
import Canon.Bordism.Unoriented.Monoidal
import Canon.Lemmas.Bordism.CylinderCollar
import Canon.Lemmas.Bordism.Unoriented.TwoCollar

/-!
# The mapping cylinder of an exchange

Let `S` be a bordism between empty manifolds, that is, a closed manifold.  The exchange of the
two copies of `S` in `S ⊔ S` is a diffeomorphism which agrees with the collars of the ends,
there being none, so it has a mapping cylinder, a bordism from `S ⊔ S` to itself.  If `S` has a
point, this mapping cylinder is not equivalent to the cylinder over `S ⊔ S`: the segment over a
point of the first copy ends in the first copy of the target of the cylinder and in the second
copy of the target of the mapping cylinder.

## Main results

* `Unoriented.BordismB.sumComm_inCollar_of_isEmpty`,
  `Unoriented.BordismB.sumComm_outCollar_of_isEmpty`: the exchange agrees with the collars.
* `Unoriented.BordismB.TwoBordism.not_cylinder_equiv_mappingCylinder_sumComm`: the cylinder and
  the mapping cylinder of the exchange are not equivalent.
* `Unoriented.BordismB.TwoBordism.Class.mk_mappingCylinder_sumComm_ne_id`: the class of the
  mapping cylinder of the exchange is not the class of the cylinder.
-/

namespace Unoriented

open scoped Manifold ContDiff
open Set _root_.BordismB

namespace BordismB

variable {m : ℕ} {M N : ClosedManifold m}

/-- The exchange of the two copies of a bordism `S` from the empty manifold in `S ⊔ S` agrees
with the collars of the incoming end, there being none. -/
theorem sumComm_inCollar_of_isEmpty (S : BordismB M N) [IsEmpty M.carrier] :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × (M.sum M).carrier, p.1.1 0 < ε →
      Diffeomorph.sumComm (𝓡∂ (m + 1)) S.carrier ∞ S.carrier ((S.sum S).inCollar p) =
        (S.sum S).inCollar p :=
  ⟨1, one_pos, fun p _ => by rcases p.2 with x | x <;> exact isEmptyElim x⟩

/-- The exchange of the two copies of a bordism `S` to the empty manifold in `S ⊔ S` agrees with
the collars of the outgoing end, there being none. -/
theorem sumComm_outCollar_of_isEmpty (S : BordismB M N) [IsEmpty N.carrier] :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × (N.sum N).carrier, p.1.1 0 < ε →
      Diffeomorph.sumComm (𝓡∂ (m + 1)) S.carrier ∞ S.carrier ((S.sum S).outCollar p) =
        (S.sum S).outCollar p :=
  ⟨1, one_pos, fun p _ => by rcases p.2 with y | y <;> exact isEmptyElim y⟩

namespace TwoBordism

/-- Over two copies of a closed manifold `S` with a point, the cylinder and the mapping cylinder
of the exchange of the two copies are not equivalent. -/
theorem not_cylinder_equiv_mappingCylinder_sumComm (S : BordismB M N) [IsEmpty M.carrier]
    [IsEmpty N.carrier] [Nonempty S.carrier] :
    ¬ (TwoBordism.cylinder (S.sum S)).Equiv
      (TwoBordism.mappingCylinder (S := S.sum S) (T := S.sum S)
        (Diffeomorph.sumComm (𝓡∂ (m + 1)) S.carrier ∞ S.carrier) (sumComm_inCollar_of_isEmpty S)
        (sumComm_outCollar_of_isEmpty S)) := by
  obtain ⟨x⟩ := ‹Nonempty S.carrier›
  have hbot : cylinderInCollar (S.carrier ⊕ S.carrier) (Manifold.halfLineMk 0, Sum.inl x) =
      (⊥, Sum.inl x) :=
    Prod.ext (Subtype.ext ((cylinderInCollar_fst_eq_zero_iff _).2
      (Manifold.halfLineCoord_mk_of_nonneg le_rfl))) rfl
  have htop : cylinderOutCollar (S.carrier ⊕ S.carrier) (Manifold.halfLineMk 0, Sum.inl x) =
      (⊤, Sum.inl x) :=
    Prod.ext (Subtype.ext ((cylinderOutCollar_fst_eq_one_iff _).2
      (Manifold.halfLineCoord_mk_of_nonneg le_rfl))) rfl
  refine TwoBordism.not_equiv_of_path_of_continuous_bool (Sum.inl x) (Sum.inl x)
    (fun u => (u, Sum.inl x)) (Continuous.prodMk_left (Sum.inl x : S.carrier ⊕ S.carrier))
    hbot.symm htop.symm (fun q : Icc (0 : ℝ) 1 × (S.carrier ⊕ S.carrier) => q.2.isLeft)
    ((continuous_sum_dom.2 ⟨continuous_const, continuous_const⟩ :
      Continuous (Sum.isLeft : S.carrier ⊕ S.carrier → Bool)).comp continuous_snd) ?_
  exact Bool.noConfusion

/-- Over two copies of a closed manifold `S` with a point, the class of the mapping cylinder of
the exchange of the two copies is not the class of the cylinder. -/
theorem Class.mk_mappingCylinder_sumComm_ne_id (S : BordismB M N) [IsEmpty M.carrier]
    [IsEmpty N.carrier] [Nonempty S.carrier] :
    Class.mk (TwoBordism.mappingCylinder (S := S.sum S) (T := S.sum S)
        (Diffeomorph.sumComm (𝓡∂ (m + 1)) S.carrier ∞ S.carrier) (sumComm_inCollar_of_isEmpty S)
        (sumComm_outCollar_of_isEmpty S)) ≠ Class.id (S.sum S) :=
  fun h => not_cylinder_equiv_mappingCylinder_sumComm S (Class.mk_eq_mk_iff.1 h.symm)

end TwoBordism

end BordismB

end Unoriented
