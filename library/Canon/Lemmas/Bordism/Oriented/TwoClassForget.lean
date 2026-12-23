/-
Classes of mapping cylinders of isomorphisms of oriented bordisms are detected on the bordisms
under them.
-/
import Canon.Lemmas.Bordism.Oriented.TwoClassCalculus
import Canon.Lemmas.Bordism.Unoriented.TwoClassCalculus
import Canon.Lemmas.Bordism.TwoForget
import Canon.Lemmas.Manifold.Orientation.CollarTwist

/-!
# Forgetting the orientation of a mapping cylinder

An equivalence of the bordisms between bordisms under two oriented ones need not preserve
orientation.  It does when every point of the first one can be joined to the source face inside
a preconnected set: near the source face the equivalence is a transition of two collars which
both preserve orientation, and a diffeomorphism preserves orientation on a preconnected set as
soon as it does so at one point of it.  Cylinders, and so mapping cylinders, have this property
by their segments.  So two isomorphisms of oriented bordisms have the same class of mapping
cylinders as soon as the isomorphisms of bordisms under them have.

## Main definitions

* `BordismB.CollarDiffeo.forget p`: the isomorphism of bordisms under an isomorphism of oriented
  bordisms.

## Main results

* `BordismB.TwoBordism.equiv_of_forget_equiv`: the criterion.
* `BordismB.TwoBordism.Class.ofDiffeo_eq_of_forget`: the classes of mapping cylinders.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold

noncomputable section

namespace BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m} {S T : BordismB M N}

/-- The isomorphism of bordisms under an isomorphism of oriented bordisms: the same
diffeomorphism. -/
def CollarDiffeo.forget (p : CollarDiffeo S T) :
    Unoriented.BordismB.CollarDiffeo S.forget T.forget :=
  ⟨p.toDiffeomorph, p.inCollar, p.outCollar⟩

/-- The isomorphism of bordisms under an isomorphism of oriented bordisms has the same
values. -/
@[simp]
theorem CollarDiffeo.forget_apply (p : CollarDiffeo S T) (x : S.carrier) : p.forget x = p x :=
  rfl

namespace TwoBordism

/-- A diffeomorphism of oriented bordisms between bordisms which agrees with the collars of the
source near the boundary preserves orientation, if every point of the first bordism lies in a
preconnected set which meets the source face. -/
theorem preserves_of_sourceCollar {W W' : TwoBordism S T}
    (hconn : ∀ w : W.carrier, ∃ U : Set W.carrier, IsPreconnected U ∧ w ∈ U ∧
      ∃ q : S.carrier, W.sourceCollar (halfLineMk 0, q) ∈ U)
    (ψ : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W'.carrier) {ε : ℝ}
    (hε : 0 < ε) (hs : ∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < ε →
      ψ (W.sourceCollar p) = W'.sourceCollar p) : W.orientation.Preserves W'.orientation ψ := by
  intro w
  obtain ⟨U, hU, hwU, q, hq⟩ := hconn w
  have hopen : IsOpen {p : EuclideanHalfSpace 1 × S.carrier | p.1.1 0 < ε} :=
    isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const
  have hmem : ((halfLineMk 0, q) : EuclideanHalfSpace 1 × S.carrier) ∈
      {p : EuclideanHalfSpace 1 × S.carrier | p.1.1 0 < ε} := by
    show halfLineCoord (halfLineMk 0) < ε
    rw [halfLineCoord_mk, max_self]
    exact hε
  have h1 : (halfLine.prod S.orientation).PreservesAt W'.orientation (ψ ∘ W.sourceCollar)
      (halfLineMk 0, q) :=
    (W'.preserves_sourceCollar _).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hopen.mem_nhds hmem) fun p hp => (hs p hp).symm)
  have h₀ : W.orientation.PreservesAt W'.orientation ψ (W.sourceCollar (halfLineMk 0, q)) :=
    Orientation.PreservesAt.of_comp_right (W.preserves_sourceCollar _) h1
      (ψ.mdifferentiable (by simp) _)
      ((W.isLocalDiffeomorph_sourceCollar _).mdifferentiableAt (by simp))
  exact h₀.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) hU
    (fun y _ => ψ.isLocalDiffeomorph y) hq hwU

/-- An equivalence of the bordisms between bordisms under two oriented ones is an equivalence of
the oriented ones, if every point of the first lies in a preconnected set which meets the source
face. -/
theorem equiv_of_forget_equiv {W W' : TwoBordism S T}
    (hconn : ∀ w : W.carrier, ∃ U : Set W.carrier, IsPreconnected U ∧ w ∈ U ∧
      ∃ q : S.carrier, W.sourceCollar (halfLineMk 0, q) ∈ U)
    (h : W.forget.Equiv W'.forget) : W.Equiv W' := by
  obtain ⟨ψ, ε, hε, hs, ht, hi, ho⟩ := h
  exact ⟨ψ, preserves_of_sourceCollar hconn ψ hε hs, ε, hε, hs, ht, hi, ho⟩

/-- Every point of the cylinder over a bordism lies on a segment, a preconnected set which
meets the source face. -/
theorem exists_isPreconnected_cylinder (S : BordismB M N) (w : (cylinder S).carrier) :
    ∃ U : Set (cylinder S).carrier, IsPreconnected U ∧ w ∈ U ∧
      ∃ q : S.carrier, (cylinder S).sourceCollar (halfLineMk 0, q) ∈ U := by
  refine ⟨(fun t : Icc (0 : ℝ) 1 => ((t, w.2) : Icc (0 : ℝ) 1 × S.carrier)) '' univ,
    isPreconnected_univ.image _ (Continuous.continuousOn (by fun_prop)), ⟨w.1, mem_univ _, rfl⟩,
    w.2, ⟨⟨0, left_mem_Icc.2 zero_le_one⟩, mem_univ _, Prod.ext (Subtype.ext ?_) rfl⟩⟩
  refine Eq.symm ((cylinderInCollar_fst (X := S.carrier) (halfLineMk 0, w.2)).trans ?_)
  rw [halfLineCoord_mk, max_self, collarProfile_zero]

namespace Class

/-- Two isomorphisms of oriented bordisms have the same class of mapping cylinders as soon as
the isomorphisms of bordisms under them have. -/
theorem ofDiffeo_eq_of_forget {p p' : CollarDiffeo S T}
    (h : Unoriented.BordismB.TwoBordism.Class.ofDiffeo p.forget =
      Unoriented.BordismB.TwoBordism.Class.ofDiffeo p'.forget) : ofDiffeo p = ofDiffeo p' :=
  Class.mk_eq_mk_iff.2 (equiv_of_forget_equiv (exists_isPreconnected_cylinder S)
    (Unoriented.BordismB.TwoBordism.Class.mk_eq_mk_iff.1 h))

end Class

end TwoBordism

end BordismB
