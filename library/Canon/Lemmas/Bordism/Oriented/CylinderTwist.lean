/-
Oriented twists of cylinders which are not trivial relative to the ends.
-/
import Canon.Lemmas.Bordism.Oriented.TwoClassForget
import Canon.Lemmas.Bordism.Unoriented.CylinderTwist
import Canon.Bordism.Circle
import Canon.Bordism.Empty
import Canon.Bordism.DisjointUnion

/-!
# Twists of oriented cylinders

An isomorphism of the cylinder over a closed manifold which fixes the collar of the incoming end
preserves the product orientation, since every point lies on a segment from that end.  So the
twists of `Canon.Lemmas.Bordism.Unoriented.CylinderTwist` give isomorphisms of oriented cylinders
whose classes are not the identity.

## Main results

* `BordismB.exists_collarDiffeo_ofDiffeo_ne_id_of_forget`: the oriented twist under a twist.
* `BordismB.exists_collarDiffeo_circle_ne_id`: over the circle, alone or beside the empty
  manifold.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace BordismB

open TwoBordism

variable {m : ℕ}

/-- An isomorphism of the cylinder over an oriented closed manifold, orientations forgotten,
preserves the product orientation. -/
theorem preserves_of_collarDiffeo_forget (M : ClosedOrientedManifold m)
    (τ : Unoriented.BordismB.CollarDiffeo (Unoriented.BordismB.cylinder M.forget)
      (Unoriented.BordismB.cylinder M.forget)) :
    (cylinder M).orientation.Preserves (cylinder M).orientation τ.toDiffeomorph := by
  obtain ⟨ε, hε, hin⟩ := τ.inCollar
  let ψ : (cylinder M).carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ (cylinder M).carrier :=
    τ.toDiffeomorph
  change (cylinder M).orientation.Preserves (cylinder M).orientation ψ
  intro w
  let x := (cylinderDiffeomorph M w).2
  let U : Set (cylinder M).carrier :=
    (fun u : Icc (0 : ℝ) 1 => (cylinderDiffeomorph M).symm (u, x)) '' univ
  have hU : IsPreconnected U := isPreconnected_univ.image _ (Continuous.continuousOn
    ((cylinderDiffeomorph M).symm.continuous.comp (Continuous.prodMk_left x)))
  have hw : w ∈ U :=
    ⟨(cylinderDiffeomorph M w).1, mem_univ _, (cylinderDiffeomorph M).symm_apply_apply w⟩
  have hq : (cylinder M).inCollar (halfLineMk 0, x) ∈ U :=
    ⟨⟨0, left_mem_Icc.2 zero_le_one⟩, mem_univ _,
      congrArg (cylinderDiffeomorph M).symm
        (Prod.ext (Subtype.ext ((cylinderInCollar_fst_eq_zero_iff _).2
          (halfLineCoord_mk_of_nonneg le_rfl)).symm) rfl :
        ((⟨0, left_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1), x) =
          cylinderInCollar M.carrier (halfLineMk 0, x))⟩
  have hopen : IsOpen {p : EuclideanHalfSpace 1 × M.carrier | p.1.1 0 < ε} :=
    isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const
  have hmem : ((halfLineMk 0, x) : EuclideanHalfSpace 1 × M.carrier) ∈
      {p : EuclideanHalfSpace 1 × M.carrier | p.1.1 0 < ε} := by
    show halfLineCoord (halfLineMk 0) < ε
    rw [halfLineCoord_mk, max_self]
    exact hε
  have h1 : (halfLine.prod M.orientation).PreservesAt (cylinder M).orientation
      (ψ ∘ (cylinder M).inCollar) (halfLineMk 0, x) :=
    ((cylinder M).preserves_inCollar _).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hopen.mem_nhds hmem) fun p hp => (hin p hp).symm)
  have h₀ : (cylinder M).orientation.PreservesAt (cylinder M).orientation ψ
      ((cylinder M).inCollar (halfLineMk 0, x)) :=
    Orientation.PreservesAt.of_comp_right ((cylinder M).preserves_inCollar _) h1
      (ψ.mdifferentiable (by simp) _)
      (((cylinder M).isLocalDiffeomorph_inCollar _).mdifferentiableAt (by simp))
  exact h₀.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) hU
    (fun y _ => ψ.isLocalDiffeomorph y) hq hw

/-- An isomorphism of a cylinder whose class is not the identity, orientations forgotten, is one
of the oriented cylinder with the same property. -/
theorem exists_collarDiffeo_ofDiffeo_ne_id_of_forget (M : ClosedOrientedManifold m)
    (h : ∃ τ : Unoriented.BordismB.CollarDiffeo (Unoriented.BordismB.cylinder M.forget)
        (Unoriented.BordismB.cylinder M.forget),
      Unoriented.BordismB.TwoBordism.Class.ofDiffeo τ ≠
        Unoriented.BordismB.TwoBordism.Class.id (Unoriented.BordismB.cylinder M.forget)) :
    ∃ p : CollarDiffeo (cylinder M) (cylinder M),
      Class.ofDiffeo p ≠ Class.id (cylinder M) := by
  obtain ⟨τ, hτ⟩ := h
  refine ⟨⟨τ.toDiffeomorph, preserves_of_collarDiffeo_forget M τ, τ.inCollar, τ.outCollar⟩,
    fun h => hτ ?_⟩
  exact Unoriented.BordismB.TwoBordism.Class.mk_eq_mk_iff.2
    (Class.mk_eq_mk_iff.1 h).forget

/-- The cylinder over the circle, and that over the disjoint union of the circle and the empty
manifold, have isomorphisms with themselves which are not the identity as classes. -/
theorem exists_collarDiffeo_circle_ne_id :
    (∃ p : CollarDiffeo (cylinder circle) (cylinder circle),
      Class.ofDiffeo p ≠ Class.id (cylinder circle)) ∧
    ∃ p : CollarDiffeo (cylinder (circle.sum (ClosedOrientedManifold.empty 1)))
        (cylinder (circle.sum (ClosedOrientedManifold.empty 1))),
      Class.ofDiffeo p ≠ Class.id (cylinder (circle.sum (ClosedOrientedManifold.empty 1))) :=
  ⟨exists_collarDiffeo_ofDiffeo_ne_id_of_forget circle
      Unoriented.BordismB.exists_collarDiffeo_circle_ne_id.1,
    exists_collarDiffeo_ofDiffeo_ne_id_of_forget (circle.sum (ClosedOrientedManifold.empty 1))
      Unoriented.BordismB.exists_collarDiffeo_circle_ne_id.2⟩

/-- An isomorphism followed by one whose class is not the identity has another class. -/
theorem ofDiffeo_trans_ne {M N : ClosedOrientedManifold m} {S T : BordismB M N}
    (p : CollarDiffeo S T) {q : CollarDiffeo T T} (hq : Class.ofDiffeo q ≠ Class.id T) :
    Class.ofDiffeo (p.trans q) ≠ Class.ofDiffeo p := fun h => hq <| by
  have h' := congrArg (Class.vcomp (Class.ofDiffeo p.symm)) h
  rw [← Class.vcomp_ofDiffeo, ← Class.vcomp_assoc, Class.vcomp_ofDiffeo_symm',
    Class.id_vcomp] at h'
  exact h'

/-- A conjugate of an isomorphism whose class is not the identity has such a class. -/
theorem ofDiffeo_conj_ne {M N : ClosedOrientedManifold m} {S T : BordismB M N}
    (p : CollarDiffeo S T) {q : CollarDiffeo T T} (hq : Class.ofDiffeo q ≠ Class.id T) :
    Class.ofDiffeo (p.trans (q.trans p.symm)) ≠ Class.id S := fun h => hq <| by
  have h' := congrArg (fun η => Class.vcomp (Class.ofDiffeo p.symm)
    (Class.vcomp η (Class.ofDiffeo p))) h
  simp only [← Class.vcomp_ofDiffeo, Class.vcomp_assoc, Class.id_vcomp,
    Class.vcomp_ofDiffeo_symm', Class.vcomp_id] at h'
  rw [← Class.vcomp_assoc, Class.vcomp_ofDiffeo_symm', Class.id_vcomp] at h'
  exact h'

end BordismB

end
