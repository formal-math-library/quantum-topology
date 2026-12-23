/-
Two isomorphisms of three oriented spheres whose mapping cylinders do not commute.
-/
import Canon.Bordism.DisjointUnion
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.Oriented.TwoClassForget
import Canon.Lemmas.Bordism.Unoriented.ThreeSpheres
import Canon.Lemmas.Manifold.Orientation.Sum

/-!
# Three oriented spheres

The exchanges of the first two and of the last two of three spheres preserve orientation.  Their
two composites have different classes of mapping cylinders, since they have so with orientations
forgotten.

## Main results

* `BordismB.exists_ofDiffeo_trans_ne`: two classes of mapping cylinders of automorphisms of three
  spheres which do not commute.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BordismB

open TwoBordism

/-- Three spheres, a bordism between manifolds without points, have two automorphisms the
mapping cylinders of whose two composites have different classes. -/
theorem exists_ofDiffeo_trans_ne (m : ℕ) :
    ∃ (M N : ClosedOrientedManifold m) (S : BordismB M N) (p q : CollarDiffeo S S),
      Class.ofDiffeo (p.trans q) ≠ Class.ofDiffeo (q.trans p) := by
  let A := sphere m
  obtain ⟨x⟩ : Nonempty A.carrier := nonempty_sphere_carrier m
  have hE : IsEmpty (ClosedOrientedManifold.empty m).carrier := inferInstanceAs (IsEmpty Empty)
  have hE₃ : IsEmpty (((ClosedOrientedManifold.empty m).sum (ClosedOrientedManifold.empty m)).sum
      (ClosedOrientedManifold.empty m)).carrier :=
    ⟨fun y => by rcases y with (y | y) | y <;> exact hE.false y⟩
  let I := 𝓡∂ (m + 1)
  let o := A.orientation
  have hswap := Manifold.Orientation.preserves_sumSwap o o
  have hassoc := Manifold.Orientation.preserves_sumAssoc o o o
  let first := Diffeomorph.sumCongr (Diffeomorph.sumComm I A.carrier ∞ A.carrier)
    (Diffeomorph.refl I A.carrier ∞)
  let a := Diffeomorph.sumAssoc I A.carrier ∞ A.carrier A.carrier
  let b := Diffeomorph.sumCongr (Diffeomorph.refl I A.carrier ∞)
    (Diffeomorph.sumComm I A.carrier ∞ A.carrier)
  let last := a.trans (b.trans a.symm)
  have hfirst : ((A.sum A).sum A).orientation.Preserves ((A.sum A).sum A).orientation first :=
    Manifold.Orientation.Preserves.sumMap hswap (Manifold.Orientation.Preserves.id o)
  have hlast : ((A.sum A).sum A).orientation.Preserves ((A.sum A).sum A).orientation last :=
    Manifold.Orientation.Preserves.diffeomorph_trans hassoc
      (Manifold.Orientation.Preserves.diffeomorph_trans
        (Manifold.Orientation.Preserves.sumMap (Manifold.Orientation.Preserves.id o) hswap)
        (hassoc.of_inverse a.apply_symm_apply (a.mdifferentiable (by simp))
          (a.symm.mdifferentiable (by simp))))
  let p : CollarDiffeo ((A.sum A).sum A) ((A.sum A).sum A) :=
    ⟨first, hfirst, ⟨1, one_pos, fun y _ => hE₃.elim y.2⟩, ⟨1, one_pos, fun y _ => hE₃.elim y.2⟩⟩
  let q : CollarDiffeo ((A.sum A).sum A) ((A.sum A).sum A) :=
    ⟨last, hlast, ⟨1, one_pos, fun y _ => hE₃.elim y.2⟩, ⟨1, one_pos, fun y _ => hE₃.elim y.2⟩⟩
  refine ⟨_, _, (A.sum A).sum A, p, q, fun h => ?_⟩
  let c : (A.carrier ⊕ A.carrier) ⊕ A.carrier → Bool := Sum.elim Sum.isLeft fun _ => true
  have hc : Continuous c :=
    continuous_sum_dom.2 ⟨continuous_sum_dom.2 ⟨continuous_const, continuous_const⟩,
      continuous_const⟩
  have h' : Unoriented.BordismB.TwoBordism.Class.ofDiffeo (p.trans q).forget =
      Unoriented.BordismB.TwoBordism.Class.ofDiffeo (q.trans p).forget :=
    Unoriented.BordismB.TwoBordism.Class.mk_eq_mk_iff.2 (Class.mk_eq_mk_iff.1 h).forget
  have hkey := Unoriented.BordismB.apply_symm_apply_eq_of_ofDiffeo_eq h' hc
    (Sum.inl (Sum.inr x))
  revert hkey
  exact Bool.noConfusion

end BordismB

end
